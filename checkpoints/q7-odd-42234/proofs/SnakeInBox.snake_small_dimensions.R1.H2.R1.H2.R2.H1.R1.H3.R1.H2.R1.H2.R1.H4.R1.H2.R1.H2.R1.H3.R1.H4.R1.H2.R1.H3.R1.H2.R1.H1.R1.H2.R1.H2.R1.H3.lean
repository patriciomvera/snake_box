import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2477945 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3326223) (lf 1204357) (lf 1204357)) (node (lf 132503030849705) (lf 109964048269376) (lf 132503030849705) (lf 132503030849705)) (lf 128107132035269) (lf 1612349146718330950)) (node (node (lf 7748434236364146507923) (lf 3359067) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524816023605) (lf 53331750395977) (lf 9150666052579047833768)) (node (node (lf 120409073868947) (lf 12214902838) (lf 120409073868947) (lf 120409073868947)) (lf 139100905971885) (lf 52233044189259) (lf 132507191877809)) (node (node (lf 8265006124671490523280) (lf 98966247473176) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9445602264933327044768) (lf 140202833862875) (lf 210015244501054))) (node (node (node (lf 1188972293469110281) (lf 3375401) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 837769598330101906) (lf 136352864600136) (lf 837769598330101906) (lf 837769598330101906)) (lf 1679437) (lf 1044962122311188646)) (node (node (lf 47830836387863) (lf 3391845) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297257) (lf 1728707) (lf 132507057823949)) (node (node (lf 12684861595) (lf 11275395112) (lf 12684861595) (lf 12684861595)) (lf 106115691405471) (lf 8191345281055680184474) (lf 1859763)) (node (node (lf 1035927981531652230) (lf 12483625000) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 112713432342723) (lf 9371954918371161194654) (lf 1148555359906676926))) (node (node (node (lf 1679517) (lf 3277119) (lf 1679517) (lf 1679517)) (node (lf 846776247694688404) (lf 138553095848026) (lf 846776247694688404) (lf 846776247694688404)) (lf 14832771277) (lf 62129454227497)) (node (node (lf 7896026202252887867526) (lf 3441009) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 9150449853405433495704) (lf 14832672917) (lf 69826572574799)) (node (node (lf 6375596055) (lf 10201735192) (lf 6375596055) (lf 6375596055)) (lf 9371810785588751548574) (lf 14832853197) (lf 140754200363192)) (node (node (lf 101716705222821) (lf 117659824472116) (lf 101716705222821) (lf 101716705222821)) (lf 1468220762757857351) (lf 17248821471) (lf 141304224555201))) (node (node (node (lf 1187857) (lf 3457353) (lf 1187857) (lf 1187857)) (node (lf 828762948696850582) (lf 139653412798566) (lf 828762948696850582) (lf 828762948696850582)) (lf 100949364644900102929465414) (lf 136904835915945)) (node (node (lf 88520954912905) (lf 3441021) (lf 88520954912905) (lf 88520954912905)) (lf 1423172670715232284) (lf 16711950551) (lf 1974385)) (node (node (lf 35736342732825) (lf 14630920282) (lf 35736342732825) (lf 35736342732825)) (lf 141300197744829) (lf 69825498701915) (lf 139105067180253)) (node (node (lf 1062952877965025444) (lf 126456051843126) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 1646665) (lf 130307766132963) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3162391) (lf 1597587) (lf 1597587)) (node (lf 132504104607917) (lf 125357211287616) (lf 132504104607917) (lf 132504104607917)) (lf 1663051) (lf 196819964190790)) (node (node (lf 99516071190675) (lf 3539291) (lf 99516071190675) (lf 99516071190675)) (lf 35737953443865) (lf 101553901283135817486237712) (lf 909387)) (node (node (lf 1286173) (lf 14362386518) (lf 1286173) (lf 1286173)) (lf 9298023808194401697948) (lf 1558297154224209946) (lf 141303419314353)) (node (node (lf 125906229502117) (lf 109961363914776) (lf 125906229502117) (lf 125906229502117)) (lf 14161584323) (lf 123710025162911) (lf 141304358985967))) (node (node (node (lf 7379382255801213173892) (lf 3506473) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716973740197) (lf 123159664394326) (lf 101716973740197) (lf 101716973740197)) (lf 7315497035) (lf 62129454243941)) (node (node (lf 1252047979033116695) (lf 3424615) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 136902151184565) (lf 14430134419) (lf 139104127590605)) (node (node (lf 14832378013) (lf 12886007872) (lf 14832378013) (lf 14832378013)) (lf 140200686117047) (lf 9224371956382669815962) (lf 991333)) (node (node (lf 1333122668064800809) (lf 119858042454056) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 125907840311491) (lf 1843297) (lf 141304359002305))) (node (node (node (lf 647185) (lf 3473729) (lf 647185) (lf 647185)) (node (lf 1396149973103861782) (lf 131956428636256) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 15906611405) (lf 66528037642313)) (node (node (lf 18143619768329) (lf 3539313) (lf 18143619768329) (lf 18143619768329)) (lf 105015911276699) (lf 188022797295638) (lf 140203907735783)) (node (node (lf 12819112095) (lf 12080783412) (lf 12819112095) (lf 12819112095)) (lf 1581121) (lf 139103053766813) (lf 17114816731)) (node (node (lf 6789194545579406164104) (lf 126455917625396) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007083520195) (lf 15101305041) (lf 141303419248833))) (node (node (node (lf 663569) (lf 3293515) (lf 663569) (lf 663569)) (node (lf 35737953558581) (lf 138555109113976) (lf 35737953558581) (lf 35737953558581)) (lf 16040730831) (lf 132506789388457)) (node (node (lf 6789122479188201341064) (lf 3383707) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115557187741) (lf 1843401) (lf 13577312605488510992464)) (node (node (lf 87045020344130017658339344) (lf 15302008932) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691323553) (lf 53332690001951) (lf 141304224653501)) (node (node (lf 12819226791) (lf 139650191573046) (lf 12819226791) (lf 12819226791)) (lf 57729259986953) (lf 130307497681061) (lf 3227913)))) (node (node (node (node (lf 1351813) (lf 3473689) (lf 1351813) (lf 1351813)) (node (lf 8855301943827497320592) (lf 138551351017536) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 113813212455107) (lf 131407277777095)) (node (node (lf 12147925139) (lf 3375457) (lf 12147925139) (lf 12147925139)) (lf 106115288719541) (lf 132506252353741) (lf 8389533805)) (node (node (lf 2214830101) (lf 15436128358) (lf 2214830101) (lf 2214830101)) (lf 1564735) (lf 121510733439131) (lf 8892402629997261095088)) (node (node (lf 1026919682631049348) (lf 125354526933016) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 15235342531) (lf 140202699612375) (lf 141304358756543))) (node (node (node (lf 147339658625040) (lf 3424565) (lf 147339658625040) (lf 147339658625040)) (node (lf 99517816152213) (lf 136353804124246) (lf 99517816152213) (lf 99517816152213)) (lf 6241755205) (lf 66528037642343)) (node (node (lf 100615985504407) (lf 3359083) (lf 100615985504407) (lf 100615985504407)) (lf 106115288604825) (lf 1728709) (lf 1080994217999302828)) (node (node (lf 8117414157133615939732) (lf 15033491552) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911309471) (lf 53332555816989) (lf 827445)) (node (node (lf 10920940896786848227336) (lf 131952670539816) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 15369576645) (lf 1585320401457348640) (lf 141304358904033))) (node (node (node (lf 1695889) (lf 3178821) (lf 1695889) (lf 1695889)) (node (lf 101717107957927) (lf 126459138850916) (lf 101717107957927) (lf 101717107957927)) (lf 5436465223) (lf 132506789404901)) (node (node (lf 10330428900450345598996) (lf 3424633) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 9224227824150620029082) (lf 14967038103) (lf 140203907735727)) (node (node (lf 14966579355) (lf 1523857) (lf 14966579355) (lf 14966579355)) (lf 96716463925156082222497824) (lf 139103322218701) (lf 2072701)) (node (node (lf 8560118009301034123400) (lf 139650057355316) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486173379) (lf 15101206689) (lf 9482770506746634698944))) (node (node (node (lf 1712273) (lf 3244369) (lf 1712273) (lf 1712273)) (lf 35737953558569) (lf 14966972615) (lf 136905372803273)) (node (node (lf 102815008792731) (lf 3506559) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021045) (lf 1646745) (lf 13577312605488242360368)) (node (node (lf 106113677910169) (lf 16107315312) (lf 106113677910169) (lf 106113677910169)) (lf 106115557171361) (lf 52232909938719) (lf 1153060609606910140)) (node (node (lf 1450033) (lf 14631256154) (lf 1450033) (lf 1450033)) (lf 12101532530700077006856) (lf 128108474179749) (lf 3260685)))) (node (node (node (node (lf 1368199) (lf 3522845) (lf 1368199) (lf 1368199)) (node (lf 12148170899) (lf 123158724870216) (lf 12148170899) (lf 12148170899)) (lf 113263389532354) (lf 127008828350631)) (node (node (lf 12147990677) (lf 3490145) (lf 12147990677) (lf 12147990677)) (lf 106115288719529) (lf 8855446076609906933904) (lf 8389501005)) (node (node (lf 6241361941) (lf 17046741118) (lf 6241361941) (lf 6241361941)) (lf 69823216672799) (lf 122610245001371) (lf 2056419)) (node (node (lf 127005875364007) (lf 138548666662936) (lf 127005875364007) (lf 127005875364007)) (lf 1613893) (lf 140202699579599) (lf 1153061709118554334))) (node (node (node (lf 1286277) (lf 3473719) (lf 1286277) (lf 1286277)) (node (lf 103915996881045) (lf 125358956118106) (lf 103915996881045) (lf 103915996881045)) (lf 13758980293) (lf 66527500754985)) (node (node (lf 118209782145171) (lf 3342701) (lf 118209782145171) (lf 118209782145171)) (lf 7084382990303170461848) (lf 14161584277) (lf 7584211047)) (node (node (lf 4228128799) (lf 16644104312) (lf 4228128799) (lf 4228128799)) (lf 140200551833775) (lf 15101305051) (lf 17249018089)) (node (node (lf 128104447402149) (lf 100067638165556) (lf 128104447402149) (lf 128104447402149)) (lf 47834058006599) (lf 15101321437) (lf 141304224751841))) (node (node (node (lf 1433759) (lf 3227975) (lf 1433759) (lf 1433759)) (node (lf 105015642841255) (lf 139653278580836) (lf 105015642841255) (lf 105015642841255)) (lf 6375989323) (lf 136905372803303)) (node (node (lf 10268893333) (lf 3539321) (lf 10268893333) (lf 10268893333)) (lf 1548349) (lf 1843415) (lf 1144046262788341934)) (node (node (lf 8191210140627843104918) (lf 13422960712) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11806208975238511067168) (lf 9298167940976811278492) (lf 1711436585126035516)) (node (node (lf 15906250925) (lf 117659958689846) (lf 15906250925) (lf 15906250925)) (lf 8486430125394151096454) (lf 15504007363) (lf 3350935))) (node (node (node (lf 10403111059) (lf 3424599) (lf 10403111059) (lf 10403111059)) (lf 66524279136297) (lf 1712209) (lf 9150666052579048063176)) (node (node (lf 120409073885339) (lf 1187973) (lf 120409073885339) (lf 120409073885339)) (lf 106115557138589) (lf 16711950489) (lf 132507192107217)) (node (node (lf 123708011454617) (lf 16912621692) (lf 123708011454617) (lf 123708011454617)) (lf 7121298999747529801888) (lf 69825364418591) (lf 2089087)) (node (node (lf 97318524526761) (lf 16107651184) (lf 97318524526761) (lf 97318524526761)) (lf 128107132035271) (lf 1044961022799544484) (lf 3211535))))) (node (node (node (node (node (lf 1597573) (lf 3178773) (lf 1597573) (lf 1597573)) (node (lf 132504104607919) (lf 117660629778496) (lf 132504104607919) (lf 132504104607919)) (lf 15638012101) (lf 196819964199015)) (node (node (lf 1220629) (lf 3391835) (lf 1220629) (lf 1220629)) (lf 31339638497305) (lf 62127843418185) (lf 9150666052578913616040)) (node (node (lf 837756402579759250) (lf 1523845) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905971869) (lf 1558297154291458122) (lf 141303419347177)) (node (node (lf 99517413531813) (lf 100065759117336) (lf 99517413531813) (lf 99517413531813)) (lf 9445602263833815416992) (lf 123710025195679) (lf 1720444884026638398))) (node (node (node (lf 1188989886728896521) (lf 3408169) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1482805) (lf 138551887888456) (lf 1482805) (lf 1482805)) (lf 5436448843) (lf 1071984270166769830)) (node (node (lf 47832447000599) (lf 3424613) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297241) (lf 1728659) (lf 132507057823917)) (node (node (lf 14832345243) (lf 12080701492) (lf 14832345243) (lf 14832345243)) (lf 140200686117051) (lf 9224371956933029675162) (lf 1728691)) (node (node (lf 1384489) (lf 105564391079976) (lf 1384489) (lf 1384489)) (lf 13490495683) (lf 9371954918371161129118) (lf 141304359002361))) (node (node (node (lf 1679533) (lf 3350935) (lf 1679533) (lf 1679533)) (node (lf 846777897163456660) (lf 139652607492186) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906513101) (lf 66527500738633)) (node (node (lf 7896026205551489900678) (lf 3457393) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9150449853405299277976) (lf 120960373522580) (lf 8523735143)) (node (node (lf 6375858207) (lf 11274616849) (lf 6375858207) (lf 6375858207)) (lf 9371810785588751483038) (lf 16980353243) (lf 17114833147)) (node (node (lf 128104984289445) (lf 119858847760436) (lf 128104984289445) (lf 128104984289445)) (lf 1468229559387799623) (lf 15101321377) (lf 141303956250849))) (node (node (node (lf 139273) (lf 3490121) (lf 139273) (lf 139273)) (node (lf 855785096552431766) (lf 136355548954736) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027448523) (lf 128108608430249)) (node (node (lf 10805780629) (lf 3473789) (lf 10805780629) (lf 10805780629)) (lf 1423205656064065564) (lf 16711868617) (lf 62129856913489)) (node (node (lf 53328528777241) (lf 15033171985) (lf 53328528777241) (lf 53328528777241)) (lf 106115691389105) (lf 53332690034719) (lf 139105067180221)) (node (node (lf 11879702695) (lf 131953610063926) (lf 11879702695) (lf 11879702695)) (lf 44535120453701) (lf 128108474425541) (lf 3383707)))) (node (node (node (node (lf 106662426886276) (lf 3277079) (lf 106662426886276) (lf 106662426886276)) (node (lf 132504104607913) (lf 126456722931776) (lf 132504104607913) (lf 132504104607913)) (lf 6107537483) (lf 131407277777123)) (node (node (lf 10268876947) (lf 3342685) (lf 10268876947) (lf 10268876947)) (lf 66524816023593) (lf 101553901350691461298487312) (lf 199018987487306)) (node (node (lf 2214830107) (lf 14630821978) (lf 2214830107) (lf 2214830107)) (lf 9298023808194401632412) (lf 122610379350219) (lf 132506789224625)) (node (node (lf 810742502202318980) (lf 117657945423896) (lf 810742502202318980) (lf 810742502202318980)) (lf 15235326147) (lf 140202833862863) (lf 141304358985919))) (node (node (node (lf 7379454313395251101828) (lf 3522857) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716973740181) (lf 125358687682646) (lf 101716973740181) (lf 101716973740181)) (lf 5436448837) (lf 66527500755045)) (node (node (lf 87421443301523) (lf 3457383) (lf 87421443301523) (lf 87421443301523)) (lf 101716973658265) (lf 14698569923) (lf 139104127590573)) (node (node (lf 12684861589) (lf 13422878792) (lf 12684861589) (lf 12684861589)) (lf 140200686117039) (lf 1810525) (lf 991285)) (node (node (lf 1333122667527872520) (lf 123156577386536) (lf 1333122667527872520) (lf 1333122667527872520)) (lf 15369543875) (lf 53332555735073) (lf 141304358969585))) (node (node (node (lf 148439304486928) (lf 3506497) (lf 148439304486928) (lf 148439304486928)) (node (lf 170428060852246) (lf 136354475212896) (lf 170428060852246) (lf 170428060852246)) (lf 8707854109071898132676) (lf 66528037642281)) (node (node (lf 31338296188951) (lf 3252619) (lf 31338296188951) (lf 31338296188951)) (lf 138001528610971) (lf 188022327394326) (lf 132507192058063)) (node (node (lf 14966595743) (lf 12214255633) (lf 14966595743) (lf 14966595743)) (lf 35738356228129) (lf 15101305037) (lf 17114816699)) (node (node (lf 8560118009301034123428) (lf 131953475846196) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007486189767) (lf 17248821469) (lf 9482770506747171700960))) (node (node (node (lf 1187977) (lf 3490127) (lf 1187977) (lf 1187977)) (node (lf 31339772813353) (lf 139654620758136) (lf 31339772813353) (lf 31339772813353)) (lf 13893198023) (lf 136904835899593)) (node (node (lf 1269787) (lf 3408255) (lf 1269787) (lf 1269787)) (lf 139101174472891) (lf 2040033) (lf 13577312605488510992432)) (node (node (lf 87046200935750735069642768) (lf 15435874321) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 141300197744817) (lf 69825498701903) (lf 141304224522429)) (node (node (lf 16040452263) (lf 12886425664) (lf 16040452263) (lf 16040452263)) (lf 12101532530700077023300) (lf 125909316706469) (lf 3178765)))) (node (node (node (node (lf 1613957) (lf 3490073) (lf 1613957) (lf 1613957)) (node (lf 8855301943827497287824) (lf 139650862661696) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 120410416455883) (lf 131407277777063)) (node (node (lf 99516339658901) (lf 3408225) (lf 99516339658901) (lf 99516339658901)) (lf 101717107974313) (lf 132506252353737) (lf 7584194637)) (node (node (lf 4093911069) (lf 16107217008) (lf 4093911069) (lf 4093911069)) (lf 35738356211743) (lf 138003542139083) (lf 9445818464107209818288)) (node (node (lf 100617059377319) (lf 126454038577176) (lf 100617059377319) (lf 100617059377319)) (lf 14161633475) (lf 122610245099679) (lf 140204578824415))) (node (node (node (lf 1286289) (lf 3506485) (lf 1286289) (lf 1286289)) (node (lf 103916265447589) (lf 138552827412566) (lf 103916265447589) (lf 103916265447589)) (lf 7315497029) (lf 62129454243913)) (node (node (lf 118209782161559) (lf 3391851) (lf 118209782161559) (lf 118209782161559)) (lf 136902151184553) (lf 1728661) (lf 1135039063399170220)) (node (node (lf 1302559) (lf 15301927012) (lf 1302559) (lf 1302559)) (lf 140200551866551) (lf 68725987057741) (lf 2039929)) (node (node (lf 97318121824421) (lf 136350717116456) (lf 97318121824421) (lf 97318121824421)) (lf 15369609413) (lf 12986944728738600452128) (lf 141304358904001))) (node (node (node (lf 1302663) (lf 3227973) (lf 1302663) (lf 1302663)) (node (lf 105015777091751) (lf 131956697071716) (lf 105015777091751) (lf 105015777091751)) (lf 6376005711) (lf 136904835916005)) (node (node (lf 10330428896601853558792) (lf 3449251) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1126004373065261210) (lf 14430036119) (lf 140203773452495)) (node (node (lf 12819095703) (lf 12885426193) (lf 12819095703) (lf 12819095703)) (lf 11806208975238779568176) (lf 139103322218653) (lf 8389501021)) (node (node (lf 8560118009301034107016) (lf 12483739702) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023044291) (lf 9445746397716005126304) (lf 9482770504547611443392))) (node (node (node (lf 10134659219) (lf 3342673) (lf 10134659219) (lf 10134659219)) (lf 35737953558553) (lf 16040714439) (lf 136905372803241)) (node (node (lf 120407194837147) (lf 3539327) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021037) (lf 2039961) (lf 13577312604388730732592)) (node (node (lf 123708011454623) (lf 16643981329) (lf 123708011454623) (lf 123708011454623)) (lf 141300197728441) (lf 69825364451407) (lf 1153060609606779068)) (node (node (lf 62126769446953) (lf 15033909344) (lf 62126769446953) (lf 62126769446953)) (lf 114912455614661) (lf 130307497435301) (lf 3293453)))) (node (node (node (node (lf 1630343) (lf 3178785) (lf 1630343) (lf 1630343)) (node (lf 12550856883) (lf 125357748158536) (lf 12550856883) (lf 12550856883)) (lf 119860593524939) (lf 131407143297191)) (node (node (lf 6641530511650192507012) (lf 3514795) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115288719513) (lf 8855446076609772716176) (lf 62129722662989)) (node (node (lf 85837127663781805736280084) (lf 1105937) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1432179870104207390) (lf 138003676356763) (lf 2056403)) (node (node (lf 819750800968704134) (lf 139648178307096) (lf 819750800968704134) (lf 819750800968704134)) (lf 55530505183301) (lf 140202699579551) (lf 1153061709118554302))) (node (node (node (lf 1417349) (lf 3506487) (lf 1417349) (lf 1417349)) (node (lf 846777897163571364) (lf 126458467762266) (lf 846777897163571364) (lf 846777897163571364)) (lf 14832738507) (lf 57731273269289)) (node (node (lf 118209782210711) (lf 3285391) (lf 118209782210711) (lf 118209782210711)) (lf 9150449853405433594024) (lf 1810629) (lf 8523751535)) (node (node (lf 6375612447) (lf 16912539772) (lf 6375612447) (lf 6375612447)) (lf 140200551833759) (lf 123709890977997) (lf 141303956185273)) (node (node (lf 101716705222823) (lf 12483723316) (lf 101716705222823) (lf 101716705222823)) (lf 56630151028807) (lf 123710025212113) (lf 141304224751809))) (node (node (node (lf 1695903) (lf 3342663) (lf 1695903) (lf 1695903)) (node (lf 105015642742935) (lf 131956831289446) (lf 105015642742935) (lf 105015642742935)) (lf 7449731147) (lf 132506789404873)) (node (node (lf 10805780631) (lf 3187075) (lf 10805780631) (lf 10805780631)) (lf 35738221977629) (lf 1761481) (lf 1080995317645164718)) (node (node (lf 1318945) (lf 14362001425) (lf 1318945) (lf 1318945)) (lf 11806208974138999439392) (lf 1826911) (lf 141304224768237)) (node (node (lf 12684992677) (lf 119858981978166) (lf 12684992677) (lf 12684992677)) (lf 8486466154191170060422) (lf 126459139875010) (lf 3449251))) (node (node (node (lf 12013723795) (lf 3473751) (lf 12013723795) (lf 12013723795)) (lf 66524279136281) (lf 53331750412361) (lf 9150666052579048063144)) (node (node (lf 102815008776339) (lf 10201636888) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472885) (lf 16711753881) (lf 132507192107185)) (node (node (lf 7084274890716363292816) (lf 17046683665) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9445602264933595545776) (lf 105784551419033653416149022) (lf 69826438225983)) (node (node (lf 106114751783085) (lf 16644522104) (lf 106114751783085) (lf 106114751783085)) (lf 114912455614601) (lf 1062975421309026468) (lf 3244303))))) (node (node (node (node (node (lf 1204359) (lf 3227925) (lf 1204359) (lf 1204359)) (node (lf 106114751766697) (lf 119859653066816) (lf 106114751766697) (lf 106114751766697)) (lf 13490495625) (lf 196819561537606)) (node (node (lf 29139004497941) (lf 3440987) (lf 29139004497941) (lf 29139004497941)) (lf 66524279119913) (lf 62128917192781) (lf 7449976907)) (node (node (lf 981871590655615122) (lf 12885991488) (lf 981871590655615122) (lf 981871590655615122)) (lf 7084401006900703232156) (lf 1558297154291458074) (lf 132507057856721)) (node (node (lf 125905692598437) (lf 12483493912) (lf 125905692598437) (lf 125905692598437)) (lf 13356277955) (lf 123710025162959) (lf 1720444884026638398))) (node (node (node (lf 110512261243017) (lf 3424553) (lf 110512261243017) (lf 110512261243017)) (node (lf 1387141674337476628) (lf 139651399532616) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 5167996997) (lf 1071983720075411622)) (node (node (lf 47832447049751) (lf 3359079) (lf 47832447049751) (lf 47832447049751)) (lf 106115288703145) (lf 14698602707) (lf 139104396091597)) (node (node (lf 10805813397) (lf 12214919222) (lf 10805813397) (lf 10805813397)) (lf 106115691372719) (lf 9224371956933029609626) (lf 137454121795762)) (node (node (lf 31339370061833) (lf 109962437656616) (lf 31339370061833) (lf 31339370061833)) (lf 125907571876035) (lf 9371954918370892693662) (lf 141304359002353))) (node (node (node (lf 918828892453732484) (lf 3375425) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1499191) (lf 125359358771296) (lf 1499191) (lf 1499191)) (lf 14832738501) (lf 66527500738601)) (node (node (lf 7896026205551422750854) (lf 3482023) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105016045559963) (lf 1761367) (lf 8523735119)) (node (node (lf 10805829787) (lf 11275477032) (lf 10805829787) (lf 10805829787)) (lf 9371810785588483047582) (lf 14832853149) (lf 16980599003)) (node (node (lf 128105521160357) (lf 123157382692916) (lf 128105521160357) (lf 128105521160357)) (lf 113812943986883) (lf 141302345490641) (lf 141303956250817))) (node (node (node (lf 270353) (lf 3539273) (lf 270353) (lf 270353)) (node (lf 855784546461073558) (lf 138554572243056) (lf 855784546461073558) (lf 855784546461073558)) (lf 14027448519) (lf 136905372803301)) (node (node (lf 10268876937) (lf 3506557) (lf 10268876937) (lf 10268876937)) (lf 106115557187765) (lf 14430052505) (lf 62129722499121)) (node (node (lf 53330676293661) (lf 15033573472) (lf 53330676293661) (lf 53330676293661)) (lf 106115691389089) (lf 53332690001999) (lf 139105067049149)) (node (node (lf 12819243183) (lf 136351656640566) (lf 12819243183) (lf 12819243183)) (lf 57729796874311) (lf 128108474425509) (lf 3178761)))) (node (node (node (node (lf 1122437) (lf 3375385) (lf 1122437) (lf 1122437)) (node (lf 7084346957107568115856) (lf 131954281152576) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6107553867) (lf 128108608643271)) (node (node (lf 99516339626131) (lf 3318163) (lf 99516339626131) (lf 99516339626131)) (lf 66524816023577) (lf 132506252353743) (lf 1941613)) (node (node (lf 1946378261) (lf 15033475168) (lf 1946378261) (lf 1946378261)) (lf 9298010295745849426076) (lf 138003676373211) (lf 9445818464107210014928)) (node (node (lf 1026915284316102788) (lf 119856968712216) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 13624729795) (lf 140202833862815) (lf 141304358887647))) (node (node (node (lf 237585) (lf 3309873) (lf 237585) (lf 237585)) (node (lf 103915996995749) (lf 126458199326806) (lf 103915996995749) (lf 103915996995749)) (lf 6241787981) (lf 57731273498697)) (node (node (lf 100615582834835) (lf 3506535) (lf 100615582834835) (lf 100615582834835)) (lf 136901614280873) (lf 14698569875) (lf 1135039063399366860)) (node (node (lf 14832345237) (lf 14362402902) (lf 14832345237) (lf 14832345237)) (lf 140200686117023) (lf 53332555817037) (lf 1024101)) (node (node (lf 1333122668064743432) (lf 125355600674856) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 13758963909) (lf 1585320401457348688) (lf 141304358969569))) (node (node (node (lf 1302673) (lf 3522881) (lf 1302673) (lf 1302673)) (node (lf 1396149973103861782) (lf 138553498501216) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 1695823) (lf 62129453998121)) (node (node (lf 31337759301641) (lf 3375481) (lf 31337759301641) (lf 31337759301641)) (lf 855787295844221082) (lf 1540282755446259734) (lf 132507192058031)) (node (node (lf 10671579287) (lf 12215001142) (lf 10671579287) (lf 10671579287)) (lf 35738356162593) (lf 16980386013) (lf 16846119099)) (node (node (lf 8560081976655523119240) (lf 136351522422836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023060679) (lf 123709890896033) (lf 9482770506747171700928))) (node (node (node (lf 1319057) (lf 3178833) (lf 1319057) (lf 1319057)) (node (lf 31339772813337) (lf 139654889193596) (lf 31339772813337) (lf 31339772813337)) (lf 14966972619) (lf 136904835899561)) (node (node (lf 155033153011739) (lf 3441023) (lf 155033153011739) (lf 155033153011739)) (lf 103916399665325) (lf 1843353) (lf 111225344864161882050265136)) (node (node (lf 87046201075363972919820304) (lf 15436226662) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 141300197744801) (lf 69825498701855) (lf 139104127525053)) (node (node (lf 16040583343) (lf 13423296584) (lf 16040583343) (lf 16040583343)) (lf 12101532526851584983048) (lf 130307766132933) (lf 3195149)))) (node (node (node (node (lf 1122439) (lf 3522841) (lf 1122439) (lf 1122439)) (node (lf 12282405043) (lf 117661166649416) (lf 12282405043) (lf 12282405043)) (lf 120410282221763) (lf 128108608413863)) (node (node (lf 10537345173) (lf 3440993) (lf 10537345173) (lf 10537345173)) (lf 101717107974297) (lf 8265082710607389065360) (lf 8389501029)) (node (node (lf 6241394717) (lf 16644087928) (lf 6241394717) (lf 6241394717)) (lf 69823350956087) (lf 121510733373595) (lf 9445818464106941382832)) (node (node (lf 127005338443943) (lf 131951596797976) (lf 127005338443943) (lf 127005338443943)) (lf 15235375299) (lf 140202699612367) (lf 140204578824383))) (node (node (node (lf 1417361) (lf 3359031) (lf 1417361) (lf 1417361)) (node (lf 103916265447573) (lf 139652339056726) (lf 103916265447573) (lf 103916265447573)) (lf 7315628109) (lf 62129454243881)) (node (node (lf 100615985488019) (lf 3441003) (lf 100615985488019) (lf 100615985488019)) (lf 136902151184537) (lf 14832787653) (lf 1135037413527748780)) (node (node (lf 2214846491) (lf 15436144742) (lf 2214846491) (lf 2214846491)) (lf 140200551866543) (lf 68725987057693) (lf 8121032761)) (node (node (lf 101716168335525) (lf 138549740404776) (lf 101716168335525) (lf 101716168335525)) (lf 8412634141899923931268) (lf 1585320401457250336) (lf 141304358772929))) (node (node (node (lf 1433735) (lf 3342661) (lf 1433735) (lf 1433735)) (node (lf 105015777091735) (lf 136354743648356) (lf 105015777091735) (lf 105015777091735)) (lf 7449747535) (lf 128108608659657)) (node (node (lf 10330428900450345598984) (lf 3473785) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1126003273486450842) (lf 122609976533143) (lf 140203773452463)) (node (node (lf 14966579351) (lf 12886089792) (lf 14966579351) (lf 14966579351)) (lf 11806208975238779568160) (lf 16980353229) (lf 8389500989)) (node (node (lf 11879686309) (lf 105565330604086) (lf 11879686309) (lf 11879686309)) (lf 127008023109831) (lf 15504023779) (lf 9482761497348356702400))) (node (node (node (lf 10403094675) (lf 3359063) (lf 10403094675) (lf 10403094675)) (lf 66524816023607) (lf 16040845519) (lf 132506789159081)) (node (node (lf 102814874558611) (lf 1106053) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021021) (lf 16711950537) (lf 132507192107241)) (node (node (lf 106113677893785) (lf 16644186232) (lf 106113677893785) (lf 106113677893785)) (lf 141300197728433) (lf 69825364451359) (lf 1139548160517701820)) (node (node (lf 1369129474381381648) (lf 15302344804) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 13490512069) (lf 1062977070778040516) (lf 3326221)))) (node (node (node (node (lf 1122313) (lf 3211553) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 126457259802696) (lf 12282388627) (lf 12282388627)) (lf 119860459299010) (lf 1071984270166999238)) (node (node (lf 1237015) (lf 3539297) (lf 1237015) (lf 1237015)) (lf 136902151184567) (lf 1761491) (lf 13429788193594314358860)) (node (node (lf 10805813403) (lf 1187975) (lf 10805813403) (lf 10805813403)) (lf 106115691405495) (lf 120410684874907) (lf 2056371)) (node (node (lf 1035923583082487942) (lf 98967321215016) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 178125984563269) (lf 9371954918371161194702) (lf 1153061709118423230))) (node (node (node (lf 1679493) (lf 3522871) (lf 1679493) (lf 1679493)) (node (lf 846777897163571348) (lf 131956025983066) (lf 846777897163571348) (lf 846777897163571348)) (lf 15906480331) (lf 66528037642341)) (node (node (lf 6715326495144419672198) (lf 3375473) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9150449853405433594008) (lf 1810581) (lf 7584211023)) (node (node (lf 4228112411) (lf 17046757502) (lf 4228112411) (lf 4228112411)) (lf 7084410014100092207262) (lf 139103322218715) (lf 17249018041)) (node (node (lf 128104984289447) (lf 105565196386356) (lf 128104984289447) (lf 128104984289447)) (lf 56630687899719) (lf 123710025212065) (lf 141304224686305))) (node (node (node (lf 1695919) (lf 3375433) (lf 1695919) (lf 1695919)) (node (lf 855785096552530086) (lf 136354877866086) (lf 855785096552530086) (lf 855785096552530086)) (lf 6375989319) (lf 132506789404841)) (node (node (lf 10268893321) (lf 3391869) (lf 10268893321) (lf 10268893321)) (lf 68723839311925) (lf 2040023) (lf 1144046262788145326)) (node (node (lf 53328528793625) (lf 14362484822) (lf 53328528793625) (lf 53328528793625)) (lf 106115691421881) (lf 53332690034775) (lf 141304224768221)) (node (node (lf 15906218149) (lf 123157516910646) (lf 15906218149) (lf 15906218149)) (lf 8486466157489772093574) (lf 1876069) (lf 3482023))) (node (node (node (lf 12013756563) (lf 3490135) (lf 12013756563) (lf 12013756563)) (lf 35737953542185) (lf 62127843434569) (lf 8855486620552901755048)) (node (node (lf 120407194820755) (lf 11275378728) (lf 120407194820755) (lf 120407194820755)) (lf 139101174472877) (lf 1117015867253129368) (lf 141303419363561)) (node (node (lf 8264866511433774596240) (lf 17046839422) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9445602264933595545760) (lf 123710025195735) (lf 210015244632158)) (node (node (lf 132503030849709) (lf 16912957564) (lf 132503030849709) (lf 132503030849709)) (lf 15638012103) (lf 1062977070777794724) (lf 3260687))))) (node (node (node (node (node (lf 1597575) (lf 3277077) (lf 1597575) (lf 1597575)) (node (lf 132503030833321) (lf 123158187999296) (lf 132503030833321) (lf 132503030833321)) (lf 8560226109437932765320) (lf 1612349146718330950)) (node (node (lf 151736094523413) (lf 3490139) (lf 151736094523413) (lf 151736094523413)) (lf 66524279119897) (lf 62128917192777) (lf 893003)) (node (node (lf 981886983952629915) (lf 13422862408) (lf 981886983952629915) (lf 981886983952629915)) (lf 9298023808194401697964) (lf 12765570287955624935450) (lf 141303419314385)) (node (node (lf 125906229469349) (lf 105563317338136) (lf 125906229469349) (lf 125906229469349)) (lf 13624713411) (lf 140202833862871) (lf 1720444884026638398))) (node (node (node (lf 6198790635083801870468) (lf 3457321) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 103916265447603) (lf 119861129461846) (lf 103916265447603) (lf 103916265447603)) (lf 6241755211) (lf 1908841)) (node (node (lf 1252030385236410391) (lf 3408231) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 106115288703129) (lf 14430134467) (lf 139104396091565)) (node (node (lf 12684894365) (lf 1523847) (lf 12684894365) (lf 12684894365)) (lf 106115691372703) (lf 9224362949183415074970) (lf 1024121)) (node (node (lf 1333096279248805896) (lf 117659019165736) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 13758931139) (lf 9371950412022486253726) (lf 141304359002337))) (node (node (node (lf 253969) (lf 3440961) (lf 253969) (lf 253969)) (node (lf 170428463513655) (lf 126458870415456) (lf 170428463513655) (lf 170428463513655)) (lf 15906480325) (lf 57731139051561)) (node (node (lf 1253401) (lf 3506545) (lf 1253401) (lf 1253401)) (lf 103916399648923) (lf 188022797295686) (lf 69826438291535)) (node (node (lf 10805829783) (lf 12080021521) (lf 10805829783) (lf 10805829783)) (lf 9371806279240076607646) (lf 139103053766861) (lf 16980598971)) (node (node (lf 128105521225897) (lf 125356405981236) (lf 128105521225897) (lf 128105521225897)) (lf 118210990497987) (lf 123710025113761) (lf 141303956119745))) (node (node (node (lf 401425) (lf 3162443) (lf 401425) (lf 401425)) (node (lf 1515577) (lf 139654083887216) (lf 1515577) (lf 1515577)) (lf 14966989007) (lf 132506789388489)) (node (node (lf 12416393365) (lf 3359103) (lf 12416393365) (lf 12416393365)) (lf 106115557187757) (lf 16711868569) (lf 62129454063665)) (node (node (lf 53330676293657) (lf 15301640209) (lf 53330676293657) (lf 53330676293657)) (lf 141300197744825) (lf 69825498701911) (lf 141304224653533)) (node (node (lf 16040468655) (lf 138550679928886) (lf 16040468655) (lf 16040468655)) (lf 44535120453641) (lf 130307497681093) (lf 3211529)))) (node (node (node (node (lf 1220741) (lf 3424537) (lf 1220741) (lf 1220741)) (node (lf 8855234388183685070992) (lf 136352327729216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1486237360290627659) (lf 128108608643239)) (node (node (lf 10537312403) (lf 3342687) (lf 10537312403) (lf 10537312403)) (lf 66524279021593) (lf 132505178579145) (lf 7584194661)) (node (node (lf 4093878299) (lf 15301910628) (lf 4093878299) (lf 4093878299)) (lf 9298023808193998979228) (lf 122610379350171) (lf 9445818464107210014896)) (node (node (lf 1026919682362613892) (lf 123155503644696) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 14161600707) (lf 122610245099727) (lf 141304358887615))) (node (node (node (lf 630801) (lf 3375413) (lf 630801) (lf 630801)) (node (lf 103915996995733) (lf 131955757547606) (lf 103915996995733) (lf 103915996995733)) (lf 7315529805) (lf 57731273498665)) (node (node (lf 118207768879251) (lf 3539303) (lf 118207768879251) (lf 118207768879251)) (lf 136901614280857) (lf 1810643) (lf 1135039063399366828)) (node (node (lf 14832607389) (lf 14630838362) (lf 14832607389) (lf 14832607389)) (lf 105015911309487) (lf 68725987057755) (lf 1024053)) (node (node (lf 10920940896786848227336) (lf 126455112319016) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 125907840344261) (lf 12986944728738600452128) (lf 141304358969537))) (node (node (node (lf 1433745) (lf 3547567) (lf 1433745) (lf 1433745)) (node (lf 170428463505430) (lf 139653010145376) (lf 170428463505430) (lf 170428463505430)) (lf 5436465227) (lf 66527500509225)) (node (node (lf 10330320810210796666888) (lf 3408249) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1126004373065261234) (lf 14967038151) (lf 140203907735759)) (node (node (lf 12819095707) (lf 1523729) (lf 12819095707) (lf 12819095707)) (lf 35738221944865) (lf 15101304989) (lf 1144052860663316666)) (node (node (lf 8560118005452542083208) (lf 138550545711156) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393151171) (lf 17248821457) (lf 9482770506747171569856))) (node (node (node (lf 1450129) (lf 3211601) (lf 1450129) (lf 1450129)) (lf 66524279136309) (lf 16040714443) (lf 128108474212521)) (node (node (lf 87421711769747) (lf 3473791) (lf 87421711769747) (lf 87421711769747)) (lf 103916399665309) (lf 2040009) (lf 13577312605488510795824)) (node (node (lf 123705863954589) (lf 16107044881) (lf 123705863954589) (lf 123705863954589)) (lf 106115557171377) (lf 69825364451415) (lf 1153060609606910172)) (node (node (lf 1071961176731410598) (lf 14362820694) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 12101532530700077023240) (lf 130307766132901) (lf 3244301)))) (node (node (node (node (lf 1237127) (lf 3277083) (lf 1237127) (lf 1237127)) (node (lf 12550840499) (lf 119860189937736) (lf 12550840499) (lf 12550840499)) (lf 120410416439491) (lf 131407143526567)) (node (node (lf 12147957909) (lf 3473761) (lf 12147957909) (lf 12147957909)) (lf 136901614297269) (lf 8855446076609906966672) (lf 7315693645)) (node (node (lf 4093878293) (lf 16912523388) (lf 4093878293) (lf 4093878293)) (lf 69823350956063) (lf 138003542139035) (lf 9445818463007429755056)) (node (node (lf 127005875314855) (lf 136349643374616) (lf 127005875314855) (lf 127005875314855)) (lf 8338874188302428700867) (lf 140202699612319) (lf 140203773386943))) (node (node (node (lf 1679505) (lf 3424567) (lf 1679505) (lf 1679505)) (node (lf 101716973625493) (lf 123159932829786) (lf 101716973625493) (lf 101716973625493)) (lf 14027432139) (lf 66527500755017)) (node (node (lf 118208171532435) (lf 3457387) (lf 118208171532435) (lf 118208171532435)) (lf 136901614182553) (lf 14832787605) (lf 1957999)) (node (node (lf 2214846487) (lf 16107233392) (lf 2214846487) (lf 2214846487)) (lf 140200551866527) (lf 12839492372788972978204) (lf 206716307046456)) (node (node (lf 92919941079177) (lf 139649252048936) (lf 92919941079177) (lf 92919941079177)) (lf 1630279) (lf 1585320401323032608) (lf 141304224751857))) (node (node (node (lf 1695879) (lf 3162439) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 138553766936676) (lf 101717107859607) (lf 101717107859607)) (lf 5302214727) (lf 128108608659625)) (node (node (lf 10330428900450345582600) (lf 3506553) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1126004372998078618) (lf 999917328870719638) (lf 1144046262788341966)) (node (node (lf 14966841503) (lf 13422362641) (lf 14966841503) (lf 14966841503)) (lf 11806208975238779502624) (lf 16980353181) (lf 8389369917)) (node (node (lf 12685025453) (lf 109963377180726) (lf 12685025453) (lf 12685025453)) (lf 7896134315035445444742) (lf 15369789635) (lf 3219847))) (node (node (node (lf 12013707411) (lf 3408215) (lf 12013707411) (lf 12013707411)) (lf 31339772715033) (lf 8781650092566125297862) (lf 136904835670185)) (node (node (lf 120407060603027) (lf 1089553) (lf 120407060603027) (lf 120407060603027)) (lf 106115557138605) (lf 15101141145) (lf 141303419363565)) (node (node (lf 123708011454621) (lf 16912449553) (lf 123708011454621) (lf 123708011454621)) (lf 141300197695665) (lf 69825364418639) (lf 1153060608667254972)) (node (node (lf 1369155862660448272) (lf 15436562534) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 128106595147973) (lf 1062977070778040484) (lf 3162383)))) (node (node (node (node (lf 40134926082057) (lf 3277089) (lf 40134926082057) (lf 40134926082057)) (node (lf 12550824083) (lf 131954818023496) (lf 12550824083) (lf 12550824083)) (lf 119860593516738) (lf 1071984270166999206)) (node (node (lf 30238650343447) (lf 3375461) (lf 30238650343447) (lf 30238650343447)) (lf 101717107875993) (lf 1794259) (lf 139104396091621)) (node (node (lf 10537361557) (lf 10201653272) (lf 10537361557) (lf 10537361557)) (lf 106115691405487) (lf 9224371956933029675210) (lf 1859795)) (node (node (lf 1035927981128999046) (lf 100066832859176) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 178127595208773) (lf 8265145767599913156766) (lf 1153061708313116862))) (node (node (node (lf 1417373) (lf 3277117) (lf 1417373) (lf 1417373)) (node (lf 828761849185206420) (lf 136354072559706) (lf 828761849185206420) (lf 828761849185206420)) (lf 14027432133) (lf 62129454227529)) (node (node (lf 7895918115861830975622) (lf 3408241) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9150418326558640242840) (lf 1613973) (lf 69826572574823)) (node (node (lf 4228112407) (lf 10200743953) (lf 4228112407) (lf 4228112407)) (lf 9371810785588751548590) (lf 123709890977949) (lf 16712016057)) (node (node (lf 128105521160359) (lf 109963242962996) (lf 128105521160359) (lf 128105521160359)) (lf 56630687948871) (lf 15101321425) (lf 141304224686273))) (node (node (node (lf 927837191354318982) (lf 3424585) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 855785096552530070) (lf 138553901154406) (lf 855785096552530070) (lf 855785096552530070)) (lf 7449862223) (lf 136904835915977)) (node (node (lf 12416393367) (lf 3416479) (lf 12416393367) (lf 12416393367)) (lf 68723839311901) (lf 1761433) (lf 1144045712428351662)) (node (node (lf 53330676293663) (lf 14630469649) (lf 53330676293663) (lf 53330676293663)) (lf 106115691421857) (lf 53332690034767) (lf 141304224768189)) (node (node (lf 15906349229) (lf 125356540198966) (lf 15906349229) (lf 15906349229)) (lf 8486466157489704943750) (lf 1603340847951945796) (lf 3514795))) (node (node (node (lf 14161240211) (lf 3539287) (lf 14161240211) (lf 14161240211)) (lf 35737953542169) (lf 62128917192783) (lf 9150634525732254580904)) (node (node (lf 120409073901723) (lf 12080685108) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472861) (lf 1794139) (lf 141303419363505)) (node (node (lf 8265006124671624773776) (lf 92369177608216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9445602264933595480224) (lf 123710025195727) (lf 210015244632126)) (node (node (lf 106114751783081) (lf 17047175294) (lf 106114751783081) (lf 106114751783081)) (lf 14027399365) (lf 1892455) (lf 3293455))))))
set_option maxRecDepth 524288 in
private def p2477945 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xa5c10a823a9857121c3744c29890e1bca613c06f00d6065c0e44bf586222fd41bf4c25851e1cda611c52b09853086036806b009a247404b823f01d2086410a80c4983f14ac1cc84c2983b23343f188a5183a305c1204c1d923a23e4390821900160e5c1db83d30c0a25b260dc2190015306632c87b70e8120d606a883511d2203260bc2f112a1305610b895098270ccc4a84c1185e20d0a575caeb101d303e3a382ce981b058404280d0981705943f6c7ed0095302605184ca980f028c1254c0596f60faa601c3bd090e1ba4600c8bd152723a45494bff8d862e725fec2ad03a52fee0b385b497f322ac05187dd1072092a5fbc6c30c052b46038806f0f4a2b425fac2eb12a11fae3f5803097e71aec4b84bed8ab615845f64bf186460dfa5f7c28f12892fb628f896097d70ef42634be9929a0ca41c0486786462542184c8db10cd0c1e184803f060d2f9e24f852296231efc5f28af90d4a2c425f2c7730ee2155c5b34b6989222da25f1c07b01792f860cb81d095f30bfc57c4bdf888610fc2fa4bdd853209725eccbd917b71544354876e97b32c643b787710aa62be25ebc7990f3a0cb455c4ba187aa2e825eac449008a154c35a4bd387a6187431086cd03352ef65de8bd3134a190450d4bd38c9a18fc4d64bd18d9a1c525d7cbaf124226c44d2805f0c661b4c4d74baf97a2193431d8937175e296a5e8c92b143e017c31a86d314392f3e01a803700e21ad438b4bc7944a191c52c4bbd977a294a5e1cbc30d521aac5e34bcd8c4e004400989070c76191c488890f179717542fc4bc997861a9c3528bc78ff201145e2c2ff0ee52f0e3b7877105fa1fe25e0c01f01ad2efe26e8a34977b287c32389b097772eec50e8647135d2eee316862f13492ee63a1874514d6158451f47f98a921fe25dbc46f08c61c525dac3290e861e725d9c2fb04792ec61e5861c975f1b4c02f4bad8d9218725d5c55b0f012ea632d861e968f04a42248b46974f082c1bd4ba5874a17e25d1c20503a52186462886097431b2c30e4b9f83b601125cec3150efd2e6e157874097331f8c43a84c6972f1f8c4528604972b159c5c9c3150f012e462b38b5d171f2b5c2634b8d91a621e25c5c8e910e921060f981b08637012c18d87fd117621025c4c1870cd217da5c0c30306022e025c3c631170b0ef43004b8381220404040445588a61152580c2a516012e06352804496ff085c172823a911f0a9410583789003223c3ecc04b0fb220025bec4870b692dee45288e910b92de6080852896ef1b1c3be4b7582020b5a5b9c6a100892dc617d877290571f84415482591a620925b7caef113d2db61d885f496d71a9438b4b698d421c5a5b3c6a5168d2d961948b0696c71afc3004b61877a1812592c31d16492d7e0cb861e9667086c1998b3296bb159c3c04b5b88e61c525acc59916af1b4c3cc4b55879a18725a9c77d16a32bbc4484b4f83d2017a5a6c5b716971f6c44a445588aa1df25a4c00b012202025a3c6a700892d1654d88209687235c409c89b10252d065638890967f1b0c3044b3d906a2cee474884496731f6c4684b3791a2234c4234b358f02117c3bf4b338e960b42598c21b05d60b42597c5d709420eac596c411072d2cae360877c96530bec148837c964f0bc41684b258436097a591c2390bf52c865538604963f2a9c3014b1d842a0a5c12f4b1b835a209e3ee882696331aac0224b178cc22c56159874096271b243cd4b118aaa1dba46ec8df11b92c3e577882e961b0aa43a04a918e960c8c5484b0b8e8a148a584c5610f012c1e10a829104bd2c162c984d69607061c11d4b0184160e0a57fc49f0a72148a57ec2b30416074257dc69f0e2d2be617e804495ef0854149826095eb2bbc42e4af38d7e1cdc3bf8af1919a2bbe47488e695db2344575c8d311812ba62c884d695cf235439b4ae5843a002a571c7bb15c30a743a04adf8522098256ec7a90edd2b6e4148ad98fbe218a56bc87911a623b256ac2a90f8a1d0242cc8cb10b12b4e1488ace95a31b2438a4acf85f60e0a566c215052e0982565c7430f522b2617d8770958f23a44524ac5888a0112561c3b3097e090417c82f700892ac621d8ab09583219c46d8850957f17e42fb84470d46011255cc47315712af636a847300bd2aee34a868a916323a44584ab983da017a55bc7ab0f312ad635c8a46956706a445288e910412ac621e876e955f1c8c1638522955b1a3c5224aab8d9e1e943cc4aa9848e180c41c8aa7918a22aa552c3370b361e82551c1010a452a860518248953f12b4255800a8ff3151c02247ed8ff21f5e01887d70fd92a7635c8602953723a441a4a99919a2a5e3f188a50c052a563d1879a952722943004a91842e0b941684a8f878a2a3620b839695171fe40254a8991d22332543c1970c412a162ea8a4494e729cc50689d5150a29dc13c827b04ce268c4c38729150e2822539ca8913c6296c13a87370c4e29cc31b85f50762287a544ca8504ce09d4145828d050226e44cf89830e52277c543c187012e08fa542c7370c4e29cc31886490bea0ec450e4a83830e17e2540c9c90c62272a53fc28113a929f64ea8a7b8516267a53cca7713aa0a044dc4a7784de09d44de4a7594e6295452e862914c529ce5398a510c62294a539c62b0c7a296a538c10300020112537c00f00ea047c081804d0089) (ReplayFast.packedGroup 6 0x8f412082c1030e34863948968991332243894d1f842a312c3924d1592fa01c4037804f00a2345405c8c8d12da1b7c361877d11ce23a44488729197225a44b8869f0e253456026891d017a01e468f89510e421c6468a4d1f8e421c64027804d068a0d1c17582d498df31bc4a84d1d95a21e943d4873712e225545a6c8d1090e059c5a64d1b82ce16c468ccb4b0e6d345e6668ccf129a342e5da895495a3189c31b864912da2b444b84bb58f522ed2637c7431692342c637879c9a2b2c9c67c4d0b813a013448e831106460ccc4aa894d1a162574061855d09e613244ba887d04ea344e44d883b0491342e199804d123a137c26e80bd17c625d403c8cf90e860bc416a4cdd9136226266bc00902023132637c74b169200dc0198c6f1a161e8c3d587ad12f21e842ac8cd70e4233741684cd7893e1c9410b8cd69a1731bc3a58d0b059d3376288810119ba1c92685c975042e33e6395894899eb17d4308839698df00d4019876b12f231bc10b830f0f5e337a637c76b12f231bc3d68cde953f247447c8a9e98df1dac3a58b49006e00cc2ac849f18de1eac3d0872516ea3376028804f191a1b6a637c76b19be25e262dcc6f11212d26685894d1a26085466e8975052e316c67a8cf9169201440268035006613ac25e859f047a1d242878c8f0615344e685894d18b633d467c803500660c3c4a88d1184360ccc687c74b059d343627789589a172d244ae8c5b12aa33744ba855b0a56341a684c6910dd5341e27984eb128232144b24c5b99ea33744ba8c5b12e22d244ae855b0a56340c4a684f309de13ac4a0895912ca341663a8c9f890e327a681c7af00de01b41948d01853a0e0266eccf919a1316e67c897919ea316c3d58cde98b733e44bc8cf5169225742ad852b18b6255466e894d19a225d466d807100de1d0438a84f309de13ac15086b70d9225044ac8965128a25b40b383bd0c7616c45a0860099bb14ac5a4895d19ea33e462d895512f2156c66f8cdd0d9225b427984ef09d625044ac89650146059c1de85b1099a33fe5c5889099bb01c40378037006a1c5438986650d69316e4bc806f00da337462d82a919bd33f6397897899f7086c16b4cf996920144026854319ef15342cf4cf59692014402685a50a72169a679c6bf0ef933c6632897099df32ac30347db91da1f6c41b824a99db1df4675c6e919d3239c673c8e911793396348897099c7085c1684ce185a62542668c72712f1333613d8ccc96932d24668897909ba337e393897499bb335c4bc4cdb8cca3366396896899af1cbc4a44cd180a201342a1854d0b45332635c860099471a342ef4b49969231e626e89748fbf1f7c44c4c1d86221adc3cd4b49806600dc2c385910ab21d0c24e806f00da014448e88f90e521cac4b4894919a225345a487a905f60e0c63c8ca30ee2335c114822b0432106c0058737075630725a4c591006600dc2c3855919a233243a1849d00a2013c026891d11f22d243b3876d0836335c390821704320cf4005879b07561b6c1e9839699af247447c87250bae17a40058cd5812209025a4c4d1006600dc2c385910ab21d0c2c8849d00a2013401b8033083633545a4810705e2334c3c8877099ab127448e88f90e42086400583ab099e0e5a5a4c91d11f21c942eb8b4899a7085c1674cd18e861274026891d006623e410a87250bae002c04880b90102041c19982f1059d333e1468ccd89be2502664c033006e161c2c885591992312426e8c3d92ea1cac61e4ccb8e622522664c033006e161c2c885590d3e25a426e8c42998f0aec04b82c0998b324439247dd91561f7441c82469987139c4a04cc180e201bc38a87670e2132fe038806f0f6e32f632c87148fc71f8c4664cbb91221f8e3f188e718c932e624385ac996f0c5465acb931967091c658c8ed195f234c41b4cad8f06180c655c8ed1953234c4544ca795f625a2652c06f00da013c0268ad3068e0dfa651c06f00da099c13a8acf12a92b4e037806d15a5328624384c7193f21d43f188910b591f7e61487df118d327601a88f90315326e0518c9998ea325e1258c9590fa324e44d883a992300242ed4c8f86660b5a646c91d11f217640054c8b8e2a1c5c364869f12da18ac4b44c798c4e01c4037806d05f60e0c1bf82a50f2e251438a8c7897d301bc036826704f62fa2644c76d06fd2d2e5a588d0990f0c541264c858146059c2648c8390ea1f8c44885b09903059c2d84c7f9716233263ecaa11299304e609894c98f70a5c4a64c798c9625c263bc94d18eb028c2644c738e5625d2638c0a318df1f8c43a84c8982b30543924c6d83e61baa635c07100de00dc01a87b70efa1ad435b871098d31adc3004c6785422f82632c6bb0ef9318e35b877c98c31c4438a87b70d69317e2a1851e98bb0a841304c5b90ce0e0262cc22505b21dd261fcc3f1869315e1568740989f2e144b64c3f987e313c25e8c4b0ee531563138659187225b2629c7450a7a1dca627cc4b189d31460b38b7c989f30fc2ee8037006a1ca44ba87b70d6212f43ba4c4d883214a2625c74712a131263a187a50ee1311e3a187a50edd31163a1876e98871ca44ba4c418bb61c9261fcc350e6230f660b8948909b23cc1aa87e18fc2213261dc62716c130e61de8c378d86180261ac72d12f130ce2b3877c9863059c00f828901ad30be3a5879a985b)) (q (ReplayFast.packedGroup 6 0x31f266cc6df0e2132362b386c3171e30ca63bc1f30de522ae43c896d09de25643198d3f077a0d2c29c8965090e13cc4a0852b115631ae3198c1b877a3322455c8a5115623a4462889110ba21ec1f784cb019216da48ec8f9123a306a44cc21b0e4921e601b805116920d2c43c871f0e32323466b895090f334e44bc88790ca6336243ccd3912f234fc1a5852b10f2172c4b284af09e6250463b87ab0f8a25f44aa856702ce16c444c889b11e21cbc6358b93129225344a8874d1a8921e669c887918ed228e46988a298ef00dc01a8d390d6625e425d85f519b121e63a0834b00e201bc38a86c912fa357c69f806f00e21c5435b89790ace1df4279872f11da25044a488d3052e21e463b4d65871a1062649c8ed101f234c407483d907a213c4798d5090c7324c4314d3f9a7e25d46b1c4dd12b93586469885e9abf14e44b24d5d8d861dfa6adccaf04913566048823c9aaf213c41e4d558c0625b26a9c3b7013a135a6a8c6bb0efd353e17582ce9a9b061c0e44d4b809a00cc6a4c07d0205351e47c891d00152b9647c891d15c935162ea8d409a8700241e980bd09ad350610a87249a7f34e46684d3d91f2247460d87249a770ac41bc4d398a860d2a69bc7a50d92347a69acaa710f534ce11087249a631b0c3be4d2f85e20cf2696cd1d10912fd6037806d17e934ae2b08c649a5332ac3be4d278d6e1dfa692cc7f0e6d33b635d8cec9a470edc2634d1f8e861e6268ec8c51185345e3198b849a270ef424383ea9a17013c02885d50db5341e34f807100de1edc678c6650e2d332e54c87369983007c0d843e38baa061c32b85f886970d2c1f184eb12e9329e35f83bd19472e3c3be4c89814609cc63a8c6f862a3156689887c959f01bc03682a9159d0f8e1f1834a989f195c2fa47fb8ff6012a569c6b70d92313a568c3bd09952a2632885f490cf0a3413d828712aa2534569894887c71c9c2a68978869725845a4806d00d600cc01b852b12ca156425e8c6f10ce03a426f84f109e6099c4ae895912ea15741a5897d15a21cdc3a188d111a6225465c89710f4a32243cc434b89e625d426f895d0aba13c44ac80c70a560d2c1f1897111cf1924450cd1919710f8e295855d11422d7409f877d0d6e018466086270e6e233c46688df11d2220c43a8503098e115c1de804b12da1ff41f188bb0f7e202c4aa8b93014d228647688e711a623a443c88d11122131c39b83e50b590f8e038806f1512189c328873712d2233c46888cd11be234c47488a1112a23b443a85ad0efa131c1f186b719461c4a544c07100de1c5c38a869f0d6e25a43be864310db239c544873690cf25946378b4900e201bc295894110da25d427784dd12b225742ae886712fa329c3db8c550cb21c5c3b08cca98ab25f44b683bd098e21ec46288ab19e231546604cf1809e014436f4ce18e7e0e02665c7b70aba01c4037852b197e196435b87410e2e1a7c3b689691996253463a887710fa237c44d888311e214143c380eb06223382665c2971995329e4be855d12e232962438cbb0b59219e3a187a310ce1e72645c3bd1827131c43d88c511561802433c86709ba25746838c1299131adc038806f0d9225b41de84c710f6231445586010c4e18b46534be98d3e312257dc07100de189c645486d90da25f44a084bb12ca2d24037806d0a562bec4b88cf11912136c4ae855d194a1cac4698949112a16c40b389550f522fa417d87370706192c152894499e31d0c4688cf111a6257444a84db12b2345c2438d1d0b6e1e740b3886790ce255257dc86d12fa1d0c4a084af12ca2d2429587a515f6235446288ab19e2257426d895909ae1e6456883b70d6e1b24300896c99e32334474887511a2234c44a855d18ea16c44a681671a152bee3d28b4900e201bc644872912d2199c57d4c898e66256427e8ad11a2e1cda436c94109762594295856110da136c4ac8c8911a6234439589491a3e226444d88f119e1347e037806d197216c44b8816712aa1efc17d83831602099c4a28d158c9e1cda678c5611912234c468877d0d6e33c466086270e6e1ca414789690cd22512644c07100de01b4295889511da32e42d8877d0f0225c40b386b7062225543df8c8890db25942b087331282257427e83e1194a234c44a88ed10d93296038806b10f2234426383b7080e189c39b8729051e25a4337894490db158403085b10b5a057422a804b0fee236c4368ca5119e237c4418503084631942444ca58b62059c4aa85ad16ba0c443be806f00da1cac68a8949129a0bec13d837f0e6e1efc371897098df0274637897d194a0d2e2b080610a56031c26f84f109e625744ac8975099221dc43a887d11be23a444d8883112223344788505197216c42d68b5d0efa25c4085813508aa1adc660804b0c4e1ff439b88bb0696207c0b44ca598de25f42b0809d009a24742958941194a257406184c910ea21f4474889b112223c468a897500de01b45ae85b10622059c4aa87bb1a013456037806d16ba16c4395831102ce25244aa82fb05220de2652c94112fa12ec257852b09b613744ac8975194a1dac3b38d1f12aa345467c4d1f80de01b43df89710c9232e444a889911a6226c46888f10e6e1e04133831106f134566678d1b0e52189c32789690bfa061c4a24ca592ea013448e852b1a2a1cac4a48d1f17c61c943a38765194a) (ReplayFast.packedGroup 6 0x335e5ec899f04e625fa5ecc28904e2260a5e9ca450a5e28e25e4c98d0146276a598c21909461c92593c0b904bd2bce435852f11b524de10c8936927b088400b801904c524ee00d80190c4924e631489ae926f0244499c23f047a24c60ed818c925f059c144835a925b230c379492b8f7e37b2494c7c117b1249e2ec8bd2924b18c45794923894e350a490c74d19ad247e3a28bc8923718a45b1400b9226002a48bc909123d242e482891a91d3240447448df922e237a46dc90d11b5232e48a88ca9177246445d489b920e226a446c8ff1119221e47d88869107243c441488191fa220243ec90310f921ae485886a91ef1d1c59348f5863a2cc202fc8f900bd210e47b8842802b003400a402b801a00aa013c00d004d00a600680288043018c010402380c6008a02fc8f500bd001e003805e800b001402f400b926e002a48fc92d0015246e494800a91d3249400548df9276002a46dc9310015232e49c800a917724f4005489b9256002a446c9230015221e48f800a910724cc00548819242002a43ec927001521ae497800a9087246c005405580aa002a029c0530015006e00d800a803300640054015802a002a02bc0570015005e00b800a8063210c018404b911a012a434c88d10d11fd645d87f48fe322ec3f84805919620123f4c8cb0fd1202646d8808909f237c441481991d2220208dc84f02352056427881488c3226c23047ff9136221a3fec89b10f9118643584608237206408d404b8ffe012a3fac7fd009500c63fa80308fe31fc40184df58c6225c448986270c7226c40c38637143e0ec42fc871f0bae24dc005809109861c84120812f0bfa077c22480449587004c5614cf58bb233d25e9c00717a52d1e0368b469b1b006c6c64cc580fa33126a1c0071a85335e2568cd697af006c5eb4bc98f7e2f225c0c69f1701303613f8c0c970f1ae45c34df38e8e1dca6c0c29b1b012c9e10b8b2695f71e9457d4b318e8e2cc255ec01b157907de03381f682d301940b4416d80ca05b20b5c06502d507d603381f495571d0c555448b80d2122a244c06909112abe38e8aae9be31eec6f44dab85522dfa6ccc2a51b312b3e3dd8ace9af701c46bd4be3802e2f8a24cc07109310f7e00d83de87af006c1eb43db80360f6a1eec01b07b90f6600d83d8805700540154aa58e962a9224dc071093512560388494892f01c424b409b801e026a107c06f041d0836037820c842701bc109417b80da05ea013c015004d0606036818080530054014417d80da05f255cc01b157102f600b80bc817f005c05f40c3802e030a060c0170181066e00c819a818b005c062421180de08420bfc06d02fd067e00c819e834300640d0419d803206721dac013076906460088190831b00440c6418f8022063a0c5c011031535fe0368daa9adb10e46b64d7d9afe35f26f0c21b1b29234e0b3827f06a9234646888d30d7637826f7cce90efd37b63a382eb168e0e0a6f5c47508ce1c52234c70f08d21c5a6f4c7471b81379e35d8de5848e32c43bf4de38d761ba26f0c8ed0efd377e1368aa098fb18a463e4ddd8d9230ba462c15105ad22de46288b69bb706140e94dd985663692418c8d3106122ce46f88b29baf04741be4dd582a20b425a3c771168e1dca6e9c68d0dd5374623c85b49b9f0e7c1f847f3806222343f94dcd8ade131a6e5c4871b9333ac6194dc783e2074a461c8c3118a225a6e2c0a304da092c64a84cc90bf234c42f83ee9b8705dc1bf48539196214a6e0c2eb0ee136fe1db861c9b7b30cc6ddcce90dd51fbe3f780309b7314ac2d84db78ace31926dacad718e936ce21e86b29b630bac6074daf8b221e826d6c80d01a936ae0a2811d02f936a63a682d69b4f19cc3a04da58cda1d026d1cd831b4322943014ce78dd2229667388a49b3f34a463e48a98c5222a26cec7c909261c526cdc8ed0ef936660c38b7e9b2f0ebc2fa4b7385ca0de23fbc04b0fee1f92357c6a316e51ab635680430d5d331603f8cc490af236c42b4d95832e0972454c8d31152180a6c9c64118d93646020803f0d61315624f85430ee62cee5f3851f03be048455880448683028c62a8c08867f0d0402c833e90eb09cc0b38c7506aa2cec43a45798af21e026c7c0d301a2059c4d5801f143136361eb846508e61c426c5c5570aaa01122a8c5510aa60112228c5650b6a11442634d8986e60d8412e4d878082010c1824d8582ae0d0a6c1c4870d7218cc34886e89b030c9c058825e9aff1d243a689fe9afb290c3a589f09af7110c24a4d2f85f634ba6bcc67318ad2d3e00c8b4e9aef1b446bac3350f3535ce33285fc9ae324e402f4d6f82a6135a1c9c5230a4a0e4c20c49358242149a488c9351222002a3fbc8db0fed35b61c384189ad728fc6b4c4ef142d359e007812b16cd2e064878b81138d357e00780130985336e3d0879906461f52646c837164334844ba480b96422352053c04b014e1ff445d880a98fb1afc3014bcf91b61fdc0254ad38666099241bc34b0a8620da455c7bb159e252243cc7a31a3d20de4558971069614e44b2849f12f234fc43c896d169214ac25e84f309de25044ac8cdb077a20dc646897c906f25e4038806f009e01343a487ab156e1e743a0871706222f3c346883711a623843ac872f05b225241548297067a085c39285e9048120de133883711522b4c31d89450542))) (q (q (ReplayFast.packedGroup 6 0xc000855b0ace157448c886b0f4621e43ce8f5903da29c419b82c91eca017a538c8790e3a1e8c3ce81ed0e4623e401d8039007a3d6c19d805f14e23d9623785289eb71c743d1879d1ec221e40f68f5b067a3d8e02d86da9ec30c8c4814f579eaa14ac48689090006000427784f3120e221c7ab872d121d3d6e3d58f5a9ebf0c8c3d7879c9ebb3d045f54f598e3a1c8c001803d0ab6159c48c87990f3a1b4c36a8f589eb71c743918003007a2adc3ce86d10d9e3d6620c805f029e14a27abc71d0e42004c0018001002217e42fd86530cda189c33287390d1a2444440800b077a007c24383ef10c2358444b88c119721ba42ad85670d6e1e6448c4f558e46357a7a9c21712053d4610d89029e9f11b42934f4d842e21f27a5c00105f60bac1104f498146092441d87fd18e9170e0c0817b0b8605243ce4f4786021dcc3bb871d03ba08ea7a2c09704791ad6020803f0d693d0e2658f419a6a181279fc3bd0c76007c3028f3d96f60fba126c0a3077a18ec00f8c0910f621fc41388151aae06bc06a834d04993b7e76f83ee9e770c041818044958b1dc43b7830106062b125cfc7710ede17dc0978b9e9e730bcc17a8d8b008a111c3b74f37926a150c3b9876f05e60bd422380449e6b03e42934f338146266a798c72f14d93cbe76182d69e5b061c2fb4f2b83e6192c3784f2985be05841ad4f2784920c4c5e74f25852e2b3412e8073066202fa1cec4250739370638e8dc09e47259400288da9e430a5c12e41438fae050a78fc8a50dd511762cc86d30f4102f60a680bc828711740a18a8a9e3b065c15081ce9d671f147594f1b8bde17c42254f19800e005a78bc3b315113c56034806307e2255a789c5730ef93c461cc8ee69e1f15bc5154f0d80e6026a785c7bd0ee5328e36083b919453c2631e89ac9e0f0354782c81510fd20060eb820e8af720042bd4f038aa61dca780c5890b0a3a1277fc06900ce1bc258cc6a916312d562ea8b549dfb11741f74efb850a09f45074e71890e32e473885b50a6a3b6a77cc39f10a61fba77bc28902ce0d6277ac38708720ed2779cec309853ade32a8eb69de31f5c0af8a8a9ddf1fa43f74eed9dbe0faa775c48508661ba2774c165023216c2773c08309853b962ea868099df127424f8e3896ef1b1c1dd8cef16ed3b8e26f895a9dc301a47194edf9716217276ec81911213b6e0ae87ec9db3381c2934ed788d61062763cec70a3d3b562568ed3843a1c92768c6510baa1a7c2fb4ecf890e32e408a85b49d9b120c34986e89d97007c1f64ec99d86149a763c1510a4d05a60b487f5103d10b62da842d0b613b160cc86249d87047c03a809a9d83007c1e1c3c307dd3afe50087bf143d2d5632a8b5488f711ec1dc83ee9d7b189c32286390c9e271c4e48eb7137d3aee0b383549d732524002800711193ade2ea8b6c9d573aac4cb4eb599ba16c2738c5331ce13ace3328ae09d631b0c52e4eaf903a2a2c0b48ead88f616d2755c56709be28c2754c4dd1d4f13cc4c54ea58e42187a751c3b10bf93a8631b89ae91171d142a1876f0ee6127c4458b3a9d3f272c35f89c89d3b1d143b987710d561fe274dc5d50bed3a660b389809d2f196c5aa4e958baa1b0c5234e938d762922748c3d51d093a3e031806703613a3635d8a529d171aec5064e898cca1d02743c14b06fd3a16003800500313a0e00f83f09cff175432885f698ab0f4c27e469b8d361214374488b85fe2be455884470a4e39fc26145378062222c29b4b3b8e8a1dcc59d876e926b1d142a187730ede077c24f8d5f18aa24d43548045024204ac29384c31d0311b46b649358e8a150c3b9876f03be127c6af8c55126a04ac0228ab10a4e39fe03a8e06926b077c24f85431abe1d1426184ef088e0ed40228387126939f60ed818a9cf7194c5e54ced8d1e121c6764de3890e378a73cc96b0fd939de3278a1a9ceb1fac739c52d1ce312042d64e6f8bf217d40ee818a9cdb1a7c3864e6b97be1252734c1f306a5399e059825e9ccb07cc4974e5d8ca6199472e848714b5398e56b877c9cc32d744698e5f8fc223ca72ec6530cd6287272dc8eb0ef9396623983d69caf1754329861c9cab19444e44e5389420eac1cb4e518baa17d2727c72104bd393632c87409c9720143f74e4980d201942da4e47948a28ac2ae8a3892c32584003800510d539166ab824681db04dc08580ec9c8705a43f8881e9c83270c2ae89c09c7f38fc1458281133938fe4d18285137938ee71d8279050a26e271dc99d04de267a71cce391c7628dc71ec56f145138ee2b08567144d38e65278a350aba290a5dccbb9149538de525852f147d38d62cc859b000d38ce242847f0fd938c61ff84030e2138be39388ca9c5b026417c823c9c57028c2664e299c52267c14789829c5309ec13c897e9c4f1a544ef4e2582a20412711ca4f0a5e290a710c14b02f9387e35780451c3b0ecc2fd4e1b8cb6187270cc6451a35385e238846d072d385602980570b3d384e4ca89931b062622708c1550185383e23384989c1b11c41ef4e0b8d2a2962704c6b90d15381e0a88102987f30fc4b44e0593d62e4c4e94e038d221a545294e01890e007c1f74dff80b216922d0c011001e08fa2cec5a100b616726fec05700a616926fdc155017d37e60aa80c49bef176430e4ded8c82192c52a4d43831a090a015c06b0055) (ReplayFast.packedGroup 6 0x29c40078011047e0ab444088c5001607cc157888704820b647d989010146092441c8caf104e211c1a88167121a13d44838bcd198123164628919000600047b08d5b0ace3ef26adc00d120a240418a80030002357c47f8a71001e004411f82af110e090416c8fb3172623b44798b8d0fc20d540b3890d09c231d448448c594e2003c0088d5f11fe08fc39e80030002356c188887d0e9630bc3ce88c51ef5356e00180011ec2000c0008fbb1222357c47f8a71001e004411f82af110e0ab44408fb3001a24144808d5b121a13d412689069ab7000c00089011abe23fc538800f002208fc7d982af110e028c6ad4fbb9f763ef6275890c9f7724047d98a71001e00446af88ff047e1374484800300020abc44380a30e7a3eec6adcd5b108e090416c800d1d7624127ddc00300020c446ee887c9f7329c400780111f6b0bc412049038002000c480800d120a21f418a89190e961eb44814fb39abe23fc53882670b413ec61238caf11da2e527cec1f31f0f121c3784d5f9f3a357c7c34f9d8002000c7ce4faf866a0b3a7d6c0ff05ad3eae32e861e9f530cd416b4fa59dde0082481ca710072000c00083110f3a21f42c089029ec709a418980a504913ab62bb83b9098d38963a387749abf000c0008f9d0002000c6af8f3e8077000c000803b15e515962b28eac9abf00040018f61001a2414275890d120209a45388039000600040518d5f10d6157464484c9123221fc3d187431aae0924188879d10fa240e71282d691f71dc43a3887c801b3eec48a84eb120600040018fb111be3eec48a800d123224044868001000623ec7b0c4dd122d23ee17587470f761dcc2958001000600446d5888d1f0e159c3a38a710006000413680a31abe21ac264887710fe355c124884f11f53d2e54d88909e93066c3124e2f8d8a2f3a6fcc319013e09226afc013001e33de2a18ba7893e130a47ec5610f0223ee282831101d60b4241fc7f1107d052e3df8ba68077127c6af400d9ec20004001800d11be00ec71787af185e240a006c03b0e861ea43cd814b000200ec7a58df912023d247d9891500063ee4446826d11f633dc3d48fb511fa2c5c133800d00220cac0d0836903913d26480803b029600040018f491ec6232a7a4cf4b12121ea43a1855b0f360c447a48f8789e623ea7a5c7a90e863d2a7b1c00100063ea20a5c03b02963d843cf414b8002000c0a5888d0f523cfe39788de91f30294264414b94e2003c008823f0482052c1ae879e807700ec47f8a71001e004412082e512050b863f8883f05c1052e538800f002208fc1b9824080772404001800100763e947ce832d000600043d7879d0ab6166c0aa814b121233dc4438c7510fe355c0518003000223e4446826d049533de007800d056a03a247cca71001e00447d7405f80b23d8a01dc90100be0174368832b0daa3e9401d8f86807b121c79f403b8006000453888f90076004c007803d1f5a3eac38f879d1f7a1acc6a78fb9111a1cac48a84dd098624d467b4fbd8006000453888f91f7624547d888df1a9e1dbc2a6893509ba167a7ddc00300021c9c7d488de9f57000c00089111f5a1adc01d8013007a00447d58a710026000c00080111f721c942fc888d0c4e1cac48a8dd911023ed430188af1aae1274279824b1212028c4434fa99f723e227c3c0030002243c7c38fa91f4f1ca44654f8780be1b54001805d1f4a176c4878f87093e12742cf872909d624527c3ca710e49017e01d8013007a004402f86cf1f4e3e1c38c87431f553e1e538803b007a3eb47c386b31206353e1918d4e9f7329c400780111f6f0bec1204fb394e2099c1378fb29f6b29c4133826b1f67168447f4f87800600047d888df1f0e1dc27d8ca71001e004439389150e5e23fc7d7c2a9047d3eb600180010f521ebc7cc4fab8d6617ea7d3c05f08ea3e9c48a8fa98f5e3e947b0879c9f4f1ca44874fa58e96240a7d1c2e5059d3e8628f8af297af079c10743538f522f5a089c35902260d4a7cfc7a71a3d3e7639588ca9f371ea43b84f999f1a232a651c57719453e5e38e83230f6a3e562c0879c9f27157465c4f918f821dca7c7c8e9043621f27c6c72711bd357e2958d5e9f172a6c1234f53862a091a538c003000229c44658f531f131cac4464f8785d6240a7c2c8d51f072a9c5fb4f8182ae05441694f7f8b162aaa7bec20b03a53dee36886cf00bd3de656c884a9eef1c847bac61d1ee71884366819a9ee3209c0d44f6f807600340088f69839e074c0f182109eb707cc78f86029eaf209c7aac1f3035129c626e8a709e971e6c2cd85990656017a538c4eb14e132962b78b9294e33da47ad89191212243400080031eae237c5388f550a5613bc27989071e9632944888f6d97d62e344768d30994b29c400180011eda1964652800a9edb29c4390800300021d0430e87b70d6e002c7a8c77d16a232e27a5c9090002000c7ab88df1eb624644438f69121a29c41ed8f510e3a00ec001803d00022404644890b0f763d2c3a087710ca619643584f6b8e6222327adcf5b1ed3099c48489030436240400080031eae237c4868a7109e6326c4434f679aae092a7adc9091206086c480800100063d5c46f8217111a24345388f5b122213bc2798907110e3d961de8dc49eb700040018f5711be1e8c3a08903042e22343298f598e62243a538c71d0e46)) (q (ReplayFast.packedGroup 6 0x438e805300ae351c5888fcd1216236c7a6876f0eea311c3db82d91176232c7c787091fb6169426f8887051a059c1aa884515de2eaa7edc71d0e46148c5578f778242040a384c0011a8e1c74588890b11763e3c46d80190036005443585610f0223b459c872b1e8e223431382150e1208b411381cf1eee220c31589109f1f0c547c74f4d8002351c38e8fdb17ca3d343db888311961c247c44fdb8002351c6c582f310f93d367a68f6a9fb3244435b86248e13000438e87210d3e3f3c6c585570602062455f8be50e1207827e7c0010e3a1c8c3ba8f3b045e0ecc2614fcd8e3a3f262a687bd0edd3f1e0008723002e006c26b84df09b6156c4438c5111353d1e39b87270e56237c44688f7042a242c13a88e891ef23dc43e4c0f80023f1a47dc621122123de00088fb11ee1eec46582fb1a8e085c3a3823d181e1dd416a811f1f99303e0008747042e014c0968543020a0b5247dc8f705f60d9c43e8217181d23de0008fcf05f6015447b8f47054a083c0ec88fa9e8f000447b8fcf05f601546a38f471f921c743b881d90892083c02286b1025a061c1214fc98002351c11d81d51b153d1e00088f71f9e0bec02a87731e8e1c74107823b03862c540c38adf9f96232a47bc00105f6014c00c801700aa23dc7e487730e3a2b7c7eb4fc98002006400b8fc91fb208541304fd980020bec7e483831a8e3f6447b8fcf00a601547eb87711632112435881dd0486025c7ef4fc980020bec47b805300aa0aa414888cb1fae3f227ecc00111ee0bec029805506ca0e0c154829111963f5c5b88fc99f921dc27ebc7431fad0d9617d8365025204943b98fd38e3a08f247bc2fb06f60dfc15482a711963f4c08e88f710f93f4e00082fb00a6351c0be8fcd0a9a1dda7e7c00105f6014c02a87bf1f9e3f4c15382911fb600fc35387771fb20dfc7efc54d02f93f6e0008fcf05220a947e987bf05f6014c02a8d471fb61ddc3b98b670d3e1c743a18747031a0d1c1208fdd824a0dfa7edc0011a8e362a7eccc490ee23f5e3a383469fab04a40be4fd380023f3c6a3891f0f7e014c1b1887d0e8e23dc5b88fd1824604127e7c0011a8e1efc17d80530032005c02a8fcf0416082447d800116ce1a7c0c68d43047604b438e87729f9f00043df82fb12560dec1c18fcf168e2d9c38e812504793f3e62487710e3a09841a34d4d854a35327e4cf4d0002351c7e48fcd96323f2e39488829f931d843b6812305aa21f27e3c6b70d7e24ec4884fc5847a0904156818c9f870a4c0c64c458ace16b247fc7a71889168614c831d1bc100ee14c8262801f028c068400d8176097a001c7a50f35000600788ff0002000c2d0800d052e00ea7e0c14d017d3efe2b78c649eb319745af400f801e3d627dec55d098d3eee1ec84d69f7302ec1324fb3863a36c23e5c37d06f21c243e54f7b8ade13227b7c48d0e193d8604e831104bd3c762d88e7b912a357e41281ac99831b0c6094a71866630ba48ac3170fd9244e2b78780921f1d0c3d2879c921b1574264403b8076232a2d0c00f121e000400185a11ed524263d78740920f1eec3a045a194e21682482c6611e3924060cb8d950072072237ec13902761e0214dc46f083100e60f2821080271e8437e879c80230a6c0598b24801f004c008803b122a330400789130d3e35ca007c003000200ec48a80391222330400980110dc21ae400785fd0d1a241c3a087bb120a3dbc4808880920f0044009800f0bfa1a3400180010076245401c89110d720034150829d11022414480c63503e62404375400f8076245401c80030002244435c800d0c4e19b43358881120e003c14e890503e6240437884871f79003e01d89150072003c33689190cd6241c00180010c4e24440068a7104c2027448684e712120ef46648a959a6a132a486c1531219240600080030076245401c800f0622244435c800d117a2bbc43e8333120124660f4819c8073004c0088e7a801f00e448286e1198200ec48a800d0026000c000801112221ae400785fd0bf21a3438c8d5f12320a847b749198006000448886b9110206740f9863503d61bac4608ca917ee2a5448c4d5f8002000c0068a7104ba099413382a305420274443888103e618d437588c1101e000c0008d5f003e3cfe277889a9abf03540b38fbc801f33040018001122200e401d8915001a29c4336866b1102003c0ce873f04b92436000890c801f241400089070c4e00345388059001e097413282a3121b137405f400f8002000c007888d04fa07cc00681eb121a357c1518887003e06bc4108ac717ee246475ac7430f35357e0068a711abe097a486c6b90f721e8c4868919090e2fdc45286f09abf027426e89091ab70ef47a140399982003401d891514e200e4000829d0f76097412f8da50e82194c0ce805903c60e0406d80bf09c205f2660c001000600ec48a800f179b3cfc446400f801a29c40078011052e08fa481cd51001524063bf89188077000c000872b007523160ce826490731ecc194879a86a316dc2298488801b000c000800d1196357c01dc8ff10fa3ee47c6400d9f66357c47f800d120a2404538800f00060004008823f04820ab4157873d05b2220444388c5001607cc1a88311062a240c43e8919121a3ee43a5816711be1e741ad803b0ab63ad44254351800600047b0800d120a000c0008d5f11fe) (ReplayFast.packedGroup 6 0x17544b686b90c66342c41b8719207e25e43d1876f0f361dcc34685e10dd21d0446088c706ba32a466e8955183616d44ae8167198540fe3198d83118232a460d8d6297db40f44b884e112ca30fc4b485d512da1ae4319803700a2175c20c883717da40ee3be902591da32a45fb44e1987e25a42ea896d207a25c435c8633006e01442eb8419106e1c7c38c804f009a13844ae903b077a304c2e087ad0a3e40944be503d987e25a42ea8665207a179c68389790bae351c41b804f009a0144810871f0122130a81ec07100de013c02887110e2e1eac36f503b906e01c403684e10ba6257481bc55b191530fe2ee8837006e30fc81b503985b2089281bc71f09de40b42615035982e1dd25f6c71f0e322fb2819c1010a4d40c60d081cca05f3684378502d87160ed25f8c06f00da2fc2815c7311d7140a63198c8aa04f0e2c7a650258ade2582811c38106460c32810c72f1d71407e2518d469d5b2e2c756501d9842250280dc3bd0d862a4a80cc745006a00dc3ba8be714de0bc47615017894640562508d4696e701bc0368b72a0270c74808811f05994046148823ca01f082c387500d8ce6402e1508740a0130bc466950078d1e1a2a802cbf713fd400e130891904bd3ff611f823b02563ff2800c21704763ffe17682ef00893ff60ef80449ff7087c4744ff98ffe23c27fbc4ad0b2603f42914ff5889204bc0224ff3842e3d127f8c1e30e213fbe7f587470aa615445888fed85e61dc27f5c7470ee61dbc17a8b109fd31a4c205868a9fcf1dcc3bb871b0e3a130c2f982409fcb0cb43ce4fe38f521d0c7f0c6d51fb70cac3cd4fd98f5e2c5a7e7c94d000a001c4744fc78bae23a27d3c6310c9627841f1899e9f1f1efc10587169e9f024404c81049e8f127c7a78be69e7725040038005110d3ce613482469e6f04ac04d4f19937e272c47d89c09e031e746fd8264958b00d4019832906660c12000c00115893a760008f369d23000479c4e8580023cea70fc0011e0138560008f189633000458c4b9f80022e7a59dc001167537f60008e9c9b1700047484be580023a12445c00111152f560008e1e80ab000402a4bc3800237f2029c00100a5005e000801680af000402b40198002006200dc001003524ee000893a968f00045a3492b800224aa5b3c0011b151abe00086ae8aa300042a84b4b80022f925a0c00117a92c460008b6695f300045884abf80022f0a494c001125124f60008af8923f000448f47f980021fe248dc001157d011600080448e1304bc09182d28b47168c441870909de3e9a384c0010032006c3908b4b0c4224442d18883127a1c7444d87090ee6385446584dd09e613ac3db87bb0f46245c44388db0016242c45d83bd090e059c2b3891b168216d2384c723127a1c242d18f4d0986220c095822f013613cc7d34b4b8b4624f4384871d0e463d1c27784f30e723d343b984c302562d2a7a6c44707693d1e4658e158b463f2a47dc6330d72322a2d1c001127a1c8c2d188cb09de226c26e89170e121a7c0058d4716321aac39080190036015400a84eb11b6121c47d84c3073217b431089110c660ef4607cc05199123ee38e8721097e026409587730f761cf439c821103a239ba2d1c00100ae1c2435484191a8e2c6449e871d0e46303c2d184db076213a42618e15023e149a2d1c001113624f4384869f001623ec34687230e42006400d8f4711aa347455385a3098617b43108911170e1ae448b86e909b2121c46d45a3800224f438486a90d3e002c47d8f4711ae3374607873300ae10646a38b190e3a1c8c029811f012a04ac29387730b82236c27e85a31f8e1ea44854c0f800224f4384869f001623ec6a38b190e461c8400c80170036135c48b8f4d11363d1c46a8aa7170e244431085ed181d3d3639183b1098602647c44c0f8986000447d80170e46006c26b89171e8e23345778733127a1c74390812b012a047c3b984fd16161e9c43588bb181e3b662b7877c9c6713c404d4b4b845e026a49ec0010e12351c6c586ab11063e9c79f80010e12351c6c586ab11061d9c38e876d17ca002c2a688db0a8621ac295868d0c7e24f448b855d0002121c3908019003616b444a8897171a34745f58fd90dd124f60008723002e006c26b84dd0ab6232c65c8b4b1e8d1c260008723002e006c384800b127a14ac2a688db1db2232c47d8f4711ae3374719891709ae136c2ad8cb9113538ce76c88cb0e12002c47d893d0a9a236c7a388d719ba23345c5854310d614ac421855d121a32e42d885ad113604dc278888702c638ca76cc4dd122e3cfc000893d0a8621ac2a688db0aba14ac384800b0e42006400d84871972225444b8b8d1a3a2fac48886210c4a189c32986b70dd21a3c441493d80021c24005871d0e461c8400b801b0ede1dd449e890b1db221ac7e787a30f7222ec7a688db181e3e3c26b85610f06245c4768b8d09de226c26380010e42006400d83bd12221ce43104fcf9196351c39488831f9e3e227e6c1d7042123ee00087210032006c313863111f53b66000871d0ede1dd40298fdb0b820004029871d0eea3f6c3b7893d0e121c8c6a38f4d0f46232c7e684c31fc23f7c79d830308723b627f0c0010e3a1c8c17982c705ea149c21c80449fbf3e244654fcd845e3e227a6c00100a6015c3e984dd0b4924f600082fb06c20dcc175893c8e13)))) (q (q (q (ReplayFast.packedGroup 6 0x1c943be88f119ba2c6c2d84c93928a22ac4b484ef12b2250400f895d106e219c4b2835d009a00241d584a1017e39bc2618b1d01060c4406b8c9316b931ee42f8627128a2e644b684ef12b219344b88cbd12fa0914788835d009e31ec35b907a9e23219c4b285671ac531ee4a2885f173225b427789590c9a25c465e897d0efa23b45c684f309ba250463a895c973318e431d8d0d12e9217e42f8cde963714bc4a8874d12c1217e4a288ab12d20d7402784dd12ba217c4b6865316360edc310819b115625a4329835d0c3a1adc433896509de25642798941003e2e644be9081186625c44768eb3104a255414481ac973332f4681897112aa0a248234b1b928a217c4b684dd12ba219c4b284ef12b213cc4a0801f18f625c465e897d0ace2e641f683991e22253413b8e2b163621ea788c35d115625a432985f509e62504027804d00a23acc4aa8f110dee1d0414b90209e230a24433896502ce22ac4b484ef12b2007c41b80511cae0f5c25081ad098620a4041881301ad2e6643389650ace2e6442e4c7b928a217c4b688ab12d2194c26e895d10ce2594277895909e6250400f835d009e0134028848707de21746b08aef118231dc37489550d6e395c30f83d700120eac05f819b1cde2c74681831116ba25f242fc4dd12ba219c4b284ef12b213cc4a0801f077a31ec4b8848710be420a63dc8ab12d213bc4ac84dd12ba0ef4279894100e201bc3328c7b12aa1f1475987410e2a253413386b70146181c7b388ae98f722ac4b4866509de25641de84f31282007c41b886712ca01c4037816705123c444be87ab0e821c5435b8601115a204c397907f18f62522788c86712ca0a240b383bd003e159c5cb8891101a21742d880d707da419c78850839182219c6c18964a08f219c4b28487003e07cc63b904711814206433896509de25646e58d62a0ff03540518d62a0fb1ae44b64f579eae235241fc2f10ee90b8e41f82e28fef1fdc010507b8336187a646cc8d12a1408e04b824095d31294574406d80de01b401a803320460e0a83cc28b0e6d22ae39687290e6225e44ba88ab1291419e4338965009e0134028852f20cd32361728bf0982f0c8c3cd48ab915625f43a185dd191a1e8c60b8772a0ef1d0c3d48b70a0eb12a42538d46a0e7085414b8932a0e30b64599409f813e035265ec7ab1979310e3d487430ee52ea63648ba8915722ac621506f8d2a177a5f9c94d16e70a445b9895091572fcc4aa872d0e6222ac4bc4b4584962d140d6506d8012026a835c647003e0a240b381f3090e16d48238894a0d310d421785b697e72fcc4a84c358ac21df25f9cbf304360d7480b87250e8e30d2833c49f12c13c8610a8f20a0cb1d1c44c5063894a22625f9cbf31885417e138862f20b3180c65fc8af18c3355c7a94bf397e62534630894504e20c54279877f128223b46578aa11ac52fce361896d186a1adc6218cbf17e537be35d8def1b2531862ee807100de00d401b905912e2417c35b872912ea19cc63050618ac22e4a1ecc38d07b1417e621894d062a1dfc4a6831511da32bc26e895d09e625041398aa0a0bb32bc79c505998862534433896509de256424384dd12ba416482dc4f3128141662b3831502ce09cc6a688910b69415e2b38aa1192a38aa80acb31202a1c9282ac56f17d5219e433897909d6337a5b9c31d16e5414e3258944a0a3156c632504f833a098a826c3290f3932f6038806f0d9232f2825c6530e8141261de8b9710b9411e41281b0a0831a444bc503d9e4e1faa80cc2991b29352e25681010e9a148a690c64d184f007c144884094df0d742918725042e352a22fc2170481114e229845f0dd1219e43384d912b9219e43387b912ea1e9c3de8c2712fa013c02680510ade29bc4b04c3d862a2a82433c4eb12ea30f443384ed128130f627589751a4213ac4ba8c3d12fa4064038806d2082174c2ad869f12e231944768b39207930f68208743187a1dca822c72b1d712a1e32b8a86987b13ac61e503f8ca21b7a80cd04118961dba0dfc6250c3a06fc3414a6fa082309c2ad87c112aa25f44b884ed128240fc4668aef0e8a127c28f8be7006a00cc02880371ada106435d84c300121dfc04d901914de0c4410b90438ed20b3a820c53d0695309e4be872912d21f044aa897100de01ac820894118ca23b46548b392086099c13a828b050225344a28949030e074c613862717ee25b2821c4f70e6e19244ac50418f8225543f1903f851a40f639b864909d225626a6ca9b15412fbe1c883d897db0e441ef4b218f4e1dca57dc265037e097a1aecafb06ba2c8257dcbed12f20d744ba871f0bae351c395894901222bec2f18d3909852bee5f7835d12ea17544b68bed12f22bec6a6897119871ae46654bef86ba25d42eb8d470e56252404885d50e42099c661823f1282061c5f745ab9e5607cc2d5835a9a9b01c4037804f00a21a7c38887170f4a1b7a57dc5d512da2fb44bc835d12ea01c4037804f00a218c44b88afb0d3e3362685c10105a9330e037806d00d6013c13380e9015a25340d0827904ea09bc4a289551a9a252261fc6390c052fb61ae8cde90df1c8414c825e89c3022c27e448990de12221aecd0d006e014461f89690bae106441b871f0e32013c02684e112ca0d742ad851f12c215746b1435d97da25f481e897109c225942438c3f12d2) (ReplayFast.packedGroup 6 0xf40048389123a1c943a1897910be1a34036491d9a0620dc01a8037123a421c359907717e2088248ec7af115625a441b807100de2b744bc885f00db1a446788970807b29bc45589690f5e37644a28d03106e018402784f3128224740cd8c9d007a17b456e873f00d900f6433896507c222ac4b4835d00a213742fb895d07ae421c3108971007a25b2405c80b12e124763d788ab12d20aa448e8741097e17c411f4a6f95da25e442f8a6f19c92c0e24e872494df31cc4a48c8d14dd2bb65378c7312922b1669c907694df22ac4b48c73129225d40308035006e25f453785f3210e25c435986490d760bec4a883ab04ce247411d4a6f92ea25f4455896918e62524030872712f20bec69c83ab0eee24743df89710c9229bc4768b3918421cdc4a2826716052a7e3a387709527158429785ac94df219c4b290811b6e25724a8c86712ca1a348438971090e1ba40d2caed0e6d01860d2895d00c222ac4b4835d006a00dc2fa868d210e25c4359895112ea1924537896d15260f8c666894511aa34745a44a9392a233e44ba4a6f86ba22ac4b480610bea421c4b8895112ea19244338965090e1a340d2895d009e013402886b90dd241044604951834a358a219c01f051206c20d2c061115625a4433896506ba06944b685f50d1a421c4b88487086629bc1f189450c9a25443034a6f87c2018426281a512da0d7445589690bf210cc01a80370bea421c35980511cde29bc1eb8009071e31ea537c8ab12d20d7402780510c42395c0da86dd0f4636924a8c035006e0d7445589690bea421c3598743106e1e8c3b985f9202e130c279872500ee08c479b460792e2219c30389648867219c4b2835d115625a403085f5210e25c4243868d12ea1924219860792fa1aec6e44433806a00dc1ae88ab12d217d484386b31a7225d42fc804f009a01443a1901709861c941189044834b0184455896910ce25941ae85f50d1a421c4b880cd890e18cc35c8ce71835018645589690c4e25444ae80cd12ea20dc332866d0ca625c44a2896d077a01844be81a50866131c43d8aa7183510ce4338965009e0134028855b0aba25843a48a9f14dd069606689750c4e25444ae88ab12d219944b8866d128a194c4b6806112fa0ef44338965090e20dc1ae804f006a014401b84330bf61a3435986db0d72306c3d18743115a22bc654879b0ee62b646ab88c106222b141f786ed129a06941234433915625a43368c9c80c30ef44338965090e01842b386bf1526224445e885d1d9e16d437886e907de0fac0f98433003e1f5c3038eaf154e04e44778784819b254431388ab12d2033432b865112e230545b9501b812e405c2614c15928a00d40c5886712ca25741ae804f009a014480d86930d2225e461088d5119a235c68e8aef19ba36dc4be8743203a15744b08a9f182940764338965090e018465c8ecf0b6a14ac3f5907712aa057c79586bd179d406e42f89791692230459c8c218e6e099c145828f04f225544a0894d05f608547a24b738c4e254406688ab12d2195c4a2865112e20d7401a80370bf61a34359872b12922d244608b390e6e099c147901c9693219c4b284870dd231dc6f186b712aa25f483b87a90e862d243cc480b92f20d2e348885e819b25444ae862712da0d2c4b8880b019a2b1c60d40cd90ce2594243895d077a233442e873707de099c395894918423d0c066894090170d2c028804f009a22ac4b4873307c21a040c39044869725444ae896d077a189c45589690cd225141a5894d04f2202c39b434b809e013402890450c4e25444ae896d115625a4334908716e6406c4be90890696311c668508986ba1d2454f8d40a0371cdc80d88cc96e72514142828b12922dcc4aa4d3f899a2b5c5ae4951915625a44a889710cca19a43288975128a34fc1338285051e09e44a48941129a41d610a80b3200534fe4a88971115625a43328669128a189c8448949212241d42628d3f212b025c2615093842a02cc14a8260a12325d44a0908f803e06b4846c82715cd42264a89088a117062c2fd5089915625a44b8866518e5421e45589690d1a1a7c8434c798d721ba24a8cc790c4e013c026805112a2410659c9045199b41044aa873704ce22ac4b4835d199a253426f821512820a3c4a281870bf608ec34682fb210f217c4bc5041999e1cda4a8c951210a1a342628d3f115625a41ae90410eea17ec83a835d009e01340288725045a4112820d04112a142166259040a10715ac5955081898a34fc56e897d10ce2594027804d0066014401b8c650ac2156c4b08745094a2c2c28f877508320bac83ec00902052b763a18adc92a323044338965090e189c42f86e90de625e483e86bb12a225f283ec8ab12d225540f989450cae41f283fc6551cdd25464a88bf18f520bac5f84c8d8f663232833c66515a9378e3268de2a08f1cfc73750218756130a42fc72712ea217c028804f009a40845fec8ab12d219b4037806b17f93d9e04b8d47855608fa65ec21f1a8d2ff60c38bfc9927061c152823a98f722ac4b4883718f6130c1d58d4698f722ac4b4803309e612fc1f1809a97331d2c392485f99be251442f8b9912da189c455896909de25643268971197a25f463d894d1d66255458dc86712ca13bc4a2835d009e013402884f309ba25044ae828902ce159c6498ae507ae351c30e84a30d6e)) (q (ReplayFast.packedGroup 6 0x4206520891314d9416e019895d000a001c00d8622a0a71b245d4861d07960142820c0330a8a150402250358aba2faa813c28d0e6d407e3a18745148540762eb88caa03700cc7428771202f077412050158066001c4654d71806616542cb8d70a01300cc804859b0b320012804c0331c6a232a7ffc79b12ca09927e0c03316ce1aca7b8c71f088e11242614f578066061c79685f9088e3ff2792ca67062a283278bc0331ffd3c460ed8eed825e0c2a757c1df03ba090a6a1c093054e350a729c5d9110138660198007110125a601982610c4225a430f4df388de2ba6252852915d2147c6eac12315e937260ab8dd49aef0c545088dab13f9359639086211bee358e0f5819a9aab3bb42654d4f898613a41da4d3d8066152c2a780449a7315042934d1b862a1e12686ca2b0aba2472683c033000a001c43e4d03915a1ff42b38bea99fb18ec3024cf9877a31ac678cd3509993396330861e99bf02e41324cd1843e2232667c009017d333636a87a095eb053457a4cbd824a05ea65bc5230876359263dc15718f53276328861e991b195430f4c7b829e2c2a639c0f905a9312e39689ce987b09ec4dc448389060e6c1f54c218d9e1e6260ac6750e2d302e0ab85d2980b0bac4dd4bfd80661c3c38682090922154449e8776816f02dc02940ab8156014a5fac1ed04b92fce0aa815704bd2f760c98bdc97e3057c7704be58332187a5d8c9cb0d7627425c3c6c320bd2dce14e825c969f028c7a14b498e6227d2593c15306792c6e294851f0246040a57ac07902052bb63168629143d2b9601980051c292b3e4e586b913912b1621d841894df118c21b849692fb064c12e497982aa25924bac1ed0db525c60198007000a237a4b6c1e503a125a60a98ab892cb07ac4aec03317c92566019859b1c6a00147e78019002e09924aac0eb05ad25461458e18929b09cc61e4949843a2c9a36cc033023e011236bc6d700ba1b62126c2710499251631b8c8a9283086c792416980ca05a248ec28d1a3522ae3508f1690cf1d2c6a7485f8e9635da405c74720110f662eb8e52871311ac1ec435d8bce409a05ec07901790d2e0198005000e2442038c033000a001c485406f976201aa036c0791f8101ae0198005000e24ea030c9b3032e2972028c033169d00d67b888d4806700cc4ac803500d9013e1758df2809b06840e8403580a2013c0268035208900f61d884c2806b00d401e897500d62514030828b12a9018601e8975006a0184035c03504ce00cc4ac88ab12d201bc03581870cde074a030c94504f22fca01ac8ab12d200cc4ac803500c2255456789790cd601c201ac035115625a401989590cce25c432a896d0d7200d44ba8627115625a401989590e6e235455386551aa900de148832904b900d64ba803312b222ac4b4803512fa0ec44338965071225742b388ab12d20d742fa880b210e1cdc3f18970806b01844aa88ab12d20d7401a8037069617d48438ac50d650e2601984db12b1018645589690066256403088ed16720e2401e89750e6e0ec4405c8ab12d20d742fa85f9210e061c8298970871300cc4ac88ab12d2189c335873712e90d2e019895911560ec44b44061807a22ac4b4803312b20d741a5897907120ec40308d390bf21c8c11884c2871300f44ba88ab12d200cc4ac86270cde199c39b89451eae25c21a5c03d19bd01c642f868d00662564455896906ba2db2036c4ef12e901864558969006625641d8886712ca25d41a4835d1a7201842fa86270cde199c80d8737128a25c44a088d903e6059c3f0835b05b21dd43bb87430fa50186019895909b62574433896506ba421c4b88db712fa1d0c80a403d9a1a00ce455896910ce2594038806f007a25540199087071225d4332806d0e221eac35b897d00c20d2c4a48bfd128a202c144801f1abe23b46198d6290170e2482d897486970d2c67e4061871225d41a589790e5e25245fe89450c7625b41c48975115625a4019908706ba19945fe834b12f201b43d5897d007a255403083e1009e01441d584dd07ae2c6c0cd8620871333441a5cc4b0066421c1a58d3920690d2e027804d00a23ae445589690066341c6394033806625c46258979210a217a019c8ab12d201841d5834b007a0d7401a8033101634e43ba9017071120de577877c8f07057c60546078c9220da1a5c035006e1acc1a589750c0e1d0c3958783129120de5c383bd18091e0e455896900c20eac1ae901f1a79181e4b8834b12ea1924346886712ca121c01e895512fa181c35d895d199e25421a5c061096200d401b86b306961e8c4be875b115625a403083ab007a25541ae804f009a01443928d3d15ca3ae44a68f1104d232da1a5c837006a00dc35988ab12d2018401e835d00660d2c3a18773075612c41c4c7251a7a32f4182434b809e014436e88ab12d20184346886712ca25c424383e107561e0a01ec3e1115625a44338965009e0144537803d07120d2c346908712e21b74243878389ba25741eb86071cae18cc4b6434b94de22ac4b4807100de0d2c33287c50e2d0d2e030803d12fa29bc41b8399115625a44338965009e01340288971090e1aec1a589790f762fd448e87451bb213cc4b0894512821584326878315ea3a0a48ec7bb0edd0e26455896907560182036c8ab12d201c40378cf0807b22ac4b48a6f00c20d74038806f0f5e) (ReplayFast.packedGroup 6 0x2d8651a8a6116c228928f3ca6d217a297a8f2d1d313fd478e2ef89f48c0f121c30351e198d6477e4528d82a3bb27244e08c6b137d439619490e4a3b724f43ba51d9a19e475e148823aa3a7474c8eac8a3195241bc61c51d391da1e0261cca2b14a230e450d51978e4e465a8e8c36706c61c4a8e7c2a71e89473652a91cb8e5a29a25b7ca5514ba29a46ae8b6f20dd47265778d5d23621e028e3c6c314a1471671f8736a387288c86b8a32a3832bbc3c051bfa25229aa8dec20d0f9e1c4a8d4ca23235229928ddc72d14b146e63968a52a36f295c39889cea36b29b45198567149946ce396919ba33628aa8d8ca470ace28b28d7ca59235b1cc44e851ab94ce28bc2b38a48a35329b45198a4d14be469e6818c6aa34b28bc5338a5b234233028d1ca67217a296a709ce13131d468652d83bd143d467e5188567149546763ba876f05d61f4a8cdc5671489466653491978e52295a8caca3123271ca45155191858a1dd28c7cddf1461463639489c6a31735741a55189842e3b0a8c3c72d110531ce78b8c72818b053403c80c4975b1c6432c8baca30b199c5b65183843e0b5a551c4ad154546060c382a504853c0e45988a692531f047818928a2ff05742d8814101a945f61928380a2f70c0435387709f6b085c7da517990ee31d28bbc49f1e8e35b42935175a1b20902879c543093e37f43b78b19024204ac7a390f30a4d0e861d08407086e0e5a869c045219e434a8b9c6691ead45c62cc859b1f9d45be3928219003545b6390823ea2cf17548b3516b8c920a2c0f981a4a2d3086489751678c4a187432b819aa2cb060c1214fa582ca059c7d251638f3e1e843a187d497e32fc41ac516193be1a3c4f141a5834a30a28afc6250c461754341515d8baa195c30f4e69851639a28adc1e9033545662ec88e8a2af1d0c3d290c2a157175485551558d1e28aa8a9c21d0b4533ee0a88cfaa2a31e7c87382652226362a8a7c9b5229b26645328e01149943e62cd8599229a066487c8721225e189287cc19921f1453610e80050332337a8a5c01904c945261998339228f0cec68351458e960b5a8a1cadd0ee6450617f8b1880071d0c3688002a27f05f41c0513d8326099289dc3390676001a06cc0d9098544e614f91309f3f162c7cf51378e861c9289acfb921f20ce43ca910d0c4944ce3218736a10b1b4c8425131867602c41314fab8d923eaa897c3d30035439e05d90e6a1f33ee41328cdf21ce43e27dcc33b1f7144b616e8354a25725943104a878baa2a1a894c72914b1449e14c90d0a24b0c741685123864e0c94886512183ca1c4a88fd08f144942de20483969e171dbc85b8f0aa23b001400388baa23702e425484d6a2330c9c028821505220c945728260a22f1b2c3668ae4a22b1c5438681d90419444e2cd80bb00b2186c71a84d70952014a847c64f211d444636487b30f3d443e10a82931b2944361e983d5000a006a885c12702f544260038005122d441e10a829321a1441682d806b0c1a1c7c26b4d8b8332362c26b51038b623b742825101882211dc21f8396a1ff1f940114daf8e9236ba870c64b21c242ea70ac6d10d9e385287ec1d1039e075410850fb842a0a4c4be50f9a1ee18941e98016a1ef176400b50f5851e007c39b8b4301a500d614581f3006a1cda847c28f211d43ce6b684c2a1e3075410750ef88ca0f5a876c20d1b1943ae0cc90e986720972873c6d30daa2b92872c7d50f31438e0c48ffd0bf538d671a84a709ad438659b8736a1bf166426b50dd86661d2c3d050db96a616ca86cc21911751d860f1820e8e131d843dd870906fe0dec09482b505a60b3c6bf8145043e14f4082470988921d840ec87090089435e3618944a1ab217c3cd86cf15c9434e049823ca1a3065c13050cf85f20bdc02250cd973613ec33e50cb8ac23222590c54d0e862c82864c293042a3ff2863d0c5130e09d44c150c5851a09ec4ea50c3969642dc860c7710ede155474250bf86720664666871d04b942f6361903aa17707cc77b50b98ee61dbc85bc6a51d09396630f8e590c4142d62a688fea13f1b543cd44b7896e0c04181909e896f1c8c38d8241215e12dc58c8774a167127425184a1122d42c616a814f020942be3918099048142b617482e7008942ae32a806ea1531dd4853c2f5214b0bcc02250a38ee61dbc17a8b18a143102c3f6509f8e3e011470ecb191c39427684c8b4b21370bcc5b350998f4a3faa663c23b198e09027f7c7bd1fdd425e18e825ca12309c47a950898e5a1cbc4e34ff59fea26b431c8a509feb18ac32289ae806700cc7fa4ffd80663ff2800c03320013fbe0198fee9fd700cc7f5435380660d4a000c03300013a760198e9c9d2300cc7484e8580663a1270fc0331c3d38560198e14963300cc58c4b9f80662e7a59dc033167537f60198dfc926b00cc49a4d8b8066362a445c03311152f560198bd4800b00cc00240078066001a71ac0331c6924ae019892a96cf00cc5b346af80661aba2a8c0330aa12e060198b809acf00cc6b34b4b80662d2a5a0c03316812c460198b10975f00cc5d74af980662be255fc033157d24a60198928927b00cc49e491f8066247a3fcc0330ff12b0e0198ac2957b00cc55e491b8066246a013c033004d00a60198028957300cc55c4045806601127e8c2d5059e053c7e850878cb61b2c842c3cb0c45))) (q (q (ReplayFast.packedGroup 6 0x47dc2f89215068e01549019223a19e335610c8cd4a42b10041d982550be2480c8ecc21523b147f65fb8a5ea3d329b43938a6aa00b40144fb49198e3a2462769c6dd00d516fe4fb86bf13f1146e5248a9d148d0fb6867824084ab47dc20085e323320cfc1a1805d242a35b412a87450eea149c0908ed3020509561f691f723320d0c02e921503ca07a40f6833f080217c42f183ab07620ecc02a91e9240a0874392851b0102095426880ad0c4a169401485bf039213ac34051e98122023c18381e10089453e046808087db47dc8cc834300ba35b490a81e503d207b419f84010be2178c18886270a3e148438e874507560ec41d9923f00aa01e407b8261008a099c0f0830715ee0a541f683f70c4a3de439b8727119a47a45364f7994d628845188a5d1aba0ef46558c3687db0e6431384d909ae48d41db83ed0e6e23544308727229e288a1f6ca0f1442292c4d98a63132e007c85d8f7907d947563488a66a33310042f187490756127c8bb872500fa21f2893ca031402282c6358a0ca0df017419e49198e4a148c28f807d113d10061888627093e47dc200874d22ee040416282c90eea227c28f906f063e0c8c893891909d62f0c1c587249233156c48c51278b1e449a837c49f08021d348bb8101113e147c1628775059247dc313906f23320d1402a838b23a1474e8cb91cca3a3127c39251998e9a0cd490f9126a0df1d34197833320de15fc893c00723a141be24f906f0e4a0e2c26e8bc2a0df156c1888919873241ba44fcd6d070e015a200d1f7093e0c4431384010e8a1dd48bb876f05b204841b0810315ea100c39c807d1dea147c2ad87910b820d0c19f805d03d2169426f826104ce27fc3c088ed11e62ce43f08737141e292c75d8996880347dc9169199080224641a391d50ab6470418883990c4e227c9004919a3ee0c9448c912709d6488a893c9190ab647dc18883990c4e47f4201906f224e19848d491d32375449e8e09126a423085411f5127a4021e0447688ef114634742ef8b6f943626b45228de314a524668fb849f123213ac26c840309da1a0c77a851f0a421c7490891270cf124668fb849f06220e643138919248a2dbc14e8403097e19f48d48ef50a3e148438e923f037208fc84452458806491248cc32523ee127c919865f1dea147c290871d247e257430a861308ee10fc24d4401a45a47dc2008919068e07b40f285bf23a9491e36189c8a48727a413789d0a3cb001c00291d1a30e25c2200d199245a47dc18883990c4e24641a3805d03da07a40f291d50802169438987c5097e133c8e887210c4a2dba48cd199245a47dc18883990c4e24642ad840323fa479483751fd864a163c683506fa37e1e0447688a3232e29548378a68923347dc24f92330ce219cc32c8ef51232147c290871d247d466691691f706860cfc0f681e923aa47f4921857d09d601741fb9199248e100c33c52478c4a1c642ec908922ee015403c910708061a0a1fbc3f72481490e02e85a52486136c922c4dd0cf1490e26e91990806133c268915f220e42228fed1f7245a0d0c8ea81e503da017491a85bf8b7e170438951f780b647f28ead22d093e0c4402e805903da07a40f28d6d0a3e148438c871d080647dc92191d509d6136433c92410c49475624f8d6d0a42147c20187190732189c91984dd09e61ce439f8d7f07060484081800907ae18948d491bb23f247544765243867e48fc9195241870a0f5a91fc4dd09e61cfc130921180f202fa8fbc05923e6100c38e871903ca07a40f6805d2422474427591f70f9210fc2e883b500120e140818625024219fc5809202a3a3100438991d10e720d8411e9202a47b27ec91dc72b137548460f281e903da0174916833f246a13ac9089202a4731b0c52f521180b213b426c84eb08061c649088009070a02fc3128af70cfd484602c91f3093e01546a780f700864834908523588021c4c39c87cea45b1d248bb814f245a156c2ca87970f2216042c880510802341c0a791f303ca0ce41958713246a0e141d1838b0c4a19e4279920913f21cb491bca1b13be29445159207132148d602a807d2466331420184f30e7e19844998b491396271c4df899d138a26f48358980a46727d4918c72913f548be155823c8803100421f8494a45b1d24915c49f0a3e10e41c384030769488e2bf9222a453063c0f052278d86322a912d18711bd488e00380051f96405253fd0bd14b929de53b89e504d2283a53bca7714fd488610a8bb2a43f165428f921d895612b402b51e58cb247944fe521b86c21dd290cc7bf0e2547ce03a91f2a42f47d44fe5215895612b402a521393fa409639789ba96df2dbc8df87292049484638e810315ea01d457b920f831a0902906c04100860c2a8dbd089236d482e3968a54a413288c52f8a3314ca26644f39207814633e2901d1eb2405481626783d6a40729a439589cea3fb055c0a78d6d0a41478e0f98a08a383380c8fe8a56913f478c8e0889ea40329648ffc72d14d947f63478a64a3d347a452f502594a240946ae505f8d76417a8fdce3b0e6d47e63c0877f23561afc8d851f78f921c4a5b7cb6f14d514960ab814f0a43148438d8524a3eb1cb44fa51f3823e040a8f8c62713da27fc4f789f713e647be1de8d03186d47b64e489c1138a27444e589bf1a0647728f5c72f0e4e27328f4caef1ab9) (ReplayFast.packedGroup 6 0x127c12a853915fe2a8c28f84c309da3b0c9b68f8523d14db680e85fb03121b6420a88ca9f0b19a4313872714be26d44cc8f8518494dae20b8056a6d3105c00351998bae466448b856711b54d9e9ae84d6a37b06240228413082a10dc8de52738a5210ec93953659cfa0b3a9b1d01d0e4a12ac465536183b60c3a5bcc38916f2006a9afc1db05a54d762eb8016a6b70aa4499535992e21c9c80a53578956001c07f8528a6ab121c50a53538da21e7a9a8c9ff13ee27ac5ff89d2857700ac15d534f8b9a0dfa08bc1170fd54d0e3969342a69b2c74909534ba37229929a4d0ad05a54d1e515873113814d1678c89c899e32e141de8cf0a6874cac528425589760952999c5950b2e427c00342c785e60b4a12ac255001212ac1c3838b058e4cca9a0c10323e63ddc01f8fc4858f1d143ba85271d8e1c941638f76a6674ccc12a83ab242d4cfe3969236a67b11d436e533384aa12ac3a6838b07564cca99dc72d14354ce610b8fa2a66f199490b53358e5a27f2999c725042e46da998c71d052608f25eec71d17b94bc6978877ca14b1dd41d390a4a65f1e046328f24a65b19448e9532193ca0c54507531f94122e4c4ef5309a63e078253eca7d04ea09e44d14fdf83364c8248cc46708ea1c4a12ac49f123247dc7ef89190e9a4c2412a532b9456286c52c8c391a0629125e6cd031709095648c825517994ca63d5885ea64f274485e89c8979b3a048198bcca64b4a243be52918da21ecc9484fdf893e246412a91f71d023f7a991c74d0a3e148c21c80f900893f7e8198fde968b007c0518b449b77319435d8dbaa64311c423a86249a27344c5bd925ca63f06e40f7488d911a4c7639888829da7015402b80531da54c6e53286bb14d93c9679289e2a633282c18a89e0a6234b0c4ec425592321d3412a82172622127c48c874d107e4c642018ef52066489291bd23714a54c6610b92fea62f085c17291cea62b1a545045313876648d2931c21724c54c462229262970f28b44d38a03170e2762987c487077a3552986cca915394c2e02a8e68a37b46f402a86dea37b01548de5199a332232a931cf17059d246693189190e8a150c984c7390edd4c1e39889baa5cb4b9405f4dff80ba37fa982c19904b94c0e95890029233485c93189190e8a1ce48794919897624625b1c3bd1a062d8a600c72f137e272c4e489c51802360a980c72f13f94b5e24f929f22ee35b402d91f29233484c93185f112324b5c38e9302a5af127c2f891771d8e4a7c98092d70e7e090a48cd2630bc617c424f8d6d08da2464981c4bf0e7e08fa94bc9ff25124a5c9365301893e4bfe2f18724a5fb156c90352f5969226ea903c9ed13ee27e44f78985240e274a7cac7490f5a3e52931d26325e94bee5258a2114d628c49748b5d25f32b5c5f552f7a446232a689ca5f146629945268d1314454b1e96389baa5eb27ec91992590e8a1dd41d98e852475454e8a98724a5e725745728262a5e31b0c4fb5297a52e23b2977cad9118d4bb634889fc960b129458252e582aa4b92975c31513d54ba68cf8a6aa5cf053426b52e5829a14822dfc5bf0ef94b8e57792e198ca27e22e3c5c706fd49b693689f2a5bf04746a452dd93e6159c4f752db842a0a4c11d52d983ae0c3296bc1211a914b5627682c0a5a7259413152d18e92148c29385951ad94b3e5238b8514314b3601482bd03914b2e5168c7513254b264ca89e323423022963c2dd13d5375e0908dd6a58b0ef446a8aa719f90aee15d80e8a587275c5f589e09fbb04ac7ee4e499c92258a960cd6d255216543cf51e3a3c626b295fc2c112654af6137828713054aee10e8052a5731b540ca8624a56f01e400b52b58f424aa428f52b3830608ea958c073002d4abe39689dea55b07fc1bd52ab847a071412052a988de35b2953ca55254b1cc44e652a393d60c544e952a186fe0dec1538fd4a53f147c94c8526a53b28cc52f8beb14454a6e0298102a53305448f952979952401294acef5076a111428f5293858208f2948c2030e254a3e0028102a51b016c6b6528b800a3f2a944c6bb0d86296a943c2a904794a1610d82d4a5070cd42ca8006a503277c13789c6a4ff0b9c10481e0a47f055c91f527d8a86480a93dca33139e279c6ef8998a46b085c91a527982a62b9290dca6b14ba486c53152778d22278a93ac7f905e637f2939cf1705a949c610b8724a4df27cc4e989ff137627b44fb89ef130a159c7b2526d986627ba29fc53f008949ae096812f0481492602d9248a4d30a4c90852678172005a932c72713f5498e2a19258a4c327bc0518984a4bf47744e5525d944628cc52f8c6b14c9496e8679180a4b327ec92bc72713f949560f68798a4a735242944abf8e921ea455f50e1851a4382928c2952421493e0a9814f00a60874040425589760952926d0cf047944860f69120a497150c8e9524980ba0d1a922c21d00ad48fe02d814f1ada14a290cc209243148d678b82409cd300147cc4b37966e39a28c6c72b231948b64ef827b1321100639489f484ab100412a874d0bc6127c8bb82c90e49486e54e92159956357278fc1f30d721a4478f51f78e9a2a8c44f851ea3e3001423690338e9a12b481951999176245c44d90d71221418e3a6906284ab09548cc874524361dba8ccc40123320ec48fb865309d613748f851f788020ecc1d5919904aa)) (q (ReplayFast.packedGroup 6 0x4ee61768183042e08ea9dbc05708314ed601083f085630ac40bc8382a7431f240b98b0098e7085c6398044a33f4ecc8cf86a70ff21c0c9d18feb13f5467e9d189fb2746297436193b30e8a09544d983770cfe150c57c883f09d2136c4e6919f1df62c3e3be8b0f27414ece1bb91d28d8f1b1c1df8600a7630c7c1908ffaa75f0cc41978ffaa75b019403383589c33001470c53ab891e112a9d4ce850ee94e9e04e80d0a7474e8c1bb91970e521d142a190c30e0620fc4fa4f0b8e8a14f43de8f0aa74b0bac3bb53a386ee46329d0c7450a862e9c81cc775010640e29cfc7bd0eed05ee0a2811d02f54e265d384f11d854dee3968a50a6a302745834fc7813a03521bbc3770e9a3f1c4fd5265a232097a871c04321c548f620a8054a0f30a2c146897e9f8f0ddc3a2874d24ad17160488ba686ef0ddc2e2937b13fd17167e383778b8a27ec1bb85c524ca4e1c91e821526a241e41498187047e4b6c1818e851632151c2fd871f0bae4a7c958841315f62bdc63d8050a6a3085414882fb047617bc0c487f90ee941e691e9265270e4d4483c8681247a49949c48e850a8e1dbc27487d2a73b334c467539b99524e66395925ea72f27e446a8d1d0dd626840f989eaa72b1cac9bf899c86ef17141bb89faa7131dd46fe853d0fa50dde91e90790b8a49949c3862706ee4d4658c86ab02810dde1bb877505f64d421bbc5470ff214f474281891bfa17ec3e9872104760ddc0f0523d8b8a48ea90dc27b1301171693285c5163203e417a8b7524ca171458c82f501f241e435586a90c4e48f4942921aa64f22dc477521ba4360c449a4870aa47b1cac28e855b264d41e691e92650d3e171448f8627272a4d4431386690cce247c4d089eb271241e29cad2650d3e17144fd5351a00a32ac9a8523da4ca1a7c2e2923ca72702b400b5391842a17ec11f85d726054e3e0498242a71b14748208ef2a71726fc13789d68283127c04c937c8277050409d537f850a0a3c4c0413b82760352932d37f13fa4dfc9325389919a2bbc46a8aa713da27dc3618c37170a1df41db89ef0ab6129488d8d40a70f17b412a5385a15a2a8a9bfd20326f7085c2e285e123a14dae944877ea6cf0b9c16753219a3a360a985cca918d544964758cd391661a2a5bac21705a92a8e10d912494ff41047a3470ba64229aa28ed04117cd004e00985d70e422dd42cb85952615067e53f85c5033e0cd419b851d23e22a8a28ed35f26b1067e12a85fb2406085c53f85c519a63c5c119870b0e0e112c16b8f170826040407f851d1a82067a385c5c505ae040407f935f033e217c979419f8cd2067c9ac86d100aa07bc20a870b1e354d7e9b5921ea4eb143c16b4f898b2a30825bcca23077a28ca53fc2550bf6480c0c490408f9749d43b745c596f2189c2e287210f964074080935f05ad1f2e5bc87cb14fe171438f87cb0a7a1dbc41f87751f120b142e085229f131c845ba85d71f1129fe2a1919c8b8b2de43e582550bf629fc9bd81850ff21dbc8ce877505ea01142e29367119529fe3e582550bf629fc5bc937b030a1fe43b7919d0eea0bd402285c51f124d9e2e08aa28b8b12ac9bb84150b8a3c6a5bcc7cb16f24d9c7e3d38114d52de69bf87210e3e1f2c48f86670cd2189c7e3901d26ce283c4d98a5d139a3bec65f89e516f23de62ad90bc96f304045bc8f7927070c4416b4fc78f963f1c9b3c543107d466618887809f8f4dfc3e58fef123e199c33486271f8e156c39593269f8f38fc2eb87210e3e4e0c8cc8aa30eea148c9ae89110032242c1628cbf04ca3f1a8cccbef0e3e151c490936723314e0e02b854315454e0639589d0997f32fc5fb537f8cd24dee3e582550bf629fc0c581db20c7150c3ba4d0b843e342a53fc83f03121fe23e5d1e904aa189c90187cb20c6156c53f85e50bae1c7c39388df012248d42a084c2a0c7418c9b1d3732039418e2eb872726e6237a3e5d2030f964a2431390630ab64c944768ca916724d8c3018a5ca6c7127c12a85fb030e0624313937ea0c7480c12a85fb0312085c3e5937b20c612b49b15063a0c6232c8209376a6f7061c0c492890c4e4dec188877f11da2ce424f937f9f0a025c9bed0410985418e10b9062a6f7127c0c4821716ea1c9c82084c311be148c28f84150db14de625593778a46147c07c841500894dc624f90411c66130a547ca8f00ad4d7e188921aa1a74d7c0c55015854e434a7fdc005202914fe10d8ffa8a7714ec29f51c38712135a7ddc00715ca3eea3e5d1e90f96156c333862726ee4de42ad93710e4e470a9bcca5d1442489c5184d299a522e129bbc7cb0ab619a43138a7f09be156c7c288cd15de1df436193718e4e297a7c2c7370e4e26d414789988f9747a47c2849f0cce09543e5920326e64dd482081890bf64dc480e53758986025c27e5371a08206242fd936d8bae3e323e5c49f0cce0954901937324e64dc45f3851f09861f2c9b65373842e127c8315371893e49cc5f3851f09860e249b385fb03121b6420a8910a4e7085c2a090411e2e06248dec4bd04811f2e33384df0c4e127c5bc86691c521cdc4668aef11aa2a9c9018217093e189c61b8d5d076e0c443e59063820249cc55147cb84aa137c7c2849f0cd24d9c2fd818920822f9c28f84c301f235fc8de823704721f2a5bcd0630bae2de488dd11b26cd4dbe10f8b749f0b) (ReplayFast.packedGroup 6 0x88c53b522185224882902c471240943ce3a290f2907f1d1c41f440f884a103a455c5d511554b7e0a292de99a3085c668403383be00caa48c06500ce0d6aa47c56902be16c2a46c5671a61522e19d8c4ca9131a7c3b7548793e627bc8d389eca90b006400b8260a907159c6dacdb51b6d4b2e96589e0a90351fc3ba8121060951fe21e86b0a3871c5c23484949be71ebc6f987490f321e747c486d1238536ce2fa8db3072d51f60c392db06ea074aa3dd47b0c7618cc4d8547b943e18d44d25479830e4b6aa3bc72f130151d6a338273130151ce6578246a8e331dc7d2546f90562322a36d06f0f4112b63a487ab0f3a067c3a08ab70d9e51b425684ab00a551b60a7923f0a4614a421d84190bae1c9411485f8a833148c294843b08325144a0c546b852e1d02a34c7311391519e134826d130d470e3a484a509c63eec0a78153238614a2a32ca4d28c71cb452254618e5e2742a2fc1db0089517622484410e2d509631d89ac833f50940cf87391269516e4f989ef134227b44c283bd090e007c79e54599b0e515e0ef86b0a8ab1a3c4e35453938e26746c989bca8a30024256829b0a51513e3a28dfd28663a12a26c38d00352d8642e8ac716c1067e0cf89f6a89719b414b93911a81477e4e589c5137e477c92f544784d60a0c4c154378d5a09520cfc19f24254a5e0f481a0a1c7294c35f8a58833f509490b9387252e1d24a2392970e92438ca129437033e1cec154932a833f410490b9387284a06242a0866b252e1d2426e849f028250dc3139449012251142eb81030bf60f74346819f07b14a5ea1284eb286e189c26e9296a89306248b68eaf0bf5511e9fb87390f39067e204819f114e306aa22c05300ae0154626532b8f3a1e648378974a1c7509414b821526564e1c33681412722438c820804509ba17142799003002e105497253918bca17849c8532b842a509424f943726561d2439286ad04aa05042ed8dd5842a1d243928103072a44ec6ea8b1ca65713bc2758627265613748d4532b89ba1cb49954f3d9e7a1802a21d2b1126551060ea81d704814fbe00293eea87f1ebc8264b91877a2e42a1ec6c3146950ee92389d0a8731b0c51251c7a38e2962a1bd33728492aee55d89f4a86b07540ed837e9677127c2a18b3a9be71d243cc8df30f3950ce35485470edd501e3a494070f3d19ee02f867aa86309ac4e64df39be625d2a17c5390a3d375628f8dd50a5150b6051827704955096a1289fa916322c445e542b86560cb47fd47f98ff21d9ca14c1890bf5509600983770e92495c2009387284a017ca0b542586ee1004a0d9424a84f2e9c0a08b1916461dd2a12c749270e508e9fb87a0a8432c643ba85fb03b60c12a0fc07d0441306e4fb89f913da306c4f7539991aa2a9c9cc541d830e49a2a0dc54324ad50662eb8d32a82f150c9fa541592ea1e729f1c9f313d6274c4f793e31309504e6c88774a0df016c837410380b6002420b81030a5150461468980a81f0484022540d83064b6aa05c47308de0e5c02b540993ee27e43488e08a80f14e49fb54058f6a3f926f9c74908e637ca9ffd0e50f414936152924ca7c30cac1968970a51708141bc522ba4564fd26b3c0072515067e459868b0d7227e2009d3e1033e004c9f093ff033f067c4fd47cb8da20cac3cf419fa7c2359ca02801386ee165c2ca801306ee1f2c42f935880270ddc3e587490e061e44009819e8f971d2434f87caa6b300149ac5405a7c24ffc6b354038e920cdc9b78052a7ff0ddc3a4940127fe1f2e3d287caa7ff0ddc3a49401033e480c00993ff26e60cd419b9358a8031a8c35780f90a394ffe1bb87490bae480c9b980569acf0ddc3a492570f4a359a573caa715cd4ff629185d3023b051408e928ea7f706248209374a7f310ec29453f797ce2e9c0a791f2a7eb2f9c8f98ba6a7e70cb468350d5843643529f8c96b277a255a86ac33321aa3ffa9f7c00711054fb60048418a7d728245228a2b13be4f8c4c853e9942229344f38a3327c626629f0c3770e924f846b391d2989b4a3c0038c4ca7cf4da420c53e586721e6a9f1c167001d4f861bb93df8f4a474a9eec1770ba54f5e24f87490a4647cc2614141807e05029d9c7490b221e6233dc32d0b2e1e7a057c0af002d0dde1bb867b237d3de6027888a8cf70ddc7bc86790c4e19ec5298a5127ae4ecc98688eca76734c4434c4db233519ee9d983771ef219ec0d186790c4e13fc394873114ba298c4e686bf27ae292c34793db0fa60d249ee88eb11de22cc68e90070d361bac374844f03ea21a420753dd9a62136c97453db8a86127c3a287730ede0bc47428447087a4f6694f8ba6a7af0ddc7bc84e90cf14f564768caf129921a6434882ca7a721346ae53d193760a1c4c253cf94160a044e453cd85e227ea9e5c7c118a54f26188880a824b0494093823ca78f1cb451953c58ee61c0c3ba4f799ef20ddc8df53a38a320b5a743c1571d0d4dde12a844aa33f1d146b3c54316961dbc5888d67024245dc5d34f23800e3c8a0e4c2a5030607227bcc627274629747bc919e9923324410f8724a33f4ecc3a28543093e4e8c8cf867506ee147c59d8ef50e0627ec3a2854317ce2e9c03a8775093e0bcc9bb53c3942a159c50c53c180d201942db53bf95de4bc29dec06900c6256c1de83eea777082c15287c9219e0dea9bbd3771195))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14aacec3970a32566e20a9348ab33284418a89e6ab2f11c423a861cab2b079c0f1861eab27271c51589df1bbe2642ac8c9cb2b1f1cc4529558d9bca26e2ac5c6bb143d56267468a5892431d3408089211a954fe635d932692434fe44905587aade014455c861eab0b07b436e55838d761a3c993c68b264e1dfa0c0c0c103020562ac0c01900361882a26c74d0a3e148c07f944d2add2a361e88a8caaff1eec58b557d8f76013aabdc5d9002d55e602b805d00b612ac9b4851eaaef188430e81eb0db944ae895893aaaeb0f246b255738e622822749ce93149d55c64e28731148955be31089650c39559e3309566aadb12ac8fb556b88de11ac30e55698c3e11cc310556787ae006431055658a52040416495550e4931764be8c5ca87350e450e4c5d95ca31724bec2a112f9558eaa38998aac30bc43b9555f85da0b52aaec63518d9550e52f8a6d14ca28444da89e72a8632ac8bd555b882a112aaacc19d04b9555e2eb8054aaab175c02b5553862a1afc6f25425834243f229dc48d0afe1c5410483690a76174a5ddcbbb284a286aa70ca2b14362944a7089aca84b5094528502ba0564fbaaa8c1dd0321553e0518986aa9b016402e874d12ca0b5c16781cd01f24d82956c2b32559317610d82a118ba014412f554b8052074aaa4d5450bea10f40224f039e061a2aaa3c72d1321452e10d88990bae4d748a555458bf207742fa5543a5122e72126ca3314be288c4cc89b5049a279aaa0c189048154fe191879caa7b017c55254ff84060c94a7f553b92ce1fb2a9cc4490d65005e00d801709ad369e15987c51b4d1c263dd8708aa6f0d0c97955358402064c0e84b3f91da32a459f55338e2e1c340f3820caa6302ec5724143828630daa97c695138d54b63db900ca63334c498c8780aa5726043978998aa53279ca93c72f13714bae9758248aa4b19b415694b6aa473e942da551faa3e2b32a90c9ed1f3a2682a8fc051163954764ae90fcaa3727d44fc89f313d627b44d0906b130951eea3d8a5b135e193450e551985423692562c529158a148aa30d46114d93f1e7e384d695db545c5768602aa2f28245228a531322286c0b384872a1525f610d832f12f9485690a8c36aa2b09a4138899caa271cc44dc55118eea112c8535455a8aa272aa87c269049154360c285fcaa1716d45a88d30aa1311ac2945507882a429aa82c1850bed540e05e8528aa03079c0e854ff87020dec093817ca9fb1cb451554fb875217d2a7cc3230f5e1c26384804e915322a447654f7a6521eac7c49109299b1d34a6654f58f5635e2a78ca1129e226d2a79c06d05ad53c635c94aaa9df4a243c254ed866202d458e54eb8d42365aa62c5d70016237c440890b298a2442a73c04129cd53a653280cd1445539e01f86b2a98b1ae434894c4a9cb033450054e3807e062448d54e1877a33f2a6fc48f080d537635c94c4a9b719b41568f56a9b3085c78b9001047a06240498044a97f17ec12a85f69f0f18cc7c34ad392ba001c5728fcf0a7e2b4a372c74d26521eac7c494bf0dca01c2a6bc2d91a2153563978a64a9a732bc7a94e01877a380287fd0ff01a953463a6899526521eac7c494cd1e75533e3a689cb26521eac7c48eb9299b165ca65c3370f391b9e13f81670b6a1b9c1ad835905b60c5c77054338f4637f66fe9433214d53261de8b3e8dcb165c3ce41398dca2a2c09c85b482c7058c2d84c5d84363172a63c6292179531631a8f5aa987121c635863319cd0c4e1898ee0a9830cd419b93eea97f0cd419b8070a78f4f1c51554bda55e279aa5dc66d1e5952e63968a089a371ecc3a494b91f1235c4a158d1aa9731d243d9879d1f1250aaa5bc187296b074c0e781e3034152ce0518c96a9631d242ca8597295a341aa57d17b134552b619c949ca95718a46d08d92a95307040c554a7992a377aa52c7151af735ec38754a38e5e25c2a50c99b18ea27a2a4fc32b293b1eac68dc6d10f3532ce1348cb31a35306e69a8c1aa9370014003889aa9330adc6d2549799ba36e2a4ac0090441524e2218496a7231d144944b6b891e2daa93ac637170947e63bc91f89bdf1a3c6f751358e3244d22f1c5e327211fe63fc92749f4b01947d250f9867243e2a3ec15719f51c263848df09a870be46a1544f8c5a2e129bcc74d26f14dbe3a6936ea2f718d454e4ae98e922ba266fc21d19bd404e177901297b71ef48bd8551217124a63e0892917b624f26d9c5d71b654fee24f93faa65f1de4997544b852251f2a13cd452895477e2ff91dea33b1d1c8ce4cdb8e96336a9c4c54327114e462ea9390a4eb1d14a1350a58e8e429265fc27d197d441618f82cea1f31b5487c50f58c9e43d20d2c64903491db657291048e131db4384501b8086406a4acc59912b1350e01f8d42a1ab1d2c86a47f98ff2513a90ec50d24e92a3e90e8a8ea6af1d349ab52638086498a999c74926654b5e26092d6890718fc2414ae98b222ba25fec7c917f9414e32d90529d3b1d1474e54058b1a50120e4c205039131ce3a68c729f131d247c4535f8e924d7a88dc71f22350b1e3a382c6a4331a9c90c521f8e92487a8f8d1f11a954a0e0ab9282991b17546464fc188923f0269cc49f1a71404e10a901286cb0db41b243538e860d4a748c7471d2151d61a494748f971ecc3e554338e8a50ca5eec32517b9342e3a68d0a94ef) (ReplayFast.packedGroup 6 0x97410e8dfa92db16542cb800682331374277818f0f461eb47228a4d0f562994511848714be18cc51983bd13ce2dcc508897724ba53a445688af1952470434986b9102633746ab88c112da3cf47ce89cf1f4a09a47b185b70aca13cc9f481190fd9391626e8e44a6570e1494a4e4589de4cac0c787ab0f5a39144b6c49f12da1d240c787ab0f462dcc10b84f30e4a00a42eb9525280653140618b82a66f1cc44de532b89de3d7a452c8a52ab94bf6002800700294b4e002800700153d7e9bd818f0f5a1eac8dc946326761e8c3d591c1019a53f258dccff1c5525b627984dd031e1e8c4fe84ef031e25b458d8d338f561eb47224b1b80525494699496d831e1eac0148f5f0f462dcc699896d093e2dcc0c787ab1ebe00a458d92d18f4646da58dc7490f420ab402f87490f42067c956846f0a52331458d52adaa3a2594a80496da36e067c156896d00b250924b6d06f067a01444b64f5f89e63d7a8bcc8dd22f134ce69989f69ebf063c3d5855b0b223d7a91bc4ef23bf00a4a924f3f99fe16d2699c9ef13a626844f684ad97f226120c7cb73093e1d24256805d0b2a3e243ce879916761adc23784dd0a3e14a482085391a660cccab282c5031e46dc601c2ad2771063e59d86ad042607840c790cd09de300c6f9d37b14bd300e8e08baf18062994a788a56980751ec60194fc975f2ebc5064c039e7e518c6018df313293cfe50f8a1b295626926f9c0cd13c62fe44d84d33895a165459d8b731f121d24995819f28d6484a372c8a51f3912b63a48df3095a1b6c3cc93b30ab6165c8848d0709e62b4c1a58007000a002c79d80a319f23cfa256c4dd09e637cc25682450dca533456946e58e92451ca58879c895b13bc8cf86e11be613ac5b98749095a533456994f729a21b941a58f2312e2526c051827302ce0ef45fc8e1929ea533c59e83112b8e1e7259ec249167a44b2256cdf316e6127c3a491df095a53d49568749067a1e5c0a78529158a00241ca8d32895b2dcc6f991df0e9248dc3328741057212b4956c79d0b2e341a256c33d0f2e12b28efc749156e1e6c2cb833c9be713ac6f984ef10be1d24368949d03ca477ca525237a33e485a904ca0b130e280c50089a317f227528efd19f266d3c061ae82549be71d246f987990f364ecc2798335067213bc97e4df389e613bc3a4849f1e021c9402c81ed12ca37cc89f879d0b2237ec1ee91df04364d32823c3ab208d477e3a4849f0e4a44fc3ce859123bd39163978e44a40f41045d351df8ab6127c9038217246e01541ec83ab0a32142c2618fdd9e6e0b4a780c4ef0e9201640f689651be644fcaab86ad16e61e742c887211e023f74014849923be487416782d70a32482462b93771e2d48260f381ed2a9a3cdc12a8ba6a3bf156c2c892069fbb13bc7ee513f893e150c9ed87731d3a3cdc2614fdd8ab64824a62933e9be74dbc6f94f6b893e4b445d34f5f89de481a722d1df139137ce27789350e921e742c8855b240e3c849094baf9416281ca728a0296e71ebc5b98baf17db1d242ca8b56975f1d243d78b731fc250dcae28baf0f360c8c6834baf800a001c4b88baf2b02194c39693ee975f001400385d50c164fbc5868f6a96e713aca4f95c509e61ebc3a48b7300ba16547af904d0f3237cc0cf86b712120acc27789ef175e2fb2670cbf913312fb64fb945b1362265450f8bf913c52dce5f68ce10e42527cae284f30f5e1d24002832b0f3a1e6c2ad859112ca4dbc2778b73240d2fb6ae287af093e1d245f685951ebe3f725f6cce1293e5714279874925a6391402a8ce10f5e1d2427995c5293e4b4c722832b0f3a16445f6879b03ce156c27592ad286e175c277913f161a48daa1bc7af29f2222a722c7af000e176c6ec8e449fbb1e642378b1a9f2b3f7404d4ce18e92127c39287af1f2a01f467085951e8e1e642a0945099c3127c3d795c51f2a1d24392807d043e24d403b8ed516620024a4f84f3000a2b14195855b0b2216043cd92ad03ce338427792371cde12ec8bb4ce1893e33849c3943699c3130c7ea8ce09f2b571424f87491f2a165402b84171ebe2c6a7cac4f325a63e52700c6351c014b4eae287af0e9250fc194829d0b221e6c6fd92d29f2b527cae284f30f5e1d247ca84eb09ba13bc95680071e760d2c36d8fcf2212526c00587990146156c67c52ad85661ebc19592ad03fe1e741c081271c413e563a4849f0e4a527cae284f30f5e391419580551f2a1e743cd855b0b22079c27783dd227e2c3411094f9246e572e1d58e6ea46f482491b94690e62477a89fc49f0cfa0f649c3850b09863f7439f913e9c8b38640038f3b06961b6c7e7800b22f61e6c13b88af06223912a4fd5c509e61ebc3a48f8909de527c6d38e1915ca001c002949b1e76137448b95b7069657245fc88e8ab930ca414e904e97f30ef45fc55c78ab63712adbc6592b6d2fe667e827717f157163d787490b2e3f92ae1c3d72add57060cb82a112d23652adfc9ed13f219344d055bdaad60e34ab755bb8d1a17d48e055b98036006402a86dd0c45040e294851f0246040aadbc6c920b556d650889b5144629348358998ab67065473755b1866a427aad7c6d500aa0f246fb55ad866a3332ad5d5812b52561c6668006ab531b4c1e8861cab4f1f1457055a580661c42ad1ccaf2a1d56861a282d6ab3f2ac48195183a306)) (q (ReplayFast.packedGroup 6 0x1e9c558528f893e17542fa95450e4a3f049bc9229843e5602815c749042656b4081849f0f2e150c5858d4b26ea03fc9af902aa43f03fc9ac4d3b89fa05c469d4d138e4e25c2109c1030e9216542cb888d04261b249ef8d12a277295434a8a689f13190c32289a49cd341042a0850f03fa1254ad282d2911b16042cb859502061754aa285f919ca55bc9fd818b12da2af439dc19522b9084e109873b0f2e1ea402747978206474a39dc3230e9215042879348861725b473442138206160427e849f0426150c9ba85430b2a165c2c08103093e1d24261808b0616344c3cb888c8617383c3c6905b00aa1764ade861f2a220654346830b0e76283c5b9c72914111cee39d872925491cee52a8a1b148a45ac4d6430b94c608a639589ca842716542cb85810e921f5468986d50233359c6b8410389de1374081811916e6127c3a482130616175432987250e7608a41d58ce51ca62b1492095c300fa188402c9567033533962ca85972b8508a624f95450bf2410411484c300ee088239dc749093e04642ea87250ca650cc938821f2b020eacaa285f90bea39bc82081b509e6130c7d594e701350c2e081811916e644ec7c4913b19ca084c0818119093e1d2439d830b26564a5400485d90e4a359415682208617084c672873b2276040c08c8b730e9216542cb92412ade451c816917700821cf494786d506153a762ec95a926ad1cee39d82551d3a1ab28a3c5410a8640b435682552add44ee3a4811919ca084c39e873f17da533474e8d130daa47927c4c7ab0cb21b241854ce599ca084c39e8935242d0c2e5f687490f321e6c2cb833d03d20c2cac34ce582321d2467287ab1f12196436494cd1a25339667281190e9256b4109873d17da533459d91e49aeb1cb44b84ce599ca084a446d333111934ce10f921c99cb165c2ca8749093e04642758b7309e61cf439f8d130daa1e5c55e80052ade1c84672921d05ae0ab47794d139aea416a575c2172abd084e08c849f0e92344c10985d50ca60eac39284bb22ee01f4ac042139a2604642758b73093e1d2477a84f309763b1c109851f0b2a39140148aeb0ab6546a689c1191c8a127c3a48d131a66175432995450bea1d0482087a309861acc21e929ea17f18fc4f64fa982ce26427b1c7490f42053c56285291dab0e346fb4d33823239146998d130e923b549fb879d0f46485a76acd130a86485a752c3d70c39394e369946c9c8b1eac7264d3396e6046427980290b2a165c575855b1a2613ac6998e450f464f6a722cb731c89393ea5c8a109c8b27e48fa95b514ad34ce9688935236d344e08c8b73093e1d2410985d50ca61c9493895450e8213cc10f8e6f20824cfc3d5878d005245749af8597032a5472109c119042616542cb8d13265256da689c4f304262dcc08c80290b2a165c5758749093e13ac6899271126e176402a8ce49a27165c2ca87491a26087c0808fa90009344e3a4811916e6339419a92d1213d33962cb85950ab625b49f78f3b00e23c8c70c8d1329352bae33087410f561e34a8e819519ca0c2e31185d92409084e08c8749042609463648ab68427040c279802904261d2424f811909d62dcc5de825124e224dc10b85d91ca6456449988db0016226c48b88871216220c0f982710106121c00f80a30d1e1bcc57580d284a34b4412843078bb2015a128c1190e9256b45f694cd2055084e08c87492b5a13ac5b9849f0cc21d043d590fd04a2006410985d92b521514a264251893e002410f81012806030c6a584bd0101084e3a480190bb256ac19b80ff0301040e3a4811904260a8414b81030baa194c76a90472b01040e1098119093e1d241858ef51a66040c2ca8597248209440208d39251e1cf41834251876a40b44b686d51d89040e77a874926564a542ec810322761c943ce82510e761882699cef50e92127c08c82451132176481692950a8216542cb903300aa2b4a185c29705420a8c3a4811916e613ac185873d17da0c1c699855b0b2e25b40028f3b00e23c8c70c949b27de56dc6894d338e9204641838bed093e4cfc3ce8043007e522a185c24502321d2439e8bed299a0c1c56942138e92127c08c84f30052084c2ea86531a8a3b54ac08741075639bc722934c84271d2424f811909e613ac5b982131dea12ec8bb851f1d8e487c0368d3324821d04ab787911c9d084e3a4811909e60c2c01484eb16e6084c2ca85971a661d043c8878d25e6066475293049a67165c2ca855b0e92198432c8739060e25b479d80711e463864a4d93ef000a344e835800a860f0ce484f42138e92127c08c8b73217e34cc3a087a30f561ab46ea8213060e08540a089371a250c1e1839229267d3d7e37594530e62478a6eac19721f934ce08c87490e722fb48a3879c9a273754a42430b8666086ca79825e831f42fc3a486d30c2644c4626411989ba13bc0c787a30f5a0c2c52687ab14ca288c2438a5f0c6628cc1de8b73142204643a4925d29d2344c35c8ca923820e6479e88c109e600747ce8f87136a07c433682a11c8a074c0c3934c861704640c787a316e6127c3a48f5f1ec634cc10a82971a82175ca428091242208f40c485eb02820c2a9bbc27d12fd34ce699818ea69b4cfc0c281d303b217f299fc49f27193d8e08c849f0e920ccc9b78f62a29745dc2e24f638666452a722c5950b2e1e44979819304c6) (ReplayFast.packedGroup 6 0x16442918fad029e01f49af876c859313642c8810319b6150c0b841f99a7607e412cc5430f2d07e60fc806b0b22127c3a4851f0a463bd49fa8ff7029a44bc58241f980d613640fc85910206127c3a495ad1d3a096436989212af651342a0854305921b4c1738abd225509662c887492b5a040c5528cdb20b6150c97941f98206492c0358591093e1d2428f85231dea05c40fc861125ce48aa0fcc5911e0105c624f87490b22148c28f95ad1a9603fc9b4801680d701ac24f874903f205c427085d50e4a09648728539111a451c28f42598e921b243cc87a11ec6187c3d982591ca54396872874909c2175424f872502e207e403591470a3e14a42a2904100fa3524aa283ab00a5451e2ea956b1ada17d4a739548a1cb13842ea817103f201ac081849f0e92150c55f851f228e55ac6b650b78c92286a729c7a11ca642dc2ec9586a16f1e8419e8e5303d20f5c3114f6380b63d8a5f6c63f14a9084e532863d14ad063e2ec805282e307e40358103093e1d24313818f0baa194432b8725270e084c2a285410a8614e47b58bed1e921b4c3088c4d065a05c410a920282e314e424f872502e21a342fd93fb283e50620b8c6b70a72150c2a0849f02e228845258a63090e1ba445f920311664fec911868b216e014a0b8c6b70a72150c2a09041093e43949fd9223219e17ec02981d9072e10249ce87371f0a099c0b88378a1cb15042a2849f0e4a506428a807d07b251127a4c74902063dac24f87a121ca3d240cd8c4d1a9254248af4bed8206084c29c818f0ca2150c3a481f91ed615042a293870cae00ac2ea862700d6127c3ea8bed0f321e7462686b7029e0cec0a9814928324fec2fd868d13f6464439b8f8504ce025c074519191aa347439391308427063c9c38749093e175439286570ca2189c0fc806b0206147c291807d27ee4fd45d387a101e61adc3098053082a0114109888d280a13b404d81890bf61a344fd93971f0944c653289b518da2842109c4fd0426039c8985147893e148c9ba93f501e650827d6c49f0a3e017402c8d6d27e9063e69d818e9e931d2402d814f06762b1429485d9071a3d227cccce523a5063e081924b031d3dae36a8ccd0f320cac3ea418f820607e40c7888d23a53c063a49422911b1e9c59d418f8206474c0818749093e07e428f8ef526ea148c0358b3b19ee1ea49fb84fd00ea039c08f94810f42010c305818f044244da0fcc1f91e0219444464f0183f234ee3cb8ce58f4a467a0fcc1f909c222362ea888d07563392270c10300d648ca0fcc1030b2a165c0fc85430616040c2ad858103f214ac2a1806b23a617542858749093e1c9427080550432480a270d1d307b20edc4fd872704ab29945268a331942288a0fcc5950b2e01ac6838581020607e42ec8f0100aa13845d341f98daa16040358103093e1d240fc872504aa34ec49d4255893e0eac1098ba71d8a0e3494f41f980d607e40818595093e1d2434186ad257209541eb838d27b107e636a858100d6040c24f8749226e07e495c8ec50d06084c2d18d3b80ee01f47b5421380120eac9ba822083f3127c9028385071a4a7c67b406b8206084c03581f91a6e4cb2699c7291ff50b9e2ec8a8d000d07e6109806b0ca2127c2ca859703f241042a1850b05ce47945ebc3351a660152173c6c90bb24a0c4b68ddd03fa1c0c0f782550c2a0e5a0fcc06b2132084c328879680d7084c081849f0e9207e4ad682e70baa195c392821f00d615042a1853919b61b4c7cc8aaf8e92040c00382c9a99a0cdc07f8fac80d71d2424f8725042e087cad6810323ee147c2918ba726be2abc07f80f90592026c003841900d61e7427680e701c634ec02187d517ae0de2173c1f90426127c3a482e704aa3bd462f86ac85cf084c08181f90e9256b424f82e70a722bfc28f8d4b01fe4da48a342e78426040c34182e72496040c3a481f90426127c28f85231a96451e8e98d3b8b462e6430593b70f4210f48c842e78e9207e4ad68103093e17645469357000e1054a66833701fe148c28e85430faa42b41028d3a83f3040c24f87490b2a165c0fc85d50e4a087c1738d7112da168c68942e78e9207e42ea849f0e4a085c10f81030b02383c19a909f00aa451c1d58ba709fa02541fb920283f70b9c0fd837887ef2c643ba95072a2107e62ca821302061a0c0fc83f704aa3c047a692b912d907e608185970b2a046408185810e920cd484f914703f2015408084e11ed507e60818581093e1d2419a909f228e4dd41098683032a1b540d18e0f0ab6189c2ec92b9076e0e3429380f924523f8ca88868d03de07c40fc86b1084246345108a4b14c6283c2438c291182231c6b08cdd2a460fba914c6ad0faa112c85681ff261201128a3c5410a86143c7d6d3490fa9084e24f8749042640ac77a8e9d0b2a165c7d692410d9255bc82d8df7205a01540808d38a05717541d592290e493a763a495ad252a3bd474e4fad8426040c3a485950b2e3a04920956f0bb217541ae91472066015482d878d0ede474a109c749042656b47d6902b0d921e8419b905b254a4b44979cd4b26bd4b4682d849f2082015c080852908c611ac311819b040e1c440ef8d0aa54b1764ad4502b84261d2494792a520553eb63a495ad048a4374199821b0da63eb456952a58e9256b4081849f0a722bfc28f8d4b01fe4da49af841923a6))) (q (q (ReplayFast.packedGroup 6 0x314191926306d1031601584bb01890da601581fd820649f20fdc1011242514429484630e22075c68540c5820600ac2a1817100d61d24062801303f6474ca0093fb0bf907ee081920283f31d24122821b21ba0b5c36886cf01fe2b4a062c1030056150c0b8806b093e1d243ea80c52406085c9b98cdb0e4a25d4aaa91d2818b05c43a4879c805705c4035849f0e92147c291838903f607f4035810303f2004c0fd849f0e9205c4291851f15d2181c3d9904d018a244496b8d6d25822edc1b1820b06d213f401580e89223127c3a481710a46040c9ba80e7029e4f5a073c7b319ca127c3a485230f3e1b3c08e93f5174e03cc76180e71221181e5748103093e1d240b8851f155e4b5c77a8d6d09fa181c95a906f1a8217ac92846078206181c0fc4ae982e22abc24f91f6955f040c0fc849f26ea226a465c62b0c6e286a44dc1030c0f339490141f983f601ac3a4849f02e2147c1c4852303f207f626b8079029a4d7c57241f983f6127c3a481710a46147c035810303f20fdc0fe860725ae3bd4954843927fe031427e9203219e496c8e782a700564b7c074460782e2127c0fc83f70206232a0fcc1fb0e92127c0b8851f020607e43ea860711364aa4960923f27fe0cf244dc1f902062ba2303c06b03f207ec3a4849f02e2147c29181fd9a9603fc9b4889a83f3040c0fd849f0e9205c428f806b03fa067c0fc8e9d07324aa46b683870872016c8b1833d248a44dc1ae93a90e5627cc4df89c11396181c4e44413963201143ba81db0bed07e677a81f883fb05c40fd849f0e92148c28f806b1a9603e407f93690b4607f416291370eea2c642ed41fd90160b3c8538413208907ee0358749093e05c428f83890a46017402c8d6d03fa0cac0fd84d709be36bc3ce80bd12ca4fd410d8d891a2107ee0b88749093e147c02e8d6d00b24fd40b881fd0f961d2424f851f00ba35b4081937500d60fdc291892106562e9c76180e701c607ec9bc889a87ef1ea459d41fd80d61d2424f81710a3e0e2429181fd0da20fdc26b84df1b5e0ce405e43f783fa040c67283f68b031b443a483350f4107f602e817100d6040c3a481fd0faa50543cc43f78e92127c0b8851f00ba35b446541fd80ba12643a4849f02e2147c6b680590a4633dc9fa811f00ea0cd4405918d07ee01520b8c595155e05c4081806b0b2e004c0fe8ffb1a7627ea0fec17100d6040c00985810b2a2abc2a08495208215146728e690da207f438886af23a539a62cb85951a2534ee2c085950e921b4419a8e68955f2abc08189fb02e201ac0818013155e16442c087491a763a748bb83ab0766165c2ca8d070b02165424a8f491e021aba7a4c6d10e2207f40228f0181ee015274ec49f174e4a7c27e8095011655242eb887c9a7705c46729196955f05c46728103155e47342cb81030b2a2abc7fd817100d6004c2c085911a763a041d58e53a066015269dcba709fa025404586af203a17d2557c171020633942c085970b2a164424f8749232e480c393821726ea25c43928e812066555a12ac20703a607743884171820616442c0806b0ab605c429585431c0e1c9c52f8a3314460ef412a461185563d5a0b8c06b0b22160430881710206495c703491186fa4b641c041718c2205c408185910b0201ac3a48abf09fa24441cc8aaf144228c45258a6314ba0ef43198487181d2abe3a481030b2216040b88611157e13f4488917707660eac1cc806b1a764ea455780f7163134ee2c8855b00d61cac9a24aaf8016236c55789169223127c9ba8ba7253e025404594211632175c3ba8d87276d18460b885810b2201ac3088d3b1d020eac819889b8016236c48b889b1222478446f4e0794c629a434882c89a77040c30885910b022ba624f88cba6ea480a308c1710b02383c2c8806b02061d2487987910c220e6474083ab2066002c46d891711962abe44d8607122118465d384fd012a022c58c83f72a22168c9d141718206492c0b8859700d6040c3a4861122ee222c8e948b18ede1dcc9ed9458911733147bb94131c0d1db63d4888a82e3040c925817089c34634270417180d605c4308838b0bb5184603581030b02164424f81f983f213865318a550d1e0b220fcd375231905c608184e10e9207e43c6817123a61466748877282e3040c270817123a513862ca833529821ca46b841f98206474c3a4879b03f245dc07c8e812066040c03585910b02127c89b85a3214a085c346918d059328845188a4b14c6033452e41f9820605c40fc91971ae107e608181710b021f542c8849f00d616541ee874903f2324402a41f9893e56720b8c06b0b2216541ee85810206127c3a4913719ee324427e85a3012a0e5c28c8415058e0112035c06b0b22127c0fc85d502e21b243288daf17423d8cac3417183f2175403585910e920b2436986d502e21384820861109765512308c06b03f20b2436986d502e21d242c884e10206136482086b70baa127c31393870c222ba426b84090a2a439c25e9419031251242fd82670d1a4e7439b8a211496298c243868b11621ba2270c5d5093e1c9428f8523255201f49fa912f25cd05c63a485d5093e1c9426c8591043e005c9ab841502e2150c55742c98e9207e42ea849f0e4a01ac26c8591020636bc9d982c909c215142a085431e923dac3ea8657065a443430e44e19b5e1d242ea849f0e4a) (ReplayFast.packedGroup 6 0x127c2a191f687fb040c1fe91d294df1d247d743fd823a071c3a4849f042e150c58582f10a3e03fc167833526d2127c2a1883f0a3e171421e93b6838f047401581030e920ff41d8927d038d164601583b12aaa2a3a218c02b07621d2432a928e87fb040c163d18d254d071e24f85231a9603e4163411d8206071c08e89fa844319bc70489b3116a32a48bd411d820616440e38a31149635c4015811d0762156c24f8749066a08842788a6f042e265c5d385c5010640746a089e507fa003c7d18a0e801f059c139800e87fb31c440642218206071c6b88335023a088490e821f07f9071e015811d0762165c2ca85910ab6127c3a481c72082150c287843109e20624557872126da02440028cd5010200cc04e8e110bfa0ce487d86271f0a23345c58727099228ca557cd412a8a189c3378f85119a2e2c5604a6f8a1e41043a48aea886307f40e343fd8a16410401583b12aae2f5caa283f787fa0f620e3c02b023a0ec42cb85950b22127c3a48ba709e2071c0a085c507ee2abc94f840914de07bc2188abf080e5524aab92fc957f189c3378abe95831c9c519899918ea279a55fcf85119e22cca0489fc955f071c3a48217155e0c8c7d14aaf893e04740e38217124216441fb802b09e20ec42e28dfb174e020c2cb859502061d243ea8d13042e0cd47ff8727218e297c4cc8a1127d237d45a19026924317545cc43f780560ec42e281410b2e16543fc8b192aae096641f8d06838f040c0e39202844304743a4849f00560ec45d384f11d86149c11085970b2a00ac4b6800507ee1062110c02b07621d2419a825883df19548a341c78e92127c08e802b07622e9c2788ec30a4e16442cb859502062afc87987910f1a2abc49081ef083200242eb8725044227dc4fc896d038e064c31886b90b0338fc66541ef8d5216020e3c3b1174e13c439080771bf6088413181ef0586071c0e085f8955f1d24015811d21e61e441d88259a6de0962490c6550baa3234ad990aa8e034ea46c886b11a921db20aec15d1dc10476380811d020627ec0818a552396040c6b883351015223639287f7842e27ea380c103023a4a9a1cec39d1582103a12ccba709e23b0c7ee41718a864f6c3b7877302e2515a08ec2590b2e165408e8d070056040c3a4918d0e0208642e28091075a45dc07b804523a61db69d48e85202d1c068cb802b0a76127c081802b231a4f6c3fb879109e204743b685911bf61d245d3929f0e0208541328725072a00623fbc6272b5e29d2380c4f1218e020c39b88d710264f8a218c38d1c1910ae218842b0b5919ee1e483968b031d243b68d870ee914ee1d1805487ef01041d682c6823b165c2ca811d1acd0e262ec8054823b040c08e91d2858f38cc5d3411d823a0cd40158749107e1dd485382f305ea0eb49b7937083f7198c0e5411d866a1ab46c8880b066a16540158749023a05c420c8e5282e3127c1d6843d2712149a08ec00907464dc49c482c681cf127c2918ec3174d0316319904880d70a5412f402b8056136401580c50f6a1d2424f81710a72147c57f806b020607ec00987cb07120fdc36792a9023a4ff49fa84910e0203cc196804506fe0bdc07343f78f6a1d2424f85390a3e501c3cf853b1ad90e263da87492a7d07ee015874902e203143da849f0a72147c035867b03f64fd49548798859318c431b8a1e83f71ed43a4849f0a72147c57f832302023e5c3cf92c108de1b6c26181e709da0b3c1728f94818b1d2424f8171005614e428f8409111a01ac08180c5144229745348a3103f6298c16489fa83f71ae43488f0318d503163a4849f02e200ac29c851f111a01ac08183f7033e0314276838903f612442468d6d083205041ca804529c6474a1fbc1710056223403582c909da0e263938a5f1446284492e89990c6e2a9c46a902685931d2457f80ff093e14e428f87b103f61244246841926d20cd49a941fb8f621d2457f85390ba613b40bd40c5820605c4015888d240500ae0b8806b0206127c3a4802b1442292c52e80c514d20b240fd8d1b14c61ae431986911b06230445f8ca911661cb47048a550812147c8208541240618040c483b724460f6400b41fb820600ac0fd89fa86d3062435185fc83f70b24081802b018a29a403581710e9224840098369208215040fd920a86d301ac24f87490a3e148c6a5838901fe137c26b80bd1c2a4372164c103005627ec015810300d60314703801314d205c43a482c92082480c3968a5526c6538a164c02b020601ac0628e0702e2127c3a485231a9603fc2c0935f1ff50316015817100d6040c24f87490a862cec3d28b0b07ee147c5078389018a135c26f80bd029a01e4164889f282d0b263a4849f0a86147c58590dd0666202c9548ec319ed03165108a5d14c618cc35c8a4b090e150c4b9849f14620b241de8c6b0d263cf44568ca915b2337446083eb1f3a0e647d2937519ee16d42b28ec30ad2031c3fb402b818a506c01541f9876e0f9c7e340c586d200ac8208749018a0c8c93140c5818a0da410b802b0a823c5c2a1904102e201ac081892103f2137c25e9235047a060c1604975840a376a0fdc49f280207ec00b85d7075655120fcc33303f12486081849f0e921f5466d953d0f3a0ccc4ba8ab908de135c26f9502818b1c9c0624911840e060c0e9460799aa5112062c02b0a8627f401590410e92)) (q (ReplayFast.packedGroup 6 0x5c42ad8c530e561fe44dc8df518ca192447689bf171a136c27889c118ea26026fac7f91372156c27f8df525124c9447688ef11e22ce468e8cdd1c0e26fc278921b0e6d1fe62a1874505f61fe43ba85d70bd2335447b4e079dfe37ec4e24df58ab600ac27f85d50ff2251c4dc89c51762319447688ef11e22ce468e8cdd1bf637d439b4dfb890e32e429bc6e90b6a045429b4df584de09ec9c58de789e226023fcc5430e8a0bec3fc877507660eac2f9922311ed314e2a1874508fe05c4015872b13a20bec62987750bae17a46c4ccd51175314e2a18745093e00ac17d87f90eea0eac7409177163217cc8ba80f9253d14de3498536885710ac77c447f82e2314c5348d3b14aa00ac5358a630ab631944768b8d13ca13fc23f88f91b12376e51884f11b5f31d44cb4d8994c635c626d88f888ff292c35d8c6511d622cc80388ef1a3a23b4451868f0dd211fc243839d0bbd359e13d87369a771f0429e8f7898a733942ad802b18a623e431e8a5913be31944768b8d09b6342e5158c751a15346e4ef827b1a1713c44c84c538ab605c42708c5319971ca44ef4c5398a609ec394918d1322324698b89f498a700ac3949589116321b43be44e1805644a20b8cccb02e222c45348a6314ba13843198a2109d200ac3e98dfd13f51386015855b09c12a76654892594ba2a7453148b182e234ec0b8802b1996342c53689e71422297c18a8275124913865358a630e16297435c8cac82e3332c8e981710a7a1d1424f88b1192213842e0851889c333dc2e084ed27b63cdc629417180561f4c3a2854311624f6c0b887730a32429c67b8ab11a72138426f8ec29997332c68d8d3b9a16299268dcd1b14d2279c69d8a109a9313b45604d3b84ea00ac53683151bcd346e6658d0b8056342c8794ccb9996474c458c02b1162342e2e087d29163150c3a288b099cb1ca45294ccb9996474c29c874d093e17049ed85190ee633dc85384ed15623b2266dca0904ea1cda665d1d300561f4c3a6849f0a864f6c28c877319ee429c5588ec70a4e40cc76184df1bfe0b9c5e14cc584e6265a303cae512ba181a65bc6571e593276a6b89fa991b0ccc3ce4c7193460a3c4c34c3d8daa1e621c9c5d522dd060636893e482b3198462b40c180b603040c08159008204a41c94bf1a2263ee2372c6e50c052fb607f8ac497af1a8c3884bb78baa194430e4ba98c06282c50e8f9d135d2d0e0b381f106b12c7e4f1826f13952c2e0898bf095ff3a14a3c4af7963e21ea574c0f916312b4e3ce8b5706464fca035c21500d52af65438197016244e455e40b1832e4572035c0b100d52afe13a89d2955f1924547c64b134929ee0b389888c8b29e4531864514a529e66f68f09136529be47c8a6314a6190c50f48f991f22fb4510496d8baa327247cc63d216d226e48d8185008915a62b488f88f2f09d453d47499d9a1fb232dc6530baa55ba303ceb915ee3862186c37b070242b486781df024e0c322cbc72914891656523863714310da64658a1d067b190c52842ed852e085487542c9890e0ee477885b4823b49047374119859228743248a5a82073f541bf402b8056046408183690239046608c90410a8a1e5c081802b023a004c44d86af155d04663cb8119020600ac08e8013093e1d2428f852305da0ec42ca86070e924b5c24f8523005613c428f8d6d09b601b402e83ad07620cf48839085256a085412989328b2b127c08c91f705db127c3cb802b0e920464291851f020604740098ce50b8a05042ca86d10d9e165c8e995490bae0bb49db4597823a3394081921e8b2b1d2408c942302321e5c2e287492af2127c3a4852301fe171428f811d19ca040c9ac821714de48f478b453b832e4212218c4310a510da61d88f9882330474015811919ca040c1b440138cb6004a1b4c3b123a5046608c811d0056226c333879704321714048904104422aba185c199175104662cb8595023a3394081830b005614ec3cb85970b2a04740158103028229e44b6895d00364bf45478013080e123c022836902312abe0c485fc823316542cb810302312a3e364865b0c4529e63cb8141023a00ac44d95570d5e461244dc1031f3204723cbc89b0239191632289b08e03294c5228991135a478c4978a08844300cc80b41fd94ee29e44e641ef867244f20e3d2bd187a26020b8d0f302e1047608e84e90055047608181c713f6040c01581ef076204740e381fd0e920eb411091d28c0f331444f433d8e92147c95a92a91ada48fc19e879926be433c1b382190479088696b849f0a862c2c28f928d0e0107be0fe81c7023a08843cb802b093e1d240f7819f0282127c3a48a8f208215040c495450bfa175c0198606951f127c3a4852307fa4fd20f7c1ef0caa175433d8b312b011e5e11087968b2329947048a5e844307f40e3811d093e1d242a18b0b282e0ff43a485430b8a505c0c787f9080107f60fe802b038e0ec4081923283fb04743a4802b03fa0882235c6550baa5512218c46b196d0ff602f814f0f410bb602084152535088627880e6838f04740158103093e1d240e383fd07624dcc2188141151e49cc28f82ed0812298c80e8a5d14d21a44110954885db04741fe81c700560ec40a08a8f0e924dcc10b849f0a3e148c07f8aaf00860bb47d7859127cd2abe9bc8f8c951f150c58c883e87fb047408183fd23a6) (ReplayFast.packedGroup 6 0x40b402194412385457e32c874104ce2b54275852b0ec603f42618ba719de519426e84f30e66457c2978a43214a44f28afc9991422279c5368a331aee21d2816d533087e470c816959504191d8e07e865915aa30643db90b90e36453c18082350ec63a14a99843f0985453e3db90b90e3a1ddc3538b1101323f1289ecd6b13b6289c4c68a0513522f2400f8d4d02ce36b289ccd611d053f765c688ed1fb9444e18882cf21e52cc61eb90ef00ba2cc287dc19b0c4543ce95189fe9c4f389c4f34e0b9c1629b2873ca390d2a2902872cbc9144d43662489532a14b276c18a8a049ed726644f38d7714664fa46a6880c96631b2c88a438f874a0f241f18b3081fb0e3c3e187ab01fa175432c94e315aa22ac1d584a1008a17d404c81411a0a1bdc26e873d09e6130c71c8e570a5600cc1db87f9047a08548528e04871f03f42ea865915aa51ac62b87411736249c59883b7070a0f241c783d1179617d411b86af0d4213ac26181411cd614ac5e891150d6e1b247b58e390efa429647688f1171a3374263901d931628a46408a0281fb175432c95810432536c26e80fd28d62cc427790ef07ae2f447b9c19b2ad12f46aca8bd0966317547b98bb681fb175432c958101fa2cc2776ca6d1426293c4f48a350b22266a07ec4dd0baa1964ac0821929b61c6c776805b00b203f480e80b50336188427783d681fb3bb402c805b0e361eac3db84dd0baa1964ac0821929b6538c35780450bea0ebc21c83d70c42066ca7680fd0e9d3bb626e85d50cb2560410c94db29c62b5484290a51dda1abc02285f5075e49046c690b780ba0832852c61f2ad21b340025085976e1b2c32d4eed8cb21754ac0808d0e361eac3db84dd04323bb414b82af0186020407a80f70e9d3bb630d808d00821c6c3d587b70baa086432c94e315aa08f478b81211dda020484284fb00de030c0f49304a10b17541eb92052ad614843a7504d85de0b3280ec21901de453a80bc4b1097e493a07ec215016a03f458e80810a4a023422280449fef32bc8484fe78e9a27ca0bfc61f0e2256540cd4145824e05140bf4fdd91c222144de877d0a5e141428180eb1fba0b6434287589fbb091470282170f020c441664fc797260c54ad188ec9f731d345f34fad93ba15844ed4fa3a5461dfa7ccd2eb13a53e5e4e28a0713ba0c54a874f95a56601127c6c0a312193de61cc85de9eef21745c590349ed734147b1c18900893d2634f91849e67020c1124f09876e395a781c4f31e662efa0b1c53102c53c063a387710ede0bcc2a84ef98cc21d02778c6612b813b861c68ec9aad6106274ec1550b3d39a60e881cf040a0642729c5d516be2a1c1938ab89c670f241d284069b2f011458c8d969c2b1c8439183968b3f167c01585a483930724022437780560dda0ffc19503fe0742706ca3d149224345174e07947229144868a2a9bf71ecc5804df5a19e45940224ddb85ca485a6b3c3c90741352638e87191b2a065c4b44d0589de341268dd5950e2122ee25084a31175341668d8099008234144f48297047a3c5c4ff4d059a0a00fc0208c7313fd34162758a4f177e137468d8d05142613cc4cd8099008238e42c88c8514da14ac7428fe71a771cf411e4d1b9a0a284c279899b013200fc391821521b227a41d5814109862d9c69e8bbf14da16445274d0589e6266c5128099007e0aa48338e2d14ce1c8c10a90d913d20eac0a084c30a5634f426e8bbf149e38e46824d0b855238b266dcbf91469301e62985f500ba079c603870c98a717d42348717180f0ffc7354ab384e22acc3014b3b8d722982434c2fb0f761dc23fcc217047a400404c864383ba01122c8c5a9098a290c71c852f19090346041857d01a23c14486457d948635f424f809124e2176445d453796961bdc3ba44e1805627c2267c56f0ac227bc26c89f288ff2c8447f812b163111862b089f2873b1754392417182e2474a127c39d0b2105c66728ccb09c2029459d87450a86127c28f81711a761ca412788f909b6466c63288ed171a342a127c7291a76093c43486bb1a761d1424f85430a3e102477a87292336137c073899105f609ec39b87750d1a4e72127c6bb09fe319447688ef11e22ce468e8cdd0e521cdc77f8a451a3637ec50d417180561f4c27484ed09b2431c0b88a1f132a299c50689e314a628bc3218737119a2a6c4a6417189da431c204802b11f21cdc46788b302e227a48b086bb0d1505c62048171119a2bbc46788b309c21aec3bf9007062a28220b8c72919b502960b8847f0afa02944f241158d1a46744fd40a5805629ac531855b18ca23b46578a692722292c1a4849f0a861fe44e68537014a136c2788a31132e09b460340a58c4e00ac5358a630ab631944788cdd11da32bc5258a690e8a1aec5108633090e29742d685b50baa04542678a3108c20c64052824e899f00ac2c784cf2aed1186510855b005628c427e80c702d211341dc85a508c210247634537805629ac63288f119ba23bc68e88ed171a1aec4b984ff0a6e121c51084db1bb514de29b85ac8afb15f40b8847f14ca1fe4114457d82e2156c629857d005634ec5368c6511da2e346a44c5388fe156c0158c5314da279c5268c6511da23bc4788b391a3a33749018d670c62192c3248a5f136a288c1d883e29acf00ac53686bb12ee13fc6fd8a2309e2359c4cc4c5388fe)))) (q (q (q (ReplayFast.packedGroup 6 0x13cc27784dd017e38e42858a2b1406269c7548a15203a0a2400f86471cf5142e32c8ad501fa30642858e4e8a27032c0d6450b8e6619641118ad501fa13ac00c8e45183213cc27784dd126e02fc2858e390a2614542d881672ac5145610a88951122203c5c68aef0f020c4458e809d12663dec0418c028a2726dc5e3899b144a0a240b3801f1e39142e77694651c7244f42858a0313b240745a890608a1738e4113850b171a131c1db851311e233742d881671aee260a289c77d172a1adc8ac861c8a17225447685b1172a0cfe0b38982844f28444c389d51fba31d205fc4dd09e6196460c8e4509d603f456a80bf044e1adc36586cd067e1764003850b042e08549e391f5130a12ce50884b313cd142e24f893709ba13bc4998725010612f43a6852521e627d44ff877f11da203c3968bc2867f24dc9124227926e089c0609580844f127c26e85d91bee187c1c283d10282089c2cf833f0e3a085c929433f893e24dc4998725097a1d349a08520844f24dc26e80590336085429284bd126502fe07e893709ba13bc32c80bf031f3b54060956b1d4903060c7838900ae416a05fc0fd09de3bd40a08409093e24dc26e84f30cb2306472284eb15aa1adc36586cd017e089c19f8abb01062e9c28a85410a16144c0608c4c844f13bc2048937042e24cc25e849f09fe1d3422f890b0afa49c418a85d9264e237c34a8882817f1adc2778409093e137410a893301062aec3a689410c2e49c200cc4eb01fa196456a852b044e0a5c10a8e45183213cc27784dd117624dc05f805b031e2e0c24f87250e9a149420480190d6e2aec6b68ee69577480426e8aba8033187c30e838d00312aee93688ed11d6203c4598abb178726644da8a4d142230c45114525a5ca149458e4b83844e0a5c07e88bb126e02fc0c7865909ba13bc2798c191c8a08542758ad51c72245c5c18bc312d20cc400c84a118df1d3c3924bc3842a0a5c7908b1d003202744998083178620345778b8b0efa133435b83b71bed2f0e6018c6f0a5e26644da8bc3142131be50389ab1786263a601c98d140a26a45e1c2891b1d2e0e7118a6c922f28a4519852f144d02fe113829701fa22ec49b865909ba13cc10a80bf2a3e0984365801907a237da45dc227052e13cc27780290cb2137460c8e45042a14ac27580fd15aa443cae0819721a254d4188815321ee02741a1911723e2188c71c83b7045a221c3c08e22910f23b45c6872d1c0d08b6519908115ae1332113c4dd09e60344a7a82ad183214ac27580fd0cb22b54113822d13ce14bc27789db13a6117e24f82170e9a1c948ac85c51dea40ca116c65915aa13ac06894f5055a3064113822d08be14ac6018917110e22ec508852f140a127c6a5890a910f14ac4cc852f131a4de46a58886922f14ac519852f144e236e9bc8d4b122d22ee29584b30a5e0c1c3b1c8bb0afa290c9918ba6896729b48da8c8888bf196456a84eb01a253d4113865929ea2b544f589ff130a27bc183d3d5172908b632c8ad509d60344a7a8e11045a0c1c4f5422d9c22196456a84eb01a253d4113822d060e27fa116c55b172613aca7a8dff0b3a08b44c283078b3a127c10b874d0e4a17645c18bc2845b23cc3f088ed195e0c54295827302ce25341aa89ef05b2085c3a6849f1b921c942cf91f1060d089e50389dd149e263c5148227045a156c644422d93ba263c51480a3149e3dec51b852b13e6352c601937911b5089e051827318dd034629584eb01fa196456a876301a200ac72287ab0d9213bc13382af09ba05fc11389f30e964ca46ee8ab7222a0cdc233859e844f00ac39985350a6614bc6b589db1472257c4c68a051352289c323801f02ce028c06a8811101a218454d847b207905fe4cc89b5149a28444f38a41144628cc0b38f8d003e028c78340d18cb22b54275852b0ec603f427984dd09de089c0bf822d01a2117c10b89f288bf335427784dd09e6090404184b31fce1c942ec88da81a313cc6d68a1313d22efc4cd8f0319ae059c4ff80d108bd36b62978cd51b5a281424f89eb1217085c3a687250bb2242a6d6c52f19aa36b44ed9159093e274c3a692709b5b137427994fd1aef2e544768caf129a42444bf422d933226d45268a1113ce29b45198a231aee059c139801f014635346d6417f89ba13bc279865915aa13ac295876301fa08b42ec84a11eea06341db838507a2010c0ee84c3092a020c118817f0e4a1adc7f38f6b133228444f38a6d146609cc18a90569ed713cc26e84ef1fce1ccc297913d09e613742778fe70e9a27fc93688ed171a27bc4e9856724c21332116c52b045a1c6438f818d00860ed4261809111be2f0c9db8fa0845b06340ea81dd1b1a3dd2113c0fd044e1cf47b58239045a24ca7b5c0fd044e1cf449b84dd09e6196456a84eb0a561d8c81680831ed6457c2ec9186a2bf196456a84eb0a5613cc26e82270e7a03f449b902d010608bc25984ef0e4a457c7f3ca0713ba293c4c78a2919ae3f9c0518a371ef63c146c7515f8cb214ac113873d01fa24dc816822f09661c9456a84eb0ec613cc26e80831ed614bc26e84f30e6644f43a691f4a27b290c4ed898d140a4294139913c9ed7266450889e714da09cc7b5502d847e45b439184c31eea0e14ac0422785b213bc27580fd0cb22b543a08235044e08cc8af902d1e9a0d741c28f74a05b) (ReplayFast.packedGroup 6 0x1400a895d0efa23b44798b390fc2384413a83150e6e1ca4395862727de3ae42d181871ece07345a18f3a9c2304e47fd89610ef2001c00288e91b5a54dc39493ef0e563ae417894789b5b04e47fd82932089005e00380050ab6159c2b080169b3b1d0c57c4d8f82723fec003800500362574313863d0c624fbc1a58d758baa18824b8c88312e134ce09c8d3295e7082c33a8d9c92c304e47fd8007000a220c46f88f791ee4112441c1390e4e3fea440c56f21ad210e35f8b848d373dec2b78e62827304e46c7465b8ade329a09ccdad09ba4424002800715e6002c09c834b0c66196c8f7911c8cb700140038af3001604e41a584dd221200ac4b0839ba06a21ec5538c6a827300140038af30016121c26e9109003600544ae865b110618fc09c88810cc256e4311802b0d6e3f6434789610dd2547446082a1056e2e347e78f8d1e7504e6002800715e6002c00d865b110613742d4859f221235d409c911d005625842ae906b00e21ebc443887c827335d400f8005000e2bcc005801b0cb6220c31f848709ba442442185670d76384409c8e83073630cc4788cdd1d9e3b6c2da41398ace18fc243885d10c23584577889711821e14767869b0de21ba43eb81389c233ab442e847a9aef0ca41314af395e636b26bac4f31e752bce26e910909e63cec579911d1aea01c46bb8fcf060e363a579c3e11aea35dc00380050f562bcc46f874321863ae498e87ab0e86430c332869f0e821dbc27584f316ce155415c820723852bce0158961000a001c26e91091aea01c46bb8fcf09d613cc7918af31e76381e2ae8c849aeb38446ba8dad89de526a6bacd751b5a35dc7e795b7069625740038005002a2bf470c87c517f23cec15a87409b5b35dc7e78d752b6e0d2c01589610c4e19c4a4d84dd22120ef43028f43115a028c3fe8f3b206a13e47914d7592ba001c002801515fa38646bb8fcf1aea3ae415480bf1b5a19c4a4d8e071c2313748844e07869613cc5fc8f3a9bbb41547c1887a9b5b25740038005002a2bf46ba8ad51d712bf63398afc9aeb44746ba8d8f89d63c8a6bac4ef293613cc79d8005000e13748848d771f9e006c2b38f650696421432c88831eea1c6457c8d749aef2b9400380051aee0a74592887c9aef2b944ae8acd1d7235dc6838fef294535de002800709ba4424572895d159a3ae4791859f1aee00acadb87ab09de25841a5900d2936157470c863b19161adc397887911bd35de2798f3b00e23c8c0b38005000e13748848ae512ba2b3475c827f223a35dc2b38d8f11be168c132831106862d747f5949711e1363e1228d8e9aef1cf46bb4d8f90fa14fc132831116ba397c8964d77800e0014a42821b2a6d330e0f98ab2892f2c842a681df11fd0bf634f8c4684b313a41d8801b00a6015c02a80151e4609643338f490d3e101c2fe87190e3e175427784db09e2123c57c834b1ff6442479d807105fa35dc26142fd8a56150c5b38961030a157470c86391239096602b805500a63c8c1d8801b002a136c8848cc30e32175412c852b0a862d9c2aa89610d56125c2ae840709de13c4313866f1ff63cec70c891d051e01c439b82fd119a1dc457787a9264a447212cccc30e3e1c641d8801b00ae005426184f104b2125c20385e11aef1dd49d48f3684b3014c02b805500821aa412c809a99870ec46bb8cc30082010c3548d970bf619bc0c5883f10f9330e02b805300aa0ec4005801b002a125c20384ef09e2189c32a866f1ff63cec1a58e19051e330a6bbc05700a601541d884db2212002c791852b0a862d9c4b095450d5611ac2ae866f0cd617ec1a584f11c323fec0c48f3b26fe35dc44a815d8b62058c0ae85ac9af72bc4a464d7796722e34029805700aa40d439b8727293618c446f8f4925a5358e3958ffa90d7001c002878116ba2c242ad8017a21221ac25280169a7f0ab405f445fa1763fdc42342d388be28ca166c2d30e3a0b3266fc84515de1e048df4c4d842a3d5a28ad4a50a2a445261acbd12b2a1b346bd44d589aa0554ab74c318baa395c60ccd630c41300e54383d3032e195c2ea8cdf2b012f0e17d869f0f7e1dc25c1c4c104812dfe25083ab098600cc2fd4abb854a4ee24a0c95f005625ea46dc7c1009e15440c18b7e9177159c2ae89e90056276a443c74b2a7d043e0b2810f06b51d8e35f8c348c2f3ddc700457d8c66121c00f81670b6e225441288408a4b18cc5e64515892a010c106450b8e960b52259ce0b0056439a218c03f0ab108b67c68990844f29b42b08a40817f306427580fd28ca13cc27780290cb202fc48884dd1c8a13ac113855b1c7213fc820822d11b627ba116c55b0ace1d8c4ff4227845a137427986591832391400c84eb01fa2b54218845f044e46ea22fc4b31331089e32c8ad509d600647228c1909e61374116843109de00a405f891101fa142c2d8822711da2e3419fc72d0992264405189de844f088c7028b5d044e429424f904108be1d3418a890b0202452a113c22720c20cfa285c0fd0cb22b544488aef0e5a4c7a218ca351406276480e8b51172508b605f84f309de00a426e86590e82306472284eb01fa085488795c1032e352486883110e3e17640e8809d00da1bfc31183b7240a10c471c822d0a1646ec69f93c68a17293c5148a37110e244a05fcc1909d603f4a32865915aa03f427580191c8a)) (q (ReplayFast.packedGroup 6 0x111c35a8df5012e08c45d1430d832a398c10c87212b021c8c15283e30d5a082c186843d089219ec26180970462552a186c1951cc60f8c356820b0d6a086439095810e460a948678df5008a025c4888029079219ec30e95bd0dee0c320cace6304321c84ac0871d0e460a9457c89071cf60f8c6c88e5f0d6237d40ee80970329397e3918721087a112433d8e5e832b1ac410281d3039600a40ca83c90cf61874ab586dd0056106a73dc2a50756111c6c886b11bea077404b8ba29cc7085c33086572465015e32e86ac80ab015c02a80049cbf086438e87230e42168c5b883970f8244bc9ba430d870605241864ba3888e0e8c02280291745393e152823d249a00cc711c4470985387e261849d09f9013633984f3201a00a40264e198d9a1b2c0024e119c3e135a6d6c7c1127a0df21e5c3cb1c35363e3d78ae09aef1cbc4e04d75a9aa272a6b1d29f2312149a6a6c2951ccd34ee04c80449a671b2474b4d278f62161c3cf4d138d3e2e22668c91319832b5c7bd4c3f8ade2e3c48940018e8600041ae8d40975f0a4c9dc8b67107d2e7e509802b140914ee19c833b0a7600121d2c2ab004a19bc0c38611296e2f2c10c83a52b012ae60588c03032e2a1c55c815304c20f4c95d486ba2e2166c2cc886a968719b42ea95c1043627aa576d04127b12b962a6877295bf19b44844a998cde2db24b8c7471e022c642a982f50ee525767f789d2927715bc660493793d23b644ec490b8c9a209c4204903888a2e7a47bc33b000923a6837879b08ea1e722f7c05d06890d2e14b823c825b04b41a5821705e217ba43ec34b0a86352c8198e810b8917be0488d3a8a7f07740c6434b8bde20fc09682f106961aa443e434b825a0d2c2f7883f0d1a1edc3d187bb0f7214fc10b82f10e8e202c16a8311029e1cf411e87f91e9e10f424f851f09ba156c6ff85a50e7213bc1a2933d08e252146fb88e9149e299c5308a35019a2892474d28929de4724476889119522bb446fc99314b6291c6288a1c90fb1cf43fc45ef842e0bc43a385431fa104b617887470ee604b42a185ee825b0bc43a387710ee611240e68217025a01145ba8075203504b601f812d1f8917be17887470ee6085c7e8453f85e20abc7f9434b869614fc39e821705e21d1c11e8937013242c4405453f842e0bc43a382ad047a024404c8b75020a053c405434b85e21eec3dc87b7042e150c24f883f0d1a0d2c15684dd047a024448584b789de2eba1a5c7bb0f721edc2a1883f0d1a127c26e873d09de24dc4858bae84b3213c28280eb05a9073617887470ee21dcc58c807182462dd200dc7a30e860aa443482fb20ee01c400d892909ea19f2038c2fb0e8621a415487a3219a2c642f7938e8037006c1be879d0252388200dc32d06563f541c181d9041d00560b385b680170c043b840078d1e286a002c005000e006c00a8e19096e0d2c29f911d039a21f40058d8f1a664fbc2ea893b22561adc32a949b1106237c4b0807104b2235468e8c6d1f3a1a3485a8f2290fb14fc88e8007000a006c25b834b02723fec3648bb71f9514fe4b881391ff60014003853f11ee01c229fc00512ba001c57284b7069604e47fd80151c320a2c12c88cd15de006c29f86b70d76188c969865115bd096600a8e1902723fec00380050e5234549f78259293514fe3bf887d06220c5429f88e8896f258403881391ff6005470c828b0c721cdc54c84b70d864472435c1391ff6005470c896100e20a2c31c84b7223a1cdc4668a9b2121073600a8e1902723fec572800712ba001414581cd00e1181e35c955c8bc323545538c3e896f04e47fd8d13002a386409c8ffb0c72001c002874312c201c4145873711aa2a9c43e84b722f6427496944b7800e001400a8e1902723fec31c896100e20a2c39b88d5154e1e948bd800a839b099c13c8d7711d100564818014802f18dc6928ad0802b25740038005003634cc9f78d0706963ae40c38cd1002e44744b0807102723fec44188df0e86168c12c84b71ece526c89b8f3b0c6e1cdc46a88d7002a2a9c66e86690bc2002c8608c6b0f4e44247918fbb02ce2d0a00ac8d90fc223343038fcf1a664fbc75c818719a2001c002886b12c201c400a895d039e073415581f11e760d640b38f2309b235348844d078cae35d2303c1a30c0d33464b08071034604e47fd8007000a09d4140860711d108460ec82109687156c5be486b8622005c88e802b000e001444188df0e86240c4358d06920704e46b1486b800e001475c8cd105ae041417782ce802f25c4572800712ba001448188e9002e0c4443e853f8a7e099200bc005000e005c00588d110d5005e00b8f23000e00147f7887c920721ac4668aef12c201c418a918b12c201c418a886b119a2bbc0038005120621ac4668aef000e001400d895d0cba349c311486b82723fec4b080710ef2001c002872711be2d0c13a886b0e521cac9f78eb9030e1b7c76886dc9687001c00289610ef22b944ae88e91b5a54dc29f826090d7001c00281391ff61c9c46f801b12ba2d0a00bc1391ff625840388007000a006c4ae80170d6e21ac39388df1c2209d45a1c7370e52189c9f7862304b20d2c31b949a90d72334577896100e221ac6838007000a2b944ae8b930f0223a429f831104c921ae00b88cd15de1dec435401782723fec6898961002e04e47fd8071000e) (ReplayFast.packedGroup 6 0x3d720e0c4f301a21964865812d13ee432c0968b1501a219c431387b721861d0c0e089d712ba27a47d686c319163e6626e89ee8383432c068812d0ce227b43db90cb21861d0c09681c121e6034432c86710ce6137490489ef19ae0ef41a0898483831edc861871d03820aa417d8f991765432e1ff90cb01a21964a3489d301a219cc4d080d10ce244f44f6514f97f2270289ec4dd130a2fe44f750cb81a219c432c8673038226b450d8a5113be264426e8bf914553f46068867113d93e6625e914e970f26944d38beb135d2c563db919e87ff1edc3a38fd1169503460e087b707fe1d1c3a0826709ba13ac27980d1162a40346bc89f5256a544c4fa933713de2e1c5ca89f2970f23b465792611f3103461ff87450e861edc26e84eb1c7213cc3a0874703821ccc9518297055227d489e90cb146a280c4ec8b87172603444788cdd2039432e4f989ff13a627ac8658984a27b44f451b52a387fe1d1c95152b58e8e1d0c4ff52ad80b6016436f4feb9efe000c0c088f68103020402943ff8f6e0ffc85c8feb2547070497a40038006162c4874d1f8f36055c68f51e5800a167c3688ab687ff0ffc3538b669e1f3c3c51c4c5393721cc44ef43ff8f6e1dbc3b8812f0aaa01140eb87170b9213bc8e141c18f6e199434f83ff18a61c643a0876f0ee204bc0eb836f008a11142208d73038254ca481c9030edd314e1ff86650d3e17dc0ea87b723ca52a43a043ff8d3e19943db83ff09d6314a1ffc69f0cca1edc38b87190ede1dc42e4945d025e470c02283ff03b635ca603cc53180e17da60bc74b0f5e305a94dc05929fd4a5633394eaa51f085412f8b29028e0492946c74317b54a0e38883750e1949f620a8052a2fb080c8be4d4382f21efc15382fb16020e0c6a182091622154492d52738a9a4e7a7cdc7431f35306660c861c8fbf1f7c79d526d8d0a30a292ec9e50d722aca92dc2fb24a71f043bb4f6586063d92925cbb10ef939064e08e410ace00ac4e8524592e226ea911c3b724453da62ea82ad030e32dc0e981d91ed148f64128d20a46721ec553925ca45726ac485c289003e242a7b4c1871ed10e4e1e98392a4533fe428252259ff2140a53dca7b1401488e35b8e56952b0ef454a521f94ca04b44fc521d8cda315a64bc0a31f1a09dc64b521b8146482e64b8f8ca3ef1d1c4dd4c07980e47c60ea820ca3cb344c34f90670f6e1994a71919118a6301c1064a898baa2a228f0c20d0e21472e10c8052a32b20fc4fd518b8a56141259bcb370e6d45d68ba830106062c648c551758e861e9c8ba5189812646228c8c7bd0aa254cc3bb84911d09462e2a888fea3130a5411e518797061dd28bac7710ee61aac2a8408d811a014a8b8cbdf2a6545bea6988eca08b066c08e458b8b1641127cec64d1f39457e1db8a86a2b336dc6748de2a2971d0c494512d813a1a6a895d30d118144763a187a31ecf1e747b3879aa22f11d42cf51099e76059c28085b4a1ef33a463250cd8f763762858c8dd0eb1421e56b948ca1033d8c11d5057992a3e32107c37d0706079410750458b1a001281ecb8519563b626cac6532a912d6e10f805287f70f5c8778b5a83f711c40aa800481731c6416b40b5816a014a056c1970cba3654868815312d2445c87b8623017202b40fd90ef005209540c881ce83f7065c32e8623210e0014100953503f60fecaa88710a06754b4798502d8bd6130a7fec08701ad0476ab4811d0c413fee254839c8bdf016c2f74ff78f321e6c42f815700093f9e26384cb0aba2f227efc29916493f760f9864103513f4685387b70aaa3faa7e7cf9d14250d0e02d805d06853f2e79d8fc58c9a22544128c269f774cec5114fa189c600a27becf7d19710d1616a82cf029e0d127cacad720a93df65a88fbe9eef1afc76c4f7591da41827b5c7fd12193d9e23a805f0b3d3d966c887709eaf0cdc19a80049e9f2d643ce909f0b37166c0024f4b918616b2124cf3b1e96092279dc48700293c8e04780529e3b085414b900300b2054c0ce8f2080e708549088f03200601cc958935d075617e2781c5d5179617dc2238ffc824b04940be4f018f924f72776d0fd00b24ab2048c09100a53b9e2fb85f503120ecc02244a38946128402944a9894e12a40294edb9fbe0012769d5972add0c3632b830c9d73266c4c6869b131518f631e8a389d4b230c3774e7b943215845124e6394b229142b08a389cbf0c841674e4f8c3a06e43124df5864200126b7c61d281655da61fca6b14621a6c51f49118c3e55a436e463d8c7a28f246dc1571add0c362ea8f56832b1c8410c8ed280ab0a940ca8231088e10f4221844907c60c3402a907705f63d1402985d9094219ec1cb802907a244bc46d81ff000a24449ba8c0b8f762c32488c7c102e6302c1be48db876e0a9417d823b1e8a19840e184fd11b64f2c3e0837b062227fc488919497471aec531491193f630fc35ac729147101560ca8231088e112402a830d8122128c261405580aa0654118844707c610f415280530bb2128433d8e4f012e08e401486ad0cba3df202bd119221d01560ca8231088e0f8c152823d0122014c02b830c80a7014c02a430d854a065411e80911e8a08c422383e3087a1764250867b072e00a41e8912f03fe001435682a5017e4e8427e4231854a38b48678f94832b0a9439082191cc656040ca830d0756))) (q (q (ReplayFast.packedGroup 6 0x469c51352e793e24b044c252e5938626e44e289c1137a4b044c052df8a5e3cea96cca6514da297c5208a230cb628ca96bc4f313294b4eacc8a6c9117222c4dc486b90d6532c09c52d1949a28440b38998a59730ac6368a00849b093450852c39432285c4c489d714024b062978e06a57b4b2c96184c917d6028c4c4420f85521ebc10752bb99ae261c4d1827713a94ad62b789d9062a280a8b7c38322de0df2951d5691dd925264a480528a4b1afc5268a330a4a288a94fd48713fd03de07b8052a4fb023411e526f89825504820525185f62dc43b881dd1f8104a6224837d06f604a40ec80449f8f13142d4855d1f8e46aa8e3c2fb00aa1dc28cfc721200545be0f290f0a27f1d0c04b9077054e43047578b66a27b155c58c512589e6298c393872b14ca272c04b9220a17f015465b50a98d520ecc2aa844a9fab1c9c5324fc7805628f27b0c09724a13cde47587809dc31d1c4fc4ed5a2de4182727d5872ad2565c12d8d8a9bb7055cac34d6f949a358e39789c48cfb065433e4d598056289427980291ab2296404791fe9ab300ac279899b14c227a4a9289b717f22efa6a5ca470d86293a66ac67305661f1410584ef009a0174a524c7b82ca16d25f6cf6116b91b7691c86c78e5a471a356c4dd278d177e8e0824f25123eec5e68dcb14b501d603a80528b8b0ee4738424f8b8a299a0cac4eb032a023c015809b28ca13749e3872d14a6296452891a7043313bc50d4195811e026c01584ff09ba299452b8a5f0c5229b4a3291c123524f1c1f08db711da23ac4518ca91166177c363824e8137023c015866109e613bc27580290dba34fc62b82ad0d5a1f440ff819503a6376c04d82191ab1026e0c781832082127c015805301362fb45d38fd3070a147c99e8e4e97db410424f8099097e011454684992ab5065624f802b040a0dd4820818f122206cc11d8cd504861c740ca809b1ac5063e3908d59031d0dae5f0836b221d24d670c8622832319840c848bb8d2a466a44fceef130626e413f89d4911726f418a89d090fb277445d89d88dbb023c8db45a58e9a2fb20c8c2a1120a2f840ea81908b47187c0dd8714813700ac20a809a87131c843db430587060dec0a48fd4831f176402940c1808236449d4409b81363b540608ec881cf0f4c6fb409b88de1b7414d8059071256f2047c745000600ac24f8543013624d43dc80e709ba33dc279873909de4a7c20485a30eea1a341828b190d560264047933f0ab637fc99e818f0b4a299c5278bbf0b8b28940668a608b4b4a248929324860b150c24f809b0e8a039c67b929f0b461dd421e84f30006169476183052151169600180e7013624d42a187450b461dd424f8cf7253e10f435881dd0d1a10243dd802b185a43cc4ff93f913f1168e07384f30a86127c04d874519ee4a7c49a87390f76000c3b4821f0bfa168c2e2927d2751168e2a1849f0e8a4a7c76190a91b0e0c167a393ec843f04ac0ed82390609039e04d89350f721eec2a18745005645dc26e84f30e721cf4277806d0052168c1d9821f01ce3a1409083050826076c0eb872103a6400c93740e78a861d148bb83ab093e1dd41ae80e71631168e04d84ef0a861d148bb849f00063bd4763851f1116150c3a2849f013613bc77a851f126a1ee426e8ec70b3e1eec01583430ab645dc279806d0e7a1ce41cc80032b2e1c8412f802b13fe4cbc4fa89f911da228c34790bf0bbd087e2a1849f0e8a0eac1d985d50826039e39280f70b45026e2a1849f0e8a000c015887d225e55f43dc80e7141a284c50384dd043e280c6db88ed1952169467b84f30e7213bc761809b2152449c29380410baa3b846b745a58a8655f4073874510fa26f48bb80f91a9655ca073c00301ce21f44e5958f09e621f400189cb0e8a44bc3dc849f0056265426e821f14ce137451791ab00a6175c44c89e301463f1a073c745225e1ee443e8543093e00ac26e84f3113e33dc0738ec31e8e169463d821f1e6e0b3210fc5430e8a087a854c09b1e6e504a44fc745225e13bc39c84f309ba227c3dc85432afa21f424f8003005645dc07c810101fe352c77a851f0ab637fc2cf933d08e244f499288f119ba42a289ecdf700a542a68f688df0e62545a44fc02b0e8a44bc3dc8a4f0a86127c00184dd09e61ce42778bbf133628940b390a9113e2982854c02b0e8a44bc3dc8a4f090e21f42a180cd18d61a3434788ad0eea296466e90a705e616d41d9855b267d352e1d98b192151227e10f80530bb21c946a58385113e55b47638ed29a97014c2ec849f005633dc6b7838d1ac5087e24f802b0202087c6a58f470b4a31ec16b512f8a861dcc27990a72b3e44fa865c2b71df130f63ce8b57187a428e19b8004a14316d467f8c749fdb23dc5b386ab1fd901e610d8333191a1e6c23a805f1ffe344416b82f500f204127e8c4fb13193eb63978bb09de31c8c38f8ef09f433e844c3937713013e867d0828304fe268a7d0c9bd05122672610c59918413dfe44a90251ebb29945088999149a3cec5114eefa8ea519c4de44e789ce3e84a9240239dde008a58ac5611a6123de3a390a28f6f085410c912f18310ffe20690a0838328bc4c58a2920d6269a068c9c12876322a001c4dd07fe070458a80d10cb2189c3db8fd113e227dc4f78ddd13fe1d0c0c0800313e615744ae40039efe23dc001495d877a) (ReplayFast.packedGroup 6 0x121c41b8e8309ba27bc8ac8db70d1e23c466e842a906f1aec4f88561106e2172595c4ef13e616fc4d089ed09ba27bc2e2c69122b116fe2df89eb0ef21b8400082b30cc22c5c27984ef005207fc2e2836b032e39a42ea89108b8b000433082b309de13cc48389fd13da13744e9926113de27cc2b38985129e1aec61988ed11e22e3466e85c5099916fe2df9356922b36fc26347ada9a6211a2dfc4f313e6121c4c2816709ba27bc2bbc5670b6a22445778db68acb20ac69044ada69a27f21cdc577165500061cd89f70f5a2684256800109d63acc4f984ef13f213cc4c284dd172227b2000c4eb13d612b41cd84ef0aca0004332946b0f564da2000c4ef13ee27e4000802b09ba4a7a000c9f913e613bc00089fd0f5a27b44d089f713e214bc279857d1309000625687ad0736000c251808f0b7e27fc3d1874328d60004a1345658aca13744fc84ef13da27cc3d689a113ee27bc94f802b13e2185c27989848acb26ec4f584ef13da27cc3d689a113ee000c4fe92c709e613744c289ef02ce4cd45a089eb02ce27dc13e863b129e0ef42b38b9726ba224442285350a66159448a8354972327bc9a9861709c112b64fb87ad1342274c26e84ef13de27b427984ac8f5b3e648fa87ad055a26ec15b8985056627ac4e9930113f24d64183816713fe00ac4f8855d2142121c9ab47ada3ea27dc27789ed1b4a13744f787ad0f561f143e189ff21e62e444f947ad89ba27bc6d284ef13da27dc8fa89f925fa27cc3d687c713fe1afc7d1930b11d94bf62d489f91b4a0e6c27791f5098a4db40158adf0f4627c427992fca6db13144fc935313ed36966d2839aa603000c98051f589de13cc27584dd13da27bc8fa936989d627cc26e89ef13fe159c4fb8f6d13d92cfe59f8d30a6c73134a0e935f8bae02429aec5b1277e224299ac52f190547d64f9839b2a320a844fb802b15be4bd43d189f113f24bcc60dccff20690e6e4fb91f5266a306c97a89f909de27b427589f3005627c426e839b13dd4bd63d5900c98374cd48fa8c1b29ea4bd260dc4dd09de27b44e984f313ee27d44fc862913de49841de8c1b09954cd699a9358990715746419034a66b4cd49abc4ef13d94cd64fb91f5266a27e42798985134200ac4f886171f314cd60019216a3eb27d499a91f513fa4d349ab935989d627ca9abc9f513f227dc4ff8561298d22a6454877ca6a716a494f534d811e27c299ac003266916fe4f889f713f2268431a86bf0b7e23bc68e84ef2a4116fe2b085bea68b13ac4fd923b09d627ec8ba8400968313844ff445388a62f3a579d1cb0481258610584930cea2bcc38b869f0d4e2c445a08f0102ee11d4743837f03da25829a0cb690d3e24f473f8777030a15427f5c7431fd515e618b8578a033195c7299018a66f162c3ce4fe98bb24ac26d7c0910985184602a8f2c890b02d41a7c0ef01010b8653189fb0e8e1d2c3a68a6914d628fc1a78a311f7e15bc47588f119ba12141708a20890b3fa4313848513ca27ec531874d147e1d2c535834f14623efc4768b8d0ade1d1c1f0864d14de26cc6d7871d0e3218427f4c48513ca27ec531874d147e1d2c535834f14623efc4788cdd11da2e34475856f0e8e29a41708c751442265c87b8c0389da292a308c61124051216531834f13f61d3451f874b14d628c47df88f119ba23b46548b8d11d615bc35d874714d21c642638c3f076e121431382e1144231ac3268a5d00c21882170c8b311ba1a4435d8a3f12e613c42748997149638dc2d881630eb21cbc7f482e0890b27ec3a68a3f0e9629ac2b78fbf11da2e3426388f119ba23bc68e88eb11ba1d1c53486910d7625cc3748c03144213c42748997149638dc24285b102c61d6439782e182ce0b82601c74d147e1d2c5358fbf11de34743a3809d076e23b46548c6b14ba300c4d98a8723a5300e3a38a690d221d2c53586bb18da283c18e8b0724050d3e4fd874d147e1d2c535874714d2298c1a78c0309b6136451090f71495300e53184db144229bc319864d14ba17fc3a587191366018432b8c03065e244287bc6910d76158487b8c2a869f136c4fd874723a628844fd874b14d6298c3a38a690d221aec3a68a3f266e1dfc47588ef11e2237468e8cdd09b2292c71b8561090e4d043ac86ef0b660d3c507533d812248d299bca2113f61d2c535874714c61c2c99e8c6511de347499b934194d21a446f189b31b32480a99ec74d147e1d2c5358561266f13645254eb58f463ad2999c60f265b128c392532b803e357c47052bd949a121c53251899a423cec4d540d181a227220bfd2bb02fd14962928a6c80f300ac03c5183898a4af288ec003223938462548e1095db127c5764591860e164200dc00300350ff60a883fca09b472ca21467d8cfa0dda6a6c0fb23052a3610a91888957085c826447f8a9a11fa173c4ab05cd08762558a8c81eb08546a6405381ea014a077c0ef00a503ee07d80528117022c02940898112014a080c10100a501f603e805280ef01dc029407f80fe014a03dc07b00a5041610e8052801300240824c2794ca309c4da5323936a4c768478a229eab0a247aa457d851215f2613cc27144543d64cc89b521ea288a2c3c5870fa94c366748c2aa6132904526855d14654bf62ae92bd171a225497992c314454bce2ae84871f2616d429792d0a5d728f45218a3b142e)) (q (ReplayFast.packedGroup 6 0x21aa259c6950eaa4c543a884eb231212cc873933502ce13cc73444b38ea213ac8c484b30d2a0ef40158b9a8967159c2ae84b297372cfc70547558d2a1d54701875124b244ec3e28b9b11763f2c26e84eb09e640941de8001182a389c14e900d063a4a6c8278bbb013a3d042664c158d2a22ec7e5875124b244ec26e9025077a13cc7348c152a5e2e6c6e24c158ea2496489d8c1509de3f2a60ac75124b244ec1548b9b0eaa305443d8b8d154e23b461d89091c161b743be4c3b8ea2496489d869509ba30ec8124c158ea2496489d84dd204a2e6c5f5869497371d4492c913b173613ac8c44b9b8ea2496489d8b9b1c16159c87d4b9b8ab6380c3a8925922761f14441c8870001166e2cc859a8f871f2410587c2828734c40a18d5c8f87124c60a46958d2a1d563a88e030e4e44ec32c8755262a2b5490b4755a42e1f0c35b87511c061b2470587272276499471383150efe23cc3f080bf09d6099c15791890eaa3aec73447c39c061d44393913b11061f0c8c487c5262a4d4470592651c4e2e6c734830721f5484e080808097371d44393921291071d449a88e030e4e44ec32c868d0e1a11e400093531106380c3a88727227619645cd908891071d4470591891c061c9c89d865924ca389c73488832a5e2b5426e9315060e4f1a441ce6923121d44393913b24ca380c111935721ce026c44182b91c9922ee3a8872709de44ea441d1890ea21c9c89d926509ba409445d8882a6af1d44393913b24ca389c5498895171a3e3487d53538ea21c9c275913aa6a3380c3a887272276196434687ab0e1a00049a6c7ab0e9630f42338ff6a6171ec43a5885f0b161e62905c58d24154c1e70c80e702014c0618893511ef54bf6933825b0bb21892973c65d032e188a2bac57513e94b8e25484d6a54738640288622a53f03ec16652658ea2380c393913b1b4a485a562c74d093e2b1292cc751232d0cf6465833c965b08541188bdd0e361c6458380bb24ce00141e783a7165948c638784690dbd43ee26e90248d2b1a545284da5852e02fa441ce030f8a19643468da51c32220c386805d08ca43ea6d2c7511c0636947059025064201643a88e270146380c32c819b246235342ec8c190c3e0edc35b8e2b15ae30ca918c7190e9a187c87386b70d35485e397952ea42713cc89d4f6f8f9238647b78882a4170cb488848839c32220c101870ea3eb110424a51898d2a291245dc4c51175409634a8a2a98df316c10a8b65233e31ba7e5c69514353e66192832700093be610a92649cd31a544c84dbf8b161e7a6d2c7b30d920c8c6174c5b85ca404c148831d164a0b340a6d2b7029a00225a4c00124b11e0e2d685b1085e1e0a5a0c96904b915d6000923089c3195c1bb445f8aea0c5c3c0442b8d1a1dda000c45f13764c049ac89f909e600044d08b4913d6261421584ef1f9627b2000c00118b617543298b4913d613cc4c2842b1682000c26e84eb13de27cc27089d31b2b13bc0cb80b1054200a49514c5b93ea117c9834b4988be26ec5a484f3130a117c4dd800116821eec58b89a10506023c4f8865309d62b8426e89f313a627bc930920a96a333fc7c64b41a426117e27984eb08bd2c6e6a88ce918d9117e22f82a913d62d444e9898513e610ac7cc84e1860e381c5a0445f930a2d444e9842b000202fc4fc84eb13e62c6c77c84dd134227bc9308c5b13d6117c70384e098b7000427789ed1df2268400f8b5113a609dc26e89ef209627d44f980bf18b600ac4f88f8d10fe205439680d501a627f40ad808305f645bc1214c5b93da27e44f984870856365258dc00109de27b405f89f909d627cc243898516a2274c2158b1b134213744f78c5b1b2b27fc622856725c6224262dc42b000200ac7ec89f11c0e27aa58dc4eb13e626145a889d3163600ac3d187af13fa27ac9738f9896372d444e981a3000213bc4f680bf13f227cc243842b13fe117c3dd92170ca6175426e8c1913de0edc62285671635117e4ff89d313e627ac879845e96a32d4425f8001052e13bc2798029130a2d4405f8215085608f490881db09d6316c3308159221e2f841b5803898b727b44fc89f3090e076c1cc89a12b7e063474183b310ca2184867882b112e46244f54b5189e6000414b84ef13da02fc4fc82450856253c4c284eb09ba27cc4f78da50946130c04180991722024438c8acd032e26845a88b1d013a333c0998d951afa157462d8cb89b2b007c2b38cb9112a22444078aef1d5a034c5ae828906352d4600081971342066414b80bf13f210ac188825b1b2a0cec19389ff13d62d745a88f3a9b2b000414b80bf13f2547c17383d113e20e5c2ae8d9513ea41ac34789eb22b20ca44ff4acd852e085412e8acd02a6333a6d2c001052e13bc4f680bf13f213ac4f9848709ba27bc10a842b097a08f490882d903b641045b389f113fa15742d6889311ba33063488758972308543928b2b8bb20242215c4eb085520de6608fbe885710ac4fc800313fa000400c9024895b13cc836442b93e620dc4ff842b0a6a14c4256483793e614ac01589f10a5e27f43a187a30ede1dcc34684dd13de157427789ed09e6261441b89eb20ee0bfc4dd8b19169120de243800102ce16d4850889713a634742df89a105423be22dfc64d18ed10ae2778b2b13fa13cc4c289f3011e27c42b085bf13421b844a789ed2b7e) (q (ReplayFast.packedGroup 6 0x19844d88289003e25bc36284dd145e3c1c0508bcf274220a466e8e74a743070435d92d7251219844d8865f2b16007c1448627035946b644a88ed23593c1e7838f7aa35b15847898e7582c639d2837c6bb147907060e093a126e61adc8d68eb509d61e8c3a18d1f10f24efc2cf93cb20de04b45678fed0e624a3a9e5d373253646b282bd2d7147a292482b8a2ea77f4dcc35b91ad0f461d0c9d153b79a3a16fa9d9ca0d0d72282a0e0d3730d6e46b43d1874303824e8e0f48000a6bb4b5c51e8a49145e272c82bc9e31c43529c7c6420f94361cc44df41c189e64dcc8d686b71d6a1e8c3a18d1f10f2156c9d086610ca6197c275859f0382083cab886b71d6a0c440478e21147226444ef90572b253d96398899c9c431adc0008c170e624d7264ac9c3130226e4550cf8d192a2a82697cb6700664e8a107c05d0f461d0c275812d1eca34bc4748e210ee61dc410782a9274507062758a15145613cc0e0929b14054e8e0ec8304a7431adc8d69373273f41cc75a538f943e296c4ae8a2ea51f294435c8a52a2df0854947916f064e04928d6ca671676194cac491ad26e546be8d79389825a00028d6c9ff025a46b29b9d373267600ac9c4931aa6774cec35b938f26f24c6a826c4f3133213ac5268a57171a1cc44e784dd146641347c689e6a71f1adc99d9379271d4e763968a38a09b0aa43d7904ca72302745b2504d86522d943cf8155199e41329c7d3732713194c9c4533b89d64cea9c4c72d2b114cee9b9865326964cec8db537794721cc44e1533ba6e6194c9bb86610c4e14cca324e4b8ca6518a299c5330a6b26d439689ac8a6747042998a231422121c2df88c109e6209469089988a67088c99d852f0a6a14cc279895f140a285c4c684870b7e0a240b3801f1182203c7258ffca67752e40f984f32a8e1f7c99d5373a6ee189c944936d27124e3c9b9866d167600ac2759391156a1ae44d78a3b14161a4429781f30fbe4e5e2798992a7234e2494486b70d724de45305373a6e64e229c7c6b914394e2696b9377143e4a2453384eb14924db40158a3d0a5e296c35b9389141a059c6418a2f00021d2c39c81e8a71b1d2c9385389a512299c9bdc6b726f3305c0005377a6ee19ac9a553778cd6197c9b9d36d0d724dea9b6ca5f0d722992839c33300012e465c890729ca3194c72853698d76401a8b7c2fb22de08ea99bc7b51fc24cda789c45f179e38bc78953598e8e00022efcbbd0bbd4c1e1d591ca96ff08fc5bf8242a3a31c9c394872b1422282442d89bc973f15742b38b9ea30f1d348e8508b877a38aa7bfca070056281450684870ca617544d1801f018e0f8472b83b707de21846b0889725e6280c0738f7f0f6e12a449089ea9eff2844503802b140a14bc2548f7f205b2d6c490434b842a0d2a74ec6b717092dfe3908b7f2395216e42d858196ce0c042c0485b8946216c74bcb1901320c0c26185f307562bca42dc83f13d516062ab8b67163206242c082410e42472c3ecc3ab0bf516065b381890aae2c64260857a8acb1d1c7f682170aca2d9c3b38189230e09042bdd35f0bf5159610b87471fda128c41f869f16321aa43e98099246a40b489b4481933e275c7ce89d4866b010c354908a83d31e643cd83350b35045e08b899d26ba273400989c90c7246340f489d10b02273c3a18acf0f4a3fb44dd41e9802626e44de9515248e4d6208bd35d23d5004e9ae920300264d744e68981137207a44e080a31376045c4e8888b19a1045e3a38117138a1e9c74e43cd8b16305208bc9c1014626f44ce8e41121a32143fe852b11ae426408b41e9a6ba27344ce81e91396192c8e288d909b626044de89cb0aca26fa0f4c1e9133a0f344dc89bd212227421e6c7430d921e945ac8ff7137507a69ae89cd1aae23644ce8729138e480c09dd1c50c963af434f89ca822f272c32591c480274d744e68981137226f4a8a899d138600ac4e88013060e271408b8d5711b2345427489be822f26e44c0802b13a225344de4013a6ba26e44de9515138600ac4e89359111626044e086b7139a270c01589d10bfe26e4a8a899d128e2ec43628013137e007c327873711aa233446b88d910c22bbc40987e10f0204ec71787d90af6216c0b38ec101ae0d54240811680273a5c1e680130e321c84311819b137601640f4930705ad4d7615c936926ba26e44de898109de26fc9b6802b09d639144e189c5139615749b8c16726df121c850536d930226e44de89d1060e13ac4e25369939213bc26e914ea6bb13744e053598ef2222cac653578bae499a9a9c3d301214d4618a8d50a62b047c0a64f1f9e3e31aa964c00916b54a6ea7c8000a4f307b493c514f937226fc4c0914f133949963a58c2f0f320cd42c552598f324f942c552178e863e7c68f93e5000946260b98004a1f71e74873c74b0001428e2ea86530d923eac72b81b524822f2a827c6910c0d40969648a2e9f97511c4c0827713713d061c28e6e9d77427c99b4e9d987a56c42c54e698cc22d7a713cc6d1c1733a476c4e03a55e13cc27595a709de369c313865909ba4d0c32c87c5053a4a6c19495c91c061c74aac4e03a87e20e423a8e9c98771b3c60ad0a30f3922ee39789be896712cc45d8fca97371d34000486b8e9a45da2b8c57101421322259c7510966474a3aac2951e8912ce25990fa8d2b1eac994874b1842) (ReplayFast.packedGroup 6 0x1334299825900564b0c64a855d25e622545c68fe71e120cfa64ac53309ba1844266802b09961adc05081e925861cbc972802913ba263c64a887b28c63da49154c9598120edc72b946298a3063c93848798e5e270a12cc02b10f21d0c75a87a30ab60c440ab87410b3e099c02e84712b2e23a43118e570e4204b40cd90cb04b1307e50a898b18a2280a59dcd6b131a31445024259aae24d1c64a87311472264459d8259113a21fc7c689d518a2275a59dc9bd137e4dc44dc42598fc2355c6ef89d513ae059c469848705b216d43b988930a560962299c4cd0056132c26e81e90c22028435b84f3005200e460f8533143228044ab8989142a269450b8a2302ce07cc144855d0a5e16c4449889d109e1f8428285031dee3ca409e83fe8a671adc05081e9099a307c2998a4d28c6175439784a3138a4e34000453389961adc05081e9099a307c2798029007200ac26e8611090e14cc59d897f131626344cc92f30d224edc44b45338996261c30884cb13461934266802b03d21adc7bf8533236d307e43c8eb50f460ce40ab8741000a094c23886229677184424386b7014207a42798029007200ac26e816710c6269c4d4855d0b6a22545c68b3b0e321c7c2ea8b91273e46da59dc02b1352157448a48638c22121c0f480a10d6e07cc00f828910c62a8438f8ad9118e212c2df8ef723820c4475a4ad98512007c3268167090e204c56c8cdd01ae3a0c79d8083183d2a863268aa10c39218e3268f2c899b132c26e8611099a02845098a251d26121c43189b7167613cc4cd8167003e0a24838946b0fa2023c71c8fc50b6941c630884cd144a26dc326848703d21adc5d8873114b23cb672b8aa1876e2a8259dc4cd144a218c4db84cb142627a459d84f313352cee13886110c9a07cc74984dd099a28d42438167003e028c59d80d5011e20445368d1d23aa30a2431c4cd144a3a4c26e8611090e132c50981e901421adc27980291336059c01c89e91676023c0ca88631ed2274259dca351c72428201cc9051cd2065c1508be10e4209740ea8038899707a426680a109963f64159890710c6274402a9201121317547964863899a3cc2265c1e909e6137430884cd0d6e2cec72b83b70996099c14e937b144a3a4c4cd89b7146a27a4243864d003e028c125886307dd132e05081e90d6e13cc59d8e57076e137430884cd120e412c4848a6d12f62894749899b136e28d435e84870c9a007c1f7885d10c22a6c5c588971ce2388439784cb1c82027458e821522320d841e8809104792cee26680a11676347c9bd89d1181647fa710ca35285a27a230fc7210bb2187a68fca590ec2271a59dc4cd0d6e1cc49bc8a5895b72d6c8c34ab592420002550c3ef15b621020f4c6110d7213cc2668611167641c4050936d0f461adc75a831110f2156c3a087431a3e13ac55a899315424ecc0f4812d052e0ab447489af0b3e42ec271884b19ba237a0f4c993099a184459d802b14761adc838936d1d6a0c443d1874309d62ad4567800100f207a44f08e2114592a864c9802b1476099c75a831110f22b8c19589e10b362a8451650718c22133459d86b723724de483851b98d721842838d3b30c22133459d84eb156a00ac8388a3b0d2213cc4c984dd02ce28b42ae8e070b62278444988dd109e1cbc3ac850513ee2b3c16c80eb0e960ccc6715071956a14bc35c8a3a8c23133453390710d6e18446ba5071899a299c0158a3d09d6292435b80a10c22299429792d70ec228340b391b909ba28bc2ae85b11126237442785030a0a1a14075875920e227e28dcc0a1099a299c3b08a0d0d6e1844532802b147a13ac524852f25ae278c7038fad89ba28ba41dc7ff10753a2e10b874b1ff539d6a3988469c1b027407580808ec30aa44844611a7123ad418884eb0056272c308907320ad18463d1874303d227e2266c0a10ef21aec96b81c114ca023c83784cd13c6184451780a30ade132443f8d5709d63a4c1838e8b18162ec46ef89f906221c22308c7790d76070453280a125121adc07389f9025a1d1c5ad8bb109520e74ac744cd8d760704532808f20de1de42758e930ac2184418884cd0f01184630886bb0382299496b8779011e41bc0508ae31d1613ac74989f90e8e15840b385b11126213c10d89550a09184635d877903822994047906f01422b8c74584eb1d2625bc298852d099a3c4c3f544cd91da2e343bc84cd17621aec0e08a65011e41bc94486b709ba28bc6e683b71cae1cc4ac444cd8d76487c0e0c7510ef21aec279928901421adc0e08e8b09d6137451791ab1cea0aa458684ef005218445c6876113c608541b58d0b0946383472b85d500e63b9c0c483b70be654e426684c3013a02441e88ef89c1b1aec8dc47618d764b5c3bc8a2f23564a2405086b7014638ac70683b70c3a37dc72b8721032a187e04889328c23028494481c11d1639d415486bb0ef213ac74984dd23561d4435b889511da1e0418892e11b560b9410b818f0c3e461c837852f0b624d2c0ad861103121d841bc4e758ef23eb20e0c7790e5e2ec41a487510d764b5c05084dd09d628bc74987d1060e51ac4f140a183821aec26e81c126e602847458e7500024e8618e87089ceb07043bc9373011e028474584eb13f204b43848bb10622415a050c4eb03821aec96b87791d26059c944865f2b164dcc047906f0ac2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c3d187b912f6258c2b08dba8357099c0178047009200b4049953b0e8213e44b181ab10523374724872d12ee023c3d1895f0ac225ea0d5c267005e011c024802d012654ec9f2864112de3f1405f89468127019c03186f312ae024c4b993e312de16fc32681aa89f313e43e38952a7c7024c4b980fd128e000c846c72f12ed024e2ea809312f61c9c4bb9015894644da049c6f312ae193c0338063012625bc35d81aa81271bcc4ab864f012636068468e8e8127194404985d504ce0a1413c828b051e251c4a58953127e06246c090151c322f7c350861d250617d411e838501112ca65948e9ba86a062a0d5c1ab28de3bfa379d3e31d6e1a3474d896f00ce01a432593e5104a230437953e580ce018c0d54e9b9d364f8e27789729d3717547a493d88127024c4a38e9b27bb1cac4b94f15809200bc01680470ca61cc4a9d4e9ba7ba25dc001896f0126251c74d88c11ac21cc44b3865317960ec41cc800312de255c3268f14a7bb024c8ddc72f128d40460178047009200b48084093812625cc9ee823f0482099c15482d912a652449f1884912ee34748dd8e9b12dd4f8e0498973025a253a9eec09312e64f7474d896f000646ec4bb4e9b8dc216fc74d53dd812e24fc041809312e60124017802d008e018c03288c1101e035c067826704ee0a2404e823b1296254c58382fb06c225dc82590109d37019c03486ef1dfe1a3434786271d36259a049c09327b31c9c4bb4093a7ba4f64024802f005a011c049937ca7bf0b6417d949112a54f76133828b04760bec4a940938baa020c031806527ba235446b88611026035c49f8093163217ec2fb83990c4e195478a53dd8e6e345432589571e9225ba9ecc72712ee3ed44a7537d8e5254ea99bc96312f639242b384dd12b546ee0248047005e00b407e90118e5a54ea27cc28909f224fa6ebcdd702993f160338063034e06ac14282830c8e25cc49f84fb12ad35967a08d649e5b28f46e68a2e99ab08548084bbfa39608c21a8c3510b612d8682092b495fb0814022424f8f721d02026c4eb1f8a2d840268d3f049d013627784f300522d845df82b3049e1f141058afd19aa07ac0264d598cda4d8a5dfcfc51e5a093c5368b610ce62efc9be91ba977f13bc2798a4f177e28944cd8a1302ce298499a8d5914851ed63da933727b21b4ca1553d98f361e64195858aa417482c7b753d78cd2403a9eac4871b9d4f2e79184c2a77f0ecc8e14ddbab2e376a9dbc3ab096241c29d9ca051d66276a9cfc65d201d20d641a824aa6fb0a849b1503380562d84150936313a240cc127537b8bae4dce08082d4a6e319441bb536f82c61fb20b8c75105f605c4972c21523ad4ad6763859f0a3d48ae2fa95450d65487e32a8376a403175c04450958946160484a51ff81322c62591c4a307621604261935f01322c645918776a3ab1d2ca3e8c8c97cf1d3429c80ff0b062f9a831c74520c5050e34c8142a37347b439791a8a35f076c0958044a0e304143924d058efa34143bf4fdd84e2554a798c2170001380e02c90f09a6b34d48bd4e01947a15845244d05a56a429266dd0a7059d0d3e05b834e96c313bc5b04bc7842a55d48e54b61936e13742798f3113a234147ee8bc720e22d8479889d1136e289427584dd09e634147ee899b20e2298466d8a4f048a28d47008a670006380c5365071855202fc1274fdd933628948d78a6120e2336a682cf3113a213cc4cd84eb149e289426e8a35136e284c0b38f2d14da3f748d78a61266a336c5218297093e341412786650d5e01cc77381890bd64d7c9be51af81fa093a8bbc10122ed41c6759824e9fcf059c14480d49fbb093c00192009f9f0eac0484cdb99b627a27e2cf3113a13dfe10d91869e633cc4796c003049d382e70586f09def0b3c198832f00093a4e02184492a652d463e38dd8849f13ac5278b5109e6266c74984ef1dee093c5128a67136e1934243801f0b7e29b43488c2b118235841f783b707e20e646548f2d0ca63dfa796c5bf144a299c53686910c9a30ac4608ca91e5a3dfe3018a609e5b17548a38e512a8a0f64a9c84a31b5d093e5338a6d0d22293c33684dd055a28d43a0824f0fa23ca602a89089def2d44a304e93a4022d465a88a610b7e299c04784ef09ba289451a8e3920510e0e3dd82a905f60dec1c1814906ca05f25a8cb510ca646ba5a8c08f0b7e2d445098a4f14ce3a4c27784dd09e628940148a351c72266c2438167214227a41508be180722f840f38dd49d27293c53389b7094613cc4cd8e9309de2892749ca130c9a3f3c56c88c69c432b644254b51811e1eec57084f3162e13744cd89b7146a38e4a50887f1aae3882431ce6f208a184602e92408b7f13ac050453b866e3532299c72f133913360cd874b00ba01642cf95ac84b314ec88741e990563f72050c4ef09961adc050861103d21374266853304b200ac4318a15145228cc48b8a030d22121c5a889c109e600a44c58f3b112e347439685bf14563da44d34b518e5e28ca431c4f309961adc050861103d21374266853304b200ac64a92c310c6281450389d5130e2d4497948638c22132c266802b0a66137435b80a103d209644318c95949a288c4f3930913324b449b748638052132c05081e909ba1334299802b25861cbc9728c95146e263443189a91ed24e7264ac6b7014218440f484dd0996) (ReplayFast.packedGroup 6 0x25bc0238049005a00bc0d38e790c62019c03486b9205d069e0d380931286175465b86f2834f1bcc4a781a70d524f620d3c0931286061c91a809916324f62031c1ab034e24b455c89530126250c334806312960124023802f005a1eb44b38947108a24245778bff1cf12ae60d38093128619a43e4820b16d24f644b5c69f127a49ca3d6c0631296259c18a84f9a0ba211a0d3c4f912a6069c4bd87270e5625dc4a3869f0b02311a0d3c0631296069c3d6896689f313e43df93d889f34f6404989430cd21a7c7c784f908822f7c38c876e89f3024c4a1820b09f2470a4b3c0631296069c0338065062a0d624b0c58109860ecc1d58e8515e524b64bd894f079b1d2c3d8930b10be1b3c1e647c3a6be130a2bbc66f030e08ec3908ba5239513e604989430e4e1cac3948977128e259c17d866f2302061c1d8935f0bf113963e189610d4a24f2143c9630aba39220d5c69f27b1018e37980630126250c3948f61030e259a031c09312861ca44b38281034e24fc03280630126250c3948967283a020c06b881311ae0a4c0248047005e00b44ab81ab157239e431b8736850b15742b3894085030a4c3379362835724fc0d380931286018c0248047005e019401689570356443c8838153013a333c06a92b11026507446b91332a7506ae4ab81a70126250c0318049008e00bc032802d1cf218dc9f88865102a035c3948083283a259a0d3c28712a60a044a3827512960a3449f8093128606ac4b784e512f6069c4b58197220e3eac2ec9392834f0a1c4a98275129613944bd8281128e0a3449f81a712b603d4199894e834f13944a0828712a60a044a3827512960a3449f828512c6099c049894300ca01a42ae85b5112a2e3481a872912ae259c0d392012839139614389530502251c13a894b050a258c0248047005e0194016806909ca256c2b385b511222bbc2bb84f91cf115de04989432332443a27cc28512c6019403484e509f2256a272c28712a60a044a3827512960a3449f809312860124023802f005a424c0cb8e790aee18dc27289568aef011c024802d005e024c4a1828712a609d44a5828d127e0a044a39093032e39e47c1828712a60a3449f828512c601940348897125a16d20d5c28712a60a044a3827512960a3449f809312860124023802f005a31dc2bb895b01ea424c18881971cf218c435f81aa8aef31dc142896300ca01a42bb4c77850e254c13a894b0502251c146893f050a258c04989430092011c0178065005a01a44a08c7712b615742da88951ac22e34486809d220e39e431884f127e131de1438953051a137c49f495f830e13d2143c2870de524b62b38ee290931ecc17d8743168e37ea143c94f0126250c0248047005e00b46cc937c850b0a144a5826f04f609d44a3893f12a64c5c4a742858126250c276893f050e0a344a38953042a1c9c39482310a9625dc4b386a924b506be3348b68834f19bc6264093850a256c0d78047009200b401780931cf2019403481a7106b258c27cc5672a15069e0d3897309f20a3c276893e850b069c4b984f9051e24fc13c894b050a251c1338093034641d2412c21b212d13e60238049005a00bc0498e79034e25cc31c8d8089eb085417d91d6835f069c4b986f312f606bc4b784f522ae25da27ac1a70e4e25ca01bc215006d06be0d3897327b225ec0238049005a00bc0d38973035e13d48ba937c89eb13d44a341af92f6069c4b98963035e254c37987a9034e25cc3a18047009200b401780931cf218e4033806920ee0bec295877127821a3449641af834e25cc4bd8743008e0124016802f012639e431c806700c60a2c27a8947035e069c4b9828b008e0124016802f012639e431c8069104e209442488c127be1ca463b89670d1a16043ba44f5a7ba069e0d38977000616fc0d38977008e0124016802f012639e4001896f0c6a368477f41a789de13744ad81a712de011c024802d005e024c73c806512ae13ac4b191a7266a25020d3c1a712a6011c024802d005e024c73c84f5128e13e44ab863b106a13749f84835808e0124016802f012639e40d3895309ea251c27c89570c762194415883512963acc7e2953a906b019c031826b035d13e603180650ce213ec27195a7127e511c4ad894b014620d227ac1a712a6257c4a584f520ce13e227ac06500d219c427a84fb09c61d844b1893f12b625ec2b390a089f3011c024802d005e024c73c953b0c5e255c26e84f892bf069c4a98eb3202113e64ad90492779069e0d3828909e624fa0d3c72f128e011c024802d005e024c73c81a3034e52449d682d90622253c10b84f912960c544bd869509d61eac3a5879d0f36372488b44f9842e0d2c7908b1d033a3c74958805d1dee0b343a6811f0011069e0338063108e20940d3409392be25cc27c894701261c74391872103461cc44b38653129e22646b28b5a92bf13e4379c72b128d1bb63e28e4c89f3024c10b894e88670eac84a41ab9aa233a477f4093812606ac4b9802f008e0124016937c835700bc0238049005a024ca9d81ab086619044b780030e5a25da219c06700d23a3c41288c10e5a25dc001896f0b7e1a3c37641ab809200bc0168047012654ec0d1806700d2099c0d586270cb2197c4b785bf12ae1a3c78a86ed128e2304412872d12ee023c4af84f909e613ac49f843304ee254c8b7894a89f3)) (q (ReplayFast.packedGroup 6 0x17f24b3cee31d1e1ccc01591e9093e1c9c3948a572406147c2908719297e061c4b385f50986189c9b8809726361dfc5788f8492cf4e1c4b34ee38e661c9c77192029d1f1ccc39392031d1e3b8e4b789fc9d1f0c4424f89fd0e9a147c93190409cf348d44fe4e779386202c4f84e719cc61364515442594661364526439f884a0e7a435c10110d539362ea94be974716fc5d14e49a15e02644b04e438d6e02c49444e3b8cde06ac01ec4a300792f9e10d8be7000936a635085fc92df25bc3a68da922ee25bc6d4849f1b5d36a63a690410a1e2baa4b7c2170e9a474c24f85a58bae1c9207fc74d01fe169410b82d702ae2bac28e45a58b4a03fc24f874d12de1d442a1808f1d8e3ee4435841528fa029471d90a70d4e1dd25f3c33105ad25be4b791b6960b0c842d280ff093e1d34582959b1d8d2c163a6832101fe15049a445a596b603fc02d849f0b4a055c6d4496f8e9a25bc5828d4d0756175c4b78b0501fe1d3416b821717ce38ec28e4be78e9a55142708be69c77127c3a690411d8e130c7c08415214e04ac856830e92df03fc24f874d12de410428e8ec702ae21ac2618d4d082a01140958f8092df03fc24f874d12de0eac5ad923f05ad25be3a680ff12de0b5c39082172a8a19b45f3d0d30bf6077c166496f80562f9c07f805b093e1d340ab8331064213747dc8e430a86194c33586650cda1694aa185d724e225ba582c74d01fe055c28e849f1ce2390c1bb849f02ae1d3407f851d1c9239c472184e106620c847dc8e3b02a605245f38b0508d60aec7264e718e9a127c91f4e4d897611ac27e4b058e9a2c141ce83d316b5392607f8157097a3ee2721c05b2a8a175c2d24e3b8e9a2baa6fec74d26f532b6656825e961f37f41788769139a38ec9b882eb141e37f43b4876b214e00ac53583b3115633dc2fa8a5d0bae1b0c080808b1f72265c2ad827f161d38ee3a6802b240638ec2a18dfd233a429c17983b30b8213b499f4e3ba0c6480a717c7b306521e7a1a7c71d0e360d3a6fdc6990fd5145e5258a3125d215740158a3e85971b8417040ef9c7626cca1889e4816f0f4c04884d307a602dc38e871b01020b2c07784c30246145c08340ef87aa0f4c1d980ef1bf502de38e871b016e053c0404dfb808a062438e871b0e322dfc120923512c20fb40ef8cb71dce52fc32986150e9e44d426f82c081df1c7438d87190102048407782410be2561a40bc7f1102d36ee50483071489164651b85911409368635f8f509b031cbc520495b92b628526b2cbeb137d32b61888cac9a9f27044df8bf9130134ee529800314ad343e65589b499e327044e19055137d33a61de8b4e99c32fe450d4cbb800646da655ca3319c2288a63bc9a7135226bc4d8865b1349306e5168a3b1326028c34d402d805a4dba5ffc02d1c85050e01681428f0700b43c14bdf805a3c4a5e7c02d2359114e016845287ff00b41ff431b805a0c6a164c02d05911d260168748974b00b4a3840a7805a029a5cfc02d1c5d0b8e01682e2967b00b47934af3805a39c2545c02d15151fee01687fa957300b45e747f5805a1fd2025c02d00951fc601687f08fe700b43f94031805a00c23f7c02d0fdd1f5e01687d68fd700b43f5497b94be28cc51192391332028c6784977860e26024b9ca07173e280a4b7c72f23d9259e1d580f71dcd258e655944e92b72804183898892af19943578ee692a718ec5c2494f9f1239dc4d6494b8e26448410649479a7a34ec6a7494382a2445a4a0cd5113f124fe970856120dd20d63d98c21106924b617282170646343a484cd5123561e02483c72713cd223e90f922a8b0b16142c48004906b1f2c00247eda39649f23d6cf2301de04c2379d1c30eee08245b346ef8c9230aa27cc2f116410d16105865d26810a1e3d48743238d0a163a582e5042e221c882859a839717e42fe87210bae1abc046824081c3061c152820b0cd2074c0e5828523024b6c2bb9297005203844474285854a19a40c3820b03a6433c17c86a1123617f42eb916d075e022401442698bae35020d5cea3030a2d9a0d3c215032e443c149910712d23fa411e40939456264460489de80d339044e2406780b2016c77b834480cb19d48074063947a000c51f40498aba3712023c4ef1f75008e0168022805f1fb4016c06312e613ac0338093128206ac4ad8047009200b40178e7900ca01a441a40938356256c0238049005a00bc0338e7900c625cc275896309de255c60d828680cf069c3bc80931286018c4b981ab12b6019c4a38d3f12de09a44b19337050a32ea134c06309d625ca127c2691679019e033908c8357018c26e897280cf018c4b9800300ce024c4a18661049e241c4a98963034e024c4a1806312e6198427984dd09de24fc4ad8029060e2f844a54067834e024c4a1806312e6019c0328267055a0acc150894712a6252c18a84f906b1069e049894300c625cc330806500d225ec2758963034e25dc3d190cb0e8224fc150894b09ba256c14290a0834f25ec0318973035639140d341ab80c625cc0498943055a46ea0d3c96f1282018c4b984eb12c614bc0d581a712a6018c4b984eb12c6250404989430cc213cc27784dd127e00a44ad8e070072252a0d5c06312e613ac4b1806700d21adc34886ef118e33749e041a792f6018c4b980931fb2250a031c02f008e0124016937d00c6) (ReplayFast.packedGroup 6 0x26fc01e80951302059c5a685b4970322547478b7c8d9b0d24262872b0e661ddc3ba87190e361c743a387430fa646144dd83f91a260eac3668e050eaa13f2366d185144a26dc1458d15119a2e2c2638beb076e29845db86510d9a38647738621011a12140cd4b4d91da1cac58c869f09c2272c2438fbf137e274401e811f012a26046e389b9166626ea270cb190946026427046eb912a05c42ae85ad0846113c3754ac987661aa422546eb8aba1baa47ecb1911b70bd44dd46eb912a16c40b2948f005d1b8e1db83d886a70254098415d8e5239c4529815d0dd61534522835302e213fc723852b11b6213c44986e291b7236c3a1872906a61bac2a6817109fe391c8c68b670a5614140758aeb13e9236e394835302e213fc375854d1c8e39c4529815d148a14ac52c8eff11e23374371ccb909e2286a0aec7290dd61534522815d14120d4c0b884ff1c8e28ac8c685551d0a14ac4c88d19051a381c44a88931122277c4278aef042a1b8c8ab87f914b223f44fa46e398e6294a0aec6eb0a9a1ca41a9817109fe391c5158a4516ce46342aa8e850a561ccc5c08a5311b626445648a5902ba1b8c5da89de8dc7028c7c6827b0d362e3439b86e3112a3112564c991148a1ccc3a187a9159207640ee830509ea099c15289df14f234947c648db8e5232448c643538e521bac2a685550a5646340b884ff1ce22d341a984df0e522914529918d0e6626440ae88db176b085411889ad14f2309246dc9910e66277c13d8cdf0e6d057646b8cdd02b90d4e24e854d16ce156c7318743176a1ea41a98ac9227e1e7426b88db03ba2f8c25e8fb6969b1ca47388a530dd6153429587331412337c3948a4509be2644146873711ae337479d8b4c9dff1ca46328a529ce31ca4375854d231a15547428b670a5605c427f915714b2398c5c087f91ce1346668c8a449ce31ca45048a45231a05c4206840b0802085c738931f11fa117c3aa884f2a76264444981629ce34634475884f0a0a03ac5754d19990226423fcc7290ff12e063948af90ff31d1c4fa46eba31a05c427f8d190ff21bac5c086a516222be404c871d07da493429f4b818e52463483b8e7109b21ca48c6907714b2294c3468a452b12136c6328a1b166f23bc68e86ee8dd71ca43fc8a09166e2e043754cdf89b629ba5c0c7291702277c59b918d0ff2137c4c88a09051a34640b8872b0e4e1ccc58884d922ae04245228a590816059c18a8cdf05c60d525c0cb37231a1fe424e8d1917022c4404c84c30802136c3a3835d11312e0639486eb14112d3626d8a1a8dd71ca426c86ea966f1ca450487f91a3205c427f872b0a0239c45a68b81166d2d363a1872909be2644146873316421dcc52287a514a6136c50d8a6f169a1cda738c4c51ce12cde3948a5309be2644146873309b6286c53784d90e6e2d3452247f99a3246340b884ff0e521ccc3fc855b1e1e391c8df874320ee2c843d38e85060613b422185c30ba51fe63948a2b1a3246340b8873308021d1c10b82f10ee61fe43e08af920ee473c5228a5314b2264459b89df04f6028c7c6869b0ffa438c46b8a510e6e3a3602a8a78966f0c7440547f9880246341788729145634640b8873314121fe48df8b21148a2cdc4c88dc71a22277a6e3c27524352cde17882171b8d1fe63fc87291412463417882171b8e1ca45298a2b231a1ccc4c88c8913be3a343be869b11da027459c8b37204d1fe63a3918d05e21dcc10b872914561a9458887a517b61fe404c8a59246a3bfc4c88dbb13be3c4e149853e9dff371c8c64e978946130a747c15f005d371e04b8241245e14fa68cc7291b8d31ce3998b8d1672243439b809d166f29d48838a788dd7294c522873309be26440b3828d09b6286c5378d1916f90e8639989ad14f22cda0b8c72b0e5210241d081710dd6150c6398dc7a31a20fc4fa4c73893e150c3a285270a3e3b1c3b7888f18e60ecc2258cf70b82119c76184df0b3d31ce8318967a14e26ea447d3a907660fe62518581098602649af8ee70bf6062411c804501221ddc22583d90e0e0fe42e7846509311bae1d0872b138605c43948a390b0220fc4f8417187421cac3948171138628e4351c58109463a5a270ce490be6130a0b8c7270e66102424f87450a86147c293817116321a7c08f80a5174e179c1d5915282e3127c20485430e8a149c39481710d462c420b8d18d27b600ac2048543093e1d1428f87270e6605c40218447014a2bb42e082150fa60c7482141718e5246349ed802b093e10242a187450a4e1ccc27087d302e2077402286a381f227d20b8c73302e113869ed849f0a861d142e0851e87431c9c52087270e66480c1d084ed0e52295c2048e8f12ce13a451180290d1a00ac8f486890efe23b44778b391a3a1a8c53286491f0a1cdc375818709c2099c6e346a38e4e1ccc90187290d46295a1d0c4091d1e259c3448733005647a4393888f0e52295c34692030efe23b44778b8d1a3a0e84351c6a30d4231cc4fe43a18e6600ac3938a4d093e1ca452b920314ca1bbc51183b109e2136c90f84c3146646d4560935f098e0a0491583b7004e0e84048488f8e4e1ca452b868d0e6600ac8f492030a7211242a29041149a1abc532931b1aa223bc68e8e4d0dde288c1d8888e9c9b1c849af822092cf1c9c3948a570e66480c4b39041031239341bb8ee38976))) (q (q (ReplayFast.packedGroup 6 0x160441f813b02e2116493989f288b3216c35183f907663a142d58581111e1d0c38e87190e661f4c276845911da2ce44239079099e1cdc5478a1e908f061c65b92db14e5133e83c87371a2a19244d844598b021a8c44787430e660fe41d98e850b561f4c276885b0e320eac41f84a313da116435b9289196e268483c8d15119a2e2c2678045031202444b044cf89da0ecc7428e4909b217c430e83b7211e37344c544598efa160441f84ce884f04ec39589c50a9a1164624872b02ba04ec4e28459164227442138981137e2c6434f81091396192442391d123ee24a2423c171051a1cdc4668aef08be0ffa22cc72b084e260409d89c5137e05740b8845916321a7c08482ff139626f426c840d0816192414689c10e6e23345c586cd8ae200ba22cc72b027627140ae8171216a274422c87190e8e1b3442390b5127a0ecc2fa84d90c4e034432b8334908f361c61246cd8ade13644e044598e5604ec4e2854d02ba10243b789670766173c22544278e5604ec27689c4827705740b8872b081204ec21389c109b611621e3c3c707b11166366872b027610240b8815d084e27044df8b37108e1164280856113a22b743d289bd13961924243840b177e235c66e85b702ca236a5dfc93f0e6d211e395840902e2057409d8427137e2cdc36689c1216616a45df8be30f7e1a1c4234be38e5627444df815d0e661f4c5f18c051392175432885f51376310e3a3902a980b18dc4368d3097c71cac49f4bbf8e5610240b8815d0276109c4df8b370d9a270456e87a5137a272c49f86490816103439b88a1167214c45c0493f927e26f259bc6cd0e5604ec204817102ba109c4e0868d16321a7c08489cb081a102c32488db108e1ea44de8b8116721cdc49fc28d09be260246dc563005d1b36395813b081205c40ae84270d9a2c642ab88f71375211e4e589d117622cdc63246cd82e210240ae813b084e1cac36691f70ee11b36395813b081205c40ae8427138242cc36683b318491b362d4872b0d9a259a375c21f0bf51b36020855509b6112c3b784c30e32137c2fa8f0d066a19a424c8e0f08ca135a213c4270dd616ae2c086cc884f16042d484e1107e0fe4447839907620ecc1d58743108e137c60287bf177e16ac21388d5119a218457789f90c92121c1f888db1336007c4db48db89fe158449f877c884f109c13388db17c516ae50f8e7b0b562892602c58109be1d7c3a1871909c220fc2d4873310b61f4c6899079180a2ce44f689ff179e2612602c71d0e321ccc39b86271dce026493e82c1069e2e1c6028d151d41301650e863913492e1e5d08e1917ca0012423c58109c220fc4f745ab8fc6236a09dc5a902ba05c43998409098a15742d58b8d1672131c1db83d9027616048e5884709c20fe444783b107662e1c1a487bf084e236c5df8ebf04ce2f8e68a89b0970f1ccc423875f0e861c642c084e1107e216c3e98d13170e099c7a29078970f1c6439987370c4e13f43aa8c1913da34545c344e18b021da427048db8b020bec21384e104ce0a941fc873707622aba423c4a30b022c8c9ba83b31d0a1b362708776884f472c0488bb2827705740b8855d0b562e342648b3919521cac4238be313a204ec4e588db0692301475b86cd137e109c29886490e6e2ec43be88f119ba2df409b80cb17fd301639589c915023a7c30146cd8aba3adc7be89be82771cac0ae81710aba16ac5c68b39108e2f8c4e885a90812310c09d893d15f21efc38c8777230a2d9c4df820921ae39548e1413b8e5605740b8855d0b562e3459c8847098e0edc6028c7316ce1b344e48beb137e199c0d5813b13391b363958e7f0d9a061475e899c98e71cac624d1f70ee9310e1d985551885301639581710aba05742048c05184a0ecc621c44b1156123c6b289c8984b1cac4b34c058aaa259a5f1c72b15ba236c4e58c49188e2d9c0ed8e7f13922fac4df86671d452b763a187a915ba1dc45a6c5551279236e26383b70e56236c75b86cd11fb19244df48db8e5626f437089c915022fac8138de7137d211e0ae872b1632236c395815d0d3e272c58c85570d1a10240b8855d0b562e3426383b707b2132459c8ca90b521ccc42389d117623efc4778d1d0dde26fc4dd874711ee2d6c16787d3063a26e40518de6908f1cac4e58557098a1d0c3b987a9137a211c540925f204e379a423c5570d9a19244df8f2300791b3639991c50e6e2a1c0fe45ab82e215742d4815d0e56102447685ab23a21b344238b190d3e155c17f89cb18ca310c4e84847881205742d485ab23a21b343958c05081205742d4817111da16ac8e886cd112a1cac47e89cb108e26fc75b89c91eee3e6c4e848fd8e5647dc57c48478aba1cac4e58f930a562b7492589d08d9b1314399858105f613843ba83f90e3a0ec48e784fc8b57057420486cd0b561bae74283b30d520fe22d5c6cd02e21bac29588ed0aba057439588fd0b56311c4dd89d1214e1df4455943a8b571bac21381710a621b3447e88ed0aba0574395840913962d344df8eb713923ddc4e88743159e1cac1d882d90a560d2444a85ab007a19bc75184f1043e2604a8881671ba116ae1a488c1108e267471f85aa976b116c22b8c12969b05c42ae840d170123f639588fd02b91b360b886eb0a62109c29588ed112a15742d4815d0e5610243668b190d3e13844e5840d1702) (ReplayFast.packedGroup 6 0x299405489b50c9a04ee2778a228153061c15683e3097e2dfa01ac7330e4e1ca409d920314ae057451180350c9e192431b89b514ca297c0c388ab1cfe2b44357403582761c9c0ae8a230e52295c399920302e21094054813f01324d7c11389b5006a32dc357805508b6299201ac7270276297c393813b006a279c0548999027e09ec39b88d5154e1ca452b87332406102430283b7177d04fe0b8813b0e4e109452680a9133200d44f3815d04f61cdc4668b8b1f1a42cc09f81f905924c8a22bc457089e0fba164c7270e52295c3999203030e0a94508891d0a56130c1d98e78844f04ec393815d01524c744cc41f9827e04ec3938171084a29340548999006a279c0ae8a2304f61cdc4668b8b1f1a28cc85988d719ba204c54d88d5154e1ca452b8733240613fc2ad8501044e0b2452f81f9136a33f46a9824a83f326645268a23054a2844968801503f21812164d2030baa4e344fe413f82761c9c054899902ba1ca452b873324062dfc0c3932281531c9c09d803513ce1ca452b87332406025c054826704f22a3c5bf40a9884a05c427f813b0e4e137c9848a330e66480c04b8a4d0e52295c2048737119e23344278b8b121a3ef4054809d076e47441ec82a7239638b463984a30102130c075918a815304ec393815d084a293439b88cd17162bbc0b884df006a279c3948a570e6641848f48d6502761c9c212817109fe299405484df261102a609d8727084a29340b8815d14461cdc46688d719ba2e2c4508e730a62137c51982c91f7900d609d872702ba288c212872914ae1ccc9018171027e28440548a6508b6025ca0e80351369116e5088a4d13324b44146873711ae337479d850116f902a609d872702e20574212813f142209145118a4d0e52295c39992030e5634644da828b0e6e235446688d710c22e2c4098cdd08b63594262849d09be2664968801f1fce035c04180a91d960fc40fc84230ab634940b18809900a1fba054c399073e130c428852b101245fc0544d65949a13fc5199309253a3ef436483b7176d116e09d872702ba288c2128a4d02e204fc508873324061ca452b8d19136a0a2c39b88d719ba204c4668b8b15de13fc39591e9044e117c584877d13fa0c4422d8ab91006349414a82151cce5364455929c9a4b29344cc92d1003e058c7fe4d198cd2337e1499362827f1ccc90182150e4e1ca452b82911c5a0c6c09f8cd505ca27f218dcf6323b104fe393872914ae1ccc901935f012e020c10a8a4d14460ecc66f813f16ca0ca404e90f5030e4b6c2fd84a300664dd45968724827f1c9c532872914ae1ccc901935f0692085412284ff23d204fc6cc90190e9e2c0c96c413f8e4e1ccc9018097010643d47c288cd15de420c584813f0635337e39387332406025c4cc872914ae4d7c10a82911c5a1abc5c4908f136900de10a82911c5a1abc01b941d19aa31cc86784a3098622ac2209291033932464ae8a5e98e70ecc1d590cf008a472caa04be3984a130a5bdca2314662de44a98b7b1d952b4604c8e78908f48cc604442582761c9c3948a570e66480c4238187084a0ecc1d58e7902761ccc0489202884b04ec39384090e66480c3948a57108e072c53283e314be057451181870b5205c427f842518d622b455387fd11aa1cdc1338be30e4e288c52f8ad1013a0ef426287332406266496c8c09204e279c5b291d08397061c3348c250bfa128c0e58c498066130a602c6a10a963012612c09926be1abc2fd81891a7a0114602c49108952f8e04b8b7e884b1c9c2124bbf87b2024259bc5fb1dca17f2423c13b0e4e0574276932313310576274815c878f0f1c048415d82761c9c526815d0e52295c1d88733240605c427f84db09e228cc9848847166e0a044da8bbf25a22f8c32584a314ca130c04c86ae97c7009c34683b11f0a235446688d71a3a2e2c66e8fbd0b6a0edc23c84070cce19549b69130977f1c9c4da8733240608543948a57052238b43578a650c963e144668aef171636dc486939123d12cde39389991466279c560827b29652a3e0c389b4908f05c427f813b0e4e136c9848a3309e205743948a570e66480c204852b089212f425780330ab2048c547918119aa38a44234a8f8e4e2664526872914ae1ccc9018a1125a2381c2d889e7112a08545c68fbd121a29ce1db809d08b1211e393813b133228cc399920319aa279ca598ac0899f02649af942900890576393813b0e52295c399920302e210240ae84cf26be02441fb8b6c899f1c9c39992030e52295c21383b109fe136c51984a31d6e297c4da8639098614ac2a584f1149a4c247c288cf119a213c5c585051f7a243456080eb099d057639387290276295c1d88733240605c4204815d108e17ec4b3c72126be0902423c7270e52295c75b8a5f0e66480c21389b50c720ec427f8189008a128c26d80991466130c27484f1024629349848f85119a2e2c7de890d1582133e1db809d042a11661ec8080884f061c3378ea282bb1ccc09d92030e4e3c5c4fe413b8e5610240ae813b084e0ec41fc84e913890fe635183f8884f057421386a30b0220fc09d845924b627ca22cc42702ba102435183f907663a142c0888f0e860eac09d885b08b2289452784ed24e6266c533828d0c921cdc46a8827099e061c6c444cf944a299c4cd8d21136d1166213815d08121a8c1fc83b31d0a)) (q (ReplayFast.packedGroup 6 0x1abc53182e10c6a351452e4037806a02d409f91eb0c4e13c44cb84e91496136c28b8a310762128c3db8215098614ac6588189208228fc5398eb70bea29742eb863514c6371c2d885ad02ce11e45078407006e0edc59f91e89b8f22544498b8d109e1324706850494e714ac01a8a4b23d608542048033089233542ac8a0f0246059c2d88895171a131c53984c899630ec425184c31d4600cc12047b7827e02d48f587b71a4a13c46584d25812e0aac0c38b7e9a3754cc8e190b7092932c63db8035016a28844d9864d14c604fc8f5863b14ba128c27688ab13ca137c28b89fb042e4c5ca6c892104ce47a4385824719621e02493c09718611ede01a80b513ca04fc8f58627132e34944d98dc71442193431d8a6314ba22ac2ea94e3008a02643088bcb16fe0eac97b82c08c2347ac45585d529c6011404c84a30f6e0eac2f991cb124e136430849278baa13f45d0839d183212541a7910d1c32346a3dbc4a311561754a7180450132130c2a7812309fa1edc4938c191bcf134c0404dc784ee00d426d84e91462145c64d4d25827e02d48f58627030e34941d884e9084e17e4390935f007a08847b8904124d61562692c13f016a47ac0c38d2507c60ecc1d580b5027e00d48f5933d13f5349601a80b5144204fc8f581870c4e29743198a6307ca34926d4c3bd0681359601a8a6307ca47ac692c91b186348d44fd491b81324d7c48d43e5876636a205ac0b509e60f9405482ad09de35648ef43e5881204fc05a8c3109e61cbc4de89811a4a13ac4e2816709de13744df89c11c8232144dc92f5009a35942da83e5098e2e344768c331b131adc0589246990b0c1c64289d10a5e00ac4e14d65912a22445c68aef17d630cc4e486b701611d5e3978e41138213cc4c089bd02ce1d5c9638c851aa616c44dc89c31122127c819874d15de226461985d5248d349605a813f081230c4275872f137a271469289d10056270c29784dd1aa713cc4c081671382390470385b1137222542778b8d137e40d4263915f139134964e284f3130226f43bc84dd0fa22704a8c8307137130c6279872f0c4e0acc6d38b5109de137456f804d15a226fc4e589810c6627246188cff937232664e289c11c8231d45c688ed014230ca618c5d50566137456889c115be013427984ef0052319c6a48197016216847298205276e2bb401d86b7225a270a568c4f309de00a46ec80a92896549205ac13f0e5e189c20484ef09d6137427980b501722a3ca3d81f901422ad448a89a6956b1d840268b0d0ace30cc4768b8d098e13241db809d07b230c40488b0706c2335248aca150c9a28ba05ccad52b4e26744e289c1130226e47e58e41193502d627984dd09d613bc09f872f006a02d402680b9151e51ec0fc8915156a2fb248ad47b0baa1cbc0fc8a8f0056189c4d289b1134e26a456892f30aba51ac10a8895265a2e343c48914956b00ac27984dd09d613bc639821509462ad2639c9050c9a4b0c50a4905932a28bc51e92c113c502e601584dd09de1cbc31387ab017224144ce89bf0c7627242ea86c91cde2edc1d58b30920b13cc26e84eb09de189c07e946b120a26ac4bf89a713524b044cf4905993224145df863b131235ac96089d6977f264c51d92c113c102e650089bd0172268a05ac4dd09d613bc09f872f177e31cc05a8a01137a02e631d80fd141502d639784ef09d613742798c730c4e02e44e289bf1382260408b8e410c76059c4e480010baa086c8c38e6f13860eac25f84b1016a14bc1db85b119fe373205cc0fd193224142b380b923062e344769318817303f414b82151e3a400c667806d012202e411e4905920a286264cca150c7628b205cc297042a03f4801809d0ace13245c688ed16ba0c4400082ef0172255a639c9ab133a26944d380fd0ace3db44d74bbf8c4e13bc26e947b0e5e07e427587790fa251ac5df861097db28043268a0c8c2317542fa83ab1cb23064308819a977f189c39784ef03f251ec5f6872f09de07e41d983ab0be62efa5f6c4eb0ef21f443a085d51796128caa282371f82130a5dfd33d00012b46015864d134625fc4d4899f0a5e381c4d38e8b00012a3e50c89ab0c9a2922482c63b148d228631d89c883f326744df864d139504fe01a8a69027e297c0fc84ef09d613742798a23005229345198b79133218ec31989b514ca369c16489cf0dfe279c169802b0092290237fd2f514da46d459f42c99a3254920fcca570c5a04ea09fc03514d204fc8db8a5709de288c323863f136a34fc9a5413f806a29a43138409027e273c16481f88b4700d453484090592273a22dc4c519290b26279899909de13ac26e8a3304ae299416489e7084a00ac7ec8c94884b28cc051826d236a3262164c4eb09e613bc26e8257094628cc01485d5054239a46a48197150e241435b847311324edc77681851f32363c576803b14da44b45204257805217546d3822705a6319c73486ff2019089e2ea8e450f561b248518bb708ca168a0fcc13f0baa189c4da84ef09d61374511811d0c9a39bc53283ab097e12c40fc80b5a10a1754618924f020a02d4759848504be1abc39e8c0683f326d42778a2309e6266400f84dd146613ac52683b707ae01740cd81051d662844598873d0f5629b48da84c710fe2e3440a88ed17da3f9a0b8c10504ae02020aec03f17ae075448d413f81fa) (ReplayFast.packedGroup 6 0x1c2c6f24353806a052c01b82250d3e128c373875b0ed20fe45318b190aae12c44e684090f8224e463288ed195e27ec3ae8aa3059a0b544f2831106da4ec45ad835307b2265c1e7918e8ebb128c08f902100a51b9e0a58225006e2c642ab803507f223dc4fd42e18e3e175c2f393ca844b0fe40a580370c4e00d411282e10dce1c645a5876f1f9215545b381db03ae3a8c8e146e787f200d401b8627029608942fa8be112050b863138a630dce17d417089028dcf189c38c85d50ede1dc452e8b670c66076c7518a20844b00d41fc89fb0c4e052c01b8225094600d41fc875d0ed632d42a6862716ce150c51f852b1dc6175452e85d70e42128c525818513660b5431d863500ea288453184db09e22be45188517132e283c2e7cdc71901089601a83f9096227340a580370c4e102437387470eea0b6485382eb161e0ecc5648a0f147e17d423c871f0bae130c041808b0b9e265c525827f02ce08944198cdd0b6a14042db46e7806a0fe44fd44b1806a0fe40a580370b021a8c8ca43f9829600dc31384090962160435183f9111e0ecc1d587190e3a3a1477385ab0e7a49f2258c4ef0002326c01b862709d6052c25890cd187e013453c84f3005213740018747011e38e42df86e70efa25f4150821b11da23c46ea8831171a32a466e925f11be128c99685d71ae22d0c3ba90a70766130c0418c5904fe263c4c48ea9206a26326b8c74716321da402992848dcf00dc04786e6996b17d439283ab16b51b9e01b84eb029612c48668c3f009a13cc26e8e39196a23b43738caf1a3d1b9e01b814b096230fc02684eb09ba38e465a88f30fc223c466e88ed09e629e43738976996b4334001932e92ef26e44bb89c08dcf00dc27584dd1c72052c866804d00061b9c65a4d1f931e28a44ee80a31f2d32d679290568dcf00dc0a590cd09e62e3401a8b3b0dce103420589891d52260c7678569005d326e01b814b0002317e3a38fec987f00dc0a5874318231e8c7f6800097db167c00292550f392d0e5b384bb2a192cf675285b494f3433426e84eb000628345018973140218cc50584f3130e2d0c44f8c9b13a912c601b86270006052c277947b0baa39bc2588c4300011ede5f689a2829700dc01a814b254e000c5dd84eb0f6e29143a88d3b09ba4d1c2778a1b0c66121c52884f3132200a40c889df2afe20f65228a091b76059c02690a10056391a3dbc0030e62272c31f828789de26fa0a5c0370c4e00d49c48a550f6e052c535802b22ae28fc5318a6f14ea37b453c863f050e09644f284f109d2113e01a8a31132e028c50782731496145c0b38f8d214221fc22788151aae2cf487f462f8bb219ea0a5c7b7006a00dc9c4814b0a9a145c5258b670a8628fc2958a3117c227ec4058aeb062203ac9148b5c829700dc20480352712052c53c8a6314aa26cc3238a210c3a3a14313938914aa26cc3238a210c5e29745e38a7914c646543538b110132483a30ec5550d4a0eb49d5414b806a00dc9c493cd006a00dc9c4814b141e1edc5188a550c4e20f46088097055613c49178fd304862884390872323962f6c0c1862d16ce29749ba8537070a1872608c035146200dc3138997123e28843168a5d034e27941838c89149615bc7858a3e923f00d420484e914960c1c4f2821505264acc11e8b67013212fc58893ab008920f69c48a0f0ef2189c5318a6f14ea069c4f2870b09e2265c41e894c829700dc9c480350f6e052c17d938920c6247c5318e8d14e9052e0a58a7914c62f8457c414ba712304417d87791462189c278899702961efc53a8ba3034e30fc05189e482970a9427882fb2712317c53a8af91602052c272871d0292049262fc2fb00aa471c3bb871d0aaa08c2608c2fb14aa29bc5108af90f7e191c316871d1366297411880550aaa1dda3dbc035006e4e2452a87b714c6455c8df84db1442191c31689b314ba317c01b84df005200d44cb9157093a189c20487bd0f7e24e45078c1113ca1c2c65a4c11a21e441c0d380bb052654d46084cb584e632d262fd0c317c31d1c4fd49399496156c2b08bb918be28fa3dbd3891ae10dd61ba864112710dd64d8862f14b504fe6dd89de806f189c09f872d006e474c8db837513be1edc62b84dd09e613ac9e3899117c2369ca7a8dbb14b12f863968a4523a61cbc5298be12906347a5f0cb7f0fa200ac5e947b7a3a61edc5ddc4ef17791ede8db91d30f6e0dd415784ef17750abe39682af13220aa44ef801909d62dfc26e8a2a96ff29145048dbb1c0e01340158a388f6f13bc5dd80bf17790dd68e991b709ba13bc9e38375177636945de43758e5a189c2778a1b09e600a4275946b052e137405a8a530c6629441b58be0816b1cb469f94f514a229641de919b167d00de09f8627016a47ac3db8cdf027e02d48f587b7042a189c01a8409136600dc510864d0c76298c52e88ab0baa538c022809909460dd426c8d3d09860eac72c8199090a570c70c848d2b2e2edc780820d1b1a17cc5bf8241024205c21bac8ab0baa538c0228099042a383c1d58e49090a2e1cae18e1900ba2edc8778d8d0e1a08341ba8cd49c930eac45585d529c6011404c82150be63d8427e8485170d383e45585d529c6011404c82150bea130c0198a8d09fa2e1c2428e0d87a60f6201bc035016a26cc3db813f23d6189c25184f1004e00dc04c935f16da)))) (q (q (q (ReplayFast.packedGroup 6 0x13749e384f309d64d2c22d802b009a1d5c396813f13210bb625c84ef09e600a467f8257007202fc9a58c9b18a200ac3b0845b05da375222dc4dd278e13cc27584ef08b61cb45e9899116fe277a628c257097202fc3a084eb00721f4470782e518a1326e67f82570972187c64d4cff84ae12e42ea84a3193749c400047578fa251ac1694257807212e412b85a389d635ba12bc4b909ba00e48db87571caa00ac2d484b91936013473384f3032e095c2d1872f19fe260272ac8791481095e8db84ef0b5213cc6d38197044e095c026872f0c31326e01c91b70baa1884ab487570b5212e42048c9b0b461cbc4e1849f256a13bc82092412a89326e2ea8c9a8eaf00e48db85d509721d5c72a8c9b1caa12e401c8757236e399e2ea84ef1cde0eac731819b094641c2731c05d00b2570a72ac4dd097136d62d4872f0a5e36d44de8e411382131c1db8e570d6e1b24026877d11e233742d8816709e626023abc4b9000200e48db84b909e61d5c5c685d509ba168c39789c113023e344dc8ef111311d5e2d48039236e175425c889511c213bc70784dd1caa13cc2518cb50d1a398c6d382570eae14bc3ac4e63a36e168c6ba872f0a5e26fc7c989c09cab00e48db85d51cde3926251902a9c1f000425c4db589e6137405c4d218a6626d264dc4ef02390db63be804c807312e4275836d0072326c62995711a4213749a38db50e82099c04787689a77272c3988d3a9c0b3d944d64ded89d655c426e93471b6a1d041338c5300060ae40ca87689b6b4d1cab88c530f461eec02686190e6234e66dd89909a4313cc25c4d1f8eea07845b34c9ba71212e262ac1f30fbd30fe7e38a2e95c7121c7a58c2a850f01747b9403989460db425c800309e62b8c143812d172213bc62b910f220e00a43d1834324f200e2143c4b909ba0a1a49ac9c7139626f44c0899d137e270c2b0906a850f12e41b684f3094625dc275957115c6000c49a89c7139626f47208981133a41ac1434977832213bc014493589d655c43a887311a762b8c50484f3132226b42778a1b10532b644148d208ed31da439889c3243626023b4c991296608b236cc9df13aa278c4c1899f10fa41ac4eb422d947208b44ef461992ee26f21b6c4a306da12e4815800086db102425c808f029617542758003006e17d4aa285f90d1a2c643548b670b7e13741b684a309de1c9426186d9235e02541ec94950ee60edcabe87a3009a38e43be88ed11de32bc5c68d1d1a3e131c7968c2b14290db62518ae309e617540a5800309de454c01483d91cde0db41e882a1032e3bb225cc0350c324a9c2ea84b9094622644fd44b9894618649018035254e17543b4954516ce17d458c84b90812130c36c80950cf638344cb84fd146211fc2274769894600d430c92a7205627ea25cc0350c324a9c20484b9093a0e7470687688db317d4aa2850b96322d9c9e544b9806a186495385d52406142c25c83ab0946454a25cc4b9006a186490192a70baa55145b38e96897300d430c850b24064a9c2ea84b90bea551435486d9270a27ea25cc5d5075612e48a9450ba54e175490189e5126a142c1d983ab09823c8c209450b9252145c57c85f52a8a2c645b3809505fe142c3b94935894624d2285c7a90a1524d695385d524061c9449a83ab292a17d426187671fd924d62ea87250ed32d6c4fd4619911e1da439085d9012229e430c80350ed2176404887210e3e1024447814b141e054c41d89350b9f173c2aa8f712329173e4cb8a3101223a14120818d0a7e1db4831852b0a9a28fc52585170b9d2e4e6e385b0926b1024447814b0ed220ec01a861914621764048871f24d2069c887910703063a14188809d00da2d9c7b88d390986430451f83ad09fa33443d38a6a9077176439082952726434430f4153806a176404887210812052c4f2815309da145c4fd82f11fe63ed49178267031a14fc93182d526e61dd418880eb0a5628fc282883b048d054e01a85d901221c8438f89350102030c0a98d4d13f524d601a85d9012227ec17880531f6a063c160818316ce01147b887748c331da42ec80910e421c7c447803514f2186426184db06ba465230cc5d901221364390871f0aaa150c2ab8b671d0a406c0c782410306137c160926701021864083880b1dee344412983d5126a1f4a30cc5d924ce1c8438f814f02a2099430c84d694f300d4204814b1f6e2ecc152818d20360d9c40589fa896300d4258497d842a472c3918035081215541d384c31c2a19ec04b822f07a6265c27e8a31164225f2258c54d09da2c8411284b092fb08942274903806a1fda447d1d30baa1da601a87f726591d76138803514623ec452546e7a19e0ecc2fc86a38472130a285ca4b14c628c45358db5132d12c64cb844f806a27945358409141e1c2c4a68caf11da2e4c489855b0a3e28fa1fcc9e514d61dd441f82fb1c0a283c38588ed04e251ca1a9c22116cd089617d8f9082971604351888e806f00dc11286e70ed2052c58c855705c200d41fc869f14c612c4313840909460d4c01587a70f5228fc4fd875d0a162ccc5ad89e507b20eac73784c3034602544198a5d0c66288426d844e906719ec62a436d894602c4ae5915286a700d41fc84a314d60d4c4fd803507f2052c01b82250d3e1b9c3e984b1139a283c276899704fe29ac5d1875b1632155c170889913ca) (ReplayFast.packedGroup 6 0x294204814b006a01ec51f803913ca04d451081531366072c0c48d3d09b6292c51884f1192e265a1e3c035146200dc20480970122265c1ec80a3076e3d0a0e5c03502a626cc01b84090396025c04c935f132e17ec13b86af124a22bc6ab824b01460f1c51841cb806a10240e585fb0bf200cc12083f72395072e2958a690e42090465884db09e213a416c86671462265c28b8a6322f233020a9c66f084e061c2fc803312cd04d601a89e5014a01ec51f803914ba0f8409a84c5077a054c4d98d25132e302443d8aa7039613f2176c0430861072e01a8409039631ac5314153877a2fe467e8997115a1ff481a8c02826b00d44f28a31026a054c01c803509be265c4d98a5d0577007c13b8037035a208456386890c05054e01a8d9913f504d601a80a51462137c4cb852b0812052c534803914ba283c09a854b0892292c0a981870bfa19a453182499b06230c79d4153806a27944cb8a0f04e628c4204814b14d200e452e803713660b0400f81530e424d7c11e82d9035a208c41088dd158e1d64342860282a7127401a888c826b136401a8409029601ec2ac8123025e2dd44fd40a5806a0ecc26080a51861045601a8a6900f628fc01c8a5d006e0ef478f8ecb1276298c42e91e90f622b1c6349258814b12d41d591cb0bd61c9203dc03906ee01ec90191d3014a15148208541022a1abc0198e4d24564c1c937411583123b8a052c07b240600d420489fb093e25bc28f407b806a00ac24f84090ea2150c28f807b254e4f6c41e8217107e3cd458880a520860c749d7857f0fa501ee204803513f6150c24f8f35161e2c648314039806a102401c81530492480c8f592a70baa194403d8a3f093e150c9c38ec70a4e147c5d391f31132029203dc035049200e40a992a70ca2298c32b89b30caa28842ea89cd240600dc20481350946045489b82ed1496113c3ba8add05b2283c77d81f307f2230446388c910622b643f0899706b6056c79984c30756454c03d82ba889f128c2ea8b190bda130c791809510660f62176c44f2169045609a8035049200e40a992a70ca2298c32b89b3240600dc2048a6b174604544948a0f03e613645188e0b1c4e11e43468ac905da1dd208ac0350072054c12492a70ca229ac251813514c6195c4d986551442480c2048a4b127231944778d1d022a378a227c47f0bda130a1fcc1f324da3e7209ac4a3049200d40a992a7007219543288a630a56480c2a6844f1442292c243813507f229aa227c0351496288420483d91c1a0edc5188517194104d601a8a4b08122e8c49c90db0efa23ac4278505026a042c1ff43f9a05a27ea1c1cfed13f50bb685389fa8493054c01c86530cbe198432c91b704921ce427584f32ae2023c9bb8e05211234ec8db85bf05da1a34003868f0ee2264450482d91f3a34b473242ed9c0a00dc17687311436264450491e3090e059c3ef850116790bb64e389bf13020bb44de4249870600e43298153236e13ac04793770cc21cfc26e8249268e4ccc12e826106220ca404e8cd100990e0e01c86530cb2054c8db87bb06ce364427984eb0cc21c84391873f0492454c8368d2f09861dcc1d3893c86cf1dc45a6876e849355c470284dd268e46dc04784f31f961da462941538072054c329873f0cc23cc436c422f87062dc40ec8b6682a700d43fb822f093a00d426d8a2109b2292c01c845b02a6265c111839d0e4a474c2ec860f0c162cac53c8a0f02ce09241fc880f089e499c1b3910704c223c44d9826719ba007c06b8ee9085a20247fe444fa57e4f349554249806a292c24e84090ab624e426b8a6b013a499c01591570f42279451f8a63062209cc280824887f323b444a8a4b132e283c0b3849d0e4a2cac1ce8a2106ce4afc32e8b7d14c50d9e24e87250c1e17641ce91d324ce441c13286830622455c3c08a6a845f128c44780351462054c2048367097e2cac39291cb042a08bc33d84b109f90d9e01a8409111e052c0a98367042a48843928a0f0bb2173c1b38215111e00d45188153007210243318293221e441c27e823d06220274036854d1d0a149c2618447147e42d46688a6a86cf223c01a8a3102a6265c01c83670cc613f42a682250962130c2278e85088e42d21b3c409111e052c0a9803907f20d9c27e8bdb0d050d9e01a8a3102a6265c4f2888f0072100c27484c319ee292c2958b67107a1dac51f8e07042e498c11e8367141d0fe6204888f029600e486190c10d06100c261890306a5054e25184f309be13b40a980350072474c32b89b3097227942ea83f9141e12bc04b84c30756472c39244afa3a6175401a84af0eba47a49c689fa87f300d498b89fa82a713b401a84f309be145c27880390812052c62a83f902a620ee17d80550ee9054e01c803509e6137c27884ed0a2e10240a58c5507f2197404b8153265a25f474293a916fe1ac20a9c4090296137c279883b02a50fe64d9868322ae430c9e2870307f20c040c68f6098ab10240a58097006a15545b38e8516fe26cc341915715f229ac507875d13ca314610a87548ebb0c543ae4b7f85564592306c2152659116e306845a907b00d44fd46d98c3e4cb225cc4a31a89116e8b4872485db41ac2808c5484af1b644ee417f948a121c41e4039894612e401c825719fe0bb427984dd09d613bc1548297055a116c15782d3005605fa22dc2970552)) (q (ReplayFast.packedGroup 6 0x1ec51f803914ba00dc5108487044a225c68e8c78844b121c884414b8296049e01a807b147e00e452e803714d61afc112822b207a049a115c035044a13a45104225806a00e452e8a6b0d7e029452a807b147e292c2b088a883d344fc697414b806a02948e993cd1641032625180c881971afc71340c9806a02948e980c90e42032c0a581e914d6219c4fd41e9806a474c57c8a630072297401b84090d7e24e46cf414b8a9a0892065c0c9006a26cc05291d300f628fc01c8a5d006e283c0f4814b14d608ac3b987750d1a032c53187d30d7e389c09340cb814a474c115877501962c4404c84c309b60d72115c035014a4f348e9414b83d202948e980350072297401b915714c6052c2768b210f4e42d4742830308861ae427484d90b86288451890370ba5052e01a80a523a6455c53181e9141e26cc52a803914ba292c0a5868f0c0e230446488a30fc208ac04b8997193a3992115c0371ef2130a0a5c035141e26cc01c814b14b907a601a8a0f136602948e9803914ba00dc0f4915714c607cc92e8035014a474c8ab8a630a9a292c2aa8e850a56032439089b300f628fc01c8a5d0eaa265c0b3857d1442136c28b85b11126213c28280eb166627ea0f4c035014a474c2a6803914ba00dc2048a6b022b24e485e40c99a820322065c03514d628c401a807b147e15bc01c8a5d006e42f2064c035014a474c03d8a3f007229744f280c914c6455c5ed8af914d6292c08a8a0f25763b52064c0a523a603245b38035007229744d989e5019629ac83b8a0f02971ae40f9803513ca00e452e80371565032e01a803914ba029452a86bf18fa22bc5538d5711de032c8488a0e819702948e980350812089449c877c819300d44f289b3014a29548e9807b147e00e452e80c91496032c0f48a0f15f2298c0a58aa711de08ac3b18a6a845700d483b8add0fee0d4a0f4c0350072297405291d314aa27940648a4b00f628fc1388ed514d6455c531814b03d222ba0a5c035007200dc49240cb806a00e452e80a523a629544d989e50192292c01b8097132e09dc0658a6b22ae298c0a58a0f045622bc492422b90563d520a5c0a523a6455c01a8097132e292c03d8a3f007200dc83b87a915ba34bc492822b115a2c0c3fe8f8d1461032e01a803914ba01ec51f80370ac22fdc76a8aa7141e23bc57c8cf314c503262a68bdb044a125c5318a0f20be29aa052c039006a032405280cb024f136451840cb806a13b44cb89e509d2288452e803719d1029601a80c913ca029401c8a5d0946032c51083b109b60f1c26140cb806a03244f280cb030e26cc01c8a5d022a0aec4cb4115806e00d42788a2109be28c428b895c819700d406583b3124e032c01a83b114420e6452580c913ca10240a5803914ba00dc4cb81271462028c1de8bf91aaa26cc2438a630cd20452093c0cb0756472c01a83b318624d7c5814115806a29a43708d64819701ec01a8409029629a452580c913ca029451f803914ba00dc25184c3012e02649af89970bf617e43578a630d72032c51093751b0623046548b030c021b8c8e540cb89b619bc51889b31a6a3e32064c4a3006a00e403d840902960294064811501963d844cb8a691c6e292c10a8a3f14ba0ec41d983ab144247645078167190628c424e813525fe4d7c9338cdf048248d40408121020e016480b88c4822b128c1fb84a3014a032e06584c28193029401c84090192061c25183f7022a049a1fbc5eb1a81049e27484c317c64d7c34085f4822b032425185e91a8103262748409029600d451080c9022a4b6c68c82d9026a00d45318a690d22049a09ac49d1a81049e01a8a63144229a403d8a3f0072297451888fb18d6140485888a6822b00d451080c9042a029401c8a5d006e10244d981150bf617e43408c250d5e1c1437a87030482136409385d324b228c42ad922714d5045601a8a211ec2265c064840902960e641d991d9141e350424e81151461032601a8f61132e0294204814b0e3e4d7c8b684c3283a13641488399136628c408a8a0e814b10240a585dd006a01ec51f803914ba00dc0528135042a03247b0926b132e06b42d4854b1a7a0c6c507840d08160fdc51083f926be3934a0e9441166e13642e585c913661b845188713003e04541de86b7073e3cf4429887109150fe62fd85f90d5e432434043f7806a04d4064803900f610240a580a5039713a40d6cf61132e0854935852b147e292c2ac8449094617ec2eb935f22da50741208291141e48340b381ad09b628c428b8b92835b175c27e9267010203ac1628265033a01745f7911b0ab6440a064c1350812052c01a80390312061c69e84a30192032c0d682951a82175c9c9919e835b288452581871366062410a82450a5629744cb84fd1a82175c2f485e524ce020480181230522011450784410afa298c74987cf02a62fbc8a4911b12b209943c68ff082a7017436791e08197128c06540c9894604d406480cba6be3502064c1891a7a00d40c380a509b6145c5188a4b136604d410a852b09e2009c01a84a309e2265c03d8a3f0072297401b840902a602740e58fbd076e0f646e380810b6203ac06580c90a0a06b441588888397128c01b840910ee21ec4278aa70a0a181407583b708b1054e01a807b147e00e452e8037121a3d0c43d8b8d076e2a9c44a85ad08f2101c3338924826b) (ReplayFast.packedGroup 6 0x35bc2058741081e1cbc4df89c91c823c643d580d0881f0d040528039006e297c5198b791e85102e27586650e7246e48398f6687f304149339002868313bc03d430999ce180a064c0911e3a333a049c07b09de029418480931aea0d6c01c80c90e5e27244c089bf03d227041de8c0910f62a9c8ee40c980f61374052803914be0d6c4cc830914662de44234093861209141ad80a500f600e406484ef012602941ad8999007237cc03d803709ba4f1c5bc8b4e812737cc9a584eb0e5a291450d84dd278e0ef48d38093009a2e3401588951c8e2f4c65c40c980f613ac18480c9048a0d6c052803909de00a4a9289b5135613744d889a5135e25fc4d383bd18124c8443d43098192029403d83091b4e3484833853486130324122835b014a01ec01c803703d213ac1848eef1ade0e0c4cc8a5f14660b4c277802b0f562de49848341183a304a1c1c72f137a26044e08e4119090c2618484eb09de00a4164897f136a26bc4d189a7135626941838167009a4cd401589a8861309148db93c70a6a13aca7a804d05a61cb469c40c9848a0d6c052807b0072068c064830907061cb439783f709de137490443f789de13741fb90671be6264467093c687ef353c4e443839332297c2778a2317f20f1a184c03700f616fc1848603115e355c1ad80a50706266413b824b01460f1e26e8a32870700dc03d85bf0612180c65488c106b600e41c184eb09de384a1c1c5bf006e180c4578d5704ee092c05182bb09de137450a430980f616fc1ad80a5007200dc52f8a5b13261cb434884eb09de291c50e8487003e30ac4608d61171a0fc422b839f10a2215c1848ec11f1a103a064c35b014a01ec01c8037019216fc1c18a5f14b6264c3488c6d117a231c5778cdd078e2e7402643c794b600ac2758a3b09de291c96f8a1c870700dc01c80c900f616fc1ad82450c0622b43fe84ef1986137481240c986b609145ec80a500f600e401b80c9070613bc6f9824517b20d240d183c7115e355c12580010d2a4f1c12680a32a8d0f1e12281a309ba093439694e0870737cc02686dd20b1032603d84dd00f600e41ad82450cca13bc2758bd90192175c1c1804d062a3d4c6f28caf1a9623b45ae943d14590e0e1a481a300024ca408b86cf0a76479208bc7ab156e14542339114819301ec01c80a506b609140d18349022e032410b932c822f045c27784dd0e5e09321b3c72d14bd0d6e279807a86a726f471389c085fb45243c7879108ed08be3ee917a814b00e403d81e9014a13ac04780030b7e00dc9c49377268e55c42ae822f0e6229446458218845f272464584ef041d06ae3dd84f3045d029603d8003011e02940f484eb05fa06ac3dd835285fb07a4052807b011e13ac00182fd06a701ec27784f31c72013401c8037006a16fc8d2932511da23c45c68ca919ba449c1158b3b11be307c206840b20aa2624016c57100590bf63dd914106cd08ae9678a2883d3137403d40c9800201ea052cc1100f700d40529203254e032403d8a4b0f4e0e0a03dc035007229740529203254e032411582fd14c61ae401b81e91952230413e8a0f00f628843438c2a84fb1ea40a5407b806a0294901822b254e136c518807b147e102c20681e9115a1ff413e8b19021200bc01e80950ae2265a13ec5a9006a0294901822b254e136c28b83b103d222b466e807b147e102413e853106a6057c4fd8dd12a210d4e01a807b07fe28fa13ec22b014a480c01a92a703d216a426d8517076222b466e807b147e10244fd951108f216cc0b2815f07fd08ae0f48ca9118222bc3f088ad19ba1ff4453884f019200d405289cd254e480c03d8a3f0072297401b852b0aae153458c8a4b15ba283c1a98a630d7208ac51080c513663bec0f986f104fa0ffc2b18b0b027a1412115c035206a08ac518427d8a9a292c0b282db1f0e0d6c510827d018a26ca1a9c035014a480c06492a70f4a0e0a115c035141e3cec26f899683d300d44fd80c9006a02949539203007200dc7f687a5124906ae3b8913d0ee5052e56e8b190aae2f12064c03514d60294901807b147e00e452e80370812032451086c3207a28c424e814b154e23bc3be84d91271052e01a803914ba049e01b8602822b4c3458a40c9806a29ac05292030072297401b8409094613a408a40c58cde155c58c81aa814b00d420480a523a603240628a6322ae2be45358a0f024e187474284f1132e247c26d8a30824f00d405291d3279a02948e98035018a298c57c8bdb22ae032401c8a5d024e025c26f922f25f608543854127806e00d403d8a3f014a474c0628a6322ae29ac5ed8a4b0ac200e452e8a2116ee2be450780c9132e1fdc0a589e5024e3dd20a5c293281a08f45b3809916221dd2093ccaf006a283c0b38a6b0ac22794830827311e237e466e8a8b085a058c3eb40c5819202948e98035018a43040938b670ed6060c3fb91bc824f00d405291d3232a03160a58127019202948e980c5054a41dc3d481e8818b1a3401a814b1496029452a807b147e00e452e8037141e08ac26f8a310a2e13c45108487077a40d443d8b8d018a347444a83ef09062e942da422b806a283c115814b00f628fc01c8035132e292c26d8a310a2e00d452e840b006e2ed41a98163078e21ec36643c7806a1b8401b8aa712490d4e01a86e1006e2a7444a422b806a265c346814b1496))) (q (q (ReplayFast.packedGroup 6 0x1b9c0938397278e3eecab18535076e1324052801f1dbd0fde01c839f1b4a0a5c38e871b0e32102494392e5097e02441cb8acd07a2066477c9119000a43c40a3837886db02e41a0946b09d6137403984f31b4a0a5c3bc80390e3a1c6c38c84090e8a302c3af85bf1c7208f43be84bf012223b44788397171a33741db8f2d098e307c514407380724d6405c834100e651ac27584f3052e1de426e80390e3a1c6c38c803706da0fdca6d8f1d20061f4466792b11c5a0c6c11e8ee708921b9a1fbc0b906820a5c01b84dd09d60db401c871d0e32255c0208099047a3c5c00041278ab6148471c407389ba00dc03984eb024e19941b6d3c728ca37cc2b3895d1f75049e27580b906820a5c3bc84dd00721c7438d8719024e1d340cf867d1bfe1434a6d93872ab22e9c6c291191c2e0242093c5bf0ef213742758073006e0fdc96c8e3906da23b44788ca919ba08ac975852f024e28b472e8c44824f23b4654812687ef4f1ca32934b1be62d8c7dd434180724d641a0439f854219846a4434189e602e426e80390e3a1c6401b952b00f646dc1a086532b823484737839907ee1adc72b83b7073e1cbc4e08ecb10ba2e2c26385670b450e7e3bc803714663b2c42e8b8b073e131a1fbc0390e3a1c648db86532b823484a95803707ee273c2758779236a0a0c00f877d1abe23b21fbc39900721c7438c91b70ca65704690952b006e1cbc4e084eb1ade30cc4768d61171a3a0c2438d751b6a00043a68e54873f13ac8da40b989e602e426e839f09d628a21cfc03926b213ac1fb80b9073e29321fbc0b9067f13ac4ee40b9807200dc19f80b913ae01cc4f394bd2a520fdc4f180fd23de27821fbc7190e3a536c2e2899e81730cfc2b385a90ef2137401b807301720e7c4cc82d318ea0aa45c688ed0efa25ec05f85be867f137401c89d9067e02e43a389ee867f137401c833f26b228ca19fc4dd142a27644c585a900721c7438d87190ea20cfc9e38a0329b6335c18a89a707ee28b407e8a2f1c4242ea1fbca03062a1de4a1e8de4873f137419f803901721cb41cf895b0e3a1c642b3840f29b60fdc95d80fd23064824630887e881f36ecab143f780721c7438c94db07ee25fc2e292d687ef0c1c50685c513450e7e3bc871d0e3229144c78a191452281ca6d80a319ae0c546438c891b5232bc8d888ed01fa242219fc72d0072137405c83f7067e0e7c4c78a290146028434d8b9b146d0e7e01c87190e3a536c39684dd081e262c50a8a2f134e121c1cf889515262e6c513439f803e09dc01b8caf1ac237e47418457073e2ae4428440f80721c6438e94db0812159c20788ed171a460c32980a115690cfe39693c728ca466c19f8b8d11da103e2658c3287ef0aa41118da720ce02fc1fb8534817313cca95877909ba02e44e784eb084902e6279952b236e0d0432984dd0e5e13ac6b78c990706369c05c43418ef213ac26e803701a10b86873804c83d321643fd40a5a6964af4243946280f722ec5114073a6b200e601b803900f602941a0807303d20b8426e8a231be64f1c20791b512b9103e015840e86b7470461542e189d601ea0f4c0a500e601ec01c8341006e1cb450d872d1be607a402684eb148a47bc35641e99be600ac27584dd278e391c4ae40938e5a279a039c35b0682024c052807b007200dc039898313ce27844eb872f137207a4275906713ba27540b382e10056276c26e933513b10b8627589dd009a47bc17041e98946024c039803906b60d04014807b014a279c39789b92a4a267c4eb89e1130610244f18431009a07a44ec91a7194e196c4ee855b285e276a218c02b09d6276c4ee861705c313744ec4181a9e62c72068cd6f009a116c3978a5f144628cc91c91b5191501ce03d835b00e6113c01c834109ba029415082971a420a7401b84eb0e7e1cf46b78181009a034422c839908b61cbc4cc8a5f24722dea068c039014a01ec2758341237201342eb8721094600dc01a86af05c23c8c2a28123010238e423f809d0e5e03442184181814a01ec2758d6f068200e401b802b08fe1cbc4df89c1139239046458f190d6e060408b447f814a01ec2758341007200dc20744598bfa062c02181db03aa470c8dc8d110001113e15082970946411c8384073807201ec1a084dd014a00dc0398d5909d635bc22791b908b21cbc22dc9bf1c82034222cc4eb14be2de437f444f89d635bca8c802b25ea1ebc72a85bf089e297c5118a332612322a227c72f0a5e354c4de440f94be288c205ca3326122572039c03900f60d0426e84a3014a102427580730bae0f641d58d4107ba39bc23984710cca1ce43cc91b880e701ec01c84dd094604148389003013a4ac403985eb2422102a039c35b007201ec1a084dd020a400c03692b1013a128c83883db09d6029401b80350812130c295840b0bc601cc1a5944928d604bc82080450882113c0268e390862116c207845914bd116e74a8a291916291a22cc03500720d0403d835b09ba128c83881052006027495884c30a56102ca2490410bc651ac20480a507b601b4039834b025e0114220844f009a10c416c8037081e28b451d890d0d3621dc34290b088632854a1c869b1ad5103e275840f0861113e3d782fd05ae3c42218c4eb009a38e46d091a4881f51acad387ab009a38e47b6943d16a64072205c07b09d60d040528039006e) (ReplayFast.packedGroup 6 0xb2e1a489db214a32ca139c6530baa000c5af8a87032e11ccac28262849f194c2ea801b0f7228dc0018349131a0c1c6ca89da80c71de400d87b91c7228dc399806313521df44778d1d1f3a35a20f2c73300c61afc513877900361ee471c8d9b1ad632a468b401b89e6263412781e5009a006c50284dd144e0c1c2758a36849f00041278c5f1481093e26e89db2a3226a41278a3d09de285c326801b140a289c43c829720963c7c51d424f8ea21994a358e5483cb07941278779000235f49948c3b0f31093e16584dd09d628dc00d8a0506ee13cc4c6816703ca1e643ce81ed0db60c4451e83e913b623a48728273135248744e1824f1fda2902139c2731cea42ea1f4c1e5191a00021bbc1e5187a00020f2c1e50baa194c6ed82cb162616fc51e837713b6079482582670baa194c6ed855b09d628dc00d8a050e661e6c7a79117144e13cc0998151179226340b38431243a270c6b58b3b112a225c4078b8d1a3a303406a8e2b07d20ee43a444318ca6175415c800119c608cc78b8bcb088e17da1bbc1e50baa194c6ed84eb05961e6c7a7911723aa0002165c7791af907963bc8d7d1476156c27582cb06ee199421884e30b361664368949d03ca5292218c9db144e13bc50b83bd086226a4a7a9499138637144c64431944e103e31d895c86ef276c51d84eb146e006c5028a3d0b7e13747b3831106ee26a413886351f161b944228a1721763f421bbc4dd144e28f4399949921ca33e46b542cb80020ccc6178475059601e402f8a4112ca1cbc79089c285970ccc617847519f6435200dc4ef142e37644d4840f147618ec1bb84eb146e0b2c4e1876120ce006c99d8a3d1b462902207c4ef06ee220c32987610baa37646ed840f0f26395c7a09204881f194c6c787610baa37647f08f4f20890b2e6c083770e660b2a1bbc4ef081e28f43328741056a26341a493b306ee28ec6ec89a9142e2fe4212c4dd144d103e27586e1146e0ddc27783f789ba4baa1bbc04d0ca62c34570904b04ce0ad4275898d13b6270c26e8a271c7243946e2824b076e32bc72b88ed18c50b2e94d8a3e83cf3cfc5f5414b80ba01642cf41298e861ea43b88773227a1d0c3d4812903ce3f8c16587b50ee61dc422486b103b23a1c88b814b0f35079e5ab81e685972d6480481e7a8561e72094c7a90e861dcc3b8812902970c8c4fd4129889204a42a982bb268904a63d4812914c6297435c8743005628fc525814b139a0a9c14882a5132e27944d986350c0622b43fe8f8d14621e6c3ce805f0b36079c950414b8f521d0c398814b14a90aee3a1802b26920b3c1fe92c884fb1d0c13e417d8baa0ec483f410d8baa3d241fb407387660cd201cc84f10ed00de49e9252806b00dc0398039006a0b2a01bc10d09b600e401b803500e62f8201bc03500e628840868037141e298c01c871b0e32102490191d3084a297407089b3081e010435083b31dce137c6028377132e0aec4f2829118de316c1fc80bb0e9e0f641e7817d0f6645f4002440f80e6474c9018035006e283c01c871d081e00d40398037141e480c01c871d219e473c4cb8a6323a6109407089b314ba288415d89e4884b01cc8e99203006a29a401c871d0e3222ac3288231219e538c8e7804501320fb466a8610821b00d4039810d13f5103e1488e2d06350fde34f87bf1156194449e896b0de50e7e17d85aa821b01cc01a8a31006e283c53180390e361c643a3874b0e9a480c8e98a6b147e4c5c62d82e51b32265c4f280a3021a199c1d88b6d0d5e026466884c30622048c166410d806a01cc4d989e5132e474c9018a6900721c745108bf914ba22ac328861112360fb201bc03500e6298c01c8037069227ec3a3874b0e9a474c5358a3f021a28c41cf8a2107ee19446ee8a5c87ef00d4039834914620e7c51080390e9a28fc3a58a6b0ade1d1c8e992030e3a1c6c38c840929c60fdc69e84ed17c6265c1d983ab1912011478b927d13ca026499882671366007c0298081026202740ad8f0687ef0d24039803514620e7c01c874b14d61d1c8e992030e321f3c1fb8d2513661d744f2829529b21a8460343f780e613f21cfc07300721d1c8e992030e9a1c7438c866707622db494a84e90bf21abc78b839f09e2061c04c9292821b136c039803500721d2c535874d147e13643a38a691c6e1cbc8e99203021a01cc01a80390e9629ac3a68a3f149615843a38a691c6e474c90189e520c223b44788caf19ba0fdc692909113650fde5258c81132d043601a80731442292c2b08d1909be26cc4cb828902ce007c2d8889511262244407884f15de035c2828bdf021a200c043439f806a01cc51f8a4b0aba474c9018a6900721c6c38c866707622db435784f10132265c53984c280e713bc039434185662b7a170c98d0aba263a093ca95170902e63488ae280e700e403982e0814b0e6489c407380724d6403981270ca602e41a084dd1f7613ac052436d8e3a32f40a4814704bd029632993c728ca159c2798653278e51946d280a500720e7c29a82970e3a1c6c38c80370812558c499801f01222b3430a839707323a0c42e886510c22e2c41588970992144c2da4127807202e4039839f0682369414b877909ba1c7438d871909e651ac275836d0fa238b41fb836104be0274036812726b63b9c01986e6824f00e438d8719006e102425e84bf0122)) (q (ReplayFast.packedGroup 6 0x10c44fe8c2f222e1e4c6a6444f89d62934015801b0f564bcc5324425805628cc1a0866d09d6089c72c8a65032e32521f8c4eb149a288c243802b09e600a496884dd261228cc59e81f118ce32521eec3d122cd0bde3a5833705ad09562eb84a72719090e2eb83870be9067e072844f033e419c8d982430099067e22780e50ea2156c12a8e39009a33bc8d984ef033e0f0417b83dd0e3a472c1d581412a8a552457643dd85ee0f04154819f15a213cc6858ee707e2024425e84bf2a8a55246d9852100da47cc02d80591df20f740cd891087e30aa4943823f006617cc5d342f785521c849af928722da0bdc2f5920687831d3410b82e524e24d7c943419f8ca6067c3a68dab0bca49c212ac44f01ca00ac3b084ef0c4e0f04329825487830abc34885bf006a1a2c45a88b3195222fc11586e907e24d52072c1c1049238e43d580e5055f30fc52440e58492006c157852f0a0207041248e390f5603941e084ef151d0f0607283c112e6092434881c11c721eac2df8c6d0697334c45f42af8d2225cc07283c103e607041248e390f5616fc01a872f0d1601a445b88b309de13cc47188bf0eb234241578c73151d039612480e50e5a0d2c7234405824205321a5c66d0e5e13cc0348cdf246d0abe16c834b00020ccc5999315163903960e082491c721eac3a8844f01ca09563968e4681cb061c3308f69179610140724249800200ac026855b0e9a03fc24f8249113209541578c5d08de14a408085d723650abe2ad81c10ea200ac3e88255049213cc21280ff1c32127c3a68899055e467a212c49f01fe1d340368ccf0a5211bc562425584920954157c297089d095612484f303821d4401587d104aa127c3a688990e9a156c157851d15d6113a157c21b00da04042ec900284ab127c3a68899043603fc015804d0ab619cc15084f309de3174014825500da097c1628dfd2365095624f85290a3a118c12a40bf855e02fa124c02b009a127c07f874d0e5a466c22784f3042e49c406185d726be484a0e0c2490ab607042124431862243ea0e0c45710fa10c41e08249038225cc015804d062a1cbc0348741055e46c46ae88ed19522fdc277863b27850abe07e82ae88af0704a35844f8e5e01a2224c74b191910c61248d7909e640341c1887c884b38e41fb800087071d441c18d6e8493092400043fb948e0fc451643c193560fc44d342e1806a4c9a124c1c112e60924015804d09de4f0c24f91ab05c20fc41e0887d28d635da1e0c3f11d521aec18a872f0efe39044788c5715b2269a170c2490056013427793c3093e1d34170872f138a49c43968a8485c328a48d5804d0ea246c4a328633077a3c7c90a89ab062a546443e42498ab638e41e0874b0f3a3234188887d049228a4523874104ce13bc2798a191b520b82124c01b187e0fc42978a2d09de3aa41248a1487e3159c2ae804d0056006a0e0c3f107f6109461f8691009a159c3a881c1278e38e424f8c3f009a159c313897309de19b450a8377134e231c56c8ea6884b0fec02683f10ace1994a7e43fb87e225cc000802b003615742ad83c10e9628b43ce8799066e1adc5f686cf187e1a441fd8a150cd619dc51594ab134d0fee31387510dca269c33693c687e325cc1f8866528c50fde3a5879d0f320cdc3678bec87e328a431387511492392c523946509de19b450c8f1f13550fa65238a491356229428d43c18e9630f21d4cab910350cb688882510e320cac19680050cb22eb482986ed254a0d8c1fd4377a59630ac4d242dd890e30ac97783f0859729ac512899b056f423c4db429f853e4e4c1304285a14e2cca0f4c1e9078107460e781d503a106ae3a184eb035621a2121c00103cb1ebc2758a91110e0a144a18c1680c70a74592831d1bae2a8a00dc01b26ee018c9c48a4080c74e7400dc01b00c628143e38a370f8a1ebc27781e50ca60fda0f2c01b00c628143dd87c50f5e1f1c2778a17146e28f4520804d09ba289c1218ad103c9090e00d8063140a1f1c51b87c50f5e13bc26e92eb009a289c279898d147a270c12180010b42276c872826d0fb636da121c01b00c628143dd87c7146e1f143d784ef148213740268a27142e28f40f2c5c51351018e6b481e513860f8427980290486018c1568d592a49018e279898d1352006c031804d0f5628f42758a37049f128c414424380c601342758a3703ca270c279898d07c200a400d87ab147a121c1a485d50ca63da44d4801f0512242c55088110f1e3f9c26e809d163a4392072c66d055a061c127802901ca351c8b68243239652ec2fc81df07521aca0f2c01b00c601343d18d8080c713cc275806314821de41a4801b0fa2079407e887884e7175427784a320e21d3c07e8e7f0316076c0ea827306624a7a139c5d50cca42145c38d8c83cb018c4c68a4110f20d240318779146e059c0f289a90512290413989db0b221092139ca3b13521ccc14b821509ba400c6b58a27013a007c31d83bd01aa2e5c406424f830e19b415681cf03a6078c7b48fcd185a52d20f2c4ef142e19b40318a410ef213cc4c681e50542337c26e84eb1386289c51b8e3905ba398418889f11bc23db451d41e589de13cc014806314821cbc4e180a92a49018e9c484dd000616fc0f28a3b0ca617543bc801b0f7238e451389c300060d24031824f056e0b2c5af8a87032e09cc23980dd1dd9) (ReplayFast.packedGroup 6 0x52dc95744c98a02279ca9385010992279c27392ae899313cc4c184c90b5213cc6d384dd09de278c43e89d913ae327c8c1450d805627a2280c4dd0b5221f4024c4dd13b2000c4f184ef009113264ec85a910fa27540b385b1112a2e34277918289831d0c7f689d28127277c001809289631b244b6915b0336052c88844af876642521e7c3cf2201122e24589fa894f2464555448ba1364262241c6c90ca239b223fcd370d922c4c9738471229111ee83c8c7088b726ac4ee89c515fe29120e4c06d0599014624684910f924eec8678b01029205dc02881c888b348048b64457941613cc4c9845909d6291c0158a3b14be14bc22b44598e861e8c7f689f688af297c2758a4702ce115c2d884dd033d115e52d8893116616fc348844f806a1a2a218c55d0b6107d6088816c809707d4025882c884b1c840c58dfd05d9102e81c84c287e348642a840898bb2022449943c7808643621d7c74b0753217c610859b18290dae1168a2a82cb05940174137a1f2166a053c137014d0d6e923877c865b15dc1f183af219d0b4e5238a49135618d42df869107d106463e28e8882d7305c3d7829d08922094592847512f104ee636923d1181018e3a3912f05d6018a024c9d711f62782023c3a902d5006600c84eb149900661e3804714be006452b84ef144618b40248a6d0ace479a023c01914ae011c4da81910c8e04ea023c04709e600646d38d3f12ee0b4a0c8c047003206444f38da5236d0b4e27584f300921374169419189e6266413b84ef09ba288c5a28a32808f1374275804914da28cc02384f31332006419689b50cc20d6c58b82b309de00a40c889e7014600048db8363842e0b940c791870b7e1a6c00d4191856619841b5819086b713cc02487d120160b4a196c049146629b43998ba314ca0064526804914da13bc5118db714ca295c3208a4d11de34741ad40478032011c00c832d09d65192196c3e114be01242d484dd06590b9e1ae872482d305a42da4283823a39bc1d580a59cc6066a00cc4eb09ba13bc0248a6d236a006452f8b79167d006600c80a509e6012426e82d30baa3dfc0004019814a13cc96884dd146613bc5118a4d009246d4536801b0032320c2d8836314bd0066024801b014a13cc96884dd05a6266451984ef14460a0c5088a6d05ce337c3ab8297042a00644da90030512007c04e8f0685cf012400d80a509e64b4426e82d3133228cc2778a23149a0a0c5088a6d139e09fc4fe821b05ce175425183632b824bcc4da8e6f14ca007c25f83ab1e0e09cc04e86af00a60202173c04914da13745198a4d09de46d452f908725390ad631d8ddc844f398c82240a589ba13bc02480a514be13ac141832d1d66369c3e289e7136a1d0415a8caa814b13ac1f889b5014a279c32982e7003613745198a4d08162b542798fcb044d102e26e8a3309de288c52683f1136a02944f3804905ce006c5368a650c9a13cc4cc8f8d014621ec34d88610d6e3c248a643f1814a279c32982e7003613745198b51149a13cc5688999139e3e3413694b286c722544488b8d15de37349118ed8814b1754329804905ce006c26e8a3314da0a745708eb30f8e02947298b5f032e1adc8968262814b13cc2778a23136a293432992bd0baa012453684dd14662664532864d1b6e456447680a52b750b9e275836314be175414184f309de00a424f83f1056607fc4fe91870e9a2c145ad902b05cd0fc61b18a5f09d6127c1f883c100010fc62ea82831cde27f41d58ada86c713ac27984dd09de01241968eb31b4e0fc2196c52514c90a0e26e84ef0092199432991a8849b5074801404989de0122113d21b13310126873804882b70f44598404982b6089ca7a8049236d089e141822702b61eac126840b065a2c4c72293e106c637aa205c22702b61eac52f87412b4e0ad41f8cd0f13cd09364da828309d6288c1138a3300564c240ad83f114be4a7431d887b154e13cc12694ad1d3a045a1f8c4eb0d9209440a58116850713ac5118227146600ac984815b0c4e1964648422782b61eac11386cf0da200142cd90e70f3a0cdc0004227a1ce056c3d593a282b71374279822714ae056c5328a230c7e13ac015840a82b7056c52f8a65144613cc1138a570c7e13ac5268999257a00ac00d8283142216fc8e086e9068322fc46388b319ba0894803428394ca16fc52b89991fb226d400f84eb149a00ac00d852d0a6218fc01a9007116a358482686d30daa13740028a33026611ec017415b94ca13cc1138a570b7e056c45b824f806a401a0adca5f09d6293451184f313324af4015801b10f6225c7ae87af1fb24de436986d527c213749848a330b5e3e340ad89e7053a3404400837c844f13ac5268a23133201244da8a650056006c1138a5f0c2e0f1a113c049136a288c532864d09d64af411389cf0ca61754526802b003613745198e6f073213cc4cc801f05063a0c42e8865171620ac7c6884113ce363c50842278ca601244da8a2309d629343b080fd14222994279824f133101261a0866d09d6137421280490baa089cadd8a6501420fc2024c02b0036137451984eb2612293451184f313320d0494e8a5f171a2de444a844f2a3248744f38049139d109601584dd146613ac9848a2309e60d041d58425253a21fc5c68d57112a113ca8c921d0861109626e84f30baa1092218d27b0622))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29048ba8a3887733c5c1d985fb04723a5a190c3b906422812185c4e9078a139c18588d489cf285c00d8a3f0c921cda185c3b9003628fc50284e9142e0f1432484e703e6209c0d8801f061514360be89c289cf13a450b801b147e0f1432482531472139c4ed89a902fa270c66f865714761cdc46a8aa710861364513450b8baa1406251889889cf13a450b801b147e0f1432483b9140a0c5413a88d10e6d0f161e28a3c89c3090411e818725a9132651c81871351022e04580910585101610d8ef7080a0b5a1e2c3c50983006c51f84b18e4e29021dcc01b147e0ee4240c72b1385055e37c86fb0f921a94588893d0aa605dc1bf85d303da055c23a8004835f082c0d7446b8926199c386442b8f8224f46d6837b02ee2bf2207c31f1be90cae3e4848d0922001486787cb0656080c2e343a5874a276a1e5c20b054a0dea1e4c05305990cb6370801b147e0cb431e43b982460ee2196c01b147e192c32489a9142e0a9419643b994820ee41298a38878b3fbc4f843b98f8207344f843a598b627c21c7c0e113510cfe1e28b2e828f0a4410a8f9906f204940a38ef88643006c51f828d061713b44c642dd8cde061c22c8c4d0749095e2c587d484a7006c3948a3e83cf1d1c3d3926500f21e7436a858a83573cbc261417d80361cac51f412380361c9c51f403380660ec41f186550baa13bc2358b6d02463f0401e81ab1e4605f20d5c655076200cc0918bcb0792095c0db8d0682fb365c90141418baa4cb2091c6550baa2db401984ef07620f8c34f9202806706ac0be86550baa128c26d84e909de13c41d88e6f178e2db43578099098600cc11e82c10962048c0a0869f071e1c94040874f01860c8425541ab8caa17545b6817d0d5e128c1d881e703561b241858e6f176e0f2c0028099079212120f3c2151cdd06ae32a85d516da05f4357869f09460ec40d587251cde02640a084c30e9e048c2558253066238644b6417d8caa175425184f1004e0ec42358b6d04ae142c0f3817c84af128c27483b10caa17545b68e330cf6118ca4941e78caa0ec4251846b0baa2db47e094e70986552433d8090835719542ea8b41076211ac32a8bcb0baa2db40cb818b094635142788027035602640488d67008906ae6248fd282c3096c4b440a78946258425f857a802b01244f2801509e213a426d8093119a241c4c1804913ca1cac4dc915713c601244f2872b13721ca44ef83b103ce3e9c8628736812721f401589db009227945c58819006a1ca43958ac10a06277c4dc87430a560ec40f38b23094613842618775107e4d7c3754015802a024c02489e50e5626e49468906812701244f289e3120e275c00a84d913b213b485a8b210a9a1a3416c804913ca024c8a58cca81271e9c3a1804913ca19244c1802b13b62754862902711aa233446c8d1d154e2e2c3f08c6b0ae2278404986e91d9a11e423e802f021205842e183550ba60c4484f858a81271e9c35b8092802b275c01589db009227944ee80a7130606ac4f18649090e095c4ea90c502ce1cdc46b8cdd002a2df4298852d0abe236a12bc04913ca1ca40f389de8357012405384fd13ca241c3a187a50752274a053c4df018e21f401589d913ba275c4ed804913ca06ac46688d7171633744868fbd26220edc1dc80a713c61b245db8cca814f029c5be41e78092279439381e68357275c02489e50e52277c0d5899f1a2a1c9c53e81e784fa279a0d5c04913ca1ca44ef8d2501fb1cac4dc4093a4ca274a024c4c909d6024c4f08049133e13744ec887d081d024e26e84eb01261b8419f80fd0126277443e86e10b7e00ac4ed8049133e13bc4eb864d0356279c297927715c506ae277875103560b7207ec0930dc203f44f381e70ca60cfc60584ef05b9079e07e89e703ce024c370804909e613bc16e825681fb024c4f489dd13b201244cf84ef0b8a275a049c0fd00b201244f180030cb2279c05f80930baa13bc82240938126278a07ec4ef090203f44eb84c113721cbc16ec9b913c601244cf89d70c9a13cc4c1801f13ce13ac3dd89dd0b7e1cc44ef86530baa39bc1cc84bb07660b7449e842a8983120407e89e30092267c27589dd09ba276426089e71816194c8b081ab22b227a2260c0fd13c6120426e89d909d621f44ee848709e6260c024899f0c9a007c95786530baa1d8460c89e9076e0fbc42e88611d5a225c579448189d603f419fc5bf13c613bc4ea84f3130627740b38049133e275c24084871216231c44b8ad90b6a127443e40fd800638644f392af0cb2012407e85d509de395c26e88628093012419f84c1099313bc4eb44c189d6137443e84f3130627744ec8487009213244f3957f13aa059c2da889115de139c27980490992279cabf850109ba13ac43e898313ba121c4ea81670b6a224457786e1011e276c2df84c1126d14064ef863f09d6137443e84f31306277424380490992279cabf89d502ce16d444b8d1d0dc216fc8b08c2a89cf1e8c6db89e889934abc02480a92a4d0876815821d16b50cfe4f180031a7e54a20f3c12d13a5012619f89e10b5213240f38da709ba13bc4f1887d13b2275c273804913cd139e29791a70a1a006a0f3c4ef09e6260c26e89d90b5221f44ea816713c2275c273800313c6121c0f344e789ba27644f089d709e600a426489e70a5e006c01589e9234e278c3399529055a) (ReplayFast.packedGroup 6 0x36426e874109d600ac10d874d01fe317424f8725063a023c3e88f4701f204042eb80b500f1042e7b68a50816b00649e380b51f7503b612d806d03a229fa06cc66d0ce6198433e40c98542018c10d874d04be0b5c26e84f300d902860a681211a21018e03183330e96086c05080c91d6a12b45b3847506420bcc7d7813881930284031833302d613ac10d82ed1a2204bc0648b1d029a4512064c12f061d0286031874b0666086c99680a109ba128c8a292b700da0e2c06c40a180c61d2c10d932d09460ccc2758b1d04be0a8c79784dd09861cf41c58c8d0f36353488b4063814200643a3821b265a018c2ec80c9025a042c076801b000616fc02693a109ba4d1c279869b013a04740418ed911da20c4275957109de24d4096810b00062ef49d08fa10e8e15f43468c58823b1d1c10d932d0946130c04084ef0a320d7439e8775058a097a085c4f312ed03b60508019000604b406485bf09ba4d1c27595710a56013400d85611db223c43ff85030a0a337434d85b10b5a042c0768423102d018e06480a1003213743a3821b265a04b400185db00c601e417a9412819313bc05080190006086c25185bf0e8e4cb42eb85d51fda4e8409684eb009a137471c91ed01924c94279866d11da23c46b88b43106232a466e8775224e429c46f83b317ee1824205859104fe18cc4c440c9814200643a3821b265a1754001947b0b7e4e84275804d1c724c9447688ef19523474115947b1752468a050c0c9053a056408e819109d62c9404e80a109de1d4400d804d09ba1a6c0cf8a29145a28bc48b8da114290326064815989d6013408e801b28c6158400d804d01ca23ac363877c81cb213c29780cb806a140a064c75109d6013408e801b019213bc3e8951928f6032c0728a5b21ee2872072c4dd009a006ca3d80cb0ac24c944768ca9186e23bc68e8c77224e413c2c840cb9492281c52389ab0d22032c26e8a28819313ac026811d003613bc0648a19148e13740728a291f2a34c2064c04d0036158408e80c91a3213740ac40c989ba013400d85610a5e13cc275811d0436058414b9003013a032411e82ef12ae1c640fc8781062206020fcc8ed11e22e3466e890d2039058608e804d003615840acc72f13920d6c56b8cf080f71d4439780d11a42228403d411d89d61d4400d804d0436056401986530baa13cc25195c106a607e46d284dd01ca047473783ab04e61a343578f2300a6358c0b880810a5e02740b082cd05b21d6447088e5171a33747bd901c83f31d44026801b0fa20284a3584dd03f10d4e10d80330ca61754ae0804d053a1bb459284cb09ba027434d8a29145e269c50a891521ed056684484b309d61d440268da509de316c3e884f309ba056407280a106a6027458e83110f0a23bc68e872d16dd0d4e00d8eb90d3628a45018a2b134e28548358a2e83f335d41a9872f03f10d4e29986910e5e0d4a2bbd26704c915c63978018895b1e8c22444a182be0c5c1aa407989424cb41c584ad0985018e047807900c61eec10d87470ed6155c2bb406380f2023c10d874700c615c45b3855705e615de99685db05aa019c0044571811e13ac03c8e3900061ccc29d8063264a15dc279801b0b7e086c09687470ede14643468d9109de16642b8857a80f31d1c00187a300f11666399853b000613ac27f8e01271d16468d08fac8afb000c3a8812d1a76000c096859109ba15f22c8c0030b7e13acabe812d11da15ec65484dd09e61ccc29d897718721cc48f6457d8b7e1ccc29d8ed9268d15c64bb85711d2d15ee4778d1d1ebd15de313874105422eea2b8d06d0bb64cb22b3c5a911ee159c29d85610036023c3a3855b0a2e2c3c252877515d2148a2b3c32d0f46283a2acc00113f5154e9af84c08a77013453541e1840e0782260c4c312c20ecc2f993a889131f5c244430b843622642ec8d4d24ce362c1324253852a08547428a8d2101006e00d84c0849b4d7c2f593128037006c4f8417d8e3e16041d987c2824717549009393052a093200dc17d1386094c51c801b0616048c17885648a3b057c0b2451b812e48ba264c5d70fb112c63d2909c89030c7410d8db0874b1d0c3d48fe315a5048e00d8a3f024612021c7c7bf05d61d1c191890f0f36445c6e48e870df6370215dc74715f20bac3d48323009e15542ab82ba865b1d0c3d4914284f31d2c29241cd85ca085c120823d054a0632091c123071e0cb428e8a3c8247006c51f86b5039a276c13c8a430246290427a901f0f522f0c9284279803628fc25883a5061628dc0e689db144e0bec13c88cd15de36dca468a3d021a28ea13cc2150992473c4c641cd93e2048c520801b147e0c2c1d28a27146e073428d8d990f5228f44d48a431b6e09e443645258f6614942cd86d11fb514963d98fe510690e961d2851d898227c428dc74715f10e9651e83a5065a0e3a1d2ca3d074a088c260851b0982290c3d4851c8a37146c4668aef1aa20c4473b451d803628fc394839f1471146e00d8a3f0e6e09ec26f898c8a2b09e45738cfc871f28ec00d838f147d144e10a829101ea2c1c1bc80bb02490e3e1c7863114790e3e00d8a3f147618ac31c838f147114361ea92fc8993006c51f81230e6e1cac5208729051e270c26484f4878b0a4410a825c8643054417b430b8a1a0c8418583c51485139e2518920878b006c51f87270e52)) (q (ReplayFast.packedGroup 6 0x40ea054c0e30249026e26e80130e961ebc1918f6680f701ec00180190e5a02a203dc4eb00f602a42ee80ed032a16fc05f84dd021618a404d8a2909de285461588bd0152177405f80ed032a042c31485bf152d026e054809b015217740969571025a02a42ee80ed032a042c03d85bf017e530c08b811d09f6083a08ec4ef1311045e2df86290bba065400d806300922bdc7c6410b89ba004c03180490e6628bc52492d709e6241418380190a7604b488e831126b901ee05485dd00f503b605485dd09d603b403dd1c1025a01ea076c01301520dd42df80bf00c6137402483e901da28bc15792d72346180c051802b00363dac45640ed817e02a42ee94ab0a6a02a405f94ab0bba04b470240bf802613ac05480bf14b61a3c2778a1d0c7e004c52384dd07f6296c2df8a2d00c6287461588c1171a13cc8c140bf802602a4001836681530d2426e801300c61ccc05f853b005613ac0548a51145a291c22b800309e62efc00c40a98e6602fc29d84eb0056006c1a484dd0152000c27787ab003207040768a2b148a286c07fc0e510ee40d2076c0a90006006426e83490e6602fc29d84eb09de004c031804909e600a407682c9070503b627987ab0cca1d0499484dd09d60fdc277874b00c6045c15c9117042e0c82054c733017e14ec275802b003613740768019033e02a45148a2f01ca22fc6c184ef142902a639980bf0a7600ac27580ed003203fc2df801300c602a427984ef005254946ba8349258618cc1de8c0081531ccc05f853b0056006c1a484eb01da006426e801305a613cc27780a881ff13742df8a2b0966291452994c3043103b6275874b00560d2426e801300c60124096911d0f460c447f6935d145613bc2798a1b02fe264205fc4dd002602fc275806300920c5400c800323f223b46578f39025a000c3bc80d989ba004c27791ec817f018c0248315069203644768caf017e3ce4031834909ba13ac07640bf89de0d24031804901b223b405f84b309e6004c01495252576534a05fc349017e0362076c9c509e6186206cc01300c6137498c84eb033d02fe0318049062a1de400984dd11da32bc05f894d145a50f417040bf80c6012418a801305c21b0c9cb409b8e5a006203dc73128a901e62df8019009a02e4a32401380f201ec009868d017e194c03180331ca20eac26e809a817f02fc009868d00f612cc00c84eb0006023c3a387750ee216fc00d852b0f4655c402680d18ac21df4064c8eb0187213c06540bf802602fc25980190e8e1a3485385550ede01ec6f884dd09e6034205fc0130d1a01ec03c85d50ca639f42fb409b8baa089a009c0130ca600cc2ea807b00f2018c26e8282802701ec65d84eb00f601e403185bf09ba026c04780c329f213bcab89347017e23045c684f300261cc411640c38136023c26e85bf09d601ec03c804d1c721df44778d1d09de02fe5de820f2b2230acab8409ba36e01ee275812d0032018c27982170092026c0f282e505520134376818f0b7e461c00d80b9131e01ec3be84dd1c7101ee00c807b11d902e62b080e51cb5026e096801900c601e427982170092026c02680bf0b7e13bc06480b90036127c07f918709ba2cac2ec80c3242503265248a0713562a3c3488315163502e6096809b0032018c05f804d0ac24cbc05ac0e511d5026e03c84f3025a0064015801b016a026c06484dd015314bc2df80630092067c05c89050d2224140728877117e02a4639837681731edc50080b91419032604d812d016a16fc015801b0032018c03c84f3009200cc27184b3033e039443b88bf06d602a40648a031f1a261a064cd93120902a64bf8f8d134d026e09680b50b7e006403180791492281c4d581f309de13cc4c78a4900922a3c68488c100f72e3426e819f18ea28a203cc0630e6613cc03c812d015213bc69f801909ba13ac04d819f00f614ec0f294b928ca006c072852f120a224c064407b80f202a404d801b025a006427584dd033e34fc2df866118ae0ab4279806300921de43be87d111d60394514898f01460d8a03cc66109e601ec275957f0566369c7ec84dd09de013401484a301b217548a3897500f21d348c3821d16c101e600c85bf003635dc03180790091036603d957f2112006203dc4dd00f503262d685b1090e29ea03dc4eb09e6018c024807b0706006203dc4f300c6227c0248003011e13742df80c90f4601ec02640d180c6012444f87a3009a000c2df808f00f701ec68240c98e8e13cc03186611fda37b205ac74b0cb21b2412887ab26523fdc9a691151c8a1c5423881bb0c4501ee4768caf1ea6092caa78a0280f31a6c051947680c702d414b8063011e006484480630056023c00c84eb04361d3424f87250baa01e427780b5052e137403d40b589de1374031821b0e9a127c39284eb00f202d42ea85d7233e4ac4064874101a212ec43540d180c6086c3a6849f0e4a175c0808079011e00ac26185410a8a41049c28aeb0fa21abc6b99361084903262ea802b011e13ac31385e301a102d6031808f003201e43a6849f016a2e4484440b580f2018c10d874d093e1c9407f919f0bb613cc667407980c6023c00c802b009a03fc3a6821b09de0a8462e80c906220c7406c84f309ba1d0401484eb04921f4407690d12392224403c852b2082407410381d30e5a06140858a1a80f3032427782a100c6) (ReplayFast.packedGroup 6 0x12562ec83d31831045635c81148917017461a44858f4a129a241c7671a5d11fe31d8f1e88cf4c8c0b04457a1ea058221fc13722a11096334889a8847160426044058e8611fa1fec28f17810f7602e83dc853f041414f43fb820a1212033ce5f00cd0fde2208e92852f0bc414b43e98162459a091d1cb02450e3e7f7838e87831e9424141e79fde079a1d4c5d5217d096633182588717086c77b438385223be21bbc5d50c3d0dd63e084e486e71ea489f436b8cae394a1b3c74b09610b7615582dc86c71b244b6433d87c20cf21adc7a7242d0d4e3d28fea8647175465b43218b2a067a109c21302c10c3e9e88558860b4e2c0ac42f7a50203fa179d2430a750bb6540812e85971cac16542d38a42006a165c9bd051a260416584f1137d0b2e49f89c100d226f414689811c7e07f48c687350596274455e895d279d0b2e71f81fd1b1225143be89c911da2a1c5c68d22859314a400d40ad8cba065c973915d16be0e4439080ac858f05fc0cf811d1f0e0562161c721033217642bb42c18e221c34101816a81430264050400180023ac2045c00101150afe000848a857b000427041fd800207f2077c00101dd0ae600082c68567000432242ad8002145a154c001127104a600081288547000470f42a180024afa14ec00105950a5e0008564850700045374273800223e2135c0012275096e00093ae84af0004385425180024dd2125c00114ed092600092f6846b00048e9422f80024732116c001237d08ae00092cc844f00048f5421d8002331a10cc00122c5083e000919c80c3000403041bf800206fa0fcc0011df507960008eaa83a300045dc41cb80020b020e0c001058506ee00087cc835b00044d9419f8002292a0cec001141d065600087d28323000415e418f80020afa0c0c00113c905fe0008a6282d700043e74161800229a20acc0011441053600084fc82730004518412f80022732096c001132d04960008680823b000452e410b800219e207fc00114a903c6000868281db000433f40e3800229d206cc9cf0a5e2712050c4c309b63d32047c001218e27946628a0e80570004015801b0a2e29a471b8502811300044fd807f8002474c688800100fe077c06c86b3088e54e410d83330142097c04491eb046a3a5a03fc00101b2086c199874b05ae0484050825f011200ac0718afb011e0ff434080090e4e47ac085807f00ea0ec40e584c2811f086c199825f04ca1d2c309819914e20dcc04740e38002086c19980a104be038c06c821b06661d2c16b80a104ca03b407880ff07fa25947ff90dd0b82167a07fc21b066602843a5825f0baa042c2fb40f180ba067436985d52b2e4372076c21b06661d2c16b826501e203b402e845d033903c610d874b07fa2fc455240ed8002086c199825f04ca1d2c4b28fff21ba0dcc2c340d984360ccc3a582d70142099406c80f101da00043a583a90112028406c81210d5e0f3410d833304be0994015805d00b207ac0f18199001212a420f810b01fe1c1c97f81171e2e112c39381ac822f000490140ff8e2203fc2fe410b84664d9207fc43f1c621252078c3cd04360ccc13280ed03d6052c86e40ed8e9606743648bb70ca24374238947d20b50366000821b0666038c12f40898666086c3a582d704360ccc050825f01da29c486e80890e9600ac06c82cf02420dcc004807f00ea17040008a69043607bc4da833304ca066452f86390ab6052c0008a4d1422086c199825f14d21d2c26f889913320b0c48e824d1845036610d83330142097c0768a7121ba02243a580050b1611c423382cf02420dcc0478bb70d5e0362050c33304361d2c05040ed81120ccc10d874b01da028616b802b014103b600083330436099412f896503d61b4c0ce80e38526480a044c3330e9600ac02d84050e960224a3e90dc81130ccc3a58d4d04360ccc132874b0bae0bdc07880890c36184c1d585f5059e077c022843d07b1022602d821b0666099402c86db0112067206cc00104be09940ce8fdf15f606ec38887d4811f000461782570f4102260008a690002480c68c919680f700048e88a0e80f31caca0889bc80c74e0429d404d800231d45184003860a1dda000c0030001001e0038a1e809300ac00d40199f522822009c7210111000e00180d90031000e00984eb09ba000c047957d29f21c242df801b0a56013471c831101921e1a009c0e309d6018c024807900f613740098a0314161cbc50389a3003209ac0018a0d295e08bc553831111de44746db804c81c701e42b884ef09e613ac03d84dd0026000c07182b30f7655f46978df081c7280c4b98a0b141a23ec50040d98e5e01e627580790026018c26e80d91b4e038c4e484ef09e6453a071c0030032137400981e520ce2b5431386712685036626e8079000600640cf807b0026018c0248a031416036401584ef009a13cc5008d31130e23b45c6908a81b301ec5038013141613745018079000600640cf801b09de03fc50040bf81ca21da04dc6c3017101e603d84dd002601e450689bd025a006434884b680f316fc26e801300c6012404d804d00f2023c096801b138227148f68ed909f623b44c08b8d1f1901e604d80d91b5602fc0c38079032a006a05fc09b09ba004c05f9465278e13bc2ef40bf813613bc05f849f078102fe26e80130032067c02685bf00c601242798c1b28f6))) (q (q (ReplayFast.packedGroup 6 0x7e60a5851682bf226418582c30bb213040808be682b7156c154851708723b0c15140d984360bc43aa40ad82b617741358559033e036429d868d015a057c295883f057107de6a6800482bf10342b092250ef902b60ad8559033e036429d8561033a177413586970d1e1a34056811d1a6223c44798cdd0fc21e0c3a3819d0a5614c43ba883f0fe61f5c16c812f105a2a2c18b815f09420d5c0fc81f6815b17741358559033e036429d8561033a0fac34b868d015a2d4c3c1419985e2085c81140ad8e8e15840ce852b0a621dd441f87d705b22a2c099831702be38643c280ad1099056e0cf80d90a76158434b868502b60664284819f0ac2213c79b41998d0a14ec362819f0ac2067418b8b9f0fd614c4283884f11261e0a0adc5dd04d6156407587470d1a04dc41f8aeb16cd04de398812e815b04bc133824b03f202b40d640d98bba0fac13587430f4a0afc5a5408d85e21562016cfbd0aba29444c88693077e00b2005c77525b6060c5b34007803a085400387190e361d0c0058165221e10fc07a8789011a47042598d33004902360b2910f026e1a345aa808d1a4e0d8c328802f22220664a718e6b23c102365aa816501ea443c06c80210049002e003874b0e861c6c38c801d0016495c046402f8da600bc5db4153955e26c43278a1e81b31c9c012408d8d1a058413580210d922edc3288be50bea538c1c2802f07ae001494a8045011a0fea017c47108ca44440a9400b800e1d0c346801d0652452419c878b0f2a0cec017816104d6008419190ab001500be8a4800706761e543c5833906521d2c3a1868d003a00bc19190ab00164bb43a18fd480172edc328815a800f1a3400e80d905c60ca48a483390666002c00389f882cb4524369813707aa4bf49714007803a0364171832922921b4c7cf868d0672002c22680490d1e0e8412c91070162001c04e8a09148a05942868a2a82cb121c2ae890d171a22540b243a18d1e007406c82e307860ca48a486d31f3e0c441e08a09135a291414590e113220e8416c8c5082cb16d40af816487871a3419491490672002c1e1817e801710143d28485001608321e1c68f097203fa171c0d907820f0c1f382e307d705fc34780fe87cf1e9c75d42e381b21a3400e83c115ba08541b3910f07860acc02484a3226e176400983771656099c39b88cd11ae2e2c4098cdd07ce455455682b30e6e23643f088cd1716233c42784a30aba243404e808101d61d4434786930a0a1c0429882e287cf28bc5248a53141a0abc4ca8fbd0d2e059c0b187f10b6a1144403848907ce3ff21e1c7a516250f0625c801c82a70c8c32894e302a50eee39380208027176410a82952726434400940d980fe03642ea802e86cf04dc22e87a1199a2fc400240d98c1a0072017c4b313f90096233899880431a440bf401d822e00744e280210776271a010c729025d007600e8021137e00cc15c40218a6a04bc2d482cb137a007402480210d1a00d408b82b90d3e272c324916b0e6e267446788cd11ae22cc54d8cdd0d161adc35e80b1004a26e42ad824706220862010c01d0042272c017855b1a6e045a017c021139600bc02480d90187030c44940d98042272c01785ad08f2045c00e802113960f0415c402f8b5201242958c4701b1008609785350b520b2c4de801d0bfe012432484870e6e235446b8b391a3a218466e802f1ce62df463d815f02ce0d9c34781650fae00c435e87e710aa3e740108dce86cf2e0435e86ee805f04bc324873711ae337446a88611a3a121c2b1855f0aba0d9c8b584530fca1fec42c802f1e7600841e1402f8a5a00ba1b3c55f0ac604bc324873711ae337424383ef02cb1a4c0b2401d857200744dd41e1830a078200ec01d06ce045a00ec117003a27141ddc7a7248900760978535137a272c17689c9009216a4165801d137e1cdc46a88d71a3a218466e8acf090e3cac37483eb077600942b187fb0fd20fbc28e81671dd64ed21f7c5b720d200ba1f5c4871e560fbc1f58eeb1f4a2df42db84318ac6157c017c531005d009624385b51ce6147200ec53d003a0124176812f0a6a26f42d482cb0a721cdc01288d71302204c66e816701ae020c26d89c1086214ac01e453d80920bb40978535137a0ec42d482cb0e6e14e433784db11ae33744668b8b0b5227040348fbd076e101c278847917f6260229cc2ed025e14d44de89cb0b520b2c39b88d90fc2235c66e8049133a07cc26d806909e226040b3892f123a058c216852f05c50e0614c820b17ba46241c04535822e09f415c42718f2e060413881ac802717540094533896e2f6a294c08f27d5120e2a684828a4f010c3b644238946108a202c7a508090f7636983dc8a47128c4b043e98e760fa2091c5d702450e3e13c838e83cf0ccc0f344ff89fe169a290c4ff0e9d002627f8008883b13fc20e441b89fe106a20fc4ff083d041e27f81068a3f13fc2ce401b8a4e006a28cc51f0035145e291801a8203040400d40f781ee006a20bc417003514462a0801a8a1f151400d44fd8a92006a079c0f3003513ee287801a81f303e400d44f38a22006a277c5430035105620a801a89d7151c00d44e58b26006a271c583003513862bf801a89bb14f400d44cb8a72006a260c58f00351296252801a893f127c00d44b78e8a006a258c74d003512b63198691094f1ae4184c4870611) (ReplayFast.packedGroup 6 0x67424e8035022e137c09681670ab201fc3a583af04a6085c9c681f70122093426d824305463c5c220843b04aa156c3d08f57058a379c23b42558a063b742d8425384aa11c2121c23d0482061c0e541f78e961b44367878f03ed050615f8be8800f02b407f85d5006214ec34680070282194473f83630d9217d45db825308ca090a129c15d0e2206cc0c54141815a03fc018853b004205841298141043615620b2c16506cd094e018853b0042058405680ff0d1a094c2ac86570baa1d0c2fa807704b62d9c3ba425b8766429a129c007006214ec01081610e8602b407f85d50d1a15640178775043301cc85342078932107c854402f98be09f402485570aaa1dac251902d07ba0eac7ab841b059a33d400481510431001e05680ff006214ec3468223000e00bc10382170ab100be19185d50ca20d8c36485f522b6066c5db802f2b2a1c44121c3f31cd5081e018853b015a03fc010816102831d0c0a042018622202c2ac40bb983255bc05d838283c3065c488415b894a1de40ad81950cd2081c194820104a6090c27e84eb0ed6078402242438962389400d90a7048610dc5ad871103da0b5a129c4fb020238942eb94fb214d081e33484b1040e03e408085d7048617d421284450a31081e3348517059213f4275824308320a6c0228463040e2f5a113c25b05ad056e25888f70ee213ac85340318062156208dc159014b13c4096409b8e421c7c38c812304d20f02018c0a502c2008401880ad01fe1de4346809b0baa00cc4558651215a034408d8ba1081e39ac0ad8227253e2e1a113cc19253e3864160910c82b717541e48424823703ec6cc847081f700cc455865101a203ec32885d50bea00cc08d92410baa306208dc05d0d9641ea07dd0ad0ca2175418e82cd01f6014c70c95c3008a2edc232815c813702940b08021006202b407f819f0d1a047404d849f0962046c09c948d11da32bc11393171b320f0c09681ad285a085c1e08180823704740b0815b035a046c0f2c4db02b1056e0708226823712c431d8bf7154e23bc6ae83112672045a04dc11d02c2026c0cf40d18bae0eac2fa40a5806202b407f868d0ab20bac62f8e250f7e14ac2778ba301a2067a03bc5d50cae5412018c077006204740cf81e511da32a409684f102b2137ca648138806300c40b080ad01fe1de434685d50ab2317c3a381951156194485385f51c4a12d48154085806617546928097095e10cc84a852309be094c2f880a51cb101de0188161015a03fc03b8143025d01de03b819d033e059c063803102c21de405680ff0d1a088c1a885590e8e0fe416d88d30622095c0ad821b11e610841ef808512aa046a210c7470842336a16dc03102c2156405680ff06a206740cf816708520b6a1fcc559015a03fc018816106a205fc111819d033e059c063868d108a212c5778cdd02b60fe483482da82b71de40cf831104ae101c08e8b1509de056c21f43f98e8e09fc0b38e6127a604e408e849d0baa194465a43518ef21b8419dc19518be156203bc03102c21de4346852b00ee0b7e107855880ef0674056803105be04bc21a816101fe1a3437082db07be0674097827f0a56067c0b380c7021214c424f84b70eea156485383b31156130c08e8ec320da01dc9c193d285bf058407f8143852e1562018c753004202b407f868d006204b40a1822683cb0794698414389e205643bc875102d6067c692833b035a0474000863b179a035e26f813880631de43a8816b0d321a44010819d015a03fc0cf868d02ce089c111833b023a000409a80d705b20b7c2ac803110e60d440a181ad07df19a4229435182b20d448c288910e32175c5ba8aef162a04020a1c6990fde201400f863b1ffa20444068aa715de050a09ac0c7033a023c1448d190359035e3bc875102d60cec08e819d033e059c9e98257026a156468c808301324d7c0d68ee7230a189c0ac801f179a035c09c880d093a22645778b1509610cee019832307dd04d60ce819f02ce031c3bc875102d6095c2ac81350b62224c448884f15de032c698849f0962351408e41358ef2095c68c85590436067c156856119de136c25883f9026a0a8c2eb935706760202238c72f025d11760ac803302390fbe73f88ab0ca20fba217c49f11310b6e16d83de88531a34210842f086a10a434c81610e8e429c3ba84ef0ac216cc76e850288a7061c5c4824d0bf90ce627e833888a30404040444d893a01fc832892121ba136c88d847317dd10fe8538e24881b12bc12944078baa1d1c2804405a5f252321fcc3b3246a17c41f7c1891a350f9e252839c87bf00c445c869c87af12dc12c43c38a22143c022818924fd09a61488d191c5a12ec18d84411156128c1348d411a32009c14885d726be178c66a9283029a101c23983de84d3351413483f887830a44716831b0766130c9af9185026a05321dfc49f1d86130c1d581008743102428c43578e361c641d986a317a90cee08084f30b490ce6275804486671efc9d2432989ca13040024317896e1dc43b784eb12790c2e38e876e85c71efc9cf40ad8bba0fac13580ad15f2092e3a38558815b1774135868d015a092c2ac42c389be135c9a98ec284b3146494c801a849713bc41f813682bf047400089632919056e277849f096e092c26d815f023a056c698424b8436067c09c948d023a22642ec810105ad)) (q (ReplayFast.packedGroup 6 0xae101853b000e0474000802b099613641044249852a5362104c15902723e5476c4203800e04cc246805d01e602b434680490f620d4c2c586cf04d636fc389870d08d61944334894b0086075426c84c907b6107423b4133800e16e409941f78bb20f4c254839683df00c400341af92e215620d0c5d5034104ce05680070d1a132c2a68d3d04d6136409941a18ca22e1a099c4e9026604e40ac8161034214ec2b7877d11da2e3482a872f023a04bc0c48e7e83431ec40f741338d6e0684000853b229204ca0d0ca8924822eda099c7b10f3d03ce056800701e609242a6816109b2068410181330a75068600382491a7a0824056854d04d6132c079868d0272080c29d856f03ee06840d7421f89b2377409c41af8f921c5c23485cd035d081e201846f089506862ac8007215a152c0d042038f9207be224855881e7001c056868d01e609ac01c87c90eee15442de85bb07e2082423a81af9f320dfa079c007015a1a340f780f312521c741a987c90b0a0c941018207006e1ddc26881ae840f16f43b2837e81e71f2418b813912521c6407983530ab607dc11585f71f320e0427f8173165107be00382070c4e199c328811d043e1f24346825b049a07ba12dc0ad040e189c3338651023a087c19283c5022d087e0ac80070b16161429d8139043e00146ee84e0843f37742714207815a1a3400387c904560584103821f000a080c38b824d8b7609260d085588457123423a870c843f04743e4858d09c61624956853b02724f5c23581ad056a0562103c7c90baa3dbc6ed817302aa2c1c01d8e9b0bed00ee0cb803a83ef189c3288667023a322c0ac41af89221f2412f826506de0dc40f781af0ba5068634680ad000e0ccc0d0811683df080c0f58712835f12445b48713123240fa0d4c2cd00124ada0d0c31d04361f2414882e520260df411e817326720b342588075801201d20c5c4dd107d04ce01080070f9212cc34686b7000219447b7870f0e1a04cc1048491173e01140848dfa82f309b4096416d871a3b5a08dc7430a4903ce8a5853b0d6e00043288bfc815b001c34680ad01e6046c0b681791156194406891cb01220af478b855882f305b43468007015a03cc08d802b0ab204740ce815907de06b4138863b079a04740c0853b04ae0004554416d800e046c0188116823703cc0c080070d1a00840bf8161216a14ec12b8d5111da32bc2a684d909da04e40968ddf0ab220fc09740f3815a00ac0ac80070d1a03cc0108161216a153449487c1006e1ddc18b82fb0a761c641d985f50c4e136409c8ddd066a195c08e40f38d1a02b40798a89005605640c0800709b213b409c812d023649cc08e8bf9035a038408b411b831613b409684d902721f24455811d17f206bc0d640f3815a00ac003868d076625ac0b0869903160ecc4b583ab02b203cc124811681e713b409684d9027212ec25f83b312d605840c085f10342082c10481ad008a09dc00f810902ee04c43eb881d01e614ec08d8bf9023903ce08485f10302028c1d9896b02c20d242d481791ede04cc079816d1e0d06863e484690e2e17441bf818f881e15620bcc77907661f242f885eb02f2082c9eb8425246207b46e141798bd617c43bc811d07660eac3e481ad0c762fdc457882b03421c3c91881ed06fe0dec0bb81791dce063a0d0c1f1041206a402282670fda03ba0c5d0ad0ab1046e328920a815b001c13583eb00633fbc2ac402b89d2001e34680ad01fe00c429d8049000e00ac010817f02c21d0c13e819d02360564036818109e2067c096818b0a56381c26d81388317067c0b3877509b60b6409c82ad1c0e428443a8531062501b61d8827d0e8601b43378427018a38ec54c85fd0eea13c47618721191e087a036c3b109b613c40248139055a04740d6863504fa06743a186b9033e04b40b38c13076e01b42eb84c907b2128c6a0818b03b610243ba852b04a901b6251810504fa1d0c0458423098607042aa90030ab201b4142408b820a022c981411b800e0474015817f0c661a3405680ff006214ec01081610d2644ac1f0827d033a04740bf86b9033e3e7416381ad03ee046c0f784df02fe067c243811d0c6609f40ce8049025a059c0d08cc9115a33742db84310b6906863a181f1093a09f412683e100920edc2ac81a1030a2d9c3ba84c3214e0bd48368f0d21be081a0d0c4c90456068468f805d040e429a126c187014d07be24e827d033a067c35c8f9d035a1d0c1d584df03de04bc048842283df0f8401483ab03e209f43a18223032215645ad913725fe17ac0e9411b823a05fc35c81f7093a09f40ce819f1f3a06b4243863302360e641d581ef076e303a0fbc139055a40a208dc27d033a067c08e817f0d723e740d683e10e86127408d87210bae07bc90281f683df041493381ef0b36135a0fbc44d0ab1046e24e85fb20ca06145b38775043e130a04dc12900730bac2ac402b83ee02b4018853b000e047407f868d04fa00d408b80e1035a026c8c28159049a01240cf8139005600e481a409b84fa01240cf8719013614940c08139005622146578b8d285a40d408d4253a30a19a410593bf0be9093613c855883ef001c08e80310a76012405680ff033e06740a081610a5e07dc09c82ad033e00d40658885171a40d40ac84f1025a059c12a41f7806214ec024819f015a03fc0a081610a5e) (ReplayFast.packedGroup 6 0x105c10140fd88761072077cfcf07c501a611e84a32042472a01cc0690072156201fc7bf06be49241a3877723ea448201cc069007207f4077820b04ce00fc4958160807f01a4238403982f213c4034803f02f203bc0fe811704b6067c01c80fc84b709a403485a9022e00fc16f811700d205fc0ac826905e6096c01f80ef16ce13bc03b856105ee09cc676425b84d20bcc08b806902b205fc0fe811d04b61f040cf80690d7e18cc003830884b701a408b81fd007201a42ac803f153e045a129c5d5189d08162ad851881fb1f041588777040a1542034c0fd04de00744e88069248e01a407e826f003a2ec412982f701fa09bc07781fd007e01a435b82e31895094e03480ef01fa09bc00e89d104a619a432b8e9e84a701a407e826f003a2ec401f80ef00d21adc0fe820b0e1e1efc08b40698e6a01a2126c0f7038f145c740801a80d3045c077803f02f207f403484ed0f7e2be438c8253057101a60bc84df04b60c1407e826f003a274458f8179018e07f41a489c109da271403484870efa23b447788f1171a347466e85690b6a3b3c7668bfe831f414428b403f807e0ae20bcc0fd038e05e4097417588fa1b04675839a807f03f401f826f003a05d41268bb082eb00fc0e3817509e20c120bac24d01fa00fc13781c70d1a2c7c32484ed138a0994615403f84d604bc01f81fd01de03f413686af04ce04b40c7817504160de4174855884d7045c01f826b031e07f2135c26905e607f45d186a902fe03bc1a48267085609ac0cf42718efa159c2ac403f807e09a629a81fc807f00fc126826902fe0bcc0fe8349174609aa0b4c1390ad205a2135c68d006a045c34586ab116e2d9c2ac88ef0ace3192134c24d007e1a3407e826f163e096c1828649090e2ec43748265806a0d2a12dc4f1038d00fe07e80ef03fa099c01f826f138a045c354825a807f00fc58c8116807f067c0fe824d01de099c020803f0d66096e02e805b12523f5c215424d8d3e045a122c5d5174108fe2708518809715b42b5877b00961bc207ec0fd0301083607c801a815b00cc5308a5b0c9602b439b88cd15de319426d91b0815b00cc14784f1132501b631a8631035900f63958015035a00cc08e84e902fe18d429d802b855a42f200ac033076219bc26d84f1005613a4062803d010601b454c8a830bf21a343548ec3235e02b408e817f025a04e415686b9002a0cb429d8233264900560cf819d06761564599801518ea3c1400740ad841a01b41d8866f150600cc26d84e90159083601984db09e200ac062866f076201b45418a990d521a3427481a30bba08340e382cb048a0cb4395943b139227444e0845b291a08ce4758221806a334a106c4f10056031401e866f076201b45418ec3025e04b413f826d033a060447a830e80db00ac062803d094613a427887190e42175c2a98f2325622c643b7877500da0834097812d04fe09b40ce818106c221ba106c267038e0b2c1b0825e80db00ac38c80c50946154c01984db09d201b4056c72b003a024e17689c913a227044e28d7b0e6d01b638c802b018a00f42eb8f231632128c2a9803309b613c427483b102fe04bc0968139033e0ab4205882f15de2e2c632853b009201b47c680928057045c33784a30762109c541872126be130c1109538800f1a3400380ad00560fac01081610a9a42d429d824b0eea083426c811d174615340bf8139094613a40ac8633170a2a9c47793251db215642ad90a70a32145c20a8100841b153426c80330baa17fc11981ad00c2195cab4820c84671dd40d184a3044f17548a98d451cfa1322106c5d5150e195c92085f4840f12dc28c41d7907e15620b7d30502dd06f63e081ae82df54c412f40f38baa189497e8ec51c2100ae00384d90d1a001c056816f03ae00c401580f3011214ea079c139023a13a40ac855b000234c44768b8d19522e1431380d10ab2041482a84e109620404113402b82de1a3400380ad0056128c0eb8031023a03cc3d8853b0002081c0d685590436156409c84e902b20ef431d81bd0465081e68c811681e705bc3468007015a03cc01584a303ae15641068031023a01fc29d800109d204e40ac83bd0436081c119d21512760c44115c4b1059d083609c8031023a156403f853b000208341de8159092611ac2e992ad09ee442a106c559027206f4103c62702720344101856f171e3b62101c4b10202145a0dec5590c022a9c4778ed90962146428b812102021054a2f84c881b7123402e87bd06161ddc1a98bdb107e3a14180834301b60f1c10680ed040e1c4a06dc48d00ba0a4c12e825f037a48c448c81b901b506f6149848d037a06cc11580dba4d2174c06d836c83df12dc3b741d7800e00c4135416f83de09ac2ea865102de538c08b416f84061a3400380ad01e607bc13585d50ca208240eb802b115601140b780d10f59082670c8f5917ca001424691f10e21080e0f7826b0d1a39fa0ebc68d000e02b407981ef03ae09aa037c6510baa38647ac8bb717ca01bc92083d121d9075e32885d509d222ac06884a31cfe076c8d7804509b2396473183fb032e08340028e19091a1c420aec23f06da174c5f984fe82670c0411981330cba0632099cd49232102c602e848d0d961c4c38681d70cba0832015c0070a9a001c099848d01e602b4346826b0056017436585d50ca202c4388815d0419)))) (q (q (q (ReplayFast.packedGroup 6 0x56400782170106149c02283ad1d2d0286046849d000a14ec096819f22ae05fc0248743000e010c07f819d0eea136c0ac8283044a028435b80a70e4a085c8e580e707a602c495c80f08163166c71a8b270f41029e1ae8b2b098502861a08c2a800b00140bf8181033a0c546a888ed195e004c1234005806206040ce819f000a14ac27790610ac20322002c24b033a06040cf800502720c1c09680432172075c38186f709e204e407f815902be128c04ec09709863d341c28df6800b00140ce80430026092c26f849d033e060418a809d0f0241846ae82a90a2e047405e84db1dea0b0c2614005849606040ce83150ab61e040cf8779008603fc00990b9013a04e428f814b060e127c096809709e2130c0ac8ef502be006c0a8800503ae1c0c1ae9596813b23cc3f08007093a137c096816706aa0b643ba93c50a6e2c4405080e700020b82021c08f008614ea047c58109461d0c8ba84230aa60a5c04c8b1927521dd41d986ea8087010c0c0819d028613b4096831502fe35444768caf09b2253409c40438302067400991570a7600c40cf80411daa12da020c69f0b02128c9d484230aa61dd4020804304722f5202fc25f199e017c0aa87a0802702c42aa808f0026029c251809d0e86085489b855301b102ce3138d49067902760598013014e11ec0588555013a0104047874705e22ebc06dc773019f2c440ca40b38026029c4c2828d13d5029e0588555013a023c10a82671ec2025c62880a70946130c1d393930102051407481b7053d029e05884af011e085404b826712650276276801308f602740c380cf051a2dca04ec0b10086099c047801308f613a401480db013a085448080b30d52029a059c029021602cc0e781931f99033e009847b030e033a06dc013011e08541338c51047611ec0c380d996e60a34067c729132102c6009808f042a099c7428c51047a08ec04c8045030611ea04ec54d011e085413387bd013a3a1411e877701322c4204ec54d17b613b494685330f7a023c10a82670082010c24886a509d21ddc26c8357013a057405880da813b1ef43bb8bdb251a085409980db013a1b7c0f58bf4813b1c3438981c301d9004e0478013004703642ac4013833a023c10a8267025a0a240d681db00263a1402280990479004e133808f042a09cc0208267011e06740968289035a128c0ed8b670046004c04e9107042a023411d8091019e136c27482ad020e1dd471287770e86097c13081950686064c0dc81b3091e3362083c041023a10f4588844301c6041c3a191370ee6097c1c882fc820f05fc35c8cad0a75033e047819d025a0a240d681db16ce008c009809d220e047407f826702b218b40678b110ab21d1c3b981070a76065410f818a820f01245908224819f023c0ce8289035a076c5b38e250ab102ce014810b03a5029610a9014804710340968289035a50740c3947926be026470e8e84802706740098023035a0a24052402384ce023c0ce8013004614ec0ed8b67042a128c059809909d2011426d81390122080420a84b70c3a09640ca95608047136c10a81db16ce128c0598083009213c409681a307c204e4274819f055a24340b3887f171a205444a8163085a008c06740b3847a130c1d68e848027023c10a81590166455c141817f020e06b40ed8b67094644dc0b2809709be13b400984c30272067c08e8399261d059604780b322ae0a0c3a18049042a09e40b284d9044909e60478107035a455c1418159027209e46ad806084f3099c0478029042a128c89b915721d243f4085860b06b60532083c19d011e068c144812d1ec224c462840b3833a023c10a826704f204e424e8107096e1c9414381ad06ee467c14480b302590a1e27784b7093a023c10a8267050e0bc4742829b09863bd41d392670a3209840c983288537096420a8090850f023c10a8267047a1dcc3ba828581322c4426c8194820f023c10a8107013215643a382f1012209f65ba80670011076e180940c820f127410a8267242208f40ed82f11d0a0c0c5b384c3074e25249339017020e020213cc53b04f208061008cd084f313140ce826704f2025c0968289035a09f42ac818b8132127c27784b705e24ee40c58773008a10f42e0851884fb025c0a64279811e08541338273811a08f2137c30116fd023e047826704de09cc133808f04de1562139cabf13d509be1788ff284d7127c1358ec304db170428b426b893e130c2e084390a3109a6129807707662d9c8ed4225833e06740bf8007023a04b40ac86b9185622fc46388b319ba0894704425b970617ea08ac6330229080e15d855883fb155413e86a905bd026e04d853a823f2c2424f84b709de07f408f893d05d60bfc3c0877f0ab6146428b843915ea130c94482c304b5047e08f878082db0e8c317411f961213bc25b8775093e156c28c8517040610f40b6825b04d22c6408f84c326d60e1c1ae8d6d255217b41f49153050d09a625b84ef093e145c28c81fd1b223bd426184df029e3b0c4058af505864daa12dcd51055d080e27784b7093e1464204936b0066136c8cd9583055d07f6277849f0ef206545d584b70ede1dcc0ef85190a2e2ac4a07414f89de12dc24f83110ef205e43c0855b0a32145c0a791f3098610e477a814d127a1dd49b58d6d06ba17b4727924882f3103c18f814d09de12dc24f83290a32) (ReplayFast.packedGroup 6 0x291479d8a528083003c2c08b6709de153429580050026027404b8c5104de137c4a78737119e23344278aef016243cc02089fe81631d1c575926301d60c440208a4f010e141204ec013001e1534002858116ce0274a06894f0e6e233457782150946155c277852b029a030c3a3906515d6019c06080b0818727cc4ff88cf109e158406540c1842a1d1c8328aeb24c6019c2ec92b706220cbc88684d70ab6030c58480c081871e04527409d801e12ec04e800f0a9a16042aa8b6709de001400980c30166029c8e580e700b707dc20d805b08da248a059c5810aaa02cc5b340c3897a003a060ca13123a266a053c0a7048102ce10b9235014f060c150409d801e15340a640878aba158451a400f800a004c007874322ae023c59087750506021c10a8c510e6e235c66e80a71606165c1ae82a3013a0a0c10a85971606156c041849d0e6e235c4098c5101220e4439484d7132200649d340a78946085489b835d04a1021e007808f010e15d204ec7291436294c00c8b7c810f003c047874322ae03043ba8b21042e021c26f849d160600a4053835d02160a8c059809d0a7e087204ec09d046e5092059c04900b20b54058c0090bb502761089030810f003c0478b2101620532011c7290a51003e002802318a2003c4cd8a25225251e415b400f80460364061800f096e1d1c38d8719042a0014009809d01661a7c04387370c4e00d42fa8ee701a212fc1a792670342020419080eb0ac214247fc92f081af15849784087801e12dc002801300461d1c06180d9013a02cc42d88cd15de117c34f871918a2088c06b80830a460a8c2f883ab1dce0d3c08481a1010e4bc44018573157102ce059873701be27aa059c627129e232c14981a70166287206fcb3918a2165c4c28bcf13d9035e46b8813119a2bbc23092f10f020c444f6910f01ad02760028195013a16ac4f689f30ac227d467689f881b31364061c023018631440a640d793e626844c2816707f9030e011800f096e1d1c00280130142027439b88cd15de03244ff409d8c4e0a0c66f8152801f008c10a87730eea027424e82e7001d02760118c51029a1dd4018822d0046027400280130eea00c405082830e6e233457780c90946030a064c9ef1f7e27e2061c77500620284060821504fa030a04ec775006202840608215093e027406180c90a32006c0a8907c81930e54392409d893e1dd4018809d01873d346d7409d893e0e2c20b823e804702743a389ff01ae008c04e84ed096e1c7438c807b000a004c06485ab04861ef43ad80991dce189c06140c981ae008c04e871b09da1d1c87984b70e3a1c6403d8005002603649398b110d4a1a9c04c89471fa6130c1208385039606d40e28621019223345778fa3122650f44fb40d98506030e39b88cd15de0234042409d8046035c03d800500261dd45ed803109da44a41418737119a2bbc54d809d21e6250204ec085042e444c6a88995129a278a046c56f265d02164ec9351145d00c68ff84228047001401187f9006101065848913145100c601180052252128c06b80230eea1dcc0ca8b11029a1bdc38180050026094404e8ef50b2e032406188cd15de036410292f08047035c00284a30b56008c0ca8097010a3494219804100d2472c25b80df010203ac01889e9144a298451a89b70c6e0ef428a4031811a38f401840d789b2001426f80230ff2035a073c0c9119a2bbc4ff80d9a1e62c246a58fa281af001426f8023093a004c3b98775032a003c58886a50e061bdc77a83b501ce165c89480c321e603244668aef25e22c2410240c986d21cda061cb75041a03ac046c56100634c64475884f006a1422011c00500260a5c2d590f3032a010434f87190e3a12dc689824301323b9c3138737053a23345778b0913e5003e24e828509850016002819d0026001c007852b0a9a13bc5b38581033e0c04a068c51035a04b40b3802302fe0acc0f987df02b2136c15685b104aa224c44e884f0fc2141485d813d021e0ffa011c005001e14ac2a684ef16ce0c04628819f033a04b40b391570a7615840cf80c30b61003e0028023033a0014007812d0062023406440cd9d0a0bc425186a9076605f437584c2819303242ac80ff164214ec0bf8747018203340d693c91bdd03363a38b21042a0a4c11e809116ea019c004818a81932c8429d8ba302fe001ca3c84e9035a0564326813a806300c400740a197b61ef410a92730b562c4404c8241266214fa007c08d001e00140508d110ab102860ca824b0ee5010e34f80410e324612007c08d0286001410a81d70d4e2c4404c82411f8608f2002c0050a76003c27c9344801f001429d9157000e010c0ce819f001e14ac5b380a1012e09bc278817f035a07cc159804902b230a44638cdd1f26035a050c00f0a56067c002853b009206040ce812d1c0e04e426d812d001e2d9c251852b033e001429d915702fe01240038043033a056414182250fbe07cc0d681830ab2085c7da8b2b1731003e002853b22ae1d0c02180070182003c27884df0272067c8ab817f01fe056414180cd023a028435b808d012e455c3a187750946130c05384471e9a0e1402281bf1d5d02c604b8743042e066428d85270319028661588bf1166093a007c043000a14ec3a191570182067c0bf8049030206740968167014204e41568f8d214221fc24388150ab2)) (q (ReplayFast.packedGroup 6 0x537408e4077842a0a4c1864071a1720bc403b8071162101d619b807480f7095c3bf40799a56271203bc74705e21dc2017c23b0306154200ec4b707cd006607c8b74800b006400e819d00ee05040028033023a05fc00380150d7206b40368f5a800b00740028558801f089c3ba400580ee00740038159001e00640a0817f033e001408e8633094d00160078019003a01dc0a08743000a01e403d850b005d01ee3a1807b0baa0864712407b8cae39241294079803201e403bc01d0ab2007400c8077006604741d8853b001e067c002812f033a1d1c62f81950d3e3d24278871f025a136c13f816702720ab4a4688ed11e220c466e8db9081501de00e8559003a14ec007801918be065403b8001000e04740cf81590d3e01ec1198b1480f7003c00c801d023a01ec24e8747000a04bc0ce84ef02b638940d690a705ea18ec1d98cbf0986137c0c08f0d0382467c44c407b833e04e4156840480f3317c3a1800f00f50076002801d00f101ee3b38b190d52128c0248083205a0eac1ee84c3083602540fb814c80f301ec39580051376003c00c808d000a27144e886e1011e0b2c2ee8751010a158404e89bf09e2260403c943b0efa23ac47888b319ba058c216803507be1a2a04ec9d10ac2272431b8737119a2bbca1d877c810b1d1c0078019011a001434f808f139227144e882cb09de127c712943b05b202744df918509e21c8403c808506224f4a04ec9d10c6e1cdc46a88cd154e2bbc93a86010efe1df44e083b71116156c88d8898811f1cac04740778032194434f80d11da222ac01980050e8e101c8538b5b0eea2d9c03b81d51ff64d940338d8d0bde4a8a047c019011a1a7c54488ab000a26ec3a390a709761dd2046c005001e00640ca8c5f247502162778747000a021485383ad09e206aa042c4ef0e8e027407c82d080f33a644de4043a8fe083a009c0f9038e130c04a814c801f00142a6800f00260d4c59081e7092e23fc6c380450d6204ac25184c30756179c08291368027004c7f7855900263fbc002923a80471cac4df89c111022722009c4d909d2128c0028023001e156409c817f0a7605643a382b901060474276865b0025008e25184ed010a008c4ff80050086233457780c8808701e402e4023810a0064007800500460c3c9cc805c804712dc2a680050baa454c1d594210986010c76180230ee50216276800f00321d1c0418005002602149cd88ec810b1cac02f40838baa2262009cc5f0e8e153400987750046018e07c8b1880bf27044e88fbf1395003e007854d000a1e9c15c88f726890076395801c80832bc402e400f89da13a42a6800f0f7a3fbc26c8559000a1cac15c807b13a226e44c089c10d3e32242b781ee801f003c12b853b000e2e8c170400f801e1364002803900ba2334577808500c5003e002803900ba23340208013001d0176395873711fa272a007d0f3001d010e24f812b0242071c26140418032001424f84b70052064401c854d0ee61dd41358b1900463b0c07c84c321e617041d585ed0be6146420c805d0422074c0a98737119a003e577800e8047127c1364019800a0ae2009c49f096e1534853826b15623a44779801a801f25044ff4005800a0bc47428555019a0232002c00f09e20064590808f22ae012400780050046004c10a823d05260acc020852b09b61ca44c88a091a1a2912020c019011e004c0118215047a0a4c12087430a7e1dd2009c0230032023c8ab8743001e001400984a300822d9c2aa80b3014e472c1d180431c2a18bc1db80e30e6e235455389f9199227da021c04300910106251877509860eb41d186b12396029a011c4bd001e136c00c87430eea1a340479157000a004c011804101c61cdc46a8d1d00be020c5048a53135a4a3caae8a5081071ca4002405f8e861dd402082150ee6455c14981db01220294358947f0722017c22182fc80832cac306402380322c84041808f22ae001400980410566008a021c41b08da11bca36404180322c840078005011e455c02480130086198c0208723239605b4952843d0835010e04180e300471cdc46b88130045010659590148033003c278800f09b601045b384ef0a56003c2748043000a02c4a0680c1006a1ca4522919b00320952058c0b10009010600784db001e010406b84e90086001400980cf01b21c6438d87471fa6130c1fa8403074602c4998912901b6030c57880ca81b7386c31086b702e203ac06d88eb109e00d4394919b0a11036e76c877d0ac228a206cc00f008213a406b80430eea14dc9e280d9042a0904789823c81b3128c26183a307ea472c120823d039606d43118c4081af13a402181950ee61ddc38d871d1b22130c12083ad0c85033e007804109d212dc24f809d09860e8c12640cb9fea1cda061c0d713e502763b980cf0ee90106020800f008612f404e40c1949e284c52c899b136e021c4a840438b56010c0ca409d8132010404e808d88020012042c08d010a280a058c729045a264409f8a2a813b1d1c06d883e808313a4007c09d09be003c2c0804122ae027404b8b670aaa153424d82830aae13bc295800500261cdc46688d7171633742cb80b113f227bc7c989ec81631d0c10b8aeb24c6406c7ab83370f1e1e4400480fd08ee0edc7de9192813b003c2c0804122ae0a0c2a6852b000a004c39b88d719ba1ca44c88a091436) (ReplayFast.packedGroup 6 0x1f0415282fb00aa471c92d871d005d0046004800500221f040d782b88037153402785588023001429a8011001200e2008c009002214ec5d18007033e05fc0028349002a056400d811d0c66045461584ef117a2bbc138401b89be004400a85d50cae002424e800503fa008c25b84ef003a104c01d949500fa3b2400d403b896e00140bc80f92691008e00480230ab100e604e855880230024007c13701fd002600880050012002c3d48095001e099c01c872914a24a3c4d685e1019500e6002800f05222b2c83b8b6703ba076417d87a91fc60e947438edb0e422cac1204011800a002400582a5001f0014565907706e6120a005c0090a6a0012004c0110016017c0048031001e1c744cd80a7136e299c325828f0e6e2354553917b015a447a016c4c3075603da011c657093a00143a38c4304d20e74354805b16b50046004912880174e04004c009007a002c007c005054e0bec04b8fd30061002e01e800509e2008c892803d0012002c24f84ef09e2008c26f805f002212dc01689f30e5626744df91ed13824564346800e805b002401e805f000a005426f8023005a1cac8f6402d86d6015c06e803a8047002c004805f007a004401c804100cd0046277849f096e083c58c84df0025002e114805f000a00440058561006a1cac03c88eb109e142407588f513750046008805f0e56267403c864b11da2ce48fd4011807a0024016923b002a00143a3850b0022008a016c03900120054016403d807a0294021403d8086002402f8005007a0bec10a895f244213d41488095006238b49af875b1dce0c6c048804b2006049426d833f199e380c0a3404b8066053470684111f3205ba01ec0430012017c025808d272a024c94480630ab61df44768b39007a0172031c4ef093e12dc28b8ec309860eac03181050bce1c92049c08d272a0024021804b09de127c25b85d50066454c02e83ab119a130c5778ec3031d023600480430096024c00a808d11da2ce4187805c812713bc00283bf11e90236025805f000a002400a814f00860a64277849f096e31940a6855b1292145c1d58ef28097002402f804b272a023401ec4db007902360259395005b00b42b087e300b9012e01685610086002400a8e430efa23b44778b391a3a0174025830e80af0a642ea865703fe0782025c009002a010c02f80050e8e23d42858d7f02320232021c0430012012c7708030809708a4021c04b1c52002402f8057012a00c438c8747096e1d6c02188ed16721cdc3138b6d02a500c62c0800505f600c43ba4057809638a4004805f00ae02c401ec033007a024a058c05700be053202bc04b1c52002424e80b3016213bc26d815300ba23544668aa715de31942ad8057200902c60258e2900be02c44768b3909b60172059c49d009638a4004805f006601744668aef016612dc27780c125c2156c28b85191d8602f415184d707aa35b2060d05100ad02ce02f804b1c520024019805d119a2bbc058c72b00f1012e004804b014e061c38e91cb00621322025c05f0096002400a814c80c712dc00285190eea10e449e4057800a0bac25b851700c63892025c057005a131401c81a300be00141a484db0232017446a88cd1a3a2a9c577811f18ca420c2b6804b090e28740f48cc880af002432b802d0072017c24e84db00ba2334577811f0622015c695818516ce127400284b7003a09a458c85f305fe130c7618f23059a525202bc5d50bee2f2c35586a91f820eac7648c4325c2156c2b08206805b017c005c72b138900266728009000a0ae417d8c510012001415c829109ea085417d805f00160acc3948991135a0a3c39b88cd15de31946a8919b0622144c12e81e321e1002e00480050572488410a82fb00be50343948a452b12015c36b800b233628ac63288ed11d623c401a8b8d11663374251823101222d9c345802d013a10541eb400b94a2001417d940d2442085425480b116ce02cc26d800b14361a34a3f811504b1015e887910700ae065c1938fe925620f443128ccf08de12fc0fb40b38e3208541188091165a0e9c7cc8e17079d02c67d98004813b1204002408d800a0c7417582990b424a2c1bc928916ce07c46e9820e80130024200406789be0232004c00500124c5c15c400988020ae43a380091c520acc00287292b121cdc4668aef00ce1dfa047cd5100cf0c4499c4009800a023c0048067096e13bc26d808d11d622cc15c82fb10761dd4944868d089d023602f92dd25c1019e004808f09b60232021c46125c1002602f80050e8e0bac15c82a51576085c2518bb316ce010c5ba8067012238b441d800901c64a2428c87290ab6277c4c8827b1161023e15c84a3050633940478729245a1cda047c05f119e23344598aef011e4b844fa89f30ac212dc277809c811f23345778005054a0bec3a38abb042e2d9c5ba8067039a0244716820f0012023a053c00505f6324a052c005090227e204ecc6526d2156c1d0408f98ca35442ad83110a324d9ca3f405f89b2001404789290e3a1f0404a84e9013a021402f901900464e0202fc005011e13b43e0809509d202140a9872b133a017c9bf886c813b136404280050f82153402784ed011902561cf8004811f00143e0854d009e1002046c9f913fe274c4f79261106d021600287c10a9a013c25b849f062e24a457281df28fe24f41eb8e228107))) (q (q (ReplayFast.packedGroup 6 0x194404a84f10052024c32787370d4223341248aef00aa1e02020c02f0c7213c426f8029004a1cdc63f90348033012c00482170022020405880410032025c2ea8651012a024a04bc04b0012085c008808101621c9c04f8023008200a4327801d8e6e2354553801d005501ae025806b042e025c4558f17057901ae02586510baa085c14a82491e061a8403582088033012c25886af05de0062046c04b0492048c62885110771020602582ab030e11640464041809612c402080b30cce0b7410b80bb0e3e175c900810101022dd405580af1e2e56841fb81f88177012c2588667252a538c78b8019008902ce0258123252a0922035c33100d5001602582e5000902c60259317001102b6496804a8153012c6928010814f00fc13d8038814b008c1478038814300ec13a803e813f00ec145802280131c9c004409d80960a941864013809600ac00980250ade1cdc4668aef17164c043c04013809601dc01180290056004c891809d11da2ce468a409d86221dfc58486b701e600ba009c04b01ea004a034c04b0ca202542ea88ab093e01a2049c04122e2346a034c0450132143c26183ab0096472c07b80811d920b4cacb84d502aa570a02cc04b00d219442ea87b306c6024c02c409b809601a432885d509520e4c05d406980961944794405983360164245832b17a100b602588ab219e194404a80450132128c1d485d5005a143c261806907560a9c8e580f7029a02045d084d30175025602585d529c5024e02582150d9220e41488b651c5e1c64875815503f63b4a048c04b0baa091405d408f89b20092046d1730095022e0bd85d2805b012c24f84cb005a0234357808b09864d7c047408b80960ecc1d585f10115023e02584cb093e17ec26184cf0122124420a8f1a805b012c265849f02ee0be404c802d0261023602586af1dce1c849af84c30bd62b0a045d1cb01220fb2044c2230095021637e809e80ff12c42ea842e80fb115477e4079802a00a2006c331001901ce10d849d096222642eb935701161142001c0030a4101c6001807e80cf000c5a4406580064c6a031c00326d90186001846680bf000c7ae405d8006309a02dc00308ad015e00192d080ab000c96940518006084a027c003045d012e00181168087000c0dd4041800605aa01fc00313cd00f600181608077000c50840398006266201bc00314c900c60018a5e805f000c526402b800629b2014c003144500960018a328047000c4da401d800647f200dc0032381004e00180248023000c11a400f80060222005c3cd0ab1002600189fc800b086c18e822a8007003c002800b0f82000c00481ae8007001400182fb0016003c494871d0e321a7c92d85510312096a001c0050016003c3e08971000625ac00940038016003c00289290e32000c039400f800a002c3e0801b001e0ae2005c00b000a004404a80310f7e1d1c009c0090ab10046005801d000a004425b8023001205fc07f853b0026156200ec0051b3a00e2008c01d01fe067c29d8561002205fc01b8c64803b002c007c009001e1002009c037011d00460058559001f00143df874700e1002e005800f00261562007c00f001614ec0cf8003035a00141a48007002205fc5d1801d18ca09c42b084ee803b23b44778ca91a3a45ec6f1845c801f002c007401180221562009c00505d60e3c0944011800a1efc34f80108017002c15c80050f7e1a7c91d80119bd20012001c0050022000c009914b005d004e002801100061a7c3348f8f0f7e082c0208b6b127a03143bb40038022000c00e82b9000a0dd46a180290055000e0088013057200144248002805700143df82fb17b62c041e5836500a205cc58891211fad000e002820b0f7e0bec1528b0107960d944958149162200fc002820b0f7e19d45b584f1127a000a011c4b7000a1efc011401d8022004c15c800505f60282009c00500220a6415c800515f21c7410587bf05f6473c11886a500050046002800901361de400e8011001204e40028349002a2e8c0ac802b0076060400981bd027215bc0ac817f033e36dc243869b194623b447880a3171a33747678168802700740088009027200540ac802b023a128c00284b7010a13bc1348b190026156201dc009023a00540d180050532018402b836b04c60374014402b801205fc63586331a06067c10f8084803b002400e80050056080c29d40398012001417d81288057002400e811d01c600440158009000a1f0400d401d8012001404d800901fe00740cf8011027205fc6db803791d622cc01a9368803b007415c4011800a0044105803700760ae434f86691f1e00bc02084f1007a00e2020c0050f7e1a7c23491c31cd6110438c9488807b004401d82b9021a0012017c0050f7e19a434f93d7068a00ba01dc0050f7e0bec15283cb16020d940a48b4716221c747e987770476060c2a880a88073001410586750f7e2dac49e806524621ddc95681ed020500de08d8004805f001410587bf02ae48c47c781ed092224f49a7803680470c5c3538b1106722f12008c005001200440118d990ab1008e002801100120bec09484d90a76001c5d1849d0046038c26d800901fe067c0bf8159005e30ac15488bf081222cc9b44023801213640cf800500220bec094853b0046136c017c0ff02fe05641418cec8047067c00281d10ac213bc41d401d800a) (ReplayFast.packedGroup 6 0x23b45c6804d025a01ac2ac4003805200440008651012a001c69e84d9004622ac02280170baa128c06484c307560fec03785f301b6000a003c00900020044328802700921b245db83b7000e00ac24e80ed12421562015c0090026067c09c82ad017e131a003c009000e0042013c0090026008c0cf819d0a76009c0c0802920c2158405a40278026002429d8023033e067400880011156175406084a30e4a00a42978561000603940818893004d00a60008011006601a2011c009000200444558651012a011400b80d90946008c69e8177098604c41d580530ab1008e00080110066008c0a68001002200cc3288059005a091404d80770005003600681c88047002406e8558800f010c2ac40018012000400580090026008c0ce8001009204740cf852f000e04e415680e510ee224c81a815909e20024156819f004f320409640078012004c00080110092067c2978023000e047424e84df025a043401385590166010c07881ad039603d405d84db05b205643ac863b2655009e004800f0001008e000801d815a019a00cc4d9033d0006009800900ce004402181ad003214ec08e80010172067c27484d902b20ad409c40198012019c00e81390022047402181ad0046001c00c815912a6009611088a68033199c1d880170031008e00480010a750076004853b0022008c0338001023a010c0d6807300f623b4654801d17ed008e004801101c206b429d811d006a001c000868b116a32a4301801d8c760792009c03d0013004c3938009006e01443258025004500260088727003a004c0048033008600a43278022804b002404b801d01d2031422380ef01b50076008801300121c9c01886310c7200dc02180228033127c0204017813203d435780ea8027004c00880090166139c393800900261d2c0088019016600740388027002e0094581802b01ea041200bc727004e018c00e8009002601c401f8019007200ec14680310022409c05185e1002e01e2015c0110012035c1d98019007200ec14680130e9602cc581849d09b203d426d84c30e6e14ac46b8cdd00bd009e39380090022010c013802f0049009e0088009003a010c01580d707661c9c018801300e200fc0118019004e00e40518bf91e8600a41db866729bd00be00c803909b60182015c0090022004c03880190e9601240598105013200ac03a80cc80571d2c05982ce803b002405680138e4e00ac00c8011003a004c053802f008e015439b88d1006d00be39380190026029c01f8011003a00cc014802b0072177400480cb0046007c02b80370e6e235446688d71a3a21845778813010a01946328ecd00fa2ae442887eb27aa00bc02d80a3011d016e01480390046007c06a811100b5015e00480cb015e00cc00c80b30ca222ac04a804500ee026407d80bd0be6128c261854f0299004e3938011003a00cc00c803900960294009803b0e6e2354413805d00261c9c00e80190022012c0528737119a2bbc004807f005600ec5ef880311ae204c46a8827006600a401c8023003e19444558095008a0424044805709b206c4012834d1225004e3938019003a004402580a5001201fc019801280f301e4011401d8e4e006401c808100760a3400e40818e4e006400880090196029400e40778ca20254455804501a202cc04e8ffb0122125405b805301cd011e00c80090166194402188ab012a072c06b8045013202ea021c0970cd2042c1f286af0132036a020c0770985006e021808a801b02cc05780d101860c74592800d0351006600480b300321c9c01b801b00a2020432580410045006e393800900360044058804709be009401d803f011a23345778ca50056021c018809f8166139a043c4df011a1c9c01280a9010e008a023c0110e4e011c07c8022811b1c9c058801b01421cda043d2c5021d011e05887270076006401b81f30022006c05080c7001202cc02484b1010e00c41f380250e6e015401588cd11b22bbc3f08b35008d021e39380b1005600fc00c80371fba00ea023c03f007600ac02a8579172a044c02383588037006c00880190e4e00dc058803b01f213b4278809f004600bc01481f30349006e346801b0202006439380370162002407c84ed09be03cc04684f1013e00bc07f80710052021c29588e68103006427881188083010407e401b8032006a03bc5110a1e036c05580448033002400c83cd0e4e002405980110102006403884df022a01dc01841158032012439384df004a00bc2ae80090166004404080230c722574087c4f1005101de2668362809701dc025410d826a012a085c3ef0095041ea3c804a81df03bc02541058486012a081c24900950406091804a81ff0ee402540fd861a012a07ccd25009502de05b804a81ef0a0402540e181c2012a07ad35f009503ce628804a81e34e3402540ed8712012a044c0891ff903ae773804a81d30c8c02540e78956012a071d41d0095037e9dc804a81bb4c5c02540dba46a012a06cd0cf0095035e78b804a81a3404c02540cfa002012a066cb750095032e6cc804a8193350402540c587c6012a061c2910095026604c804a8183085402540bd8482012a05dc23d009502ce10b804a815f0b9402540ab8312012a04bc1870095024e149804a80830aac025401989da012c393802b0012085c00880810162027c011802f0032158402080310baa)) (q (ReplayFast.packedGroup 4 0x2c00380030022019c05984b107ce04e406581ad069200140c0853b174600cc06e8159025a19340ba8dcb003e028c13b82e1089e0c6445a87f5101e207c06a81f501a5001600580090002001c0018005033a004402581ad0a762e8c01981590c9a0994636400580ce00140618b25063a02bc06e800c8017000400480030022003c0c0811d0d72002c0d6801501f205640968633003204e4051812680330024001800100260474008800b035a00540ac84ad0031005e12b82e08017004c00080090006008400580830339003e00780130006002408e801702b2002c0ce84ad033e006c0d6847f0039006e009800300120004008811d002e056429d8559095a067c27686bf0c66002c049809701c6041c06f84a3019e03d426c8d3d027203fc10f8d29088610f4258855b00360b2200bc00f09d2005a00ec4d90271005e00180130012067c08e853b0d7e0044005819d01ee06b403681f3000e02e46de813900e61562005c01d0015003e004800e8017002400080130006047400581590c6614ec35f8021002d001600480050ab1002e00080090006004c08e853b0d7e013c010800b00da005e0128bf68017000400a400780020eec0094003800200240bf40018012001c00580090022000400384d9027200a4011819d0a7615bc0018181194a) (q (ReplayFast.packedGroup 1 0x27c033400180020024003853b174608cc00980010006002429d8ba3000a02e40cf8fbf003900160008009000e003429d8ba3000a005a006c0010012) (ReplayFast.packedGroup 0 0x800b0022))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477945 : (runProg 6 (evenMask 217) (s2477945,get4 s2477945 0) p2477945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h53 h58 h64 h106 h108 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477945 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1196,Z4090,Z1196,Z1196⟩,Z1837,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z417,Z3733,Z417,Z417⟩,Z1388,Z2022,Z2698⟩,⟨⟨Z625,Z3910,Z625,Z625⟩,Z1525,Z2278,Z2895⟩,⟨⟨Z791,Z4016,Z791,Z791⟩,Z1638,Z2411,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3508,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1263 u81 81),Z4110,(R Z1263 u81 81),(R Z1263 u81 81)⟩,Z1905,(R Z2644 u123 123)⟩,⟨⟨Z481,Z3776,Z481,Z481⟩,Z1410,(R u121 (R u106 Z2098 106) 121),Z2791⟩,⟨⟨(R u70 Z667 70),Z3946,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1563,Z2324,(R u121 Z2943 121)⟩,⟨⟨(R Z950 u81 81),(R Z4034 u29 29),(R Z950 u81 81),(R Z950 u81 81)⟩,Z1720,Z2431,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3610,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1320 u122 122),Z4138,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1946 70),Z2660⟩,⟨⟨Z524,Z3828,Z524,Z524⟩,Z1426,(R u106 Z2161 106),Z2814⟩,⟨⟨(R u7 Z704 7),Z3980,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1583,(R u106 Z2360 106),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z988,Z4053,Z988,Z988⟩,(R (R Z1768 u3 3) u33 33),(R u108 Z2467 108),Z3306⟩⟩,⟨⟨⟨Z315,Z3656,Z315,Z315⟩,⟨(R Z1372 u123 123),Z4157,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z1979,Z2682⟩,⟨⟨Z564,Z3876,Z564,Z564⟩,(R (R Z1502 u22 22) u29 29),(R u108 Z2255 108),Z2859⟩,⟨⟨Z751,Z3998,Z751,Z751⟩,Z1617,Z2385,Z3192⟩,⟨⟨(R Z1105 u85 85),Z4071,(R Z1105 u85 85),(R Z1105 u85 85)⟩,Z1799,Z2568,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3422,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1204,Z4095,Z1204,Z1204⟩,Z1852,(R (R (R Z2620 u19 19) u49 49) u59 59)⟩,⟨⟨Z450,Z3741,Z450,Z450⟩,Z1392,Z2034,(R u53 (R u21 Z2716 21) 53)⟩,⟨⟨Z633,Z3920,Z633,Z633⟩,Z1530,(R (R Z2302 u41 41) u61 61),Z2903⟩,⟨⟨Z889,Z4020,Z889,Z889⟩,(R u65 Z1675 65),Z2415,Z3239⟩⟩,⟨⟨⟨Z189,Z3514,Z189,Z189⟩,⟨Z1297,Z4124,Z1297,Z1297⟩,(R u6 Z1915 6),Z2648⟩,⟨⟨(R (R Z500 u3 3) u9 9),Z3787,(R (R Z500 u3 3) u9 9),(R (R Z500 u3 3) u9 9)⟩,Z1414,(R u121 Z2106 121),Z2796⟩,⟨⟨(R u70 Z674 70),Z3954,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1567,Z2328,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R (R Z973 u18 18) u19 19),Z4039,(R (R Z973 u18 18) u19 19),(R (R Z973 u18 18) u19 19)⟩,Z1725,Z2435,Z3294⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3617,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1345 u25 25) u59 59),Z4143,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1951 70),Z2664⟩,⟨⟨Z532,Z3832,Z532,Z532⟩,Z1466,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2837⟩,⟨⟨(R u71 Z720 71),Z3984,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1587,Z2365,(R u121 Z3143 121)⟩,⟨⟨Z998,Z4057,Z998,Z998⟩,Z1775,(R u108 Z2472 108),Z3310⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3668,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1376,Z4165,Z1376,Z1376⟩,(R u71 Z1994 71),Z2686⟩,⟨⟨Z574,Z3881,Z574,Z574⟩,Z1510,(R u108 (R u106 Z2260 106) 108),(R Z2880 u64 64)⟩,⟨⟨Z760,Z4002,Z760,Z760⟩,Z1621,Z2389,Z3199⟩,⟨⟨(R u71 Z1153 71),Z4076,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1809,Z2574,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3436,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1213,Z4100,Z1213,Z1213⟩,Z1879,Z2626⟩,⟨⟨(R u106 Z457 106),Z3758,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1402,Z2051,(R u53 Z2755 53)⟩,⟨⟨(R u6 Z644 6),Z3928,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1534,Z2309,Z2908⟩,⟨⟨(R Z896 u81 81),Z4025,(R Z896 u81 81),(R Z896 u81 81)⟩,(R u65 Z1682 65),Z2420,Z3247⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3566,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,⟨Z1303,Z4129,Z1303,Z1303⟩,(R u6 Z1923 6),Z2652⟩,⟨⟨Z506,Z3801,Z506,Z506⟩,Z1418,(R u108 (R u106 Z2145 106) 108),(R Z2802 u117 117)⟩,⟨⟨Z682,Z3964,Z682,Z682⟩,Z1572,Z2333,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R Z977 u18 18),Z4044,(R Z977 u18 18),(R Z977 u18 18)⟩,(R u106 Z1733 106),(R (R Z2458 u44 44) u64 64),Z3298⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3632,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1350,Z4147,Z1350,Z1350⟩,(R u7 Z1965 7),Z2674⟩,⟨⟨(R Z550 u44 44),Z3860,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1477,(R u108 Z2203 108),Z2841⟩,⟨⟨(R u71 Z727 71),(R Z3988 u29 29),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1608,Z2369,Z3158⟩,⟨⟨Z1002,Z4062,Z1002,Z1002⟩,Z1784,(R u108 Z2479 108),Z3314⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3691,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1380,(R u71 Z2002 71),Z2690⟩,⟨⟨Z609,Z3885,Z609,Z609⟩,Z1514,(R u108 (R u106 Z2264 106) 108),(R Z2884 u64 64)⟩,⟨⟨Z771,Z4008,Z771,Z771⟩,Z1625,Z2395,(R Z3206 u122 122)⟩,⟨⟨Z1163,(R Z4081 u29 29),Z1163,Z1163⟩,(R Z1825 u44 44),Z2583,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3458,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1252 121),Z4105,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R (R Z1901 u69 69) u117 117),Z2636⟩,⟨⟨(R u106 Z466 106),Z3762,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1406,Z2062,(R u53 Z2761 53)⟩,⟨⟨(R u6 Z651 6),Z3938,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1553,Z2317,(R u121 Z2939 121)⟩,⟨⟨Z942,Z4030,Z942,Z942⟩,Z1693,Z2425,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3577,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1312,Z4133,Z1312,Z1312⟩,(R u70 Z1938 70),Z2656⟩,⟨⟨Z516,Z3817,Z516,Z516⟩,Z1422,(R u106 Z2152 106),(R u53 Z2807 53)⟩,⟨⟨(R u7 Z694 7),Z3974,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1578,(R u106 Z2356 106),(R u108 Z3095 108)⟩,⟨⟨Z981,Z4048,Z981,Z981⟩,Z1751,(R u108 Z2462 108),Z3302⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3645,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1359,Z4152,Z1359,Z1359⟩,(R u7 Z1973 7),Z2678⟩,⟨⟨(R u108 Z557 108),Z3864,(R u108 Z557 108),(R u108 Z557 108)⟩,Z1481,(R u108 (R u106 Z2250 106) 108),(R Z2854 u117 117)⟩,⟨⟨Z735,Z3992,Z735,Z735⟩,(R Z1612 u64 64),Z2379,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u70 Z1099 70),Z4067,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1795,(R u121 Z2528 121),Z3328⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3719,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1384,Z2011,Z2694⟩,⟨⟨Z616,Z3902,Z616,Z616⟩,Z1519,(R u108 Z2268 108),Z2888⟩,⟨⟨Z784,Z4012,Z784,Z784⟩,Z1634,Z2401,Z3211⟩,⟨⟨Z1190,(R Z4086 u29 29),Z1190,Z1190⟩,Z1831,(R Z2591 u122 122),Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1198,Z4092,Z1198,Z1198⟩,(R u108 Z1839 108),(R (R (R Z2616 u19 19) u49 49) u59 59)⟩,⟨⟨Z421,Z3735,Z421,Z421⟩,Z1389,Z2023,Z2699⟩,⟨⟨(R Z627 u69 69),(R Z3912 u29 29),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1526,(R (R Z2297 u41 41) u61 61),Z2896⟩,⟨⟨Z882,Z4017,Z882,Z882⟩,Z1639,Z2412,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3509,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1269,Z4111,Z1269,Z1269⟩,(R u6 Z1909 6),(R Z2645 u123 123)⟩,⟨⟨Z484,Z3778,Z484,Z484⟩,Z1411,(R u121 (R u106 Z2100 106) 121),Z2792⟩,⟨⟨(R u70 Z668 70),Z3948,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1564,Z2325,(R u121 Z2944 121)⟩,⟨⟨Z951,Z4035,Z951,Z951⟩,(R u106 Z1721 106),Z2432,Z3291⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3613,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1321 u122 122),Z4139,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1947 70),Z2661⟩,⟨⟨Z525,Z3829,Z525,Z525⟩,Z1427,(R (R u106 Z2168 106) u122 122),(R u53 Z2817 53)⟩,⟨⟨(R u7 Z706 7),Z3981,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1584,(R u106 Z2361 106),(R u121 Z3132 121)⟩,⟨⟨Z990,Z4054,Z990,Z990⟩,(R (R Z1772 u3 3) u33 33),(R u108 Z2468 108),Z3307⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3658,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1373 u123 123),Z4162,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1988 71),Z2683⟩,⟨⟨(R u108 Z566 108),Z3877,(R u108 Z566 108),(R u108 Z566 108)⟩,(R (R Z1506 u22 22) u29 29),(R u108 Z2257 108),Z2865⟩,⟨⟨Z752,Z3999,Z752,Z752⟩,Z1618,Z2386,Z3193⟩,⟨⟨(R u71 Z1142 71),Z4073,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1800,Z2570,Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3427,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1207,Z4096,Z1207,Z1207⟩,(R u53 Z1860 53),Z2621⟩,⟨⟨(R u106 Z451 106),Z3749,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1393,Z2035,(R (R u53 (R Z2721 u49 49) 53) u61 61)⟩,⟨⟨(R u6 Z635 6),Z3922,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1531,Z2304,Z2904⟩,⟨⟨(R Z892 u81 81),Z4022,(R Z892 u81 81),(R Z892 u81 81)⟩,(R u65 Z1676 65),Z2416,Z3241⟩⟩,⟨⟨⟨Z190,Z3515,Z190,Z190⟩,⟨Z1298,Z4125,Z1298,Z1298⟩,(R u6 Z1918 6),Z2649⟩,⟨⟨Z501,Z3789,Z501,Z501⟩,Z1415,(R u121 Z2107 121),Z2797⟩,⟨⟨(R u70 Z676 70),Z3956,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1569,Z2329,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R (R Z974 u18 18) u19 19),Z4040,(R (R Z974 u18 18) u19 19),(R (R Z974 u18 18) u19 19)⟩,(R u106 Z1727 106),Z2450,Z3295⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3618,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,⟨(R (R (R Z1346 u19 19) u25 25) u59 59),Z4144,(R (R (R Z1346 u19 19) u25 25) u59 59),(R (R (R Z1346 u19 19) u25 25) u59 59)⟩,Z1952,Z2665⟩,⟨⟨Z533,Z3854,Z533,Z533⟩,Z1470,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2838⟩,⟨⟨(R u71 Z721 71),Z3985,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1593,(R u106 Z2366 106),(R u121 Z3144 121)⟩,⟨⟨Z999,Z4059,Z999,Z999⟩,Z1778,(R u108 Z2473 108),Z3311⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3686,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1377,Z4166,Z1377,Z1377⟩,(R u71 Z1997 71),Z2687⟩,⟨⟨Z580,Z3882,Z580,Z580⟩,Z1511,(R u108 (R u106 Z2261 106) 108),(R Z2881 u64 64)⟩,⟨⟨Z761,Z4003,Z761,Z761⟩,Z1622,Z2390,Z3200⟩,⟨⟨(R u71 Z1155 71),(R Z4077 u29 29),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1820 u44 44),Z2577,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3437,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1214,Z4101,Z1214,Z1214⟩,Z1880,Z2627⟩,⟨⟨Z459,Z3759,Z459,Z459⟩,Z1403,Z2054,(R u53 Z2756 53)⟩,⟨⟨(R u6 Z647 6),Z3932,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1540,Z2310,Z2909⟩,⟨⟨Z929,Z4026,Z929,Z929⟩,(R u65 Z1684 65),Z2421,Z3251⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3569,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1306,Z4130,Z1306,Z1306⟩,(R u6 Z1924 6),Z2653⟩,⟨⟨Z510,Z3803,Z510,Z510⟩,Z1419,(R u108 (R u106 Z2147 106) 108),(R Z2803 u117 117)⟩,⟨⟨Z686,Z3966,Z686,Z686⟩,Z1573,Z2343,Z3052⟩,⟨⟨Z978,Z4045,Z978,Z978⟩,(R u106 Z1736 106),(R Z2459 u64 64),Z3299⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3635,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1353,Z4149,Z1353,Z1353⟩,(R u7 Z1967 7),Z2675⟩,⟨⟨(R Z551 u44 44),Z3861,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1478 u85 85),(R u108 Z2205 108),Z2849⟩,⟨⟨(R u71 Z729 71),Z3989,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1609 u64 64),Z2371,(R u58 Z3175 58)⟩,⟨⟨Z1003,(R Z4063 u29 29),Z1003,Z1003⟩,Z1786,Z2485,Z3315⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3696,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1381,(R u71 Z2003 71),Z2691⟩,⟨⟨Z610,Z3886,Z610,Z610⟩,Z1516,(R u108 (R u106 Z2265 106) 108),(R Z2885 u64 64)⟩,⟨⟨Z775,Z4009,Z775,Z775⟩,Z1626,Z2396,(R Z3207 u122 122)⟩,⟨⟨Z1181,(R Z4082 u29 29),Z1181,Z1181⟩,Z1826,Z2586,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3469,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1255 121),Z4106,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R (R Z1902 u69 69) u117 117),Z2639⟩,⟨⟨Z468,Z3763,Z468,Z468⟩,Z1407,Z2063,Z2765⟩,⟨⟨Z656,Z3941,Z656,Z656⟩,(R (R Z1555 u23 23) u29 29),Z2318,(R u121 Z2940 121)⟩,⟨⟨(R Z945 u81 81),Z4031,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1705,Z2427,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3578,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1317 u122 122),Z4134,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1940 70),Z2657⟩,⟨⟨Z519,Z3823,Z519,Z519⟩,Z1423,(R u108 (R u106 Z2154 106) 108),(R u53 Z2808 53)⟩,⟨⟨(R u7 Z695 7),Z3976,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1579,Z2357,Z3096⟩,⟨⟨Z982,(R Z4049 u29 29),Z982,Z982⟩,Z1752,Z2463,Z3303⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3651,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1365,Z4154,Z1365,Z1365⟩,(R u7 Z1974 7),Z2679⟩,⟨⟨(R u108 Z560 108),Z3866,(R u108 Z560 108),(R u108 Z560 108)⟩,Z1493,(R u108 (R u106 Z2251 106) 108),(R Z2855 u117 117)⟩,⟨⟨Z739,Z3995,Z739,Z739⟩,(R Z1613 u64 64),Z2382,Z3186⟩,⟨⟨(R u70 Z1100 70),Z4068,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1796,(R (R Z2537 u81 81) u117 117),Z3333⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3721,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1385,Z2016,Z2695⟩,⟨⟨Z618,Z3904,Z618,Z618⟩,Z1520,(R u108 Z2269 108),Z2889⟩,⟨⟨Z786,Z4013,Z786,Z786⟩,Z1635,Z2404,Z3231⟩,⟨⟨Z1191,(R Z4087 u29 29),Z1191,Z1191⟩,Z1832,(R Z2592 u122 122),Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3415,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1200,Z4093,Z1200,Z1200⟩,(R u108 Z1840 108),(R (R (R Z2618 u19 19) u49 49) u59 59)⟩,⟨⟨Z433,Z3737,Z433,Z433⟩,Z1390,Z2025,(R u53 Z2703 53)⟩,⟨⟨(R Z628 u69 69),Z3914,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1528,(R (R Z2299 u41 41) u61 61),Z2897⟩,⟨⟨Z884,(R Z4018 u29 29),Z884,Z884⟩,(R u65 Z1670 65),Z2413,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z187,Z3510,Z187,Z187⟩,⟨(R (R Z1290 u18 18) u25 25),Z4112,(R (R Z1290 u18 18) u25 25),(R (R Z1290 u18 18) u25 25)⟩,(R u6 Z1912 6),(R Z2646 u123 123)⟩,⟨⟨Z493,Z3784,Z493,Z493⟩,Z1412,(R u121 Z2102 121),Z2793⟩,⟨⟨(R u70 Z670 70),Z3950,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1565,Z2326,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z968,Z4036,Z968,Z968⟩,Z1722,Z2433,Z3292⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3614,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1322,Z4140,Z1322,Z1322⟩,(R u70 Z1949 70),Z2662⟩,⟨⟨Z526,Z3830,Z526,Z526⟩,Z1457,Z2170,(R u53 Z2820 53)⟩,⟨⟨(R u71 Z714 71),Z3982,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1585,(R u106 Z2362 106),(R u121 Z3137 121)⟩,⟨⟨Z992,Z4055,Z992,Z992⟩,Z1773,Z2469,Z3308⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3660,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1374 u123 123),Z4163,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z1991 71),Z2684⟩,⟨⟨(R u108 Z568 108),Z3878,(R u108 Z568 108),(R u108 Z568 108)⟩,Z1508,(R u108 Z2258 108),Z2875⟩,⟨⟨Z755,Z4000,Z755,Z755⟩,Z1619,Z2387,Z3194⟩,⟨⟨(R u71 Z1144 71),Z4074,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1805,Z2571,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3432,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1210,Z4098,Z1210,Z1210⟩,(R u53 Z1866 53),Z2623⟩,⟨⟨Z453,Z3756,Z453,Z453⟩,Z1394,Z2045,Z2753⟩,⟨⟨(R u6 Z638 6),Z3924,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1532,Z2305,Z2906⟩,⟨⟨(R Z894 u81 81),Z4023,(R Z894 u81 81),(R Z894 u81 81)⟩,(R u65 Z1679 65),Z2418,Z3245⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3550,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1300,Z4126,Z1300,Z1300⟩,(R u6 Z1920 6),Z2650⟩,⟨⟨Z503,Z3791,Z503,Z503⟩,Z1416,(R u121 Z2109 121),(R Z2800 u117 117)⟩,⟨⟨(R u70 Z677 70),Z3960,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1570,Z2331,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R (R Z975 u18 18) u19 19),Z4041,(R (R Z975 u18 18) u19 19),(R (R Z975 u18 18) u19 19)⟩,(R u106 Z1730 106),(R (R Z2456 u44 44) u64 64),Z3296⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3619,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z1347 u19 19) u59 59),Z4145,(R (R Z1347 u19 19) u59 59),(R (R Z1347 u19 19) u59 59)⟩,Z1958,Z2666⟩,⟨⟨Z535,Z3858,Z535,Z535⟩,(R Z1475 u85 85),(R (R Z2195 u44 44) u59 59),Z2839⟩,⟨⟨(R u71 Z723 71),Z3986,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1595,(R u106 Z2367 106),(R u121 Z3150 121)⟩,⟨⟨Z1000,Z4060,Z1000,Z1000⟩,Z1780,Z2476,Z3312⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3689,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1378,Z4167,Z1378,Z1378⟩,(R u71 Z1999 71),Z2688⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z3883,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1512,(R u108 (R u106 Z2262 106) 108),Z2882⟩,⟨⟨Z763,Z4004,Z763,Z763⟩,Z1623,Z2392,Z3204⟩,⟨⟨(R u71 Z1156 71),(R Z4078 u29 29),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1823 u44 44),Z2579,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3439,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1246 121),Z4103,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1883,Z2630⟩,⟨⟨(R u106 Z460 106),Z3760,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1404,Z2059,(R u53 Z2758 53)⟩,⟨⟨(R u6 Z648 6),Z3934,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1541,Z2311,Z2910⟩,⟨⟨Z931,Z4028,Z931,Z931⟩,(R u65 Z1685 65),Z2422,Z3252⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3572,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1307,Z4131,Z1307,Z1307⟩,(R u6 Z1925 6),Z2654⟩,⟨⟨Z512,Z3805,Z512,Z512⟩,Z1420,(R u106 Z2148 106),(R Z2804 u117 117)⟩,⟨⟨(R u7 Z688 7),Z3968,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1575,Z2345,(R u58 Z3067 58)⟩,⟨⟨Z979,Z4046,Z979,Z979⟩,Z1742,(R (R Z2460 u44 44) u64 64),Z3300⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3641,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1354,Z4150,Z1354,Z1354⟩,(R u7 Z1968 7),Z2676⟩,⟨⟨(R Z552 u44 44),Z3862,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1479 u85 85),Z2214,Z2850⟩,⟨⟨(R u71 Z730 71),Z3990,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1610 u64 64),(R u106 Z2372 106),(R u58 Z3176 58)⟩,⟨⟨(R u70 Z1095 70),Z4064,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1789,(R u121 Z2516 121),Z3316⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3716,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1382,(R u71 Z2004 71),Z2692⟩,⟨⟨Z612,Z3898,Z612,Z612⟩,Z1517,(R u108 Z2266 108),Z2886⟩,⟨⟨Z777,Z4010,Z777,Z777⟩,Z1628,Z2398,(R Z3209 u122 122)⟩,⟨⟨(R (R Z1184 u22 22) u23 23),(R Z4083 u29 29),(R (R Z1184 u22 22) u23 23),(R (R Z1184 u22 22) u23 23)⟩,(R u108 Z1827 108),(R Z2588 u122 122),Z3380⟩⟩⟩,⟨⟨⟨⟨Z141,Z3470,Z141,Z141⟩,⟨(R u121 Z1258 121),Z4107,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R (R Z1903 u69 69) u117 117),(R Z2641 u123 123)⟩,⟨⟨Z474,Z3764,Z474,Z474⟩,Z1408,(R u121 (R u106 Z2093 106) 121),(R Z2779 u22 22)⟩,⟨⟨(R u70 Z661 70),Z3942,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1561,Z2320,(R u121 Z2941 121)⟩,⟨⟨(R Z947 u81 81),Z4032,(R Z947 u81 81),(R Z947 u81 81)⟩,(R (R (R Z1715 u2 2) u33 33) u42 42),Z2429,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3579,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1318 u122 122),Z4136,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1941 70),Z2658⟩,⟨⟨Z521,Z3826,Z521,Z521⟩,Z1424,(R u108 (R u106 Z2156 106) 108),(R u53 Z2809 53)⟩,⟨⟨(R u7 Z700 7),Z3978,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1581,Z2358,(R u108 Z3097 108)⟩,⟨⟨Z984,Z4050,Z984,Z984⟩,Z1754,Z2465,Z3304⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3652,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1370 u123 123),Z4155,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1976 7),Z2680⟩,⟨⟨(R u108 Z562 108),Z3874,(R u108 Z562 108),(R u108 Z562 108)⟩,Z1494,(R u108 (R u106 Z2252 106) 108),(R Z2856 u117 117)⟩,⟨⟨Z746,Z3996,Z746,Z746⟩,Z1614,Z2383,Z3187⟩,⟨⟨(R u70 Z1102 70),Z4069,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1797,Z2541,Z3335⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3722,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1386,Z2017,Z2696⟩,⟨⟨Z619,Z3906,Z619,Z619⟩,Z1522,(R u108 Z2274 108),Z2890⟩,⟨⟨Z787,Z4014,Z787,Z787⟩,Z1636,Z2409,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z1193,(R Z4088 u29 29),Z1193,Z1193⟩,(R u108 Z1833 108),(R Z2593 u122 122),Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3417,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1202,Z4094,Z1202,Z1202⟩,Z1848,(R (R Z2619 u19 19) u59 59)⟩,⟨⟨(R (R (R Z446 u2 2) u9 9) u42 42),Z3739,(R (R (R Z446 u2 2) u9 9) u42 42),(R (R (R Z446 u2 2) u9 9) u42 42)⟩,Z1391,Z2028,(R u53 (R u21 Z2710 21) 53)⟩,⟨⟨(R Z630 u69 69),Z3916,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1529,(R Z2300 u61 61),Z2902⟩,⟨⟨Z886,Z4019,Z886,Z886⟩,(R u65 Z1673 65),Z2414,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z188,Z3512,Z188,Z188⟩,⟨Z1296,Z4123,Z1296,Z1296⟩,(R u6 Z1914 6),Z2647⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z3786,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1413,(R u121 Z2104 121),Z2794⟩,⟨⟨(R u70 Z673 70),(R Z3952 u29 29),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1566,Z2327,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R (R Z972 u18 18) u19 19),Z4038,(R (R Z972 u18 18) u19 19),(R (R Z972 u18 18) u19 19)⟩,(R u106 Z1724 106),Z2434,Z3293⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3616,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R (R Z1344 u19 19) u25 25) u59 59),Z4141,(R (R (R Z1344 u19 19) u25 25) u59 59),(R (R (R Z1344 u19 19) u25 25) u59 59)⟩,(R u70 Z1950 70),Z2663⟩,⟨⟨Z527,Z3831,Z527,Z527⟩,Z1460,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2823⟩,⟨⟨(R u71 Z717 71),Z3983,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1586,Z2363,(R u121 Z3138 121)⟩,⟨⟨Z995,Z4056,Z995,Z995⟩,Z1774,Z2470,Z3309⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3661,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1375,Z4164,Z1375,Z1375⟩,(R u71 Z1993 71),Z2685⟩,⟨⟨(R u108 Z569 108),Z3880,(R u108 Z569 108),(R u108 Z569 108)⟩,Z1509,(R u108 Z2259 108),Z2878⟩,⟨⟨Z758,Z4001,Z758,Z758⟩,Z1620,Z2388,Z3198⟩,⟨⟨(R u71 Z1146 71),Z4075,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1806,Z2573,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3434,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1212,Z4099,Z1212,Z1212⟩,(R (R Z1874 u5 5) u33 33),Z2624⟩,⟨⟨(R u106 Z454 106),Z3757,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1395,Z2049,(R u53 Z2754 53)⟩,⟨⟨(R u6 Z641 6),Z3926,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1533,Z2306,Z2907⟩,⟨⟨(R Z895 u81 81),Z4024,(R Z895 u81 81),(R Z895 u81 81)⟩,(R u65 Z1681 65),Z2419,Z3246⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3563,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1301,Z4128,Z1301,Z1301⟩,(R u6 Z1921 6),Z2651⟩,⟨⟨Z504,Z3792,Z504,Z504⟩,Z1417,(R u108 (R u106 Z2144 106) 108),(R Z2801 u117 117)⟩,⟨⟨(R u70 Z679 70),Z3962,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1571,Z2332,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R Z976 u19 19),Z4042,(R Z976 u19 19),(R Z976 u19 19)⟩,Z1731,(R Z2457 u44 44),Z3297⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3620,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R (R Z1348 u19 19) u25 25) u59 59),Z4146,(R (R (R Z1348 u19 19) u25 25) u59 59),(R (R (R Z1348 u19 19) u25 25) u59 59)⟩,(R u7 Z1962 7),Z2667⟩,⟨⟨(R Z549 u44 44),Z3859,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1476 u85 85),(R u108 Z2201 108),Z2840⟩,⟨⟨(R u71 Z726 71),(R Z3987 u29 29),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1601,(R u106 Z2368 106),(R Z3155 u117 117)⟩,⟨⟨Z1001,Z4061,Z1001,Z1001⟩,Z1783,(R u108 Z2478 108),Z3313⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3690,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1379,(R u71 Z2000 71),Z2689⟩,⟨⟨Z607,Z3884,Z607,Z607⟩,Z1513,(R u108 (R u106 Z2263 106) 108),(R Z2883 u64 64)⟩,⟨⟨Z769,Z4007,Z769,Z769⟩,Z1624,Z2394,(R Z3205 u122 122)⟩,⟨⟨(R Z1158 u85 85),(R Z4080 u29 29),(R Z1158 u85 85),(R Z1158 u85 85)⟩,(R Z1824 u44 44),Z2580,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3446,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1249 121),Z4104,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1889,Z2633⟩,⟨⟨(R u106 Z463 106),Z3761,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1405,Z2061,(R u53 Z2759 53)⟩,⟨⟨(R u6 Z650 6),Z3936,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1544,Z2312,Z2911⟩,⟨⟨Z933,Z4029,Z933,Z933⟩,Z1687,Z2424,Z3257⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3575,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1309,Z4132,Z1309,Z1309⟩,(R u70 Z1935 70),Z2655⟩,⟨⟨Z513,Z3806,Z513,Z513⟩,Z1421,(R u106 Z2150 106),Z2806⟩,⟨⟨(R u7 Z691 7),Z3972,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1576,(R Z2354 u42 42),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z980,Z4047,Z980,Z980⟩,Z1746,(R (R Z2461 u44 44) u64 64),Z3301⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3642,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1356,Z4151,Z1356,Z1356⟩,(R u7 Z1971 7),Z2677⟩,⟨⟨(R Z553 u44 44),Z3863,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1480 u85 85),(R Z2222 u123 123),(R Z2853 u117 117)⟩,⟨⟨(R u71 Z732 71),Z3991,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1611 u64 64),(R u106 Z2374 106),(R u58 Z3177 58)⟩,⟨⟨(R u70 Z1097 70),Z4065,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1794,(R u121 Z2522 121),Z3320⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3718,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1383,Z2005,Z2693⟩,⟨⟨Z613,Z3901,Z613,Z613⟩,Z1518,(R u108 Z2267 108),Z2887⟩,⟨⟨Z781,Z4011,Z781,Z781⟩,Z1631,Z2399,(R Z3210 u122 122)⟩,⟨⟨(R (R Z1186 u22 22) u23 23),(R Z4084 u29 29),(R (R Z1186 u22 22) u23 23),(R (R Z1186 u22 22) u23 23)⟩,Z1828,(R Z2589 u122 122),Z3382⟩⟩⟩,⟨⟨⟨⟨Z161,Z3472,Z161,Z161⟩,⟨(R u121 Z1261 121),Z4109,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R (R Z1904 u69 69) u117 117),(R Z2642 u123 123)⟩,⟨⟨Z480,Z3775,Z480,Z480⟩,Z1409,(R u121 (R u106 Z2096 106) 121),Z2790⟩,⟨⟨(R u70 Z664 70),Z3944,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1562,Z2323,(R u121 Z2942 121)⟩,⟨⟨(R Z948 u81 81),Z4033,(R Z948 u81 81),(R Z948 u81 81)⟩,(R (R (R Z1718 u2 2) u33 33) u42 42),Z2430,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3602,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1319 u122 122),Z4137,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1944 70),Z2659⟩,⟨⟨Z522,Z3827,Z522,Z522⟩,Z1425,(R u108 (R u106 Z2158 106) 108),Z2811⟩,⟨⟨(R u7 Z703 7),Z3979,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1582,Z2359,(R u108 Z3098 108)⟩,⟨⟨Z986,Z4051,Z986,Z986⟩,Z1763,(R u108 Z2466 108),Z3305⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3654,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1371 u123 123),Z4156,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1978 7),Z2681⟩,⟨⟨(R u108 Z563 108),Z3875,(R u108 Z563 108),(R u108 Z563 108)⟩,Z1497,(R u108 (R u106 Z2253 106) 108),(R Z2858 u117 117)⟩,⟨⟨Z749,Z3997,Z749,Z749⟩,Z1616,Z2384,Z3188⟩,⟨⟨(R u70 Z1103 70),Z4070,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1798,(R (R Z2564 u18 18) u49 49),Z3337⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3724,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1387,Z2019,Z2697⟩,⟨⟨Z622,Z3908,Z622,Z622⟩,Z1523,Z2276,Z2894⟩,⟨⟨Z789,Z4015,Z789,Z789⟩,Z1637,Z2410,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z1194,(R Z4089 u29 29),Z1194,Z1194⟩,(R u108 Z1836 108),Z2594,Z3388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477945 ok2477945)
