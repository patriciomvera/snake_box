import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s1872515 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138555109113976) (lf 286739) (lf 286739)) (lf 35737953558553) (lf 68725718556749) (lf 3350935)) (node (lf 1220629) (lf 69823216705591) (lf 57731273498665) (lf 12214902838)) (node (lf 10671579287) (lf 118211393151171) (lf 132507192074449) (lf 100066832859176)) (node (lf 10994736874783114616866) (lf 1531272257522401300) (lf 70927023743041) (lf 136352327729216))) (node (node (lf 1122437) (lf 101717107875993) (lf 123710025195735) (lf 3391829)) (node (lf 1237015) (lf 1581121) (lf 1117024664621449384) (lf 16644087928)) (node (lf 8265006124671624773776) (lf 8560262138234951729288) (lf 843863) (lf 105565196386356)) (node (lf 4228243499) (lf 122060287959190) (lf 141304224751809) (lf 125358553464916))) (node (node (lf 9887797121271134814212) (lf 1414163272302936090) (lf 106390194929471084095537184) (lf 3506533)) (node (lf 88520954929301) (lf 9445602263833815416992) (lf 68727060930661) (lf 835591)) (node (lf 99517413531813) (lf 15906480325) (lf 2072811) (lf 117659958689846)) (node (lf 62126769446957) (lf 66526426865689) (lf 3195149) (lf 15034171488))) (node (node (lf 1433759) (lf 106115557138605) (lf 1876069) (lf 3187075)) (node (lf 6241624093) (lf 125908377182403) (lf 62129856897071) (lf 100065759117336)) (node (lf 26940786647049) (lf 53331750412361) (lf 17249050845) (lf 125356808634426)) (node (lf 101167217803412) (lf 136903762026697) (lf 3473689) (lf 131956697071716)))) (node (node (node (lf 1335429) (lf 66524816023605) (lf 139103053766869) (lf 3506497)) (node (lf 46731190542357) (lf 140200686117051) (lf 62129454227529) (lf 13422862408)) (node (lf 14966841503) (lf 99135754527523827993837576) (lf 141303419347153) (lf 116559507521576)) (node (lf 3020251173) (lf 119311307415701) (lf 70926889590849) (lf 117661166649416))) (node (node (lf 188423) (lf 106115288703129) (lf 123710025162911) (lf 3539285)) (node (lf 118208171548823) (lf 96718788228421268019740704) (lf 1925227) (lf 10201653272)) (node (lf 11476983971) (lf 120410282221763) (lf 13872528070709319761976) (lf 14631206964)) (node (lf 12819243183) (lf 53332287348821) (lf 9482770506747171700960) (lf 136353669906516))) (node (node (lf 1417373) (lf 68723839311931) (lf 141302345490653) (lf 3457387)) (node (lf 119307280490633) (lf 13624729795) (lf 110016382146554406048989228) (lf 16644104312)) (node (lf 8412490009117514285188) (lf 7449862223) (lf 2089179) (lf 12214648886)) (node (lf 106114751766697) (lf 66526426767385) (lf 3326221) (lf 16107913328))) (node (node (lf 401425) (lf 9298023808194401697964) (lf 13134568226422339960868) (lf 3441021)) (node (lf 10805813397) (lf 7822338331541218279556) (lf 140203907735727) (lf 116558433779736)) (node (lf 89464347826477860678565896) (lf 62128917192781) (lf 14093889002892771967038) (lf 136351925076026)) (node (lf 105015777091735) (lf 136904298930329) (lf 3309861) (lf 15704342630)))) (node (node (node (lf 1597575) (lf 35737953443865) (lf 123709890928797) (lf 3408201)) (node (lf 117108257235091) (lf 105015911309487) (lf 136905372803301) (lf 1785989)) (node (lf 53330676293663) (lf 128107132035271) (lf 9445818463007429755056) (lf 125355600674856)) (node (lf 11879686315) (lf 118761551593620) (lf 70926621089857) (lf 13422608456))) (node (node (lf 1630343) (lf 136901614280857) (lf 140202699579599) (lf 3440993)) (node (lf 6715326495144419672198) (lf 141300197744817) (lf 1941613) (lf 12886007872)) (node (lf 29140078370853) (lf 7315628109) (lf 136904835801273) (lf 128654940913716)) (node (lf 12819226791) (lf 53332287348809) (lf 3195139) (lf 123159664394326))) (node (node (lf 253969) (lf 68723839311925) (lf 141302345474257) (lf 3441009)) (node (lf 7969822190145161576584) (lf 55531042021443) (lf 9298240007368016167116) (lf 1785873)) (node (lf 56628540153895) (lf 16040730831) (lf 1794235) (lf 138550679928886)) (node (lf 1482805) (lf 119311441764505) (lf 3260687) (lf 125359358771296))) (node (node (lf 1450129) (lf 1564735) (lf 129757943210148) (lf 3383707)) (node (lf 14832345237) (lf 8412670172896167501956) (lf 1080995317913600174) (lf 125354526933016)) (node (lf 128104447402121) (lf 8265082710607389065360) (lf 70927023841401) (lf 116561118134336)) (node (lf 101167352037526) (lf 14967070923) (lf 3309867) (lf 17046683750)))) (node (node (node (lf 873787397950718084) (lf 136901614297269) (lf 1826911) (lf 3539273)) (node (lf 117110136348821) (lf 9371810785588751548590) (lf 136905372803241) (lf 835589)) (node (lf 123708011454623) (lf 128107668906181) (lf 991287) (lf 138549740404776)) (node (lf 15906218149) (lf 122610110881943) (lf 141304358969569) (lf 139651399532616))) (node (node (lf 7379454313395251101828) (lf 136901614182553) (lf 1843297) (lf 3375461)) (node (lf 48930482233353) (lf 9445602264933595545776) (lf 68726792478821) (lf 1785863)) (node (lf 99517145063587) (lf 14027432133) (lf 136904768684216) (lf 139650057355316)) (node (lf 62125695688745) (lf 66526426882073) (lf 3482023) (lf 131955757547606))) (node (node (lf 9961593105864873607174) (lf 68723570810909) (lf 9445746397716005191840) (lf 3539313)) (node (lf 120407060603027) (lf 97926090784102505085681668) (lf 62129856929895) (lf 17046683665)) (node (lf 783718705347707014) (lf 16040714439) (lf 1711438235534458940) (lf 116560715481146)) (node (lf 1387141674136010772) (lf 136903762043081) (lf 3227927) (lf 138553498501216))) (node (node (lf 10134659219) (lf 69823350956091) (lf 61029808136231) (lf 1187973)) (node (lf 10805829787) (lf 56630151028807) (lf 111225898279995991999184944) (lf 136349643374616)) (node (lf 8560118005452542083208) (lf 1744981) (lf 70927023808625) (lf 125357211287616)) (node (lf 35737953558581) (lf 68725987057749) (lf 3506485) (lf 139653681234026))))) (node (node (node (node (node (lf 548899) (lf 139654620758136) (lf 548899) (lf 548899)) (lf 31339772715033) (lf 12839366271999003951132) (lf 3408193)) (node (lf 29138736029715) (lf 69823216705583) (lf 62129454243913) (lf 12483338298)) (node (lf 12819095707) (lf 927851487757353094) (lf 132507192074417) (lf 102265856147496)) (node (lf 1053937981860438178) (lf 12544200349672429617172) (lf 70927023611969) (lf 138551351017536))) (node (node (lf 1220741) (lf 136901614297257) (lf 123710025195727) (lf 3424597)) (node (lf 47832447000599) (lf 96718788228421268288241712) (lf 1080992018976014504) (lf 16912523388)) (node (lf 2885984291) (lf 8560262142083443753096) (lf 843831) (lf 109963242962996)) (node (lf 4228243495) (lf 118761685827734) (lf 141303956250849) (lf 14227914836))) (node (node (lf 1286277) (lf 855787295844155546) (lf 106390194929471084095471648) (lf 3539301)) (node (lf 101715094462613) (lf 5033730115) (lf 68727060930605) (lf 1106022)) (node (lf 125905692598437) (lf 15906611405) (lf 2072795) (lf 14631223350)) (node (lf 62126769446953) (lf 66526963769417) (lf 3244301) (lf 15302606948))) (node (node (lf 1695903) (lf 106115557138589) (lf 1603340847951945796) (lf 3219847)) (node (lf 10805813403) (lf 117111747322053) (lf 69826572574799) (lf 102264782405656)) (node (lf 89464347826477860678582308) (lf 62128917192783) (lf 141304224522429) (lf 12483084346)) (node (lf 103366241058964) (lf 119311307448473) (lf 3490073) (lf 136354743648356)))) (node (node (node (lf 1597573) (lf 31339638497305) (lf 121510733455517) (lf 3522881)) (node (lf 46732801155093) (lf 106115691372719) (lf 62129454227497) (lf 14228168788)) (node (lf 1318945) (lf 99135754527527676485877768) (lf 141303419314353) (lf 117659019165736)) (node (lf 7315234859) (lf 121510330671253) (lf 70926889525345) (lf 14631370824))) (node (node (lf 1122439) (lf 136902151184565) (lf 122610245099727) (lf 3277149)) (node (lf 118209782161559) (lf 96718788228420168508112928) (lf 1630363545496281162) (lf 11275395112)) (node (lf 93469629776035) (lf 1053955576194228418) (lf 141303956185305) (lf 123157382692916)) (node (lf 16040468655) (lf 48934106603593) (lf 9482770506747171569856) (lf 138552693194836))) (node (node (lf 1679517) (lf 68723570860085) (lf 123710025179345) (lf 3342701)) (node (lf 119307817394313) (lf 111063963566275) (lf 130307900350669) (lf 16912539772)) (node (lf 8412526040113556504708) (lf 14027448523) (lf 2089147) (lf 128655075131446)) (node (lf 132504104607913) (lf 123709622509781) (lf 3162383) (lf 16644784248))) (node (node (lf 663569) (lf 9298023808194401697948) (lf 130307766132933) (lf 3473789)) (node (lf 12684894365) (lf 8412634141899923931268) (lf 140203773485231) (lf 117657945423896)) (node (lf 128104447402149) (lf 62128917192777) (lf 17249067231) (lf 138550948364346)) (node (lf 105015642742935) (lf 136903761928345) (lf 3408169) (lf 16107044966)))) (node (node (node (lf 1335443) (lf 106115288719541) (lf 139103053717709) (lf 3424585)) (node (lf 117108525670547) (lf 140200551833775) (lf 136904835899593) (lf 15033475168)) (node (lf 35736342732825) (lf 128107668906183) (lf 1040505) (lf 11275124776)) (node (lf 11611234469) (lf 120960574849172) (lf 70926084087873) (lf 128656283091016))) (node (node (lf 40134926082057) (lf 106115288604825) (lf 140202699579551) (lf 3473761)) (node (lf 7895918115861830975622) (lf 141300197728433) (lf 62129722712165) (lf 13422878792)) (node (lf 55528357437477) (lf 14027432139) (lf 140754200363224) (lf 131953475846196)) (node (lf 16040583343) (lf 66526963769431) (lf 3219847) (lf 125358687682646))) (node (node (lf 385041) (lf 68723839311917) (lf 141302345474209) (lf 3457393)) (node (lf 7969822190145161560200) (lf 46734412161093) (lf 9298240007368016167084) (lf 1786001)) (node (lf 100616656707747) (lf 13893198023) (lf 1144052859522465978) (lf 139650191573046)) (node (lf 1387141674337476644) (lf 123709622509769) (lf 3227925) (lf 15033221216))) (node (node (lf 1712273) (lf 35738356244535) (lf 127558718357668) (lf 3408255)) (node (lf 14832607389) (lf 1630279) (lf 1974385) (lf 10201382936)) (node (lf 128105521160357) (lf 8855378520966094717072) (lf 70927023841393) (lf 117660629778496)) (node (lf 855785096552431766) (lf 14967070875) (lf 3391797) (lf 131957099724906)))) (node (node (node (lf 172037) (lf 106115288719529) (lf 53332690001999) (lf 3162443)) (node (lf 6641530511650192507012) (lf 9371810785588751548574) (lf 132506789159081) (lf 1089638)) (node (lf 123708011454617) (lf 119310502109321) (lf 1040487) (lf 139649252048936)) (node (lf 15906349229) (lf 119311441649815) (lf 141304358969537) (lf 117661971955796))) (node (node (lf 237585) (lf 1531963) (lf 53332555800609) (lf 3391845)) (node (lf 84628054252200188107210772) (lf 9445602264933595545760) (lf 59930565189709) (lf 1785991)) (node (lf 125905424130211) (lf 14832771277) (lf 1153058409375531192) (lf 102266795671606)) (node (lf 62126769446959) (lf 53332287332425) (lf 3514795) (lf 136353804124246))) (node (node (lf 1302663) (lf 106115557187765) (lf 9445746397716005126304) (lf 3252619)) (node (lf 837756402579759250) (lf 117111478853827) (lf 69826572574827) (lf 17046839422)) (node (lf 819750800901554310) (lf 16040845519) (lf 1711438235534327868) (lf 117660227125306)) (node (lf 11363464596172608667668) (lf 136903762043033) (lf 3277079) (lf 139653010145376))) (node (node (lf 10403094675) (lf 35738356211759) (lf 1908841) (lf 10201636888)) (node (lf 10805829783) (lf 56630687899719) (lf 111225898279995991998988336) (lf 138548666662936)) (node (lf 8560118009301034123400) (lf 51133264076869) (lf 70927023808609) (lf 12885737536)) (node (lf 31339772813353) (lf 53332555767837) (lf 3522869) (lf 136355548954736))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139654889193596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35737953542185) (lf 123709890978005) (lf 3440961)) (node (lf 46732801122323) (lf 69823216705567) (lf 62129454243881) (lf 12885426181)) (node (lf 12819095703) (lf 1646665) (lf 141303419347177) (lf 105564391079976)) (node (lf 1053944579064430763) (lf 121510599237829) (lf 70926889590897) (lf 139650862661696))) (node (node (lf 1351813) (lf 136901614297241) (lf 123710025162959) (lf 3473749)) (node (lf 84023517546408279781031942) (lf 96718788228421268288241696) (lf 1117024664621220008) (lf 17046683653)) (node (lf 11208532131) (lf 1486230763086635074) (lf 712759) (lf 116560312827956)) (node (lf 11879702699) (lf 122060220711062) (lf 141303956250817) (lf 128657088397396))) (node (node (lf 1417349) (lf 1548349) (lf 106390194929471083827036192) (lf 3359083)) (node (lf 101715631349911) (lf 13356277955) (lf 68726792429645) (lf 15704580202)) (node (lf 125906229469349) (lf 6376005711) (lf 2072763) (lf 123157516910646)) (node (lf 106114751783081) (lf 53332287234073) (lf 3260685) (lf 1785958))) (node (node (lf 1695919) (lf 139100905971885) (lf 1603340847951945764) (lf 3391869)) (node (lf 10537361557) (lf 125908377215173) (lf 69826438324327) (lf 105563317338136)) (node (lf 89464347826474012186542088) (lf 53331750395977) (lf 1153060608667254972) (lf 128655343566906)) (node (lf 846777897163456660) (lf 136903762026649) (lf 3522841) (lf 138553766936676)))) (node (node (node (lf 1204359) (lf 66524279119913) (lf 123709890928845) (lf 3547567)) (node (lf 46732801187861) (lf 106115691372703) (lf 57731139051561) (lf 14362386518)) (node (lf 35736342749209) (lf 99135754527527676485861384) (lf 9445818464107210014896) (lf 14631108648)) (node (lf 4094042157) (lf 120960776315076) (lf 70926889525313) (lf 123158724870216))) (node (node (lf 1237127) (lf 101716973658265) (lf 140202699612375) (lf 3318163)) (node (lf 118209782145171) (lf 141300197744829) (lf 1630363545496281130) (lf 12080701492)) (node (lf 1351717) (lf 5167996997) (lf 141303956185273) (lf 125356405981236)) (node (lf 11745452199) (lf 66526426882133) (lf 9482770506746634698944) (lf 139652204838996))) (node (node (lf 1679533) (lf 68723570860077) (lf 141302345490649) (lf 3285391)) (node (lf 6789122479188201341064) (lf 1613893) (lf 132507057823949) (lf 17046683655)) (node (lf 8412526040113757855876) (lf 14027448519) (lf 1925339) (lf 131953610063926)) (node (lf 8855234388183685070992) (lf 119311441764553) (lf 3211535) (lf 16913219708))) (node (node (lf 1187977) (lf 9298023808194401632412) (lf 128108474179749) (lf 3506557)) (node (lf 14832378013) (lf 8412670170696942895236) (lf 1144046262788374734) (lf 14630977560)) (node (lf 128104984289447) (lf 132505178579145) (lf 1153061708313116862) (lf 139650460008506)) (node (lf 104465954168998) (lf 9150593986187708924056) (lf 3424553) (lf 16643981414)))) (node (node (node (lf 1597587) (lf 101717107974313) (lf 139103053717661) (lf 3457353)) (node (lf 117110136283283) (lf 140200551833759) (lf 136904835899561) (lf 15301640197)) (node (lf 53330676293661) (lf 128106595147913) (lf 991335) (lf 128654135607336)) (node (lf 12685025453) (lf 990910679573102740) (lf 141304359002361) (lf 131954818023496))) (node (node (lf 6198790635083801870468) (lf 136902151184553) (lf 9371954918371161129118) (lf 3490145)) (node (lf 7896026205551422750854) (lf 141300197695649) (lf 68727060930667) (lf 14228185172)) (node (lf 55528894308389) (lf 13758980293) (lf 140754200363192) (lf 136351522422836)) (node (lf 1450033) (lf 53332287348761) (lf 3416479) (lf 14362132566))) (node (node (lf 647185) (lf 68723839311901) (lf 9445746397716005191888) (lf 3482023)) (node (lf 1269787) (lf 55531042054213) (lf 9298240007368015970476) (lf 835601)) (node (lf 100617059377319) (lf 14966972619) (lf 2072701) (lf 105565599039546)) (node (lf 1387141674337476628) (lf 136904298930391) (lf 3277077) (lf 131956428636256))) (node (node (lf 1543675923) (lf 35738356244527) (lf 129757741613220) (lf 3539327)) (node (lf 6375612447) (lf 56629748359235) (lf 62129856946257) (lf 128653061865496)) (node (lf 128104447385737) (lf 8855446076609906966672) (lf 70927023841377) (lf 14631305280)) (node (lf 104465886920854) (lf 999920078253801626) (lf 3424565) (lf 136355146301546)))) (node (node (node (lf 303109) (lf 106115288719513) (lf 69825498701911) (lf 3195211)) (node (lf 7822122132367603810436) (lf 9371810785588751483038) (lf 136904835670185) (lf 15704563818)) (node (lf 7084274890716363292816) (lf 128106595131529) (lf 1040471) (lf 100067638165556)) (node (lf 8707709976289488486564) (lf 122609976533143) (lf 141304224751857) (lf 14631469140))) (node (node (lf 368657) (lf 1414164371881812010) (lf 53332555735073) (lf 3424613)) (node (lf 84628054252200188107210760) (lf 9445602264933595480224) (lf 68726792478797) (lf 15033491552)) (node (lf 99517413499043) (lf 15906513101) (lf 1153058409375531192) (lf 105565330604086)) (node (lf 35737416605737) (lf 53332287332377) (lf 3547567) (lf 138552827412566))) (node (node (lf 1433735) (lf 103916399665325) (lf 9445746397715736690848) (lf 3408249)) (node (lf 981871590655615122) (lf 125907571876035) (lf 69826572574823) (lf 92369177608216)) (node (lf 1384489) (lf 8781650092566125297862) (lf 1711436585126035516) (lf 14631256122)) (node (lf 103366442524836) (lf 123709622493385) (lf 3408153) (lf 15301656676))) (node (node (lf 10403111059) (lf 35738356211743) (lf 62129454243941) (lf 11275378728)) (node (lf 12819112095) (lf 118210990497987) (lf 111225898279995991730552880) (lf 139648178307096)) (node (lf 8560118009301034107016) (lf 1531274456747122756) (lf 70927023808577) (lf 128655746220096)) (node (lf 31339772813337) (lf 68725987057741) (lf 3391803) (lf 138554572243056))))) (node (node (node (node (lf 1204357) (lf 35737953542169) (lf 121510733455565) (lf 3473729)) (node (lf 29139004497941) (lf 106115691405495) (lf 57731273269289) (lf 12885991488)) (node (lf 14966579351) (lf 99135754527527676485877828) (lf 132507057856721) (lf 109962437656616)) (node (lf 3288703019) (lf 121510599237781) (lf 70926889590881) (lf 116561655005256))) (node (node (lf 1613957) (lf 106115288703145) (lf 140202833862871) (lf 3490133)) (node (lf 100615582834835) (lf 96718788228421268288176160) (lf 9150666052578913616040) (lf 17046741118)) (node (lf 11476967587) (lf 120410416455883) (lf 2039929) (lf 117659824472116)) (node (lf 11879702695) (lf 1777753) (lf 141303956119745) (lf 131955623329876))) (node (node (lf 1679493) (lf 35738222026805) (lf 106390194929469984315408416) (lf 3391851)) (node (lf 101715094446217) (lf 13624713411) (lf 68726792429613) (lf 16107233392)) (node (lf 125906229502117) (lf 6375989319) (lf 2089195) (lf 125356540198966)) (node (lf 132504104607919) (lf 66526963769369) (lf 3293453) (lf 15705260138))) (node (node (lf 927837191354318982) (lf 139100905971869) (lf 1603338648727093284) (lf 3416479)) (node (lf 12684861595) (lf 125908377247941) (lf 140203907735759) (lf 109961363914776)) (node (lf 89464347826477860678582280) (lf 62127843418185) (lf 2089087) (lf 131953878499386)) (node (lf 1499191) (lf 136904298930377) (lf 3162395) (lf 139653278580836)))) (node (node (node (lf 1335431) (lf 66524279119897) (lf 139103322218709) (lf 3178821)) (node (lf 83418980732527781374738436) (lf 140200686117047) (lf 62129453998121) (lf 1785861)) (node (lf 53328528793625) (lf 128106595147973) (lf 9445818464107209818288) (lf 123156577386536)) (node (lf 7315234853) (lf 120960776315028) (lf 70926889394241) (lf 125357748158536))) (node (node (lf 1368199) (lf 136901614280873) (lf 122610245099679) (lf 3408225)) (node (lf 118209782210711) (lf 106115691389089) (lf 1071986469458493610) (lf 12483354682)) (node (lf 29139809902627) (lf 6241755205) (lf 141303956054201) (lf 12080431156)) (node (lf 12819226795) (lf 48934106603545) (lf 3162371) (lf 14631485526))) (node (node (lf 918828892453732484) (lf 68723570860061) (lf 141302345474265) (lf 3408241)) (node (lf 7969822186296669536392) (lf 46734412128323) (lf 132507057823917) (lf 17046757502)) (node (lf 1368103) (lf 14966989007) (lf 1925307) (lf 136351656640566)) (node (lf 8855301943827497320592) (lf 136903762043093) (lf 3244303) (lf 17047437438))) (node (node (lf 1319057) (lf 9298010295745849426076) (lf 129757943210180) (lf 3539325)) (node (lf 12684861589) (lf 8412670172895966150788) (lf 1144046262788374702) (lf 123155503644696)) (node (lf 128105521160359) (lf 132506252353737) (lf 2105473) (lf 109964048269376)) (node (lf 104465954168982) (lf 14967087323) (lf 3506473) (lf 16912449638)))) (node (node (node (lf 1597603) (lf 101717107974297) (lf 9298167940976811278492) (lf 3490121)) (node (lf 117110136316053) (lf 7084410014100092207262) (lf 136905372803273) (lf 15301910628)) (node (lf 53330676293657) (lf 128107132035269) (lf 991319) (lf 131952670539816)) (node (lf 12684992677) (lf 1761367) (lf 141304358969585) (lf 136352864600136))) (node (node (lf 7379382255801213173892) (lf 136902151184537) (lf 9371954918370892693662) (lf 3514795)) (node (lf 1253401) (lf 7121298999747529801888) (lf 62129722712141) (lf 14362402902)) (node (lf 88255274378863047984037892) (lf 15906480331) (lf 140754200232120) (lf 138550545711156)) (node (lf 35737416622121) (lf 48934106505241) (lf 3449251) (lf 128657222615126))) (node (node (lf 385055) (lf 68723570810925) (lf 8302034753247350751392) (lf 3506545)) (node (lf 1270031589472165906) (lf 55531042086981) (lf 9298240007367613317292) (lf 1187942)) (node (lf 100617059360931) (lf 14966972615) (lf 1711438235534458972) (lf 109963645616186)) (node (lf 1387139475112755220) (lf 123709622509721) (lf 3211543) (lf 136354475212896))) (node (node (lf 1812111379) (lf 35738356244511) (lf 1062977070777794724) (lf 1106053)) (node (lf 6375596055) (lf 47834058006599) (lf 111225898279995991999184976) (lf 131951596797976)) (node (lf 6789194545579406164104) (lf 8855446076609772716176) (lf 70927023841345) (lf 123158187999296)) (node (lf 1515577) (lf 1810525) (lf 3473717) (lf 138554169589866)))) (node (node (node (lf 565253) (lf 136902151184567) (lf 53332690001951) (lf 3342667)) (node (lf 7822230220957683957892) (lf 9371806279240076607646) (lf 1117024664621449416) (lf 16107217008)) (node (lf 8264866511433774596240) (lf 7969930299079227113608) (lf 1040439) (lf 102266661453876)) (node (lf 3288719403) (lf 122060287959238) (lf 141304224751841) (lf 123159530176596))) (node (node (lf 630801) (lf 1414164371881811994) (lf 106390194929471084095537232) (lf 3457381)) (node (lf 84628054252200188107194376) (lf 9445602264933327044768) (lf 68726792478765) (lf 15301927012)) (node (lf 125906229436579) (lf 14832738501) (lf 2089213) (lf 109963377180726)) (node (lf 62125695672361) (lf 48933972287513) (lf 3178765) (lf 139652339056726))) (node (node (lf 1695879) (lf 103916399665309) (lf 9445746396616225063072) (lf 3449251)) (node (lf 6241361947) (lf 117111747289283) (lf 62129856897103) (lf 98966247473176)) (node (lf 31339370061861) (lf 1712209) (lf 14020102025498287898684) (lf 123157785346106)) (node (lf 103366442524820) (lf 136904298930389) (lf 3424537) (lf 128658162139236))) (node (node (lf 84672462880915) (lf 69823350956087) (lf 57731273498697) (lf 12080685108)) (node (lf 14966595743) (lf 118211393167559) (lf 111225898279994892218925104) (lf 98967321215016)) (node (lf 10994520702001000833058) (lf 1531274456747122708) (lf 70927023743073) (lf 131954281152576)) (node (lf 35737953558569) (lf 68725987057693) (lf 3522875) (lf 139654083887216))))))
set_option maxRecDepth 524288 in
private def p1872515 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x180635780188bff1aec00c405d80ba006202dc05b003100c60188018805f00bc00c405f80be0062016c02d00310106300804080b3193402c45c58c9a17122ecc65b0bb1174e32d85d28bfb198c30e45e58cce17f22e8c60d0bfd172630685e480b3174402c40418b9201022e1c5c3008117162e28040912f1234463488188fe228a1bbc48311c10b662c5890c826f08e4494408f8036023a052c01d026d00a601480a4803f007c16c41918926232a093c193024d01c6038819086eb00c44404373804e2262181c027112d0bb601883028073009c176402b805600e2039c07306ed0dc60398370839b01cc1ba418780e60dca04dc02301350276011809c813f008c04f411d80e20732037c06f023900d60158034806f00ac01b417f830e05fa08fc06f023d02c601680b0816700b405940b5805a02d2174c02705d1073e03881ce829b00940a6412180de04820adc02f02b50566017815885df009c17742eb804e0baa178c02705e1052e012814a829300940a448f9866a23e2482c907120909ae013826a925f125429c465f87aa14da0c8c191039d195608b82070549143628683510a21192632a86488c8f08d449145f58cbe17d2316c6670c8d172e2e5805884b30ffc12c855a8b8f010431685c6925b12d42ac45b1836a05f2269c4d309ed00162d88004925702040ea4929893a0fac29d4127824e052a493c49d07b214ea492c4b50f49248e24a85349243146c3d1491f8a421e6a48ec5a7093a14ea48dc51b0f59246627c84d38ab2133e429864e899b133c26644d189a2013426949178916230248ac9150a3e14943df49158e8214743a949138fe214743da429b820a042440a42998536018414c4415882a104c027491182120a72487c5970a6524361b584d9090612d427b490b87520df2484c1e103ba03bc04e49078a9215443b649058f9e152c3ae48139026009c23949038b1e20d2305c4990c152196432830890e300bc43849018046009c1c848ff87b2218a47ec6bb00cd11de248847691f70f3c1c74873826a23ec468466190e605922e5c6610b9523ee41681d291f30b1c19548f78f960f843c548f58a421eca41bc023004e0e4a419c37d106e119a23ec47d05aa0c1c419837c91e712e42ab48f188fa118a31ec65f059a18f423148ef89820b54476c55710ee0df2311c65f0c4516d627b85b50c9d23ae404846491d3197c31e45df8cbe177a473c59b0a6d23962d2886a91c7124429c48c589022312309c65f0c25238626088a887070b541c148df8ca6181a464c3b1119120d6128855a8ca71954329463787620bec1b583068c4f189c41a81d48b9f173c02c46358c6e18d246ec4b50aad236e259846491b312c423846658496156a2dac5b50cca155a46bc09701a52356429862e91a70894068488d81562232468c13508c9233e1ed888a8daf146c36b48cd8962118a465c3d90a7123261b5843e918f04d40e9882d1035231609a84669187070c0b348c1838613e245fc58b0aad22f616a837c8c1708bc29a45bd8b7a182a36dc6db0a921b4a27fc36b0b1613fa404c8090c7922ee10c81dc91730dac27b48b78b260dac27f48b587ee0b341c944bb8972156216bc4bb05ae118a459c08103c116c633185b08b83170402c48b181160e02457c247054916fe2df8040915b156c2dbc6690b6e17d40ea48ab81160dfa454c2d508c5229e12881d4914b022c0ea48a385aa118c41b837c913f04d444f88a1905a119244fc08b026a082c0eb461b8cc2186a135c2c7066a0bba134c26b009209a244ec33d067211ba44dc21b03d9226619f82e88f1322643c683d50f1122661ec83e70f61225e19f82ee9123224444b870709161e3a44bc48f09121c42448c8910fc122561058033017d224e3df83cf0f5922463ca848d0e2d223e4478791091a1c4a447c47f09021c1a446c3d10745185632a86148c7f12c4237414f829e07c22dcc63f0b7217dc0eb488b846214da444c1c302d1221e12d81dc910b092c11f488386d61112310c6210cce18ba440c2c5060521fe10c8538899b133402745ed8cbe17b243ec8790ab521ee172846e90f320242fa48779012188a43ac28703dd21ce31d85ea90e306c4033486f843214da436c5f30c0521ae11585368be7199c2f9486988420e82433c2f306112196308863b8cce18ea2f1c6370bc5218e24b85328bcf19842f34861893a20ba42fc4c108fa119242ec2e7009d216e10c81ee90b309242ad4857846a14d242ac1270305214e333866490a30f542d38532909f0f3c29c484d879e14da425c21f051e07ba424c3cf0a65211e1ec8532908b0f5421383a0908710bc1d245fb8b7a17ea420c235039605ea41fc6670be6075a41ec21503e116ee2dd86269077168429b4839870220de31f86550c4920d631b85f890671844418c6670c4120be1178538905b17342fb482b843e14d2414c21f0a6d185e2dd8616904f0f8429948258b4a14d2411c3cd0745208610c81f0903f168c299481d8496074a40dc2d508cd20662cc83e90a6d205e130804e902b0f3c1d0417f833e05fa307c61b0cc2183a409c47308e20d0417444ad896612b2338c4b9095519163388644902309442bb85588b9b16e431f45c18b9a16ce02085b30b8116be00280410b5e19842df480f8982203612885589017173402c48098b6e19a2403c0970721) (ReplayFast.packedGroup 6 0x287e2a28600861b022c1864a1b87ce14ca503c3e9143528062d284970a75206e09a881a8b6f16dc2ac49618932281a30ec69700160024003869d09721872119c23302350f4e013802106de0f4c19145ff8bfe009c011840907251a063408961140128762a185fe943708dc08d4a198016002400383d507d20f9c346865b0d120b541c049bb8016002400386ad07be26ea08dc0230042046a50bc2c3064928561e4867e92c3002c00480070a9217fa13bc27712c1284e0aa828b03e528460038009001617fa507c5150c99283628986a6940f00840128a0694170dbc19145178a2e1a32504c9f50d5d281e0e5817c80cf13a42738066940b0f54501c5a710d5280628f86a6815302a4090430d826a0c340eb49ff808a0084012817902fa069c0e748c58016002400384990c9a231430649fd847214da4fdc59913f31a9c4fbc51b0d3527d6011802112ed27ce0058009000e27a222dc45b0a56115a4f8c9f10d4d27b624889ed0d2d1af60e186bc93e3146c32648ab81a6033c07d81208c43045c455862108812356128844711aa157a4f7c49d0a7127b60058009000e126424b860d112e1a224f5c51d0d4d27a6290864c93cf03fc09049e587960e3a4f1c2310c4f025c0ef4267892e0c8a132c26504ce013a1c0c3af0116189c1c049e1875e22aa4efc14508e1277609a89d693b7122c26d8463122e276631d864e84ab095408982aa93af23a423249d581fe01ba00fc32d003d095e12b84c70ab1274e10c81ec92ff166c4ad40838106075249cc5a512fd21761c7839101e6217240bc939102d274600780110059046e08d80d2939f0e8c1ab8374939b0f7c41449cb905a18aa4e4c0790135062609181890301236609688d8938f169c47e49c58b4e20a22e8c5d10cdd270e03180b2914b081c45249c191f60e4420689bf861e26f616282ea91b710141c7406b891604d446d406980d601a427e49bb8046009c345840f072926e6207838e936f193c27b49b58d7e1f0a4d9c211131126c61ff824f0ab526be12684c30ab126b646a85569357084408b82a893530b1c19a82ea930b09e44c249a789260b9423940f5887e03d42234969825a25a24d2c5430f9d0f361e6838c8d6f0fac35b49a388e211d424982e890f321e433249a1841622920dfc1bf098613e24cfc47b0a71265e40a88fb00f2265a4cec66511aa10fa1b4c06b06d12596103896491a702ac1ed88d2929309e4123894893370d340e6499987c225d24cbc3cf11f60e344c7809b058a0fd4025854d06a60caa4cac279096f091c32a436786ce12dc27b499380660c224c8c15703d9263e072807b013526362f286029317177c318418b849a15640c5823c85ef0d8417b830a931309e44c3c249130b045c152498387f21e72315c48108cd100e20185c50c552606007869092a30ff44a8497f892220aa4bec361088925ee04088fa92f30f3c1f286ea92ef02ac067497585ca0e322d7c12f0b5d25ce170838c8bfb0f6c4aa40058b9600144054089811202fa167c2f3060d00162df82cf000910f619285fd10150c362fc85e30b7617dc30a808b077a00cc16a88bd112a10f41864971859a11ca4b2c24712c925be1f5896692db189c1bf496b87b6250a167c2cf06f925a6166847492cf124c299495b846e256a0dcc4f909ee06e41b44965811619544b1c86d03a9258612381110549257e008800d005d2576019830c92b70f6c29b481b891a206a4acc3bd11551b5636a86c10b81255e1e8895581560e824a9c24703a925461b2843e929f02ac0f7494d83861ad24a5c491128e0dac3f546758b7a19d24a4c1c3040a0a8a4a3c4930f2114f611b853c85070a1414185c0928b0f944a1c2250a6d23f61f289428da71b4c47e4943846e14da4a0c51d0f5d24fe3f3851d0f6524f61128534927714fc3de46bf848e1afa20ec7cf0f8210743d7436986d20d8c2e049398132098c0ef45198a2614643a9493781fe047a49ac031005a0e8a37bc6f70de60b6437349338a3e24c628d8748921b2434494c7f909721f9a486c4630fcd238625c8462918f092425d461d88c61872439c8730fe612e43f048a38fe2226629187528f2f018421b43c9804a008c0f043c780be016c21b43c3820e02ca036c06d078e0f0c1e486ee878f1e341e386e680db1f5c37c83c50f2d00ae036802a90e712d426087de901f0e44078838c8d5302b40f743b38d520ecc35746c580261b12367c24b09821b1c43c85588d97012c06d46c98dbe089438e46c7826a2072362c0950d8707840ef819702911afe102813503a51af613981ff05451aee1f086b7892614e235ac11704220aaa359c48110e5197e2cc865e8d63163440740198d3e0062357c68d0d6d1ab634586b48d571a1c35846a38d461aca354c6930d5d1a4635086ac8cf31a9c35546778d3a1aa2333c6890ccd198e33f86628cb719ec32d464d8d36193230ec6970c39183633e860c8c031a0c30045ff8d2217fa033c67900cd049e012812680e30694038402b804200aa01ac021006900de010803680cf19dc03340118022019a007c00f00cd0036006806680331b1c00c46b78d6e006235ac6b500311ac635880188d671b2c00c46af8d7a0062356c6c900311aae36780188d531b1400c46678d660062331c6ad0031196e35480188c9b1b0c00c461d8d7e0062306c6ab0031)) (q (ReplayFast.packedGroup 6 0x199c350869307a602e441486aa8173002c0048007003200942c68581008f289c35140258d02002c0048007004a0e9c023867f0172086410b86910cb60f0448086ac81732854023c025074e002c0048007017207dc10486a1041e19ec023868b07720dec333869302361a1c102867d093612744ff420f841e1a3410486a10d02002c0048007040e0ebc1da86ab0d5a1a4c119c5a71399083e10486a103ee0e9c0058009000e2894066868b0cb60ee41bd820b040e199c349867d123a1aaa104c1f7074e1a040118021001600240038209041a083c355867d0cf625dc11940b98d36002c00480070a1616a401283a70d02002c004800706f61a4c05c867d044619341dc8667093612744ff865f0a750dee340800b0012001c1de83a90cf61abc11280cc817300941d380b906f50ee61d386810016002400383bf0756282433d437b93f614da05cc0270d2e04d42d480250d02002c0048007044a087c32d8687077e0ebc04586670d5e19341dc84810bd6180c2dc862b06f6075c2fc85f50b7619a450f8a230d46167c47f8019038605a405c82aa8b5300940058009000e145e0b686ac86df21e440e416d874e2402012c0250d35058e16a8839103500960058009000e1a040b680250446142a099c1bd0266058a133c36f04cd0ee60138697026a20fa012ca110aa21a040058009000e18340b680250cfe086428540258a2e1a1c34180270d2e0094294851b07721a9a17ac03305e914a612386b287671a040048061015e0eca28bc00b0012001c0b68681043e142e28a86908773009c34b800b0012001c2a3853f0d3a12e4351416d93d200940058009000e05b428589f70d4e0ee44f5800b0012001c30680270d2e0f2433181eb092e00643678600877327a44fb86a702da0ee4350849d1466215a285c00b0012001c51c86a282db009c34b868902da1a2c16a802513f211ec0058009000e22c434885290cba18ec28986a70a7e151c30e86a282db00944fc847b0016002400388b10d2214a432e85f310a627a43408517148624041e5800b000e00244f883c90d02010c0f780af023e05b42ff85550a1609142ad83f7106d142e15d82b70a1616a20b6c68103da0024003800b0cc6009c34b80450086152c29f816d0d0527c64f886808a2f002c00480071162145a0b6c6a304de1b1c15b816d0cf922c64fc868913d2002c0048007140e19dc52286ac8cef1a4c01386970012001c00583c90cc611ec16a86770c1a22c432085bb06fa0fe450e48b1804e206c34b4677804e1a5c16a86930012001c00589610c9a00641b58677004e1a5c16a8009000e002c1e486630c8216ec30b830705f61abc06688b10cb5281e01386970012001c00583c90cc61a243408a070b4e196c4e6868b05aa022c41c800b000e00241e486630d02169c4e6868b004e1a5c16a847b118a0064326867786ee118c35184b30a8219da4fcc3b90d4227e44f44a0f81f60afa4fcc00b0012001c326865f0a6927c61e889f4829f02840a742f585ea0c224f4c00b0012001c4f489ed941e1a424f4c00b0012001c51b869313da1a8c2cf853707aa27a434649ed804a1a1c4f8868b146e1a4c4fc8009000e002c1e4866304a2009c34b85990a961a0c50c853b13da006436786b10cfa19a4474864d06ee290251bc009000e002c1e48663004e1a5c4f8868b0872291c3538a4b0cf6033452483eb0d1a1a2416a853f0d460fe448586230cd228da525ca470d4e0024003800b0792198c4f8868b0d0e00944b6853f0d4529260218023004222aa523c0070012002c5238a1d943a1a8a523c009000e002c1e4866313e21a2c34380250a3a1abc066896d0cb527c64f88a45944a291251bc6650c01145e28b869093e3002c003800913d70ee4348465f8b3628da023c3e5120100961dc86a10cbe00940fb800b0012001c023864c804b07dc066868d0d02009414789ea819b0334340465f8012001c00581f707721a841e486630cb6081c355865f13e103361ed89f4804b0024003800b03ee0f2433186810086008c0108687040a19f40668024948312743334025808a0084012817702f2126452040478d0207bc05580468cbf1a040fb828f03da07bc2cd8009000e002c1e486630086196c105867d148e05b415f80fb0166197c08f41eb8b3614d2066c1eb019a033c07e83e90241291e00580070012193452380469467165c5194a478d0207dc0f78009000e002c1e486630156196c10386ab0b36215a522c9f30d19290e1478a0c948306a40e74a3f81560f5c43445798af2289a51ec3d507d202ca51dc1b102b1009e0138a398016001c004864d0a36289a51bc51b0d4d011e290868c804f0024003800b13e20ee43508027004a011c34f849108e5011e2798027004a011c23a4a358386094448c4047808a011c2a384d49467166c4ff4a3183860a8c2ac8a2f90a6180a1dcc5150d350ece0ac81f484670e9c0058009000e1a341d983b9046619ea516c1c309fb0dac27e45ff8bfe1a8a515c58f07f21992300c54b0c01282e3018853106916be09885ae915f07e413988ae8937009c010849b141528a607d80b492db094404583f9077a25b24bec41b12f9289e29f86a6944b0f3c4804a1f801600240038251048e287c3514a238016002400383830cce288434f83d3892e0f4a510c58d0982157a1c1c3bf0705) (ReplayFast.packedGroup 6 0x26aa33dc15309490ece33d83b2879319ec1e443d38cf60f4a20ac67b0829001e33d800682bb19ec0ae40cd8cf60332007c67b001d003633d800c802319ec008404f8cf6013a023c67b008d00d633d8034806f19ec01b40438cf6010a4ddc67b0816101c02143d187a20e424d9c0eb0c4d020e1038082930319ec0088980932b19ec0a289df08e60d041e949898e8a05443e9469d8386059c2f686050d39261e22c845d0676061a4c2c19701e609b24bec19b033207924bbc839145e18724bac3f911e5198e2ba866292db14542c4c5490f8916162c285890efd198603c80b086c3198431542f985f20d8418549618cf61034208804286f70dec40043438cf60b944ba846f08e6203c1a181990085008e11a85a50045231608088c492bf03a4037493585fe0e7a477c8770aad0eae1d588ee923b061c22a443d92121ce216bc15511350b461ea839e833f162c1fc88f30cd6192425686710ca619a447484b90af60b5c27b84f905a20d8c0cf843c9213146c397490183f2081438048ed811616da462c07d01b522fe1008273106d046e33d800d023519fe3d1872f0cfe1f4a107c733041e1cba458c9830f810c1e3348613060d0cce1a58333039918861de8620915305540f648a18fbe225e2c585a8911302bc1d040b98cf602e242ec983117d19fe379865f0ef5161e2c5867e861b082c18644ef89662172276c4ed00ca13ba244c4890b0d21e626083c68cff122433f430d891a0c32438c58d146921762c089da90ab160c4d9483f8b06261241cc58f131120de2c789868dab1a6436a469d8b1a1a72294c2050a510ec61d8897c9037160c4ca42f787620bda40bc57710690b0e10d8a12803f0b0c00f42c986a60b22326c67b001e0034008864c8db719ec43840b9801e02e236bc8050da714743de46bd844a1ada357c0ad09351ab604081de8d570fe44854165802604fc022414f8bbe17b405e814f02c91a9e0fc81d282d300cc10881688d4702ac10b81f08d43004c04d41f5808a07d4009849a8b6f092c2db469f811607f40ea469d84921af234dc58f00411a5e24a8690845b08b40f0469384961562348c3e50d1b08e429c453d8b4a14f2345c59b11f91a2605581f08d0f09444ee86690ab11a0e0a981ec8d03004c09280448cff0b5433ec3f90af519ee36b86da8cef15243694667802a026a331c3f90aad197e103896c8cbb12e425d8465048a04b40ee4401824a0522164c2c905d90b4e20082d306f9058e0dd81628cb7123c325c0330422222231fc557059a18fa30ec2490ab1183612982a28c03070c155438184160e020fac1e100f201120b7c1f502de07ba2ffc4b908c915ee260857b08c517061fc85b9896a23b2152ca2f05490f0624483c08b530b641fc864f10a623722c3c36b05aa13dc4ec84628afb0fe41dd88808af7173433585568af307ec359457184a216da2afc097071d069614382130092157c07280e904860adc2a781a510aa07722afc21303bd145e246813511421afa285c499044614d2266c4b30955132628d876c893707c451d81ee87a707840ee80ef07a510560f081dd08e211cc077834107a7066c02143c9845e08c401a43c78b1a24621e0c4b311510ee61e7838c87670d0c079804281c70fd42a880f901c6036a1d6c40513c90dee13287830afa2012132c5710b121e1210ec0410c961322107c4d90e61070629281c0839f1cbc291871c8383148c3da416d86320dca0b1c1c10b81001e003881682bb001c132411b800e2742066c00710b902e6003895e80bb001c02e40a3800e0f1a02dc00700b500b6003802c80bf001c02f402f800e00ba033c007126900c60038030809f001c20a4047800e1332022c0071211010e003804e804f10b43694025832a073a010c2510abd006605180ba8017125c50d400793e6001a004c08b02c5001e012856f0d020114021800b0012001c35780190d26008435185870b1e15d435086ab0d4e087c14783c9019a019c08f82bb0a9609ba010c0070016002435780190d26009401086870b06289a010c0070016002435780190d26009401086910af6289a010c009000e002c35780210d3e006408d80250ade1a04512821f0d1623fc41586770d11008600c8693004a002c00480070b1615fc02340198012001c0058681004a15bc0108019004e1a841ea882901721a1a013c0250016002400385850af21a8a010c6810016002400380210d56009c33e821b12c227aa033c681051a02bc0f740278016001c004815d004e1a4450680090016001c01086ab004a15bc3408427051e0ecc033856c804f002c00380090d020084355811b004a15bc1ea83d3043e281c29d40218d0200942b780270d2e002c004800700421a8c2c486a1144a0f541e9868b10de1a24331825102da1834104c205112d05b6012856f0d02088c011c4990a75008634080250ade009c34b800b0012001c010865b0a7e1a9c2be86a107aa0f4c4dd886f0d1214dc299866305aa07dc111808b118a183409a85b880431a0401280230042002c004800701560f5c06782250d2215f4513411b804a1a040058009000e0e9c08d867b02da1a4410486af13ea087434385890afa011a104c00b0012001c0b68691075a145a0b6c11b0cf60e9c012856f12861a0208dc3a7004a15bc340800b0012001c0b6868b075e0efc1e083bd0d5e))) (q (q (ReplayFast.packedGroup 6 0x144e089800d0a262602177c00d144506162a8818484d7108448a4185830a29ac530826b0a921eec08183f314da0c64177835d0d96125c27646cb87e60e7c2a480e485df004400686cb05dd1eee2a4818504d604ac1fa8109053e0a743dd821f13da127424d8a59023527b60c2826b07ea042401c8a590021231e3f387ad0f3220143ff85870fb51b4e36985750fa614843d847bb8a9204243dd8011001a27b23ddc42b01cb07243dd880280f701ec07247bb8a3a1eea3d4c7fd0f06164c3ec46d78f5220020c2c54906aa29d4463818488bf14dc157845e8d67290c40287fd0afe1f620c2c5430a920184166847b053229f42b786d7147a0c6424e886f146e06143594a3d8362018401c84a3002a088c0f88537147a29ea36bc56f14c209ac166847b07ea29b418c886f073e061436b4a7d8a920a645308543059a11ec53c8a7f06322a0453e8a5a950721cc2ac4a5b80c2019452d83a3086d2a061cf8a4494ff11ec166854314f2152414c81b100c209ac2518a6d04460fd40f88a7b14fb10845224a7b80c2019452d8399086d29e62a18549120e29be4028785125229bc53bc8090c3929d61aa8543036206cc2a481a900c20194535826b0256125c24c850f05e229b42d285a30a5a013453483f5053207c40a4843703ba02ac5388a738a361e8c38987dd0f221cbc3e9830d0de529c63f387ad0f3220143f889290afa1f6a537c90d100929b601c82f1002a1b2a535c31706720bc2534c04b009a09b2530c30f058a00e2095c5510255297640286b38ffa16043c141858fee061214ac77904a21cb20c2c7e70e721ffc3c2890d10121ac20a6c7e70e721d4c38d87f10f0a24a40fd82510d6504ae0c28173001e06bc36d814d08da04aa149c76314ce263444241738212040c14983f4829b15342a48061029a0614009847b11f205cc18c830f052a0d5424e84970a86292c51b8421104624cc52dc28b03d216b429b4a37932e231e14584a086ab15243f6429586aa0fd20b9c18511f215240d481b300c2053400b8013059a0bac176804b0672036c1fa82950fda231c2b7850f094605cc29b83cf07be10da463c7ed035206cc23d8a5b148a004c1e788fb0746231c09c809b015624ca463c12d0a8611ec251850f0b4a28dc52884670b9a19ac28d87630fd2231c3bd4a5b825a150c48387e70ff220142ff84b90b9a19ac30e87850516228a33dc8730cf61f9252bc51f0e8d1d3e50f81c90a3e1d3a0a6c55102991fde2b98a408cf71fdc25987fc89df1fac3f484ef0ef505360c2814d08da0a54149c54d11f105360c2867b062e0c6400b82ef04d60c9c0258295009a004c06d83f5052605324cbc71b100a1f9c3f8876d0ff21e143ff81c309b2092443c414d801e0534250c933114505360d981a9051612840a6849d0fd912862a181390942125c437842d0b591286250850f0b5610b62108a4a8527004c06d83f5052610b40e0467b802e00e4174846d066a0a5614a83278212040c1fa4295801e1b6c0d7812a85270a54149800e830b15240c28319061e0c9a1aac0e5071d0c9e526821b873e292a09eca63013204f402140e581ca036a0c2c0630aa201942a4829f053a0c9c1aa846d05ce298c526854d1496018c032829f053a255c01b8a33030a265c4f94185894a19ec10d812b030a05da519c4910fdb072451987ec86ab018c2a88549002e004c175804b066a036c52b4327802e296c2368a61064e0d4c1aa89a305d20c64068c39f14b9027e06780d101d2027a533c7d30ec61dec39784b70de529760e48a5d0f75299629187ee931326243874a618aa215245268a6094c7098c10981dc94c3018c525801700260fd406d804b05d2297e18c830f073d29760e485210fd9296e2a8806304d6004c00b82ef0096036c52cc54914af29341fa4a55840600cc1b04a5391d2119c528c51b0fb90dee52287be845308a4313426584ca0dea4ecc47b0f7b1ef45288a450fb61e643fc87f1121a276416c4a51948a1ffa527c7ef0a461d42526c42b14972914524ca470f7d1ef63de85210fdd1bde37b86f4948f14843f84a458a36244a521ca430ffe15d43ea4a438ae6162c3ed4a418ffe15dc3bf47f58fea1efa3d4c7a90ff528e64028a378a361fba3fac7db0d561eb23d4c7f50f5217043eb4a358a361faa519c51b1005289e2c6858b0eed07060e087410a421d22512c1c91001288e0e4898084df012c026826e821f034c497802a81ef043c22080f70179044e0078112943f0724401426584ca1e042bb8802943b0cfc1314a15942a1d4a50cc09707a128562a4874292db12d443848138a921ca22e8c24b0d26174411f41c992da072233cc391101e026a2b8c44d08920e3228ac4b50ae1072628985150fe104ee09d88128227003400886788113044c044418583920612509c28d0db6084c145811b03e110c60e183c6804f10c40134a1180ea00a2506c3f7071d27fe10a88a881e327fc0788961013927fe4ff809d1413010c173838c93ff012c07489fe940f09b402580eb01e627fe0c3845693f704fc0f043d3828e0f4c23a411d834e0472131c26304c2010a4fcc8fb077203bc1a0804293ef169447f49f5844a088c01a49f3879e0e7a4f8c49d07c227ae111853893ab117c4ea845493d3054c01749df87c2125c48749db80d620b436349d18a921eba4e6c5930386) (ReplayFast.packedGroup 6 0x1aa408d899100cd0eb606986c51452033a1cdc51f0ea103e61fa845701f209aa1c2c3cb10d10d763b582790f050c0e202830280db15440364335866a137426d87e8866b1fac27287f2864f08ac0ef43178922125c17542e989b221c2036c54d00d905b61c2816c84cb166c435412b825609943ea85810eed09962bf85830efd04ae3ed87ff0b261e12039c12b0a361e8c37987d300e61cba095c7db0f5a1ce43c286210df901ce310877a80db01cc1f7806c81a304ac24f855680e701cc03683f7059a034416282dd05c215242a182e906aa099452540e581ca2972132c39f074e0f540b986b30a3628e43d187eb0b721fa210dc9210f5904ae332873311ba1cc2068c07300da0cfc1fb80d1080a0b941c284090a920ba43f6826502560bb410d426585ca11b4166826514960e7c4aa830785e61acc51c8317060e146c4a386f3078a1f4a183c47b062e146c3f587e9128e1f4c4a5830711b90c5e3b687f90fe21ce43cc87db0ffe0a7c3324265800e0992095c06302550c0610a81e085d315245198072853f133c16c40d180e611b4036837302da0c3c19f89a301a10a6614c85850ff616343c042998f0620042c887fc8527085c0f040738a9a01ca138c24b04921c82039c06d07de01ca134c26303c9099614c85ad10dd088629b81e98446128a0d7c1af0fb2160c3c141af8aee15d43bb40a38fce1134402407380da0cfc4df80a3070a01ca095c065053d028e2a180a28213168441440a380da0cfc1788303059a1524051810902562934008412b88f61fb424b849d146e128428d828b0e2613bc3ee40a380da0cfc53082f1063201ce2a4821a80db15342a8806d064e028c095854900e60b8417282e706aa12440d7829f00ca01740c382ed036206cc21b83df0b4e117a0d9c8fb079e01e41d141b193e6292a0d7c28b14960f3c41187ba800f084c00381dc81ab1e4c38a87e90f6e035437a40738a9201cc250419d8ab60fe43d2892d0f4d05ce35987f9100a1eb43cc87ff0fe216a43ed41138e9a148c3f540e78eda201439c84230d250366264876280e701b41458549064e028c09583550926029c0398a4b051610ac03dc1130a361932039c495092213b410f849314960fd403d809307aa126c462839b009601cc1ae40a7866a0b1c174409387420c041cf407f918a0fd203dc11b06ea0e92036c54300f60c9c2a4829d00ca04ac0d481af036206cc14c80a308da01b417082e505ce0174049838f07e601fc0f48399014e10dc01b844b02ee0f7c2524093812a024c134819d008501b603d83270a920a7403280a300da1244249837501b2292a072ca410fee16343c240d983620a642108a7b14b614c40f8406d8a9203942a4807b02560c9c14e81a90366019414c80a308420c5c2d5850f00da0c6418782dd0ba20e8a036c421064e0a7403281b105320b3406c868900d90366210829903d2036411084a481b30fb41ba83a281ab0bec4c9406d84ca01b4149407b864e152414e806511f204ac0d481af03620a64051846d04e20fd42a180d500f6039c1c782e105ce1cd402e807d01b207c402181f7033a0914134821701ca0eb40b9449f8eca12d43b344238ff212d43ff4173839205cc401432780c623e419340e78a92028c095829d00ca23e41fa80e7002a01f452583a5061e0bb2149c1c90dad039e14e806511f20fd403d80d508da0b3402e80db058a039c0f18a4b053209c41cf83a5074e02ac3f6849107aa0a4a177c7330e5e1c8c39587310b521c92149c6b314720bbc28d82930e5d0bbe3d687f90fb617043ff42278a361dea0c2c065052d028e2a88543014505ce0e487690f021f5c37c823f131a20fa051c1850256152428c8227094205cc145849f014608cc21185128147127c0b982cd08f60bbc05183190f79028e24f817305de0b34072821f071e276416d849d0e9e028a177c28b05de208a3f1c3cb0f75127e1458173093e292a3a7c0790935127e3dd8319079e127a135c98107e9089e2a481730e9e1f8c14f826b044d260603d838e8e9f14642a481730fc60a7c03281b303520c5c28785a50e9d1f8e28c8549030a05cc095828b0fc6260452582ef851610ac1e782ee9303208c52548738b4a20a2411c42b0022003403347e382e61fb424b84990b4a26a451d882907ea0e2439a47bb87420e7c08d8301815a0c0401845198a9206140b9812b053a0a641138519085a01942d684370f76127c25183cf044614da3ddc30f05b6208c2e8c0ad00b914660b98549053a089c0d481b300ca0a642168518889b241c3c287390f3224a428b871a8897112c226850e8a330b3423d8317086e1eec287856f0b56125c24c8375094f0e8c0558a3908d329e428d87130ec61fa43ee877b0fa61bcc10884b912ed05ce0318172844f15240c2827100ca01840d888f907ea01ec1c78319130227b4145822707be127a113c8f907ea01ec1c7822711f62452113c6b306320354166847b094e289443985d1044e077c0f08245025a21cc541866911d211a428c87e293db0c6403d8299093e1cd647d83e50a6207c403e80b28ba307243b485d10e6926060c2806100f60e3c0d481b300ca15244f6828b13020c5c287852b0e9d27b60c2806100f60e3c0d481b300ca15243dd898187be0f2c07247bb862e143c29585aa8d97289c3bf858f0fa90c5e18b833906e1)) (q (ReplayFast.packedGroup 6 0xb4452540c1814e0b1c2a48551002a038c16282cd08f60b8416d89f305be1ef41ef811d08ad029e16385490aa20fd41628491092e029c536823f1086292a053c2c513e6100204ec3e50abd01162a48551008a00e42a68355058a005c00a806d059a11ec15e806500c2030421686b3086e07141348319093a0e8c0b6830f094202ac15d886f0b5a087c0538049013a1b0a15dca390a361d8c125872e84d3128c15d84a0838b0b3416e814982e61acc51c851b128e1f4c3d183bb04d1030615e806100ca0b1400a82cd08f60b8416d842d0d6610dc1e788fb0746128c0e285ad029203020e2c53713fa088c05840c180c208d416b81c5018202c215eca4b085610bc00842bb844622a20a4c245061d01162a1855107da0d5424c8497092200e42a68017002a01b4166847b071615bc2a481af08960bc402580450f5a1fe440287db0fce1fc448684b907f214842e687bf0cd610ac217895b0aba004408f8245038e0af2022c04d029206bc2b782bb0456011443583db14950aee02581af0ade09bc0d9856f0a620aec49b83db0da5112e2a481af002a15242b784a11052087c4a283cf078607ba1c5c039058e15342a883ed06aa125c24c802b0922005c03682cd08f6119c22582f10096279c2a4838b14721284469846888970d54225835500da00e400b82c70a9a0fb42a884670932124416282cd08f6152424f84a7071729141c5449f92660e2a233c4990b4a15240d98531094207bc0f6823f07320564032843688970f3c200c549149506be0d788050fb6163c3c243ed8a9210b21c5ca6f0ed900e62a880388713146c3e9431794a21f9a187c30f1472146c3f482b70fb90c3e3f387f9056e2012180c7eb0ae61fc2164c25112590ade4708809097509a63f587a30fd2127c2dc416b81ca20143f887ff0e361e1406ac7f9084613640e189188073150c01c407f847e02ca01cc26906aa00e4039854900da05ac24b83171352012c19f80d506e601fa0d9c829094101fe1c78a4b00fe10ac17683a30366026c05584a084d701943cb40d5892e0c5c0268499059a11ec13585a5045614dc1d3838907ca0f3c0ef81e1048a04b420089d30a9a228c1cd80d50aea1f443c687d30e1e1bbc3a2898914a90356529866914ae119c25d86410c2e0352135c33f009626a4534826b071214c40ef426b93c60e3c04a8a4b00fe10bc21582ed074602c410c83ec82d709a41aa803900e6152403682cd08f60b244d482eb00960cfc0b5826f061e09ac1e7854d0f7909ae251823508f60e3c2a683010f7a09ac03f842f085601ec17681c50746030606082b6861f16b41b984a3071e14dc111823904d6292a0b5c4a302d61282164c54906aa01b418c830f0592292c2508a5f043e0fb21c2c05d00be016c03d42c986aa127418c854904d21acc03985ad05920e2c51c851b0a6e1d8c3f587dd0e2616a439742c98a9209a41aa831905910c0e2a68a7884d30d5401c83df00e60c0c2a4826913520bac19c838514950e2e3f3876d100a1fc43ff83078e361ce42c2878484d30d5401c83df061e15242258a4a807301cc2a48355059a11ec01c849704d21acc0b68a390a361fac3ee87a3093e15ea134c073007215242768a4a82db1acc3f388050ffe1eb433e87da814f08ac4e984010a1d01ce2a18355092211b42a482cd00e60b9c053816d071609a42508491080a0fdc249854d07de292c2fe830713e509a626e822b04d1137620282c98b5a098e43784a0814f01cc1aa854900da029c1318373071e0b24250426b931e09ac1fa4385884203e2164c493043e292c0f786a9129e0b24057898f07ea10ac0ab426380e60d542a4837304c612821b9c3cf1495098e1aa8549092201cc05380e50a9a0e3c0408a4b04c616b429b81f714720dcc28d87eb0fd21dec28a872e86e71ffc3c287f90a2a1ce21a9c7030ec61db43b3871f0eaa1d9426e896c85930b241f889f284c70e140578352814f01cc173835508da029c115826303b909ae217842b0cc20bb41d1411d830e018c1a7826a814f01b41aa854908da124424980730942216c10c81e10712025c04a854d10de16b4053823f06a602ca053c54d07e20b2447c839f138501ce1aa849308da152403689a306e6029c025804d0a9a1a24137807309421254248821f03da07bc08e88c5056e0ae41fa85a71496253c49b4073894201cc29881ef118a0fd41cc8a4a80e712440728493092a00ac525807f085e1064210812102e6234c28d851900e51a2624a846d0d121b3c250407f80fe0e82367c22b0a1f143c525468994d219360ee8621843212822e8c7dd0e261dec35f872e8b8304d44e586be8b57202423145a983ee1b3a2c8c3a91065161626085288b07070c43c457f8d961ea228cc7a3093f127c3f745138ab609c43af871f12061d52272c27109ca1c7a287c94f03e9046e05c811b03e50f2e1ab82ec86a710841e5826b11f20d4c1cf44ef896a13e2276c42114bd11664af845880fb01f401642418ec609e43bd423f820e04041fa4215842a07720d0c77b0c021c4a0c0c241047e06840c044e584a21d5226dc7b107f21e6a252c0790059127e1fc87d288bf1304349444d82820772225c421073d0c060b7889b00f227a20b5c16f042a07b40b58153005e01e418043f3874601e4033415783de07b4016815702350fb6215842f0746) (ReplayFast.packedGroup 6 0x38c02289a900720d0404ac11d01f1019e00387ef01461fac3ee84c106021fc41aa847b00ce1274117854d0f221fa419a836b047e26da033c0070fde1f7405187eb09820c043f8835503ba1d8c23d84a30e2615341f0833509a205b401c877b02920e341c8803507ee101c04a85b506be147428f831f0f6a1d2417e813d00cd07762a480070fde1e8c3b180a30fd60d543f8830103ba1cbc125854d0fd224b433485f50a3e1d2418387dd092a1c4c4d0828d12250c1e3f5824b125a19a4474847b078209b424e879084db1fac26086930cd223a4136428d8bfa1bca136c8d10e25077605180070fde0c043f887630fd60d5423d854d0fd20cd425a81dd04da1254389816d051909b61aa80070ec6028c3f587f10fde0c042a687e9066a07743d1847b0fba09b424e879105aa0adc124828d8ef62814489426d86aa001c3b180a30fd61fc43f783010a9a1fa419a81dd096a11ec251871302da0fd43bd41dd8fde12d43d1847b0fa6146433185b50cd2252c1b588e90fba1e442ff851f0a3a1274096874903ea1ed20b5c1fb04161b8203fc9250859001e2a4835500fe01cc0038a4b02d607161e781c5102905ae51c84a1000e292c1aa807f092a124c051847b01e20f542a689c506a609c428d816a80ff15241aa807f080220541e78007014615342688039038b0e4403c867902df17f42504045808a00e42a684d080ff1524250816f06aa01fc24e8007014611ec2a6867b14960f544e280e514721324187866911d20fb41bb84630f4e0b543ca416f81460d5403f849d01e3153422540db8a3628e43ff876d060e1f9a049c7d90df61e0c39b835d12c901fe250800701460d5423d8a390a36292c3ff87ad0fce1c6c39c85fd0982227c37e40078a92001c250406d866a13643fc400781260d5410c800700e6125403681c51376010c1dc816f071a14ac1f280db04da077409f849b005a0ca403f40db843207144dd838d07ca05bc1dc806d008603c409f8475066e036a078c219093603c4059400786aa024c051854904321534268803901c6001c1f089f102920e341c8886f0d8a101c2d6813d093603c405982c713e503c6030828d02b2274a003c54d09a200e407180070945038e20283df0719001e52583cf077221bc20389bb0b5a050400340938a9212841aa8a4b0a9a038c24a8493014608642fe81f502ca051c24d80ad089617f410c8a0507aa024c50380f103bd119e0b2849a81c715240718a3883eb08640fa40e38a920fb420080a306aa1324071849d0a9a112c50280e506ee146c3ff444b8a3605ca21bc2d50f31038e20084a1014615341aa84a307b20e7c071847b0a3602bc163899686ef130428d87ad0f320ddc3c2443190de0702216c70902da1dc21fac3e714050dde53b837687bb21dc48543ad825a22ca051c54d01450c4e04b823107ca0eb2104c70b0ee60824393415787d2250a081ca1302ad028e1aa84990922125c23d8549014615bc29585a50a0a168c01c81030ec61c4c3ee87d30fe21fa43c887ef0ef612e412485170c3a0adc397866f05aa16f43d18855100e1bca081c5491472028c282803906aa168c2d2852b0ade15242488499092e10c41c6839107ee020428d871b0f321db43f387f912521f6c3c288f30a5219a439c85df100e1bf401983c50422045c05f40a38a920d54248849908f60f7421680a30ec61c4c3ee87d30fe21fa43f784b9149615d41e7853702061cbc09a88eb0d25040e0fb85750456222c3bd89770de5028e2a48a39085a15241aa84910932125c1f6851b14961db41e7826312521c6c051873910520c4c3a940db928a001c20383f500fe036c081885a885b0f742a483550922125c23d842d0fba1f4c3f887e90f461e443f7857509720b542d58974885b0d5424883dd085907d62fe81f488630d54248842d8a92125c1f7c51b14e10fb628d87e687bb0d541ee840507be11541c6850700710f761ee854906aa124424b847b07da1d8c3ee87f10fd21e8c3c887ef0ef60b542bb8249056d0fb61aa849107ba152424c849707c6292c1ea886f0a36028a1eec3550a920f741f1c54909410f7641483d514950e96176810507170054058432f872e292a0c2c06303090af619782bc8633018c03084f08627092c2bc429780c6019427382970ad90c3e138855880db012403640f589c213d407a880a832b065c0ca817685ff2554351894f085610bc36d42dd92fa26ea114ca1905ba287411442f181d203ac0ef42dd87c6157a141c2dd05050b861fe84c50aad0b76263824d0ab10b6e3b188590ef50a0e4d8828285af028405d42c784260bfc17e8a130d52055a15ec33108c50aee0de860c808b0f74022426988f60b344668038822b0454223423f8c76214c32e423d826a17fa0e2c04d07a506c651f870e82df02541c9416d849210c20a4c3e3100d038e1d28313074101b604c806c8183092c11e407388d600e2036c9bb07250116202838c807315240368039008a0cfc039816f05e101ce2a18549059a011419f806d0072154403982c505ba0d540608a4b05a215340a440398a920d540368045067e038c170803881c726fc0d840c18922125c17840a793ba19a2036c3ef008b01b401c82c7058a0d542a68543008a0fd42a88549014e030407181c502da05be52f8a4a82db1524536823f094605bc25040e38a92)))) (q (q (q (ReplayFast.packedGroup 6 0x1e6439c806d0066045c1de808b145a19642e48205017d132617f80ab044a0b2404f44c7907a131636d885a808b04ac0224489844627ba033ca730f5a019c3ed414f829e1fac389848f0f21112e1118922853f088c493421b8436231c244844b066a0a7a148c291115112ee49782b98446128208fc49d0a6500be36d81f0805b00b401781f081d70afc15c80eb023d129e11b86b6893f165c30543c78fba1de438887e50fbe12140e184d9078d12263f087dd0fa21f94450878e86a712541a9447d88ea00e42384469890613f2216c543035d108e128894c837709ec0dd82a8883f13e446f82aa822b04542d9440987d6101e24e868c87f70fac24b853887eb0fe441888530c7e1aaa0adc17d02f2069c0ad433789320cda1f6c779114a1bc21e9c23707d628021d9c9e10df90ebe2928752867b13643d241cd867a07321a4c7710b1e1e7a1a2c349068a13ea1c0c08d07f60dfa164c0130d5d0a0e2c682c884bf16044a4406d89e601b20cdc2a70335069612f81a4837315d4141406980d206e207cc3bb01f10dc60ff869c86c312041b041038426040a087c6b7021d0bd624382f485ff085c17f419b833627e2194c2a106510cb6204838c85b70cb450b42b38ace2912153c19b0765044620f81110881060603b8180853f1f4c3f587e9033a1e420fac3db0a7107161ec8a4a80cf019c3f3419d89661222078c5110a1a0dc2004c543000e100400483d50a9214e43108401000e00241ea853903ee14cc2d1856f10a215241f185fd0a9a28e4078851b0f461dec39787eb0de61fa4045851481e31eb439c876d0dfa108c4764009801203c410f83e282db2164517883881e303c4004821907c503c600480f1038a05b40ce41c58f56071439b419d8a921004003853307b605ba078c0f1000e100429983db0a9206bc049c0d902de1dac04987aa82df0e6c06c416d8a9216b2078c597001210040b784a10bfa146c06cc16d0f5900262a48a3908020024003853501b216942a68549032205cc19a819d0ade14e41ed803701e214643e987eb0fd21e4425a836b0b6a123c28f871303ea1d22078c549001210040c880070a6a03642d280f083eb051410a82b302f9053e0a7848709061c5a0a7c795090a1c1a06cc54914721524186854901b2001c00484010a720f6c0c880370a6a15bc0ce854904360fe40a7877b0fe20904379813d05b6092408b82110cde1c4c2de829e829f146c0038009080214e41ed81910a6a15bc0ce854904360fe41d387850dfa1e6442c81170cd219bc2de88bf0ea626540fa871b025a121c1088033029d0a7e15381450b610676003838103d628e42008009000e14d41c085a503d606442a681730ade14e41ed819d07120fe417780d10cd219ac311865312b21bda0cec00700120e0420085350b4a15bc0c887590f461e7c3928787049615343d387a5053e06721c0c401000e14d42b7853907b60e042a4816d075e024c3b543af82da0e6e28d867e82db1e1439c816d10090e063d1854912350dde09f841485631e441b5899c82f70ac40bd435d87d20cda1a9c145045e105219bc2390a750ca614682010dbd0c3e11886b6801300240a4c549147100260a4800708020f542a480090b4e077429d40098a920c04004831686031d8c28d8906801310040a483d50012001c18087eb0f461dec260858d0492187433485f504ce166425085fd0de6229443f872e860310040a483d50012001c187859909420c0429c430f880205241ea80070a650c1e10c85348603088c10c80da8013052400383010012087c42881c0801305242d180070012099e1ea8532841303ec037400982920c0418385a3000e070410c8223044a08243b0875b0e3e1c0c37183af0012286c3ab4209860207044fa8225044608640a4830704e208243ee87b50e5e1c4c37983af00120e043c882cd07ce099a104c8f50292168c00385330602070410c82710446052418384390a4208243c443078b46001c29987a307aa247a180c149000e168c29a428d83f207f437241498a9205220e2c7fd0f061f643b5857f038a1bec1128a4e838b091c0fb811712ca022c13981d50ea217cc11186030c021c620a4c1c5051a07740a4816f149505260ee830d0d6605243b587ab100a1e0c1ae830101b60c3c39b430184320e6a0a4c1dd061a188406d82390a360522146c30d038a001c14687ef0f461f743f589130a720f642c38790838b07141808a4b02de0ca4183416f83ee14640b7813c8653292c18081c51472128428d85fd04320522187c96504721bea186c7d3060f146c3ed41498f5a1e140a48738860307140d78007051a1fbc3d187f10fba146416d86690c4614743da8539074e0f6445e8790851b001c525853907b215341f7426d832e010a0e2c1c503bb087c25041c5800e20920b6c7db0293197c37e413d835e1d8c3f787f10fa61dec12086f305b628bc41b411d890e1c42003c543000d03e617d836b08f9028e3e985930ef5019e39c87990e360c3437e40458a361d8c3d1872f0fa61bcc3bd824112c9001e2a4835503ba001c022807300ce07144894067808a0d5400381dd00e61fc428e851f0f6a1d241dc8219080e0f4c4dd40458146001c3f783010fe207743f5876306aa11ec3ee84c1008a1f4c033872f04da1a4c24e866b0f22194c1b584f70a9a0cd2022c40507be) (ReplayFast.packedGroup 6 0x15243e444338a0a1152013c433004d14c611585a70a75114624986bb05ca0d741e4832308a22662294c5990a65146638a82230e9514563ba89b50e190cf619e87a68a2708ac41d45118b121fc20b4c16912d225721c2c117078a111a008c4991081003e1f084c8801b0044007800d0cee0e12203c4070a6d143e11c89fd080f14e424c85ac824f0f942034071824e01c40bb40d38f5a0fe440240a9879e08c42168097086a033c06985a101510bc611888d3129e03f4178450d8f3a1f042c387cc8a0f115422e850581da01ba27cc223125d11e636885490db10c2e0e1848306d600cc08b84470c6218cc2f686130ca6230c185847908d112de03980e2886b0f9421682dd1432157c19f84168827151c47987c6879715243ba43ad8a920a721bac3ad017d0d062a4829a865b14943d742cf9252201214ec7c30f9a12e43e3429b8f5e09fe292874284cf168c1334215893220ba0aec4fd06ea018c33040b1879e02c4040838f07ee144c0ae866e83e71e1439c88a7100902c605886050a3e17d438e873d12a61cea0b8c51f0e8505762de80b18a3e02c205dc4f90cc101961238963115d00b601683cf0a72088c032850481631d1438e86e10e7a206c39d402d8a0a167c2d08595079e1274296802d00ca02ac4ab888d09fa0d5c407832d13ce10d4469829b02e207ca04dc2cf13e501962ca84a0809f0fdc1dc40318eea09fc3a1402d8a0a12742ca83cf005a0ee403c804f0ac6050410a84a0805b1414296849d092a13f4058809b005a013c2b1844c805b0f3c28285950b42127429684fd015a02bc018839f0b3e23ec04c802d02ba1134021402d86820b7c01c8545005a10d43418065122100c616283750062019434185450539026e24e84fd092a02c405680bb13e626fc0258413013623ea05dc3cf093a13f4282859f0b4216542b783cb083202ec2b0838e8177028404085450a8202ec19a82270a361bcc12087d30e5e1d8c2b48675096d02ee3ff87850fb61e6437e8739078a0dac1038117017513f61e784fc8a0b0f3c08f88490a6e0e7424a822f044601e405884fd939e2052058c3cf016213e6031810706ea27ca058c66101620e3c00a841305d50f2e24c859d109101e61c8867900f2005440a83cb074502461f2809089e3051c02144ed826a122c26089d689c3124c3f887e7026a217a26ec5f5114a1eb2264c5a510c5131e14f878d077e1bba262c7cf08cf146c3e2444584ea0dfa21bc1c90f9509d645887cc836f06dc13a89aa86b70d441ad845c885f10bc4518099043221fc0f081df08da03cc1ca442f86f2291c449442d813208c41f289b301a510ae00487ce817702ec4c5844487e31eb43df8893077201cc29c43ef84a2070c2c68a0b05450f1e3d684370fcd01fe03f87a684e309c438f407f80fe1eaa0c9c77b0f2228b438941838326060a100c2070b6d006608b82010031007e00f860f05b50a561b584d909ed048610286dc82070944081407b852a01ea074c12101d203b41c7409181220e4216ec3e50abe025c11882dd07ca08c440380390a710ece1f08860873b0f944fe439b8fa6163c3bd43998ba21d8a08fc3e1023d0d76249882685e30bc409043338b4a20aa17fc7ff0e36245c3f342fd8f5a0ecc3df42ef84622062004c54900110b2e1a6845c8587146c3c842b18b4612641ae4009808a292c210855100110a2e24288c0823b223c3c7811d0fb906660cc814a83bb126440f41c7875e1efa0d9c3e913fa128c299417b806e05f20b7c4c1110104f6239819908dd046e4988752820707e445640b9847224ba022c549008901ee33d83c70fc101162008551001210bc21580450a9a02e41ec89f70206046c03d84d103ba04f429c803909421374164828b006a26441c282fd063e0ccc165411b808a100405c83d90b4206ca081c0450802071c05cc4a1008a02e420085a512b61544004842f0856087c075807a8173153405c854302dd02e625080450a8615342008551001210bc2158419043e02e401582c90992046c08184c507320e7429c83f100e60b2a08dc1730d660e2451c851b053e0bbc3f587630a320ac205cc21f125e191c24a83db073200dc161811b017205ea0e3c1dd032103ae0e3828b01d5086e11a85a5093214d20b7c6b3043504f61ec89ee80cf119c37e402f81560894017894e808b128402280670a8610042a88009085e10ac10c816f0a9a0e6c17f84c5073214e424b83ef0ef61c4c3798519042204f217fc3db05fd0e6e10c849106ee14e41cc849a82df12644178399098d019e03384a08127126406d40678aa201142008067012628e40b784e0812706bc24c809280cf10b402284010b3a0e6c47f896b00cd05be26e816e885b10042a88045085a12442a180931472138435e816e89c328e4200802b02de13261ed84c88127036c04944678a361bca1cdc59d0a150a7e14f8787077a1b9a14fc3bb078a1ba206dc23903e9011625085510802150c2d6829f008a0f644378a39073619fc4b380da87370f64055822509920e8c18a853a808b0a7c2a18551001204ac200839b07b60e642a6821b008a0864233439b853e00ac2a185ad080221bc26480d9073628e214fc5430b5a1004095844b053e153410d44dd87b202ac11281f509920c541d144c5898a2082022c14f025601143f887ad0f0a1f6c3ff871b0dfa)) (q (ReplayFast.packedGroup 6 0x19ec16883010622115422e83f7018a141c50280cf102607bc532824b0226157433484ed0a461c4a0f7c7010ea21d2c4ed874c80df166407581050c3a03ec21382d106b201bc0c2c547063103ee21384e909ce1404006845d01f60e82082c0eb0b32152c0b58a0305de21bc0828185084e15b416880fd052e0e941d041ed87160bb20c2c59901d605ac4378340820b05ac2cc80eb140621bc29482ef0382166407584270ada0b441d08311020a141a0b5c54902d61f1207ec56d030a03f20b5c16b0a92183a0d9c427038105ae2cc854b0602188407585490a8e14fc2948537105211ec0fb822303da125c0b581b30e6d05ae0b5870c83db0c0441482230e521e2c3ba829d0a2e1c320d9c721041e09c20b5c7cd0f92276c3e341598a9215e20a6c16b0dbe080c38e40eb8a921f1429080ea824f1bb4045879c81d70f544e8406f8b3214dc29484a3036603ac4c3823500dd02ce1f3849d0a51024e409843c80c30f544e24015802a02441198333043621cc1e780930b4a087c030828f109607b40f781590ada02cc2818a0e812702441b98872809f18ec42984630aae0b3402740918e92146c50a4015822a00543a3809101261d2409384810e01024e1e9873d13be1d4c2bb83fb016e08e411887010d0e1b22048c0150e8e02dc08a873f012208dc11c82310e7a1c04364848d0a2e1a1c18085770a960532048c0150e7e1d1c08a874908fe0a1c39e855f0ade14843a0809301221c04343871c850f16944ad85210e8100561f28225128a21cc29c83fb0b2e12640158015087a0a1c3bd851b0f090a1e08a8317128a15bc1f282250a7211ec34383c30e25096e2148888842f085c3134243854a156a109c3cf044a086403c41ad879e14e443f822500f1069601c80e282530f3c47241158aaa0454167851b0251060e472807882531f7425c87e881630f3c4f580b0822b15541d6410188f60c1a03ec40d11f5005604b83e5128a10b42d188aa8027096c0d28213050e21d40f68013048606b40948183110d004e00a81010025005603e8101002903d626f84f5022a03d2057c0af058d0aa6331812d134d043613e810d0551027e1ed809e87df124c43d43d78922207a1dac10b11a507361918321069a073443d434f87ca14f2146c5970a1509ae135891103dd099e111840681630f3c049821504361264146826701610c06180875c85bb0b740044187830e018c1a78458867b0f5c4aa431386f2111217ec14f05f90b262c982c880f7155403d430b8b1e23520b6c57502d90ba610283ee80cb07e4032413b890a0ba206ec65d06a902b600b813a80330ed400c405b815a016a00ac01501b9004e00980dc8167004c05942fd8e261bcc3c887eb0c961dea03fc7a30eb20cf403f42c984220c2a14fc7c90f9a15cc3e7419189261af410f882b032215bc47782fc84db0a7c263879e81a7133c27f40cf8b3620a205ac5ab0df902ae06987da813f02ac112802b05920bc404f40a9885a010a048c097046200ac216809101520c4c173862704da0782054c0a9119d0246067823107ca235c07d8091143202d2149c097052519de1f285388ceb14143ff455f87ca14da229c5050c9902a611883db0abe02a422988d68cc721f40e9465987ee25ea326ca350ffd1806166862a89c30f6c05c84438a9a05221c4c02d0c01098624e87ff087a138438d40d1801214dc2b7853908f6150c2a484b70d761244039838d07ee03443fc88050fe21e643ed87ff096a0dac03685b481a3002429c8073071a0fdc2a185490a6e12dc24886bb125e00ac130856f07c60e242a880071496106403c88d30216110c0688a38888719b431a84430a36252a130c0090a7201cc1c689bb0a86152429b8659092216b413081470c9919760a484a28cb3002425b81dd0b46128a323c09711550cbe290889285730f842ce41dd80120f7c0ee8148852b0f3c10a41498012150c268853b057211ec24e80390a92150c071830d0cf60524197837b07720fdc2ab866b0ca6191c3fc87ff0fe20a543cc46478cf60cd416188b914690ae62a482b90a8600242a486470c02292a323c00907be14e229dc5490ade1acc07283df01c608d401c853a8c030f3c4248539046a16b20a4c5430291066637781fd0e8901360cc814b009a03c2146c28d0dc21c74103873c8b071e1439c82cf101910ce248890e86b71ac427686688277125409d435186520d6c1a8843281fb0ca407e898684bf180c12f42718e6609c437f85830e59048630086e502421b7a300c6010416081c38246018e42084437f4329930e03ac037416986d6070c30086510bda184c0b4428d86520a34390463f80121e72076c0ed0f090f0e28d871a83df07bc0f683c300260562262c53f0a861312319c60d0e8503b628e877281d7261c02580ed1239018603080ea8c4315243e1461d87aa14a2307c5230e85183629187c48c03123c51645fd89220c1a2e8c3df103d16e624c822306e614e22d8ca2f055516ae2d185a70ffe196c3c245a987c20d0a2cec5390a6e125c2d6458d8b3e055a067c3e50462025c067458787ca161611b853887e30fdc1f887ce8b0313cc21c8785025628b22bdc7c90a1a1f0a2bcc7c50ac714843d743858b260dac1c2440b8816002202fc9611411017604c8411071d016e02d805f00ba00322b0c54d0f9d15662cd882a8a0b) (ReplayFast.packedGroup 6 0x4e001866b0c92194c33488e90ff21ffc03680130e3601f43f384b3099a122c4d28805016a243407787db0d66033c27b836308560de400f40ef8236280c1f383c680fb01b43fc80030cd6194c009871b00fa1e644d287ff091e201425a80b5019e018603087f0819f1ffc3ed86b3117102d63ff878501ca230203ec4930fe2148c3a981c510fd004e0a0805f0f9e150c03e8013149101f61ea8a488027033c402400382aa1eb400183df002602d4268810902b201f4077853082b3000c00981dd0f9d01f605a88050f0a1ffc00987f900fa24b412987e70966155c07080030872055436c86a500da1c6c17f848b0ca223a415e84028213004c05a84d102aa1eb400183df0e7220143ff87f905061e142d3853301df06943e740b58ff21ffc00987e7096605543d68003016a1ce41ef859f0a6611ec20785370a8a07dc18089b9071a020416684630c8617ec0ea81d7048e04d43c282350e3502d60aa87ad00060f7c2cf8262802705543d680030026167c1ae840f07be14cc250858d021226e41c6846b05ce1594077818713a9004e0aa87ad00060f7c3fc87ff100a004c39c82830f0a169c29984b70f9d004e0aa87ad00060f7c009805f845e24ba009c00302aa1eb41ef84510ffe1fc44028a0300fa1e1421787f9096a01b438d88a30516148443f886f0ca21efc25b85ed01d602d402f812d0aa6097445d400382aa1eb43ed89a502ba1bf4001804102d605cc3cc87ff0e3601b43d687f1148e148c44987530092004c0ac4173892a0e24524416b934a1fe43ff8805096a1acc39c80e78d262412020c35d0d7616b411a80350095000e0ae86fd0ff21ffc0aa89a5100a12d435987db0f5a1b64352806d0fce134447987cf07ee0ffc1fe81490e36122c0b5879907c20e34166803908c618e431d86450c9e19c425681bf09de13dc48b85c700820d8c3c285f10c3e0c94001817f0476039c115853882d7122c25a81591172194432788e900d61ce4115823e82bb1fe43ff8155134a201425a86b30fb61eb4036815d0e3605ac3cc848f1172194447481730fce23cc03583f7013a1ce20b9c06d0ffe269440287f9096a057438d816b0f32123c0b9823704621e14438873882e705543d683e501a21f3a0b5c155134a1eb40b5835d0926161c2d6416b82aa1eb41f287f9134a201435987e709a223cc3e783f7013a0e342c180390b0905760aa89a50d6620143ed87ad0472057435d814082bb1fe43f887ff096a1e6452382d909061efc327804f0d2e1f9a063c49305ca213c06383d082b31e1424785810296195a030c5210a461efc030875282ab0de421541538a7e1f32069c4b501a5052e1088033091e045c1e2836b0bc6185c31a80bf12ba0e1404088b4828f089433b414182921f3a09fc54b060104ee14187c6827308ac0f5411b87be280a069c0d311b9046611883e5085a191a036c335023201b42a4811a80db01b43f8411b8f8a13643e34119866a19d2082c165027e27ec1e788bb010221bc0cd80bf0ad611d42f0839f059a185443340138026154a067c3cf07b215540b940cd879e0f5402288b080fb01c414c407b83c2051c06681de80e31554072806f0d95000604780010301012e172849307c20732024c21910fe128c00bc54d01a1003607583d500ba01f40068449081a104440a89f3139226f41c8400d80ba03ac1dc89e5001a0b14175804b0d42129427e400d81d601744f28081077226a403e859f0b4e15bc1ea806f05a20e8c08c84250852012c024800d0cc2135c1758017029601c429c8223087a019c0678a39044e046c388807b0fc2070c2a781050601046e51a81138a360d6c38940cf900a1e143f380cf0ffd01c6040856f006e14b4251829102aa05dc21e8067060201c40da81ab095e19ec082880504021e12082c227048e09e410381d510da0a8a03ec0eb07aa044c16883a30852046c082866100f9046e1ea82211091046633386a107e5044e1ea8537109204640f4811282330f544e0411381d605741ea805d01d601e202ec3d500ba212429b822f094504161ea82d1074610a407ec66107160bac1c8405d87aa0174075803701fa0b441d18425085211242b8800d13ca198410c887f0946010e0aa89ff035205dc0a0813900860b7c02d40fd87aa01bc07e887f094103f61ea80eb006e14b407e8571071a2584062825b094611340ca815502a61f8a07ec0eb137e0b14206833901fa109417640b580de1e6405a871a81fb0f5402e8a03102a082422d40d58f0a1c6c06a87f081d701bc1ea80eb0236096c19e8425005d03ee19a856881d7079c25040cf86b61c6a062c4a100df1664075806f07ae14a429b8493019e03f442280c501f503f62cc80cf02ae0702067c59901d601bc1eb85290926033c0ac80fb884e0e7c1658986819f03ec075806f019e14a424985990a6e1524157811901fa15b42bc839f07420d640f640fd81d603ec06781b281f7151c03780eb0a52124c2cc83d701f6109c2a5810501fa0c641a84105884e01bc0758529092616641eb825b05a20ca41a6850681f715243e285490eea01bc0758529092a1524386806f01d616641eb85210f6e1ee449d80b308621c9a059c4b5027501be0b5859901d610c4075842700de24d421380eb074201bc059861d0b3203ac08280fb0a6e07dc2138621030a0034275853f0a96))) (q (q (ReplayFast.packedGroup 6 0xcc412c803f00c2006c01d825700ae1a3c3ba85c70b8a16942f885d5000204b409a80c30e1900061bc85e50be6092c0e981d9000207f410587430a161c3202bc8530aea1a4c2a68114807f114c12585550ace1acc429892d0a361f142a687e8807b15cc22f401d8ace146c32684a10fba24e43bd401b90a6204400d801d08c2045401e863f003a11842f986bf0542159c0e8823b007e0f0c1cc40558a720e3c029c1f7125501462f98514807f006c2bb823b05661264058403d854217cc429824b145622942a685f30a2a1f0415886ec803b00741bc8060803b214c40b85f3003a092c0ea808107ee159c28d8a4b11f61e8a00ec01b10a6205c15081d103ee081400e803d0e12048438883e511c500f642988170036007410381f903ee155424c803d056207d433b840104e900f637086e90de213e428e8978803b081c0fc82a10be6214c125855506f228ac00e803d0dc20fb437785a3089500f6158800904e9007610282a103a20484388870f07d20f5a00dc853102e179413c888501be204419880c10aee062c1508567007617cc12581d1003a006c03b85c70b8616fc2f885d30bce00f422986b1007e074c0fb8205040e023c515851d00a21c34480812103621c2a028c05109b6245449f86eb07d213e2028c0cd125e1bc427087c2807f205c06f8a350506062402b80d6807b214c40888170662179413c888501be15dc0c5803b049617cc060801d01020fdc2b388fb149500760ea81d9040a007409184530b8e1ac4052403b88f201540298051007e00ec01e851b0da9030e0118499046a072c1f283e102f502d604081d9025a11f2044c5490d71011e2a484a10a92004c02385b90011011e02385490886004a023c3f70a92011c1f1854301fa030c009844b09f2113c04485490aa21db4009844b0ade088c4028939020e1ce405a836f01b219a409680db0cee188c4b887f4820f088c4ca40d9802607442dc80d881fb15241aa8013092a0d52023c54901fa15340e488030006102c02340fd8a9203f439c810908fa050c4dd8009020e200a084c0130e36083440140fd83ee1524084812b028a03f2095c1e5054e11f2084c1f70a92041c4018013092a14d402f844f070e0112083c527018503f60098a1e8187152450f40a58bd2029205ac0fd0ed902ae00980618012119a017c493108d004e03e802f0186124c009873908560f8417286bb085e0f24023832308ee0db42784013818600bc0098785127227dc0e34013898a2014061802f016a1f6c12880130156240c33484dd00c21bf2009c4c5100a1f6c2c7810700261d4a083c6bb05ca0d741f0849313ea0c8c28483ee818702d438d87e7020e1ce409a87f1090210ac061878500ea081426288050212153c180881d06de292c2fb83f70b9a18041dc4109900a1f9c1678686820f030c01780b50942292c10c83d9098a1672061c7cf005e002400780898a9a000a041c65b00f7052c2f74075898a06ba017c02f1495012604b807a805f00ac02483db02aa1eb4250888d11a6255407f8357005d016606184fc8093012421540298422045c01983c50bba17ac30186110c5e022405e80bf01ee0c244ae844100ea00a41a383650bae176c2d980590266068c15d40498e361e6437e8033016a1f6c1e286d90d4a1b341e788a300920e8c4f980a10832041c3c28117042202f42ee85e10bbe17cc30a86310212131440281af12a211043f883f70f9e0ffc24383b911f60b3404082f50256124443f873904a2076c04185ae82570b3418141098fb61ffc0958882820f0f3c439807c8093228c1e783790e361e6437e8033016a1f6c1e2839705e6012416687f109fa121c05083090c22186442985c9017a1e14414821f10e616842b7884f00062014251854f07e20b9c236830114c603f63328738817b045c10880bc80930f3c1c8808107720fdc451871b0f321bf401980b50fb60f143f881ad042601e424385370ade01243f384a3098a03bc4028785022e084405f85dd10a608fc42c80cf0ff101261e781ad092201243e740ef879e060a06ac3cf13e60e8c08380fc816b04243ff85a308560f7c06a80b50f321c6c08487ff0856168c39c815701de050437e40ef8ffe1fc43df82fb0ba212443f3813500660edc077848710ca18aa0abc71b0e7204243ff842b0ba212443f38135098a20143f883df0b4602d43cc853703ee055c37e807900660b341b0862b02a2190c2e687530bf619ac11986c70f0a0c04128854f03b604540408a0d0ab9055e08487ff0b4605060ab88a2821313cc03e40ef8f9e0b3407140d58fe221bc44c40cf8a9e0c0205ac00b00fb1584001400b8b46002a030c3eb0d7a124c48784a08027004c1fb8998802709440fc82a8800726945248013085601043fc80030cd223a42fa807d0e721e6400680610f0a201412880e507aa1ffc3f884830976035203ec80500fa0984428407d8ffe1ce440280b50dfa0f5425a878504a2081c03e84890ea607cc3538081025a0e444d382cd0fce23c43f8407d8f0a201403e87fe816b271c204878500fb1c6c05987f080831fe43ff8805000619ac32987db00821e6416c87f08083010438d842b003e0502020c0130e721fe43ff80030cd223a403587e7003e02ac3d687db100a01043c285ad0cbe25bc37e40418ffe12d40c888a2803f0d7402084a70b59) (ReplayFast.packedGroup 6 0x194c31a85bd000a015c155843f02160d1408784b10a5a11c206ac467000601bc3e0802f0b2a165c05286ed019e1ebc00a87430f9a15bc3e481f907b602e438681c301aa0ba4139890481ab094421d85b10161033e00a827e814b00543a1832d08ce000c03787c1005e16543e680150e86197c3ce81f904a2165c3e4856f079e029431a80b10cd217d445386a7010204b41c789a707ee0e143c540b18a8e04ea052c1f904a219b42fc855b0cb2229a00ac467000601bc3e0802f0b2a1f3415080150f5e022437680a50cbe1e72052c2a108ce000c03780890dda00bc2cb87c90f8216543e6856f079e13e438680350846012c304814b0f15022635e83db09f200ac00e809e802b02243ce80a505ca1e2c166802f08ce000c2cb87c900de1f042ca87cd0f8a120c31b861110a60054067813a814b02243ce802f08ce000c2cb85270f8a029437680b301621e2c47b8493068502c601784670006165c3e48483016102ce2a3806c816300bc23380030b2e1f2403787c106d616543e682510ade134c258846f01aa125438640a58f8a00bc23380030b2e1f242ca87cd0d2e1c34059808e811300bc23380030b2a1f342cb87c900de1f042b7868f07f20ea441a86690cd619b431186530c6a197c1c081110dda1af43c582d31192106c04487c5090611a445b84c3014902ae05584930b5100960a28495045e05e40be81a7004a22ec0ad4087898a1f32038c51b000500be017803a80a71ebc01cc51d000500be017877500de1f0401c84c509221f3429a858f03ee03843768117027e092402987af10921e7413a824304e61d0c32f80d90e51014e0178775007213143e6813f049201bc3e080e10dda045c248853503ee163c48783a70a8e1f1c293868f0a4a1d0c22580d90e1a1ca432f80710f3a1774301862f11ee225435a8277036e0ec404381bd00a6014405883fd06ca0c2a070c0390922243c49e83db038100e607086ed0c6601bc3e0802f0eea045c2b389050a7e1f3412487c90a8e1f1c25a859300da112c38681c3042200e420f81010e5103863e285230e8625ac2b140398f82164c2b3853f120a1f3400a8603084500be01d85470f8a00bc3c5803b00de1f0415087c70c1a1d0c01c88290a7e1f243e688970f3a14841e787ae81bf1f1c3e087c900ee01b424784b5117100be01d802f09261ebc2ac827e81b721342b140bf822e084405e8a11017d03662cb85fc81af0f2c00140bb817613f206ac3c502d103361ef85a310dd016e02d849a818f0cfc4df80d4818723ec1dc808105ae13f2060c61b05b501261f28231009102a6118867705c60c7405440b581ca01bc2bf4095818e012a031c405012a0cac1a5806308aa115c15a895e812b101404a406181c20182058c4bf097a0142023c01f015500ee2338002805300ec0238028814b00ec02380f48113011c01d816280fb00ec02381b880d300ec023819e80cb011c03440618076100a002c0470076001202bc04706d10156023803b0b9d014e01d80470b95014601d85be809b146c38940478d82146c04486cc803b0f944ab88d301fe03a2009c2190829000e21587cf003a0f7c00987e70a9a0f5c0014013803a004c23080238a9a077200ec07d0856004c00e8023098a143c009801d042a1f6c009801d00461e1437e811700ea1ce43e78047071e020448380130b7201943a9401d8fe210ac1bc832e802308d42d281cb09320044305817d024a0132000c01500021fb200ac549086e0006000804110a6092c0308057000201bc02a80770082015400087c3016202942f98051002a1a2c10d81e7003a1b1c38640518002015412585f3014a015c2b783f700a61ebc028828d0a4a0242029c3cf11f6014c29b405180aa010402840b18a8e000202bc0010082214c02b86928003015400087ce814b015400087cf00aa0104429824b0aaa01bc13a80618aba015e2a3811480ab010400085490fce011c2f9863b0496002402b838d04d2015202bc04100021f9c429855507be015c3ff86b308bd015e1bc88930162004a020c0010aaa015c03085490026029406687bf00120f7c2a68041016316e41d740a5800201842a48013008e015c2f98853049615542ae8665096200242b784950a920f7c1f080b50a7606bc1c981cb05ce03c2030c63300021f3c12580b100de214c03080a481631f2424885970a6a24f40fb80718be6092c0ea8057024e0f3c2bc40578be6214c02b85330a7215bc0fb869311b2207202bc0570002214c1258491092a01c400980fd0a0a0296496808f8a8e1f1a02bc0010036004c2cd85330922015c000801300de152403bc7c900c3162c3e040578be6092c000801b0026239c0fb81d5010201bc2a488530aaa156c1fb838f04e9006e11a892e80030184000801b046624ca00dc01b044d00fe1ef83d6803b07440a6870103fa1b72000c061003617cc125803f00021ddc2d2801d0fa2015c0e980770e1e1264285834f033101de10581fb0dde25143a24057825a04d4061870e803b00fc00d80010eee16940308567092224e44248914800300fc279801b0002118400e40398eea24e43a1400190a6092c2ba855b07ee1a4c19884b104b200fc2798061003600ec2f285f3022a12a400087790f861a542d2821d031e062c0ec828101021d1c1c980391055000642985750d260454254824b0ab6)) (q (ReplayFast.packedGroup 6 0x1f142b1803b005204e424b878b000a1f0c26287cd006201bc09485470f3a09d414e82d508c619042e685bb0cd60e0c2ae8081048a0c9a014c7c5000a1f0c26287cd0076165c018806f0f820044386868f0eea163c01e84970f16010c180860d0e8621bc02486ed0a421ebc1e7879d04ea0b5442c8853005101263ba80430602004401e849700561e2c01d806f0f8213143e6858f000a1f0c2cb8119119e1e7413a87af05aa0f7442c4043807608ec09f403d8f8a00ec2cb83070c1d00c6008870d000a1f0c24087c4805f1304053803c804f130451840138aea0b82008c4c50f8a004c008801504e9004e3e280130f820056037807080271f1403880130dda1a4424c87c9000a1f0c3e2847b047200541ce856f00220fdc2ca87cd0982009c29088b90f5e194431e83b8804f004c3768691093202ca009c7c5002618cc11180da802718cc01780130e5208bc00a83c5016e0ecc01b87c50ac600143e1822f002a1f1423f83b300220fdc0168295077223ec27e87cd0f920b3404c836b0982146c4788043000619040138617013500861dc80bb11f5004e3e28563005e10e400883f7005a0f3c1dc87cd059a1f1400987c90b4a165c001826702e1004e00287c30982146c47880030b9a166c33586b10ee9004600280110f3a008408f80310f8a004c3e0800d0ac5004e3e280110f3a00840098775046a036a009c0110f3a00841ce86ed023e1e2c1e280490f8a00c43e480130e5200141038385022e18c42ef8563073a047c1e7884d00f2030c11180c6809300443ce8021109214d43d7822304fd00c6008879d00421264285884905350086009872900221e742b78021098a12642d285970b461f343ba80030f82094440b866d0cde18d42de86910dda045c32a80310446099c42783a7083a1102010c0110f3a00843e6802d0b2a014a010c7c50f9200143e184c100261ca4008879d0a36000c037859b0f821dd434d866b0ca600843c589f10c1d00863e4851b000601bc3e082d9011d0056293878b11ee27ba009c0110f3a00143e1822f07661e2c009856f0af200b414a805d109e1f343e487c10f8a146c001859b0eea00541c286ed0232286404b809d02ea0cfc20b80f303c9005626089ac802700443ce822f109a15e2008c0050f86004c37680150f82015c09b878b00221ca430588cf0f8a01243e44011800a1f0c00986ed00ae04dc3c582d5002a1f041dd84c50f9a08e40e8805f000600843ba807b00ee126419b80110396032c1be82bf0582188c144824504de19a42ae84b101e101ee02f8003000a1f0c00986ed00ae04dc3c582d5002a1f041dd84c50f9a0df431186690825008626287cd002a1f042c7805f000600143e180130dda015c09b878b05aa0eec1be86230cd200842a3829c80bf001400986ed00ae04dc3c58015098a0de42bd833707b6250202bc7c500ae1f2402dc59700e1015e26287cd002a1f0400986ed000a1f0c26087c50afa10243c5404981f21eba009c7c500e2054c009872900921e2c43083d90af10126009872900921f2424f803a80931554279804900ee01bc14f4049800a1f0c024855506f2143400287c307aa0eac3d7404980261ca402480050f8608543e4816f0f8901261d383bf10c21e2a009c013077a00be3e0801580de00ea009c08b000a1f0c00a878b070600bc3ba80870c4619a400287c30026094424c8a210f9100be00287c3011600543c583830c4a173410d87c90782016c3e34015810e1274045837f002718a431185fb0cd2004c10d8775102e0944001869f051a1d0a009c555000a1f0c3e484c10aae15bc42b80b4800b00bc00287750b3600ea002c02f0a4e119c001806f0b2e001439480130f16124c1878015006a012447b82e50399012601784670006165c00a80050e52004c3c5830f006a124c0378595009214bc02b82cd00bd015e347802f0ade119c00185950f9a01bc3e085970f92001439480130f160c3c37680150e1a09d43ce83bd009208643a1837d0422070c08b8629106216f4317894d04aa04340dd844704a6015a02fc13d08de0c8c02f889d09a9017e23783230642132c4cd40498092016e233854700050126009878b0926232c3d78467000601bc3e080050e520c3c376879d077a00bc2ca8275002a1c342cb87c90f9a15bc3e383f511ba180c334894d0c4609143568312802b001439480130f160c3c2498467000600bc2cb82a110c208bc0a283b302ca009418d8472802700143948353005e119c00185970f921f14241806f0f820014394801500921bb41e281170e1a00cc10882c907ee004c295852d12e6017c3a185630092041402d405f842200cc0e1848302a201ec0b34013800a1ca400a80490dda1c34019802f08ce000c2cb87c90f8a120c03787c10b2a1f34009874302a20dc409f4013802604b40414015805e119c00185970f920a842ca80050e520c1400a870d038615bc3e6806f04ea1f0424780d3011d0056056814500be009401b80c9045900160178467000616543e685970f9201bc05286ed019e1ebc1ed80b90e1a001405880950cd61e2c329854701bd001606a802f08ce000c2cb87c9014a1bb406787af07b602e438681c3002a1d0c0fc85950f9a094403787c10ade1a3c3ce8275106a198c08182e90cd219ac336866f025a04bc0988081011a021413d827d0c46) (q (ReplayFast.packedGroup 6 0x12c1cc401d80a601c200ac061000a051c00e83151119002e01480530016000c25082b30446008a005c00500a601d40018029098a011c00c80390602002c28d84a104821cbc0a380148017014c001849700160aca00cc02b003200cc013802500d5009e0308033052a00a2012c033045e009c01b849506ee0092019c053004e00cc0058a4a8067131402b80270032001401c814f00fe014c00185ad00660f3c43789328067001426280530b5a00e4042821900220c1c1358006804f00440028549008a150c15c8219004d00ae16e8010804f014c0424023800a00b41e7840680331534008400d801600ac002803906021dec3e987130fd6003400c80230e5e0bc437989cd04f21442011c00501461c4c3e9877b00720c041238205129a06841da86f28033001400587eb01461f4c0a780390602181430186070ca6064c03680190e5e00042a08046803317b42ef800d0f221c4c00287d30ef6002c01582f104321bcc17e8211022e0f140198374801b149c499858900bd002e01c84c5008e015c0058491001a1e8c1e784330006090425080570f460f3c002839b00720c04044887f0e5e005653380010c0500362628047001a002c1e7843300e1003602b8397000a00e418087710f3e0d2438480090f0e260c24388590cd219b433785df0c2618d42de85230122027c374826d042200cc17c80f70031002e262804700ae00ac00280390602002c3b8879f06921c2400487a30f0e1e844c188590cd2177c2fa86bf0a461c9404882f10432017437480a10085002e262804700560014006843500161dec3e987130de61e441e28511022e084401c830110aa05b430283f70bbe030a005c00b00b62132005c00b001b024c00684c5008e00ac0028039060200fc0008603002a21342cb800304f2146c499801d14cd005629380150122147c03b401580720c0426280470002177401f800d023a00141128213059a13f40508015004e008c38986f300861e42013c7110de2010c3c7402383ce1314023803909ca0c0415b85c10786151c28c40158fa61c3c2e087d0801b020c002c03b00ae00142b7807b0ee20f7c00a877b0a6e1c84005c2190a460242002c02900de001402c80cd09410016002800b00460042005c00507be13e40624005801a0f7c0028011096e21fc0624005801601bc3268027000a1bfa013c039060200ec005806f00060034020890880170044006800b00de03b41ef84b70a72038c173840512e6236c01c80eb08421534031400d80162244028800d00761de4260876f0d0a015c21c801101c60b342a6877d00da118c474803c801b004401c830100de00ec001802700a2092413c800b001a0f7c2aa88db0102153408a84d10b6e0694034887f00aa0242013c00b07be07dc251853880170f7c01d855500de000c01c80590016089c02681ff042202440338293042e025c4c2819701520e52005c00b00720c0401d806f0006089c326824904f201340138a50810b24cc00140558a4a0152034c6ff0e421cb413c802680b300ec037806880170f7c01d8451002a002c0e74021879e0e3c1dc80590041020e029807480f701bc01d8577000501de029805e80d705240084069802a10f2030c4010021010e1e2804280bf000c401405d83e21a0424d40538a920042002c005007500fe11380d6802b01bc0018005044d002e1ef84f900de02aa002c053002a01bc001803f022a204433487dd000a044c38987eb13ba002c08e4005807e0774002403f80de00a41ef84bb00de000c28d80c5005200fc03780030aee0f7c3f5871303860104180805d07ee153c40b806d0fd219ac25a865310e213ec23d814f133e0d7c17289f5064501760378003005200fc3f5871300820c042a7805c8083010412f405d8e261fac03687e9096a21c44cc814e80af0de401440558ee61ecc3a0870b049207fc01340538a9a0012028c06f0c9900ee023806f0a8600ea024c3e113dd00a601480090075011e0148a388037124c02484c90036011a024c5a71435010e01980bc807b194433484ef06ce2374496818d00c100e62a88004803300cc0db8019017d00c601c80298a92001200cc5d900a9004621b80058076054c01d854700521f2400287c3098200ec037807700621f04008870d0f8e01b401e872900861dd40e188c112321944327824511d2177c429823f0bfe21741188219025a013c376874303c61ebc0408018808700f4394802900da1f1c3e480050f86130401d806f00ee155401887c100221c3413283a700861e7413a885d033a01a4334866b0cda1e2c47485df0ca618d41f585ff09de1bb40af816101ed010e01d803d0e52152c18082650456166c00287c30f8e00a403687c9098201bc03b80310f82004438685270d1e23f447b884d0dda0dac06f80330f5e134c2da86510c9e093c12683fd11d2184c316805108c60bdc06084aa807b00a43e387c9000a1f0c260803b00de01dc2b380110e1a01ac2e6866b01cd00a6008870d00521ca401e8775040a00a439484c50f9a00c401d85670022010c386403d80521ca4008870d007a1bb410584c50f9a00ec0188567008700143e18547120a1f1c363882d047900f601d897f000a1f0c1e9878b00761a2c3ce82d500de131413a80110e1a00a4394813500621f042c887ae805300ec2cb87c500521bb446785628053) (ReplayFast.packedGroup 4 0x88355002200742a48913000e0004001802904560014182884f0022002c22184a2800f00442a48003000200a40948a4a800700442a480031496002400085a511fa001418283cf01de2134424887300e6031c010400380221534008854900060acc0088009000a0c1400083cf000e03740688073046e01e2003c0110a92000c0008009109e087c4994005805200c400280530006003428d8015010a005c00083e10a26003c08d801f061a1acc00186990fd61f74389800700720c04142800107c2144c02384c10456213c23d804f0032193c2e6866b002626bc4d8807d09c60192003c001001e1fac1f080150a26011c08d801f0fba1304115884f08f61acc0018039009e19cc00880070a9a106407d4019800208ac427847b002e08a401a83e110d61194231812d059a298c45d83cd06760ab418f80af10b5005600b8001001e0f8426280010036005200bc001046a012200ac43d008e000c0008039060228d4499851b009a087c3ee899f005d0036029837a800b014c002400b879e00041158016800b0b0c001400180a6021402b801d0f46014c00e80610016001401c800300ea090400081470112089400a80230945000600c872f0016001401c830114ce181430185f50002011c0168035001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1872515 : (runProg 6 (evenMask 217) (s1872515,get4 s1872515 0) p1872515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h45 h58 h59 h115 h122 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1872515 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4165,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1381,Z2346,Z3613⟩,⟨Z421,Z1547,Z2651,Z3910⟩,⟨(R u71 Z723 71),Z1783,Z2891,Z4033⟩,⟨(R Z1027 u5 5),(R (R Z2141 u41 41) u58 58),Z3273,Z4099⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1409,Z2409,Z3708⟩,⟨Z474,Z1587,(R Z2695 u115 115),Z3934⟩,⟨Z789,Z1849,(R u59 (R u57 Z3013 57) 59),Z4050⟩,⟨(R u7 Z1124 7),(R (R Z2219 u105 105) u123 123),Z3303,Z4116⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z1453 u25 25) u61 61),Z2458,Z3782⟩,⟨Z554,Z1639,Z2764,(R Z3967 u115 115)⟩,⟨Z882,(R u70 Z1950 70),(R u125 (R u121 Z3136 121) 125),Z4067⟩,⟨Z1178,Z2239,Z3373,(R Z4132 u45 45)⟩⟩,⟨⟨(R u71 Z311 71),Z1518,Z2541,Z3866⟩,⟨(R u6 Z653 6),Z1727,Z2813,Z4017⟩,⟨Z963,Z2016,(R u125 Z3187 125),Z4083⟩,⟨(R (R Z1319 u89 89) u122 122),Z2263,Z3436,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1388,Z2361,Z3618⟩,⟨Z434,Z1564,Z2659,Z3916⟩,⟨(R u71 Z732 71),Z1823,Z2899,Z4037⟩,⟨(R u6 Z1063 6),Z2158,Z3277,Z4103⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1413,Z2415,Z3715⟩,⟨Z507,Z1612,Z2700,Z3944⟩,⟨(R u65 Z830 65),Z1883,(R Z3078 u58 58),(R Z4054 u45 45)⟩,⟨(R u71 Z1144 71),Z2224,Z3311,Z4120⟩⟩,⟨⟨(R u70 Z277 70),Z1485,Z2464,Z3806⟩,⟨Z568,(R u65 Z1679 65),Z2776,Z3974⟩,⟨Z894,(R u7 Z1978 7),(R u125 (R u121 Z3143 121) 125),(R Z4071 u115 115)⟩,⟨Z1200,Z2243,Z3380,(R Z4136 u45 45)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1529,(R Z2567 u58 58),Z3876⟩,⟨(R u70 Z670 70),Z1741,Z2841,Z4021⟩,⟨Z977,Z2025,(R Z3235 u61 61),Z4087⟩,⟨Z1354,Z2268,Z3495,(R Z4153 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1392,Z2368,Z3653⟩,⟨Z451,Z1571,Z2684,(R Z3922 u45 45)⟩,⟨Z749,Z1831,Z2911,Z4041⟩,⟨(R u70 Z1086 70),(R (R Z2167 u105 105) u122 122),Z3282,(R Z4107 u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1417,Z2425,Z3760⟩,⟨Z521,Z1622,Z2753,Z3954⟩,⟨Z856,(R u6 Z1925 6),Z3098,Z4058⟩,⟨(R u71 Z1153 71),Z2228,Z3319,Z4124⟩⟩,⟨⟨(R u7 Z285 7),Z1494,Z2475,Z3828⟩,⟨Z578,Z1701,Z2800,(R Z3997 u45 45)⟩,⟨Z907,(R u71 Z1994 71),(R u125 (R u121 Z3150 121) 125),Z4075⟩,⟨Z1269,Z2253,Z3386,Z4140⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1534,(R (R Z2589 u113 113) u122 122),Z3881⟩,⟨(R u70 Z677 70),Z1745,(R Z2855 u115 115),Z4025⟩,⟨Z987,Z2059,Z3265,Z4091⟩,⟨(R (R Z1372 u89 89) u123 123),(R u125 Z2316 125),Z3524,(R Z4157 u115 115)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1405,Z2382,Z3660⟩,⟨Z466,Z1582,Z2691,(R Z3927 u115 115)⟩,⟨Z775,Z1839,(R u59 (R u57 Z3003 57) 59),Z4046⟩,⟨(R u70 Z1102 70),Z2203,Z3296,Z4112⟩⟩,⟨⟨Z190,Z1421,Z2435,Z3775⟩,⟨Z545,Z1635,Z2758,(R Z3961 u45 45)⟩,⟨Z873,(R u70 Z1944 70),(R (R Z3102 u122 122) u123 123),Z4062⟩,⟨Z1170,Z2233,Z3335,Z4128⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1500,Z2484,Z3832⟩,⟨Z613,Z1715,Z2807,Z4013⟩,⟨(R Z947 u115 115),(R u71 Z2003 71),(R (R Z3180 u58 58) u61 61),Z4079⟩,⟨(R (R Z1294 u25 25) u58 58),Z2257,Z3425,Z4145⟩⟩,⟨⟨(R u65 Z396 65),Z1538,Z2613,Z3902⟩,⟨(R u71 Z714 71),Z1752,Z2881,Z4029⟩,⟨Z1001,Z2117,Z3269,Z4095⟩,⟨Z1376,Z2341,Z3569,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4166,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1383,(R Z2351 u45 45),Z3615⟩,⟨Z424,Z1549,Z2653,Z3912⟩,⟨(R u71 Z726 71),(R Z1795 u115 115),Z2892,Z4034⟩,⟨(R Z1053 u69 69),(R Z2143 u58 58),Z3274,Z4100⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1410,Z2410,Z3710⟩,⟨Z484,Z1609,(R Z2696 u115 115),Z3936⟩,⟨(R u1 Z798 1),Z1851,(R u59 (R u57 Z3014 57) 59),Z4051⟩,⟨(R u7 Z1127 7),(R (R Z2220 u105 105) u123 123),Z3307,(R Z4117 u115 115)⟩⟩,⟨⟨(R u70 Z274 70),(R Z1475 u89 89),Z2459,Z3783⟩,⟨Z556,(R u1 Z1647 1),Z2768,(R Z3968 u115 115)⟩,⟨Z884,(R u70 Z1951 70),(R u125 (R u121 Z3137 121) 125),(R Z4068 u45 45)⟩,⟨Z1181,Z2240,Z3375,(R Z4133 u45 45)⟩⟩,⟨⟨(R u71 Z312 71),Z1519,(R (R Z2562 u49 49) u58 58),Z3868⟩,⟨(R u70 Z661 70),Z1730,Z2814,Z4018⟩,⟨Z973,Z2019,Z3200,(R Z4084 u115 115)⟩,⟨(R (R Z1320 u89 89) u122 122),Z2264,Z3437,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1389,Z2362,Z3619⟩,⟨Z437,Z1565,Z2660,Z3918⟩,⟨Z739,Z1824,Z2903,Z4038⟩,⟨(R u6 Z1067 6),Z2161,Z3278,(R Z4104 u45 45)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1414,Z2419,Z3746⟩,⟨Z510,Z1613,(R (R Z2721 u49 49) u61 61),Z3946⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1901 u69 69),Z3095,Z4055⟩,⟨(R u71 Z1146 71),Z2225,Z3313,Z4121⟩⟩,⟨⟨(R u70 Z278 70),Z1488,Z2466,Z3817⟩,⟨Z571,(R (R Z1687 u105 105) u113 113),Z2785,Z3976⟩,⟨Z896,(R u71 Z1988 71),(R u125 (R u121 Z3144 121) 125),Z4072⟩,⟨Z1207,Z2250,Z3382,(R Z4137 u45 45)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1530,Z2579,Z3877⟩,⟨(R u70 Z673 70),Z1742,Z2847,Z4022⟩,⟨Z981,Z2028,(R u125 Z3240 125),Z4088⟩,⟨Z1365,Z2269,Z3509,(R Z4154 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1402,Z2372,Z3654⟩,⟨Z454,Z1578,Z2687,Z3924⟩,⟨Z751,Z1833,(R u59 (R u57 Z3000 57) 59),(R Z4042 u115 115)⟩,⟨(R u70 Z1089 70),(R (R Z2168 u105 105) u122 122),Z3284,Z4108⟩⟩,⟨⟨Z161,Z1418,Z2427,Z3761⟩,⟨Z522,Z1628,Z2754,Z3956⟩,⟨Z858,(R u70 Z1935 70),(R (R Z3099 u122 122) u123 123),Z4059⟩,⟨(R u71 Z1156 71),Z2229,Z3320,Z4125⟩⟩,⟨⟨(R u7 Z286 7),Z1496,Z2477,Z3829⟩,⟨Z579,Z1704,Z2801,(R Z3998 u45 45)⟩,⟨Z926,(R u71 Z1997 71),(R u125 Z3155 125),Z4076⟩,⟨(R (R Z1291 u25 25) u58 58),Z2254,Z3415,(R Z4141 u115 115)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1535,(R (R Z2591 u113 113) u122 122),Z3882⟩,⟨(R u70 Z679 70),Z1746,Z2859,(R Z4026 u115 115)⟩,⟨Z992,Z2060,Z3266,Z4092⟩,⟨(R Z1373 u123 123),(R u125 Z2318 125),Z3564,Z4158⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1406,Z2387,Z3661⟩,⟨Z468,Z1583,Z2692,(R Z3928 u115 115)⟩,⟨Z784,Z1840,(R u59 (R u57 Z3010 57) 59),Z4047⟩,⟨(R u70 Z1103 70),Z2205,Z3297,Z4113⟩⟩,⟨⟨(R u6 Z255 6),Z1428,Z2448,Z3776⟩,⟨Z550,Z1636,Z2759,(R Z3962 u45 45)⟩,⟨Z875,(R u70 Z1946 70),(R Z3103 u123 123),Z4063⟩,⟨Z1172,Z2234,Z3337,Z4129⟩⟩,⟨⟨(R u71 Z308 71),Z1508,Z2485,Z3854⟩,⟨(R Z627 u69 69),Z1721,Z2808,Z4014⟩,⟨(R Z950 u115 115),(R u71 Z2004 71),(R (R Z3181 u58 58) u61 61),Z4080⟩,⟨(R Z1295 u58 58),Z2259,Z3427,Z4146⟩⟩,⟨⟨(R u65 Z399 65),Z1539,Z2647,Z3904⟩,⟨(R u71 Z717 71),Z1754,Z2883,Z4030⟩,⟨Z1002,Z2128,Z3270,(R Z4096 u115 115)⟩,⟨Z1377,Z2342,Z3570,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4167,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1386,Z2356,Z3616⟩,⟨Z431,Z1550,Z2654,Z3913⟩,⟨(R u71 Z729 71),Z1799,Z2896,Z4035⟩,⟨(R Z1054 u69 69),Z2154,Z3275,Z4101⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1411,Z2413,Z3712⟩,⟨Z500,Z1610,(R Z2698 u115 115),Z3937⟩,⟨(R u65 Z821 65),(R (R Z1874 u5 5) u45 45),(R u59 (R u57 Z3015 57) 59),Z4052⟩,⟨(R u71 Z1139 71),(R (R Z2222 u105 105) u123 123),Z3308,Z4118⟩⟩,⟨⟨(R u70 Z275 70),Z1481,Z2460,Z3801⟩,⟨Z559,(R u65 Z1670 65),Z2770,Z3970⟩,⟨Z886,(R u7 Z1967 7),(R u125 (R u121 Z3138 121) 125),Z4069⟩,⟨Z1194,Z2241,Z3376,(R (R Z4134 u45 45) u115 115)⟩⟩,⟨⟨(R u71 Z313 71),Z1525,(R (R Z2563 u49 49) u58 58),Z3874⟩,⟨(R u70 Z664 70),Z1733,Z2817,Z4019⟩,⟨Z975,Z2022,(R Z3210 u122 122),Z4085⟩,⟨(R Z1321 u122 122),Z2265,Z3439,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1390,Z2366,Z3620⟩,⟨Z440,Z1566,Z2663,Z3920⟩,⟨Z745,Z1825,Z2907,(R Z4039 u45 45)⟩,⟨(R u6 Z1071 6),(R (R Z2164 u105 105) u122 122),Z3279,Z4105⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1415,Z2420,Z3756⟩,⟨Z516,Z1617,(R (R Z2722 u49 49) u61 61),Z3948⟩,⟨Z845,(R u6 Z1912 6),Z3096,Z4056⟩,⟨(R u71 Z1148 71),Z2226,Z3314,Z4122⟩⟩,⟨⟨(R u70 Z279 70),Z1490,Z2467,Z3823⟩,⟨Z574,Z1693,Z2791,Z3977⟩,⟨Z897,(R u71 Z1991 71),(R u125 (R u121 Z3148 121) 125),Z4073⟩,⟨Z1212,Z2251,Z3384,(R Z4138 u45 45)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1531,Z2583,Z3878⟩,⟨(R u70 Z674 70),Z1743,(R Z2853 u115 115),(R Z4023 u45 45)⟩,⟨Z984,Z2049,(R Z3262 u123 123),Z4089⟩,⟨(R (R Z1370 u89 89) u123 123),Z2275,Z3510,(R Z4155 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1403,Z2374,Z3656⟩,⟨Z457,Z1579,Z2688,Z3925⟩,⟨Z755,Z1835,(R u59 (R u57 Z3001 57) 59),Z4043⟩,⟨(R u70 Z1097 70),(R Z2169 u122 122),Z3291,Z4109⟩⟩,⟨⟨Z188,Z1419,Z2432,Z3762⟩,⟨Z526,Z1632,Z2755,Z3958⟩,⟨Z860,(R u70 Z1938 70),(R (R Z3100 u122 122) u123 123),Z4060⟩,⟨Z1163,Z2230,Z3331,(R Z4126 u115 115)⟩⟩,⟨⟨(R u7 Z287 7),Z1497,Z2482,Z3830⟩,⟨Z580,Z1707,Z2803,(R Z4003 u115 115)⟩,⟨Z929,(R u71 Z1999 71),Z3158,Z4077⟩,⟨(R (R Z1292 u25 25) u58 58),Z2255,Z3417,Z4143⟩⟩,⟨⟨(R u1 Z370 1),Z1536,(R (R Z2592 u113 113) u122 122),Z3886⟩,⟨(R u7 Z695 7),Z1749,Z2862,Z4027⟩,⟨Z993,Z2061,Z3267,(R Z4093 u45 45)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z2324 u105 105),Z3566,Z4159⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1407,Z2388,Z3663⟩,⟨Z469,Z1584,Z2693,Z3930⟩,⟨Z786,Z1841,(R u59 (R u57 Z3011 57) 59),Z4048⟩,⟨Z1105,Z2214,Z3301,(R Z4114 u45 45)⟩⟩,⟨⟨(R u6 Z256 6),(R (R Z1450 u25 25) u61 61),Z2450,Z3778⟩,⟨Z552,Z1637,Z2761,Z3964⟩,⟨Z876,(R u70 Z1947 70),(R Z3104 u122 122),Z4064⟩,⟨Z1174,Z2236,Z3339,Z4130⟩⟩,⟨⟨(R u71 Z309 71),Z1512,Z2486,Z3859⟩,⟨(R Z628 u69 69),Z1722,Z2811,Z4015⟩,⟨Z951,Z2005,(R (R Z3183 u58 58) u61 61),(R Z4081 u45 45)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2260,Z3433,(R Z4147 u115 115)⟩⟩,⟨⟨(R u65 Z405 65),Z1540,Z2648,Z3906⟩,⟨(R u71 Z720 71),Z1774,Z2884,Z4031⟩,⟨Z1003,(R (R Z2138 u41 41) u58 58),Z3271,Z4097⟩,⟨Z1378,Z2343,Z3591,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1387,Z2360,Z3617⟩,⟨Z433,Z1561,Z2657,Z3914⟩,⟨(R u71 Z730 71),Z1820,Z2897,Z4036⟩,⟨(R u6 Z1060 6),Z2156,Z3276,Z4102⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1412,Z2414,Z3713⟩,⟨Z503,Z1611,Z2699,Z3938⟩,⟨(R u65 Z824 65),Z1880,Z3052,Z4053⟩,⟨(R u71 Z1142 71),Z2223,Z3309,Z4119⟩⟩,⟨⟨(R u70 Z276 70),Z1482,Z2461,Z3803⟩,⟨Z567,(R u65 Z1673 65),Z2771,Z3972⟩,⟨Z889,(R u7 Z1976 7),(R u125 (R u121 Z3142 121) 125),Z4070⟩,⟨Z1198,Z2242,Z3378,(R Z4135 u45 45)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1526,(R (R Z2565 u49 49) u58 58),Z3875⟩,⟨(R u70 Z667 70),Z1736,Z2840,Z4020⟩,⟨Z976,Z2023,Z3211,Z4086⟩,⟨Z1322,Z2266,Z3441,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1391,Z2367,Z3632⟩,⟨Z443,Z1567,Z2666,(R Z3921 u45 45)⟩,⟨Z746,Z1828,Z2909,Z4040⟩,⟨(R u6 Z1076 6),(R (R Z2166 u105 105) u122 122),Z3280,Z4106⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1416,Z2421,Z3759⟩,⟨Z519,Z1619,(R Z2749 u113 113),Z3952⟩,⟨Z847,(R u6 Z1923 6),Z3097,(R Z4057 u115 115)⟩,⟨(R u71 Z1150 71),Z2227,Z3317,(R Z4123 u45 45)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1491,Z2473,Z3827⟩,⟨Z577,Z1698,Z2792,Z3978⟩,⟨Z898,(R u71 Z1993 71),(R u125 (R u121 Z3149 121) 125),Z4074⟩,⟨Z1213,Z2252,Z3385,(R Z4139 u45 45)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1532,(R (R Z2588 u113 113) u122 122),Z3879⟩,⟨(R u70 Z676 70),Z1744,(R Z2854 u115 115),Z4024⟩,⟨Z986,Z2054,Z3264,Z4090⟩,⟨(R (R Z1371 u89 89) u123 123),(R u125 Z2305 125),Z3514,(R Z4156 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1404,Z2379,Z3658⟩,⟨Z463,Z1581,Z2690,Z3926⟩,⟨Z758,Z1837,(R u59 (R u57 Z3002 57) 59),Z4044⟩,⟨(R u70 Z1100 70),Z2170,Z3295,Z4110⟩⟩,⟨⟨Z189,Z1420,Z2433,Z3763⟩,⟨Z527,Z1634,Z2756,Z3960⟩,⟨Z868,(R u70 Z1941 70),(R (R Z3101 u122 122) u123 123),Z4061⟩,⟨Z1168,Z2232,Z3333,Z4127⟩⟩,⟨⟨(R u7 Z295 7),Z1499,Z2483,Z3831⟩,⟨(R (R Z602 u5 5) u45 45),Z1710,Z2805,(R Z4004 u115 115)⟩,⟨Z935,(R u71 Z2002 71),(R (R Z3179 u58 58) u61 61),Z4078⟩,⟨(R (R Z1293 u25 25) u58 58),Z2256,Z3424,Z4144⟩⟩,⟨⟨(R u1 Z373 1),Z1537,(R Z2593 u122 122),Z3898⟩,⟨(R u7 Z704 7),Z1751,Z2880,Z4028⟩,⟨Z998,Z2063,Z3268,Z4094⟩,⟨Z1375,Z2329,Z3568,Z4160⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1408,Z2389,Z3670⟩,⟨Z472,Z1586,(R Z2694 u115 115),Z3932⟩,⟨Z787,Z1847,(R u59 (R u57 Z3012 57) 59),Z4049⟩,⟨(R u7 Z1113 7),(R (R Z2217 u105 105) u123 123),Z3302,Z4115⟩⟩,⟨⟨(R u6 Z257 6),(R (R Z1451 u25 25) u61 61),Z2456,Z3780⟩,⟨Z553,Z1638,Z2762,Z3966⟩,⟨Z880,(R u70 Z1949 70),(R u125 (R u121 Z3132 121) 125),Z4065⟩,⟨Z1176,Z2238,Z3372,Z4131⟩⟩,⟨⟨(R u71 Z310 71),Z1513,Z2487,Z3861⟩,⟨(R u6 Z642 6),Z1724,Z2812,Z4016⟩,⟨Z962,Z2011,(R Z3184 u58 58),Z4082⟩,⟨(R (R Z1318 u89 89) u122 122),Z2261,Z3434,Z4148⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1541,Z2650,Z3908⟩,⟨(R u71 Z721 71),Z1777,Z2885,Z4032⟩,⟨(R Z1025 u5 5),(R (R Z2140 u41 41) u58 58),Z3272,Z4098⟩,⟨Z1380,Z2345,Z3596,Z4164⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1872515 ok1872515)
