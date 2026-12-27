import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2460791 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507192107217) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 3211631) (lf 1351717) (lf 1351717)) (lf 9298010295745849426076) (lf 119311441764553)) (node (node (lf 385041) (lf 8255135803) (lf 385041) (lf 385041)) (node (lf 128104984289417) (lf 15436128358) (lf 128104984289417) (lf 128104984289417)) (lf 55531042054213) (lf 69825364451407)) (node (node (lf 30238650343447) (lf 3522835) (lf 30238650343447) (lf 30238650343447)) (node (lf 11215841098488869093392) (lf 15436226662) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 114912455598217) (lf 61029808136231)) (node (node (lf 981886983952629915) (lf 3162431) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524279119897) (lf 126456320278586) (lf 66524279119897) (lf 66524279119897)) (lf 1712209) (lf 15973843146))) (node (node (node (lf 1089541) (lf 974947) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 3408249) (lf 125906229469349) (lf 125906229469349)) (lf 12819292319) (lf 136903761928345)) (node (node (lf 139273) (lf 69826438225983) (lf 139273) (lf 139273)) (node (lf 11745452195) (lf 11275395112) (lf 11745452195) (lf 11745452195)) (lf 8412670172896167501956) (lf 122610245099727)) (node (node (lf 118209782145171) (lf 3244315) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691405347) (lf 119856968712216) (lf 3691405347) (lf 3691405347)) (lf 13893214411) (lf 62129454243941)) (node (node (lf 10805813397) (lf 3490121) (lf 10805813397) (lf 10805813397)) (node (lf 101716973658265) (lf 125358553464916) (lf 101716973658265) (lf 101716973658265)) (lf 5704933395) (lf 16175177901))) (node (node (node (lf 1368199) (lf 2072757) (lf 1368199) (lf 1368199)) (node (lf 88859811120682653817520134) (lf 3441023) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 12819308705) (lf 120960977551514)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 15301927012) (lf 12684992683) (lf 12684992683)) (lf 127007486189767) (lf 14832771233)) (node (node (lf 84628054252200188107194376) (lf 3522857) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12148056213) (lf 131952670539816) (lf 12148056213) (lf 12148056213)) (lf 7315628109) (lf 66528037642281)) (node (node (lf 6375858207) (lf 3424599) (lf 6375858207) (lf 6375858207)) (node (lf 105016045559963) (lf 136354072559706) (lf 105016045559963) (lf 105016045559963)) (lf 12544200348022960848916) (lf 69826572574799))) (node (node (node (lf 630789) (lf 8121147497) (lf 630789) (lf 630789)) (node (lf 1384489) (lf 12080685108) (lf 1384489) (lf 1384489)) (lf 6644342851) (lf 14832853149)) (node (node (lf 99516071190675) (lf 3211529) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 12080783412) (lf 7449468967) (lf 7449468967)) (lf 57729259986953) (lf 59930162520101)) (node (node (lf 50031738740763) (lf 3408183) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107859607) (lf 102266795671606) (lf 101717107859607) (lf 101717107859607)) (lf 5302214727) (lf 136904835899593)) (node (node (lf 1319071) (lf 3375461) (lf 1319071) (lf 1319071)) (node (lf 68723570810909) (lf 139654620758136) (lf 68723570810909) (lf 68723570810909)) (lf 122060287959190) (lf 16040911055)))) (node (node (node (node (lf 548899) (lf 132507191877809) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 3375473) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705591) (lf 16711885015)) (node (node (lf 9961593105864873607174) (lf 8389369917) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 16644087928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 112713432342723) (lf 12913148743045081579550)) (node (node (lf 47832447049751) (lf 3277077) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030849705) (lf 16644186232) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443769540) (lf 108203214782563847118569510)) (node (node (lf 1946378261) (lf 3359043) (lf 1946378261) (lf 1946378261)) (node (lf 101717107974313) (lf 139650460008506) (lf 101717107974313) (lf 101717107974313)) (lf 14027448525) (lf 15973564586))) (node (node (node (lf 565253) (lf 1007699) (lf 565253) (lf 565253)) (node (lf 8412526040113556504708) (lf 3506553) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105015911309487) (lf 52232909905947)) (node (node (lf 1187977) (lf 17114710206) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 12214919222) (lf 1417261) (lf 1417261)) (lf 47834058006599) (lf 140202699612319)) (node (node (lf 7896026205551489900678) (lf 3244321) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1482805) (lf 136349643374616) (lf 1482805) (lf 1482805)) (lf 120410416439491) (lf 66528037642343)) (node (node (lf 14832345237) (lf 3178833) (lf 14832345237) (lf 14832345237)) (node (lf 16711622809) (lf 138552693194836) (lf 16711622809) (lf 16711622809)) (lf 6107586627) (lf 16980484301))) (node (node (node (lf 79790579942186610048679940) (lf 1135043460841767092) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127004935774371) (lf 1105925) (lf 127004935774371) (lf 127004935774371)) (lf 12685025441) (lf 68725718605909)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 16107233392) (lf 15906250925) (lf 15906250925)) (lf 127008023044291) (lf 122060556402848)) (node (node (lf 119307280490633) (lf 3309867) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772698647) (lf 100067638165556) (lf 31339772698647) (lf 31339772698647)) (lf 15906480331) (lf 136904835916005)) (node (node (lf 14966595743) (lf 3359067) (lf 14966595743) (lf 14966595743)) (node (lf 104466222637226) (lf 131956697071716) (lf 104466222637226) (lf 104466222637226)) (lf 121510330671253) (lf 13503521126143398363182))) (node (node (node (lf 9887797121271134814212) (lf 8120901689) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727112224777) (lf 12483338298) (lf 57727112224777) (lf 57727112224777)) (lf 97322144410151951708749891) (lf 139103053766861)) (node (node (lf 117110136283283) (lf 3195149) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 12483436602) (lf 12819243183) (lf 12819243183)) (lf 99135754527527676485877828) (lf 13134568226422340206660)) (node (node (lf 87421711769747) (lf 3522871) (lf 87421711769747) (lf 87421711769747)) (node (lf 101167352037526) (lf 119858981978166) (lf 101167352037526) (lf 101167352037526)) (lf 7449862223) (lf 136905372803241)) (node (node (lf 1319065) (lf 3506533) (lf 1319065) (lf 1319065)) (lf 12685107373) (lf 1777753) (lf 140203773452495)))) (node (node (node (node (lf 1597573) (lf 132506789224625) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 3359091) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216672799) (lf 136903762043033)) (node (node (lf 1302663) (lf 16980353213) (lf 1302663) (lf 1302663)) (node (lf 32438747504683) (lf 17046741118) (lf 32438747504683) (lf 32438747504683)) (lf 117111747322053) (lf 14967070927)) (node (node (lf 87421443301523) (lf 3277079) (lf 87421443301523) (lf 87421443301523)) (node (lf 16174686381) (lf 17046839422) (lf 16174686381) (lf 16174686381)) (lf 8560262142083443769480) (lf 131407143297191)) (node (node (lf 4093911069) (lf 3162439) (lf 4093911069) (lf 4093911069)) (node (lf 12416639129) (lf 125357748158536) (lf 12416639129) (lf 12416639129)) (lf 14027432137) (lf 62129722662957))) (node (node (node (lf 1613957) (lf 679987) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 3375485) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866527) (lf 104576584825607806998102042)) (node (node (lf 1204243) (lf 8523849849) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 13422878792) (lf 3288703013) (lf 3288703013)) (lf 56630687948871) (lf 14967087321)) (node (node (lf 31337759301653) (lf 3309861) (lf 31337759301653) (lf 31337759301653)) (node (lf 93089501971846011145191444) (lf 100066832859176) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 981897982156300482) (lf 57731273269289)) (node (node (lf 2214846491) (lf 3375445) (lf 2214846491) (lf 2214846491)) (node (lf 34638710399003) (lf 126458199326806) (lf 34638710399003) (lf 34638710399003)) (lf 51132995625029) (lf 132507057823917))) (node (node (node (lf 6198790635083801870468) (lf 8121147447) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059360931) (lf 1187845) (lf 100617059360931) (lf 100617059360931)) (lf 104466222612640) (lf 68725718556749)) (node (node (lf 46732801122323) (lf 3350935) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486564) (lf 16912539772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466157489772093574) (lf 6913040483)) (node (node (lf 7969822186296669536392) (lf 3309873) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638307581975) (lf 117659824472116) (lf 34638307581975) (lf 34638307581975)) (lf 14832738501) (lf 132506789404873)) (node (node (lf 12819095703) (lf 3539291) (lf 12819095703) (lf 12819095703)) (node (lf 104466155389082) (lf 131956831289446) (lf 104466155389082) (lf 104466155389082)) (lf 103367511432038939215151174) (lf 16175194319))) (node (node (node (lf 1286277) (lf 16711884985) (lf 1286277) (lf 1286277)) (node (lf 89464347826474012186542088) (lf 14228168788) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 111063963566275) (lf 14832803997)) (node (node (lf 6641530511650192507012) (lf 3326221) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 14228267092) (lf 16040452267) (lf 16040452267)) (lf 99135754527527676485877768) (lf 13134568226422339960868)) (node (node (lf 120407060603027) (lf 3391803) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772813353) (lf 136351656640566) (lf 31339772813353) (lf 31339772813353)) (lf 16040730831) (lf 9150666052579048063144)) (node (node (lf 6644080675) (lf 3424615) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 66526426882121) (lf 7584211053)))) (node (node (node (node (lf 1335443) (lf 1085498367919390896) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 3506547) (lf 125905424130211) (lf 125905424130211)) (lf 12819325103) (lf 119311307448473)) (node (node (lf 1695903) (lf 8523735135) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 1187975) (lf 102815948431523) (lf 102815948431523)) (lf 7822338331541218279556) (lf 17114587351)) (node (node (lf 118208171548823) (lf 3490073) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959857203) (lf 102264782405656) (lf 3959857203) (lf 3959857203)) (lf 1486230763086635074) (lf 127558852591782)) (node (node (lf 10805813403) (lf 3375433) (lf 10805813403) (lf 10805813403)) (node (lf 136901614297241) (lf 138551887888456) (lf 136901614297241) (lf 136901614297241)) (lf 8855378520966094717072) (lf 13429788193594314162220))) (node (node (node (lf 319495) (lf 2040021) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 3473789) (lf 56628540137507) (lf 56628540137507)) (lf 12819341497) (lf 122610245001371)) (node (node (lf 1812127763) (lf 211114689265776) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 14362402902) (lf 7315234853) (lf 7315234853)) (lf 113812943986883) (lf 14967054497)) (node (node (lf 84628054144109948558278664) (lf 3260711) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11363464594523139899412) (lf 117659019165736) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5436448837) (lf 66527500738633)) (node (node (lf 2080595991) (lf 3490133) (lf 2080595991) (lf 2080595991)) (node (lf 94905178124558541550665754) (lf 139652339056726) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 51132995510293) (lf 1957999))) (node (node (node (lf 368657) (lf 7986798679) (lf 368657) (lf 368657)) (node (lf 6715398561535624495238) (lf 10201636888) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1597507) (lf 12839492372788570325020)) (node (node (lf 46732801187861) (lf 3514795) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 10201735192) (lf 7449485359) (lf 7449485359)) (lf 40136939708425) (lf 6913024035)) (node (node (lf 32437673631771) (lf 3473717) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104730989123407855638) (lf 131953475846196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1695823) (lf 128108608430249)) (node (node (lf 1318945) (lf 3277151) (lf 1318945) (lf 1318945)) (node (lf 68723570860085) (lf 136355548954736) (lf 68723570860085) (lf 68723570860085)) (lf 103367511432038389123694614) (lf 132507192058031))) (node (node (node (lf 1679517) (lf 8389615707) (lf 1679517) (lf 1679517)) (node (lf 97318121824393) (lf 14630821978) (lf 97318121824393) (lf 97318121824393)) (lf 55530505150531) (lf 1826911)) (node (node (lf 7822230220957885309060) (lf 3260687) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8781505959783715651750) (lf 14630920282) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311039013063) (lf 1062977070777794724)) (node (node (lf 120409073901723) (lf 3195197) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279136297) (lf 116560715481146) (lf 66524279136297) (lf 66524279136297)) (lf 14966972615) (lf 16040960203)) (node (node (lf 11208532131) (lf 3178861) (lf 11208532131) (lf 11208532131)) (lf 12685058205) (lf 48933972287513) (lf 7584194665))))) (node (node (node (node (node (lf 286725) (lf 132507192107185) (lf 286725) (lf 286725)) (node (lf 29139809902627) (lf 3285391) (lf 29139809902627) (lf 29139809902627)) (lf 1564735) (lf 136903762043093)) (node (node (lf 647185) (lf 2072701) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 16107044869) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042086981) (lf 69825364451359)) (node (node (lf 47830836387863) (lf 3178773) (lf 47830836387863) (lf 47830836387863)) (node (lf 11216124826914795126800) (lf 16107044881) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 128107668906181) (lf 108203214782563847118798918)) (node (node (lf 981886983952621714) (lf 3277119) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 66524279021593) (lf 131953878499386) (lf 66524279021593) (lf 66524279021593)) (lf 62127843418185) (lf 15973843114))) (node (node (node (lf 73733) (lf 974931) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 3424633) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17114325175) (lf 9150562459341049888920)) (node (node (lf 270353) (lf 115457101795695841518534718) (lf 270353) (lf 270353)) (node (lf 12550791339) (lf 12080021511) (lf 12550791339) (lf 12550791339)) (lf 1630279) (lf 140202699612375)) (node (node (lf 118209782210711) (lf 3277083) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691405331) (lf 125354526933016) (lf 3691405331) (lf 3691405331)) (lf 120410282221763) (lf 66527500755045)) (node (node (lf 12684894365) (lf 3162443) (lf 12684894365) (lf 12684894365)) (node (lf 136901614280873) (lf 126458065109076) (lf 136901614280873) (lf 136901614280873)) (lf 6107619411) (lf 16980484325))) (node (node (node (lf 1630343) (lf 1876181) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 3539327) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12819243169) (lf 122060489179290)) (node (node (lf 10403094675) (lf 3227907) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 15435874311) (lf 15906218155) (lf 15906218155)) (lf 127008023060679) (lf 14564335777)) (node (node (lf 88520954929301) (lf 3162411) (lf 88520954929301) (lf 88520954929301)) (node (lf 846777897163456660) (lf 136350717116456) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432139) (lf 62129453998121)) (node (node (lf 10805829787) (lf 3473751) (lf 10805829787) (lf 10805829787)) (node (lf 103916399583387) (lf 138553095848026) (lf 103916399583387) (lf 103916399583387)) (lf 12544200349672429617172) (lf 69826572574767))) (node (node (node (lf 368669) (lf 8121147481) (lf 368669) (lf 368669)) (node (lf 26940786663461) (lf 12214255621) (lf 26940786663461) (lf 26940786663461)) (lf 5033746499) (lf 121510733455565)) (node (node (lf 117108257235091) (lf 3227913) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 12214255633) (lf 7449600047) (lf 7449600047)) (lf 48933703852101) (lf 55531981545509)) (node (node (lf 50031738707987) (lf 3424567) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015642742935) (lf 109963377180726) (lf 105015642742935) (lf 105015642742935)) (lf 6375989323) (lf 136904835899561)) (node (node (lf 10805813401) (lf 3391845) (lf 10805813401) (lf 10805813401)) (node (lf 11658617006051033448476) (lf 139654889193596) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 118761685827734) (lf 16040911023)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507057856721) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 3408241) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 14564384921)) (node (node (lf 1302673) (lf 14020088513050138345532) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 16912449541) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111478853827) (lf 12913288357382577569822)) (node (node (lf 84022336846697872777953286) (lf 3162391) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686383) (lf 16912449553) (lf 16174686383) (lf 16174686383)) (lf 7969930299079227113608) (lf 108203214782563297027211302)) (node (node (lf 4093878299) (lf 3490115) (lf 4093878299) (lf 4093878299)) (node (lf 101717107974297) (lf 116561655005256) (lf 101717107974297) (lf 101717107974297)) (lf 14027448521) (lf 1941613))) (node (node (node (lf 1122437) (lf 1007667) (lf 1122437) (lf 1122437)) (node (lf 8412526040113757855876) (lf 3539321) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 105015911309471) (lf 104576584825608357357961290)) (node (node (lf 1319057) (lf 17114579134) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 12482723847) (lf 3288703019) (lf 3288703019)) (lf 56630151028807) (lf 140202699579599)) (node (node (lf 7896026205551422750854) (lf 3293473) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339638579237) (lf 138548666662936) (lf 31339638579237) (lf 31339638579237)) (lf 13893198019) (lf 62129454243913)) (node (node (lf 14832607389) (lf 3211601) (lf 14832607389) (lf 14832607389)) (node (lf 136901614182553) (lf 139652204838996) (lf 136901614182553) (lf 136901614182553)) (lf 6107586579) (lf 16980484269))) (node (node (node (lf 79791760533807327459983364) (lf 8523817079) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059377319) (lf 1089543) (lf 100617059377319) (lf 100617059377319)) (lf 12416589985) (lf 51133398294557)) (node (node (lf 29138736029715) (lf 3293443) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 16643981319) (lf 12684992677) (lf 12684992677)) (lf 127008023109831) (lf 122060556337312)) (node (node (lf 6789122479188201341064) (lf 3178801) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 65424767508503) (lf 102266661453876) (lf 65424767508503) (lf 65424767508503)) (lf 14027432133) (lf 128108608659657)) (node (node (lf 10671579287) (lf 3391835) (lf 10671579287) (lf 10671579287)) (node (lf 104466222637210) (lf 136354743648356) (lf 104466222637210) (lf 104466222637210)) (lf 990910679573102740) (lf 13503584177088541343790))) (node (node (node (lf 1286289) (lf 13872496543862660726840) (lf 1286289) (lf 1286289)) (node (lf 89462576903014139050622984) (lf 13422362629) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13356277955) (lf 139103053766813)) (node (node (lf 99516339658901) (lf 3244301) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 13422362641) (lf 16040468655) (lf 16040468655)) (lf 99135164195684672269221896) (lf 13134568226422340206628)) (node (node (lf 102815008792731) (lf 3178809) (lf 102815008792731) (lf 102815008792731)) (node (lf 855785096552431766) (lf 125356540198966) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027448523) (lf 132506789159081)) (node (node (lf 1335331) (lf 3539301) (lf 1335331) (lf 1335331)) (lf 12685107357) (lf 48934106603593) (lf 140203773452463)))) (node (node (node (node (lf 1204359) (lf 1085498367919587536) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 3391859) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11732696719070832476190) (lf 14564368585)) (node (node (lf 1433735) (lf 139104127525053) (lf 1433735) (lf 1433735)) (node (lf 1342097980676988962) (lf 139271) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 125907840344261) (lf 17114587355)) (node (node (lf 100615582834835) (lf 3375385) (lf 100615582834835) (lf 100615582834835)) (node (lf 16174686377) (lf 92369177608216) (lf 16174686377) (lf 16174686377)) (lf 8560262142083443753096) (lf 130857454854342)) (node (node (lf 4093878293) (lf 3211591) (lf 4093878293) (lf 4093878293)) (node (lf 16711622839) (lf 126457259802696) (lf 16711622839) (lf 16711622839)) (lf 132505178579145) (lf 68726792429645))) (node (node (node (lf 1105927) (lf 13651140118577370775602) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 3391869) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833775) (lf 122610379350219)) (node (node (lf 1543675923) (lf 8523849841) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 14227767303) (lf 4094042157) (lf 4094042157)) (lf 98530627489893313900199942) (lf 14967087313)) (node (node (lf 31338296188951) (lf 3162407) (lf 31338296188951) (lf 31338296188951)) (node (lf 11363464596172608782372) (lf 102265856147496) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1679437) (lf 66528037642341)) (node (node (lf 2214846487) (lf 3391829) (lf 2214846487) (lf 2214846487)) (node (lf 33539064487963) (lf 131955757547606) (lf 33539064487963) (lf 33539064487963)) (lf 46734814781461) (lf 139104396091597))) (node (node (node (lf 7379382255801213173892) (lf 8523800679) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338427555) (lf 1089553) (lf 127005338427555) (lf 127005338427555)) (lf 104466222547104) (lf 68725718556701)) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 17046683655) (lf 1433647) (lf 1433647)) (lf 8486466157489704943750) (lf 6778806339)) (node (node (lf 7969822190145161576584) (lf 3375413) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 65425170161687) (lf 119858847760436) (lf 65425170161687) (lf 65425170161687)) (lf 15906480325) (lf 132506789404841)) (node (node (lf 14966579351) (lf 3195229) (lf 14966579351) (lf 14966579351)) (node (lf 1548349) (lf 136354877866086) (lf 1548349) (lf 1548349)) (lf 103367511432038939215151126) (lf 16175194287))) (node (node (node (lf 1417349) (lf 136904835801273) (lf 1417349) (lf 1417349)) (node (lf 89464347826477860678582280) (lf 14362001413) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1613893) (lf 16980353229)) (node (node (lf 7822122132367603810436) (lf 3162383) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 14362001425) (lf 12819226791) (lf 12819226791)) (lf 99135754527527676485861384) (lf 15638241477)) (node (node (lf 120409073885339) (lf 3440955) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339772813337) (lf 138550679928886) (lf 31339772813337) (lf 31339772813337)) (lf 13893198023) (lf 8855486620552901755048)) (node (node (lf 2886000675) (lf 3457383) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 48934106505241) (lf 62129856946257)))) (node (node (node (node (lf 1597587) (lf 1085498367650955440) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 3539315) (lf 125906229436579) (lf 125906229436579)) (lf 12819325087) (lf 16711885001)) (node (node (lf 1695919) (lf 8523735103) (lf 1695919) (lf 1695919)) (node (lf 11611234467) (lf 10200743943) (lf 11611234467) (lf 11611234467)) (lf 8412634141899923931268) (lf 14967038111)) (node (node (lf 118209782161559) (lf 3522841) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187619) (lf 109961363914776) (lf 3557187619) (lf 3557187619)) (lf 1486237360290627659) (lf 1071984270166769830)) (node (node (lf 10537361557) (lf 3408201) (lf 10537361557) (lf 10537361557)) (node (lf 12416622761) (lf 139651399532616) (lf 12416622761) (lf 12416622761)) (lf 5839167571) (lf 16175177957))) (node (node (node (lf 581639) (lf 2039989) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 3359103) (lf 56628540203047) (lf 56628540203047)) (lf 12819341489) (lf 122060556427466)) (node (node (lf 3422740499) (lf 3162371) (lf 3422740499) (lf 3422740499)) (node (lf 7315365933) (lf 14630469639) (lf 7315365933) (lf 7315365933)) (lf 118210990497987) (lf 14966988961)) (node (node (lf 84628054252200188107210772) (lf 3375401) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11363464596172608667668) (lf 119858042454056) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241787981) (lf 66527500738601)) (node (node (lf 6375596059) (lf 3539285) (lf 6375596059) (lf 6375596059)) (node (lf 94905178115550791936065562) (lf 125358956118106) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 12544200349672429731908) (lf 69826572574823))) (node (node (node (lf 630801) (lf 7986798647) (lf 630801) (lf 630801)) (node (lf 8486285992611741450374) (lf 11274616837) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4765294659) (lf 14832853205)) (node (node (lf 83417800140907063963435012) (lf 3547567) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3154468903) (lf 11274616849) (lf 3154468903) (lf 3154468903)) (lf 48933703852103) (lf 1876069)) (node (node (lf 32437539397651) (lf 3506485) (lf 32437539397651) (lf 32437539397651)) (node (lf 93696104703966975552176150) (lf 136351522422836) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 5436465223) (lf 136905372803301)) (node (node (lf 1297054836638056464) (lf 3318163) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 68723570860077) (lf 138554572243056) (lf 68723570860077) (lf 68723570860077)) (lf 122610110881943) (lf 140203907735759))) (node (node (node (lf 1679533) (lf 8389615675) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 15301640197) (lf 128105521160359) (lf 128105521160359)) (lf 55531042021443) (lf 52232909938767)) (node (node (lf 1237015) (lf 3293455) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 15301640209) (lf 1450033) (lf 1450033)) (lf 128107132035271) (lf 1892455)) (node (node (lf 120409073868947) (lf 3244349) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136281) (lf 117660227125306) (lf 66524279136281) (lf 66524279136281)) (lf 16040714439) (lf 16040960171)) (node (node (lf 11476967587) (lf 3244397) (lf 11476967587) (lf 11476967587)) (lf 16980091061) (lf 66526426865689) (lf 7584194641))))) (node (node (node (node (node (lf 548869) (lf 132507192074449) (lf 548869) (lf 548869)) (node (lf 55528088969251) (lf 3309935) (lf 55528088969251) (lf 55528088969251)) (lf 34638576148527) (lf 119311441764505)) (node (node (lf 385055) (lf 8389501021) (lf 385055) (lf 385055)) (node (lf 8560118009301034123428) (lf 16107217008) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 97926090784102505085681668) (lf 69825364418639)) (node (node (lf 47832447000599) (lf 3195157) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702701) (lf 16107315312) (lf 11879702701) (lf 11879702701)) (lf 128107668971721) (lf 108203214782563847118798886)) (node (node (lf 1286173) (lf 3350935) (lf 1286173) (lf 1286173)) (node (lf 11511308765289750265880) (lf 136351925076026) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 12396716465226540220432) (lf 130857723052202))) (node (node (node (lf 172037) (lf 974899) (lf 172037) (lf 172037)) (node (lf 8412490009117514285188) (lf 3449251) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17114325167) (lf 1794139)) (node (node (lf 401425) (lf 140203773386943) (lf 401425) (lf 401425)) (node (lf 12550758563) (lf 12080701492) (lf 12550758563) (lf 12550758563)) (lf 47833655337027) (lf 122610245099679)) (node (node (lf 6715326495144419672198) (lf 3178785) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959840803) (lf 126454038577176) (lf 3959840803) (lf 3959840803)) (lf 13758980291) (lf 57731273498697)) (node (node (lf 14832378013) (lf 3244363) (lf 14832378013) (lf 14832378013)) (node (lf 12416524441) (lf 131955623329876) (lf 12416524441) (lf 12416524441)) (lf 5839151171) (lf 15906676941))) (node (node (node (lf 1122313) (lf 1876149) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 3309953) (lf 96218610196643) (lf 96218610196643)) (lf 12685090993) (lf 1810525)) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 15436144742) (lf 11879686309) (lf 11879686309)) (lf 118211393151171) (lf 122060556402896)) (node (node (lf 101715094462613) (lf 3195179) (lf 101715094462613) (lf 101715094462613)) (node (lf 1499191) (lf 138549740404776) (lf 1499191) (lf 1499191)) (lf 13758980293) (lf 66527500509225)) (node (node (lf 10805829783) (lf 3490135) (lf 10805829783) (lf 10805829783)) (node (lf 105015911211163) (lf 139652607492186) (lf 105015911211163) (lf 105015911211163)) (lf 14564368581) (lf 69826438291535))) (node (node (node (lf 630813) (lf 8121147449) (lf 630813) (lf 630813)) (node (lf 31338833174565) (lf 12214902838) (lf 31338833174565) (lf 31338833174565)) (lf 6644359235) (lf 139103053766869)) (node (node (lf 99516339626131) (lf 3326217) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 12215001142) (lf 11879702699) (lf 11879702699)) (lf 48933166948361) (lf 57731139018789)) (node (node (lf 10404224882845128286226) (lf 3473719) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 104465954168998) (lf 116560447045686) (lf 104465954168998) (lf 104465954168998)) (lf 6375989319) (lf 128108474212521)) (node (node (lf 10805813401) (lf 3424613) (lf 10805813401) (lf 10805813401)) (lf 11658900734477227884572) (lf 999917878962077846) (lf 17114718415)))) (node (node (node (node (lf 1204357) (lf 132507057856689) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 3457393) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 136903762043081)) (node (node (lf 1433745) (lf 16980484317) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 16912523388) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907571876035) (lf 12913288357382309134366)) (node (node (lf 84023517438318590189256710) (lf 3211543) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879686313) (lf 16912621692) (lf 11879686313) (lf 11879686313)) (lf 8560226109437932765320) (lf 131407277777095)) (node (node (lf 6241361947) (lf 3195205) (lf 6241361947) (lf 6241361947)) (node (lf 136901614297269) (lf 117661166649416) (lf 136901614297269) (lf 136901614297269)) (lf 132505178595529) (lf 68727060930661))) (node (node (node (lf 1220741) (lf 811091) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 3187075) (lf 1368103) (lf 1368103)) (lf 140200551866551) (lf 104576584825608357357961242)) (node (node (lf 1450129) (lf 140203706269886) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 12483354682) (lf 3020251173) (lf 3020251173)) (lf 56630687899719) (lf 140202699579551)) (node (node (lf 1253401) (lf 3178789) (lf 1253401) (lf 1253401)) (node (lf 29140480991253) (lf 139648178307096) (lf 29140480991253) (lf 29140480991253)) (lf 14698537163) (lf 66527500755017)) (node (node (lf 8117414157133615939732) (lf 3244369) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9150418326558640242840) (lf 119861129461846) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1744981) (lf 139104396091621))) (node (node (node (lf 79791760605864921497911300) (lf 8121147495) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338443943) (lf 1106053) (lf 127005338443943) (lf 127005338443943)) (lf 855787295642878112) (lf 68725718605901)) (node (node (lf 46730922074131) (lf 3318163) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218149) (lf 16644104312) (lf 15906218149) (lf 15906218149)) (lf 7896134315035445444742) (lf 122060287901856)) (node (node (lf 7969714099905612644488) (lf 3211569) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638307680279) (lf 109963242962996) (lf 34638307680279) (lf 34638307680279)) (lf 14832771277) (lf 128108608659625)) (node (node (lf 12819095707) (lf 3440987) (lf 12819095707) (lf 12819095707)) (node (lf 855787295844155546) (lf 138553766936676) (lf 855787295844155546) (lf 855787295844155546)) (lf 1761367) (lf 16175194343))) (node (node (node (lf 1417361) (lf 16712016089) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678582308) (lf 13422862408) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13624713411) (lf 14832804045)) (node (node (lf 117108525703317) (lf 3260685) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 13422960712) (lf 11745452199) (lf 11745452199)) (lf 99135754491495030974873608) (lf 13134550210374361710628)) (node (node (lf 120407194837147) (lf 3211577) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465886920854) (lf 126456051843126) (lf 104465886920854) (lf 104465886920854)) (lf 14027448519) (lf 136904835670185)) (node (node (lf 2617548835) (lf 3359079) (lf 2617548835) (lf 2617548835)) (lf 16980091067) (lf 66526426882133) (lf 9372026984762097385646)))) (node (node (node (node (lf 1335431) (lf 1085498367919587504) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 3424627) (lf 95119098552483) (lf 95119098552483)) (lf 11732696719070564040734) (lf 16711885013)) (node (node (lf 1695879) (lf 139104060407996) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 1187847) (lf 102816082665643) (lf 102816082665643)) (lf 125908377215173) (lf 14967070879)) (node (node (lf 118207768879251) (lf 3408153) (lf 118207768879251) (lf 118207768879251)) (node (lf 8855234388183685070992) (lf 98966247473176) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1663051) (lf 130857454854310)) (node (node (lf 6241361941) (lf 3227975) (lf 6241361941) (lf 6241361941)) (node (lf 101717107875993) (lf 131954818023496) (lf 101717107875993) (lf 101717107875993)) (lf 16174948557) (lf 68726792429613))) (node (node (node (lf 73735) (lf 2072825) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 3416479) (lf 56628003282983) (lf 56628003282983)) (lf 140200551833759) (lf 122610379350171)) (node (node (lf 1812111379) (lf 8523817073) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 14228185172) (lf 7315267629) (lf 7315267629)) (lf 98531217785703672605851654) (lf 14967087265)) (node (node (lf 48930482233367) (lf 3211559) (lf 48930482233367) (lf 48930482233367)) (node (lf 11363464596172608782356) (lf 109962437656616) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448843) (lf 62129454227529)) (node (node (lf 4228128799) (lf 3424597) (lf 4228128799) (lf 4228128799)) (node (lf 34638576115739) (lf 136353804124246) (lf 34638576115739) (lf 34638576115739)) (lf 51133264076869) (lf 139104396091565))) (node (node (node (lf 7379454313395251101828) (lf 8523800663) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875298467) (lf 1187973) (lf 127005875298467) (lf 127005875298467)) (lf 104465954111648) (lf 12839352759550854397980)) (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 17046757502) (lf 3288719399) (lf 3288719399)) (lf 1646665) (lf 6778806307)) (node (node (lf 7969822190145161560200) (lf 3391797) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 65424633159703) (lf 125356405981236) (lf 65424633159703) (lf 65424633159703)) (lf 15906611405) (lf 136904835915977)) (node (node (lf 14966841503) (lf 3277149) (lf 14966841503) (lf 14966841503)) (node (lf 33539064504365) (lf 138553901154406) (lf 33539064504365) (lf 33539064504365)) (lf 103367511405016791359471638) (lf 140203907735783))) (node (node (node (lf 1679493) (lf 136904768684216) (lf 1679493) (lf 1679493)) (node (lf 89464347826477860678565896) (lf 14362386518) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 46734143692867) (lf 16980353181)) (node (node (lf 7822230218758660702340) (lf 3211535) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452263) (lf 14362484822) (lf 16040452263) (lf 16040452263)) (lf 114912455614661) (lf 130307497435301)) (node (node (lf 102815008776339) (lf 3522875) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279136309) (lf 139650191573046) (lf 66524279136309) (lf 66524279136309)) (lf 14966972619) (lf 9150634525732254580904)) (node (node (lf 3422871587) (lf 3506535) (lf 3422871587) (lf 3422871587)) (lf 139100906021021) (lf 66526426882073) (lf 7584211025)))) (node (node (node (node (lf 1597603) (lf 1085497268139327664) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 3252619) (lf 99517413531813) (lf 99517413531813)) (lf 17114325179) (lf 14564270233)) (node (node (lf 927837191354318982) (lf 8523604031) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12550774955) (lf 10201653272) (lf 12550774955) (lf 12550774955)) (lf 8412670170696942895236) (lf 17114587343)) (node (node (lf 100615985488019) (lf 3162395) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557187603) (lf 116558433779736) (lf 3557187603) (lf 3557187603)) (lf 113813212455107) (lf 130857387475110)) (node (node (lf 12684861595) (lf 3424585) (lf 12684861595) (lf 12684861595)) (node (lf 12416622745) (lf 117661971955796) (lf 12416622745) (lf 12416622745)) (lf 6107603027) (lf 16980517101))) (node (node (node (lf 1122439) (lf 2072805) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 3383707) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12819341473) (lf 122060556427418)) (node (node (lf 5570256915) (lf 3187075) (lf 5570256915) (lf 5570256915)) (node (lf 11879686315) (lf 14630838362) (lf 11879686315) (lf 11879686315)) (lf 127007083520195) (lf 14832836817)) (node (node (lf 84628054252196339615170568) (lf 3408169) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12416622757) (lf 125355600674856) (lf 12416622757) (lf 12416622757)) (lf 6241755205) (lf 57731139051561)) (node (node (lf 4228112407) (lf 3359063) (lf 4228112407) (lf 4228112407)) (node (lf 94905178124557991190806554) (lf 126458467762266) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 12544200349672429731860) (lf 62129856897103))) (node (node (node (lf 237573) (lf 7986667575) (lf 237573) (lf 237573)) (node (lf 8486322024707362447494) (lf 11275378728) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 5033730115) (lf 14832853197)) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243499) (lf 11275477032) (lf 4228243499) (lf 4228243499)) (lf 44535120453641) (lf 57731139264549)) (node (node (lf 50031738724379) (lf 3522869) (lf 50031738724379) (lf 50031738724379)) (node (lf 93696104730989123407757334) (lf 138550545711156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6376005711) (lf 132506789388489)) (node (node (lf 10805829785) (lf 3342687) (lf 10805829785) (lf 10805829785)) (node (lf 68723570860061) (lf 139654083887216) (lf 68723570860061) (lf 68723570860061)) (lf 122609976533143) (lf 140203907735727))) (node (node (node (lf 918828892453732484) (lf 8523833435) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447402121) (lf 15301910628) (lf 128104447402121) (lf 128104447402121)) (lf 46734412161093) (lf 69825364451415)) (node (node (lf 30238247673875) (lf 3326223) (lf 30238247673875) (lf 30238247673875)) (node (lf 26941189365801) (lf 15302008932) (lf 26941189365801) (lf 26941189365801)) (lf 128107668906183) (lf 57731273482311)) (node (node (lf 837756402579759250) (lf 3277117) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339638497305) (lf 119859250413626) (lf 31339638497305) (lf 31339638497305)) (lf 16040845519) (lf 15906463915)) (node (node (lf 11476983971) (lf 3309933) (lf 11476983971) (lf 11476983971)) (lf 16980091053) (lf 66526426767385) (lf 111225344864161882050265136))))) (node (node (node (node (node (lf 286739) (lf 132507192074417) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 3342703) (lf 55528894275619) (lf 55528894275619)) (lf 34638576148511) (lf 14564384969)) (node (node (lf 647215) (lf 8389500989) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 16643981317) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97926681079912863791333380) (lf 69825364418591)) (node (node (lf 47832446984211) (lf 3227925) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702697) (lf 16643981329) (lf 11879702697) (lf 11879702697)) (lf 128107132035209) (lf 108203214755541699262988326)) (node (node (lf 2214830107) (lf 3547567) (lf 2214830107) (lf 2214830107)) (node (lf 12416639157) (lf 138550948364346) (lf 12416639157) (lf 12416639157)) (lf 114912858317001) (lf 15839346858))) (node (node (node (lf 303109) (lf 1007715) (lf 303109) (lf 303109)) (node (lf 8412526037914533249156) (lf 3473785) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 17114325151) (lf 51133398278171)) (node (node (lf 663569) (lf 17114710238) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 12214255623) (lf 837765199746654370) (lf 837765199746654370)) (lf 56629748359235) (lf 140202699612367)) (node (node (lf 7895918115861830975622) (lf 3211553) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959840787) (lf 131951596797976) (lf 3959840787) (lf 3959840787)) (lf 14698520779) (lf 57731273498665)) (node (node (lf 12684861589) (lf 3342667) (lf 12684861589) (lf 12684861589)) (node (lf 16711622825) (lf 136353669906516) (lf 16711622825) (lf 16711622825)) (lf 5839151123) (lf 15906676909))) (node (node (node (lf 40134926082057) (lf 1745077) (lf 40134926082057) (lf 40134926082057)) (node (lf 100616656707747) (lf 57349) (lf 100616656707747) (lf 100616656707747)) (lf 12685090977) (lf 51133398294605)) (node (node (lf 84672462880915) (lf 3260675) (lf 84672462880915) (lf 84672462880915)) (node (lf 12685025453) (lf 16107044871) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 999920078052524192)) (node (node (lf 119307817394327) (lf 3244331) (lf 119307817394327) (lf 119307817394327)) (node (lf 34638441930775) (lf 139649252048936) (lf 34638441930775) (lf 34638441930775)) (lf 14832738507) (lf 132506789404901)) (node (node (lf 12819112095) (lf 3539287) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844155546) (lf 126459138850916) (lf 855787295844155546) (lf 855787295844155546)) (lf 14832804037) (lf 69826438291503))) (node (node (node (lf 630829) (lf 8121032793) (lf 630829) (lf 630829)) (node (lf 31338833174537) (lf 12482723845) (lf 31338833174537) (lf 31338833174537)) (lf 6644392003) (lf 121510733455517)) (node (node (lf 117108525670547) (lf 3178765) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 12482723857) (lf 11879702695) (lf 11879702695)) (lf 57729259970569) (lf 59930162274341)) (node (node (lf 10404368998033204142098) (lf 3506487) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 104465954168982) (lf 117659958689846) (lf 104465954168982) (lf 104465954168982)) (lf 7449731143) (lf 136905372803273)) (node (node (lf 1319069) (lf 3457381) (lf 1319069) (lf 1319069)) (lf 12685107381) (lf 122060220711062) (lf 17114718383)))) (node (node (node (node (lf 1335429) (lf 132507057660081) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 3482023) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672815) (lf 119311441666201)) (node (node (lf 1695889) (lf 16980484285) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 17046683653) (lf 1400875) (lf 1400875)) (lf 125908377182403) (lf 14967070935)) (node (node (lf 84023517546408279781031942) (lf 3227927) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030833321) (lf 17046683665) (lf 132503030833321) (lf 132503030833321)) (lf 8560262138234951729288) (lf 131407277777063)) (node (node (lf 2214830101) (lf 3342661) (lf 2214830101) (lf 2214830101)) (node (lf 12416639145) (lf 119860189937736) (lf 12416639145) (lf 12416639145)) (lf 16174948559) (lf 62129722662989))) (node (node (node (lf 1351813) (lf 811059) (lf 1351813) (lf 1351813)) (node (lf 30239321546787) (lf 3219847) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866543) (lf 104576584816600607743361050)) (node (node (lf 1712273) (lf 140203706269886) (lf 1712273) (lf 1712273)) (node (lf 7315234859) (lf 13422362631) (lf 7315234859) (lf 7315234859)) (lf 56630687883331) (lf 9371950412022486253726)) (node (node (lf 13745439023113) (lf 3227941) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339638464533) (lf 98967321215016) (lf 31339638464533) (lf 31339638464533)) (lf 14698504387) (lf 66527500754985)) (node (node (lf 1302559) (lf 3342673) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 125358687682646) (lf 1531963) (lf 1531963)) (lf 48933972369477) (lf 132507057823949))) (node (node (node (lf 110512261243017) (lf 8121147479) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875314855) (lf 139269) (lf 127005875314855) (lf 127005875314855)) (lf 104466222612656) (lf 68725718605853)) (node (node (lf 46731190509587) (lf 3326211) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906349229) (lf 16912449543) (lf 15906349229) (lf 15906349229)) (lf 8486430125394151096454) (lf 120960776274080)) (node (node (lf 7969822190145161576596) (lf 3244337) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 30239992635415) (lf 116560312827956) (lf 30239992635415) (lf 30239992635415)) (lf 15906513101) (lf 136905372803303)) (node (node (lf 14966579355) (lf 3490139) (lf 14966579355) (lf 14966579355)) (node (lf 103366643761306) (lf 139653278580836) (lf 103366643761306) (lf 103366643761306)) (lf 47834326425623) (lf 17114734831))) (node (node (node (lf 1679505) (lf 16712016057) (lf 1679505) (lf 1679505)) (node (lf 89464347790445215167578120) (lf 14227767301) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 13624729795) (lf 16980353237)) (node (node (lf 117110136316053) (lf 3293453) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 14227767313) (lf 12819226795) (lf 12819226795)) (lf 99135754527523827993837576) (lf 13134568224772871192612)) (node (node (lf 102814874558611) (lf 3359035) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515577) (lf 131953610063926) (lf 1515577) (lf 1515577)) (lf 14966989007) (lf 9150666052579048063176)) (node (node (lf 2885984291) (lf 3408231) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 48934106603545) (lf 1974385)))) (node (node (node (node (lf 1597575) (lf 8892402629997261095088) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 3473779) (lf 99517145063587) (lf 99517145063587)) (lf 12819325111) (lf 14564368537)) (node (node (lf 1433759) (lf 2089087) (lf 1433759) (lf 1433759)) (node (lf 11745468587) (lf 1105937) (lf 11745468587) (lf 11745468587)) (lf 125908377247941) (lf 14967038159)) (node (node (lf 100615985504407) (lf 3473689) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691421747) (lf 100065759117336) (lf 3691421747) (lf 3691421747)) (lf 50033081278531) (lf 1071984270166769830)) (node (node (lf 6241624093) (lf 3342663) (lf 6241624093) (lf 6241624093)) (node (lf 136901614297257) (lf 136352864600136) (lf 136901614297257) (lf 136901614297257)) (lf 16174948553) (lf 13429734148748914294828))) (node (node (node (lf 188423) (lf 2040037) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 3441021) (lf 56628540153895) (lf 56628540153895)) (lf 9371806279240076607646) (lf 121510733373595)) (node (node (lf 3422724115) (lf 8389599345) (lf 3422724115) (lf 3422724115)) (node (lf 4094009381) (lf 14362001415) (lf 4094009381) (lf 4094009381)) (lf 98531217821735768159698950) (lf 14967054545)) (node (node (lf 48932092846103) (lf 3227943) (lf 48932092846103) (lf 48932092846103)) (node (lf 11363446580124630417428) (lf 116559507521576) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315497035) (lf 62129454227497)) (node (node (lf 6375612447) (lf 3473749) (lf 6375612447) (lf 6375612447)) (node (lf 94905178124558541550665770) (lf 138552827412566) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 48933972254741) (lf 9298240007367613317292))) (node (node (node (lf 237585) (lf 8523800631) (lf 237585) (lf 237585)) (node (lf 127005875364007) (lf 10200743941) (lf 127005875364007) (lf 127005875364007)) (lf 103366442483872) (lf 12839492372788972978204)) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 10200743953) (lf 4228259887) (lf 4228259887)) (lf 48933166964805) (lf 6913024067)) (node (node (lf 1269787) (lf 3424565) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855654) (lf 126455917625396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8707854109071898132676) (lf 136904835915945)) (node (node (lf 8191210140627843104918) (lf 3342685) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064504349) (lf 139653412798566) (lf 33539064504349) (lf 33539064504349)) (lf 103367511432038939215052822) (lf 132507192058063))) (node (node (node (lf 1417373) (lf 8523849851) (lf 1417373) (lf 1417373)) (node (lf 97318121824421) (lf 14630469637) (lf 97318121824421) (lf 97318121824421)) (lf 55530236715075) (lf 9298154428528259072156)) (node (node (lf 7822230220957683957892) (lf 3244303) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 14630469649) (lf 16040583343) (lf 16040583343)) (lf 128106595147973) (lf 15369543845)) (node (node (lf 120407194820755) (lf 3178813) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772715033) (lf 109963645616186) (lf 31339772715033) (lf 31339772715033)) (lf 16040714443) (lf 9150666052578913616040)) (node (node (lf 6644129827) (lf 3539303) (lf 6644129827) (lf 6644129827)) (lf 12685058221) (lf 66526426865737) (lf 7584210993)))) (node (node (node (node (lf 873787397950718084) (lf 1007735) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692598437) (lf 3375481) (lf 125905692598437) (lf 125905692598437)) (lf 12819292335) (lf 16711884953)) (node (node (lf 1187857) (lf 69827243663423) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 11274616839) (lf 102816082649251) (lf 102816082649251)) (lf 8412670172895966150788) (lf 17114587295)) (node (node (lf 118208171532435) (lf 3195163) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959873587) (lf 117657945423896) (lf 3959873587) (lf 3959873587)) (lf 120410416455883) (lf 1908841)) (node (node (lf 14832345243) (lf 3457353) (lf 14832345243) (lf 14832345243)) (node (lf 16711622837) (lf 119860995244116) (lf 16711622837) (lf 16711622837)) (lf 5704933443) (lf 16175177933))) (node (node (node (lf 1237127) (lf 2072789) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 3408255) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12819308721) (lf 999920078253801626)) (node (node (lf 82814444134824463330082835) (lf 3195139) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11611234469) (lf 15301640199) (lf 11611234469) (lf 11611234469)) (lf 118211393167559) (lf 14832836769)) (node (node (lf 84628054252200188107210760) (lf 3457321) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103915996881045) (lf 126455112319016) (lf 103915996881045) (lf 103915996881045)) (lf 7315497029) (lf 66528037642313)) (node (node (lf 6375596055) (lf 3408215) (lf 6375596055) (lf 6375596055)) (node (lf 105016045559979) (lf 131956025983066) (lf 105016045559979) (lf 105016045559979)) (lf 12544182333624451366932) (lf 62129856897071))) (node (node (node (lf 368645) (lf 2039929) (lf 368645) (lf 368645)) (node (lf 8486322024707295297670) (lf 12080021509) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5570601027) (lf 16980353243)) (node (node (lf 86321931657363) (lf 3178761) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 12080021521) (lf 4228243495) (lf 4228243495)) (lf 48933166964745) (lf 59930162520133)) (node (node (lf 32437673615379) (lf 3359031) (lf 32437673615379) (lf 32437673615379)) (node (lf 93696104730988573316399126) (lf 139650057355316) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 7449747535) (lf 132506789388457)) (node (node (lf 10805829785) (lf 3514795) (lf 10805829785) (lf 10805829785)) (node (lf 68723570810925) (lf 138555109113976) (lf 68723570810925) (lf 68723570810925)) (lf 122060287959238) (lf 17114718439))) (node (node (node (lf 253969) (lf 8523833403) (lf 253969) (lf 253969)) (node (lf 128104984289445) (lf 15435874309) (lf 128104984289445) (lf 128104984289445)) (lf 55530505183301) (lf 52232909938719)) (node (node (lf 47830433718291) (lf 3490067) (lf 47830433718291) (lf 47830433718291)) (node (lf 62125695672361) (lf 15435874321) (lf 62125695672361) (lf 62125695672361)) (lf 128107132035269) (lf 56631493189671)) (node (node (lf 981871590655615122) (lf 3309885) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279119913) (lf 125356808634426) (lf 66524279119913) (lf 66524279119913)) (lf 8781650092566125297862) (lf 16040681643)) (node (node (lf 93469629776035) (lf 3342701) (lf 93469629776035) (lf 93469629776035)) (lf 16980091037) (lf 14564384981) (lf 132507192107241))))))
set_option maxRecDepth 524288 in
private def p2460791 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x236c4ae400385b6296c11681b901f6000c0008a4714e60d546778a63021e244446489390482339c65c4cef86aa1c7c53982db14b608b409a8133025a29445248021069e33bc54383a710ea20dc3068a7b00a629ac39a828b06262a0a679c3a706260a2a678c7d5114d33be38f8a5b045a339c647ca7f19da29ec39c8c8e99db1c7c0148027004a008c38c87150946130c535873f15060c4c3ea8ccb151e297c19b895511a6266c45884eb15161604675c7ad103933a626186070bc5339e38f81d919cb1ca4391872d1506338653d8a6b06263382671c3fd00f933865288a490042181c2cb881b0d9a1b3c40e86970d361ebc3d8809d00fa0bdc0d5845286ab0b6c52d822d026a04cc0dc80fb00ba000c0008a4706aa298c087890d12222304464891f127205941208c6714be0c6465c8cdb804e0094426886b1442331651a8955066d319e1c4836886ab29cc16d8a5b045a04d409981b901f60d3c1aa8c67150e33143b687630eae29ac53d8a7f0da2336a66fc5bf19bb23644dc4cdb8c1200a401380230dda278c469899b09de128c2f14cd98b7e279e4f38a0f136d335e4dc8cd593be256a669ca35136533166698a7f18ca29ac41d8a5f0052009c0128023066e2554469899b1989334e0148027004a20dc41d8a7b14be1b4419b86ed19a330d44ac4ccf8bfe178434c868f151e21f453b4ccd866e297c665c39b04420a12663ca1f18ef28f451d4c6794e608b4013802518ce31dc53f886b1442234c4aa833714be331c664c84514f5331e3688cc098ef00a40118c7714d621ac51388d7133e331664084ee98cf296c116805d149e291c6338cc514fe08ec0448c6911e53316014802500461d3463b8a7b14d63304435882d1442289c46988d71366267c2df84ef14de128c2ff85e29987317c50f4cc18052009c3768c6b989621aa633cc6b18ce29fa64ec4ab0e05319e014802710d6288451388d311ae278c4cf8c6714d61d9453d8c938da21bb2635cc77193a29aa499c99f141e289a16dc0fb12660b6c0828a6318d6324c5434cbf866e256c46c89b90b7e32f641c8a6e996f299c43d8a8a992708b465b4c6b8e3e08b43a0872f1506324453f4937943a24da16dc93305b608b409981b901f601745278001148e29cc6458a871976298c0878c6b121a243c4888a5f11822314464891f11ee24e40b28167063232ac440895311ba25bc649808905be0edc1ec88351515324e1168c8b150e000c523808704861c9c6494cbb845a322c543871f046e29fc6328a6b0e862a0c648c7cd0e29322e3978c9114fd24ce11680fb19160414531893319732a1c65bc39306d132c618c8336993f0594440816698fb23744b74933991604d409980270046213c64f82d51916041409a81330372293c5238c7d037224cc4278cb1196b2374659ca1f10d532c60dc805d149e00044de8c8702ce32be48e8c69917a24940ed493385aa000c523824318d224ca645c1b90002291c6458cad821e31a44854cab8632009c0128336995329ac653c4c318f1327e13a8c9b993624fa645ca73045a04d409981b9149e00a40118005148e0d3c11b823314fe327c5438c6514d63294469899b19153296013802519472554650c33718e1327e07d81b9026604d4116823306aa08dc53f8a7318ee29ac64f8a4f148e31f24d0c8d91341327e1aa813502663276633899f1937235c642ca2710d531de0148027004a32142618a2118f2234c53789b313c616fc41686ed18ed3266426886a992f12c42e885690e0532564e08a251481324e41b8a7a99231c7c3a28c8f94d6323626187189917319c2778089096e322647b8995943a2652642cc651909321e42c85a30cf612c42e84c8590d62a1a641c38718d93206251871898ff319c53542db83720b6a63ec08918d223ca63dc59d0b7d31e630085e285b70b6c02f80030526250c634c8bd18d131de53d874b0e3131d63ea881a98e7181c34c86cc8663009c012833110d63126624895498e320ec52f4c678052008c6334c6f8b3a29ba636c3fb08ad31ae1c6836898d3249402e8a4f03b5319e277855b09e5319626187550e31318e18c83d90665318618b8371046e0cdc383895318bf28f44f64c5d89021bb262dc6d10dd531462bd8c5098b30a943c44c5785ee31563eb809c98a71f343c44c5185ee0272627c5490c8131363ed88a69897278c624ca351441311e084810717ed31161ab870518872594620ca0f13e530fe0b583ca987b032419b4c3b8796075431e4c3982f618f261bc41b079530d646b89e6986704141ac4c31846e0d5a617c5d30b7a30b661289bc98571aa4353809c9853234c4aa8334984f1f3c4544c2591ba26c2604c00b041e3022611c66900f9308621783d0983f0fd45ff4c1d8f061e24167854900f9306e30785e298330bcc0ff4c178fce1f9404e4c1591ea23a603488c111d1304e45e80d1182322ec0054c0f8a5e1e1a606c0d91817002c604c069117628b44734c07943e301651e895e98071ccc3754c0191ba12b44f6870297ff1eac3d4807c97fb14b4353863a97f70f9c1e54bf98986177a5fbc23904762fd60058089117e28bc47a4bf391ea02225f8c8d5146d2fbe5088a3d143d2fb6236878097d7046c2f14be9849e1c625f3cba30e522e925f2cbe517962f4c3908bd897cb2f945e3872917912f96391873317a1) (q (ReplayFast.packedGroup 6 0x23744f688670e1103a6524802107ce0f1c14f801f01d2031a693c02500463314652c141122a234c6524cc5804e009441d8a5f1a4e331449e491d80be01740008165123a22f469ac97707c9349e2f48d2714d617e465e4d27804e008c6938875106e0e9c2f18a7b14b6130c138872714fd349e01380230e3e1db46934d31946a2552676c00301f60094011834b1a6208b41a4834f119a050448a891911a623644aa89b3145233b45478a45150e1a646458a6b1a67181c2f04ced948a33b45434d2f8e5a21aa676c22d1a5e29ac645c86b19161cb439c8a5b14fe33b453d4d2f8c0e34bc651ca6f194331ec53b8c9f8d1e1782522c027004a3282466c8cd148a2a3a466c8cd150e31962fd8d2f14dd24ae2cb876b0626206a466c5e9045a20e453785f914d624ac632887514fe0e9c466434b81f6009c0128023104a216c1a5885110ae29fc5438a8f193e050448a88d31945327e2f48c9e9a63000c6988d3306e60dec52f883b150d278e51a89e29a67008c0128141122a234c4d98029122623744af8357106216fc5378317108e297a698c0fb026e342c54385fb14de34c445c8a8e9a63342c5438d2f916234b641f8a8a9a571ed403e4d17980a24ea689c1411a0328a4672c9df1231327e64f8a6f0bf229ac34c8c16993f22e441c8a86982f130c2f24a458bd23402495c22d18ca24aa511c8d514452606516891c925729fc3b688cd846e296a45cc5fb1a2d04ce30485e0810f22a445586ad182d000e0dc815701f604cc09a8003020a298c04386fd8dfa108c20b8a8f10fe299a37eca5114921bf4545887910f621dc53b8a67151e0f44455836d05da30aa37eca51149232fc533887f11022a3c53b88a911561f9c615441580ba000464f438d8f1a1c8462d408794c6076402e8a4f0002076c4928927125622f446088cd11e624744c0899113a629140b281670b46021c2118a8f0cfa0e3454384151516009c695883b18c6297a20ac027004a210452f83191a590e362118a8f19ca108c54788550806009c01288410df9021e5318027004a021c5438393071a114452f83d31a560cea043ca63010e2a2c689833191622a3a043c84f0b46298c030805d149e009c0128a47110634c452f83191a5e0cdc1d8895312b60cc446e88d9137a27244dc8d250cb2021c33e840b0c5617442b08088810f220c4278005148e2a3c20a88b91156021c394873f0cf212d42e84d3187f60e1c2284d2f8b46344c547867d109e009c0128d050dfb297c18c833712a6255446e88d3137a284451d8a210ba220cc451886b09461bf43dc871f0e2629fa696c3371a57256c46c89b91a53349465e4d2784e2296a692c029004a347a691c69d1a431f944534d1f8b3616fa1c6c38d06cd34764ac82711a37235c49f4d199066254c51e8a109a27294452488ab11521a7434f809d05ea0db2687c6a10a5a190a66dca5114921094213809d0d56305c4534cbf87da0f2a657c87710fa2a2c53b865f0d1e18f24aec6991155000e4ae840314e603ec0018caf14c60e4c1b34caf880604d409981b902ae03ec02e8a4f00020d3465f8a8f081232ba65fc1d9004e00946898d0f14ed000e4ae8a73000604d409981b900ba293c0008a4719b629fc65f8c69821e31a44854cbf950e100c0ec81b902ae03ec5288a4910a20d3465f8a5b19361c7c3a08745150629ac26187130fb21f5c04e869b03ad32fe543840303b2055c0138025197e297c19b895b11b226e468c8a8f081222d44588a6715062a2c1f6831308a534666898a7718f6345e6818a6e9a2b1f544544cdb950e100c0018135026603ec6648a5b19b6298c1c7836699b704cc09a8003150e332452d80fb03720d3466d4ce591622a2a664c84d1991336e54381d9197e297c66d871f19c932fe1cd8cbe9a27294452486a303ae305c4574d11946a28ca65fc40303b2055c5288a4900ba293c0008a4703b6249445e88f3123a05942048405151e022434c855903ae1154183809c92bb25745438003026a04cc0dc805d0002291c65f810f121a230448f81651a22059a687c83b1a1e297a688c027004a20ec52f83191a1f0cdc4ad88d9137231ec65e4d0d849e0da263dc029004a31ea65fc029004e00946858823104a20ec65f8a5e9a1731c40138025062e0cdc1ab8d09980a254a683c41d17f532b646989ee92bb29cc0018135026606e407d8001148e25746564d05870e0d9a681c5ff1a031a642f04cff951e108c1b34cfd86261152664c72f193525764ae8a5b10a20174527800119fa23744af8cc906ad326e0138023193609c267eca51149200a40138025004624ec4d882710e3e1d043978745150629fc53584c318f21c4c53787d90fae16fc2ce809d14ee33e635285e692bb0174527800112ba332618f8caf995e0592660ccc90e463302647c7231991257642881d906ae257c46e8953143e25746478a7f049a009c012833714be0e6c67c8a8f116222d45458a8307f633ee189845699f329445248cf90d561ab404e4cf994a229242f384cb0e22027421388ac991f339c435495d90d61c7c4ae8c8e999b17fc2f0495d90d61c7c01380250e521c8c5418a7b0626333216dc38f06d5000e07d82db000604144ae4cf787a6115a67ac7cf114d33be1cb8368997314bc321495d94c6296c11688c89273196c31e48c9871e0da21aac3370483) (ReplayFast.packedGroup 6 0x297c0138025004628845138a2911a6235c46c8955127e246419d814107a607641b3836d071e08b452d826b05f6114a02ec05f00ba293c0138025004622c4545884114be34b45378d25136626e446988d9122a256c0a0833b1956076c1f2892711a328bc4bc48c1895a1c0a000c001068e2a1c5398c2510fe21dc43e88b514ce2a2c53b8a8307da1c6e3ce80038cbe2252000ca7300061c6c5318001151e0f1e211895c800303ec09a8347150e29cc001871b14c60e0402e8a4f004a008c0008a4710960f1c4698915028206cc63443c78052009c0128955136632ac19b8a67106234e420b85bf071e0db45378a5b045a0f1c64d471b868e2a1c1c08135004e00940118851062e0cdc4a9895512b6237446988d912be24544cd8a21137205044358135068e2a1c428871f020203ec5288a4911822a3c4ae8403084a109c1ab809d045a32ec6458a5b14d6339c25f8a7f0fd21c6a460c1d900c201745278029004a22d44588a831516076c49388c113a623f453f891f11a229ba48fc029004617fc3378ca70bc61b3c4a08a6a91fb1c7c47e87230e5a338452d4003868e2a1c0018a6301f634da1e3c72f0e8a247a001c0fb026a0d1c5438a5f0202000c62b8a8f19da0dec539805d149e00940118c65028207640ed8699124a22f447988b7150633c453f88fd078e296c201891d873633f21e3c1d906f6214448e83c710d622dc3968a8314d6165c63943c786f623f452d8851149e291c50f8a21144e237446988d712be26cc4cf8357078e339c11d860718fe0222632c029004a244c48a88dd11a625bc4d9895d080610746818a6714de0c7c1dc88890b85315e1a38a871a4e297a522c39b19f52506251858109d5247e6548a7e923b0dec428882f198123f611b8cc891a3170c63d86569173277437ec08911a223f21e3cd0319450d1e09a80fb068e041453188b90dfa0dbc1e348b981f6000c1a3810514c622e41b781351a72299c69488dd12de20ec52f883506320d9c545840311b70f641dc48cd93da28f44cc48b9868e041409a80fb0dfb298c41d8a5f072634e45338839063229bc5228cd71a490f1e41a8d39196d0d1e53980fb078e18241b78347123a298a1e3ca730c1229cc09a80fb1076297c1e38a63062e20e45228a6f12b623644dc8ca0882b11ac2674353862e0cda09ac35302690d360bd83d0826b29cc09a834d150d0ece3d7807c869b03ec45c8c65151d0d2e5158271026f236c4a0413594e604dc2f480fb1076297c1e38a63062e04d41a88cc4826b03ec09b81350696233468540e993c21bb2001c0fb02ae03a400181050dfa298a001c1b901d2105448f88c1121a20a400180fb005200940118001148e29cc087834d07662a1c1bd8141122a234c4d985bf199e29ba612ca8f19b625721d9c34d037203a420a891f118224345238001021e000c1d9891d86e631c21d9c82b004a008c652434d94e603a40ab80fb069a2a1c45c8caf151d0cc626185e281d3000c0dc80fb01d20414531835307660cc454349178052009c64943319a760cc21d8c7af10390cc60ab80250046050448a891711a6235c4aa893f191e296c62b8a5f1956309453383d3123a0ec41984c57870e29445248027004634141b4841f084208b404e827104d61c7c397874105f629fc541858f18ae206a647c023004a050448c88d9145224544698955071e323c52f8cab1a72299a695c7b31a55323e4278c6710d6093c6478a7e99ff108c68243b381d20414531800306a603ec1d9836f1a8a33fa6a3cbf11369351607d800301d20414531835307660dbc42a8d3914ce34a446e8a111076297c1be831914b620dc41c836914f629bc127859b14fe1b444194d438f76350636887029a7f12b469ec6d10e0d34a64d88d288767008c01281411076297c612891511a6255401383931a72299c1d983369a73105c1b34cbd849e1c521d8c42d07950d4e2fa85ef197a2a1a074c003037203ec02e8001148e03a41a2810f121a230448f816506a60ec469c8d3b870234da69cc0250046050448a88d312aa32ac69bca5f1a0a108c5478d27916233b64208a8a99631aac63cc7e9114d2316261871287630d4c000805d0372291c0748345021e2434460891f02ca243c46288f714e603ec5288a49149e009c01185e9026e17ec2fe88b914de29ac5478c79098617842bc8a7f0d36027416980890f8a32c420183b507620d9c1b68387071e08b452f8a5b06661cbc68e4cb194a229242f485fb14de17842fe8a6b18f215e434d809d0cf222e4547884b004e00944518a3b11ba254c20f8d051962297a612c027004a008c0a0833b1a6224521e3c393068d0d4e543805d0372000452380e9068a043c48688c1123e0594539800301f60d4c1e3836f0c120d1e5288a49068d23d6179809c90cf309451d43c7804a008c0a0891511a625546558c7086a72a1c1a6c0e914e603ec5288a490bd20e4c1a3c5e10bc60da41b3857905e6108404e40e994e6000c0dc815701f600940118a6319da100c1a3835106a60d346938a8701d2050448a88d312aa0f1c4ae8a8e878f100c2048a67004e009419b8bfb14bd03a6201815700ba293c0008a470bf617f445c8a6f14d62a3c207840914ce059448f88c111ea02242ac85e914a22924013802518f2178425184c309761a6c53f809d0f8a03a452f833712a6))) (q (q (ReplayFast.packedGroup 6 0x22d4582881d11261eb422b8afd074a362246cc84b015e02b42fd80d71aa616f438f89b11372237446c8a1112b620cc19b88b50dba2c146758afc9477212c32280af015a02ac6ea8ddb15b217ec06b8d530b7a1c7c4d888dd147622d4582881d1036224c3dc84530806228a6edc0ab0152376608d839102a5354e2fd80d71aa621aa6eac0ab01520dbc1c08dd49baf21046e94c6d815a02ac1b78c6c9bab2b6408d8152990702b40558c829ba7359c037806b0d1e19da6e8c8b11611373e1b78d709b9b2bf46d88b009b9727144ef89669b8326fc51a8a129b6321642cd84ad0902174461685ba9b5b035c5704d678d62359a6b6c81b103a1f543d68b010e462bf26b3caf115ea370458485ed109e359c33c8645015a02ac037806b1b5a2b646e48dcb0d26356433b886b1b622b8406b8c2f1b2a04144dc8ae511b2108c4ad845307a60fb46b683349b631c7c05780ad01560fec22b84530736229456e881b1b61372e047808b16221abc32f8dc69b9317b42cd80ad0156287c51088dd11a626f44d98daf1b2a2b9406b8ae1070e33fc22b8b1107f6371e4588b0c9ab302b4055836f06f635626d6c5ed109e166c05780ab0152054c0a683a506de032456e8d95136226cc46e88d3137a28842e8886b09461c7c3a28dac9b832bd457880a91ace02ac6e0815315b217bc2cd86790c8a02b4036806b107620d457080d71b2a26c446e89bd1b5e2b9422b8d39080137161f384369b832bd457886790c8a37041d48ad89b87235c6ca4dc190762b842cd85ef01ae36544d888dd137a36bc1c98ae49b7f083419d4daf90ba36ba6ddc8351611359e07d8af115ea166c33c8645015e02ac0548d6715c236ec584884f0bda174c61789bd0192035c46e8ad91362287c0aa85bb06de11cc435871f0a262bb43a283a515b936ee57886450cf2359c57080fb15ea166c037806b1b762b642f780d71b2a26c446e89bd0ba6215458886931b7b20d433b4dbb815602a40358a551b76044c1cc80f702a936ee05580a901162a6409580c1075205526dcc7df1151359e6dc8d6710762c226b3c0fb15ea166c05780ab0152022c54c884f0bda174c4de88dd1362287c2dd84731ace04a40aa836f074236f26b3c47315ea17b46dd801b02262b646b38aed0902211457e4d6795ea213c05780a9011e2a64289850b0e3e134c6b3886a9b7b21ac56e871f0e8a144c5764dbb815602a40458a99024e04ac1c581549b7303ec57a80c910762c242f68c2f8b36213c6174db7868e287a6dac74510d536ce40d8b049b631d045824daf820a174a6d6c51115d936ae4d8885d020a23744de85d29b5317bc1e9884f08460fec5728ae106f6041418b80d70ba635766ae83349b4f02bc05687cf1b4b1e7440c4da38bd202bc055861b0d962bb432284810b7536861e983329b3f1a4c3654d9d8b3616ea6cdc7b90e0535761a3895291ab166c05780a91476290446e88d5136227046ae4d99894614326cbc7b9114d36562cd85bc9b27312c3754bef90662fbc64c4d9184aa1c726c7c2550e31363638f850c9a8f351c4454d8b820a0c7c1ac4bf191162fc44f24d898e762b726c3c4ad0e0d36161c384569b0711fc3744d818b4a22f26bfc2370e0d35f62cf85a1181535ee4af8a3d122535e654a8a51013e033406a8c0a9aef175426c813c926b002c49a88bf945e22fa60acc15011135d6082835a919b23342744d73862e0d626b8c0ad01560dd46ac4d6f81a60cd268fc0d71a3d35b618c8ae898eb02bc0568c7491cf239c0344d57815e02b438f87331aad35ae33c86ca9ad3166c06b85bc9acf1d641c18adc9acb1ce46b1c4810dd1358618e88bc9abf33643744d5d8ba216fc608c4a308e6143245ec8bd1821356e25685d09ab335445724d539aa628a26abc81d160935563998b049aa733742de4d51884611526a7c0ad0156222c45883d307b22c44229841d15d1353606b83349a97120437489e70b753526410820d1a8a33443754d45904a035c106837d066d268e51689a29a7711b42a2849e9a6f1b443e68bd299ef0cdc19c836f19ed0ec62ca83b09a5b0e3c127828a99c70ffc6714d298fb2094c38a4d27871e0d92685c1e70cea1b2267dc8a71156109c6284a6b899629aa638c1e10d8631c2676c4c919da1c4c2f387d90fae048c04e4ced803a132438987190fb20962673c609175d338630d86091719336e2a8849e999f1f6440d4cc9815602bc57a86090d9933163ea8b0099832e6c39e8bce99770df465bc047028132be6558b930e7a2cfa655c7250e4e2cd227cc5e109f2179a654c1c503a2114a611c66b1845329621287dd1159328e21188aa99430e9464dc1e902a5324e30e86cc991f13043894c8b8c0a178a63fc6970d8931ee3e6871298e3206c634c7d918a931960f48cfa98af20741758812984b0914144499f941e267a539c697097e1792535c7d70e25298e116871c94b7128c38e4a4799a628824e9ccd30b8525e638f87610eaa01724a0c8dd13da1c1a49fc3471275247e51e89e091fb28944e048d7985a17421a3ca3d137904d662f89e080bb04d453f400181f60d1c5438001020a298c69d805c826b245c53d405f91f2280c4c1405d800204145318347150e213c081813501f62944524805d151e108c02f886b115622a434f869d013a1f743f58a830e5229fa02fc4231a0a) (ReplayFast.packedGroup 6 0x38066688332826b1c0c09a86e89b8320cc6e085d09bf7128c6fd49118112042c47c8a03122137fe18c83329bfb16ec4f386ec9bf703ec2ea4dc7885a0db26c5c8591b1536ce62183569b470f6451b888a98eb0c5c6194c018e421ba254cccc915322c04358864518022c4441b8afd0da220ec570883915e2216405780ad01561b342f4886d0c3e186c56c8aed01ae12b43928d95136228f44f687031a861ee46d94c01906e2bf4368883915e2166c42c80af01561b34453861b1b461ee43e78aed13622c1439a8c0095331ac405780ab15322bb430d86cc9533332435881291ba22c4432f8b0d18ea173405780ad00da2a64047806f09aa371c3e688b3160926d651289b49b8f1c4c266852f0f0220dc40d87b698eb1ac43a78b051b5a2c344598c7493cb28944f24cc99b8e2c243588cc89bcf1b443938de69b9328dc4ceca251339371e6e48b111b5a371a6fcc60117f125a64c389689bcb1f346f24dc99b922c143588cf49bdb006c26481250bcd3736368878d1ac537266d688b7161936f624085c29b5b197c0944d8b8ba21c0c6b8cc41138504a609486b119d702bc05586cc99ab092438a4cc589461742506ca0f141926ce52385ba82532be4358806b00de19140948af5199217fc303860b16122bc433b8aed15b216746d489b31b1126e64dc8cd5066926ce2f48739090216ec4d98a35144232644358b01109631d66e88b10825301ac0378129161218546de4c2f9b960d6246acc05136104a657c86b100d601bc32281290cfa2c4461788d50ced31b63ae881c86a30d443844c1186b2311c1ab48d595e2168c2f488d50c3a30441b78d7118da2b82608caed18ea213c6e6886a91ef23dc04448d595e2217c2d185cd15b2188c6d4884f0bd202bc05680a91b4e2c14662871f0e521d045808add1a5a22ac57288d5020a25844b48a35130e26cc4e385bb18221752662cda9109e02b40558d5310d62b8450f83fb147a114c4af88d4985f2be4094867d162217a435880af015a184c30b866f15da2b645868df9116e2c146178c838e3e3312617c84f10d6287c51e895f11aa27063e788ac91ab100c211841d15ca362c5744893895a1752094caf90b4630bc588887d1b5a213c2e685e901162a6432288b511622c14586866f15e233ac30e8ad911261c7c4358d531b922b846418128912702bc05680ab103a379444987b908a6100c4518a4111aa289406b89c115c236bc6418ae499d72bc442f85cd0bd21914576862319d637365108a35136616ec2408d889b5b30bc58885e9015e02b4055864506de371c3378af11b522b6430e8aed116a2c1422b889307f62074570837f15ba1d7c3a98dcc9b530dec1c08ae519062b82617caf90b4602bc056806b00de37ec6f6871f185e2c3433b88b70c262c145768cc590361cb46624c2f8e3e17a435880ad015602a4322866f18ea35b45788aed160a1874394874115b22c0456e8d2d11562b946d4810508ae30bc1cd8dac9bf70dbc6b88ae118da37e6035806f0cee185c6ac8ad89bdb213c57c85a30bd21ac4035806f10d6287c51e89bd0ba237b45868677116e184c30b8b0515da2b642568daf16022b946f8c7d51bdf108c4564ded8b4617a4427886b143e28f44de85d301f6174435886450cde2bc46f68aed0c3a372456c4ded895a2c046e8c7df114d35b605780ad0e3e35b26a7c7b9103132d665a895e98eb1c7c396873f160231d45824cb3854a0f42613c6430efe0f4246ec5a31b5d236605680ab0846234e1c98454914b02bc0568df88d6337b45868dd11be22bd446c86790c8a37bc58488b7160a196c3588af90b4621e44528cb311ba234c5728a338846309a469c8790b46213c4698a32996702bc0568a1f146232cc5708d4f1be71e2c3e7881899670dbc427839d07362b6456e85f510d61d146f98aec94672724508862d1066055c18b831f15c2341c57448d386de213c05780ad0f9e206c469871f12de26f457688dd0be232ca469c36f109e02bc056881b10321c7c3c5896f15da17c44358daf14422b64469839d1466353c570496f8ea21d7458086d115f9229643c8679015e02b4055845508ae100c452841d08460f4c40c8ae915ca1e2c18f888b146223744b789c9076e18ac14785150f1137e63e7881a9bef09041994df58fda1e026f9c0af01521c7c39d8513092a2bf26f8c6991ba32c446f68b0d1ba237be41c88d89bdb20fc46c4deb815a02ac6a84de9880622a26cdc4a31b35359e1068c5a923f247c4af48d99ace1a6446c4de7841a1bb26f2c0af015a206a6f1c7490fd937863c586e8991332240444ddd81ae0cda6e9c2370e0923666e988d91b75376e11b88330e0a32b66568a1292c728944b14dd7948227c651289f0947708341998cd118b923665888d670d1e2be443e8af10b3a1ac46e986790c8a212c6eb8ae114762b9418b88d9143e23744e48a110c5620cc28a8ddb1602374c6ee8ddf8f3a22d45824ddd8f0222d43e68b049bb71b446c4c83d15f923663228af11ba62c446b3868f15f2167443e8dd715c219e43588a3b15ca0dd418b88d915b2212c67585f715da362445a8b051bb61d443b5875d16022b7457e86d1041a20cc50888dd12a6278419b85b70dd9376e05780ad1bab1e7440e4d89815e02a438f8511098617745808ca10e5e2b72675c84b015e02b4055886b0e3e)) (q (ReplayFast.packedGroup 6 0x115c40e8819112a07a43b5875f18a215f432f86bf163a2e2c5d08b9f0bbe17f43688b9d095a19f42d18d8a9cff2bc4538871f0e4631c41d98ba09cfb2bc453887b9141e206273dc3eb1cf3079c22b4e4586260e9c41b876910ea31c441d861f0c36014c146828b059a391273bc52d0f0139d60f184569c7f15f42b7881a98e320542b8881c97cf021c20e8bab174a22d44598ba7106a2ea24aac52d0fc21e0248cc52d0afd021e043891906262e945f38955174d2f9e39988b71c7e2e824aac91906262e94043871f074e21d441b8ba10e6a186c5c5491997ce021c4aa8ba1106e2e9c48c8b8b0e7e2e9468a8e7a9233021c38f8955174220dc5d38be7156a2bc46388bab116a22c448c8ba498e32f9c55a8af111521fa43f58e7692ab2f9c043871f156a2bc46388ba70e721ccc5c58ba51a2a25545d54c7197ce021c38f8ab515e20e9c717887508aa2e2c39a8c7117492f9e5d180871cea20dc5d38be71cf239ee5d588b11c7d39e655a8af111521f743ed8e7791561a7c04e4e759cea2e2c0438ba10e4638bc5d34e75810e1cb43928ba71ce720dc5d04e718986181c2844e6f809e0552640c22d190139a610f828c9c5f0e9c7174e678efa19024abca2512ad27ce0cc8450828f073c1e5408795e229c40438ba7028e22d44588ba517520c4c1f689f308a539962d18b9c93e7079c4f94e578b2a1b2a729c7d31cc9283e3cf87a100f927ce5ff88951c1a26f614e83c891e723cc04441b58a421e020a3c14716ca021c5d38851036a2e2c5d5895d173a17c44f9836f074a2c744358a1f147a26f473449f3810e2e9c0da8b8b175625745ce85f1028e2d944288ab515e229c47378ba9116e2e94189844f08aa0f4c1f381e9169e2c74029837510d6041472b8e53144e287c3a98a0f147a2e8c4f989bd1ccd39be1f6844f08a20c1c0f0809d1cdb1a744554e699cd2168c5cf8e6b8d2622aa734cdaf0cf222aa733c4ad1c5139963e8809c85c70b8c17083569cc7034c1f083349c8f20c41ad4e438ae61e02477c06913b623ba70fc67d13db168c2e844e3905a1ba2043c1b5028e2d9455a8af114e20e9c0438b9d10ba27b42718ba50626113c22a83d307ce2d3c0f48b1d00a604141b98e5698ab1b0c40e4a09902a153c40d44e3906a2ea462a8087173a0e9c0da8b8b028e2d9445488371742138c3e78ba489c722a42718e1e93db0e9c41a8ba9028e2d940438b9d036a2e2c3b187570ed22e845d18ba518aa138e25686d1106a2ea43c6885d115222ac3dc81350e0627b44f98a3d141e28244e184e30ffa0bec22a869303d22e7c58e85a31c1d138e33c84ad09c6362c3498e2c810f0e9c0438ba50ed2182443a4087906a2ea40438c5591662eaa043cab515e2021a4aac8b112332ea41f684530b2e389c0f08ccf18a906d6130814716ca13544aa836f074e2e9c1d28b1d07362d3c0da8bab15e229c448c8ba506261dac4588ba91c8e0fb46958c2b83ce114a4afc6d117412466130814716ca13544aa836f074e2e9c1d28b1d07362d3c0da88b5175506d618b88511ca6390c2fa810510d6289c50f8a29141e28f44ef89f312be26f448c835b036a0d6245fc8bf001506d60828ab515de29bc5598af1115222ac33c8daf0bae16942d385a3173e30ac3f58ba31c9e12c40058bf7117606d4516813f11be0132729c7b91151392e15182f89c830a8c1e44e3f907a2ea271ec3eb03c61142715c3d31c4b032419a498d945e26324aac955060e38bc5d38ab515e238945d588a911561a7c7254955828e2d9471f8e2b163a041442e844f08aa0f4c1f381d9169e0c5c1b98e2f174e17d44358a21143e28a451a8a3d13be25544af891906660d6c72982011c8138be3b6861b10e938ae72f83071c5639845d38ab515e238bc71e4e618eda188443a4e5f83d2115272ec0c3033603da72dc1fb045139660fe83c89caf0c5c146828b040208b41998e559a120d6a729c045009e2c74082837b027d39463dc88ae9c9f216c11c86d90e09017e3de87bf0112017c2094e4d854a0f22725c57d013939262a7850a9c7f38fc5d38e431c79391e2cb881c9c8b07e41144e4392ba2e72720c22d050538fe71c8b9c9c7b38945d54e2b809e07a430e81529c5338a43814147871e34e47158ba715e22ad41b2824714e238f441b8e3f174a1da41898875089e051c41d83e90452186c029828c9c7f0e3c69c83651c562e9c5788ab5049638bc5d588351c7538f61c78d3915e22ad41b2824b1c5e2eac22a845106262e941f68e3b91662ea271cc76d0c1a21d271bc76d10e938d635588aa9c671e6c3ce88489c6314ac2384e2b871e0d941258d39156a2bc47158bab1c5f22a4455857d03a60272716c5a3173d38ae1c78e249c5320b42ea4e278b2e206a712c8b511622e945d48e2386260fb42274e2187a20f240ce8c1c87671ec41d94991945a264270fc7df1745387636888530f761c1270dc24f06c9386618f84090771385e70b885710ba2ee270bcb6710aa2dd270ac84f10a22d9a709cbd710aa2ec2708c25506d9383e08285f30ba93836339867500f9382e210811706cd352e3688d4a9427284c4194c45846e31126d9c85b046e36cc38148f5808223d2704c7dd085e22a2703c6ab1899381618c831716c138061068e011acd380e0e885e6995b12b43928833195a1c0a479ca2d11e5) (ReplayFast.packedGroup 6 0x36419a4ef58392114a779c01700260102778c04709e53b6610686d1096e1f1c76c4eef841a1bc2776c6d71dd71b645fa4a4392ea290a774c37f1d8f0c647634ee7866e16ce41685b30dd93b9666883369dc7167c2d088bc9dc31cf462e4edf8236053a76ec0d716253b6e2d588c29db31bb45f9853f11d13b5e3cc806913fd3b5657f8ac318293b4e3a28b908c0b1814768c11b0bc13b3e2d489ca9d9b08d41188bf49d97160440c4ec982360d9a763c3d504120cca762c5ab0b5205845fa4ec38b0213a2760c4ad1b153afe20483589d7b15ec2664ebb8752014275cc40d0816305275bc16318153ad62a088e6932f272431689970c553ace57c8017002600544ed4eb1890a002c4c74eaf92d20d5a756c3191395265e2e885d3132e06e44e5816506363aae4618920932f1b4436a803b0ac2121c00589969d53230c4d24ea78da2272a752c5bd136a2732751c5a30ba53a86750837906fe2d22750cb2f06ea2cc274fc87f10fa2df274ec31f06ad3a6e14b87849d331aac35680169d2f15bc2bc85109d2b0a947104e93820a175a748ce9116620e0c58b4e9186f60de45894e8f8706011c13a4e8d979e1cec5a34e8b85e20bd40ff4e8984a61c72743c2a5141e1e0a742ca0f0f013a0e04d85750f122a741534e818ea21c4a73fc5790aea11c2730c043007e178a72dc57909a538060e7817c9b632f3c5a38bd716ea1b4442d8d7e9a8721ec43b8b88997f074c09344918922142a56ac48b0a152b4639b8741179501560548054959b2a24584807c95932dac5528b48958b2c840828b68958304841b34abd90f221ec5be4ab9862a0b2455ac2bd0f052ac603c817c955b010c020871c8b9f173c1ad4aa98f022a743db4a9783f62a5a552c20d18c52a862978470953b1e041618788952f0afc1114a8d8416316a53cc7271c0129562f58db0949b1c846a1401f950a007a51aca75146928be5388a2e945b29945164a25951a289250eca891439286e5488a1a943329b450c4a1794c2285a50aca591429284e5408a12942329f45084a0394ba280a4efca6913bd276e53c89da9493105c65f409d94aa02724e7ca53139d00f6015803c8067292c01949858042261251ec02f1cb50156015805480a300ac02840538056014a011c0a1004501260508048809b02840264023806a008a024c0350091013601a804c813b293404e4017802e027200ac0150139004e009809c803f2b2400f4a359572007a517cab5003d28b6554801e944b2b4400f4a1d959a007a50dcad5003d2866558801e942f2a9400f4a15953a007a509cac5003d2846560801e94072a8400f49df955a007a4edcabd003d273e54b801e8127024c00f40918122007a021c043003d0106020801e807b00f400f40338066007a4c2ca49003d025604a801e807f00fc00f4069930a01a2005c985001523964c288e48113276c04448cb93b6232a476ca0311d9233e50188ce918f280c46348c3943a230a497ca1d125d243e50e890e920f287448348e3943a238a4a2ca2f128924165178904928728b44a1490b945a242a480ca251201272e51a8a12939328d44e54971946a25c247fca3d11fd23e651e88f8930f28f44e440bf930e02fa4bac98712e9246e4c3891a88d3277c23448f193be23c24e2c9df139d262e4ef89c49067286c4194989943220ca480ca15106523fe508883291f7285c4194469931611a247cc98908d102fe48080be91e323fc05f408991f60222476c8f9011101a6478806891d723ac03448cf91da01a2005c8cf0015232e465800a918f231c00548c39186002a608c85b1821318642d8c6080bf1eec02f4e2990b238a251dc73d147504d636881349a971c946a54ced802e33b264bc859192d311e01b8c4697ef00e45fb4dcd8e5637326a9c3811aa537b600b8dec99f7010c67d48bb804e22ea707c85d1c1d350e4298d429c3b0eac7304e0b8e4238726b3c3911c1512de3938d66821b00dc0864303814a0c0a0edc0a303b5037601280dc860302941804211804e0842109c0270425043e01b810e821700dc085423f807208fa11ec0390479090e01c8242896700ec25944b5807612da243c03b096912160148486809700a424240238046012a024c023009116160538584809b008c02640db804a036a72dc2bf1cb51056021841499b700c466d44d38086134a266c0430999134602184d0899f010c267449d8062127202ac03d00a91666057859881e300b407840f5805a03d2079c02d01e503de01680f6862b02b418a4051807a0142029c03d00a531460218c50824b00fc0924127807e049a12ec04104b909660208258825700fc09544998062126207cc02d01f108ae017822a84bf010412f425b8082096a24fc031093d126e018849a894300c42504229805e08a2112c02f0449089e0178226844700bc1114e5d805a397269dc0311a7522ee36886d70db2002c10988bb145a24b2722c5f51b5d31a6027815297cf14b431d45878b0e142a043c087156a2bc420c841b013a39145f3831318d21d4c40d856d0e2539f6265871c9cf707a43674e538d961b140f486229c8b021c20e8bab156a2bc420c841b013a2f9c1898e45074e2e9c2c788b117521e7455a8af11ca62062722cbe706262e8c043841d17562ad4578841908360274538858f1c8a39ec5d38e7d1cfe22c45d483ed1a56)))) (q (q (ReplayFast.packedGroup 6 0xd641ab80fb020a08b411b8a351502178453587150d361f6404e502f87b20044007800d10ea4264817909b907228ba84cca910022003c00690489fd300b40158fe8a12f00b4015836f06e60dd452c8a89212b187c7f4509387a63902848c96906b540de81b9091001e22a420e8425084e3a0c04e5091a06e229a843c59d210d423e22086c8984f05e46135037a11240da846ca5d06260a1a845c3d311294226213869f1155421e06b8ff6a10b109c45550378fce40da841c8ff143d420620e907f87da0f2283ec3e7079141ee1758314a0f30044007800d0c8a197c4ed90778b3a16f283ac02d005607a430e814ca0e717b46ca50718a7214ec6ce506f832e064c6ca506d8c1e1782835c59b14e93ebe0f486c90d9618747d750698496107c1b5506785461e0a832c5b9066d418e2ee86cca0c31f3479146df99a6272c36f85baa0bf108c68a5055805600bc82a505d8b2e144a82dc1d5039e0f32626c69d1899416645488ab0fba1f6c82bc69f01394156189828ca0a722c451250518fba1f6c04e4d4f8da208dc42d8e9d12c225944f18d1b133e3104374827309e61c143c582fb0b02353a827c6d30daa22f27d3c48118ba0cdc4168fa6a09b0044007800d0e9e1da45098de71405412e34c88a69e7700b40158f3aa09322cc00f50478f2a411636986d518153f0e7e1813ca08712b4023871f01ae17bc2cd895912a6256c4cf834719ba33942788d5b0b7a32ec2c086790c8a07643654f399e720cda817c75b205e29f2820c7130e321f8c12c503f9312262c7074d5d8b3617bc06b8d5d1b5d40f642e8c32a07720dc53e5039890208346fe50378fca027281ac41d115540ce38381031d9940c63c6801ea05f0044007800d0e9e1da43b38a1314063cac536502d81b240ae241847b181540a63f18f62a04f1f9c4544d5b90b2356a812c7a70f4a01f2811c2370dae0d6c08388c29ae321642ea8d710e0d40863b38512a03f12bc2588bf4a03b25a4419501b8b3617bc7be48d586b623542df50198b3617bc06b9017937216fa80ac5970a21404e23584d2a023165c367500f93de1c12806c19f079d402e2f78d68a0130d64614cc2912c1401e1e582c107a1017e18b87210da212dc11b89e118be3014382835b06ae06f402f50058dd6400e4178332a00312042ce8fff9f3e1ba27fec63d0c8606ac2a3807c9813081c6044ffb8daa0c6c4e54ff990b6301447f835906ae1b5c07e810117ed3fde1ec86491feb0cd466b85bc9fe7072c09242df86b20b7c1ad4ff18b4a12942ea4fef849e0e5c1444fed81960c7419a4feb802a005c01f4fe983d205527f3c1a708013f960d5840098ff163c63f4fe38bfa17cc5da4fe18b2a1b3a7efc1e9072205527eec31108a53f6e2ce862c9fb303040784fd7862220627eac1e908a13f4e5db8f9516553e463478f909fa31e7444a4fcf98920cd27e6c5ed1df53f2e3998b3c9f93340409d41f183e2084a7e3c0d702793f1609f8fc39236271a7e0c8391ce53efe0f9826c9f7b0b9c16383149f773d4c77d4dc99b923bc27b7c8ef1edd3ee60f48edf87223b7a7dbc5bf1f6b33744c44fb383d21b227d8c59b166d3ebe2b5859889ef13dc235849a917322e43444fad87a637fa7d5c46f0ae613327d4c6c90d9e15bc2cc4fa799ae16fa7d2c92703b53e8e34d86971de53e8606485be9f3f30d447d4f9d806a00e455f8f9b841a09c2664c0ab015e33243654f0b9e16083457d4f9983d20e442284f9788fa13a2675cceb015602bc35886ce9f2b07a43058dd89f23342c32f8f891f2218f27c9c53115513e460f0817d018a327a478c59d063203440b188f09f1f00ec01b85d49f1b237c0114f8b84ea09c416a83029f13197c7c3c68f0d913e16318862b02c605747c1c64718153cc618c83d71e61304e18c8ec71dee0cdc60988e69f03120c3c78eee9eff191c2dd4f5b929202e47ad4f7d81ae16fa7bdc60717f13de6381882d0ba10b6616c82e104e53dde36c82310e093dd6236854509353dce2ce85ba9ee312947b842d785ae09ca662c59b198935361be8d4c9ee316942e84f6f93fa1e5a7b6c59b0ba1121e23284869ed718345fc4f6986fa35bc76388e89ecb3d9431d4a5b845a296a7b3c04709dd3d960e786409ec7095c38e4f6184a20d927afc74b11893d7610183369adf0c641eb8d6e9eb70a4c1de4f59881a102c5f94f578f2a2a3275fc31f1d7d3d565708013002e005450b4f53837202e40b34f518da21c9c3764f4f85ba0a4a7a6c95712e5195632a88cf13a93d2e00a8a029e93005450e4f4783de0ab41494f4581920ce27a1c0b30b4e174a7a0c7951ce53cfe188881c9e7b20e45594f3b8236054279cc95b19ca04f279bcdff1d8e3cd61018c0a9e67169c05c85d29e63036419c4f2f8b4203442de4f2d988223ea795c6d114753ca62b385d09e4f1e543c98c0a9e4b12042774f238ea22312790c6d50da622fa78fc59f0b4222fa087c0b9021d3c760fe82a69e37008c1384f198b362ee278bc9b91b293c5647f89e10dd53c4e08d83309e233c3c12a85e70d423bca198c60f06613c3e12a84cb1de53c3624085be9e17028405282749e13120439e85bb105a3172783c2d905c209b2782c46113953c0e44a863d07a6055c1dc4f0189021bc277fc60d0a253bf614d87829df7166c2e94ef98b36240277bc31907ae) (q (ReplayFast.packedGroup 6 0x28d4106868f0c1229742ef86c521c615b4267504d80220034007902f142a20ec50b883914e2035c86c8a7d09021c7c826801f182629748718a131b9a427a609c20d182620bc62e50f388ee1b4c37650f19496008418e831b117943be33e85d2a1db163c40950eb91be0122874c4a709dd439e03a842d20af22a41b288ab05ea415a872c0fb08060d9a871c075005600bc7f7c7571fdd2a0603a884d10962a0454884231c3543862cd85d4a1b30044007800d107a20dc5128a1d21b2437e45b801ea1bb18ec86dc57d0f01428612d82f521414366008800f001a20dc50e883d144a01d44588a9120b3108c82c50d7878e2a4286ac39121a7046c69c50d18236182c64f50cf8e8e1e6c37c50cd80ea003445a8a911946108c82b869f0d3222a417a836506da0e4409350cb85e6096a864c2f504b5431e1c881e90899431612d836ca187032c09e50c183c21b1a85fc423115142f606b8a14a17707d40f68332a1730c8c2d089caa16f24dc4a750b58ab61612859c4811aca20b42df50b1a0ae22b26b5c1d91ad5415e34e9056a15f17bc6d750ad8b3a19242de50ab8ea61c52757c833046e3aba854c835151142861768782a137182c2f0506385461e22610c2a31841417632286c8a07720f45124f3584123cd27d3c69d114d3c9e34284a90ba136f615183d09aef166c2f780d720320cd44a9895b068e33946bb49b981ae17bc4dc8d689b571d9c85044618bf236f203ac011001e003403a8a8908c2427a53ac59d0bde35a433e8daa88c3003c006801100ea2a2484d8075151240dc54884610bd23e9c53a85ef1e4d3e9e008800d001e3e9c50c903b2142412281dc011001e0034807c76720913e9e2f485f91e4f426452c446180ea2a24230903a9af704f46bd835a94cb08dc8074461801e00340088075151220ec50b90371522299418b846113d609047938a0306e2083419b80d7205e2962793c011001e00341d3905288c3003c006801100ea2a2441d8a17206e2a44532846114b20ea47d38a6d1e4e2974829c6dd209140be30f90989e4f120418b8a53149600841b8820d0e7a31746098eef0daa1b4c06c80d11e4d3e9e1d48011001e0034310904914c31d9c43a446194ca003c006801100ea2a2441d8a17062e40dc548837301ae11845408a611406304c50c8755006200ac4598a850c364172609c20d0e7a3e9a530c011001e00341d3875720aa4122230c8b3150a118452e83a70dbb1da482a44618da2035c1b9831710ae083411b8727066e25644a98c41180a1c1444d835680eb40dc5488011001e003403a8a611082414a03aca65206e2a446098011001e003436e90530022003c0068a03205e0dd418b83af10ae0044007800d0e7608344588a2507da11844bb88b5150a418c4358a21144e278c6988d1b066e0ccc0c983e505660aec13684b7045a2a0400880750f3a1f3444a87810cbe14c42b9871c88c30dd418b8857001a003c0088a25041a1cec45a8a8520c621ac51089e31a62118419b90ab0665418e41f8a710bf629640f4906288c30834525802113c634c477786eb066e118436a90a8a157064c006800f002228945298a4b00420aec1f2897f11de14fc37686d50da642a645e883f01a229c2853c0b502c91b7681b8a9111621b72852c857082204041ac50a1806200ac2cb86070a253ad63af86f88dbb29941ba8317182640dc54888570022003c0068a2507da3ad450a88b5150a20fc38d8011001e00344ed887d107a29f436e8fd0a11b262441989cb19ba090451085bf066e1b9443546dd94e20034008800f13b6167406b85fb0c8a41e46a989b1137623fc12086dd066d41d606b85fb14a600846a985bf032e14f44bec3e5119e25f2817c83d14f93ad61d28c1307da00b4015800d03d23fa4228814b0c16106c0954c1394ca40dc5488857005a00ac008800f001a29a418f8409205e28948508a1d1082285c75a837514b207a441e8a7d182629741d28fe9029617a430e80fb14da0d6439c8cb4982700340078011144a20f453e8eb514b22a4450e8841142e0dd485281e910fe102418f885714a6292c010873b041a4234831886b1442287c4f18cd31a62301419b835906ae16cc07d822f139641d43698a6d1826120478485410de1418e018802d00560044007800d0bd217b42fb814d146a28642cb90630a1542960068011001e428e41f8a2e9d6b0044007800d143a289475a8a90a11b0044007800d143a2a44835c8b5003d3ad61bd800f001a00444208a1708120c7c42b8031005620f441f8a7d14e217ec06b88b5150a3ad41ab896112d2334c6988a2b066e21ac38f87390e461b9450c8a810b7e165c28684c320d53ad6015802f045a3ad419b8d31144221ac38f873b21193ad61168a53149600ac008800f0042003401781ed041e083452e8313050e1c7c3b5875310d629b45098a2109021b444f18cd31a6216fc2e186e91dee3b8c75a50a1801a003c008902f213f20d4512509d8da2370284cc3a91fd140be534903714ca40bc530909910762a2284cd03711622a42817ca910022003c006902f212f22c450e502fa12e0f645488409063e215c008800f001a40bc30486150c3e29d45388a15020a035c804502fa12e2a44204831f10ae0044007800d205e4124008800f001a0e9c50183a9142a425c18f886f106e29f45528953180a) (ReplayFast.packedGroup 6 0x3c3a611c00d1de5307e0068f10983b00347434c09801a3a52049c00d01252ffe0068e8481230034048403f801a00fa04ac00d01290106006804095f300347304043801a010a556c00d15590ece00683b2959b00347064a91801a3882507c00d141d2a260068d2a950b00346714a81801a308a03ec00d00f929f60068c1c94e300345ff4a6d801a307a358cceb1452339450f83471442334c2cd85ed1b9e213c05780ab01520234045808f0c3a2b6406b8d690b7e1914239806f0d9601d4759867901fe17445388d9880db334c6ca859b0b7e19142408afd00da2be4037c0af0156367a036d0ad107a2c32035c5ad00de01b40358acd14d2023c045808d1d66168c35886791b9e17a442785cd015e02a43118ad901ae29b42e88daf0ba62b9407f8a710a1a11cc2df8cd3144221ac3a08add071e37aa538c0d709aa168c6e7884f152a027c528871f10d6354c51086470c96278c6698d310b7e116c53883d3112a20f43c58afd005e285c56e8c5b0eb22c02538ca95013e294419a833b0636285c7584a6d815e02a44df898b19a628a42df886b08e63632534c08f0116023475985a30cf2373c2f4884f094617444c58a2910d61ccc6c4405f86e2017a52ec5530935296615f82a694a7272c510886a949706842294a17890611ec604451b8f9a1c5a234cc97095e146c23445658baa15942e9403198b62a340184a03846a3c1c382409d8206174c0db813a80eb174c6b5813a80e3082c018c205181500be2cd85bf041a004423d8337067620bc18e906f0dd6230c15d88ea80570e3c20b8e1a80430034020803f062e0c645168dc713bd0046103831b066d003e21182da801b0034007801100ea00ac52e8a1d219a2a14010838f21dd0086007800d002201c481b8a9114ba28744208a1700564334542859721b229f40178a130e461b4404e88550b9a2964501837f1932289c50f8c41068e008401884a31cb61c0c36288990cde197c2e88a710b3a276a010c00f001a00440388a5d143a210450b90d914fa00bc509872314b20dfc64c8a2113c612dc1068f510a7e34c4669802b013a294c01086130c3a29c450a80d708f60cdc19d90f120de0aec473402f80e242a401590cd150a1d443e680710056433454285970f3a204a015c0710022003c00690a314da436453e8011001e003452e8a1d0e72027442784810b3601c452c807500560dbc4358a2119a616fc4208391217a285a015c011001e003452e8a1d21b229f439c809d109e12042cd807114b2210482b8a17152200ac50a838101ae21ac016ca470b7d00ae007800d002201c44208a1714ba28748668a8521b229f439c809d109e2964016802b03d2052c07d802f14060dfc6358a4a805f01d4015802f06260a0c1b184549497436453e8011001e003452e8a1d0e72027442784810b3601c44418a5914960084106837f1dde43cc62e90ff10d6209c41786d501a203645108a1f118e1b7c1a389d50a82438c32b4a5d906a01c236ec0d721fd01c6006800f0022289404e8a5921b229f403a8071152222c44598a89150a20e41c99053205e29c441d8a03142a166c50b837d01ae43fc50c80738c362982038c0750022003c0068073003e43345448393107601c2039d05900e901c603a8423013a17340398071001a0d9c873840108a23e640e28126813b0044007800d146a01d4008800f001a027400f90cd21ae2a2204eca5921b229f403a802b0022003c006802f1f2a28546d58a5d071e0c4c36e905521de0a0c50e871f0ea629b41258a8114261b446f8809d0d2e3f242018417084629a4548887f11622894420883f142e29c41c0886b0632035c51089cb13c6334c4b8859d1aca41e44ed878b1e053f260078011001a01d46d58a5d071e37c4015802f06260a0c12586dd143a3f2451288b1152241448584fc9801e004400680751b5629741c7831308aa07641b380fb00561b7450e8a8120aa1c7c7ca8a1514b2210441f8a1714e20e0443580d71f9137c603a842102460d9a6d5c011001a003c1308dab143a37c47f48a909be301d434c84231be243dc82888ac9fd30044006800f005601d47ca8a150706436453e873b14b222c44258a2510d6210441f8a21142e29c44f18cd31a62083406b8337067620bc41883190dd60aec83a4df180ea1a646f84dab80220034007802b00ea3e5450a8a590c1236ac1c9883b10ea285c1be904c9e771da443a4a5980ea0044007800d0bd2442452c8fe9146a0e4479d4fe98022003c0069099143a17b47f48a2ea133442452c85e92131442603a8011001e00348848a710bde17e42fd8a3514322a246d5801f21af20d451288b321ad4426884883915114426006800f002220fc51280750bea22c486b8a349fd301d4008800f001a20e450e85f514b20e447f450678fc6419a883c0471de242d427751058396049a881c8010d9544063a98cbca1ff1cf42408cd9182543f626785e6a1f3040c33f8efa80634364018802b21f143ee39384ad09023d9a728ce510e0543e6285850f0b2e1dc2874c04721d143de03a800f012e048c86250f587c2034c19d50ef8ed64152829c011001e0034829505780ea108c82b4fe98c2e3fa2871c5a321dd413686c8a7d001e0034008883b142e29b48178a15107229c424080d7209a27a44f58cdd0482170c2df8645106216742cd833713b6))) (q (q (ReplayFast.packedGroup 6 0x35761b98d5c9dab29fc76a4d5590aa355263ac85d18e93c9e42a8f269fe717bc87c4f818e6e3e02741c57d1d053a3e3a28e8e9d2721747494f578e4e3d5a788c7d91e213f3642a90e29f07213c7e64e1990fe3862794c7df0e393c761c79068821f06e40874a5985da3c7204fc573013d07ee0fd8a589be703147f94de58fca377e4548dcf90b221746e7842316d9284e03580150026005c5094dcf8fbe3e9c6e781d5114d373e2128da6991f323c6d34dbb818a44126d6c71d0af2229a6d4c4231b71369e0358013002e00545564d8996e620d45b84d799686093c5e948f580d623d2611c015184535a648d89ba9ac7080423986f89ab328846988dfe9aaf0c7c1ad4d1d88123a7268bc0cb066d33ae21683649993046c1c583689907011c68e8ddc9623035c1b98334961b100c1ac45cf8b9e36ba584d09113ed2c161b8820d1dde33446ff4b0183f6089257ec2a50f05138e66989e309c52bd6123836495e3006407b4aed874218640778e6e95cb278c698900495c31f3c56ec41d1151138e27185ba95b3007424f4a99862e0d6a54ac01d09992a362118d2694d30d6c68b8270914b006c0784129a042404c28840af8da21c12056c79111cd02ae146828b03f208a204fc46f099d023e1708bf2811b168c33e8d5a811712b4714406f803205f2035c129013e2bc40358b0d015e02ac046808b011e33ac2f486150c2e17fc3098b0915b22bd457688b1109e22dc5888b051ab202b44358a1f068e01bc3658eb30cf2168c4524129813e2bc432d8128914b36bc6ad8ae520be2c02056c0af015a320a04fc06b161a027c4528b11116233ac30f8b0892df194423e85ba914b027c0358b0d19d6187c58488a5116e2c12452ca691992027c675861f1612213c30e8aed0bd2229438f896f16021d1c3a98afd15ba12046dc8d9d19a62884435842306f22b924b7ca69013e33ac30e8aed199217a43e7896e94d301ac58680af0156191485886ca92df02b405788190f16166c6a5879b15f92366064814a813f16b40358b0d015a29a42e68ceb013e2c2431188b711622c1458888d916021d443ea8e2691b32b640358b0d013e2c244588b111ab222dc5828a69109e16b467585cd0c4617bc046808b011e236438f875d12de1dac4358afd15ba28846f989e319a6316c3748a8d040a11ec2418d79215a3654759864500dd23660358b0d013e2c244588b11116e2c142d68ceb14d2173431180ad0f9e389a04fcceb14d2166c56c85ef00d62c3405780ad01562a6430d86cb15da19e446c8b1111662c1404f881d0f1637945808d5b0f3626fc57e89e30da21c946b14a518f9a206a4eec91b0279236633c859b0bde42c446c8ae51b5e26fc6698d6910762b8204fc71f14d2215456c85ef152a027c528861b0eb61da43a78aed15fa2b7458090fb095a40944cc468b8dfa27743454d5582061a1c2e94be9871e386a574c5691e5129a657a8a6920b22c22534c06b161a33244588b108d6314bc31d406b8d622c4441a8b091bbe01aa358c835161201ac3c580af015636b4365867919d617a454a809f011a022c528808f00de3324759884f107e20f44208af115fa3d546aa8dcf10d61ac45108a1f15da278c66983470902359471086f11b3a3dc436a80d101b2083c7c140a98e9a2fa2036c37d203101ae6dd8d89011e02340458dad112a01ac58883fb1eaa0fb4574831910fe02b405788b5160a207438f88190f722c4442580af015636b4365867919d617a441f8af10f9a2c04368806d0d1e2bd42cd89cb21522884576886b0c3a36a456c406d9622212c05780ab1b5a1b2c675808d0116023c75986af0c16181c56c8aed1b523e8a035c85f015e02ac6d686cb0cf233ac2f480a9011a022c047806f199220fc41e88411d66213c2d18af115fa3d546d38d571b9e21ac5828a21143e1ac40358a69068e2bb42e98d5b00da03ec58080c90fbe052c865c71d0e2609ec3bb50bd86da09ec1b350b382f60f3a858c08d0116023c32486931d6542a62f88ec0a13b05ec3205099868e356a6f9c0af015a37ca02fc85b00bd41e61b88a78a0eb278c4df50598c1233aa664caf50d32332282bc31f1867272c4b08c329cb3396412c4f5d86363d7282ac15502a6030409550538dda20bc19b50518a22404c2894277882e09dc0cd8bfa84ef211403b8417070e0d0c1b283c9079607f40cc822504ee1132826c313102940de1ff8a708b9f217441885ce9aff287c602885d10560d6c083810506ae06f44138a271882346c38284ad05c6407c479820511be3c6a40fc827103e35fa819c36921960d9a817c2a50f0d0fbe1f783f100f930663bc82cd18322a42812cc5f068e3de42e885d70f8a20b42d285a720653de662f83471ef13ff62f98ec09fd715540d5807c9db716a476d4fe9833205fa7e4c7d70d2e15fa7d1c59d0bee294a7ccc5970c261b12788c7531e1f093438a4ef38f26360a758ccb11d2a3a1435690849d2b1fac743c42511513a1657280150026005c5164e6186262072710c5f72165383601480270de137c638a8713097a09540214deba1720c844614dab8dc2400a531c7b914c5285656c8015002e004c50a4d9f862e217484e4d99834e03c265fc8ab197e0db26b6c8811395357e2408d5e9aab35b46aa400d801a3ff26c6c00d1f4535ae0068fea9a5700348124ce3801a) (ReplayFast.packedGroup 6 0x2d628a7c2490511453630485dea2571204895514b907604a48a08b510d2e3d528a4c83b10a6215c5ab8b490e9e451e12b8714a28b10248a1c9cb147e228a899c83b106a2d7441c9133169d450641d81290d362d4289fc83b1bca44f60948b50a27720ec454913583aa109434e8f54a26719240948b530d1e2d42894c1d50e2a1c4c75dc57911e9377e41d883516ba20e45a786450c9218ec5a94c9b863e2d2a1dac3b507962d2a466c25303fd1b0e34f87e71ea904a62e6883b106a2d7441b8b5510721b0c4668b4d1936377c89c857d1eaa44cc5ab81290e422d7c3ee8b589bbf20ec41b8839106a2d7436188cd169a326c2e68ddf0afa3d5489981290fce2d7a094c06b0c3622cc5ac87670b2e29841d483a700a204a264dc06b0c361a7c0e48c9b16be22cc5ac90110ece165c53083a92251377e035883b119a2d3430d86c3106a2d7441c8b4f106e2d546ef8b570da244e434f8c9b226a2d7c25188b316b21d9c2cb8a611d76144289cc83b106a2d7489c8b5f0d3a22a42128f54a27301ac30d88b316b21d9c5308e2707520e9c18580511d2e3d5289ac61b0b361a7c64d8b5f165e22cc5ac8a6107260ea45a48b15046e17bc0828d709bbf01ac30d883b106a2d7441c883722721d542bc84bd0e2a21d46ef869f0392326c5af88b316b20ea4808859700a2336c8104ddf907620d45ae8f5511ea0b9c4548b5f1166389c5ac48cd8d8619e441c883b169e166c2e6883516ba20dc5aa84d50bd612044669135226e2d5c6ef9139094615e426685d108de26fc6698971195a16ec413882f0c8a22243248b530f121a54320828f1eaa055c1dd82a3169544e641d883516ba1c4c38e874f16b222cc5af869d0d3e23d44544ddf907621546ef8b5ea26f12042f5859b0da2356c65689bea26b17ac33c859b0f7244d45ab86d11d8144d62be91331eaa1a7c5af88b30f9a2d62899c7d90fd6448e5ac88b316bd326e34f81d503922d7c4598c9b16b12336361883b106e2d5439e87250e6a2cbc5ab8b591e2223342be8f5503aa072464dc3a719f9233641d883716aa1cd45ac872516ae1cf45978f110e3e20e45a784810bd619e42cd883516ba32f43898b49094615e442e85d11eaa26fc34a8cd316a619242dd46c380d620ec41a8b5d10722d3c41b8b5522462d7c4598b59225e2d34466901316ae1d3c38a8c9b0e7a2cbc82683a70626092443a881b0c3e1b0c0298457051a0b3c1144c9b907620dc5aa8839169e20d45ae912316be22cc5ac912f169a404c5ab88cd0e9e1c4c25184810bd621542cd85cd1936334c2dd86450c922d4c31d91318a5a14bc2664c9b933626fc27784e90baa01142c080fb10360c4c5978047162a187c1d48c9aa02712042f588550b361b442568725195a26fc4f78d5b11321c0a656c9e319a61ba444285ba919b20dc41d8b5510722d3c8978b4d090217ac42a87b9195a16043e68b570da212b439288cc995b215441d883516ba21dc656883716aa20e45a7912f169a12042f591330c3e21c458a913103c21b2c22a86450626367459789b7133e404c3e68b56a2671b340f091318fa61f447aa512f80d61d9c2cb861b14c21b141d483a722530144810851108d6336a656c83b05ee1f447aa842108362d245a5831f195a2d342cb9128995b1ee441c883b169e166c41b8b550f9a2d5c3688caca25b1204256912b8e4a04d2894c61b14c2449e22086cca24b166c2f58d4aa24720ec4559121914e0bdc21387e51ea9447e5a5831f169144765c18b7f16662e045738b611556017a88dcb7f041a2cca564cac916614466321863b033e05f288bc5df2222178288acb830f1a2dfa889c0c502f9444603588ab210e229a887c7250e422e52886c06b002635aa885c6d11801442608a80f702a944161258364a1f701ac1518a90a1f3074c74c50278866409a743c7e71d0d43be87788aaa1ef109c86b48cd919a1c0a878c3a908a1438e25f85dea1b320d486c90e321df229c17b84270fca435a873c3170b36041406b85ef06e640f44b0896719a633944c585bd0c8a01d2614cc292079438e41a869d03aa109486b50d9906a22a4455869d0d3e1f9c86bc06b002a005c0098a24a19b134c858c50f0a22152c24f4de5a162257265fcde5197e39b63558d20997f379465f8e6d084e109450950b180d6182434c85e1114e177c843c1d118a139b6736885b084e10947424e6d80d610d421988f5002a005c0098af91ad621c41b44de5997e373c5d8885b08462d9a65fce6d1bca32fc84350a9809e0a32848c04f05153a6617a8c229a93048c2f04cbf90b620e441b8835107622a44558e99175e2d9c5ce8bb716a232fc17a90911846074c1b3839707322ce46a48b1e984701ac61150918f1a1f3c5d94cbf80d63a6442d8b67115622a41b2836d0732074c65f87e700253a6645588a910b61f9c74c4d498e4e352274cc06b0d5a3a6400a80131d0a010401f836ca10f37945d888a911561ab43f38a129bcb22a442c8de510ba2db4455869f14260bd41c983649f0b22047c24deb904a37aa02fc78d00bd3fde2ce8ff69abb0c5c6ae4c7586e631d2834c06b033601f24cbc5a3132d3e162ce8f849bd720bc6f54c138e7a304a038c02700e1285e0138a16a03f00ec80f4ff786323fda766c0391d99416639690a89ef321647bc50138bde43ea802c319210d)) (q (ReplayFast.packedGroup 6 0xdc411b885b0e4e1b4410686ed13c227ac62f8c05026e0904057870706ae0d6c501826d06660cdc2b381bd0566064c4798d34a2d701ac336867100f937ae4158deaa2d345a45f18879178945a643b887d1785459e5ed887717b945965e0887d17c1458e3c3878105e20a9a8b0c06b002a004c00b89dea2bf0bbc153515d846e1cc43834f3b874e3cea8adc57308de14c28aac6610c79033e035852700fa19840b6863c817f23a445f80cf02b602fa646c7591919454e090836c8433086474551138396444a89cc4cb1f93163c7e4513585ee44861778782a14f07547d050918e8e1c5282cc5f70e7212042744fa1839a18f2781c173079d3b0e3b590908b5f16bc3764dc98a86153c3c04c9b86f62d2252fc2370472084223fc58308fe13a238dc1e90d99176e4a188e6837718bc31581bb214d11062ed844116be44842ed8441226a2d7a361c76b1039176e2208b5f115222ac2be86c2888304a45ad83b5909622c445a8b5d16b220fc41e8b4f16aa326c5ab86d10e46176c38d8bef06de1e7444a86450cbe2d4c2ce8dc903d2110458a85fb1932297c510889d1392272c7ed81570769372603585db0f3a22545668311107e2d3c0948b5b08a6100c52f85e90bee17b45a68b510b2e452c36682f722a9297e035883f169e176c64d8b570e362fbc1b7879d112a197c5a9859d159a0c44322883d16aa04a45ad87230da2212c56f8a5f193228845138a1f19a6272c6208c771b9216f4240847b016e2d342cb914b103a1ee43b580af11462cbc34186811d992fbe2ed8bef1fa201ac56686b5198f0c4422b471b90fa1c6c5a94bef8bb6331c44a8bef0cbe21f45a94cc780d62a2444681e70d96203c22b4bef80d6176c41e8b5502522d6c64d8b570e461b4441f8b4f10962b7c52f88950c8a197c5668b530622167422b9139089e07a435f86c108062c548a5881d0bf61ee462882f70bbe3d545a885590cfa41644518d8b169a2904257876b136a23f44f88901165e16f47f980af016e3b322edc06b107a2d540948b5b19362d5c39186d1107e2d3c4258adf14be2a8c1f68891111e2a145a585330b2a21fc2ed81e903c210f42248447162a207440c85fb0f722fbc3628cc716920d941168e99015e15dc4f785570c76278c66984730a062d4c37486ed093a167415c8459139616ec2df8325064e06546054cc7907e2d3c0948b5b0bf621fc41e8b550e461b44425837b063e102464c8a2112e2272c7818ec297df1ee443f812916b6212c33c857d1d320d945a4837b0812326466388a28bb701ac1f68b4b10fe2a142ca888f112220f45aa812916b6326c5ab8723107e2d3c42586cb0d9e19e42f48bef10321ee42be915306de10e464c8a27143e310463b8347015e228c2ed822d1f41454e22a913905ee3d525f7c06b150a165444886cf0bd21b2c1f68b4b111e20f45aa812916b62d5c39186d1107e2d3c1858313088a45545a8859b17de44cc7aa857d0aea07142ab85030ee92fbe5a48ea1063e2fba64dc7cd1935420e18f9082a2930754365513980d6078422b845511222a140ea8e569f430db48a44dc98c8a197c89c4c9b8f3a04a45ad884b107e2d3c64d8751169a17dc41e8b55090237248a5875300aa1c7c40c889506160fb421d8449088a1b2c367915319ba262c2ed915516a2188c2cd8fa10295455634b869b1ea9176e33c80fb0bb63bec5a8515382522d6c2fb8a2910d63a84899836504aa3a0c7aa514b80d622347eb8acc9b9301ac38f880b0b2a204454288950c8a197c3608b5308ae16741b785bb148f291c4354c9b8f3a0716035881510260c442ca8acd150a2252094c83b106e20e441a8b55169e2d7464d914b16b233d45af81c50f9a1d3c63d8715094608b40948b510c1244bc6e485e110ea2d3407d836f07520d841d38481162a2d2459788570e7a011c277899b133230141ad882f106232b208fc11f012144f60e880c69bbf1e2c2c088129b9320ec8a58b59038a1f347918b4d0e9e31ec2648a6b0e2a326c41c8b4f0bd217e42f08b15022a046457c82531ea9071641d913d00d620ec64d914b16b233d45af8b5710a620d45ae887710722d3c41b8b550c1244bc2f085df038a2d34251809f0f16283c6ef912b03ce1ee436686c90f12163c40781ab1b9232a48a951398b763b0e2ce8b52838b20ec5ab883716aa2d343928839169e120464d914b16b233d45af88530da220d45ae86090bc2177c251809f0f021ee489c87d10e063d544fa8119038a268458a86cd0bf23b0a8a5c83b106a2d740948b51116637945af514988122d228a0c409063e0d7a89fc86d0d8944ee2cc86c4993720ec41a8b5d1936452c89cc7e70fa6448a899c1d303aa0d9a64dc83b106a2d7441b8b5519361e345ac878b22aa1e0c8a582e522b220544378454993720ec41a8b5d22762d7c43b913f226620e45a7883716aa04a45a888b316b245048a5868f22720c2c5a98b4d22b237248a4841f16ae2d2436887252002106464d4dc9906e20ec5aa8839169e120441a8b5d08aa114c43783a707520f4c40d8b2f162a222c2c0873d0bf237228acc06b0d76079c5078818a2af092c693515583aa20ec3c087830aea454e1778f54a2931d3c894513f907644fc8a488a916bd452641d883516ba22cc5ac9149229544fe41d883516ba44fc5af885316ae44a43a791519166) (ReplayFast.packedGroup 6 0x2f7228ec82308e612342df8b9b1376011c4ee42439042083412189e30dda11cc7184243922a24f4138826d008e0bec5cd82431756035c09d81d908a9090e6fc86010ade2b520f5c84b109e2ee419e811b165a04844268bd7024603ec432886310c22b4c10d8b5f151e208c28e8bdd238a1c7438a8f230946132c26487471736443450d8bcf008e0b4c0f5820d0dba2eac67580cb1d1624f44cd827109de090c23b89349d17209441089e31a621bac199883f110e2f8a675c8251e711476425884f17720cf408d8b2d109a2f5c091886510c6086c5af8823116e2f8c41f8bab01ae20f45e790ff1736130c8e6433d909621345eb884f1772147412a8e110842107c00a84cb067a179a28ec84b0a3a21345eb884f1772286c26485e719d60db412b8d8c99d7213c4258bb90842107c34b8016999b0ba440c451d909621345eb884f177200640638ccd072214741b44ccd8032212c4268bd7109e2ee46669153039a107c67f91cf1d161c72666c84b0436213c5dc884d17ae2cb4432886316be208c67585e72376130c0ba817717362e245e28ccd1756035c80290ff17c620f45e74ceb84ae00646c6451d84ae0d9c0e68d8d2375086e426884b109e33ac5dc8bd70a3a086c26591cb0bba341210dcceb109621344278bb90a3a086c0e991bd0d2e44328decbd704ae473210dcd0519d614740ea821b11ea212c42786971771086e4258ceb0a3a086c745884d0e3a2f5a745c1d50afa0bdc1c4c013002e286a10dc51d109621346758bd7109e2ee412a821b237a0e242ee833da3a21c7210dc84b109a33ac5eb82550a3a213c5dc885f23a6086c26585dd06da0da40ea801505de0cf40ff421b84aa363c38e857d23a238440e9910d238a3a2c10d8776a3a7212c675884f177221345eb82550a3a130c38e91d11c22074c8e351d18afa075417b8014a39f04842f347eba39a0da228ec51d109621346758bd7109e2ee442087eaa397108447a8387083e44341b447eb97c622dc210841f17ba1fac2658fc9802a33fa3f5c5e706c6471438e451d909621346758bd7109e2ee43f58b2d104620841c48b470706472c2f380fb0246048442285df179e3a3442388410bd22eac5f191cd06c2095c12a910d143622dc5ee86071f922e6c28e80470902469c6568451122a076409f51cda38e1c728e5cd050996048c886825723930e1c1b251c78fc61f8488651c58fae1f6488651c3925e23aa675cceb086a34140e98ca2a38322dc5d951bf8faa22b21c4c3891c3533fe26484cb0026010a675cceb19fd28d600b8013002a28d28dec3891a1946ee12b8ce30bcd46e628e857f0a9611c285ac4ef216a13ca675cceb2372108c71a51b999d64434219895ca1a722dc5ea50bf87124412680cd01027936b638a8257191d33ae427884d17621fa485f4c1f858a0c523f5c38b183e46e48dd8ceb022e1fa43f58d6b21a6025412a8daca1a733ac08b91b90716307c8dd87eb1ad61fa4263871d06c622a23f5c25708660d923f4c7e90fd64432675cc1f23760e2c1b4825506ce10d447a8ceb1d06307c86991bb909a213c5d88c1f0716108c76451b9983e0e2c426884f02260da41b3843511ea46e45d886ab0bce15ec45351b9983e33ac1c5811306d20d9c21a88f50fd2093c0708019018e229c21a86a7108a060403b819d044a0d0a869c38b06d20d9c21a8c7911e9307e675838b109a212c4278bb917ae3b24664811b04ae093c12a90d30082038478980c700aa07340a58c1f03c60602869c84b109a2f5c4278bb90236132430585e299d70e2c426884b109e33ac8698bb899d70e2c2168ceb06ce3b2408b8bb104ae308c3f488a8819f1a5406751b7874a07a40a751b58e460dd443551b38b3621546e0507185ce0c527cbd0711f2d46c61c88d38a35f1d4c73051ad884e22a28d5c61d1992046c7648d6714e623d28d4c6490c5d469e1fc83f700f9469631e863b02e6149c03e51a3953a29628d0c3f31379467e426885116d9467608b81d6a33719c45074ebd8e2a3af438c519980a2142a150c2a10029465e3f588a8a32b0fac1f4807ca3270fd41f9807ca3230a940ff518f882e0d928c6c7d10fa6004a8c5c5970c0e178c288811500a146268c48b3d0e5e2f1a8c4c7230e762cfa81bcbcd0e762d12035c06b206d30660358c189fd701ac7f5400d80d600326c6c06b1b1935ae0358d6a9a5701ac6954ce380d6338a60fc06b183d30760358c1c981301ac6044bff80d62ffa00ac06b0029004e0358012802f01ac00b43b380d60eca566c06b15992a460358a90941f01ac5074ced80d633b2544c06b151133ee0358cfa950b01ac5424a8180d62a02028c06b00a1014e035805298a301ac628407d80d601f253ec06b14f929c60358a7094db01ac5365187a30e2f3441a8bcaa30f20f441b8bdea30b167c2d08bf6a3071c8c1078c5b05760cca8c0c7510fae130438b517f80d6308c0098017002a010c38b517d8da21c8c374466780d6199c331807c912717c44494243909a2144121517b859608a28bcc3951d913d2603580171e9145de42d8c5f180a4574417835aa2eb1b24366854d0b3145ce27d86cc87df01ac1f75171859e0b341a1516f80d629c43c143c180d60fd41f983c100fa2a04293863e9e9701ac00b8f4aa10f01ac1b48719210e1c528b6c19f2225051e0ea81469a6b))))) (q (q (q (ReplayFast.packedGroup 6 0x44d421b4ccd85ee33327d0c09b086d378e321819f039a05f2247c6f31f4220fc9078fa1214e123c91f9135247a47fc6f1848b1436289480792389bc73dd46f151efa3de2f7291fcfa1214e123c8ff86b1187218ec04980951eea20fc86b920f143622cc00f87672489483e20e848e9f43123c69d8de38f0e0f143204ab18ece1d543f6448f956220f45588fa1091e47fc24a90a7226a125c6f192411f42429c55891ff091e125424b86931bc744d431e863b17ce05f429680770332457c41f8783144a483c50d88b1143a1d6c6f1520f8c7614b43e785990d953e86558913523fe3e840ea8e83002e004c91f87610eba007c907883d21ad483e0ea8013116e3d227d0cab1226a47fc358923f0ec21d747d08be7107a483a5f3cbe70025483e9078a24a47f48c491f8498a41f437c50e4ab1a3fe2ac441f913523fe2ac4853920f1072490c31d852d0026435c1c4924591623d22921d13523fe2ac4853920f248320e491c520fa26a47fc55890a717fa004c2e28693223218f47ba817d09fe06643634fcf86323f3a900cbe1241e2f7a558cd3b240248145588e830c752ac669d8ab10c8148fe03d9162a47b004c2ba909c9b670dc46d9523b81e248245f052398d220e2400b8013212f425c86b52378be217b45c55235a4522eaa919c93517c62f7c45a8bdaa46315142368498a45f444c31f522d9f6a3672915cb8516b60c641dc5229973617ac5dc522797c6214c5ea5225a2362d2a90ec5ff2439488e5ba837516bd04d62568134a443004c57c521f82ae47da90ec5e10bbe443409084c50085486e35b8818a43303140935217844e0b4290ac013003d2ac600b80131562127a908c0f124222f82909c0f117a6214c5f04935926a483c5f051fd818647f2908c8551769236e46d89751065483e4598bd8a41b13fc2a584a0a407480c5ba885b17ad47fe8ff90a7226a005249ac8b11269482e0f3807ca41303c442b8b70853f0a7c0ff52079a8621fc5c3520585ee1e02901c85310ae2db28e9d1d3175548060ea81cd0c7d47fe296878123a218ea8fec19b02f947ee2ba90daa3f3384c5dc8bd71b0e2e6a8fbc31911b52c161ec8b04834305440a981a101ed47ae07891eb176947d65d2859b176547ce5bd859b16f147ae078885917a5384e8f58e13177147c65e68acf16162f545a28b7316ba34d618b8d34a3df2c3c5698b47179e2f5c5af805f16e947b65e884ad1729384e4298e12a3d7216470951e9a3d2217442d8bb0a3d32d9c42c8b6ca3cf0c5c1ab51e581e22dc442e8bb4a3c7152c24c4ff986de0dd41b48e849ddb3fe447f840f1dd947865fb8356a3bf01f42938bfea3bb07440e583d0a3b7072c062812aa283215c8a051d997aa19245de51d7895a166c27489a11311475603c807b0801474e2f6868f177147361b780f110d617ec1ce8b2ca38b10142038bf29a5f03c41c08d2ea37b1a6c34b8389802a0e228cfc54b0aa21b3a6bfc3071913107c22a485186261d4c145484b846e289c62080af0ace287c602882b1afe0d6c1ab82e3096606f464445cf937e25842e740f181e22144425514f8fa21f4c8864eb1842e453a649c5971925385619388fe909738544258b751d62467a8ddc21d0685462e45b8b72a19f0bb43c450ab8d3222b27e4c74d0e293ade0ae8eb6909f0bcc12c484d841a1baa078c0f11b52213465180f0909b03c4426884f17621aac356902714253c8e1c8836a9e2730d43764ecb8fba22a2457c7e7115d3a2e30090e29c630c1c141442d885a22aa6fcc11706d536663ea90aa9a1b13240214ceb81ea00fa432c5fb0bee2c6a431ce990e31147641e8be28437048c210836c83d7132c210841f1f9103d6264871c81e3212c4268bd7109e2ee410d81eb01e2218c07a80190242147419e80f900ee06840d38865062a114c210801319fe1a5c8e7486584ae107c8a940f581ea03dc08d8f130c1607a403c81a90bc21b3c34b859890c703c40f5886510c6212c4268bd7109e2ee410d8ceb01ea03dc789839103d23e540d3845706260152675c0c91046006400d81210a3a03e403c8077067a33ac2618751231533ae24c8b9b17562d7c5a3822321fe433c5e74861882e0f2a28ec1210a392096127838f0ea60d82078c84b109a2f5c4278bb901e2046c28ecf1307223e54686805481e3213c4258bb90bfe07ac4268bd704361474412824f071e33ac4308be906d200640e8841f01e200540d081a90d2e1b22675c01b099203c42ef871900f206840d486970ea61664367486186d2048450d482590962cb410d884f177221345eb81eb0a3a2e6c5a380470bfe0324432886310c22d7c41288211b3237e43a38bcf041a0cdc6758e8b12b203ec49e899b186a178c74786eb09461c3417d878b1d9613c26fcc5ff14d6324412b8255184636346a44d9990962f7445b883f17c5277654288948a3b130c6538df90246048434b910d1b3203c412b841f191a1c6438e80770342114c3a8907a86c3421c5f441eb909607ac5a3884b109a2f5c4278bb9049e0d840918be9083e443426582430e390d86425884d17ae0cf61c78d0c8487048c8e341eb90ca218c430821b10962d7c4268bd7109e2ee4130833d01f6046c0918121165a01440f5822d06c60d8412b82551846338c50d8243179e210c5d580d70a3a11c42bb883d0e262f8c3a38935916e) (q (ReplayFast.packedGroup 6 0x5491c42998eba1d7c680884525a24b747a4817922aa18f432185272482106c14c5155a5a24b747a481790c86027c70191549e93004c7a44d01908a3402974c6b11449340696e92d10eba1d7c90988b108822f545a28b9921ae0dfc0bc841b03c224e40eb8ba901f617dc6da8d01143e04641a38bb725cf166c44952e5802a005c0098a350be22862971c36d14594b8689a8e40a483197492052df8c161c6a96ed13521f54b5604f85e6a2ab43ec87e8179184f309c8aa900723bd43ee3e990faa1fb005c88690fca5a314b43e887809e47105c79152c188324b02760c5eb1d81492e479894b060514a629480169a0322c45d48bd5168a2e64595837f008e34bc06b8d0099070dc418b8237190548663058fb2a41b3f5c03e50c78b1e3f5a14cc311232a4b5422990c703c2401c1e4921905320afc925836c9bdb190c0bd8299052a010c2628d3b802e05e432146f38e8e48ca281c5df0c1637b2236cbd316862f2c6f38b5a878b11b42a892d10de6127c1e286611a76190c00d84a10a06483496e817d03861b3296ec46d0aa24b44379866100fa34ec926524ba496096a7eec6610d7e3f7403e52db81e22f4c42d8b70a5b31b0422952d7966e08dc5b252d586224654229844f03d20eb2969c6d111814b3e11392cea5a3196c23652cf8622465416852cda32a0f32959c2f105da1c72925c2ed25650f161e2846d0c6649ec9654665a422492c5f043c588da0f14332863507a21bcc14e866719b54b2e3488695002d4b263aa8054a58f07a459652c5974a2ecc5b78d5d164d4b0e1e482e5089d4b061858452a57f17ac2f78b1aa57b2e445d085f916454ae6458886b170e2d745e692551ab1123e5d3859b176911b6247846d213935d65b28d75163909ee13d82f8a56f2d3c1068b36a56b041454c52b385ce0b42957c59b1ab54a761068b42a1bb15bc2be8818a13b3d9486e927b002d123e1e28665256a20d484e8c390c764abc4558665078a123c1f48e4ca13b4ad441a83c51cd64ad484e875b0ece4a721aac9eb062e0dc41aa448f8a8a123c94d509d878a199495992b7213a4a6a95bc6f3256a20e469d52b58cca0f1495a92b725714aee3499232a57322547359232a56b0f1433292b5256f0f0c2a29194a56b393444a92b51872287451288b11382286a95ace4d256a42747b280930d2648e295ac63907954ace817863919650f0e1e18640a5631f7492952af8c7618f42a2817300f94ab61b88047020a29a2955c5790afa1c7214fc29f04a60052954cbd111662f5a92ad25516890a7e14f8014a54f1e0493d87ec87870f0c3c3529b8126025404890488ccb199441c929aa54b095c1b2529b8cca1bcc24e87550ece34ec66d929b1be94a8e3dd8708a5432cbc6e98b489beb49ec86e8df4a087410c94fc3d91a9948be91785e0a53b20e424e511da23a2d2a582c78d16094a6e1e28e6a8ccb1bcc332529999a6367294bc11722194a56347863aa527204422a529186ca05141b6525da4ba3f8c2fa8b8ca51f308c886836aa1332f5c5d58b9b246a2ee478c85bf213226c2946c9331de14a2e0f391130c794a26062803e9e333c645d552878d76114a84bc7d3231a425a77ec6950c7a3bf40e188050d95437629690dca50b0a5c18282d0a50700fc02082daa50314b4348863a9e6f1b5c79b523da47a2ed45d385ef165148f691e8b9d0bea2c727a7c3bb1e9e0ee2935c87b24d549fe140814a93e706744f94a4b834e292a108d1c30421495e18f8b709c03369c7448aac8ccb380433292571eca20fc69d527d820e407a92bce01107e495a060c0c1007d495e332849f1a7601e403d864102fa00648b14e019c02495c919527b8f020bc43c3527986ea0e0458b52579d061a4c5fe92570c7618f428184ff0a4e1b1c0e1819924a249cc03e50498026435c00a9049071149de5db8ba916ba347c595527586de1152939c7e724e30a5c3c1526f82ee02422e3c5c719b549a64598b6ea4170c1c22a4e01a416199441f849f1a7601e431d86411eca1e048c68e00a4173a0c9058f651eea140c931c1e12021482e93192690f02149c69d8f750b8a13fc905526d91622e22521ca43076d49ae1ec83baa4d31f4c8c687d1212f005484b8388a41740447eb920aa4cf0a843c1526585361e1a77ec16d02ee3bf403e51fd8c7647f432052638f9e0f144544efd9dfa0242930cbb717aa356c5cc511f9c0a447a128c36706ca00fc128910ca3fb073c8fe525f9bae228a92ecb1f0be22c6a92dc25706d949665c3840916e532d65c38bdf16e62edc595831f08123a4465a903ca4af3dd424d85510c7549561068b5c8ccb199466d525386162062928c01302f93a0e32d8cda891f1d6c3b3849a878b3a0c1e2848ea3ff0bbc17482d0878b11b43c3913517da0f1432181d523fd493e5b5837516a9493614e8786a4972eac5dc923d241d49265db8b5d16e631d4595448f891e171c24786f319b5491e89a829d0f061e1c29687eca48b07448864e838de63a0a6f1c01b0a5e378a921cb4716be353459652418cc201f291fcba90b362eda7e7c8b117122f5c5968b5f17362eac06b83811f9e34ba7d0c0991f4148f62fd85ed163d483e5238d9ca1cf2e9c5da8b7116b6439c59451ff8afa005a741c48f23fe18cc90281d50cb6336c00e8e83002d47fe24785c71a76336c00d8de2a01f) (ReplayFast.packedGroup 6 0x4d0e779882d12dd0cb619685bea6834c1c99f533d861e4cf299fc3130736469c22753078b2a4c1a99ec39b07ee113a6bec5c30b7603646be533b853a42cc10a8a1ca673490499bc6cb033218f277ed2d105a300543e99266853714bc2388d9b17fd05f603b807b0cb624e43588efd02fa46349388be6842b085414d82d0a66b0874187807700f60e6c8d3932b26624a141a18be701e5012602484f2a6670784360918d10314cc61d2932f83d2115a996c52f15394cae0f08a44a653149c817513d9a0244f400953278a5e4b4496e8d3aa64b06a41a1519d82e6190a48cc5970d1e181c8ce89190d9a1f4c0f08f48a64740bc726852723294c863e284b10e054c7e20c841b1e9124663e8858d097e2462333c66723494c766258b009e97004c7a5531b941e483298cd20710ee435c8ca93178fa60c2c20c915908a54c261e583c902e64c22983c79f078a4c1a98ac387097e12ec8e58ac104a14c4e38f91a7261a1ee440387d10fa6374c86b8b7303c23612988c2350f8e02ba987c5410dd14c362cb8c2726171e847eb4c2780fa079c6135309853a01f2983c79f0a4e19742ab5305807600e438353038f3a197c44a863b0a4e2a126f0c5270aad2c0638f84731bc20f1215fc2bf16014c0624187930dd14bee0f48c92a5ef0fb444a4d6186fe1e644fc89fd11de03647ae8d61066d4bd62cb86070d89494e4c7804aa39f196c7cc519d8b2e181c3478fd724821b1276cc7c51db1453e07d813ea18719e4729486590ca2c742fe8b8a9eb7472c1b34f458b2a01f279bcb770bee2de210dc83d043533e645d89ca93e3044c01f44fd8dae1c0a10dc21b24650d462f384fd0bc1022e2f884ad06a2022a45ccb4d06ea2d8a14ccb4f06ea2d9210dc299043621145f18b8910f61d745cd875f168e2f845eb8ad3151e2c3c909871f16be0c641ec837f1172210c5d585f710d628846698d31066a3bdc92180d121a23c644e5896f1e6d254638d8b2c91732d1c5af837f17120f6418c8b9b17ae2b4c5478b0f00aa2dd411b8843175617dc4358a21144e287c6698d31188230147748c63066a3bdc9218a990406032407d81e9029a182c5dc8f1923f2408c4b788ea8437211410d4689916249043478a2502e218f21dec8b1170d086e14c92070f361d743af805524261c7c1de8bd317be2d0c5cb8b5b170a0f6418c8689043622e45da84ad218633e44ab88fd13e225441be8b2903d23d1444c85d10b3614e27a2c36f095a022c38480fb04ca3d140a54cf996b62e1418c92d112e6290491583b702ae0a3c3c187b9100a1f4c4518f490cf210840f081d712721b3408b862291732d6c5c28319172e2d0c34790d111722ca44a9895b1086011c1be8f5b18fa33945d3922b01ae055c09e864301f64b5210dcb5b170a2f7c1ec8b430f364b44201889d1136086c5da90c319f20dbc1be8b2903d21154228830b062210047a4819d0d2a4672861c5eb0a7133e6256831907b22c1c5658a871ef226c44a98999066a210c5d38ef701a246cc7cb8f368437100c5ad831916862c1c5658a870f364b4434790d111722ca44ac895b008e0df44cf8c4119ca3ddc67c8709045a3d6c278858104360db47a4914f24a5425e37e89af25e93d6e2fc853899f3128c25584a70bbe179c7ac85e901f6430c45f4689a4262e145ad831917be0f645a18bd315962a1c90392d10c4a2dc411b840906e23a744b0896512c634c44b88c411482318c19a922b076e080c05a828f181e1e0c3dc90970e12228c0d784ad0956129c34488c713b12546256899d12ae26d418c83d9160e2b2c543833510862e9c77b85eb0b363e5c0688f37120122e68688b290abb353429cc843174d0ef614c92070f364b443ae875f0fde484c38f844111622a2c5678b0b17aa2e1c5a28b9906320dfc97f886b1442289c50f8d3112e2310460283471d8e4c0429c8bb7095a15743dc889b11321f143c192610bae3dc4147882d0b4e0ef438381b91d99157625683471ef23ddc460808b0e12227434386850dae08d40448f5b1d9914e61bf886b144234c47638b9917aa2c2c5678a8b0d1e43445958d6f0a721ee43e287c70f022544297809f035e179c8e792fa8a73011c2e6837f10d628a46728a1f18ee289c620899f16162b3c54586250a72228c67c81b7117212ac2ae84f0836f06fc0db4cf985a608d486b87090246128c67c453986fe21ac5138c411eee28846988d6f008e3b1c5148ce5133e102c2068951095613bc27887030a721b5c7b488eb1186249c06581db02812546023837f10d628a46728a271a361bf404488f3135e254449292f70606076c25382731976032c766530196e6496461852ff8bfa17c42fb8b2b176e2ea4347865b24314bf61ec8319076d4bee933803ea5f30dfc1c18b1485af08d416b41b7836e04fa97bc383008e21ac513899f25eb13bc27885390b094bce599837916c10a6614c9232a5e3465443042c387d20b0c1e442998f360a62977cb99095a2eda976c7db10310a6641e8298a5d744d40ea8f4885330a6491952398a5e11c43c0857b254d1fb681782a503fe14b43c182f50fd9455625d84708a4718f431d81730a4601f2680c17b1872401c920400da00e0032613d2410a09003600683ca8a0b1b2c28286c885334b4496e829907121a5496892dd071205e420d8c2685330a6496892dd0d2a))) (q (q (ReplayFast.packedGroup 6 0x28749998ac1252a18f46f992d4923305dc5e9821b1796484c0be8215172e2f7c8c68ba720262ed4983919512324a5431e809f033a3d3248cc17717a6086c5e5921302fa08545cb8bdf231a2e9c8098bb5260e46545c291a716b60c643ba831307a621dc3688acb150e1c7c32286612482283c15482c105960a6c0298b2901ae11844d889b7137631f447f8c35048216842cf8c5d066a081c1b78373119611541418b711292108447a8f4f02ae343a14dcc0f06260e948688454842b2f7c43b8bd30da2473c5d39307232a469c9868b8516b61ffc3e887d3063224647a48bb503c2166c2828c9311fe191459489b1201505f610d817717a608540be868f0d221a545da8f490616415c3ba8b97266212b40298b291fc61a543488f4906164cc4594868f176a19e414d8c1116b6115c229838f08064a165b88c751b963a4a82bc6950d223d2432d85970c263044367500f883e113a608c30b0fa645620bec21502ee086c8e787750626196c9838c110c7a403c0f38a0f02fa01f2807c31308ae114c365838f039a202c8074eaf93ce12da74dc96906b90a5614a83c8842b05dc5d38bdf10ee086c5e58bd30da2484c38f9307042a19e434786910d2a2ed47a491370b360c2c3e98b9722b21dac22b845323ba2d0c1b78403083e2e145b8831f1d5d23264b08356842b4c1c0bb8ba717be21dc10d8bcb17a61b4490988c90eea2e5c250831326621204809805316522ed42fc8c11170a085494a92810c7a027c0ab829b16b6035c74d81e71e9b444c2f34e9b86320f6422b845306de100c19a8f4d23ed0a6e18993072682291499588f503ce4d4403e4215862630445c2933116521c7c32286612482283c10a8de316b60f6406b83190b8626c44dd8c5f04820a6c19a8a1d06de4ccc22b4de3a4820c4c3308a0f042a4d0452293511bc64ccc0204c1198221ac48d287a1267530463309241141e4c9c99d48c9a60e4c343ff88070fa21f4c48c8f49176a07842cd845708a6324c1b78403263e10845948b8520ae2dc20bbc177107e05dc458821b24262f545e68e9b0eea232494286950d22435c3478bb70cf22e6497f83130cb61c7c98387d3234e45645ae8c1116564ae630b83a50d9e11544059134982312b46978c11143e11546bf8c05080631d45b95285919246340bb4fb38c2e3eca8c6d307127246548d3819d0802283c0be48c99162484c0bb821b179a3a6c5cc92ff0eea0c4c5ea871f26622cac46486790d1e1a4434a8bb721ae12b46088457089e0bdc8ac4c1186de0e3c4358b73143e0d1c74948c99162086c9098177179a3a6c3ba88b106264cc45958bcd1d362e6497f8bd50da2196c5858acf15161c7c9a68bb7095a46349038b87108e2d741c08d2f063228845138a1f1396310460283470b4a1c0c9908d3d113622641168c110bae2dcc07d88c8a31b0c4c61c92cf23493a6e5ea86d10cb62c2c5678a8b0e3e1dac8e785970c262d1433c868f0d9e2edc0f48b2b070617d44358a21143e278c8128b0109464a120bbce9b078605da2d7c20d06fe0ccc773895912a6288461a88ff0b5e21aa1e1c79d25a2463444a86411eca0f0c93d83ff24a14a1635c81e9233132d638f8453089e1ae40f4836f00a221ac98e850a82ef05dc34888b10d2a435c1858ba90d1e2edc2cd85ed04362f345ea86d10cf23a6c909930726321f4c8ac91dd170e32d43ba8b99095a370418c8441234e291265ac30b23ba22c438f876b20222d1430e8b2b196a0e0c20f845307a6469c95c41779d3605dc31d918d8f3a149c4ee4fdd8b362d92344c7b507fa22520bbc1771162086c74d93070d624ba403e877503ce4ce4364880b100a1a240ce863c8d130c4c99886230f021a240678efc82ef22c47ee92071d3605da5f3c58123ad05de03d8b8704362f345ea86d11752484c38f87a125d21dd45cc933525fe12045ae831902ee0b045f381e10d9620143c14be797321ac43d0807717aa3bf4512918d250218f47eb84cf222616042f391d7176d05de3d083110da24cc49678b2b1a5e0e0431e8a2102ee3b9c5f3820125094ba6282930d03c21f443e990d69fbb3a6c8d288b11fba0c4c74d8c3907d24b3e03b8a0f042a4ba27eec8b104362f5474d92130e3e1dd45a285970a0a1b140f481e703c217a459583831932289c6209307184e01ec5a28bcd0da2283c14e8efd26264b3a74dc65f1fba18cc45886610d221a5492090d7141e1f4c74d51dda32a10642294fdd8cbe086c7ee877523ba22c49098bd5179a2e645d492070da212045cc92ff06262e1c5ea864526a62d7418c89d316560e940f484551bc643445db859b2459434630590d11f42133c2ef53538cc2283c18992410cba4cfc8d38a451bc608549998a249fbb197c7ee4ee793c634c477389ca9fbb47744589213175219742cb876b0c8a22c438f930d0fa21f4c86b81e119261b3459585e90c0e32d45db84210b363f746a991a70881477645891dc93a734bc06b89d314414d461cd821d0505477610d91dd0eea197c983866124820c4c8ca8a0f053a085499390b31449477632f8597260e1984920931b053a1f443e990d702f2106c0f091dd03ad01264708048a69f0e3c941caf515824a0a3ccc6ed0a7e1e629a6c65b0d1e17fc9a5d295013e177a9a4c0a701422bcc25684f0a68f105c984d19526114d162b3855f20b1) (ReplayFast.packedGroup 6 0x1eec32f884116b60f1441f888f0f5229c43d58951174e4a046138b850d2a21fc18c8f49060e3bd2448c8b517a2275c3688b2710822d641c083c5107e1ea43d58951174a309c5c180d70bf61a3c43f831923ea42321e2c65f078a22444ee44698cbe181c2344a6d8da216f44d889b711fe30d418e898f8da2263a4a8ca710cd629b44a8498f98b6285c37448e591ca263a234c68f08d135864188ddc996b2d2c1c08b18990b0a748594c6b861a113a5f3c0fb02a5286e43f8eac93af0e94027865f03d2187465085051f121a4434a90551afe44324a8c1731cce3c0a448c5911bc1199e00192328ccb2a743334245848a38c232bc06913ae195a2d8c3751ae516be30385de88d31b1427d85de85371e2c923419d8cba1644362417d9c762e920bbcbb311662eda001c21b24261c7c0bb8be1179e05f433c819d00061dac41f884123a62d7c3478b9b175612045eb86d11772426495789bf1316278c5148c5d065e21aa001c19d110605f410d8177179e2f5c3688be115a62a3c58787ef24261c7c5a3883f10822eac8e9800316bd06760bb819d0ed62e6c5f1817d0cf2086c5e78be117ae484c38f868f0d221a545dc83890be244dc5d5829b1a862e242d7886b06de211c5af922308d24b1c6bf45af8d221a541c4876b17362f5c3478bb9095a17c433c8a21143e34c41a38d5b0bae20c407d88471e3a2d7c91183d908d20cd459680c90c2e46da14dc19d02ee05f4348869507120c243b58b9b17c21a3c5dc85f10cf2086c5e78bd70da2484c38f8419053621ac1b78455089e07a41f38b2d07022d7a14dc41917362f5c5dc84ad144e287c6208f7923f21ee41168e4a833b05dc5f1817d04362f849098775168e06746a18b89179e2f5c38f868f0d221a542cb8bb907120c2c2d785b10536184c32d86cf03d22cb42fa886b1442278c25b884716bd0a6e5dc8bd715a62a3c58786251756474c78c829b10d516c61c18379165a2dd40f4841f24e90a6e3688a21144e287c51489e31a22272c62083471eae4c048be8327053611ec44583dd006106760bb8b4704361dd40be8bcf17c22f5c909871f0d1e1a4434a859717720e2418585af033a184c32d884720222d7c0f4837f096e2cb461a85f5190906765a38bcf17ae1c7c8e9819d16be0dfc63584b68b5f0c2c3c587d3103106768e98bab0d221a541c48419179e2f5c368871f07ce4b0c65a91cd070e128c5138c411b61000e106837f10d628844f18d31096e1bb43c5848308f6000c5c48ec71ac1000e1f6800282fb4c0c0ce817702fa2e245f18d4304362f3c5f092130cb6473c5cd884716be11a47d98b2c88d30c641ec865b17ae1b445698a8f161e1c7c1c085fd10d628844f18d3113962c0477991831fda35bc631833511ce081c06488bd0b9616942ff8bb8833b06740bb8bab02fa2e245f18d4304362f3c5eb86d117c2484c38f862508d21dac5cd85f7090216bc5af83190b6248645dc8be71ca516c65c48b5f07b22eac5cd85f71f9d16be0bb8bab04362f3c3128be302fa350c5c4819d08d21dac5cd8be10bee2f5c36892130e3e16bc61a8a2710d616c498391a68b630e6c189817717c24cac998844f165a0dec5ba841f25020e222d7cbab179e1dac5cd8d650f164c1c99a91a700fa079c522446997562f3c5eb86d117c22b4c5478b0f24261c7c3ba8b470a0a165c0f486c511222cb4303838317723c644358a21144e287c51489e319a6272c620834726023d5c192829b0cca41cc23d80d51232239a14dc6d113960c9419389e32602194c47389a30b6211a445e419d82ee2eac0be8b8917c6350c10d8bcf17ae1b445f092130e3e19140ce8b5f07b20c642d78b470ed62e6c2fb848113a62cb44a883130ed649040f4933105820b3c14d495197562ee478c922c92333b8c70a88bc833b05f432e9241234e0c440ce876b2662014c6f1419da4820c4432e91a70c8a05dc5d5817d17122f8c6a1821b179e2f5c3688be124261c7c3ba8b470b2e22440ce81e903c21afc5968051070621ac5108a2713c6334c6208b010a16128c6d88703070e4c543dc8bb9103241cc0649170833b2eac3668d8508ae181c5ba91cd1e32420a0bec17702fa05dc0ce924082fb30e40be86b1232a286c3cf9328833b0fa43d0829d264e06741e748918bd217ec4a845b188f616c44e58327064a22f20cec63702f6499450d417d98721ac450d82a51c9a0f3c0e68173141e3bf20bbc17702fa22441e1417782fa05dc0ce891907853bd633c868f03ce2ed4229859b0806450a48cca810c66223418890dd1231303e0ea8ef4923349ec9758ef51e9106760be865f112a202c0ce8a88887b0c648a1427b9e0605cc10ac2ef0795067632f933682fb086c0bb8bcb17a61c7c5ef817d042a19e43478bb5087a1dd45cb9137095a2e9c32d8b970d2a1a447a4830b0d1e2ed433c93070fa630448d38b5b12322ca47f18c0f141e0674320877d1e9a09ec22a4f4d8806107c9424c0f8cb60f1490d85cb034e1e0c16091de9233304432d830b257110f621e8bd2888f0c6447f443d8ed62d0c2cb86950d223d2418583d3260e1f4c6089195234e4c6c40c8b8516b619843c58319202229e430e837d1651085610d921302ee2f2c0be82150eea0c4c5cb8bdf17a64c1c8c68ba720262ed448c81e903ce0784223843d141e01f477e82c1181e)) (q (ReplayFast.packedGroup 6 0x232612892031886447c282806d0ee6186c0ce8c2705521c7c0948b011a86410c7cf8bdd23ea2d045e48b6f0da20dc411b840914362322128c50500da1dcc30d8393156216bc8718c9f097604840918d6b083e0942558c50500da1dcc621913f0c8a04a430d819d184e0aa438f8e1315622c0289fc3930c3606746138077227e1b2431e858b2132444c20f836696032e1c5458acf16162f6c5e68ba9168a2f8c5db925526760c64368859b240e286c41988ff13de28fc12089e126224c847988f811d72239c451868711e52ac67098505025201b41c98d4320860f6418c8f9f23ea2f2436888fb186a2c045584f9f86324c4c36888b30f1a2d1c78c8f9f096d2ac670987730c3606746138ba523ea2d045e486d1106624041208a371a9a222c593878b03d248e4366858b15614d5e6a1931326ab1b44459878d17562e6c78c84811ffd4d4e5d98ba5179244945ca534d95162c2c5ed8bcd17322edc99d8134a6830bcc12f533b97b61eec5f1533995162c2c5ed8bcd17522e645f18bb70f7604d2868d0d116554cde2aa87b6a66b2e945a08bc916de2c9c5ac9333841a035c630532b8f1a41e2994cbab177226e45964ab195620c1489a845495631dcc5588ab920921e0c0f082c108ad4c7617b8436a42b005490a531b8a861662351c8ab114e1a8c73682f721f90d4630683512222177a967c481173504d62cd8859090217ac969813513de1e443c792cea6332f24989c8b3179d3f3e8f48b83176647d45ca91ed164e2dbc43d8e0f1f9e26fa8e9d1e9210a474c00b80150026278400f8a191b9a28ba987cbb317ba2e948098b94a53f149c32e863aa087111c5c44a6596822dbc7e78a649d3722ac4538425084e1f94733c0131ccd111e4598b8280db141441c844717aa14143b38c4322da2e045ab83d9063214143ad8bc70ece2e4c5d184810ed22cfc5d8806d264e2c92223c505107214143ad8cf5088e2f3c3688be31a862e243b38b9b0ed22d1c38f8bab22da384c78c883b26322d7a223c505107214143ad8447179a1b443b38b99170e33d490388530ed21c7c5d4916d176e166c41d8b5d24aa0c649894c4390761412223c505107233d490385050ece45b43b4875b088e2e445d08b7f167a2ebc2cd8c4310764c3c5aa8b230632410a621c7670eb62e445d784ad0ed22cf44298b6b2526102411b8e9b1645111e282876722da111c5bd8b7920262dda223c6d110a61da43b3871f188620ec987930d166a2e2c2238b4d1636254c18c929ea61b1b4498d8d7590a612b4809930714de2bbc5598b37169e2c741be8aa512b2254c620902511324b4a621c6d110a61da43b3871f25264c3498e86d110a612b48098b3716ca4b5c58e831f22ba0ddc6218d74a64f4c3c9494e9b9c1e04141bb8e9b138d40fe18f903ea63f262c4c4531d96722e745b38b1f090217e46a752ad966e2d9496b8b4f256e4ab458e52938ece1da402a83a903d2187c0a986cd20aa0744949531b96722e7458f8b5106320f641be8a3aa6330c64106931391fe278462e530f87261d9c3b4805503d2187c0a981550d92044c33080f6a61b2c6c59a8b8b171a2d8c082859b063e08dc80e9140a60f17ac2f98b1c9f633ec459c4d4f808e10241bb8d4ea59f334c9678d9ca607006c09252d59ae208b41b252cfa59e16fa8b6c609193e177c04f916c8a0b000c96a8cf50a0a20f43b752ff914e22ac3f29264858b0b141658452a5ab000c69092d525fb499473552eb863e1b442cd88fb10663ffc620848308f61c0c3828e4f096208ec62380bf17e54b5600192d51a424ba686f8e6aa1ef17b45d250df884a109c87b80150026005c86f52d599ea000a523c5ed148e41ca967c1950cad4b1e2ca865d1ca54ae62ca91a6a52b2e0c45b8b86a1a7434c5e8528586e22d6a8b6c63b22da190a93ac10506ee0d6a754cf2f1d5135ce06c8d72a013041c0689008a4cb10942138f489df347ac77c8bb48a0b197c28288a70fca1f9c84c863ca4a314f4987522d96aa1b445ab521b8af615dc23880949cef1f9473b5219a482033c31d51f98a5a2a728e9c2f7084e45845098017002a28d40098e8510f628bc508831f0b36473e36888fea39b14b455450bda51e045c85e518d838e07440a95031802600548188a109f9f47d47e78b6ea1ef109487b5171861a11328a1cb8717522edc5b9859b063e23fa868cba9176e402c5ae50b388623404048509d8c7a1b2c84cc1c303324942841c87b25f919962968664a0f30c7c1ec9078a0af283c9684fcf863e272a7c4c4251d953d361bf8aa49e072ea42f68bb69d5b2bfc9a48aea9ccf005400b8a109c7738ec5c84e4b8e0e0d3c47f4e3b978e2e849578bae888f2e2c5c68b4d0b36111a718cb8116f62ddc8f98d5a9c2b2e8c5ce92d31715347e21988a88d471a8c0e881cd0c860d4496a49d783ce1b2a333c3a508a910be2178c09012511a6297909c878b1a8c453421b822a00fa001c71f2426086c00187710ede199c4488b0f151e2f5c5f08bcf0da2275c4208b2d08d22d7c1c08bb90bea21ac51089e319a620fc5d58d1f2016120c1e24de387a60fb419a831917110f16441871f0c4a0f143c58a710dd6061410786569bc31e3c4738011066e3b8c37385be9ae7034450b48918006086c4488bc9116a2f2a448c6670436000c3b78771242622445e98bd90da2) (ReplayFast.packedGroup 6 0x140a8aec4192585450e2f6920ea093005c824512b90b646d2891c23722ed30661528c18a1d31cc48745031802e40c2888c855264143be42c92d29ba7216c6e950a990b24b9a847c72726211b762fc86dc9b6b17dc6da48c190b22302697c5fd1a5d40fe1c591aaa07321e48d4447f8e6a11fa7f5c85b22b9224e07888929aa703c46a945b181e216c27f4c5eb255d10be3f3842e9f9f0c349a847b58f6a3f5a7dcc31924d53d7643d91f69aff0e3c6bf4c998e463262796c60b1f713afe42b8ebe99c70dfc7ae425784ae338a435c0f110d53a6e34988a69d07217c92e4e6b8d3246f270ac897240d070e0e18fe89bbf0b3c7f54db3863223fc43f92ff17c1023e64b8b0715962a1c1008207041a083c5a188e911ce0c4c45e8da3095e2ca438387030baa040c0474da3874a42a26c0c403115535de3cd92d09ad74ca45af4917906a20dc48b4cfb8b4e3602655c8b3174930a606b837318512fc65ba8bf11659309e30f83ab10e907ee93d81fa922f01b448b8bd517522f343688c27229a18242518ce1107621d4595812907260e9c06b8b73168a4954630c72718c1309e48b8bcd17522f545c3806d0c4a2edc8778be3240e309c5cc8725269a28ec18c8128984f2f8c9038bb710b22f343688b87225e186c5ed88750e420dbc1c9839f074e450c5ae8b01168a254c7634ab190762d7251dc5eb0b3621643688dde922f01b448b8a3b229a18242518cab19c220ec43a812907260e9c8b692a9184e35ac5a08727156132ae30485e12222453251dc91700da28ec5e38bc9175e21646138b910e5632ac651912a99572ebc5c88bc90e5621645bf8b6b063e3a6c9ab4c27979232ac9894a3b922e01b451d8b8116f244548218b7b114e32ac3dc930e947728ec48b8c272551338630f83a910e92fc618f83d906e6406251dc87b122e01b451d839310ea186c651910f1c2636ca51dc6d1122e01b48f48a3b221e2fc443a839f0752447c7e793571cd6229c21291270ae2474a5f8d10f23d21b4443d861f1f9e22cc3c6903f1cd6229c21287b923a615dc31d86451076447c81c8e151b460f645f88ce0947747a4368887b122e01b430d887506de0e7c1d3911f195628ec89188331ad609045528b409957186c43a83a9074e01447358cfb210a109484791270a1e162c00b8e82947747d44598f18922f01b490f836f19560e4c897839f074e0ea48b6911f23d2245c5bf8b6b175e2d545918b91020a0f646bb4917a23e245c0798b7b23e62d2c5998b1916ee4afc36e491797624afc97540f38da203cc5c68b5114762ce2079c6d110f632bc8f4859b257e23fc4e58f2d13c2254c4cc89bf13de4ab4980891715923ab47c78c9701e6471459a8f6916994bae5d88b57167e2c949758b928fbb1f748b052ad8b361b444e5896113de40f40798b6299572e8c5d08393225e0e7c1d383a916ca447c5c58cab10b64ab48b68b9ca43f01b443a85e90c36182430f8053243e2de45bf8b1923e62ddc41d812918aa1b74599521f80da21d430f861b00a618242f48cf51c2620ec0948c55243e2e8c5e38b2517622e4c59f92eb8b361b761be86dca43f0f6418c887b0bd2475c53d8abf15f62e846738b2317222f3c59e84ad0e620df46a689b912a6191463e90250c7a227490f51d787b20c6443d85e9195635d479691d717724c3467051d78da2166c47f89cb12a627bc6a680f3166935d66558b8b173a35d45d54c5586260a2c14681f922f608a422b82cd18a940fe78c8b9b17722cb45ba84ad207d3cb63688b1b163e166c6efcf2d01e5066e6f9863c81e7166c36888fb186a120439292d323ae1ba43dc8dde8187030c0cd80f283f707ec3c3513f8da21c9c999512d8da212046cb454d8aaa153440e4a3b87b228ea88ec731167940e65ab8b4f16aa2d448928b4c8a0b4d4c5e8406d8a0a20d40364d979f6a16ea621cb5f17362d1c78c9038826b12046fe406d80da04d4613ce6b114e0bdc3f2842714252996068904480db01b409a92a917a904d6282883702691a8e1b8837d162d0d4688680130341094679688c0826b04d441c8504826b1414128813506a21a8a09acc4326320944036813521de3a6c282876d223a47a488f871f14ca1e346cb88ab114e100c3dc878d0da21db48f4871f10f644b42cd8fff120223fc4e5861b033a00a44b98a3713c227bc613838d260a0aa495083d923ee12dc4458adb1662194c975815f142d44b65a88b3920f22d9a6cbcb79169e2cdc83c8b6494cb1b445c1887b1b2e299209ac25100da1c7c312912d15162c2c5ed8bcd17522e645db8d97026944b61288e9b263247a41288c4300da1c7c45387b9227e1e3499a8b7b16f244b45bb53358e3e01b46218251114e1ee489f878d1156109498c91e9223e21ec8e985770c76191470a8da316a22e341ec8bf197e237326d1c87b0da2166c89289011b462d3270ac87b169e38541ec89ef1a22222a98ccca304a14c3e5bb923990b244b289fc6d117062ecc8fa8b9516b221ec42c92d306323cb2128c50504a21db4036871f0c4a45b470993392257350c82193191b6704a418c9355261d23260bb88b302fa2e548f6912a84a3310c03685050e3e1dcc30d8251223e23248a684a309f61b340f48129156235ac5e68b4517c62dcc92c933b0da236ca6b5d04311662f3c5a3932b16e92ac65e486d12669)))) (q (q (ReplayFast.packedGroup 6 0x2e045eb887f0632262466e8329255236cc4bc8b251726406c2408837178d385641a8bd481e701b434986910d2a19e40798b89106a2de48b091f316f60ca470a8e3b16ee12b42f591b3223e0e4c20f836706ca03ec12592d50e622cca71dcb87065225e422340f3906a03ca580c61b202103ce18c806d0d26384c34886950cf20ca46ba80f3176e2f8c2cd887f131223fc4e5898b13c228fc7f48b990c3625e45ed933b114649641c9883710ea461c38f876d217e2c024bccdb30ece3bf2079c3290d2a1a4434986791aea0c64709862510f603cc847859b1312262c7f489791ea62e524bcc87b0632423c2cd88fb188220cc4ba88ff12a627844c4898b07b2186c71d871f0ec21db44bc93051f3e2c0c5ee8b41179244441068f5726021bb419c8f3111ce3ae42db89811f760ee271dcce11c7621d2847cbb911662eca7a9c8b3173538ee19483a707264b144598f5281e721ec1948d750632384c6d980f30e3e1d6c3b48767211e38ec5d7508f90f60f6418c8329211e2ee49868b8ca11f166c84788ff16362cd44a98d4c81e721ec18c8e131dfa03cc71d8837175d38ee2cd92bf1312262c41b8e3a81e7014c18c8e1306521b6c62a91d710ea0dbc1c980f29ea73c6468c92429dfb186c2cb8f3b1ce701448284db399c207a41d4861f0ff21da402a905502aa054c089910d01ee0c2c20f8a4a9aeb2ea43728e73175622cc5d2830b1b663bf436d8bab11662e940298e771ae93bf667081e90752187c3b4845500aa107c82a4e778ed231561d38c551e7536ce18587671ac71f4c7134c57906e2f3a606c7670b2e315a50ec013002e005441b8a1094333a1c8b047f98752188453047a5a0162cb2395cb2d1b5e2dd2372c013002e1b9237fc013002e005450c46e5802a28ba0b8c835170d057e797898e811f16942578dc080db01b448b91eb17a62e1418c808f0da22f2c41e8bdf07b2057c9198ca316e21b940b886ff0f4a3ebc31d46ffa46639dc97e46e5976a2e9c2cd8b29247a2c44082837312a630141a3850195321bfc2ea41718cc2490469592731cee42247a4415f8da22f2c41e8bdf0db21b5c4138bb5174e166c5c28acb160e2a1c3cd8cf517c205c44a9895b19ba140497d8b970bd61fe44b7815702be18f2280cc7d07b22ed4594900b0c8a18f40ab8dbb0ff238647ae8b9716e2100c2cb83670d96112c40e417197961e6c5c2883d17be0f6418c8bb5174e166c5658b07150e140497d8b97258e12b42f586e50e561ac431e849902ae1be41008f310672034446187f9136225bc47582a900fa48640b88efd14391fe663e83471eba22747f4472b8bd62f2c3cd8d770fde189441e8bdf07b20c642cd8acb160e2a1c322924111160aa418888150fa63d246b38b710e5626c44b7815e8e5731f41a38e190baa02e446189fb1ea601943cb46e58bd6166c51b8a31136a23f463e896f1fd2057c37245019652035c6a6833506722d0c1b7820106261be4146881d0a02014a0afc645248216f479782a91819023e48b808f179620f448b808f17962ed45d38bd323d601b45ef815f24662f645c283190b3621ec4e589bf11f6310447f895314620f645658b070c4a225c6518b7116222ca40f487f90d9217a430e8b971fd21cac89b47f98c8a490444587f10ff209446e98b9716860d7e186821f1b45057e48b8ba723d62e1418c8bb50b3621ec4e589bf106625d447f895313620f640478bcb17a601b43cd8cf517c2057c1af8b2925f62e5c7f486e5913a18f40ab8f5c86bf035c80d8d630671057e67a8be10f3635dc5d38b850632166c4e589bf11f6310447f89b1160e2a1c322924120160c44594881525f61ee43e98b971e9212b42f58f27035e1c2c6ce8f2f1ace11d45fb8b70811f245c5c28bb5174e166c5e991eb160e2a1c03686250db6023c441865f1b6627844d8813917b22f9485f863b253e2a147d78895165229c480d900b030a120c32b41398cbe0f0a047c6db06322ed45d3859b17a62b2c8f58b07150e2f7c43d83d911fe20cc47d89cb13c228c44b48975188226fc0478bd924022f943c69301217e1ba44458ca30ca616d45b888e9131e325c8e2810706be08ec7ae815f17e5023e5d38bb50b36272c4df88fb188223fc4898953136228ec5cb92fb0b2e2ca491e80d71a9a406c805833506722d0c24186450ca60dbc10086e5011e0c4c36580ff051a07640228138a28718740ef86c89ea724844a38f531e9d44f64918f52a26f272c4df84ad0baa06fc47d8c41192e094438382e10d1543be06c85bca17f1e441078c5a9f3f21ec7cf484b8e4e212a76cc7271db100c63938030a0471b64811408b8e5a022a4e9c5f713a50e8685f83a09ff344347fc508f8e4a44da614c317185140e607891429e3f1c948774db590a6423a658c0f11b690fc62ce903884ef0fc413b43c58fbe0f146dc8cb1114e1ab478f50258fbe229c349869d1152075478fc8f50e3a369c1778789226a15248ad4eed90b20d64084810723c137863c88de09a4b216c776402f9a4a00ba425c85b109502fe78f80be9c1b216481240319c1a00c2873d1e521cd408e42e9022a11b03c4846425190b20942804c85d2011022e42e808aa17b05ec89e4fa381e23e8a1d0c3a121793e5e2f58f969ff3308c7fc4bef90822fba523c0f1148d45de9498ce0a2db029492545038992) (q (ReplayFast.packedGroup 6 0x24485e81c701f2187c36647a7906a00345368aa10f4e106c95647a798d6340443780410f4e14bc00b87e315511c4638888169abb106c635c57b11ea314438a40418082010c38c4c19802e25e600a91e08a53026c04c85290c75245e5d58b9b16be2d1c59686dd179d21be680920f20ce005c00a80430fd9218e60487e300291fb64318e008d6319a48c98a810cd629c414e8dc28af71c6474c871285371f84647419d8aee15cc38941778e2a15ec38c40f3a4621e1a006c00d0d2640d448b400d90be04a400680f30d1e245a006c1770d1e18248a685e1001a0674871910d08321ac20cec68f0bc200349a5809f0cba49048ca8ded0792105c20c91a921fa07a42b686cc801b05e40e8800c82ef20ec09488350c4a067414d86790d221a540bb861b12f23b2c90f9049255e39cc437915d07a6465432e86cf03d243420bbc837107604a441a8177083241247338a350712284c74286ff21ae1b946d9859b257e21dc268c4ad1b3d05de41b883b025220d40bb8c551b6643ec94941779d96443c90f92192092491c0bb8c192126357214dc19d075e20dc41d883509a2186c71b912f0d62106c20c90490b16449c36286cd10ea191492081e9053513460ce8e13107631ac02a84d122ee3e7c55087a10d624b7420d8d7a8d6329b498444d1906e20d426887ed08361ac2635c837107620d462a8c6b08361fb626887ec98d70e9c006817314da4654635807c833b105c1c98d3906ca3abc0ce86910d2a4a3a0cec393082e441472e81e90c3a0674914d19508a13abe17682e707a211540f48dba9cbb0e4c20b8837107600348828e5d19c207a430f932724520552677ceaf19dd46962f58dfca20b00346dd836699df44346774c278ed2309a757c397220929b603d865d23490a6e38f829b243e454418b8a6d1d5e0dcc60c91ee9ce7186c71b8ce11ce54abe2c886bb232a492c13d807ca1a349ac0bb8d5d18322caa536cecb1c263abc8f78c1910ee423c95488b30bde26e406b859b16062b1c5e483e114d93abe5ea8bcd168a3abc8684c018da2279c60050af8b3642ba956c695241d35ee6bd86e4a23b163c348881b0622110c92086ca9af7285451a86ff14263d547428f4b020a17bc06b8373008e0c5c11b8d7a995f32bc88e8b90a53730ac1d95177a2ee1a5470a4c558ed231546138052a23b44745e3527d976e2ea45e68b9916ba2d1493e8b2aa52728547a58e67146a1bfc3728f5524fb166c36e5273859a08a2291d2410a4549ae5d58bb916ea2d7c6ae8b2ca4d31e6c96e525d97122e0c4598b86a4970c148ee524799c20ea40f4861f20aa48a63b9828108a938561d481e91c29486e0f381ac9a570a746958786a4332f5c5dc8f1924522e6c5ee8bcf1ab641d46e64cef872e33bc47a83669fbb07a430f86c891930ea40f4861f029d14167ee8b6689a31894765910f0c8a1974920919509a2106c20c90491d96491c8e6878b0f721414459921889a349046428e4d09a11ac661c86b125360a943128ecb221e384c9918a910f161ee490c92a9116623245e44b11862e2c4260cc8b3164d1fb661c863b25024694268801518324b8416587ec954349048d244d1a53614bc358865d09422aa4550921b09a148665eb8bb9173648e45e7510f97aa2f348879218a43f3bf45ba5219a69a2f52907cd3b02f2340465980909a77025c04c8d3aa40f0834773515196be45445ae51f781ae0ce28f4ca7b157e2bec60a51e1808600fc2f351d796ba2dcc18b8b5d16e62cac8e9c3731bb944de08d8399226e3b22184c309238b092c14551b597aa2f3436891b4842b08541e751bd824644328dac72518b946a62ef85e1013e46a28d5c92d0425453e8a785e6a20b10a488251a99be6190a8cec2cb04551ede16787b6a26f23d41b450b3807e01041b44dc3a1664932627c59b1b851ede3db9337189d42ce31b83cc9b8f308c8868dc71d0913f642c84af09f9239646f88e70046082413a4485809a23942424c21807600dc01c8d708d5310c4354442f885e05ec61046a982f232cc04b86a9216634ee2978d3a885f1f9c151842f0a5e1e227ddcd7306653e7e296919d20ad3d4e22b82e908a13bf69348b729deb042493e4ecb82fa2eaa73bca0f1031385630f90549aeb21ec43f8be29ac70a3414482e704bd224648180da88671e2c40a40bf88663b2a036c06d01e62e9c5e98b850d2a1a443498f4917c2224405f86d1179620f495d846d86161e6c3e98814817f1a4c5f0887f11220c645da859b17a62b2c8f58b07150e19e41948a1b11fe20cc4df89ef147e27847f48b971ac620f45e58d7517b22f943dd8e0b149a42fc88888a3045a12bc7ac840308122dc4693836d08da2d0c07d84831eee02fa6bac69317c21a543488f490616165c713881d0f722a244478ef49ac71a4c5f086950d223d2433c92bb0b36286c4df8fe9172e0c2c6b140f380da03cc6ba8b810da220dc5bf4d758d261a4434a8679106a35d45ea83d92552284c5d88ba30cf20ca46d9830b164a35745b68393083e304422a4d75906a20bc19486d11aea38547a98e77106e1b4477e4e77865236cc41b805306522f345d78b9116460f647f489bf1a62353473b8b3c9ea70ca44bc88371dfb2f3471dc8b3179138de1d38e369c2b1b4462b4c95992a3fa2079c06d0d261a4434a80f31c2a2e8c5d8859b1c26) (ReplayFast.packedGroup 6 0x50e13f84568223109c22840c18c3a0302077c3a5009e486414540c18182013c65040c1908203041a08119022a0444077876d000618740a1817f02360e94027824509720c1c17982831f9e085c03e803f091214948aa44b9a21a10dc25f83e7079e0a74152807d007e12242c34245884a39b48864143874a03ac0f18e6e81830d0408c81150c3a0e9402780c1048a12ec28581430a8611c20a1c61d074a050c73781e32375050e1d280eb028645c2122c03f042e091488684bf0a1615bc87140c183d203021d0cfcf00f903061a080ef0eda04643b5861d074a013c73780eb22e212240608217048a443471a923286830e941a08117097203ac0a183a10b161644886841f22e10e8630e80ef068221043b6876b24661c6c211869d074112e630e83a509710d06423861d074a013c1a081e920a9000e1a68002868303bc30e83a5009e07740e98e6f01d60d0427d871a868307448b88341018212242c8850a868307448b881d30eca00741a0450f8b3a166c5d643418b22142c66d86c681df044430e804f01de026408c81dd108a2bb41a0801d21990d06077861d074a0774737804f0222045c1a08d6281df18741d280ef097307a473740ef822218741d2804f01de03840758143184a0304758850f097212ec886812b060e4712612c01d042e21146128015259612fc8584eb1818212248d3807d061a4b4a088c61d074a013c3ac92d50222443426092cf0a2203842b88cbd118a04aa088c759074a013c758861d022207440ee80911cde12f407585110a1e152c8b8d1a722e201f296ac24d060e0a2a969d2d1051611341b1825ea5a3026c04b8307051623d422652cf874a013c73785110a1e078c2a591bba34e46ec03e52cb807e04ac10b824705114b1600d812aa233154c8b150b783a210da68bc381063a345a837c5710afa1b3274dc0b70326302a690c59d178933ae08a8cea9833178408c8c1886030e9c43a42b1906a2f8a11fc1ed05aa0ac411f90b70601285e50b85be8ccf100c0f486668d2741bc19a442f97564b3c5e743c1a2ee2e9a1a6c42f069a0f0434992fe87831a4c6908693078233d434986a92112485255ac7a1156a20521e0c69307821fbc86f88aa92a322dc86b43c18d263a6c32f92c511560f044a8801322324a7c3bc89dc92a3197c85343c192a20f0444a5215802e4852633d10d1846319a963cb1916222d2a962c6931d360bdc45552c383ba199a84cd09917654afe510912aa55f11bc26652ad93161752947c7470e2541b608c906c9833004c60c4fbb99a634c47dd85baa2ff1efc8bf524783fa096290ccda303f2097a8fccb6706ea2d428d4cb6f06ea2d6287dc8eb11ce230c87d810705bd3aae7558166a2ff08ec0574fc9849e3f22870c03b006e438455b50fb91e622f408385649f972b445ec90fb17912b465688fcb168537b639f8bd917921ce45ca473f8e7e37b45cb5177972e12045e5473f8e661cfa502ca050f95319e7aa8c671e953ca66118f28a29f00dc488510f8eae34ea77ac59b1442287c4e583470db23db477a8f82a20b113c22a9195234e0b3c0d184009e1f3c3c5c98739178d426642e8b6e94b721744b188fd06ae296c7b64d9f8eb2367a661c723050e0a34116836f0e0a330c64c4bfd95be3c2c56d442f885e196c349861312722ff431d85270d9244147439098a20b107498450fd809e414287dc73b168113de47a8c6b09ee1c72868cbcd1a822f5264dd27919362c5285ec21f050931a61d28c68a13b2884435509397b62d641ec8b829cbb39745c0504988de396a457c0510a1910be21787cf1d3510be2178693253e196c5fe8599213a1aa621288ae8ccb0dc45b8442fa09220e421786650d523d22824c69319ea20fc32d8bfd25d134fe5cc8bb71a7e2f32047c6d7011d3ed63c587849f3f08b469e44dd894613748a74e69861a39a210ec30f043a0a327bac05502953c3e391872d17213abe49984f29cbb2d5c1ec8bd48e7f1cfc5c84ded8e6a2f2a6e1cbdb0e662f326d9c7390e762cd26d3c24d1f91367e12687168d4f36ec1b646658d4e1f943324d7b9eea1e226aecd5d095a20b47074d5d895a216411b8377020a2c247f54c758e9e31d269dc7e31e1d0d86127839706c134063f1878898eb1f548bf48638fbe369a1a6d02500190a7e14f8695069918e66948014869b00341a6874f053e1edc31c801518e918e63ec830b199e282435d91dc869b0a7c34a834c89431544250434d853e003441d88350d1e1a441a687570e921d5431c8055184644349498f231c290d363488c6b0af6218c348834c990b3c6448b47b78af215f43894639a0ce1f8c15187890c721edc10a434d98ea1f8c1518789069a14bc0214c758d2a4b2c00980408f4f0bac173871485e30bb41788714853f00343d3829e98732ee45af8b7518ea2cb2556cbc9164e2d0436e8b949543132c8a64a6d99c2186c2888e3700a11e965d587a517711e9e29687e123f2490431d429f801a1e9c14f486f862e3ed23d3c7cd15421c3614e87a10f050a7e006870d10de1d543d38aa110da45d40e38015053e0b34833486f801a1c346ae87a7a41e218a386c00d0f4e1d543a48757106a29b4550883b0b3201dc4378c3901ee2ab43f1870d238e45344649292987330e464280131bbe419a556caad0a5e2aa2437caa100ee20ec04b8d3b255a))) (q (q (ReplayFast.packedGroup 6 0xd347598017002a004c440887913be289420e83ed115242048d0877b159a2252280c6f707120cfc37a8f5503423d248868c23001e3a141ba8351002a004c00b801f0e5221ac5108021069a3acc2d180f10a02272c43c903a8a0306847a4837506a21ca44358a1f068e30145138c410b4603c400b80150026273c01e89850066308c36b87170dfe1d9414483a5142a04142804717990e1ca42d180f11ab612b4449867f0f7d1bd600a8013002e007c0d08f491082254219fc6f707120d3475985a3221a308c0078e8503423d241a88017002a004c01e83130dea1dac3a9875f0dfe284c50884ad0e2e3d541cd8283067e28541bd8e0f1b6e326219fc39b03d24cc419f814a8e2f1bd43a98a13002e0054009875f14221b440d08f490ed61bfc256871f06261bdc1c4834d1d66168c8868c23001e3a14078835100420dd44358a21143e272c1a3888110f2383c4ef8a25142a0fb499846f586261bdc1c4834d1d66168c8868c23001e3a140d08f49002a005c0098043007a0a2c143839b074a3d5450a81050dea1bfc4508a130faa1c5a37ac5970a1a207437a92729143224c6db8d2e8def06847a480f106a2005c00a8013007a308c37b86ff1aba284c80a872d095a0c4c818828b06de0e6c1c783a510d63d547428a15144e287c0828c41180a0d1c2d88e291142175a818c6f70dfe06847a48d5d14261cb480a8351002e005400980031d6602344c58a2910d622c41b78ff917de28926aec1a11e92005400b80130086308c38c875320d51bde00a80170026010c01e8c23202a0c4c2cb876b050e1444286881d0c261bdc6ae5015802e0054009801f1b03068445a8f489ae706844588f489abb154c24f451b8ea6146a3f6c017002a004c01e8c2305160a1c1b7839b071e0e941008f551d0a285418b8ddc8343005c00a80130342007c3f68d8107111fb641d8f55106e005c00a80130042357451a834d1d66168c80a8a1310b2068400f8351139e00cc50886d10e421fb44c488ff19ba278441c90d9145e40c41c690ad1ae63ffa3f6c34d0fda3aca3fbc93d13de09b43fb80aea13f262c2e95015a02a218c1c45015802a005c00981a1003e3606459909e9abb18246454cf388460daa63acd8106b928767078317263d1fb643c90d88c0721147aa41a1a02a3a141a88015002e004c021803d03420d3463a8eb31426216c301883b1eaa0c5c3f68a35107220d451790d70b3a192443c8cf30dfe44b450e4cf39072183491047ed802a005c0098043007a1fb427f86fe8fdb17340d0883b1eaa40547428c751426216c6118017002a004c01e87ed1e96357467946039846005c00a8013007a1fb47a590151d0a068463a8a13046e0d3475983510e3e1d9c3ad86ff14221b443018a35095a168c6b8810519e7385450a4603834231d45098017002a004c3ad8a110da21d9c37f90151d0a216c1a68eb306a220d430190d7145e21e42ce86490902365c010883b1ea906866118017002a004c01e87ed034204a23f6c76919e5068641c90a30342287400a801700264054194803d0db6385494941a1a1461bfc00a8017002620e451787ed053e3acc2ce8f4b065200f4886883714221b7450a83a90c220682851c015002e004c021803d09fd357611b8371062e04146ae8dcb15311fb680a8e850712005c009801513be10247a5837110ae010c41b88351422435c1068c6312a6301474e823714261d3c3f65015802e005400983932165180e3018af889ff186c80a435189fe20e427f85e9002a005c009803d145e428c51a85ef142a4b9441d8350a5cb0054009801709fe28bc8518a350bde0ea450a5221906e42c280ac7672029428e2f48c8b802e005491041e581da07940a644918b22124227fc0150026005c27f801f1e9217a445b8a2515f228d42f690a289ff3d242f48015002e004c27f8a2f0bda322a27fd2eb1e9217a400a80170026010c01e84ff25fa2be497252fd8b2e142a27fc5e9002a005c00984ff142a17d4645caf9146913fe27f85e9002a005c009803d221a17240f4814c89ff17a464592e509fe39ea645c015002e004c021910d19154bae7a48015002e004c021910d25d61bfc97285f70bfa28bc6458a14a5d717a400a80170026010c01e9014a5d30e7c43a4eeb80ee0a748b74c4781f6178260bc607182d1efe0838c470e121c1c3df8eea8a97152c2a886caa5cf046408a8639007d4b862ee81d30af54b4e306915389861d5410cc5df0f6e15ec0e985e2808302a4264824f0e9a05dc7e491530082384410c91bca59f2bdc1a68b0ea5972dd41a68b689e333c641a68e2ca4331f3440a4e2d9c5a143c5ce4ac5958a2eb28e2d0ad0b7e45c65cc8481179938b62878e2c999f1e9c66741338d3604ca8aacd69028143361258a8c815b1e3c0564fcf8f1a0ac2758c74f19c138d65ba8bd7240608dc54c4d638eaa1d845eb8bcf041a0e32255c4a709562fd2097c31713c227ac602813704822a64138812f066d3096768836906ce1a6c34b88f495db0dd418b87391f451c4682787968b0f3b6c47b44b98eae0d821a0cbab1e3216fa13fc28b05120c341144245997a02a42108c50842f013c1d292d5062621446d18c2303ba085c1658456842f013c0608313074a21446d18249042e077403e92c308ae07440d3814a842f01e403d85930452124c1d987110a19) (ReplayFast.packedGroup 6 0x2b4c54787fb0fc21f8c00981af03c228b425187190eb22e6c21785f710d6288450f89e319a634c46028347145e03ec0e881d3153245d451a8b2d074a182c22888dd17723c641a083d30a66129406c83332176083c87d4a358bee0c5c06b8b111c4211840cb8de0945f28bc73585e6945f2f845d58b9b0bee21ac513899f1442334c0f08bb9068240e480d80c90c8a2cb41d2814b008a0a0427984550b0207547294a2d979e1ccc5d580f108fe32345dc8f190bda21ac50f83470baa03ec0828b2d144b1874634447f979e1ccc5d58b0f15a62a3c23f47fb979e1ccc5d58b0f15a62a3c38e871509461d6423fcb9b085e17dc4358a21144e278c669899f08fe13a43fd8f0109c61ba4710820f032a29922b9c83f049e0e3c19e8e1b083e10848438013238e1d64955871d099615cc2b68781111a394a007cbe116be21ac1c09223165a093c412923303d235fc19e811b177228946b3800f238e390c38e4a2586de1ea4538867511ba10847fc91c725561c742b686ca942b1d4c6484a13908248ca508cbab168e2cb45af891706fa35824efc0d70bf208341b883171bba334460949db8752184443a49cf9e322ee43d28c2d0e5526165d58649178925e65d3864917811f663ec87d70025254636586c90b2e188a4a2cd8d0bcd247633e8bc291bb2a1422848a19a1e14b4350863b033e1f844aa8a9d20ae29c499b489f8fae374457085752556468c629486389823a021a5c34b10d5119e43c8973139a28dc1dc83b70c56222c0fb84670a6e0abc75b484b963e2ce45c68b9d0dba2eba40fcbcd0e6e2d123f6c2bd06291efe00e807b22311c5e2fa88dc8dff0e2c764401f8c3a013c00f46f7820a40f46e58fcc80833f24020824f015231440e883688deb00dc01c8a99154d1ae61d28cfc8c07251445f81631e9d14068448e871a46004a1c4c59d0cfa3b02021cb95164e38745a0401589022c6a009c3510712005400b8013008600847948a1286a306847a488b5242a00845098015002e004c02187cd1c010cfe19b833303260aec4be4033808e425a010c02107120cfc7a581a11e921cbc0788351002e00540098603144a21047aa837f10d6289c50f8c41180a00cc413882b0a023a146e9889f186114060098015002e00841c4803310fa276c3018a250dea277c37d8501268d00ce00a80170026180c51286f513be06847a4833f1e961cbc1a888411eaa0dfc4358a1f180a03c48868c230d7200cc11b91e68d7306847a4833f1e961cbc1a88013002e00543018a2510823d541bf886b144203c48868c2308061bdc35c4033806628b237bc31725c51bd60d08f49067e3d2c39783510026005c00a8603144a21047aa837f10d62884010838901e221fc18c86b9907e20f45178a110da2481a301c0211ae60e2216bc79b0f0500f60788379046e3472019c41706d9008619f8f4b03423d243978351221a005c00a8013069a3acc019886b144200842d1859d146a340c5174033867e3d2c0d08f49221a005c00a8c230026180a010c017002a004c0d08f49007a284436880f1069a3acc16b90d710f2272c0108f5513c60cfc7a58f571a22334c3978351139e26140198847145e192485693010b7611ec35c82050dce3a6c44546b9869a3acc1a88017002a004c01e8a1103423d2445b921513c60cfc7a5872f0da24c0466990ad1eae27244e7898500661bac3c587cf0f021e0c28a853107e201ec0c482a711d637ac6e342d793c6005c00a8013007a284436881a11e920d34759833f1e961cbc0788351139e2614019883f108228bc7aa837f004221ac1068ee7144e3d4462e8881188211ec4ef8dc71096207a045ca1f180a03c411b8379144e31043978705105e0d6c1ab81bd0dae1c247bb83471a36022c0828107203e22f47c682d6807b06847a4833f1e96004c6118015002e443430188430079180e1b7837919e628b201ec1a11e9220f486b88b7242a0cfc7a5872f06a221ac5108603002a005c0098a2f069a3acc1a88cd3215a03244e4864910f2167419f8f4b03423d24397803d221a354c50a81e90f361f3c0a687810c3a182c28a85310a86151c861862a8a03149c3d48669078637d219fc017002a004c0078a350a02005c19f800f146a004c4bc433f801e28d419f86ff03423d2437b8a130e5a1bd490a831306a2005c00a8013007a308c35c8e670ebe0a2c1b7886b144234c43f68a2f0bfe2be235cc00f146a1a3c75988970dee284c37a9215067e1bfc13081a11e920d4400b801500261c5c30585ff0d72285451784810b3a00b47aa8c67148a371448e4717801e322c51a402d9a5e035c01646f78dea485400a80170026010c611851a8deb003c51a8017002a004c6c085019cd6478219fc1a11e92005400b8013008600f488686070bca39ac835801f8b2e1dac288400f83423d240788351002e005400989cf007a2614019910d18461bdc1c4834d001e3acc74285a3067e007c37a8f5500420dd43df88a110d628845138a1f1a62272c6208c05068e218c50986d70db2140438b82010dfe254450a81051c8a345c2ea82df0cfe407a4a8c61d1941140637b83890f7e005c00a8013067e1bd47aa8021069a3acc2d181a11e9203c48868c23001e3a141ba8351003e22844358a21139614043688a10914306847a48015002e004c0218c230e3e1ca438c8a128f7f)) (q (ReplayFast.packedGroup 6 0xb9c40a4ebd8c1a1d542618f6b0afa356a748d17500f2069489d49c1884e004a175c7b51d7a270474887b506de108c5198b41116e2d141fd82eb089d27063da89c11d7b2d1c4588ebc93831ed41b789c1168222dc75e49c183d23ca456489c1084e004c2c787db0d963b0440c8ddf08ad3b0621d8ec0938307a47948ac913813ca61858ecf884a1152760c1e908a21094626c427189a004a75ec84116890b0e2aa8ddf05853a6e2268e81057a0f22740d07106c9331e6638acc8f6b2cbc1c08b1303d23a841b78e67168e22c445a8b451682322474080130b1e3a6c6638acd0f6a1b2a663c3fd198d1ed62c7857d0f6a2b343ce8eb3912a10ec86e4e9b86de3a8459783811626399c5a388b5168207a464488b1168a3a04009858f11ba19cc3d991fb0d953a060f4842111ba19cc2ca91330d9532261858c889cfb0cbc2df4e6783d2392621182eb08a9328e5648ca285d7108c651908911521a7417580129c870dfc106886b1442278c69890031bfe31745bb4e2983d2187436741f58db2272c0fa8706802b005458e4df9820a0ddc6d78dcb1d7d0396072809089eb13d48f14ac98d3a2b22622c45108ae0ba418a4ac98d3e004a48fc57903a6004a43bd2ad13111ffe1ca8df88ef7007475e4779801e2f5a314c7d10fa6004a067c0cf1ec918061b8877888f322fc23c88e8873f1e6c507879d0f161ee43e9877b0fa21f343ff880310021f3c00981cd038e38a421092030c522f345ea839f16ba2dcc5ea8bcd038e07540e8840308ae0dbc3bc8b450c020e9c5ef460188062f345ea8b7316ba0dbc3bc8b45074a2cac18b872310ee16c4924835701fa08b43008c35144e21ac2f491268c031c8c5678b0b030a316c4c7820117520a1c02986010bc121de5ea8bcd0e4625844b2896913c63104515917d21a234bc435847309462e642f485088ef30c5c25b891f18610e7e3688b7317c60f3c5c38a45168a1c9c6e98c4108ae0e7c4b2803d17bd18a63e787cd141e1e843cd87d30fa2004c71484212406071c0ea880110061ee43c584030c522f3c5eb8b750da2115c1b7877917120c7c43b8a45168e1c9c622487797120dbc5ba8bd7179e2d7c83c8b47074a2cb44eb912722d649042f48bab200a2f123bcc7d30ef61f4400981cd1c520f3a314c7cf0f9a1e7450787a10f361de43e987d1002638a421092031c8621dc0e381d5039a200c3dc878b0806106c22b836f1cce447c73e8e49146e28c44ab896318ee31f445188b11d021b44480864315920e9c5ad862917812b265648c31165e2cec314c6291eb93a061b78b6b179630c41d38b3c9c9321dc3c58e811c922d52740c36f10ee20043c588b11d020e9c5ad83d911163a1632289d69d031ee43c58e850e4e3a02742c8770f162cbc724c3d91c913a063688e8125420f6453c4e8193de27dc698896918622b2273ec36f16fe2d845a588b1170a0e9c1d4911b16662c6439384b7046e04ba733c803038e115c1b7841b10ee07544008403148a0e7c4588b4316e2275c11b916b24822e9c5e08bcb1a6e16745c28e5d863e407474e4e43838e07544018bc70836115c5c08e431cba0e7c4588bd29cbb21dc3c58e5d1c93222c32291029c870dbc51b895711622f4c1cf83a716ae2a9459f4e29838e0754710cddf2205386e3c185770f0d383e3f08e7c9c0707540094dbd871e34e2214c4291b79380642d917e82bf278c669815e9beb1ab40094deb8fca004a161c3cb0586067c03e40e781ce02426f0c31723a5371e2f78fc31df5371615283ce9b031b5c7674021884e10940104d73897a122e245850885f32c9c2fa8bb284a7004c12982a10fc60be26b0c69b2181357626482189ab7178c97085de99fb3a0c5da8b290be62e5a679cb270bf62e92092d23d19e617a42f185df03a61a3c34b8cfd002640a40924cfd90ca35743ac923d0bd233cc2f181210bbe074c6ad8cfd0032358495991c70f0535860098259255535762f48cf3043248f26adc7511a1d351e3a58d0e99fb48f42f48cf30bc6177c0e9886519fa0144687874b1a8e154c7244d478036074c24f88410a1615bc8e38f929a1f1edc2bd4cfd803248f42f48cf30bc6177c0e991c70e3a09346c64cf3a47a130c432c86516522e9c2fc8b96944b3434265801307ce106c0ba83ca8a9315248ad8a24991742b43248d4698cf074c82a4c3f88360f22616c7e118471f8c0094c07a2be0bbc57cc41b0025299603e830d266128d6596837b16e928be0ea8e02945b07848a4845081271d4c1898284812302440494095924a076a049c0950126004a512c7790e2523668b586ce88ff1e7c2ca8812801f003c91987cd0ea61c5400792330f9a1d4c8268a0f0f420c4c504881b0b1e0934009847f0e251fee603886a8ae7465420d845288ff11fc6298a59232a106c61f447f819e456a007c00f04f31f343a9879d2099003e5f080f117ba284c41f883d0ae62d7c5d58bcf16ea488c39987fb045a0934124827908fe2a644b48a2b001e17b45dc8d8d1ef511fe124824d01f60d6c59681051772363460b435b83d2289213cc22d062e2f3c3998bab01e22c3c5698a8f173610bc23f85f7094621ac5108a1f13c6334c6988c05146a0d5c1ad8b2d080603ec1d281e9128a11541a0827911b11fee5f08a1316be15cc5ba831717ba20f45e78733244620fc5d580f1161e) (ReplayFast.packedGroup 6 0x338438f8b7f0e9e1fe46138b8116ee489436884812349457e5998825170545763a6824517d1455618e80d1066d20a6414882d10623b9a8a4cb87106a2e1445a90fb9712348e8448d23143111e679086eb0dd2081c23c50bf8c0e08620b4c169018d40263058ed09deb45542de4e4b90ba43ea67bc02519ed353e2f68ef499871c946a74c43a46a310a3fbc85b1c951c463688cc2800b001438847218e421fda097c377025d00b62fd802c811f21640474f8d862e4022700c31f1f19180642d86009863216c618417b8e4242fa0b7c7211c0102460b7809082d305a4048417582ea0242090c1210121037e06f809081c7038c04840e181c2024207bc17b012102c605880908037006c07b417f803605fa0c1c01b0305006600c817e824f0064093412b803204aa89dd09f2465448e8db8054a13f409c65150718cfe04247c15023977e2f0c4598bc49f53475c5d441a3834606646e24f9b80862c9a74dce2d17862dcc5d4924916562edc4b381050bde19f484f4e678c9229d26bac1e71f51350e74388a711561f9421381a0983f032407d8150961b22ac45487e78fce2b22574d1d917450a0622b828108a12ae669d829a819f49040674a739aea350c5c349118bc2179c30384ce91931e8c3cd834d0d8f20dc91946b19966474462c42bd83d21874363429b8536004a0e1c60714e5031620b907f14920fb48ae844f08a227cc3f682bd00fa34e457a80c50122070c3d486b108d11dce6db886a834b1554228844f034a0b2403e428185d2307a089c37901e2289c50f808b188230141a391231fd60424416882f20462ba417188f68087187c41a8ce1022620e40068bbf174a2f6c324859d00862e545e8812d16062b1c38f8281176617ac3b9834f19a616ec2409092869f20bc2f584ad10b216744df89ef1fd2321c2ea88c10e0e19fc05d834f05c224423b9c839174a010c5ca8281176617ac0898bd110b200345df8bdb0c922ae42ce912d21250a066f283a905022f745ed8839174a010c5ca811317a220dc5e49013184a2eca140cd0d16de07a41d4871f022620e40068bbf174a2f6c3248ab90b3a010c5ca8bd110762d6441b831717921dcc368848111fe272c4f089b112c231742e0832f01924254464828101f62c3422a4c1581f62a6255ccbdb10f2459c1a68bbe89a3168c268404380862efc08987e990720032310c23706e21c9c7cd4043982a2dbc55c831707521fa431084d502262f440968043106e21d41b88bc90e3e1b44106883510722f6c5d288790b3a37de78a8833110e37da60ace67182a04a2733c3a91ccd305608986210fd220dc70e913717662f745a083a9106a2f6c5e48bd116062b1c541883903d22e9460a9043082e3a6c1b2845507d241c260ac6490cfa168c106872710f21b4418c8a1b210220cc47f89ef138a09044f08db5222218b47988f572602058460a51378752309608d8c24a12720dc5e44cf78c5a18ac0c4845d18152ae641d8b58822b03ec7e64113822a2ecc89d8399107220dc75e8ba523ea2f245ca85eb0902187c25c8055022616fc13dc0c91fbd044e89d8399106e2f2441d8b59022a2ecc89b8bdd10722e9475e8b95106a12e45a0820d0c3e21d438f89b7186a317441789bb048226c41a380550bd6359c0f4909502a6032407d8113238e0ce467b8fcd01ee0f4c8498ab904f62efa89dcb6f022a2ecc1d48839106e2e948fa8bc91d7a2e542f5883b19c22d643ab8b4100aa0dc484a80c921fd279e4f38eee9e2b0c5c1068f14a26f0454893c61f075233840f487550eae3a5484480551946415284cc41d08a13af63108df18eaa21d208ad2d3078a20ec6868ac116de18445ac8317075220dc5e48dcf168201541b8820d107207a484a8153019203ec08a833701ee254c0d38c05161a11426e7c75719c134360788bd917ba214c42a885717a22ecc5b78dcf15830e643088ed117d637c45608d0c9be318445f584cb1da2075489b4dcf81e22f6441d8df101e22f645ee87e916b2373c5d2885716de214c5e8882309722ab26f8c0f1106e2f626e7c0f110722f62686cd0d0bba38426a2c1d518d51fa63f48ebd17b91fa63f48bd110b2449c5d947e98fd203c45ec87550972231484c47e981e22f643aa834d177e2d0441a8837107204a44628bdb17922e945d990990c92373c3f48b271a8a335c80547e98eaa0e641b38113022e1fa46f8512781e22f649698bd110b60f1c5b74ebd81e22f64429885517a24b4c5d94d6387561d5c43a476d8eda2f748a88d63168d09fe3bd827e918b3af4462511b8c123cea88cc4c90e254436218801284bb0bcc12e50d796f22c645bb8b330dba2dfa861c3110582303a85dcb2b175242ec5cc50c18132078434d9174a1772d745a286dd179942ce3f287e70025320e5908bbd173e2e3c5a98b6919062cea851ce6d004132361248c8ca1030c644c4506b88123972814cbc720522e4a81dc6bf198d40c63398a84a0532d5c59f86dd164940765de859d1745405659d859d166d3fe65dc85a317893f2622481dd1f8718a440c4b3196922cc45b28b170dba2d8a7c9cb6916a32eec5c78b3b16a62c844ef8b9e9097212c5a84f8d881240f27b5cb3306322cba063c0c701213d9656488aa9eab2d849638b789e972e045bb8d4b16f104765c4831916bd00fe08e803e9a4334845d54ec185ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e140788f4b16022dec18b85ed13964afa74fc29b00be2e145c3929511621d441decb891d3e2e0214dc05f170a0a6c5c0902d17120ef494a8e9fa1121f7445488a70d3a00823eec7db0fb90ef61de8b7b205a2e241a68b7d0b460a6c5c0805f170a03c4420883d107e2c045a58b7f16f23a7c18b86d10e4617b44358a211056272a816c3bd16f60a6c5c0805f170a03c45338ae7155622c445a8b871706210441e883f0b2e20ac5a58b7f16f247cc39185ed1baa2ccc1bf8e1d9c3a21ac7148a210c8a2b346698ffb05523a527c8d0cd19450ef67a58b8900be2e1481683bc8d5b07a435c43bd8d5a3a7c1a2860710560a6c5c08f4b1712017c5c280f116fe1b4439183bd223e417c5c3883f1f222de45be859d1396288443588b50bf62e0c58c85971c522b344468f3e877b017c5c283bd17111ab63038f4b1712017c5c2904306de1ab465a83bd90820ef2821cb610c0e20ac14d8b8100be2e145738aab1fba2c648218b7f0da21c8c82f8b87108220fc7c88b4b16f22df406b85fb0b3a32646a9908d14421914325831d13c6334c698898f142e1e2c845833aa0bf017c5c28f4b24d9410e7a58b8900be2e14816c83d07793f761c88c249e97181c68fc699222d31e63ca88ea85370a6c447c4c3217d0a6e02f8b8516f60a6c1a28c79171222c445a8b87170620fc2cb8b7923e617b44478b331c3a38a43e6914a911f017c5c28d1f111e46ba74fc34500be2e141ba837b25e62d2c0608b188dc71b8c8324e95a0e616ec797902c98f33a5463c429b96c20a6c5bc883f1d3d0a6e02f8b8516f617b42d68b611e96359c1c8829b083e4a92647c597199e1f646474f4b96f62de48f98b611ad22ccc70e8e9f970e017c5c288b71706417c9364e9180be22c45c24e1d9632017c5c28ae71556210441e8b4b196a2dfc06b873b10d6354c51089e319a634c480d853d005d35a61278be9071e421a0e4c39310e9017e0e48b832292017c0e48d691705072670e805f0e9e20e45bc81c910763cec5a58875106e2ccc91283a907262dfc58c8b611bc2277c4ad8b7719ba4b4c8058b7a9c3b186c30f8839107618245a591f3106e45fa6f2c22d192135a64598cf5a04a2e220e4c1c910722de20e4c83b0391235607f80cd088f16fc6b4813c839316b4322805f169607243a787490eae1d5402a844723e6435c2b7c61f1fba07a41d4912702a61b3c8d181d30ade1aba223c05f03921d543a786450c1220d45c3864916fa1a3c55086c51d2216642a1922e839319140e48b7b0c1220d45c3864916fa327c347860925161b2221ac1e7222507260e484470c3e20d45c3864916fa0d345c4885511aa0d1421a48d596962c6406b805316ee17ac2cd85cd0b5a017c5b0911f06e6041441b887116fe435c13f8481045a2352223c1c90b362d2c2d68ce110ea20dc1d390d6839316b4322805f0c3620d45c3864916fa0d345c4886f23e6338471781c9088d21be261868f0bbd017e41b805e82e317cc25685a310b2266c4df85d5190e040c84b405f907205c45b0886f00be00345be8cf516f2167441d883516962e1c86b8c55208533d61c9883500e649720b8c86f001a017c5c48e9f17022df458c8b8916f205c41a288530b3a2dfc3688835170e192441d8b4b223e33d447f85e912a63cec9128de099eb2d2c88f80d711fe26c42de486f801a017c5bc916717011ab66128b6080bf2de40068b7d0b3a2e045bf86d115ce2aac3568129197e4364324886f1632379470e8b7b166610d402f87f9170521be67a88351f4e04a421a886f20151ab60068b7d16f21ab48d290d916f216745bf91150c923d2a8d2d1a516ed1ab65bb8b7916fe1ab48d2c5eb19eb37945bd46ad801a2df45bc8835170e19247d38b77090216745c08d4b0b761e2c4d88347130e33d43e78679115218ac7188515240a1ab28b3cb7d0b3a2dfc36883a91712214c74f91a516ee1c948b38b7b0c2220d45c390431e7620ec9128c5d13c223fc612911ea34b1fe40b8d04302e1459e33e8a550c9205c287dc20710523fea813c1e90722115263ccac918f242248b0482b90563e9e5c38a73069a2af2415c82b1a462e2474f865f2502225454283fd0a4e033c93d916090571e7441a8b8521f622d45c14693905603643494f558e6a1e441058f008d5b1aac35691609a3f375441f8d1e9bab0c4c2cb876b1ba9347e1899331204e347c5c48f37144234c466989e316ee2c645bc85fb11062d845338ae709021ce44208b4b1eaa035c6f085bf0b86083c416859d24a2065c32b4f379e6e2ddc45a8b8311622e1c7d3886b0e72409e41e8b7e9f4f2d841ba92f306f62d2c1898b1907f64cc26f8c69b0232305a68fc7cf1f4e46b450c4b0196c2409c6518b60817f02fc5b0443596c2347c58040bf817e2b2445588a7086a1f6c8b04d1f8726328c2118d1f05ea0d92580c5cd107247cc5bc8835170e04a441b8b6122ce19143248b7d001a12e458083932346435c30d8df0a34720e4006861f1fba3af40f4869100aa0554367931b23f92c065b0883916f220d45c3864916fa003425c86450e9e07241cc861f10e907263a78129107220dc02890d709fe186c2cb8b0109821b1466781c922c1459e2e6883923e620d45c38129106e20ec5b0916720860e4c039917f98aa435a8b3c835170e173441c91f316f220dc41d8b89088e) (q (ReplayFast.packedGroup 6 0x2e6c5a3874300aa16d441c83a9085e48d484a80c910760d044f38b5e8b6b0b1c36d883b10723212283c1e10ae50b1e163883b16bd0b1e41b8bcf06520b1c3b38bdd0b6a186c41a8be30eda141c3c68c3510720e4c51c800d175645a45e2864911160f4c1ec911700be079c69c81cb10c1141e5ba8bdd106e2f3c2da8bd7168e2f8c9958506858f16d45eb861b25d233840e482c716bd16d641b861b0eaa07245a38bcf0252083419484ff17ba1cdc3aa883517c62c3c5698b750b8e0c5c1b8805f1072338496983d918c62c145d58f19165a2ee470b8d6b24d630a44a985b5020a19240e08405068e159434545c796ea1d5441a8be3168e20dc9698839179e2eac14f8ce1041a2f145968de10c92256c66e87a489ff1d5430d85970ff220dc5368051191e12f428985c724c50b1e596805116ea2d1c37d82c7075e20d4283883909fe20dc5d584a3227e2f3a283cbe3065220dc8f742c78562017c5ba8b47222620dc5e7907926561e2c5ee8c0d107239ac89741ab99c20ea40f4845508a24754163807d0356069c36790950a0e0152889cb7506e208dc194811d00be444c4b08d31106e2a945e745778f061e1c2bb8530a29320d48b4449f8c36144c288846b106e20e424f5129862e23fa893c10301fe2fd2886c5f92219445e22b8451188a0ba403d80770cee1b243678e6b03aa162c35751159eda4a644df48a7915244a4453511397722dd470b9274a21b035c6af50ed93620d1c7e64fc59f8a3f326e5cdcb2079435e99d8bd4a17f03b42e5508d87b22c42843c89f254a004a78ec6db10be3a343918778987730ec10a863d0c8215d40094c3b82f230ea302c11b1a92181478e906d8d2e004a740c423072207a48138451058e3a02832c745070621aa1a5c3830bfa011c1a5505f90720a7a2f9c4ad0be63a4a601c79118052c165f18bcf16ea2d7c5828bdca09720cc1208d4ca0870bdc922502d9152229c2128ac89a870dc40944b0d9a862c32584c2371612374a7d3c1e10025350e2128ac91a8530ce2408b3490bb21746194cdf8da2120466f90809d172c8406b8b9e91574434455467f8b4619fc08185d289771aac745906d0025122e25d848a9a931a6c6a442e18e0e0b843814df59c5e3152355c6ab1be91b0e18986c29eeb45ac7cc46c38b2e1b0a7a5cfd722d53cde8b58fb29e2716746a94a5381e2168c2f88a529d3f163c9764e918e4e0c5c106833312b2254c6208c051ca3374c44d8c309c872b24453480983c220242ca85729a1f1a7c6874e1f90aa387a719c3630e3938c635286a100253876188916a9a471f648768b7e9a1f109c8df4b818d2e1a6c5bfc7d900262dee185881496ef178c2ef81191a1d2d2e26484cb25cd2cce3ec881696331874808489f883e108400946ffa3961bfa3eed1a708a2113c0f3853b862201f223ccac911590ef63ea8adc83970ef40e58018877b4a240e5817e865f17fc195c4cb0bbd0a6e38d92b1159104e647380ad041e1bc2033d08706c9012603385410a7611e47778048817f02fc1de805f170a348c5c488b517060a6c2ce813916f90a6e02f8b851a462e2441580bf05362ddc1de883d16fe120439c8841169617dc078889f16c20cbc4d889b719a630d4510886b0fba2e0436886ed065623fa197c89f16c2017c5c28d23171222d45c180bf05362ddc1de883d16fe120439c8841169617dc2d685bb0b7e191406480d71632359c1c881e91e5a32248b0858f1ca619e459989c3131628a443587dd065e2e043688f129667017c6918b89170a3cb45bd81e9072222d45c1829b16ee02fc2fb85ad1f0638c407d88251ee9227e02f8b851a462e2441588b5170602fc14d8b77077a20f45bf84810e7221045a585f70b5a03c41a283171e6e288466989cb0b761b443228b810f9a38cc0e288950ea60f4c7218b32877b017c5c28b87252a22c444f83bc993b182c7ee497b8e9a000a44fc05f12f62e123eec05f170a0a6c5bb80bf0bee21ac45a837f22bd02fe02f8b8516f220fc5c380bf24d90e363e28c9c817f227c5c08b7910862dfc4238b4b107e0a6c5bb805f170a0e3494a80bf225642242f887dd20962dea1c6c89f17022de44218b7f108e20fc5c38a2113c638745b080bf17060e347c892249c3b287c6028a27188228841a68b7d16f2210c5bf889f17021b4402f8b8505362ddc39c8847169620fc7d380f1062e272c2d18b7b1a0617fc34c80fb0bbe16c425184031ca128663e788a9114e1e042ba8020913f017c5c28b79107e2e1c70e8b89116e2e0c3ea91ad113e286270ecb79107e3a445c34cf587224cba580c7cd19222ad452c4a678ea641324bdc8b119e90aee30b85ca85370a6c15d8b8085373a7c441829b0ea245245c142bb90563a7c41f8b7910822d2c41e829b0e3e017c5c286fb00062df45808b89116a2e0c3b58597166648941bf8e1d16f6181c15d8a2110d617ec58c92fb1c521a6c314914a857721045a5805f170a0dfc41f8b790b3a20f45bf86d11056220c0788a671556278c69889cb21f612dc3769155223e11ec7ee88c3163225ec06b8d530676192c15d83e49c3b3a7c4208b4b00be2e1414d882b16022e2445a8b830ed62ccc1bf8597107e2de437d800316fa167441e8b7f0e3e03c45338ae7155617b470e4b01907e2de402f829b0df6000c5be859d107a2dfc36888411696) (ReplayFast.packedGroup 6 0x10bc5f84a578f6e351230ac6150c12187c5d586490f49005641c80148b673d1c0428166802b00547e080150b66003469883290db622cc5d2874f19c237d41b0cb1d14fe0df459b40158b66003436f8d3119a6278c43d83d906320ca457488371b5622cc7128ce110ea17a430d860906c2295c54d8015164e2c6c58f8c550b3621546ce8b1312de16fc4e586530e7a3bbc068904686c334c4574831907b2389443a86090c3617a441b8cd30652035c8468d4d1c760d8462a8b6e9c773ec47868b349c4b1d3c3ab8f9b1a9a2d026d5c5b3001a34c457488371b561d3c71d4dab906e0f6418c8ce110ea2c8c30d908d23ee35340298b6b04023fbc59e4ae987b20c641b783a707520cd453f80d7106e2c8a53fc3d906320cd46318329154a3b7495b45b38b66225c57483d906320ebc41b8a7f116636ac3a787cd18f62c043c4847f22b536ae44b8d1110f60f645d28dab15062b1c68686490bb6222a53fcba114fe38ea574cd3111062ba4670874f20452ba65cf83d906322c848468d4d16d212e459d45b38b662ba441b8bba95d316cc7e088b321260f6418c883714ff34c4669832914fe2dac1c980731722315459e80551a9a2c8c30f8f951fbe2ebc06485eb215929fe5888b2307521fe46138055167a42541b88e248b67225c688887b07b2220c19486db0b6629fc5d18ac3177a2ba480e88b311162f442ed8e13240618241c991371e7601cc81445db8f261e5436f89711a6221ec1ec831914363fec36986e11d6e3d3c79885da8b6721ec1ec83191166214c36889cb1c5a36ac5cf8bbf0b66446c80a45b39a62278c10687270b660ce26d5ce2d1a620f6418c83290b3a2e943048f3b256e2cdc6ff833906e20df40648b651e5a2c7236fc6df15de36ac41c8b06a19f2c0c782c8b3161a2c3a71ac9471e9d36ae45888b715272c3c5818a4fa11218a481649fb86fe0dd41c08adb15c62b5c1898423204d1b7e688887b07b20c6471a888b0f163c1458380f1116222dc58792cf160616744e586df219e2bec078859d13962c0c5498083010201fc02d8a4f00ae0164669875d0e8e2bac76a85f71b021b647978797118627ea36fc0f11a621b7c4348daaa19f020c040807f00b6015c02c90891a46286476a4f05a19e2bdc2ce887b0106020403f805b00ae016418c8b0d161e3c1476a885313961b4488b4f05961a2c3c4598b031a620f6418c874f19c22b5c6a68f04a19f16b46988625001a4b3c4598b03219e1d3c06b8ce115ad38d62d68d310c922bdc71a8b07001a433c06480d715ae444c88bc83715f5444e30f8d311b9e2b6c552836f06e22b8c84a92c90391433e2d6800d0106020403f805b00ae01641ec8319066a0ce48678ad7106e47a41068dcf15b5433e2d6800d06fa3c168468adb09722b8a71ac64911624b3a668cafb22ba2bfa0f8c6e103e1117e22f8f04988f14fc29e888a92f70c2c0f4932f08aa377c66646f380f601dc33b46c791be23844c088e90a6e14fc0dd85c08b6b0d0c4228224861f12e4006421f906e0d3441e9233248216d4363821f0f620c3c638881d071e227c36084548b6b23241a6865b17564904363883d17c6087c2da8b89108a2d7c08e83d924660c44638889f168e2f849198311204e207459692430b2e17ec6988b9b144241922dac21f0cc24904695829d0c6e14b42da83d08d8f0d3441e86c70e921bca10fc34d193e1b1c10f851c8d8f0d340018cd1058d087e441834d0d8e0d3410f884516bd087e1a68c9f106e2f845eb897b0c8a189496792410cb60c443d88bab18e2207440a85970d661af43dc8b9b0bee1cb44358a2119a6311c5a3821f0df211cc20a8d9d0bbe2ee2623ca1f180a2f5c5ba8a8f15a6022c71a8c47177142f68ee8012993f20dc64f8c5724820c443d89218993f0d3464f4d6b81f2006c4f8836699a31d8c001497b869a21145af8c8f06de20dc5f0897b24460e045968d67119235ac66850799ace18a26b5c313248242f48268c711d3133461a68cc1906e327e41e9232991f0b1c5a3837f17c132165ba8379168d315e3a38002988735dc9348013028f106c0a3920e98071d4c001497d87ae3d3a472c6d50e830c9447f445d919e23ac49188c308ba06ea159c20d0e820dfc4be8c030566413c4724c29a54a4a5c1b34b058322064c0a04577803a15da51cc2cb034e01f23e9c7d30f060a5c8ef4a11a2d20a7c53949e78c364ba246bcf9b174a2efc5b78e6717651db65db8b2b0bde235c80d47438b22124c2894169823e05a22dac4290856004a163c839058d05c625689591a6231041708170858f0d045ee82c717362d1c5d585b50e861d3c41b883b179e3304094820d0eda279c62e89eb0482338450849e7843229ac6ae882d122e2d2c3e68c9108fe327c2f08531219e39aa3b6c34117ba1d0c41b874f058e20ec6708c848e872eac41a8be3058e2f5c0068bc50c9220ec3a18c5717362d1c3988bab0da2310a3a1c83b16be0034690883522d22f5c2da82c7168e20dc5e7842f122e08343688f5113c244dc2e3cb75240644a22dac2c70c3e182441d883719090d563c5888a8683315c15882c717362d1c3a1878d10760d0441c8b4716be083436d8b9b175628446688f0086832d1c1a0883b16be0834304878d058e2e6c3a1805510720ea489b8bab212a2dd478080c906a90d063c686db058e))) (q (q (ReplayFast.packedGroup 6 0x22c459486ef0386220c19483af16860c245b8837308650c261c78308886722c430a8b291a620f6418c833501ae2e9c7f68e6315961bbc0e18229004e1b7c4b88d1110f648245b88e190812420c0f782ad0866222c2d988eb0caa24bc461862704261b4c4e545b39a220f6443d83190dbe185411481c30dde22c46988b291cc63fb419a80d7174e48244b88b711c32102484181ef055a10cc44581570c9a2f043d88921128e16ca3d8cacb004e24bc46182130da6272c49c85a50d1e2ed2219cb4306262b2c100878b209a1b0c02982871d3206bc0f88793086507c601388cf11d607c449188c3139616a40b346ef91621c7c11480270a02185436f897113c621ec1ec831915962ca42ae8bc10dde2d0c3af876b0ea62f2c5cb921317a6083c1038d810da2272c7798edb1d6e38d2377c615045234c418c83d90bb735342c3cba7041a10ce4218bca838708a430a8d1110f60f642ac81c3116210cc44584971782157662b8c03253a2f2a24bc615159608a401386df12e221ec1ec83190c9e193424a83b91f720ab475c44958c9a193c30a8acb0452140436f887b0632189c0b1849516861d7c3a98bcb24262f4c1078cf8892b2b2c013820d1e6a2f2c3a392131b022f4a219c58f038622c430a8b291596156404c8d3107b20c6444284331782125c0ae84950f262f2c3af855d1685125e11480270dbe27244b8887b07b20c641dc8fb9113a103420581ef0b0e18b224ac22905721e2c30a80271bd21b7c7b78629041a20641898b4288671e2c4aa8002838722c42c78229040218546988d1110f60f64441831906520ebc5948433174e035c6a6908d066a2d0c5b8836f06260a34142881d00a6093c3c58d4511160d8c4bc81c300d910ce30a822910f60c642c7820108662d0c1068bcb092a1a442be86971782204c5da85a30f6e2fc224ac58f092a31c437c8311092e45ac4eb807c8867163c18989048453140430a8d3110f60f64441831906520ebc6ff833906de032449a8edd17c208a42198b2906e6035c1be8b71174e2d0c189875f061231c471f858f092b1ec41d9916b13ad10ce11485010c2a0c6443d83d91a6237fc19c80c9126a3b745f08acb004a0dbc4e48d1119a607a42198b4312da0dc45b88f2d1912045c9088bb506a2156424a8ba70b36272c1aa8c570eba1d1c5e08979172e2f4c33e862b111617ac36b86d90a6e3aa428c435590f6163c688851b06aa394c322888b0f161f4440943558b1e1a442be897906a9146e2c792fb1c5215f4322835586aa204a24ac58f0c2e3f7c38d80550af212543ae85088867140430a81e904520c6443d83d91a6237fc19c80c9126a3b745f0802506de1b7c4b883130ebe1ae41c28403113e420c7ae9209031202d414b846d06a10a5e14781e90d722b2c6888cd3035e07540e892fb236e2e5c2f486170c162e9c5da859b139625bc0fb829711861b5c5e982d78f9a0b5a14bc92111d6059c1578649111508a62808615063221ec1ec8d311bfe0ce406489351dba2f84565802506de1b7c4b88cd313c60ca41d78bcb052e48245b88e1906e20dcc0c480b516862ca418981e908aa3e8411481af03aa074497d91b70bd2185c3058ba707822ed42cd8d9d13963fec32486d31d5508a659481e9062611549978bcb01920d4447a82f71d8610cc368822917a646dc28d875316fe024c30584cd003a49ca219cb291d862e5c5e580c9004a10cc2d6861701ba241c2ed871f0dd63bcc63c45db850a20549398ddf003a29742e54433972e2f2c5d383c118ba1bbc38f843284532f2c3688bd30a361d4c5bf809316960b3c0958228852f0c6443d86150a020f646988dff0672032449a8edd17962f84565802506de3444669829716860df459481e91e5a3224908896d022e0d442c7896b0c8a222c3c586291fae49048b585da92db052c0a7861d00a9176e5e08ba71c5a176a4b5c1e91c521b3c36585e90c2e1a445d383c11c5a25e42dd438583d2388499742978a02185418c887b07b234c46ff8339019224d476e8be111060dbc19483af06260e1459480d7174e0a5c184858f120b1f4440d43098626227c22a8d4503c21b0c1a8805306110a5e1898be113c61c7c60187531782484c5e98c5b0da21e2c4e586ed0b4611cc5da85ff1a92172c314916b10321e0c2c7829706a10e1630a8501126a0c4c1308345063221ec1ec8d311bfe0ce40648edd159600941b7897113c604b471d81e9265e0e14201889f12d625b47ae8e21120a062405a871f0ed603748278c5d172d3b761b7832901e20dfc1c088b10f6a488c59683131e5a38ec0f4932f113e3884601875f0ea63fe45e78ea717ad38862c78c71103638fc7104e6d86520dfc3da86ad24f138ee18990269c4b18a43c149358a02185449a4de98a02185444187ef24651aa634c86a91bd137ae81690891bd537a673690890025369e6d384789b573ca45644d45889e47548824bf58da22eba5f8cbd323d6272c3cd86d117952a565658a8717e91e9e40988150e2a1c4c2c785970f4e2a5412c4b1f8f3631c2574c75f209929fe3c2828f1bd20eda0f8c2b9238607c230ac839002b29fc41b80151a2221ec1ec8615161a2f3c1638bc517561924445878d1e762f7230aca7f002a334c5868615178929fe41b8015069a0b1c3f4875710720c045d582c70c12186c30f84b91772) (ReplayFast.packedGroup 6 0x34441008be1052e2e6c39c831304c203c45698027025a035c2fe8053175621ac1468287143e0e3c1168c0516ea2a641ab815b020210145dc81f10bfe09f444581e10d36417214bc0c906261b0c3b5892b0f16368c4458b2d0c8a035c5d588430c262f3c2e5926308e61f648be8bd6838734c41ec8319066a03240a485011bd203cc5ee861517c208a436f89711a22278c43d83b91f72100c14781ef05ba0ab43568b2d1fda035c5d581c303c2082414b86c31256210c309878b0fb22f3c4458bd70c8a45f4184c4730b950a5e0f084030d5a2cb4189802704022e6c02985fd051a0a1c1c78b75080e056c5dc85ff052e09f611680f115a61ce44358a27143e31046028a9901f609f45eb8249049a33fc2f1427d895634f2104c26117c203c4569802713c61c7c601875f0ed61d4c5e28bcf06122e6a0e1cd31066a1ab459680d717563fb4064831304c22f840788ad3004e278c22a8453071e2dd40e18bc504fa2e6c104871f0ebe1d4c5e7830997ae22ec6c08ef31815082613e831317c20804104815b177109f63618ddf031908262ff82090d86377c808420986262cb45f08b9b00a617f414382091bbe41343dc827d052f210c5e7427d97c203c43888778841317fc36485cb108639ac17a8d7a83870c4c5f08c030cb606340ad8bb90d1e17fc364418d8c2640420adcb2d020a17d413080f115a6009c1008b9b00a60a1c1168a9912ce25a44c58a2b1fe221ac45e8739235505262808de901e62f744b88d3110f60f6418c831302920cd46b78189165a199c1dc41498a0237a40798bdd0c2a0c4c5f0897106520dbc1c09223165a38ec201889f1eba0e140ae8c03178903ce1148027040237a428086150dbe25c46888cd310f60f64441831906520ebc0e188b117b207a40798b4306260c241d286b9265e100c8ea90831eba07bc1568209031a2f2c109875f125a24c41c282851b4623d40ea815b11de311c0a480bd02c62f0413e8ba70ca2170213ec65b1f6505260f486b906260e943af8285070a23d40ea81af13020a349978883052e059c0d381490c4a1b24421867682b72b2c0c2815b02ba0ecc45e8bc10df2116424c865b214d06364b886151bd22f640f48b430d72100c7ae8157074a0c4c9978501045208041848d1110f60f64441831906520ebc1a8827d030a06340ae840111162f0416786e10aba272c1c28285102a0d5444f88f520861f348db81d5268224e4578435192e2100c841828f1eba18542808229040237a45ec8309062621ec18c80bd02c6272c5e08d370aba44743c1828511ea0b3c067427d841208a44b886151bd22f640f48b430d72100c84182ad03de3d74280820106122b2c36f8d1119a621ec1ec8319075e0d4413e81af03aa07c444586450d923ecc2f48355142e2e9a0f8c79303e10d5630b860b091d09f60f48b430d720bcc1d2820106120c4c56588f5086e0e146bc83630aba09f445d81531f2a272c30b8e2c841308a44b886151bd22f640f48b430d72100c84182ad03de3d7428082010612009c36f887b07b20c641d780c9031202d41048bcb06a20bcc1aa8363216d0d565e58acb19a60d6c8db85e90c2e182c5d383c1176a36742cd8651208a272a1a8c61516860e942808229040237a45ec830906262b2c36f8d1113c621ec1ec83191d860a140498b970e3e15745e98bc11176058424a8ef303e2222a104c0b5031203240f486b9074a0c4c3af8297070a23d414240f38a0218546f488b11596070c11480270dbe27244b88d311a22334c43d83d906320834104843306aa0dbc1c8833516e238642048189016a420c1a88b9701e617a430b860b174e2ed42cd896f119e23bc79a89231292117c7a38497010a19240b340f384c20f6468889c90dbe18546f48229004e070c458820d041234c418c835506de0cd4064897107222dc470c81890812420c1a88055172e0a3c5ec8bcb03d2334c43d814d0f3614e42d680f3178225e4445851b1edd03ce1068bcb17b21e6c2ae878301e618a228dc59d12de17ac5da81191c4903ce1308055029a08345e582011a22074c364864511161e2c37c884301e5125e10182091596009c66985870bd635f21a8cbcb03d22f6443d859725f618743ae851b2022210c33c864511161e2c40e830b06220d44920869b178238b431585371edd0d5630a85010452070c6f488b117b209841068bcb086607a436f89711a623444669887b07b20c641aa8b711c320dc419a80c9031202d44b680fb1d7e259c4c584970b2e4bec30e875d0a3640444bd81d306a1125e130896d01f62b2c0138b9700aa05542f486170c162e9c5da859b1fe225bc79a43558c2a140411481c31bd222c45ec888304c208345e58433040608240f48acb004e1b7c4e489711a2221ec1ec831906520ebc64485b3176a0d542ae875d0e8e2f0402a8bd30b4619f43138d810c0615647ac84971eba222c31585371d6d0d561ec887b1a22070c30a8de911622f644418261045208345e581e9191216cc19483af0bb60154313858f070a0d54188861711b1189e0f48c89113e0d448138451022e0c447f3814a8bb707a4441861d0a36404444f902708a20c447f245b39f2a015497d875d0a361a6c1a84433a422327491d41c38a02185444181c324650c2691d9213071e093c04941c38452185469883d9063222c459485db0c2a)) (q (ReplayFast.packedGroup 6 0x1bb443585b70bd217ec2f6833715ae2bcc18b8fdd15c50a5e54982c5160e0a5c4208b0f00fe020402c808300ae016c0528ed5058a2c1c397826115be0dfc1588bfd1a3620fc3548a2715de2bcc2f6886a858b0b141de90ce8933035c2fc8cba877b01fc04080590106015c02d80a51daa098405080a3106e04a441d883923d22bbc006820d0e4e2bdc2ce8649077a2bac3fc8ad706fa035c5fe8ef5127a17a46988a611bc20e4c57143bd80fe020402c808300ae016c0528ed50da21c9c106826109aa120436e8c5d00aa2b5c4f483a919ba1704064909487472bcc9a48859095a25044cc42f195e617ac9a442c78bf619bc57742c5906a2c2a111c2c5044509be41e8b0a84d7191444a41f98e7621aa0d0c8411615029628d80a5161620ec24c40a58a362c2c0528b0311660e8a0bbc4c7002502960bb82c70f9a06840fc80a515f61e6c37c8843212231ec178878117da07f42a284f522b6205c6218311054d02960fc81a115be0b1c1308c9105e207f412c851b16160b1c648822d014a24f436f8ae7077a105c4308b0f11622c1c82f83931a72089e4f981ca83f3068416082c71922296416387cd08fe46520d0c7cd15be146c58582c70106020403f805b00ae016416b91e9034207e46f280a483f324f436f8ae707d629f20d0c05900b601fc040808300ae0b1c16b91e90f9a2b7c28d8b0b034208b4052893d0dbe2b9c1e78c530f06283c0b98548814b083405280a104d609bc1bf837d0e7a2c1c56b87f915d506861638c9082ef2b7c1308083010201fc02d805700b22a5c2c391e9044e08ac8ce81f9059a05dc2b38b0282ef146c58582c7014a029c3c68737116e2c1c38a81770f721f8c3fe81a11416185461f8ae68b0f098454b858705ae2c0a2c3c51b161622dc41b8b068acf1f343c1451b8a362c0c41a8433160d15761bf853990822b7a28dc2c7092f1f343ce87830f0220544098ab505ca15ac2a18013150a01f444a819f186e2c02163c083010201fc02d805700b21c7c16391e9092e2c1c28d8841107e2b7c577837f1e16346c5138cb108662bac3a88b028a372c2c02c805b00fe02040418057058e47a424b8499960e22c41d144978e3e029405080a702521d3c3aa8835107208345818aeb16162bbc3c684811dde27a44f589e3134204dc50584ed04de1ff42518a62892b22c4587448f91660522219c8b5074740945874351961e0c064588b0a85bb22d458142c78e8e2c0c3a48b07056320f414bc8b716150a264218aee84fb028405384f1045324cc435421f9eee08c469e8567096508260f086c11f8507be1ce932e83871a54348801282cf0c3403e4149829238bc1634149906e0b1c1d382c7106a05245ee883b18a9052641c82c702921d5c0e1883b02ce2d7a0e1c2c71e321824180416790722eac5cd8be3179e1e340b38b2d0bf2014c163814909722dd439a8757085e0dcc88680d7104216fc4d889b7180a30d437881c3040218241448bb9045a4ad20b3c2c71b9e05265e7883917562e6c5eb800d0e4a1b446908167177218240a48bdd03de20d40948be314221e346e6910d13c22cb461285c683df20e45d58b9b058e0e8c1d58b5f165a3f3c88641c386020b1a0b3c839001a34845e28bcf17ae1b445cd8725085e2eac16385eb095a21640e18835184e1da441d8be314222cb40298b5f0c92059c80d8dfd1362080462f8f9f0511070e5eb8b9b10722eac0068bc5179e2f7415886490f1a44920b3c2c707560e5c5968a1d16e9052679d82c681e7181c43740059a62185428080f317c205245a38c8f1e9a2f3c0028ef703e1001669883d90632140407981490c2a2f845a38f4d179e08a47748de917ba009c36f89c91a22334c43d800502ce3dbc445864903e1059e3128329188e1934445853710862eac69092430c5616ec33c85f725f62e6a0adc5fd251a4192002cd3107b20c6428080f3029218545f08b471e9a2f3c1948de917ba08a41008d1110f62f1462b800502b6222c32881f082b714cc10f878b0df211b46bb884308d2004c5d584990d2a4bec92140058a0203cc698861517c205245a38f4d179e37a41ec8319191e0cd41148ee901e22b4c36f8d1110f6056c44581f1004e23bc4fe88e704063b8c06889cb000a3cd20adc229004e34c4280861501e62f840a48b471dd21b7c467892311de25244738f4d179e37a45ee8bc518ae03c41ec8319191e0cd41018ad312e221ec32a8ee301a2272c79a86d71e9e2f5c4648167035e348a0a4c5011bd203cc5ee8313029218545f082290dbe25c443d83190652056c1b7838124462cb471d889f08060e148418f5d180607bc1568bc502c608220adc50101e634c41ec8319066a056c5e781c3165a035c0f8c8431755070e2808de901e62f740ad8bcf0ebe0f6443d89e31a2208a4100861517c234c418c8335052e2e6c06483130292098401386df12e2334c0f483a50d5a0e14142840311ea420c0e881ef055a053c10985e90c2e182c4988bab1e3225bc477415b8a0203cc1ec887b13c6344411482010c2a2f846f48bdd1a620c6419a82971736070c05a80c90626052407886df041e081c39c820902b62cb40f483a50d5a0e14142840311ea227c11681d116ea053c1ab85e90ff5056e18c887b0dbe1854280822901e637a45ee8149040e34c41ec8335038602d4107820913c6) (ReplayFast.packedGroup 6 0x9fc124929f01021f8400981e1019e0c3422b917b0519020638991cd255e2aa202dc83710761d5c4628c5500b6132c887801303c21a6c304917480ff0a2c146824922f5016e3ab87130fc218246ad40578eae1f7c453404180822c1c0528adb1076015c5858f051606016641b8df480af010441a8b068083029456d8083010201fc02d805700b2029c12691e900821c7c39c87230e662bac57f8b0309162c3c3ea8cf11a2a0c4c8d68e3f11e90106020828915d609bc58188b7161622d458780a7014a2b6c15880a115ae0e940f480a308a204442c588f4814309bc58188b71616028429c40a39c5219d453240a181522bbc0d080a1014617ec06b8d1310d50ac61378b03008222dc58580790ce629c444a404181522bbc1448aeb04de2c0c45b8b0b00822b8c0d083d3150a0fec2c8867315be38a456b85fb1622312443540a984de02a2144c26f160622dc585805900b601fc040808300ae0934313426f84de2c3c053828905e63132144c0a515b609bc587835f15d6016402d807f0102020c02b824d23d2029c1168d150d5a257476a8e830da20e8a137c05900b601fc040808300ae09348f488b109162c2c2ed8aea849b09341588b02849b0a2413780a515b60c4c3af80a7161e0bc457f824d0faa343c2d9881a85e3029456d8b0f06be2bac2fb81a10e5a21ac513899f0d520bc2053c66715de1ae49678b0f0a522bac0538afb05622c0c2fb843303422b8457380a515b60c4c41e8ccb16162b7c8028ad703d20e9435693311e5238844e046b98a522bac3338aef014e2bec137c8b104dd199e421866701532c0c45b80a88ccf14a4575805900b601fc040808300ae47a439c804115c6068441f8b0b11622c3c9678ae110f22b9c18f86b914a62bcc2ff86668d73029456d86d11b322bfa333c8b11a3e2c3a30ac595235d10ce2948aeb00b2016c03f80810106015c0528adb0c2a1d7c8f484331daa1b4442f800315ee1c7c0208ae30342199c58588b110f22c3c5708ae7063e294c3548af28ccf14a4575805900b601fc040808300ae029456d86150ebe189e8f485db8bb6029e2fb80a68c2b10cc294885f16060ac43b74433814a2b6c3a98433160516ce2c780128ae319b47f0452989162c3c7438deb161d0d4618983508a37013c1d281e906b641540e981d11e6e0c34961448b814a2b6c45888b51616375458143bd8f662a121afc7cf12550d461d28ec285bb024403e42c78c92367213ec3a51fa904fe1048452815320fc5854041827e0b1c1a88adf03420284051835f15ae01044358a2919ca050406b8288808301fc04080590106015c02d80a515b60b1c1af804122ba3b543b2838f0a360b74581831307621b0c1de9104808304fc0208af3058e029456d838f03422bac029848b15fe093c054885109462c0c28d827c86bf04fc0208af3058e06840528adb06be2bac2458aff01521d34251824504fa38ec28d8b028917068439684ad04f90d7e0f4838f0c3a1d941ad804f1cde0d7c08b874300fa069c0d492d10026162c74b82bc827f010457982c70bda0a22020c07f01020164041805700b60b1c0528adb071e010476a83bd0916029456d8af506a22b7c0d080a101460d9c1b2917901f60484091824b1b1a2b5c009813f098a33942ef8a290c0e34bc575448b814a2b6c1c7848b077b0b1c0528adb0846227c58788b516060c063af8313163d0b7616380a515b6146c3968b0315d61eb436142c7814a2b6c1c782dd058e0c04581848b15e617d456b81e90779122e0528adb22f20d9c1b28af515ae048c1258d8d0bf6487457743018bd2029456d838f1c762b5c2fd85fd0bea2bbc5758af30ed6165c2459282858f0b740528adb0846227c58788b51606163c4588b0b058e1a5c2be8af3125617c457542c78bd21c6c36282c715ad0b7602c805b00fe0204041805723d206840528adb05ba21ac64c851b0e722bfc5818aeb049e2fa48c0889e85bb016402d807f0102020c02b91e90b662c3c1a88adf0342029456d80a1014628845138a1f1452267c1a38ce505ba105c44f8ae7000a2c2c1808aff067a03ec09f8ad7023607a45798fcd15ee197c34885290d9627c42b8856d1b210c061a88adf082e2b9c0028b0b014a2b6c1c786fb0e4622d4581831306021ecc5448a851cf10c0644f858f014a2b6c18984210d86206486e8aeb1d5a314405385df0bfe2bba16eca2919ca0c041a88adf03420b740528adb0142028c71d8ad70282035c2edc83f15dd171e1c78e23018916ce0528f9115b5125634b90e2814f068405080a709021ce4757886a858b1ce443541a186de029456d82c515c60dd41bd8adf15ae07a40d083130d5a07bc8d383fb161612542c3c5951e52109c56480130d96155497641a1960622dc0d042c5858a2b5c1c08adf06a30d4416e909f161d0d46519884106a1159e0f086288abb1d7c1d845498846433423c451b814a2b6c399872919a10b161b782c515be07a40528adb077a2c0c18986ad265e27ec44f8b0f0b1e22c45858a850f66331c75986ca858b07a41628b03077b22d47248b0e858b029456d8a4514660fec1a842978cf24bea052c2c5160e029414b88b10aba2c2a052c297058a2c1c1808539058a2c1c194807f01020164041805700b6029476a872f04c220f441f91e917fa2bbc368820d127a346c4f18d31144e)))) (q (q (ReplayFast.packedGroup 6 0x165c55781c3154e03c44b288b1159e210422083750de9070e39680f1007200d401d899f188213c469e85f703862afa0f6c33900062adc0f6869720110ce60018ab703da182c6a48013116a2b1c44f830b204d0abe34d914283db2a6c19c8a9f07060abc39780f1007200d401d886b144e346c4cf8c4104e607b469e870905f62b1c55f87b90f36205440c875d155e160427842af8bf60abc559433995360a2455180f1007200ec45a88b1158e2b3c6ea8aaf0e5a34bc5138c411a7a10ca144c8b10443210456741ed81e200e401d87292545000e19c828915961c8c55f8729158e1e6c2458acf05121c8c55f872f153e1cb45578729158e0fec56981ed1576000c42c81c30b9a17b48708649137e334c6ce84730df20884551900b000a2a6c555904d062610741a887db25863a62245c2890e4610ce41e8abe87f70a2419c8acb07871c8c1d1cabf068322c41584339851220dc55f87250e4e2abc7178a9e85e31b44179428983da2aec2d18859007200dc01d828915960bc42ec89c3188234f4179c837157d0bc633e8b0d02910a260f68abb0b460a2455985ed18421b4455f824d056320f4567424d916222dc1268ad285130a2456982af91620aba144c289055f20fc5674289916e09365278ac683db07b4565834d15a60934567865f116a0f0c563426f916a2b1a126c1ed15960d344588ad283db1bec3f4400390b200e401d871f00062b2c1378abf1a7a27d44c581ed158e1d9c1268aae83db000c5658b0d15a622cc0f6426f80062b2c3b08aaf0eb62b1c3b1871f10b200e401d8b0d06821eec38489f51316093679e81fd8b9a17ac87041a183422b1c55f8a9f096e1e340f6c835159d068655f86d10e3e1d9c3b48aaf153e083462e8f3c80071c7c42c85cd0df600e401b803b10be000c55d85a3034217a42f885ed0bea2abc5598a9b03fa2afc69e89f51316176433c867d15a607b442f86fb0ee207a41d2851b1e6e0c346a841fd834217b40e1c843156506860d08aa30df6217c0018abb0b461c7c42c8039006a00dc01d8f8f1ae204444e186d106fe267c6208abf153e1c243af8765158e2abc3fa84f08343070c0d041ed8b2e1c6a0e1c5ed108e2aca0d0c6fb10be000c55d85a30e3e00e401b803b1ae21b440a3c845157d04464358db71f1d033e02085d1189e26fc32389e319a634c401740a990562af44408bc2814748dc5c685f717390286152829d02ea05ac292807c80db1e7441a884116b6033c05080a901462254339879d106a21045ad80cf014202a4051806d0f0218a43c38895159a0c44861820908ae114c3618c9308420eb2036c0a1106a1e744208b5b019e02a4051889500da456c566879d106a21045ad80cf014202a40518895107e0c4410485971032114c314840303aa28bc2108c9321cd01b63ce883510822d6c06780a10152028c44a883f150219ac82b87d3034218cc18880131952051c27c806c81431e7408888950cbe1e743e68781022222542a388350142299c5a18783172e033c4208b5b107e2e9c02d915b0b3a1c7436e81fd05da2ca412c8d671e9214ac2b589f11fae46c452c411181421f343ce878114ce015441a8b430f062e5c067884116b620fc5d383ed150a0ff41ff8a5902221494290854300b620642ce871d0616111422486dd099a0a9c0098b2915e204640a540cf9106461a054c835172e1e7405488950cbe20d45e9879d172e02a450c9213112a21045ad883f174e016c8b2859d019e0c5c18c8b71170a218496e8417033e39342e381cb2189068641a80031e7e2a02067c645172e2f4c3928ba709021b4447f8d9713c22194376820d0ce619d45328b42815320d441f8ba709022f4c368884116b60fb45428b8502220c6402d859d110203a406780a924260c4c47f8b4313c2379a074c595150902a6020883507da2e14542811100b6220441f8ba70b3a1e744208b5b063214cc1e98bd30e4a12043688a871596033c40c8be124261ee450d88ff106627bc4f08975071a1c0c38286ed094e07b41078eb70c063d641dc40a3950a1e7441a8593107a2f2c0508bd301462d0c3b58e6081471bec41a8a85019e484c5f083ed170a044402d8881107e2e9c2ce83190146083439380a911fe03a2067c79d143102a610680a309aa20d441f8ba7150a044402d859d07da2e1418c853307a6214c43f80a9176a23fc4a98333019e1992088c6690785033e5428593106a0fb45c2831907a620fc5d3879d1a9a0ce459480c90c1e3f2476f40a9808220d45c2887f10a61c9c10686fb06322e9c54387ef110617342cd8ef900da23fc50d897300b627844a989bf13de19f405486eb1e62353419c8db522223b5c2db80d1055e3bec1db81bd229d02a602082370cfa21f4429859d0e4e0c5c1b8820d1e2a26244e588ff19ba262c4e2893d12c2254c857862104da3474199833700460ad40c985b90d8d029e3b5904c814720d43688bd301431d4424b40819e5e041c876405b906a2f0202bce2f107620dc62a80570972016c70b83a7107220ec0948835106e05243ab8ce100a621d413f85e9045a020482f80871c5a02945b98bb722e22cac04180a081031d5c670805300ae12e402d8e17074e20e441d8129106a20dc0a4910f0102028c052c8b311ad02060e180808147496474d40a1a0361db41b98cd30b9d020e48e8bb68103) (q (ReplayFast.packedGroup 6 0x1047b446df80063c82363c04100063b62360c00300823d6235cc04100063ae232ac0410ca91a8e00188ca8017000c00546678006231a332c003117d18ce00180411d89189e00188c28c2b000c45e4603800601045f945db8006010447b45cf8082000c47945c78006010437e45b78006010447640898006010404445b38082233a2c9c04111dd01a602080688a7301044754529808223a227cc04111cd13be0018996899b0104766448b80822fda0a8c3a902a1111e25685eb189d10ce39888c087f715f435743f783be187c0a98875100a074c36643c39b663b4c59e43a38c3a22ba1a0c5a30cfa37e219cd25717090bce3b5850885e31d6455c42219c1e308a0fec39d04420684420885f03fa0d3491941fd8442217c0fe41a183d2183c0d0901083fb21040f4860f108e03041ce81fd0de606849198c4518e616448d342eb83ba04640a740359c0e00d2112cad904490b96182845684e701f407585b484432104110426f869a0e741f38d07083a0bac4f9844f03ba0c440bf801901c216d2126c2e50fd90886110834d04e6211c060839d049a25c40f4861d04de0bac0549295063e0bc41e991a707ee164438d8e290d3a377c2a390df08aa41ec53f42f1869a3114140822908a21bcc8ff8ac90d910bae1f39098849b0e74060824d0442211c510884504de0a2478188b7056343dc5d9428990be21ac5688b4103f22f22110c84110be0884919427f976e291c5d44221908208842c8827f1c52151c2aa861d03d2467c366807b0512204c28487cd1cb60abe00e916285130e7442082210b2238a40f4861d0d9a151c2aa87810c52201c0ea845484ff0e7413f8841044216440f4861d0d9a38a42a3855507ce114420d90db0025088630e91a7108e0a240f480c1073a0ac42cb9011044219dc42280eb055d0ac642f92328513217c14492fb14250abe1a1814f057e476c1e74289873a217c3488695002609fc42092ba84ff18740f4859712f64042126c24d06f209ce4208b73073a09ca137c1e904dd09ce0f488b1116e2dd45b7826f9b564bea126c0c105d508a622b82c91889088630e81e920221c6c4bd845103422b247d081d50d5d07f60f4839d0d920abc71486970b22004c8d38f5283871a6436441a18b2e1c6c4bd81478d2e1a6c009403b83d22c6201bcc0f0d99000e0d08acb000609345674035994a004a001c83f15660684565803b153617ec01b8a9f028e2b4c0018ac3116a22c45638acf0ea60c4c6ea8aaf00a634b4553837b107a2afc39c8229006900ee01b8a9f028e2b4c0d08acb00062b0c45a88b1158e2b3c1899331150a1ecc30a403583422b2c2fb80350076070a01bc1a1159600dc39d8abf028e0d0456941119ace00e63ec8dac806f051c5698ab303422b2c0788037156e17b42cd811111620dfc19c403783422b2c0018ac3006e0de41c1837f154e2a6c551811b0dfe332404d84cb04aa251201bc0031586051c5698ab303422b2c01b88b5196221ac5638aaf0bd217ec2618751153607a42cb8e7125f637c46ae90111a8e336a01bcab31442289c5148d1b19ca00e455381fd15463e7401b8a9b21aa2aac00282b0806f06845658035006e17ec7e340398072287c60281a1159603c401b8a99154607f60a38ad303420a245654147828e2adc00183c5158507b63ac84c30c1e2dda0a3c34d15762acc0d08acb01e217342f690e1137e334c0fe8aa703da0dec1ba837915362a8c54f80c1155e051c6ce86490441051e240814683db17340d08acb01e217b487089c712d2000c5618039006e0d740f68403232e2b220fec0031b522b0a0f6c5cd03422b2c07885ed21c2271c4b48039006e31d20e1c7391e49068641c81a1156e2c34569885500062b0c0e18aaf0eaa07b41a38ab321c217bc6708a9a83db000c56181c3155e1d540d08ab7006a00dc4898e2f13ce186c41c8ce1153e2a8c0e48ab315361a8c06b85ef0279070e41c81a1156e00d401d8ab30bd6070c54d8837157e12045868ad310aa07f44e1899f09de1cf439a8a9f184e2b1a0e1c83703860dbc26a812d00a606840018ac310762a8c1be8373153e2a9c3ab824f04fd070e17981a1156e2acc2f5859b006a00dc240844701ae070a0d0c0031586015c0d08a9e838720ec55141a180062b0c9698aaf106e2afc39e81a1153620ec551837d1f3a24f44f18839156617e406b8c128343000c56192d3155e20dc55f8039006a00dc560861110762a9c55183171ac62a7c1b8873d1f3a083449e8a691072278c4108c5d1565000e37d81c30006214c65f8ad28007070c0018ab7034207b455f87250e4e2abc54f860d1c6d06860e182f10386000c55b930513de27dc4f1813703da09bc1398a9f03423e741be89db153509ce137930503da2afc4fb896913ea26844f789e30386000c55b8035007609cc41c8e3915662abc24084ef106a17a456788751b9a1da4563427386de0e5c37a426f8252070a0f6c83703872b2c0e18ad300062adc4ae800321462ada0e1c26f03da2a9c0e18a9b06f60e8c078803900761c8c69e89f712d20fea0e1c1ed154e070c1e18039006e09cc4b2914115560fec1b7837506f22a8c54f83e718c90fee01b803901e222c454c8339959e2104551427381e200e401a803b1a36310469e8709157e1ee43cd881910260bec3af8a9f06f209ca0e1c1ed0b02) (ReplayFast.packedGroup 6 0x31545ed4397872e463a123c24723210c3e1a38cdd1f9a307c2df41ab875605441c98839001a20dc43681ab0d1e352445085df113e095c1b241ab907200341d5874f02a20e4c41b830f00aa20ec14f927d03d215bc6b381ab02a619748e391cd113d0eae41b883902a20c3c41d81c919c2182493e4221960231ec898878882a3054430f892282a3248c1d581511ac62d120a8c3ab12460ea40a8874f10e9054686c8839106e2ea48b88b7312462f345cc873d04c201545588151041a0dc41d58be310ae088411683a9062e42540f480c902a60cdc07d8e5484430ea41308055173220e45d48837179a42540f480c902a643fc2f58bb72182232c11085dd0e39054641b8bcd041a0dc418b90d917c6215c41c8ba9105a167441486ed178625844f5829f0482017c19b8ebf019203ec0a843ab96e620dc41c8ba922e243645088bcd17c62f54006805b0b3a0eac5a28ab1046e1b4442b837120d61cda1d5cb9910722ea448c85eb176e4364006805b0b3a20dc5e68bd50da2248c5f18b7310ae28441d58c2717b6435c09483171202272c52089ef149a07a425190c10bbe19e434b88a30026100c905491992462dcc4978b45025220e45d490d9001a016c2ce8837179a2f543688be310ae45c45cc8a1115160c5c48c89cb225a23fc4f7864713c2309c8da8bdb041e081c52684a7117524be41c8ba921b2003402d859d106e2f345ea86d117c62dcc42b91711422098411b883b16ba47c41b8906a924720dc41c8ba922e22dcc5958b990bf2248c55890d917c6215c41c8ba901ae0c5c48c492395622dcc5958b9910722ea441b8bcd13be015c5a24919a1b220e45088ba9106e2f345ea800d0da2016c2ce8fb6920f2f8c42b8bd521ae1b4458440f381e60032176c2ed248d23de61e85ca91e7120466c8f009177034406c88ba91a721dc4f783491a79022e397808b10d51fce82c87f31ac90c26064830890e720bc18d831d0dda002c9294199829a066406344c18982163428847a7a04a2ef2300cadd22d101ce586805b8c0220e441d8bbf0f4e182402d8bbd0e9e0724483405b91e61e9c304887300aa2e3c5cf807300be217c02d8bc310762d4c1ec831902922cec41b8bbb101a3cac5b4837d1f2a2c82439c07300be217c02d8bc310762d4c1ec8149177e23cc59d883717761d9c27f81c9177a20345b447a7973e2efc4798837175a38b43d38b8f0c361fe43b3859709fe44bc0288e9720a11e9e41d8b5310be016c5e18149177e23cc59d883717761b748098b211d622ef2300c7ef124509b62048c3080e720d4811826d07d646541e9883b16a605244798b3b106e2eec30087a7088a01cc23f8c1d0e9e2ef4406830b04b6463c5b4480d8da20fde1b88e9080e723cc0398055171e2cec41b8bbb0c52201c1fb883910ea2c845cf86090a1e1b723d3c79f0b2a24644798b3b106e2eec5a9820d103224bc40e86290ece07844698455075221cc2b88c828c0346543cf841b083210ec314850684db20ec5a988f3167620dc5dd8923044e2da43d3878b04da100c3008bbd0e9e20e427f8ce116a109b611389230f4e283c0f392c111e6396422982fb101a09b46488bbc8f4f23dc3d384191c8123de49186290f9a106c0f08bbd08a60bec13647a791e620ec49182270a0e0bec1368bbd0e9e20e448387a684db20ec5a988f31676089c5b48371062e052442b8923123220dc5dd820d22921b4411b826d127a3b9c47b45079032163c2ca8507002515de03d8311053a15dc90b492f8e9e4862113c3931a72105c1138860924720d4811491d83d243c248cc8f3167620dc5dd873d0e4e2e3c27f8bbc92271f04301490791e620dc969874f13b63e4a482c841178523de41c8b9e91e723cc41d8b5291e70ca441b8835161a38bc62a902288df11bc26292a691df176c49b823c8e1f0ddc618418f94b21e1438790c8812b063c04a48ed9912004a12fc099012e133c00e825e91d7075475d48e9824240ca473c2bf0f1104de09b89d08ef709243bd48d994d61f648a3801291af03b40d648cf8bfe2eda465c5df099645d21f7c3ef042922f6429836906ce08b445e48c981ee1902463c33925b623fa462cea116864a145b847f7943e0d1c5138c410fee1752461c667124523064af8ba2917f2fd45d848bd8806229a45dc61509f108462408c5d0dd20ae410848af8b9e13e2453d25f015d21ee8ca844e819f2d044598b448007000c067404180822a52437c0411edd1176001804108b90ace0208003056501260018041009105c6020800302e120860018041224d04e60208138902f01040018e94869f000c020834e8feb000c0208cf68227000c0208112815b0104056415f800601040af47ed8082000c79a44ab80060104255446780060104233408b8006010404547df80060104815433f80820cfa019c003008200ca3edc0411a9d084602082108fa7000c0208e4a8d17000c020868a8f6301040018fba8f5b0104776478d8082453a3bcc00319f51dc60208ed68edb000c48c46578082195a3b4c0410006263a3b1c00322d91d860208003212d1d6e00180411d6d1d5e001904e8e93000c0208d248e6f01040018d348e6b01048c2472980063b6a388c04100063832017c003008200ba038c003008201c2018c041000600c237fc00300823e1237ec041203d1bd60018ee28ddf))) (q (q (ReplayFast.packedGroup 6 0x165c30992b115923dd4366831103c23a7c0094133874a39d2067c3870b2a163c44f87dc814b0c4c99840578ebe0c4c94d904c8087102442e4015906e20ec02b8b0d029222cc00a88830b5a010c05280cf001b187c0068055075242540f4815304ba074c11081c920d9033e0948b0d0292005402b88831166010c05285ad001a01cc2ce902910a6192450880cf17224af45918b3d01ae011c1be91c5200a26c44dd805f068e246c046813d1096339c07d85e30bc204cc04f86970c52418c00940cf8b5a0034039859d0da2059458d8b3506fa08340678d191bb9033e00680ce82cb1b442d6800d00e616742408165162608347a889e111fe033e18c80ce82cb120436885ad001a01cc2ce80d70bf2337c6cb80cf80be0c5c0e58b3080872d640218b27172a2f240678aad01ae17e4106837d10623b9460940a5814a015c00a8b0d029216b43e6874f19221c4c094887509462ad42f4861f0c12091c6298a59053e01cc28786491096215433e8c4f222a059406b84811645091e0ce92ae814b015c58681491166005444183a9072602945ac8b27172a2f245b789df019d02961c98057002a16b43e6874f192211fc38982ed014a456c62940a58f9a1d3c1c98c9105da1e0c50781e70f420a7c92080a510e23e1a02bc057074e20ec00a8c550b5a003403986490b3a20ec5868149116600544418a1116b2010c5938b951a1a2f2495480d7202617e4240872519be44b43688d4b211e37f402f83170f1618248608201243e33bc1238d390d2e048423785de816702cc1ac425d82aa1b2436686f303523d120efc1df022e054a110c61f19c207a41d48153044209748c681d308aa204438d425d875207a44768e148443187c0f483a902a6425404c858f1c2a1c6c36785750af212840d4847115e227c20ffc0130b1e1a5c96f41c983d2046c185932f08aa46740d3825d05de07fc00d821a81e71a5c55040a58f9a088200ac8370b5a005402dc7670b2e1fe4717912f00b6014434b869b087a3bfa00ac0a500be220c2d68b0d1422052441d801501e601cc2ce8e2f25a6123c18c83d91166033c9548d0d00862c9c5e486d1209500564418b0d1076029402f81491c5e123c459908f019e3e6c2d6801512c2186c586814906fa38042f7900516de01cc0e487550019029658681490b5a220c14f83ab00b620ec24780a5093f38bc30d81c90eaa072a247cb0d22a1016e3b3859700b644bc53685791ce50eae2d6861b07561fe42cb8767092a38dc89780510d36408421ec49f0026154c60643ab9c5e186c8a981290b5a0a7c039859d11062c34508814903960eaa214cdc507960f3c14e8c0683970e4c20b822706ce0d941f581cb196610a412d43aba43e480c45983aa885b2c3424743ab862e2f440218b2717922d0410686d11a32378206dc15d01b6199c48443998a3206ea1cbc9871fb50c3e7048e070d5622aa0b2cb4d01ae2c6a0a8c0b503120592041cadd072610b48c78d390afa43e2017c8350007000c017815100b738bc27f402f82a2000c3b38839175220dc5e68bd50da21fe42cb861b165620ec09480d71e7607245368b4524aa2dcc2518c60800720e45d490d900060544079805b0b3a18345ed8a11106e2f349698e371076489c5ea90d7168a207c92a8b5d0da200bc5b98393226e2cac06b837d010627bc39090d1045a128c1b2914d0d2e227a041c8391752436402d859d17c634c450d833b170e0f4c113402f8da208dc6a1831713961c82001c151107220dc5e690d917c62edc001800d053e1d5402f861b107638dc43a8ce1039249541b78b2b16e63ea46848e008007054471790d917c6020c02d8bb717b620e45088ba9106e2f345a2883b103e2d741878b2b0bde035c1be800317aa435c1cb8b73072622f407d8fcd137e278c6698d311f0200ba1cbc37d020a0c5c48340039072054486c883b16ba2ea41878b2b01ae2d1441b8bcd00b62edc91f8bdb103e17bc5f1808310aa0df400184a300a21d5430d81c921620074820430f82a243645f18083176e0ea418783971d7a0ea45ed8837103e43645f18855107228445e68bd521ae229c20181e9123a3ef422a4397861e0ea441c90d910762d745ed8837103e2f8c0418bb710aa48fc5088bcd072e2f5486b86d11c16229c4f7840313960d9418b8b72872f0ea475e8150861f08b40a883a91072436441d8b5d168a2f8c0418bb710aa48fc5088837179a3af45ea90d70da208dc5b98365231e100c21e805e835705d41e5415190762d740a88397073220dc5e683ab00aa495425c81ab0c22046c7648beb1da20da48c68eba83572edc5cc8839175217ac0a88397073243640d5805b106e45c45f1861f061e21d43a791b4897320dc5e68b99168a1cf402a8151072e0e6441c8ba921b206ac02d859d22e22f8c5458bdb0c3e12e45608bb70bd60c3c7c086ed21e63d5436a88bb0b7e26c41a381e917ce3f32187c59d13c20c3c4f444b9872e436441b8bcd10722e640d5805b0c3e2d1439e815107322ea45f18bd521ae1b441c4856e875705441cb839921b206ac02d8b9910722ea441b8bcd17c612e45ea86d10e4a0eac86b83890c3e15be6128bb68757309c1cbc839175243640d5805b0b3a054441b9171173228445e68be3165617e441d8b5d2176035c2df89b118be12e49138bd519be2e1c1cb822d1c16) (ReplayFast.packedGroup 6 0x8840e28bc30c1a10ec5df82e900e62f040fc88b1178a42ac23c8bad061617d42218452875710ec5df807317821ce439d8b8f12562cea110c1c5178610ec5df82e903362d4c0398bc10442165c2ca8b8f232a2df40028a2108461ce41d58bba884718340398bc110d622c42f88bc521562eb21d5c1c5178610ec5df82210b2e2e3c174807317821cb43a28bbd167622c46d38bc484430f4c0e28bc30c1a10ec5df82e900e62f040cd8b5308461e2c6ef822117760ecc0f383eb0d9e2df42f48005144222c44358bc50e3e0eac40d422188762efc0e28bc30442183417480731782066c5a98a770a3a2cec356831312562c8440d8b8f0bfa1c7c3a9886b177a22c451086d1178a278c6888d3115ca3bcc2a48d651116083c5b48655062e398a28ec1c51786183417480731782066c5a9873b041a22c45e290ab175a2b94510886b0bd217d4367844383d22c82211c43b177e07145e182e900e62f0440c830b08f2109a0e2c46f05d210ec5df84230a3a110c0e286bb101e114a221c51d0876110c5df467383f21cec1068d928a3b10ec5df80731782066c5a983d307da2a145be86730b2a1ecc40988190e3e0c4c2248b3b0d9e0dfc10685e91ab221aa211c423150a19cc2ca87b30d96112440c4423877a0714544880f185507162ca81c513ba204496c43bda29622544eb8a8885bb22d45e240a185460a7405080130a4214ac16e4167950a237422781e702cd0ba60398bc103362d4c174851d06ea0dfc1c08bc316d22cec5908423113e2f141de8718887f19d4566867307fa29921dec3130b1e20641afc3bd01490ba60398bc1205a2f1421f82e906be10ec6d28bbe887740b421d8bc4891f225436581e714e10d7e8168bc5080601cc5e0835f113e2da42478a850b2a1c62247c43b177e20fc5cf819b16a60c5c0398bc10b2e2e3c3ce85f7038a225438f864510d6288450f89e319a6301439a8bbd18622cec052848e8e6b01cc5e085f70e8e1d4c5dd8b3b041a3c22395c41915f10d7e0398bc10b1e1c62174c2e91c862f141af80731782186c408880f038a10fa38cc8b5177d0d7e1af861b205a2f1230dcbbf087701cc45a8bc086bf0d7c1748ac9178a10ec0398bc111622f0c221d14b1fa110fe4588bc286bf0c4c59d8443087e01cc5e0819b16a61b3436585e920762f0c1af842791622f121afc40300e62f046f7841d16d22df4702800512c228843958c3103f208b45de90911775066e0398bc1120a22c45e287a70c362efc0398bc1120a22c45e287cf0c362efc0398bc1120a22c45e28a3316d2183439b8427084a1c64564835f0e5625a4515819b0626110c59d86cd0e5e187e2f4886a833701cc5e0890511622f142128ac90c362efc21387191466183430f881910d617a40cd86c523362e7a1afc61b177e01cc5e0890511622f1439b84270e3228cc5b4823716760c4c1af88450c3e20645c78bbb0f161b4439a896113c635944238b9e8e6b186c5df8073178224144588bc514662da411b8b3b108a2eec368835f171e10745be831f004215642128ac9084e1c6420182210c1a03c453b835901f61d545d692df1a062c845cf810109021cd47ff475581e21eb42f884ad0b4a1d2e3fb886a8e6f186c5df8073178224144588bc514662da430688ad08f242ac33c830b175a187c3a58b210bea21ac50f8c05068e1cdc2f98237171e0d7c59d474b873a07a47944737975a2da40398bc101e22c845628e471c891cae0398bc101e2100c20e8e9d16f91c662c785950026469c652842506164a1a379c3130736113a345c72f0f9a2ef2333c7930a51187e38f861b177e01cc5e0881b1412389c8d38b8f03de1d1402981c71675186e4828073116e2f02308c5911c51183628e836f00e62f0445b88b1177e2f145198b6906f60de45908b3b03d21ab41898a450b0e469a28ec51d16a5181630b86048a3b01cc5e0838116420dd45b4837f167607a40398bc1116235fc6518bc4861f0c3c5e244a1a07e07f2209c44908960d0a110c4a11579066e0398bc10bee17ec5c781fd164102764218bab013a066c78c82208337327c3a58f5f09861c6417a8e310336179a110c625165a2d7c5ba8bb9107a2f8c2b282210a3a2582110cb75165a2ee4082814917c2326c91d8b5f187208842094565937e14766698d3120162224588441396ea2cb40a48be1020a17ec91d872b0aca0704345409d907a210c5d58b5f1a4205245f08b2d0bf6326c06b8bc50a3a2f8c3068985215a3fdc4d889bb068e246c8308b5f17562cb406b814917c217ec64d923b16ea2ee461c89cf020a027433d8221082616dc4c1460d829248ca28ec96119a642b428e46018546004a2fcc6d11a7a0b84477456f8a1e462c5b84553802a00ba065c31d01fe032c79c450f9072217c5b280151b110c26184833a89ff2cec1a68b46897331bc39444a1910645a43e7860087430e0406b8ddd1a2e0cec18d861507be13e20e3c58f0b2a4cfc8d38a45038e079c47a83a0891f2c847458b9f0b2e2e3c2fb85950f3a277432284a1091e2882250c38110d61ce4237448f971e2e7c669846108df20f45dd443d8c0e10f20e1c60b03d2070a1c5c1e907160f9c20b8450887b130c3a88d8f1aba04842f143ab8616200c23c43a7884a109c009843b1bbe4bb212ec6c30d5a188a110c31705bd07261208c6282cb)) (q (ReplayFast.packedGroup 6 0xd345398059002d016e1a68a73002e05e402d8003069a48cc29186290e19016e001834d14e6005c0b9863508d2283c9194017869a29cc02d805f197214bc00b405f80b614bc920864080b70d34539805b079e0a749208c3a80b70d34539805b232a149c62c865d1191016e1a68a7300b614b43bf872b07a1016e321834d14e6016c35892411191016e14e83cf059e1e1a00bd32d0afa0a7492682cf079a416c17b801680b305e43149232805f21f431840158bf616ec2de80d50fbd00360018bb51fc636ba001c83b000620e40178015085a2e92001c837107220d40018015001a1d3c6708b1d00b6016459b8047169e0df4041805f000a24f45d092b70e7a3794138408784c608fa006c7e90252154c140802f110618242a9805b09aa20e40a48ba5106e3cec0068caf010d0526216802e810f154c58e808300be00bc5a78005127a0f6418c8b0d0292214c02b805b044e2e9441b8f3b11822e8459b8361256e011c1be895304e229e447f82311e8212e40434129906a04a42a9817d050320e45d1417d80ae2c340a48553050219f42d1808300be00bc00289bf1c26016c26a84ad011a17a42ec80fb10724c1c0f483a902a620dc02a8c5502f90a0641c8b9c80b720e402d85531715016e58688371072016c41a8003002a3b2a113c08300be217c440887f00ae0d341874143869a015a097c1430501021e4a78f8a810720dc01780151072021c017801510722c340a4829f010604bc5d18cab0f9a1d3c23f8713044e1c52097c02f002a20d45868149107205f45d08b370e4e020c96b86fb14de143c42b883b00b62d3c00692b717160c5c1b8880d163a0f841ef8047025e1884534893b0202317c36380ae844f0bb48ad878883970bb442783cc81e7168c98f85d2810720e414f805707f620d441d81290006005459b8fc1256e072c1c984170106463c69c92a5029208b412a80fb01e62e7424f80551716089c39e83eb1ad6425458e930706fa011c7e6893f04e103ce0018015024603cc37241cb87f60a7c0e541b5836a01f21fdc8350006005404343a180be2e12187c14917c102ce05b80b285d30c7431342dd849e383c44f8be8853716dc4ec4035806a3e243554035a10a00d20e0ceeb159906f60de81c11f0505962e790eb0ec101ce2fe8cb680af01cc5e08165177e0b7414d87e700ad0a6e14d8bc500ae4214859429b82ca186a0e2c3911851066e4eb8a0e82cb015c0b2819b08462f0a0cdc80110061ecc5448a850cea079c22986cb05ee07542be801282cb01cc5e08057038a2e3c3618b3b0d160c3c32282e9178607145c786c30b2e066c5a981651442334c698800516fa0a6c1d0916b06220fa440e875d0aed0a6e1748bc300e62f040e28b8f0b2e187414d842687432e7c0398bc116760dfc2cb8b2100a23a2c6a985fb0b8620c471684731bba181c289820d0eba2eea0b2c2e9178601cc5e0819b16a607145c786c316760dfc2cb88b110d62f142f4816505362e7c2fd8b20861f0ba45e180731782066c5a981c5171e1b0c59d837f0b2e38a4590843f061e22c44358bc50bf605945cf430f88722ef421f81c5171e165c71482e917861b0c59d805703362d4c510800516fa0c3c1d08165031a3e640f083fa87432c840cd8b531d160e82187c2e9178601cc5e088b1061d0e860398bc1173e17ec5148ce5143e0d1c5138c41144234c40cd8b5306fe015c3dc80f114ee2eb471684fd148e01d4328865301fe1fb41d0443985d22f0c0398bc10872015a21fc1c5171e0ba45e186c31676015c0398bc10e5e2ef421cc7d5084d0ba60398bc103362d4c0e28b8f0d862cec1bf859705d2225471483d307da2c8441f8b7d173e0c642fd8d4d1a6228840fc846e85d301cc5e0819b16a607145c786c316760dfc2cb80570c8a19bc5668b9f07fa0c4440e871f0eba1d445dd8bbd087221ac2fd85ed16422eb40f492fb05d2114a21cc6d103362d4c106807317820dfc02b87b901e2288451388291882354c6e98b2119ea2da20e2c19b16a601cc5e081c517761ce42118bc308862ef4368854908722cec106843f0cde2e7c62e8c4b196110fe0cd8b53038a2eec21c8b3b041a110c03984d50eea108c5e1854917821ce444a89dd07a60fb42ca8b7d103a37fc2248d311fc2288430f4439838a108c5e185491776110c5de80731782066c5a9843f112a0f4c1f68b7d08720c643568b211a5e28846988335107e3a2a21cc1c508462f0c5dd8443177a10fc44a83ed13ba0c4c02b82f70aba159c21d84390b0e18360ea8436887f066c5a9807317821914337843f173e2c8424089d28acf159c02b455d80ae1f4444f454983362d4c0398bc106ea0dfc1c08b6916762c8471d81e9087e227c759843a88871f3402b443b9cae2772211c0731782109c3e7805687570c4c2ae42e985ee051a110cebf214a03f424541c580ae01cc5e0883d0f9e109c5e1405783362d4c0398bc105d210ec5df81c5178608841d5805716761e6c2218bbd0e5e14745c78423144200145be8e4d07921e0405083ca8a3b165c3ae8812888710ec5df83ab038a2f0c0398bc10e8e348c8d6842687572eec0cd8b5305d210ec5df81c517860eac2218b8f084628840398bc104421472221c22108762efc0e28bc305d201cc5e0819b16a624ac59d8443144214760028b7d084e22b498b84788887) (ReplayFast.packedGroup 6 0x26c635407f80fe011400f86bb085a1ac439c8b49193619bc1b7858d0fda0c4c710872b00262d8468781d50d5617243b286cb1f6616042ca8299150a12045b984f3000a266a3b2c42d198e17764588b728b9321a4216458d885a46a41a8c42d116a40945ba407f8cde0dbc96a807f062610b48d483511ba20bd21a8c42d15920bd645a86aa857b054c63386c8803f10b400f8c9a81df0d443b5831305ea03bc3eb8216825f1dac189809b0b1a2ccc077401f8cde10b415e836f003e04bc2c88167231646a215ecc9b003e04bc337861d06de172415e86aa8b93326c2128ac90e350af630e81e908aa0c3477e828b959a1b3a097c61d06de19bc02781e902aa32840e890550bba0a2c28582bd0d2e051c47a8307233e04ba145c66f06de16442c58013060e23d4097c28b050628e409742bd8c3a013c15e85110a1606a42e487650036336a2eec66f009e18741b781e91942074482a84bf0bba004c47a830722e60a2a00fcc9b0cde1fb497d801f11d60d423d9c3131cc21ecc5448a8502650dfe194837f0c8521d631389ac82ff192c0ae817f0b7521c632e863a90db191483b865c90cb4a948de836690c703dc31e485f80261f647b1485b8cfa3fa23a0c7410ed901ee03d80770c81216639e8f6690af1d1c46c48558cb6197c03e4853a0120e3c3af86c30756014c734807c909707843ec48498ebe10fa359c895159a1ad4359914b062215f444f8452907717a473d861e907305e4348863c906f163c34786ca906b4b04009482982ea075a3a6c59718d90ec63af831303c20ec42b94695a34e165496f43978bce0e5c2ef445d86e60e4a1cbc60b01f60e4c1b9835884c71174676869511b1024e1898263012509163a685130aba091412788d902460b6a0bfc397136100660bf801901c1208634a852f0025207e1be839287770eec1db815d0d7106060e7818090230584407c15d115d200e257847b22291fe64e489cb1fb60c943ad47f79c66179a3f6cc9b0d5a19ba3f4c58b0c3a1c6a212c66f084a0c1c3ef47e79afe328a3efc36f1cbe326a3eac3a508ae069c0a747d384aa019a0dfc4950025001e0df870705c223bc003878c8dc7051c804423f8a5a18ea030c82d047d0126030804888cf20bc23340a181e2028210fc727043d1abe41786e2822712b408946a58b3a47122f7c5ef0fa5017e57e805e865f1a5c197467780ee34aa312c6250d5d190631286768033189400c417f8c4a05fa0c1c625030514c63128530830318940c040578c82015a31dc63b00ad18f631e80568d4349bc02b40f781ee015a331c66300ad19ae33580568c6f18dc02b416d82da015a0b9c17300ad05e60bc80568cd319a402b46958d4a015a348c69500ad1a3e34880568cc31a3c02b465f8cc2015a32ec65f00ad196e32e80568a7b196c02b452d8a5a015a297c6a100ad147e28f80568a4f14bc02b44dd8a4e015a22ec01d0992410211fc82f047d0096012845c809314f402440a18e4a02820b8c85902e1136e26d84dc8f63216c6ed421f8012087a30cc7b11fe9022e1bc808a8a37186428d41138be2044a223c859088d09fe13f83fa82231d4408847d38b4223523e7c82310511f2e03c8d748f7f13d46d84073870601ca284c0251175056e3a2815a87470e8c2844001800220821c6c85307190d2e3a2834a804f009c3f642178eb2085a014c0290fbd1ed60a3921c883f107c8ab41c5913e0712260c75109811e9e3ac8d688eff215c68e47778bfa41923bac3871eb506966ef81a48edf1f5c43147678a8a1efa3aac39b23751246309849083cb185c0f242458e9a09123a7c07b2495125630384948e973c74187473f99e6109a007ca4f001d1cde8fc83d08e6b370c1fd4719996a0e82372cf0307f51b1e86983708d7722e41f046b1a49e0d3214cc29907991aae911830e8d1740dc1fd44f59d1a0c3a235c46b09e9190e3da843e8c7f1f6488043958c7e015a12ec64300ad046e80481470496046c1ca83688437086c60d400380060972337c003118919560018fca8ca3000c463433980060ce2020c00300810d5600183548c6b000c89d463180062542007c003001d188e0018dec8c3f000c67e41258006049230dc00310c90f0600183c08c13000c8bb45d380061cfa2dbc0031df1161e00192648aef000c96d45678006394a2aec0032475154e00192328a93000c909452380064802289c0032421143e001922a89a3000c91e44b98006439a24fc00323c911be00191ea88d3000c8654443800634da21fc003168510e60018a86875b000c1d6442d80062dc2213c00317b1108e001884887f7000c5ef43e180062e5a1e8c00317690f3e0018622879b000c5d343a980062d6a1c9c00316510dc60018bd286c3000c3b7434d80062f2a14fc0030eed0a1e00187748503000c5f24263850e0e9402940bb9d46168c05d8f33131227143164247848e1c4a073c00301ce0394424423f8da61b543e94227941e33320bec76b21f905263b5804f0c3a4142050c6d10b46294c2f884ad014104a64a186151e8e43ca054c5f1095a1d2a050c9cb11a5020e0018bb5172e2d6c2688bca80b7189c4a74017802e45a402d90892165017e3c180a10f01016e00b805b115245a202dc017015210748b440598f96171c5034017869a29cc00b805b01ee0a9402c8789152214b439540598006))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5400d84ce893b149c3c042bd8f2a083c37542918ea60c4c356904d070a1f64821869b2135070e1b086ac814f19bc0c080ab014e0ee20c0c54f077219bc1b78181093a174c18784bb0286013c0f4861d1cde070c15e90550352190434f85910e35070e30e81e91cde0a440e144bb8a9e174c1878181077219bc1b781e90a3612ec1838ece852306a414845d38a9e12741fd88b3084d162614e85439c361caa148c60f009e4424148449d8cde0ee40558181054f0c348188e290b222a120c0c0ab077219bc2ee85d30cd60c3454283ed107e060441e8767093906062ae86ab0a9e19bc1dc80ab061a0fb41d0887f0e6e162430583d10cfa07a48188a85107e0a64003840907a60ea418b836f107a0f040c086cb0a8637243c387b9051e290c45141818c1617a42ce81e9061a40c4542883f07da0ff41ff86b70302155c2ba85250c4a025c0ea81d308aa1d9415380c722de03243dc85bf10ce228a3b2caf124fe1dea2c4c3b9015607a4337830d20622a1441f83ed07fa0ffc1b786c90516150c2c4927b22c6004c57881d3029d1cde33783b901560c341f683fd150a40c4382c2f509ba458c02b863b039e141231bc29d249a1cac31b92cc8d3b14b4395466b8a9e174c2ae86ab0bba001c05583b90cd62a141fe83ed07421024818869d0d7720fc1e6469d874221fc21383710f760f8434e85430b124a9a34ec1e90d960a2c33c860b114632541e8466b8bba02ac1dc830d0cdd174e2a785dd084e050c055883f053216742a783e1000e0ea418b83b90cde20f418690250d62174c1f6903106e21b441d081c3205a22041e887b904a1177628085528b93393c2c686d70c4d163672787050e0608ec25545878c1603ba010c52d0cee0082291d06715fa1e04296852709ba1cac00984f3a32a06aa275c7c312250bd63f082f4884b14f411f4217884a1e02097c217013204ba186d331112a0c34566445d8f021c34212c4dd00f903be0a38c18814f03bc053439f9b920a2a1bac65d112902ae00383750155059e5af88b116b902ae1dc81670156283a074c649106d02ae1dc836f0cde03a43588167000e0ea418b845d06260a341af86ad265e1094177829909e6182c1e885e91bbe07a41fd83e1002e0fac1cf83a1000a266c4df85230d96160440580ab147601141b884eb09461c4a291c6790d6e3fa440d875306e113ce189932f1bbe109435681e9051a0f841af80170f163f8436486cf00fa46540ea858f10161f54527843711ea1574142917b025613cc33083710b3a1b443928ffe85df377c0f486170ae23cdc367807d232a075440080ed149e10dc2e582ef1af511761b7866f077203a40b38313051a11cc1e081e9265e185c21285711bbe42fc03e42cd81da283a146c04f0ed602ac166828c8773001c64d845d07510cae34b832a86ab07a430583b882cf148c337850106aa059a282c50500250d5630583548a0b0a8468043b98f560ee21aac1e90aa610941dc41678a02157435580e90a46188c2a783e1000e0ea418b84270d621e2c337836f07a2154c282842503d20ee456685e90c2e0d5414c83c11ffe1b4c36a87a900d6059c22b840305f6161c4df8a0b147e15bc3e188a30ffa19e42c0848e8b0f278c6698e7d1e0115be793856b1df63f3433c8faf0c7515ae08481070081148e1b7866f01d2148c02781e90c3a10943548133266e0af2291c66f009e153c1b7861d0a4604ce0f48a7100d604cc4468d0b060e051c15e450590fe21f41d08a7100d6078c33585048a9f0dd4003450582e637140d680df0a4e015a1dccacd05161f2c2a7807c81d3001c074837586ea11021b9ce3d076503a63cd87a301d2154a148c60f18d103a641e80e90b0e19bc1b7829106261ebc882429181d2161c00383a906e60e4c337836f03d211540d2830700262b248a186cb03ef153c2cc40e98f16001c337855901d2050c2208375062e0dcc1c9883d002e0fec34e87e907c2109479b82990b3a19243f288ad080610741d083d9111628dc51889b518fa0ee41db816302c20a3c282871b25be17a41e8849f1b2a16ec4b7890108ea07dc2848291008114162b58788884b0c34167933081d31e6c6604007800e2dbc074842485eb14b43c040e9885a177444b866f000e2dbc189842d1692326c1b78e6d03d20d849974007800e20f42b7402190aa007e296868f0c75001e21680e923520bd42828b73085a03a48d480210d62007c35d8c9b0cde0dbc0f4883f204a4cc42288299061a10742fb8acd223e001c5b04505885a03a48d488830add10965278b7481d310b464d836f00423194337407f89ba18ea010c42d1692326c337807f01d22dbc3a98b6d1cda07a401086ab06c217721d3c8b108590d8654283ff07da2a2481885951f423334701843a8043326c0f48425159200842c783a70d9503a603f801f0fde0d441b0407f885a1ac403f80e92352462c1f6911f16c240c400f86bb085a001c2fb883f16c9001e2e48b6d0da2007c35d842d0e72001c2c68736800f2db400f86bb085a2d241c080f10cde09842568505139609446e0887713de1ef400345058b9a20fc28245c9910221fc965458d885a326c0e182f481d301fc5b6842d193619bc2c680e90f6516363378313085a2d2464d8b731cda07a4710802111621aaa03fc42d193607a4216866f00fe0c1c3ef84f3812e) (q (ReplayFast.packedGroup 6 0x288466986b1099a30144e48d3113c60c5c07889cb21f61b4c030820f0f220ccc19b91550de20f542dc86270ad224844d2867b07311ece3a5886b144e346c5108d3119a6278c54784d511060fd45c48ef702da0bc427f820d1f023ba46f086570a72205c11788e31e351b9e3c586e71b4222523d1c8b500450b8e2ce8e64804701244208007107e2f745d28bc916de47d45d98b59062e0b8c011865505e213bc3d1835b03a6450a277c3ed083622541e5816b14e1008e33e887d062e2a0c26a80f110d6008c5108a1f017e278c6698d31139630141a383ed0d6213343699071081e225403084ef0f16083c35786f085c72f241fa8b8300461954178816d8d2201fc31e89dd02da29c2011ca8309aa03c44358a21144e287c6988a1b1a36301475f8e0101f6041c59386df06b623844a68b41004608347748f8a80932104003883f01e2220c311886b1442289c4f18cd3133e0b8c5478bab17ba2dd45dc8f19179e2d7c2178b9b062e36742df901b032a034402481390eae272c374878b0f22225432b83ed06c10b8e420883f116a0b8a207c1071f990b8e003862310d6287c1a38c0518ee289c4cf8a211a62334c4f180f115062e945e48b6f23ea2ecc5ac8b95062e12047938d9d0b7e406c0ca80d100921ebc43e867d20e22bb436f8603081e0b8c45147af9506220c1fa86571706083c1ea83328f472f745b78b8317662c9c20486f68f13372c6d745458a8a14c20a8ccd302a23cbc46147878f1e120c60084cc8ef723046b68b788ad3334c7978cd30b3a16ec23d8ffb1186054202cc56900b105462ce8cd302a119a62d0859f144e310451089e309f201c44c886f518ba087a0a8c9c90b7a05447ed407f8cd201fa3b5c20f0a111d9638f8cbd0ca91cde06880488e373fec26686aa8e1717b42fb8bb9087a2e6a35bc86b207228843228d311f5a2252358c59d0c9643ba355c645159a21b42dd82a908f6142234fc65d0cc212a431e92f5013e1a7a162c5f705891a7e2e785e70c1637ca335cb6316ce216c5b2456190fa1a042b0862a8b9f19842ef42438b9e19ac121468d982e174c335c7e3028d174e261871c8487173c1218c168b9f130c7b1866a8433181c38f82810986086207bc5d30f5603da033c759049e019a245c3cd07a2166c268848a815b180c2e78529015a120c885466f8986367c335c1471ef5183e36985088b57142419b43f38cf2331207bc65d0952174c330863d047e149c1f9829d02f2004c07b83c905ee499a196c9e319a6272c1968c5c8977142432b8f1687eb197425d85ab0d221a3c775821700260fd40b982148bbb1b4478f84ad0fe517662ce802c8ba72b3433084a90c7a13740b9807c8b571f8c3f085ab0b931a4400944bb8cba16ac77584ba8b571f8c3f0854f802605e431e454390fe20aa266c59d09063dfa10bca71042d12ee32e887109ba149c8c9807d10c605cc6e244b3a4e201f2254c66110e1122e6aa83928113176c0448a050b910ba618d82e8877f0c64394875b128e25f429c429b85361a321dcc78f1b050e5e26e80570037006c0bc862886c322044154349895219ec4f642cb830606b2160c8b110d62d741c08b2a854b07a430b85708533105c0f490270c2e3f7c2b8831120d24bc2148c03b1c3a409a142c4390bb6010426689951eee1c2c39884b2850710b444b855d07420ce48a241a38b6627520c0c58f183a316415281a307d615d480686ca803b007460e8c5900f214c20b2c65b10aa469c18887a10412115a055c283050a1dac02940a787ce0bd4833872b002605e41e5401b82e6127460e80f6800f029c0a1801b093e153c1e88181000e0ea418b80ab077219bc1b781e90d86319435683e106c2005c0b2864510aa197c29e82cb05820a642f5859b0522365c3c38a7d2462110c75a834c852311cc75a83c082cb153c0c0836f0cde0ee463281e9014e050c356836107f60ea41489195074200144f789bf13363e8405586c307c21aac00d849f07a21fbc096800704c20e5c533904d15d20dc438f86b1095a34f436882e106920e3424e849b02ca17a42f586c9079a1a442e5926701c505960b286870bad0e5e2a7818106de19bc1dc8c6503d2029c0a186ad06c20fec1d48291232a0e840028a3f1f42005c20186ab0036127c3dc82f71146004c33c81cd0c790a4632d91d5106e1caa053c54f0302029c03683fa814f153c05383a1030202ac1dc866f06de319435683bf0a85029e2a7801b07a219bc05580070752060424f8879149e1aac33e85a3000a26fc4f78a3f0812228c3dc892b14ce413457483e106e21c7c35884ad0da21c1c1a485d88037060452780a70cde060418980070a9e0ea418b80ab07720dbc355855d00da005c1fd829106e2319435683d30806006c358825f103216542c79195074200144b08385093a19842678396870b0f8439286d107520e8400289ef071a258420185cd062e10e40968385097625cc480848b010a1f1c2c6448b8b521734096848b035e4484009448b8916176c8a0890f021912ee1d483a1000a27bc1c689610872143c8418161051e16343c287c70a62176c22c890f091604348a043858b56058c46d425f8c161ab463283130c521f44821869b08360bac2f292df23aa28e412f88050509006e30586ad03d20a44189875f15d2210c23683850c52410c0a382eb0bca) (ReplayFast.packedGroup 6 0x8c45a82b0851709ac3f0858b1dd60a2a084c023107e086445a810884d71cac8d0907f159a177210cc83f0bd2028c26881ed809e0a9c1d2813282132e9439f85f703da2e52011c83d0045018633e8fcd21ca228a024c1b30dde3e92015c96311fa1dfc6408e1e804720fc0118841037a01245d58bcf16be01845eb802b193a02b4596886b01ae28844f18cd31a6221b46f18081112a2e2408e878b1dee04242d08768805701245e7806117ae1b444208b5f17ba20fc5d58a8f004606f40788883000e13fc5ba886b0b3a1e1c18b8a211396278c6698d3106c222040bd86b107da164c4bf802b07ca1da430c878b04d5018641f804917562104011815f0b3a018464e82dd0486245a030c02302be08641b08061159a22342c491a0843320fc0248bab0046057c4208b5f037a001c4358a2119a61ac45e784cd1a62278c5ba83170b3a2f7454780f11ff6272c355806102de10bc357888f0eb23cbc1a88b4682df08642df4061907e01245d5802302be21045af81bd000e21ac5108cd30d622f3c2668a271a3634c44f18b75062e2f745478883075e0fb427788950f1601845a3820d22aa37841998f01056501865d5815f0b3a21045af82f106aa10bc7be8b2c809301840b78023107e16641ad88b5009102061f68417018a41fc44a838f049a0cb2024cc9d037a21045ac8bd1164e020436880d710d62884669886d009216743e7816d01b20834009841f168101264208b59193a2c9c06b81bd010221ac5108cd310da03dc0788a1b00922e0c24a841720fe1776277860086b720fc1ad459981ee06f442080f1000e21ac510835b09fe167445a856996de2d645e88503862e3a9a27fc65d0952198406c863d09ba149c7d783999be6244207bc87d01ee150a0b7c0610046057c420883f02de327416e824306b6167445a8aad16b10d6e45a8ba482df06f445a816e85131d644474219827203443ab416f82de2e920dec2190c4505be0af859d16de21045ac831710fa001c078886b1442287c66990fb180a1334355816f0b620d5c07d822d0d1a2e5424085bf0192035c59381e90c16448c0a6416f96de100c2048b8307da0f2427783cb112a39341518a71028e140c048415f8cba12a433080d909ba3dec2cc8a85091d02b6647838102362cb2040c38106fe046c593402b910603448aa8335056e0f92011c83f01e2008c140884100562eac5ee8bb91e322f3c5eb8b5f0da202b4040811d0212323c1c0841f165a359c00980d906c2272c47f899b13de27842ee8b9b054e162c4468e2882131b44078886b1442278c69889cb06c219740b680d90026107c27f820d096e1b9c37640ad8da22d7c54780f116ea001c18b912b1442289c50f89e319a634c44e58c41180a0d1c0bd869302de325c0568109037a16c2015c023107e22d40158081108203c45e491f517662d645e886d11706286c4df8a2119320dfc1c0841f164e359c00980d91c3e3f348f680fb06b5036632e801e81030fb420b8a49018a41fc7268391071e0a8c12d86a68057210445a8281000e21ac51089e300ba34c46698a1f01e2220c5d28bc916de47d45d98b5917a20c5c36888ff230621f42a1869307da0dd43c586e902be120c32b4023907e2104011808117ba2ee478c8b5f051200ac1b78c8f0702093c0338be9165a108444f81e9185a1fac2bc856d1f561b2c54e8acc80572e245e7873316be2eac078886b144228a44f18cd31a62036477b84cd00562d1c106915506a10a2620b91a1159a0a221a8cd3116be2a3c0788b89023a0d84774839913950a2652480c506a20e446dd402b93c62d7c5e78bab151e0e3c0158067067a2e2408e8361085e03ec2b489ca81b31ccc5af8a8f110619741fa816d1712047406c8ef709fe08347c08ee922aa195c27c90390eae1b9c37540818046210441f8081051222d41b780f1174a2f245d98b590cfa0dfc1c0824f00ce2fa45938b950842227c0f484810fd615e42b684a30ceb1b2c32291148513020441f80231082018445a82888ad323c43ab8138851321f417180f1174a2ecc5ac8289144215a4669871a85130b1414487a7172915a654180f11442287c6698d31068e13343588fcd01f60cf45a0820d22aa0d445c18a1b1dd20e663ab84f886a30cf41f684172342225492d8315065b30ac538408180462104040865d02da03641bf8440810301840118841107e22d404040d9871e093c19e8be9083e1fac44f891f047d020632e80f115062e948fa8bb316b20fd40b68b830a8630b418c876510d628844f18cd31a6243ec4e58ef70da602045ca87a716820834774833722aa205c01485090a823bba040c3f5170621ac5108d311dee289c4cf8cd313c60c642409039203616fc39b87ae809303c43118b9510d612041968a208047210441f80f11106001c01186450cba2b3417182a900922a3c5d58bdd16ea2ee45e78b5f0e660c5c4358a472072288406c80d1090600a430c85931ff625fc44083e4809320fc011865d159a19d48188645108201241a88b6e80930aa4538804900c322d45e44049800e22d443e80f1174a2ecc5ac8a7501022c9c18686550512291c81c8a2101b243ec01440239082001c41f804900461e8c5478bab16ea2ee478c8bcf16be1d2c4358a2113c61ecc030882706c20fb4277889505e21e2c4268b4680c321ac50f834720e2))) (q (q (ReplayFast.packedGroup 6 0x7e45108cd31a6243ec50d84cd1dd2183c19b40679a6228840fc405d8f761b443d84043810e010c289902508dd010e41e88410272010c02e80f71baa01b441f8a4f001e019c14440f78386010a02ec13901ee225c0218087107e21043ce8279000e01745e38ba317622db45ab85ed1baa070c7878b9310fa21ac5768a2100ce04ca02ec13900862104003883f04f21e7407b80871baa0864787886b1442287c4f1834700ba070c33581ed03ef09ac97b858f0fa2452a0f6c2e310fa287c6028a21000e447c05f877b13961dfc45f823b0cfa1f6a0e1c79d0cba0dd4344816d07fe18a410b41398492010a08dc17b0c5103de036804280cf07a40e180a4808720f4011804300ce3e441874067907e008c1e6808700460f442cd842700ce0dc43dd8043071e0d343688281108203141d483a10a86286c4f78a3f015e08b46938403113e228c33e80d88087008c07b883f010e008c1a68067050201fc21683710da22104003813910820ea418b83d1079a166c1c984d1020a03cc06c826b0742150c02140f390fa03ca03fc02306e20f4421383e1107e0f3403f80f78a020c3a03fc5eb0b3612b436887bb2472362c1c4878b0cf2197403f89dc80cf03dc1c78067004603dc08d81e907c2093c1c79025061e021c1e8883f079a0f042f58d271ace227c3f580d92556128c2b6867d0ce9046e01180f7010e187c1c9824f204a0c3c42083a907a220fc1e683c12036349c19e89b1113e03ec1a38fcd01b103de07b811b027318740f6411b8c4603dc1d281e900460d3441f83c10236197406c816d00260c1c22b845500d644d208dc02307c2021c1e8883f079a17ac2cd8841075210b418b9025061e109c43e867d023623ec47f8fff236630d44d8878f0f22129462e85bf040e142208dc08700460f44812830f0cfa21f41f0883f079a17ac2cd83a503d221041d4842d062e001c21386d50da6046c1f6826b08a20c342ac87e108061ea44468a5b1482228c3e1856f0ad630ba08dc08700460f44187867d10fa0f842f5859b074a07a42168439084e0e84204817f02364cc4228830d060e3e840fb888d145a10da08dc6d30daa166c18b83d3150a3e3480b85330eae142409c820f13d6090480140f7804610b442080070752021c07b839310820ea42168317000e4094187808707a220fc1e684d101ae166c178809904d60e84700840912c21e24669867d10da05b207bc02307a20e4c30f80f681e719f407940f7820a4094187883f079a0f0480d89b1180a0d1c7008fcd07ea0e82043c08701ee0f1416e855c81ef15241e38576810f210441e8087023620fc07b411b83d20d7c1d2860b198e3f844ee40f7810e375408d831300da293c124869f01ee0a265af8b9b175610bc59685d917ad09263ce8313071e107c0bd8629037b004c2c7881882f70784210845481ef03dc0368f0f0f3a186c003886b1442278c02e813302f618a440c87810b2a163c298809f13ba4c0c35e85e282f7186c036800710d6287c6028a271882288407b879d0132078434d826b0876447c05f90311396114c2ce85a908062e2c5b28ba3163a3a741c68220826734c46698007105a20bc91688c10266035c19a886d2115046e13c808682131cac2294087908220f40118501061e0ea41a6883f01ee06f41e6810902be0b742ce8007085a0c5c144860902360e4c30d808701ae16fc4d889b7137623fc61a82410dc2414a08dc28903d20d54305830d21822a141fe8c2d073d021e011883f079a06f4084828907c2140418780f7069a0ea416e842d062e057c8008609000e167437d842708720e4c30d80d7202e16fc47989b1136e301461a8a0d214a046c13583a11d7e021c07e804f09d5046e04d8e0f099608b41248c151289021e10783d70efe3afc04380fd0ffa1d5c2c184f88213008c41f83cd0a020c3c07b834d07520dc40bd838f0236107c0628393054e0e8406b810907c2337c2ce865d02da036400941098c0e04220bdc023069a0dc436884270a020c3c3dd883f079a06f407b83a9000e10b427f83170b3a272c4c488fb106627bc66e8c3504822934727817b094612541f0860920020ee4253878b0a1216fc19a861b07a60c3224ac0f70b5e125433c826b050513be0b992cc80471404011435b873a078c075815486a30e047e3432d913e2192165c6370a5a19da159c89f18510ac60648754838320840e0423f8c8a18f210dc52704b9070611f854e81df027c31d404f8dbe1ba2011c83d009e008c41f8bab0bf617b45968bb9193a013c011883f175617b45dc85fb165a17dc5cd84a116be07a45ee8bcf0e6617a40788b7503da125407781c120622b344468305226a114a0e0c49501de025c0f481c1168e18443648a8513ba19843c58a7104520d842ce8f150da22f5c2618331185a3a240a282cb0435013e41e804f004620fc1588c9d116a1cfa153c5e909a2186c084cd49037d013e08480230566013c45a82a6838309ac34b906f03821b22153c0f709fe20fc42080f117922dbc5e88b41174a2d6436885f70b3a0c5c5ca8833092a25a4135803d017d013e01188b5009d04ce5928b23162a140c58b404f907e17a45d2873f0bee0e945ca804f02660a9a084c02302120acc45a85e9065620fc5d2873f0bee07a40778b950fc6130c2e98e892566213c173878300d6114a159c83f0563) (ReplayFast.packedGroup 6 0xe4c033802b0046010c2a48e810aed019e81280230aba03c402e8393193a144a02ec02301e21aec01180f10752010c21f834d10461b741f085010a92008c280855d0486144a015c02301e201b2011c83d108220fc0218067004610fc1d4802b06de001c1be839303d20174035822880bb359c64e8087018a008c1a680430caa22544ee83fd0c220a7c03f87d3185a091c8b1402b80ce008c1a683cd0752010c32a802b010210b402e859b07a2057c27f405d8046036413583a1063219740b6801305a614041878543008610fc213805d06e2057c1e880bf0f163c5436a86d301a2301407c8ebf0d0a15aa068c6d30daa0c6410689e112a63e0476385aa817f19740b68c2d01b2004c13589dd24e21c12040c02301b209ac1d083190cba05b40098043087e08341e6889f017e0e4c0408ddd105a166c4ac83d1186a12a437584dd0f16277205fc391204e0b9c1b2408181b2227c011826b07420c64280830f0a8619740b68013008610fc10683cd0726035c6ee86dd12a6256c1f0834711fe3394368837102be30b492d83d109a2451c7b180fb09f601d2015c0670046140418783cd0b3a21f401583a104d60204566888d053a386a040c3ed00461404187834d0752010c21f8655084e020444a842d14e21eac18b805d03ce31141b883ad017e187414540bf84d61f841f6889514e2079c02187ab188a0a7c23487b70ada123a015c06700461404187887d079a16741a683a9008610fc32a8427063200ac566888d055203442f480bf085a01741b880ff01ee04e41e840f7885a0c641d7887d0b3a083433e80f70daa1b4c07c89e112a63e042d540ff8bd22b34818804309a2186c1d68bf90d6a0b940a340bf959a40c40118501061e21f41e6859d008610fc10680870c360a9c05f8305201d03464468acd0632010c0118501061e21f42ce843f041a109c0688393010e10b402e837101fe0f4430581398656161c3f1927081ff10b41d7887d0b3a010c21f867d01ee1b5436980f913c226c47c086aa81f3102463b8c0511463afc3e187c10ad503de2168f150fe20a0a068c0d71bba335c4364087911a40c402181e90722115c228824d1c36227a015c06700460ea418c83af0a020c3c43e83cd0b3a0d34021843f041a1954213808700d61ea453887ab03ce311401585e90f96342c367858b017e10b41d6805d01a20dc419884c31be2051c0a292b3035a34040c18530817f0f341c8839309a237741218953239e0dc2015c08714e2079c035804300ce1eac622822b030a1ea43c5802307520c641d78501061e21f41e6859d069a10fc1068655084e02fc21683ad1e2a017436a86d306e200ac30587cb1a160cc42618df1028e051495988cd035a060c944402b80460c3c204887d0b3a0d340218655084e0f4433e80d1053e0f840158f011482278445183470f8615ba068c0431c5218742c58d0b0c4a025c18a8c0e817f0c6443e83cd0b3a083421c83910726377436e895912a60f8461a8a0d068e239447f84b71dde0dc412183d10916387c7e680ff0dbe00a44c984eb05fe121c2ad87fc810f019c01183a906321404187887d079a16741a68043087e083421c8655084e22544ee83d307fe14cc199895912a6256c61a8c0518fa0d1c4c388e511fe337436886d306e2021c05f80d1085a1dfc75f8e19045a03ec3ad868d1eaa0f82068c243193a186a05fc3cd07a213442f5861107c1021e1a686d106e214cc1e6859d075210e4358816f08e60f04308859101f2155c28a85210a4a021c21684091d7e12e407d8ce8810f090c44f83d10cfa3f3401780fb02ae384406340678086293c3ce81c300da07dc043813900ce2cf45a38b2f166e3dac2ce80bf0c8a40c456682171aa60c44589820908a644d421b80f7181e2ce497d8c33207102fe0e1859d03ee02fc1b0806d0f3a22544ee81ed07a614cc2f4886b144234c487d8a1b1bfe0cd4369876a80cf04e4527806d010e07dc05f81c30f3a019c5aa8ba1179e1674068864520622b3410b8d5305520c445b58b230412114c89a843701ee303c5d792fb0bda40e45238b9110d611f423a8a1f0a123014117877e81a3293c5e7813903ee02fc03681c30f3a22544ee81ed07a614cc2f480d110d504e603680430e3e125c8c440d18bd2167418c8a7b1442287c6698d3114360d1c3588dff1dd20cd46a685390406034459186270c16119470f8bae810f010c1bf813916bd019e036873b03ee02fc0e1879d149e021c2208bab041a019c2ce864520622b3410b8d5306222cb41048453226a10dc07b8c0f17724bec2f6842f0d6d021e03681f7017e070c3ce8a4f00861104043820d14de019c8188acd0622082422b8453080644d410b8b651f4210dc1d68587181e04b497d82e30166028c0fc40b38632288450f8d31180a37fc19b83d70166037448187571435085e566831120621e741048453042e1acc21086bd0c520ef2033c1f7017e0c64106806d0f3a22540f683d30bd2019c19941f78f3a07da043c06d0882070c3ce8a4f00860ebc18c80870bd207b48188acd0622082422b8453226a085c7d08437075a161c60792fb0145085e35986cd0b1e227a0f6c79d112a27742ca8fe10d8a0784608844921ba004a09cc04306de0dfc5f741338e56004c0f0845081ef07a43058587028e163c83783bc810f08342ce873b10fa)) (q (ReplayFast.packedGroup 6 0x2d1454585ad13c634c425b8f510a7e0cfc418831716e6105c0698c99144e287c6208347012e020444c92608167008c5a280b312c2288401e8c9916e617a40698bb71a9218a4071814d81fe466c06e40e3804601545cc8f951a5e2caa06ec5971e9603fa069c0230be217d45cc8b2b017b4bec01d829122d6227c3d0831121b902ce0118a8b13c634c425b8f511dd237fc29f83d70ee1025e368843309fa21ca040c023176e0c5c5b98473151616b426a8613052221cc0288b2b08b2116c97e85f51c3e134c72d842480b7008c02d8bcd116240945e7405b804602fc81285530f9a016c41287530626299c495800f1036283c3d088b1048e163c0f38081173249645db87390be221ac50f8c0524920294032c2ef0d59016e01190250aa61f3405f80370786015403288b116be2d1c5cd809717121c348b580bd17720cbc02d85fd01662cb202dc0230bfe08344588a8f0aa61fbc0fc8a21144e278c6988d1b21e6034c36a900307a60f7c0d1805b1659034e0fc8a211a62278c10686730dda221c18440bd804640942a987cd11622e24386916b041a2a3c3f785f103f2288451389e31a62346c87980bd105e1b54801833707be221c064805b1dde2cb423982ba817b008c00b85f103f228844e48d3113c622c45c4820d0aa61f3433986ed1de61e2c44288870f2a06143c083330676168c28a831b063a18bc0c48024812f008c81288b1151e154c3f780f1000a28840fc87770bd217c45968bb903d237641978b750b0e0b4c04b882d0daa02f429e86611f6502f60118017204a2ee41978553054a08345528959186a43cc2f48957146e254c4c38c7d000a24f41ec8a8f0f9a02f4777888b08e6139432282710b9608b407680f50a622ffa05ec017110a1e543c9875b1eba18b431784070ac60a6a04bc017041a2a944ac8c3521e6254c63e8005127a0f6418c86eb0dda23fc3ca84e504e23e2c117894b1286185405e8f4e80cb008c81280bf16ba4954011868b168a154c5f187ef0f9a00dc5cc805501ba0cbc2ff8097170e1c348b581c100ca1ddc59580b3854a0642032ca21144e278c69889c91a3643cc03286eb1dde20bc23988f680cb008c5c38a8b0496019419f4097804617fc19787cd063202cc2fe8b2b03d20a946ec858716e6025c18580d312c234c46ff833707a60324229814d09ee23d42e580f519d614f4298850481a70cbc2c380970bfe1f343bf8ebf045a03ec07a80c5029a079429880e3141e0a843c240b380460ebc2ff87ef151603c42d681f91442289c4f18d311a3643cc77480d3105a1b5402d8b2b03d237645b992590165016e0238d1700b63e2a06ec02317321f342d68bb70be207e45108a27143e278c6988d1b068e43cc0cb8b870e1a45ac0fb882f20060cdc1e980c901ba060c50781732435037601181930be220b479386d5151603c433e8fcd1e861d5c481897701ba0f9474782fd000107de2f881f9143e0d1c5138d1b1442278c33986ed01a61e2c15a818304ea136470f419780462e645db85f103f2287c1a38a271a36288469887ef15161bec18c8ee9066e03240cb853d01a620b40fb8b2b0c2e07a41528fb31fbe172c0a68691258a126a0fbc5f11e4e0d2c7478d5505aa1d8a069c1f91442278c33986ed0a7e034a0cbc0170be207e450f834718ee289c68d80f10cfa168c5298f431e4e1b7c3608a0111463c1c3e440378c2600da0c8d195034500de3a8859703ee08ac8b582cf0592206c3ec81e1006d034e0118a8b0fde16b45108a291a6233940cb877105122dcc0c8853d01a6080c2fe8b2a85130c5c1a98193066509e617884311b7109ae0a385de849f19f438b41c1830607043cf8a0f08320a8c277424b80462a2c18b82e916e6253c86a8b2b008e3a3c15a8f8a84931b147d986c9099216540f3849b1fb2172a069c0230a7a080c0698b2b1b7e011c58242478bfe1d4c6ae87cd18f634ec66a8cff028e047c2f042438ea61e2c3e6904c845306ac00941bb8ea6184c2cb8d73191a08a433741a383d24b042c340b5a62e051a032c01700ca14fc2a085370dda414c41686d50da606ec3178921016a189a0cbc0231516065c0d14191802e008c5148ce51442272469880d306760cdc0c58191106218b4039867d1fa5034e01180c901a62cac30b8fde84571d440fb85971e7e45aa0cbc195032e0cea0d1c1a30cb108a6653811f0fb108662c7821783ce0202101c39103d2185c644883703be004a0fbc7510c2600ec93180510fb2130471381ed8616004a0e1c6a103ad06f62cb8751102505160118634825f1e9c0a2812e835b00ac029824f0c7e10843ff41858f16060e3e6852282f30c4c495838f02f602ac1258e99028e438a0b7c1450d8505b6527830e82cf005c645415f8c5224aa0a2c313074a0a3209cc7a110a901a603484f9135e18542c28477094e13a200dc173141e006a08dc1e919121b8a084c8b117ad03fe303859725ea1b3c608814681f30c4c1c7817b015618a412581bc81ef046c49540e987b22a94204895708cd036632280e881a322c400740c58cc2178205fc0230845021e3308f7a81030fac084407f979a01b64588bce80d71f343a885971c4e11fc55a830b00fa21540f389d7106e1722033c1791072401c42a405d8046059a021c8b116bd00ae18987531a59005e00b8023908220f401180f100ba) (ReplayFast.packedGroup 6 0x80e0118be283ef008c5cc41ed80462eda0e0c0230801068e00b83b68323008c5e64189802e222a0b9c0231689016e0118b868023016c00d872b0a5e004203fc7950ccd00260118009179a01fc45b8bc880ff293c03f40f98d86466c02140e38036016c34e8056815f14f42ff81730cc21b243628fb31f32079c2c78415099e22942e5407f8046002403f405b80b6006c8ca83ca80b7198c3cf8396804b006c1e582150e562084008c52d04b9002601280bf00b6002422080110e4603c4057818901c61a642ff8d030bbe40d407d84a301f225844f78d3d1a8208b43dc88b7151a22b45b784030b6103e600288b71705038e0c480af0012009405f805b0022038c5108c99116e2ecc17c85f103d203e45ca418980121aa400b80af004a016c004844100221b44391814301e2038c5108c99116e2d045d982f9041a168c7408b6f062e37da071c0af0012009402d8143213e038c2d191c081c7005c07888b70ad102be0048025017e016c220801101c602bc354801700461b44391814301e22edc2d18a5313962e645108c990bea2cac0f480f98fce146a057c0230882038c5ed8143168a495405785a30d522eda071c023062e427c5b940af802e008c36880f11396427c5b982370e41009652780088023008c52786c68013008c2a98009004a016c05f83130322068c5af80110a7a010c5cd80e3177217c464c8a21144e00146208b891e3e20e400d87b90311004600b81a316be2a3c0c886d10e460094189800901e202fc0088961144232642f480af177202045cd8d2f165a181405281e9054a1ab404b8b75223e0f4c2018b890b620d5c07d8239236e1f54064807d066a0aa44ac8953186a31f447f8ef30b520efa008ca8f0da21c8c18980f113c634c40028b89012e2cb40e08bb90bfe02040698b9b1a5e3bcc2fe8a27143e267c07c82bd002103e65968e6321ea0c5c10080f916e9004600b86d10fde14e40088ffb13960c74174806908ee129c28b88f8838317d40e08c98802334c44f180108383005c50f8347144e310436887230626098407885a30bea23fc7fd8c970cfe0c5c5ba85f9071e12b40bd815f82be2e6a0d1c8b10011065e40c85070b2a0a8c8ca83c8832717c404641918012016c08441898c7a015c8ac868f09ba42f2069c5ff141e19c40f383eb016a1b22008c729040e004437680c908e64b742e585070cda034a0b7c5ff083e09aa077c5971256366c17940af8bea17c4596816f1735025e05282a523290026011802500b602fc5ae8bd517c6154c04b85ff01022e6400489ef13ee31046988969144e34bc5958605014a1ab45b983d308060c5c2d8833501f603248db4009804602fc02d80970102038c5ea86d10e4603c400487c705c202bc251823b030a2dca071c53d0cc203bc0b94009804602fc04b80811732016c5ea87230da20e3445a8b5d04c203c40c8897101c629044b18a23031234bc0578b2b0012181405282a50d5a2dcc1e99195080616c45c381b91c31064601180170bfe1b4454580f112c228846978b2b0c0a029415286ad16e60f4c8ca8403062e16c45c3835701f608e48db80c9066a254c63e819111fd038e0118017017e025c0408b9900b62f5439186d1071a22d45ae8a8b01e234c44b880e3031225a45158d2f1656181405282a516e60f4c8ca831706662e1c4e58207032318cc70c40e38e46098407880af045a038c0044189804634c44f180bf012e02045cc805b17aa1c8c368838d0bfe22d45ae826101e21ee444d81891a7a08b4004818316e60c5c85285b1165603ec0528e2b236d060e05f808106260e3c30281850156027c1008a3d1f6a316a004c01701e2176c0c189370012360418b823c8313008c2518701030a479c5b941858bfe177c0a38c111afd060e01180171a62278c3688723151603c42e385db13fe0ba44e591830e52081c3cc8c5a812f008c02d8bd50da21c8c54580f1017e2edc04b81831932289c50f8c41180a0d1c86891111a7a387c44c889b045a14f42eb85d101f620c42d287ad16e60b6c00f889e8307008c2fa85f1165605bc5cc41738bfe173a071c01700461a0c45184030822349c5b940978046128c02d8bd50da21c8c05f8bb725de184c2cb86c302de0bcc3c58b2b08e617d43748c4b1931020607f919b0d85010e309892b24c618a2012c02300b602fc8c480810086154c4588bd7168e1b44012893d13de288464c85e9012e2ee4071814d00aa2e6c6978b2d1f2a2dd43df84df0c41038e3dc86291ba635245ba40978be217d45cd8b2d0b2e4bec01d916b0f423f5c3dc86291ba607541488b74804b008c00b88b1168e08345eb855313c634c44e48005096e3d5c7a88b890f1622144438793012e0ccc6df8831062e0c6c18e8b75004a1fd487a8679165a4bec02a8298812f14f404b8839050e02ce3148813102a163c0f640438086020204bc53d10723e640c6868f1822004a040c02300b6462405f8b5d17aa2d1492a8be30da2154c45a80b3170e020404b89ef1442326406e8b9901c62dcc8f884d71fd5037607f916b0cda1e8418880dd01a708242b98628812f008c2ff8b87168a2f5454589e31a6212dc7a8878b0a7e0cfc18b8b731a9218a457e80dd0f6a0a1c5bd408180462f543688b45176e02044b089ef144232640698b73062e3942040c023176e2f5445a80b3170e)))) (q (q (q (ReplayFast.packedGroup 6 0xe4407681df1912283c03e90c70025025e00480bf01560e842ff832f0e56034c09f9067028e025a055c0bf065e17fc2e6800907520d341258439063200141ec893d12c2024c21f8037041a2a941f0895912a630d463e90f3015610b42048ebf0efe38640d180b9045e08cc0b086650d4624344a4810d0526011c15582748157352444f885f0026132412b830b06da094c09040938012092c1d4800512c202fc2ff8753104a06ec2168ebf0efe03ec11685e10126051c5c08d2924e5025e63f86c90d8a079c0f085950026465414a807c808b05bc20b81ab098a4d3a021c009069a0dc4368830f05fa004412588b3075202fc021843f008a0f442d180830742037421684170156025c161813e8157092c368843f07a2168c04183a100aa0a6405540dd8da22034443836481570f441f084ad0b4619f410686d1049610e41c9861f008e3ff4388829b02e2032c3e289e113320c6c87a8f571de601a204bc6130b2e0634931803b1f32079c02886250af2283c56a81ca81070c645528241054101162ff80450742034c06e82870166078434d841b027e1b22022c5ff087e0d341b886d104960c641ec83f714f210b43c58d490c5202cc0a68286808700241b8830f05fa004412580bf062602ac1e8867d008a025c1248a0f0ce2079c1f5804308ae187c1c78083074d0116008800907a2168c33e834d0da20ea41258439017e0e8418c800507b20d8414f82a713de27144f08a3112a625cc8888c63041e081c022864522d60624146828b0f421e4c0ae81630eb6118c361817f09f20b8409483e0808b002412583a9074200144df83d1002202fc021804507c2163c41d808c81570bf418980bf0bfe02ac06980af0e56065c3148809027e3582057c09b0fa2141a055c009017e0bf404083e106260dc4187801107520d34125843907420f64055842d01c60e4c15283a526621ab4057825f1f42377c1c240e3800a25843bf823b0da227bc1c68319214a088430185a908ee0a7c15d89531cc601fa057c0090742092c1d4800512c210b475f80fb07b202fc04085ff06260dc41a681e9054a0e947d986ad0faa097c34b8a0f070902ae004824b075200144f780bf0bfe0c4c1a683710da218140c2838f1a92128c3148707045a02ac0c18201039227aa032c3170ea60c4c1258005081225841ab8359207a08b407d83930126185c1529331147246da025c0bf010e02ba008c0bf0a7a00241d4834d04960044071801f07a20e84002893d137e01141b887cd00d60f840258065087e08345528959186a1bac77790f3105a1b5423981590c2e0a947d985cb0d2203b40098a0f096505661f083d10726187c0238f271aaa09c413a80cb05aa0102032c7cd0012092c1d4800512c202fc1898753104a299c55a842d1c020192025c06b0f9a007c1a6824b0f16090c3c18781087e0a3c7d58aa512a631f48418fb90812055c216863d0d22217a022c00904960ea41d0800513de26fc1ec831907a20d3405f86d1009629e421f8313008601141f087a1095a3c7c3838899045a049c21685f300cb0e4c0329330809700241a686d104960ea41d0800513de0f44888893d063222cc21c80bf0b5a1e2c3c98045087e08345528a0312b2254c61a8c7d053e3d442d285a7060605644c68665009608c46c3415984960ea41d083d90d82180c0ac82f286072a944a98c7d041a1e4c3ca8005127a01fc35c84f9129a420c3bc83031f7d0116004834d0da2092c1d4800513de0f4488889bf1336258418c8439017e0c4c02183e1095a3c7c38387b91136226411688190b02049c2168ebf0be61eb407d839308ee185c650804509d9049e189838f113e409c055836b089e05ec093917a878f105c1e442198f9a0c4c3a98a671036086450740e38a7a038a09fd16b06220fa409f424980120f442d1834d0da202fc04b83130d860e4c30f83e11ffa020c3dc842d082e065a0e5c6131f32165c0c692630076396c0f3862900a212449064087817e17fc29e8661010e173c12480c4802317fc29e866100221b2431e84350bc106ae6de841f237903d65078a6680c321840e5871d1c1e03d467f872b0355005e00b806082a3005c0a843bb802e1d02141c017050505fe00b83ba80f7005c0bf4023804601ea1e2c0170ff10e1600b83848583008c160425f8046097a1dfc0230c8102ee00b80ba81cf008c07340a1802e0282054c0170151020e00b8082877b005c32843b98046233a1dbc01711c90e7e00b845e872f008c977427f804609fa1c4c01710b90dd600b87f486cb005c78a4361802e42021afc0231f510d5600b8e5c86a7005c43b41f5802e07d21a5c0230d490cfe00b912c867b008c8b8433b804648fa19bc02322090cc60118d3e811f005c047432b804646d218ec0230e690c5600b8d96861b005c51d4251802e0942184c0170ed90c1e01186e4860b008c36342ff802e16da17ec0230aa50bce00b850e85e3008c93042ef80464962173c02324ed0b9600b91b285bb005c3a442db80461a2a169c0171f450b3e00b90b88593005c80042bd802e3f6a15dc0171ffd0ad600b88fa854f005c48042a1802e20ca14fc01711fd0a7600b89ca8537005c6e0429180462a2a146c0170c590a2e00b862a8513005c451426b80462dca125c02307f5091e0118b5c847b008c595422b80462ea2104c02317a9) (ReplayFast.packedGroup 6 0x288469880d7005a377419a847d056e14a42c989271262076c24c82128007210c458822b0b3a082414881e10b2e04dc0f683070cfa000c322879b0d8614740b987b90e5e022c5238d5304d6032411e8117072225b2001c319027e0f541eb81e10b2e04dc0f68209060e023c115829100764044365823d03aa1e6c06b800302e61cbc523886b0c8e288450f84f91a6227241a389a319c61bfc6438518827f07842cb8137060e07b41158209052204fc3228f1713721e6c064823d0d86147430e92fb02e61ee40e9808b029e0e44135413f83c2165c09b81ed0eba08ac01d90110d9608f40ea879b2032000c23980510a1a1be482481fa827722c402d41378d36181c366403d807a0e840048021075203e41f0824b000a26fc4b0831906e20c3c04a83cd10b60f44049810f025f1d7c043410f887e01541368f950859024e1e6824b0726186c802403d8042043c01e805d02522f5c0498202825322c410481ed03ee01ce39685f10ee6023201ec05d021e002401e8bd704062e245cd80051442012606c81f0807b043c010800911620a44104805b03ee210c115859d01b217dc5108a1f1452334c6988c0519ca1ac4043875f00aa05cc01e826b1f2a08f406b802d008e01cc23e804906a1043e00480f98eba021a033c6070b2e404436281e7028e0ecc185874c8043002401080f9021e106c033410f8e8e1f6408781e70251043e3a387d9021e04a61d98813102a165429d410f8cbe0fac41b8834821b0eac8ca80a481f30084074c0d3001103763a38a6b0cc2209442b889f04c607840918e110385034e3a38b0105ad02e62cb8148804302e4010800880cb105c0f483911e4632240a5845104b6069c57840218f36008439580650c5220e432d82cb10a902e604a800901722f5c5af8b8917560c3c1018005144203640698b9a81b31cb42fb886a8173025405c83a101ba0f341e8859b04960ea400289bf0012034c1f085eb06e212b42ea80fb1fd219e479389ef12c224541ec8319113a226406c8393079e26e432286c903b2078424c8849010d03661e683e10bd6166c21c80d9085a30c43d6843f0dae11d43af86ad062a021c0e6823e81b307a425685eb04960e44071843f12da1cc406487091e2e08b406c889f06d5038e3af831302f6021a06ec3cd0cc2173400483a90742034c1f0824b000a27bc4b0891507b20c641b884390db61fbc3cd80e301d203741c980d7066a254c4ad895718fa337451b82f32106055c147863d0f06191442a87b91fea170c0c482a9105a167c23e886f0f2e061c4fc81410276242c18484e71c9e043a06ec0090f360dc43058ed101ba10b2074c79b0cc217341f0824b000a27bc1ec831906e2102c44d8409081a10b480480cb0726191432f80d710a63fd421f882d0b3e1684398838d0509038e004879b04960ea4002896106320dc42f4861b1da210b420480dd986210fc3af904d074a097a05cc0950172037405188b10522091c104822b03ee07b419d805b072e1cb44358a21144e287c6698d3112e2286c4cf83471f2e3bdc36b86d91fd2227407183d50cae142413f40e39dee0c641488dff09760ab40d140dd8012034e3ae85970f36021c3a681e10d220c4442a86ca817302e41da40cb8cc2007c31d809f0a4e179c09182d1024102e6004879b0172198404a88b10522082411581f700b61cb42fb886b1442289c50f8a291a62267c6028ce51dee032c02a81731dd200f41358f95047a1264023835101f606cc2f381db0946249c7b3847d0a51032e02d831904561e6c3af8313060211b4043881d03c2161c11e80d71bba0cd410083d30df2114c2358a2e8173198497a874d0622215204bc72f0e5a2cd204ac8430011024e5cd8bb917121cb42f880052139024641b889f08a9021e3cd80b281071d1c3e682d70f36148c3c08a97033a1be45f6854480cb006c65987830f02117424e82a30a5a0fac11440118036097429684288013293c008855d0a92144c21e8009061e0d3405f8087035a024404b4011949e0044004830f069a02fc041809101720024412842d00ca024c1e84091887e00dc39e83e081070044004834d017e0dc4392872707c201de07c843e80871c340da401180120c3c1d4834d017e0bf40088043012e020c1d08091085a02e421f803700aa02540f482a501a601dc188874f0ae61f645078506812b0f84106831707a2168c33e84390726187c02381050f12032c0798fc51e7210443ab809481a745ac0f482a5232a01f40f291db11ad02e610c83a08123002418782fd0022010c04183a1012e0f442d1867d07520d3412580bf104a105c21f8037041a0f840558393008e1f3454880b918120a8c2e280d301ba283c3cf877d25e202440b5817708e10376106819700be0bec1e5827507a62b9449e40d38f1622140cb878105f6145413a8137051502e63e6870d22d602e4507879f03ce4bc436486cf02d6163c31240b9882e065c02f92f1079611242b840ab882e07a415283912451020e004809707a2168c33e83a9069a092c21c80bf000a2584055842d1c023afc1c980fb020e0a94032843f006e020c02a80e90eae0794326864f00fa0aa427c40658012092c1d4800512c238041c980bf025e0192055c00904960ea400289bf127a0d3405f8825087e00dc106808300aa110c36a86d302b2185c0f482a51fbe)) (q (ReplayFast.packedGroup 6 0xc1b7800703d23224019841700ca114408b83eb002618a4021405d83d2322430b82a503be055400980ed0b1e41bc1d9920c8097000c003836f008a1d7497d9133010d01160f480330006001c1b780bf0c2e02f402a828703be055416680b280430174001838106fe00cc0108b2c807b105c43d402180060e041bf802100670c4c00180070d5a02940f4889f1c42163c3af80bf0c2e41bc3678ddf1031009e2a48027061e0ea4001800706de046c1c9837d087e038c001800706de046c1d4839306fa10fc05f808107c20dc41a687250da2092c0228719000a27bc1c683d90632012c189817b087218a40c284a305c2350469e889b045a060c4f08c7d053e0bcc84181f30c65009e02e800306de001c08d8381015a0086458823c8007293c00140098e5a02a2001c0030a261524004855d10ae1a6c3a3843d01e2091406e8843013e07842108ced006600f2001c0ab0042009c04a82e3000600240338203061e2d7c5dc8bab16ea17b43248083013a2cb43d28b9b020a15946a989bb0baa246c270835080cf02ac04a80270042002436d808300ce092c1d48393079a0f44733842c80cf134403388b1113a091c0f6822b047a09ac18b810501ae29d48578dc70c8e26fc4c58cd31a6228a4173835f05820e7c13484e70909020e04980030012043404140ab8012000c41280830125027e41281e90722322404f80990389027e3a387d900261c54947858f04aa131c40989f10766037c4b640938012034c001406780ce22c4123831704d5023e10182ef00cf22c40f6823d0dee09aa01ec3a901260e82013c0030012009c07483b1010500ce0918e111051009e3a38a6b0fb2004c42b857b18d618e47af91190e2a333c1858f111d82165402a83b3066e292c1d6860b16960662001c02706e20c3c1d484390496000c1d78021001200cc1e8867d0b4602541e68649007a0f8425685eb1fd2111c88a89bf1386035c23a89c918820e4c145810d0a2a10fc39881f502a21e6c0d786290f0100f612583cd0c920c3c1e8867d07521d740338393201626c43cd8087130e1b0c0f082bd02ae00f2033d2fb03d2043407c81cf007b106c3ae879b1966088c37c8493091a13ca019c02706e20c3c1d4824b0006008400487ef007a0f8404a83cd0c92019c1c9861b01ae42b44d889b71376317c4c38d1b133e246c3cd92dd011e051c0d781e10762106c09786cb087e008c3988047027a03ec0eb815702d60af41f8807d0d0214542a58033205e128c2388174811f261c2ce843904961e6c043809f0c521d7c2ac80430302017c3c0843f07d6218428a852b093210b41f880b103620c5c16e40678f364b740ff841b023900b6091842b06cd009e001802100121fbc0168bd7151e2d7c0138bb90b46019c0d783b1168e1cbc0478b9b00aa12b42f8886b144e287c0898d1b133e31041a38b75190e224c07d8033165a02ac032408f8b46080c2cb875d10862eac32485ed2072354c4358473165a287c1d192fb068e0fca033cbb90b462a3c1018bd701f22e6c39685f110d6288450f8cd3068e224c07d88431756192452387a5019207a4086896d168e0e440898b74806700cc023823505b21c22013c02d16be080c5eb80030042002401e8b9b0e5a009c20d810f023a2eac59686491e25009e0168bd700120084001803d17361cb45af820310862eac324859d01b217dc6a98a21165a334c69890d503d204340ff86b112de3cbc2dd8b75168e4b0423a831707a6009c199402d876a0084033812900ce000c01080090db602e40d783b10836043c08e88b1047a0a4410481f702e608ac69780d70e5a16745108a291aa600b46988ce50c9611d4671808f093104be20d81e10b2a20248ca805f08a24bc41d6411d8d360784305811925be1b240eb8595033e0efa087c69b03c217fc2b886c91c3a15ca05cc0670006008400486db11620a4410481f7108608ac2ce80d90bee28845148cd31a62339435880b9047a035c0168475025e05cc24c804719c60d440d9808f83b6023c1748928817307fc04d809f8c52004c395830b042e0ecc0cb406780060ebc01080090b2e1d7442188b105220824115803d03da0c1c33e879b010e1b0c28e81af02e61ee4397886b1442289c50f8cd318823de47bb84fd094605441d1864508e600ec173403d80e61d74033803d013e01440d08049232a11142a6409f80ce181c421875d0b2e14443a184bf077e004c185821680934bec0f492c1028d00f6033860710860eac189892b077e079c83782168007000c1d0824b075200144df8371061e00f4010800900920f8404f83d110b6210c1e6409f83c2092c002896106320dc4187869b1086024c30592df0232043c364859506261f541df404983c20e8412583a9000a25841ec831906e20264004884300e60f341e8864913720e4c01d92fb0172008c0e981d5087e09b4216839112da11440d481c0800700f4010800900062f5c1018b5f1712047400283d91442027c0248b9a813f080c5eb80990b2e210c0398bab177219242f689b910d62cb4397861d02fa2d1a001c003076901ce0f08597026d000e01e81e1035e026401080090db604ec18c884311620a44104822b0b3a000c0fb872d00e603642fb82d303da288436c869b19a61ac43cd808f047a182c08c86c90bca008c04f82af099d023e06c8a2919ca) (ReplayFast.packedGroup 6 0xc1ce81e301d6052c22885b503a204aa043c045141d00fe03480590012020c3e687810f0600fc7d5808585da1c72041c0d1001102063e68a6680d3000c3f7814300b2002437d85cd006e01a41e188b100ba19845e78bab17362d1c2178b2d024a32c4023815b1442289c514858113c6334c4cf8ce526863d9c85a855b09b626a40ec89910d9612d4322859f0b7501d62c0815a807f000c1c3803f05ea0aca034c7cd0ea63c4466a8c7b223233fc08f86a1018e039c07a405980b24094004405980b20bf201fc003070e0bd444f877523924a944328dbb04aa004c01f81d30435016600490250006002401b805903fa049483088b117122ee478c8b2d00d2034c5e74069806e2eac07887cd00d61d2c0de864910d6291c3c590391442287c06a80cd1a220edc034802880df0784348863080db000c495884b14890166004803980061d441c387d318f61dbc01c84bd007e1dd2004c5010011013600181e9073a182c0a9400980062114004404b81321a3c0378394808b000c1c3807903ce197c3ee8837113d005604b8b930e8a2cfa005c84500050026001804501e20054104805b040606440f686d10e46002c135802f047a211c0fe833b001207da017c5f50ff63802005c003002a064410487230da201140f6820300b60a440788387006e08ac19d830710d628845138a1f19a6272414e8c4118ee0d1c1db832722220bf4067804d0016189c33289a70d82012c33e84cd05121f1c2ed851902c200ba025c003041207b43689111052219943608627060e0cec0b2805900960bc202cc6d1222200ec11e8d550bb61f1c6da828902e619e40cd86c2809b12bc27e88991ed90056001804501e222c445b8bd7151e2ee45c48bcf0da21c8c00a8b75009a2cb442381fd1e3200245cd404d863e03c42fa810510d628845138a1f053a310460283470b4e40f46ab82df080e08e437e870300b23a4a00ac00311622f3c5eb87230da22e240228bb905fa03c41c380cf006e3c645d585ed10d6288450f89e31a2232b41db930108f610bc026864500c600543ca806987b6062200ac0f1053a0c9c6698a8f002a0f1414b8b2c80c70594001404d81e21c8c2f6886b143e1b441db8a8f08f60c2449288df14420a741938665068e289c6208c970902278c9808a2919ca3444669803b165a01a4042806d00c63d5c3ca83db03b601340c485b9028101b627c8653002901a6240847b0bda03c400086031f0601d40db80d5009a3d5c014404b8cf2159a022c0f1006e0114025820900b60644115826b0da20c7c03b8a2100da01a203bc003193203642fd81f703fa08f2034c03304d60c7c0c882090da208ac101829101e2288450f89e3053a30143bf8ebf047203ec37a892d00d207dc1958d650572297a034c6611a65012e022803701e222c45eb8bab17122f3c5ba86d1063e01a4510804b00db167414e40698006326406c85fb173607f4596404b806622c45c4804516ea0c7c5e78bd70e461b44547803717560bf40788a21143e278c14e8c0500d23a746188239168e1bd4496804b1736359462e879514bd012e5e786d117122dd418f8a21053a01cc025931d125501a65138c41133e2f3c5eb86d1175603c451082cf063e0a743918a8f0fde100c203840500962e6c2c693450111012e0018bcf0da228844f193011a22198454785cd00964bd4322885503120aa499e83dd0cd22d1a032c20521d221d4883405d800619840f4839d0c160594364404b80061984303859700e603fc366805d08960592022c003006e03c4032820900b6080c0c8822b0e460bf445a83870236033c11e85fb10d628844f1804522fa316c239833d0402181c0398179262a4662022c003144e31044cf8a2119a6278c50f8387023608f40c882090da2080c14880450b3a13341db829d064e012c0fb834b06560e3406a82b900d1012e0018a2119a613342ce878b13c60e1c08d823d019e1b44148860700e61b0c98a80510a1611cc37685bf057203543b840438006012c1c3804280cb01b40848003006e019c1c382fd1162046c5d58a8f17122cb42fd886b1442289c50f89e319a6310403b8b471eae01940258045085e45f203bc6d101e20c4c030917d08e610bc30380ee80cf0a048c48f0f083e01cc0df40658bf603c42ce8649215a0edc066801480c3000c067838702f601763c58fc28097000c3038d49262a173a022c003070e01140b280fe808b000c1c3878b00870594065403d932a087a01bc847000500ce1948002804f0fa44de4021842a0182001c0030a020bf2003c41d12b9001641c801f0025000e0028003000e2094321802125f2207c1d440218006001c002882506de027c0f480bf191200dc30b82a500aa05540ef80ed0fb2004c03e858f06223f5c3678ddf265d00165278003000e0dbc01083a900660e4c1be843f01c600841d4800300660e4c1be843f004e0dc4187854900860f8430f834d00060dbc003831302f60f441d4824b0c52011400283a1082e00f43cf8196808b12b439280bf0006001c4df89ef011a34f429e822d003e049a021c0bf0752000c1c9837d00ed00ce013802107a20dc418783a904961524001800706de1fbc0198643008a012c1f0805500ba0f3403280050742105c1b9804280cb166c2f58731095a266c4df89ef1eda3c9c34388990e1208d413387608087))) (q (q (ReplayFast.packedGroup 6 0xde418f8173108a06443688847010600fc0f6833b072e0a6c44c8250805f000c00a820900120dbc02d802b03ee1cb410180f1108e32740488083045607b419d8397032619f44df89c313c6334c4cf8c411f2e07d40178173108a07dc104832b04ca0cc2017c003006607dc104829104c221140c8833d0da201ec108402b800604b41018209052203c40fe80c100160d140b981910da2211c0f484a125f600ec048822b03da0c1c19d86790c8a200c01589bf13de321c05d8fcd1b6a03ec3c6896d03720324752828c805700cc0788cd313920a7483982bd064e0c9406d4015801200bc04e802f0012025c00180a1005e00ac0968847006221140518015050e22c45eb8bb9179e2e6c5d58075061a334c1a7403180060284015884705c607a4017800906de03c4649800b007619e48c4864511622f5c5478b89168e2ee45e78bab0da217b440180a9015614cc05683dd07b60f1427c89bf077602ec4f08030815b17b436880f10312059c51b8a3113ca23f44c383b71eae45f405d83748157000c0f491a7077e03ac4b6834301f6080475190750dd502a6001800906de02a42f688470076008c32281e9192619e430e800b019e03c43c587950f2602941e2919f0a8e26fc7c18f6d01f6128c1d188070f0a29641b440a9807607a46498c8902f64cbc0098ddf21b902960018847234e1f741df889f01d6386c15f8342814300bc00480a101390226001884706160c44033885501124ae42b340a1805e00241b78091012d012e0018091008a0c2c188806710aa01f4318806f0892004c28f83950096030c2da40918006033c0f48c8900ce1b2c32d8855234e0c440f740678d1e1722017c009005e019c0018091005e211401581fd11622f5c5c48b7517722f3c5cd831f0141024601780090122019a04fc003234e4cfc5228fa105ee3e9a048c003005e00ac004836f03fa211c3568c6507f2469c32d85950ace1a441138436805f000c4228313005600241b7806102f6024401788b117ae2ee45e78b2d0b4617d401b8bab0c92352c0af402f80060244422831300c200ac060884701460b8c4588bd7179e2e6c0178baa8123000c422831300c200ac004836f012222c45eb8bb9179e2cb436887230bea00dc78c8bab013e2e6c2178d5f195a04c44df90a8813f0c4c004809986de03da048c003062607a463280910cb6469a015c0090056026404ec8b1190902660158009193a025e4588086811f000c64e8051006e181c039931525fa023c0118551234e0efc1129324811f000c3038073262a327402892fd25ea31fc0a3889f1ec21f7424488e8810f2d1c1c18b2c805700241b7802b00ce00fe001860b03d21ab4632803f03aa10dc8d3859512f63f82033c8b1146900fe001869518c900ae0018845062600241b78037193a01840bd8067083e06fc30d88b117ae2f3c5d5842f165a2e6c36886e913d23374015859d005f19246a5402b8006107c00b8147193a00dc022802b0c8a196c158846080570114015851f0c7500ae0018755018618f200fc00302ca007a00bc003237a1dd2004c009204a00fc02d800905fa080c015808f0016000c01981ed03ee17c414880f103221ce44358a21143e334c602801704d60c7c0178ebf020e211c115833b067a0a746ce85bf0eae06544484017800607b40fb85f103221ce44358a1f068e31dc5138d1b1442334c0788387104a05cc02a8087002e168c33e83491f9a0edc7b880fb012a08f402382d900010256001884703d208ac0a580c90695021e00181ed03ee17c40c8873910d62884669884703da08ac043833d0c8a3672047c003007e00ac17e8009006e0c1c02d803904d607f418f808f00d500ae01f820305fa016c004802b04d60bbc005906103ee020c18f87ef04060a4407881910e7221ac5108a27143e334c4cf8c77180a1dfc75f822d01f6025450a817300aa08cc026823d214a03f4023809704560cf42ce84cd053a441c36f89aa812f03c42ff85e10bc619e4251828909e2157c3b040958006064483081f70b9a198406285e70772182c251822b047a014c19e885902e60e6c4284083800617dc423822a8057000c83081f7006e32741c3822b00a600ac0b987451962288451389e319a6267c041874714d60cb2041d061193a014c0158173006e186c11e822b03ee064419e88590946020c1a584cd01aa0252041c0030106173c32d88550d7e469c1888d84812b0cf40fb81910fde0a4411e8053019a00ac0b99107135226ac3ab804f0a520ae477040938b6644f201fc00b007d0236001838706d234142f3842104ad0226001839d03de07a41858311106e114400981d10d22052c2b380eb1e89021e0018387019e159c348868f210d020e0018661070e033c36581e10fb201a443287dd0a3e44e2034c1eb0fed00fe004803f00b3409417e403f807e01640048a4f00d200dc05180d1078621ac5108cd3010322c403acbab085e0b1c5dc40698012293c01f8059006e01a43c58075078622c45e78bab17362d1c2178cb10c9217dc2718a2080eb000c50787cd0ea63c445358cd52232004c072816880d300dc0048a4f007e016404088b117562e6c5a3842f0b3a32c432485f7136500fe0a182fd0006050c02c8069006e020c02a803f0f3e283c3d091a7010e02241e788b103ce197c3678b9b168e10bc03a8b2c8113) (ReplayFast.packedGroup 6 0x1ee43e287c702ba0584495860307c201fc39282c8802f001c1898057079a0d34030817b193a107c0df801587c2186c6a540118052001c01b83cd06e20d34368830f0a920e84008842d0672102400a843f0e4e08dc00b83d10b360a741aa89ef06de0ddc3838063072612b401d83e0802f001c1b88007069a1c9c20486d100ba0e4c38789651882374c3dc801707c20f0430d8cc2802f165c07f930b10a90056003805700220ce42168037079a0dc41a686d1061e1524031801507a2166c00b839309a201bc082862906a624ac25683e0802f001c004809d20260f8200ac05700c600fc3308027003e18f42938398802300dc0418091017a01140318a0f008601bc01883130095003e00384388013092c003c00700220024005831c8013002c0088009001e016c00382db03221ce403681f68023002c00880070caa293c0088007116213d2008c00b002a00440038623001e09e4004401585fa0046068800f8016001c8c4828100360022003c00b000e002420e80b91ec9001e00382fc800b02e405380050586215400a872a800f009400480b900b6001c1018019047a00dc11585fb03221f34008801b001e00740b9801704d609640fc8a1f068e093c0f680a30e390096003820905fa002400381910da2016c10180370456006411e829101e200442ce800f04d601d403b8a21144e287c14e82cf188230141a38321049e07b405a801b02e636d411b8dd31a7a226c251835d01f604042f284ab0c0e07da00dc0b900b6015c057400f8012016c01284170181001e0078059000d003e527800900b60bf4458800700321f3400780b90e1a021c00d801d006e02845d5802510d6192412c8a2119a63dcc2178751192100760c0801c804b00640048861078e020c06182bf00d1008602d805f15fa0082003c0c7004a22dc00c8009149e05141828b411506107405c800716de11e417c8bb30f72022a012c2fd006e009401e88b10032134406380f117562d1c5e78a8f17ae2cb40438bb90c9240e452381f90da2120c23d80d5019a28845138a1f00e2278c68d8c41068e1bac5018ff3190e01fc301403d801200a602d80118172019c00840258b9a00dc0638019001203c401288b117562d1c5e78a8f17ae2cb4043859d0da217ec4358a21144e278c6698cad053a31047ab9301215a120406a80b7005200f429c40c78a02015c004805b01720bf4057c095062604cc0f38a0f015d02e620c82a30171000e1ad8002814f029c00140c58826000a060c6f3000502fe0e38002817b033c00140bb8716000a05cd07d000502c61398002815b07bc00140ab97f6000a054c7dd0005028e512800281430494001409d8182000a04dc21d000502668d38002812f09dc0014095948a000a041c387000502061fc800280f703ac001403380660f8a034c3430005016e1f3800280af0e6c001402f873a000a00dc8550006006c02b800509ba0fba013c6610c75006600188450012009c01782fd00060e741f381431a0e107483e82bf049a0d0c22680eb03ba0062017c00300120f9c017841d04f900be17e802780060024013805b005e0e2c03d402f8006002402d826f004e0e2c04e402780060024423839d07ce016c137806904060644115802700aa07dc04182c503d207bc9608451083607fc0f6802f0111009e0018027001101a6001800900b609bc423839d07ce01a402a83c3010621ac5108cd303d207bc9608451083607fc04080888107000c004884707ce028c0f4804d258204640ff40698006002402d8027873a0f9c0fe841704ee04440138e4d141e16d48509290804b000c1f3802480b7000c00483e7073a3192004c50100120bf200ac7e10a5a2a72004c01500b6020c004401580d2016c00a800906de023451a88b100e9023600183130ea6030442386ad18ca469c2ca8a090a9a1f640ea856680d3016c004806901073214458807b82e60de41354069800600543a9831300d2418402981c714a101d6135837b047901a602d800906de00fa02dc003108a00dc00a800906de00ac41280f100b6080c5dc80871e322eac08882b301221c2c3eb807513620d1c03482551b2237ec1b44069800600241b782b30fae033c03480fb13e23e0c263852b0cf215fa034c00305661f5c0f48825019e0da44b680eb01c2131c034871280b70054004882500b622c400b405b800600dc00a800906de00ac41280cf01e2044415981e90122028c3eb88b1045607b433e805b137e3db47e684a301f61c4c6c8871d12da03ac0708069941e14ac7eb818e80b7000c1158111067a00241b7802b03da024415987d70136209402a80a3019e334c04a8d9d0c8a159c48f92ab1b220d8c4f887dd0ece39fa017ca21143e334c1a38115012900ae001832d0fae132c34b8d91011a01a409091b90fb9005e0b9838304790056001803300120dbc00a82910412016c101802b047a0e0c1bd817304d621140c887230da200bc0fb85fd006e08ac19e801703da0cec1cb8083032619f44df8a5505ca01ec4f18647064a0842041c003062605ec0678045006318a473b40178006211410481f7006e08ac189817b019e064420f8147002e167431488190f16283c7428d4a802f107c00f8016805f0054004802b047a0e0c0b9837b04d60c4c04c402b80060054101805b041200241b780f1005607dc396802f04d6)) (q (ReplayFast.packedGroup 6 0x1c0008751000a003c1e8867d002a00442168037079a19242ce87cd1256389c21f830b002e0e4c8578341137e0e844e4801d051a09640ab91810e5602aa00bc0010f9a1d4423f802f25f6295c0544015800e00dc00080a1005e003c1e883cd0bd60f842cb85e903d240444bd8a4f25f61d440468011000a1f3400b847f0c1a02a2007c001204a0024003834d001e00dc1e680050c92000483083c11ee626dc61a800307c226d451b818907a6004c21f873d0dd21b4c22186f1041626ec48d899f1362261c60285cd002210b42ce86fb061e00541c98377008e216458284a30ac21c7425a822d13261dfc4688032802b0004830801300aa00bc99781e9009a00941858451023210da009c0010ea6015c1898c65012a014c0f080bf0fb2206a007c0070012000c0088037079a0014324859d000217a4050802f20c200d40f483c1001e03242e089b5146e06241e9932f08a231941858055231a07fa007c1e900024184017815505d601540ff86ad083200fa001c009000e004401b83cd000a19242ce80010f16293c3e6830f0aba090c0de83e10782000c1e885eb0cfa3dcc88a89b10946261c1458515010a1e12001c009000e003c443803700021f343c581bd0782090c0088a4f0aba0c3c1a687930f2a10b41e680050c92167401083a10672000c0508f73062a26c436986d518fa1d6c70c4003800e004400082430f9a1e2c0108339074206f402a8a4f0aba0c3c2168005006e01340018119045a383c9338cea8023001c0b68009000e003c01b8013079a0014324801107c2005451b8189139a0f0404183450b3a0d34000889700560f4428988250cfa17ac21f9115051a0a2c7b9873d094a062c4d889b7068e30d44cf8fcd1e661bc40dc804f00e2243429a8ef1021500564da8009000e00dc1e680050c9216740008825007201541e08f730b8217a413d80a0802700240038083000200dc1e680050c9216743c58da90f9a209401c830f07c20f0401580bd07a2144c4098fd70cfa17ac6ce91151362128c1a389871b221c747e6828b01f6145469c818e800b001c0a1830f069a00dc0008013000a0f4400a8393014200641f083c100a6006c21f8029000e003c0048037079a10b41bb80470bde1cf42cd87ef07420ce42048e01071225844b2875713c6334c4cf89a92686441a00dc03700021d4c02b8313017e026c40d885500de1f6200cc06b000100560028037000200bc046801500aa022405680810132165432d85670d2200c200ac02f0b2e4bec01d897b00cd00160038013069a00dc00090610782001c004800f000241841f08015087e1cf4216805d07260ddc01b80a10cc2050c18783cd000a0e8400c801b094621644cd899913c6334c4b884e3180a4d0c2308795110e3afc06a80931c31006e00087cd0cc2179c38e8df305da18f409c87828033001c0048393085a050c1878645111218f40ab8df31c32179c4b984a3133a216200ac00120c2017402986610ea6015c18980bf0136207440d88550fb207848814013806e00040418029008a00ac05e8825009605ec01840118072000652780008007001c00483cd0c9216740f4860b0006004433c86c925be16541df40118012003c204802f03d2013407d8119228207fc4b0896306160a7422b83d308cd00060058007061e15241b880110002006c01b8013000e00241e8867d079a19241a68a5507c2167421f87270da20054216801707261344857810501e626fc190832313c6334c4e48cad1eae4c041ba85bc802f02e42cb805b005e38a497d8133004615f42ba801d17fe01e4058401580b6020c20b80bb078e21842278451057e030c0624013802200dc000801b0a92004c0038009001e0a1c1e083e1079a16743248371069a10fc39386d10fde005c21680250726186c00a801f026a3dcc3c98323003226da012c05b016a02e401792df0b1e04ca00bc083012e00b450780b28027016c02480510c0e01cc2cb805b017202d407f80130d9a008c25f81e700fa154497e4015800e00541e64001800e0024007801106e20d34368830f074200dc1e686490b3a005c21f8727004a0f4433e8a5507c200040138339077a0a0c17f89e10f8a1f1c4e68f572602204415e40018012001c18783d10cfa0dc41a68727079a167432486d10a920e4c26888030082362c2588043007a0ad40798c411eee0002021c40b1b6a375c1444041800e0024007837107a20c3c33e8549069a1924401859d0da21f143e3803d05fe0a7c0798315139a27840818483057a3d5c407403d8012001c33e8649064e0c9400080411f9a05844df89c90579009e2cb8e2925f641e40418027141e06946ef807b113e01a42ba88e6804f020c05285470f0100960038017087e004401b83cd0b3a0e841b8834d0da20c3c2a48025085a0ce42048237053a0d544b0836f06ee45041c980fb034201540264025800e00240078371069a10fc39383cd0b3a192436887ef0106023c64e83e10782186c1c9801f026a3dcc6a58327136e1e4c00cc99f00c9005e0038009002200dc1e6864906e20d34187854900ae0c4c00b83d10cfa295400c80f707c1005e004800700ae0f342ce8649069a0c3c00b8339007e006433c801f12561b0c97a8555013d007e00383cd07c2186c19f4019800e0024007859d069a1b4419c82a7139a19241d08283057a) (ReplayFast.packedGroup 2 0xa020bf4005800702da002400380150022003c24f83d1000610b401b83cd000a19242ce834d0cfa00041f083c11ee644544d889b5094a0d1c4c38a37001a3bec207828d03120e4c07d83d3031600bc0f48013265e25b421f8311019201ec39e88f300fa14cc03840018012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460791 : (runProg 6 (evenMask 217) (s2460791,get4 s2460791 0) p2460791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h58 h64 h96 h112 h117 h122 h123
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u48 := (R u112 Z2435 112)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460791 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2888,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z845,Z3820,Z845,Z845⟩,Z1532,Z2251⟩,⟨⟨(R u7 Z286 7),(R u57 Z3124 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z996,Z3928,Z996,Z996⟩,Z1707,Z2396⟩,⟨⟨Z480,Z3410,Z480,Z480⟩,⟨(R Z1184 u32 32),Z4004,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1838,Z2613⟩,⟨⟨(R Z630 u69 69),Z3606,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1391,Z4084,Z1391,Z1391⟩,Z2011,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨Z35,(R u57 Z2920 57),Z35,Z35⟩,⟨Z886,Z3859,Z886,Z886⟩,(R u96 Z1566 96),Z2269⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3231,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1043 117),Z3946,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1745,Z2419⟩,⟨⟨Z516,Z3445,Z516,Z516⟩,⟨(R u57 Z1231 57),Z4023,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u117 Z1881 117),Z2648⟩,⟨⟨(R u70 Z670 70),Z3658,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1415,Z4116,Z1415,Z1415⟩,(R u57 Z2074 57),(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u122 (R u121 Z2979 121) 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z922,Z3883,Z922,Z922⟩,(R u96 Z1619 96),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3320,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z3966,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1778,(R u112 Z2476 112)⟩,⟨⟨Z553,Z3515,Z553,Z553⟩,⟨(R u122 Z1315 122),Z4044,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u6 Z1925 6),Z2665⟩,⟨⟨(R u7 Z706 7),Z3719,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1457,Z4137,Z1457,Z1457⟩,(R Z2142 u58 58),Z2814⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u64 Z3057 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z951,Z3908,Z951,Z951⟩,(R u1 Z1650 1),(R u112 Z2359 112)⟩,⟨⟨Z450,Z3352,Z450,Z450⟩,⟨(R u7 Z1129 7),Z3984,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1809,Z2548⟩,⟨⟨Z596,Z3574,Z596,Z596⟩,⟨Z1356,Z4063,Z1356,Z1356⟩,(R u7 Z1971 7),Z2687⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z3775,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,⟨Z1500,Z4166,Z1500,Z1500⟩,(R (R Z2219 u105 105) u123 123),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2895,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z3826,Z856,Z856⟩,Z1547,(R u112 Z2255 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u64 Z3174 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z3934,Z1001,Z1001⟩,Z1720,(R Z2404 u48 48)⟩,⟨⟨Z493,Z3417,Z493,Z493⟩,⟨Z1196,Z4010,Z1196,Z1196⟩,Z1846,Z2619⟩,⟨⟨(R u6 Z638 6),Z3621,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1403,Z4089,Z1403,Z1403⟩,(R u112 Z2039 112),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2924 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z896,Z3863,Z896,Z896⟩,Z1571,Z2289⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z3950,Z1057,Z1057⟩,Z1751,Z2424⟩,⟨⟨Z525,Z3471,Z525,Z525⟩,⟨Z1269,Z4029,Z1269,Z1269⟩,Z1889,Z2652⟩,⟨⟨(R u70 Z677 70),Z3689,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u96 Z1420 96),Z4121,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u57 Z2081 57),(R u117 Z2787 117)⟩⟩,⟨⟨⟨Z162,(R u122 Z2998 122),Z162,Z162⟩,⟨Z928,Z3896,Z928,Z928⟩,(R u96 Z1627 96),Z2335⟩,⟨⟨Z421,Z3324,Z421,Z421⟩,⟨(R u70 Z1099 70),Z3972,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1786,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z568,Z3524,Z568,Z568⟩,⟨Z1330,Z4048,Z1330,Z1330⟩,(R u70 Z1941 70),Z2675⟩,⟨⟨(R u71 Z721 71),Z3733,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4149,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2161,(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u64 Z3071 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z967,Z3912,Z967,Z967⟩,Z1661,Z2363⟩,⟨⟨Z457,Z3373,Z457,Z457⟩,⟨(R u71 Z1144 71),Z3988,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1820,(R Z2562 u58 58)⟩,⟨⟨Z607,Z3579,Z607,Z607⟩,⟨(R (R Z1372 u89 89) u123 123),Z4068,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1978 7),Z2691⟩,⟨⟨(R u112 (R u96 Z784 96) 112),Z3782,(R u112 (R u96 Z784 96) 112),(R u112 (R u96 Z784 96) 112)⟩,(R u96 Z1509 96),Z2223,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2904,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,Z3833,Z866,Z866⟩,Z1553,Z2259⟩,⟨⟨(R u71 Z308 71),(R u122 Z3203 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1006,Z3938,Z1006,Z1006⟩,Z1730,(R u112 Z2410 112)⟩,⟨⟨Z501,Z3427,Z501,Z501⟩,⟨(R u96 Z1204 96),Z4014,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1850,Z2639⟩,⟨⟨(R u6 Z647 6),Z3642,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u96 Z1407 96),Z4106,(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R u112 Z2048 112),Z2766⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,Z3873,Z902,Z902⟩,Z1576,Z2302⟩,⟨⟨Z368,(R u64 Z3265 64),Z368,Z368⟩,⟨(R u6 Z1069 6),Z3956,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1763,(R u112 Z2462 112)⟩,⟨⟨Z530,Z3495,Z530,Z530⟩,⟨Z1290,Z4033,Z1290,Z1290⟩,(R Z1900 u69 69),Z2657⟩,⟨⟨(R u7 Z688 7),Z3707,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1431,Z4126,Z1431,Z1431⟩,Z2122,Z2792⟩⟩,⟨⟨⟨Z188,(R u57 Z3003 57),Z188,Z188⟩,⟨Z935,Z3900,Z935,Z935⟩,(R (R u96 Z1636 96) u128 128),Z2346⟩,⟨⟨Z431,Z3328,Z431,Z431⟩,⟨Z1105,Z3976,Z1105,Z1105⟩,Z1797,(R u57 Z2490 57)⟩,⟨⟨Z577,Z3550,Z577,Z577⟩,⟨Z1339,Z4053,Z1339,Z1339⟩,(R u70 Z1949 70),Z2679⟩,⟨⟨(R u71 Z729 71),Z3741,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4154,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2191,(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u122 Z3094 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z975,Z3918,Z975,Z975⟩,(R (R Z1687 u105 105) u113 113),(R u112 Z2368 112)⟩,⟨⟨Z468,Z3380,Z468,Z468⟩,⟨(R u71 Z1152 71),Z3994,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1824,(R Z2567 u58 58)⟩,⟨⟨Z613,Z3591,Z613,Z613⟩,⟨Z1377,Z4074,Z1377,Z1377⟩,(R u71 Z1994 71),Z2695⟩,⟨⟨(R u1 Z802 1),Z3787,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,Z2231,(R u64 Z2861 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2909 u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z3840,Z875,Z875⟩,(R u96 Z1562 96),Z2264⟩,⟨⟨(R u71 Z312 71),(R u64 Z3219 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z3942,Z1035,Z1035⟩,Z1741,(R u112 Z2414 112)⟩,⟨⟨Z507,Z3437,Z507,Z507⟩,⟨(R u57 Z1223 57),Z4018,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R Z1875 u5 5) u53 53),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z661 70),Z3652,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1411,Z4111,Z1411,Z1411⟩,Z2060,(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u122 (R u121 Z2975 121) 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,Z3877,Z913,Z913⟩,(R u96 Z1614 96),Z2317⟩,⟨⟨(R u1 Z379 1),(R u64 (R (R Z3288 u32 32) u48 48) 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z3960,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1773,(R u112 Z2468 112)⟩,⟨⟨Z549,Z3503,Z549,Z549⟩,⟨(R Z1294 u58 58),Z4038,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1918 6),Z2661⟩,⟨⟨(R u7 Z697 7),Z3713,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1451,Z4131,Z1451,Z1451⟩,Z2135,Z2806⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3013 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z945,Z3904,Z945,Z945⟩,Z1640,(R Z2355 u48 48)⟩,⟨⟨Z440,Z3337,Z440,Z440⟩,⟨(R u7 Z1120 7),Z3980,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1803,(R u57 Z2503 57)⟩,⟨⟨Z583,Z3568,Z583,Z583⟩,⟨Z1345,Z4059,Z1345,Z1345⟩,Z1958,Z2683⟩,⟨⟨Z739,Z3754,Z739,Z739⟩,⟨Z1488,Z4162,Z1488,Z1488⟩,Z2196,Z2839⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z3111 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z983,Z3922,Z983,Z983⟩,Z1699,Z2382⟩,⟨⟨Z473,Z3386,Z473,Z473⟩,⟨Z1158,Z3998,Z1158,Z1158⟩,Z1830,(R Z2590 u113 113)⟩,⟨⟨Z622,Z3599,Z622,Z622⟩,⟨Z1384,Z4079,Z1384,Z1384⟩,(R u71 Z2002 71),(R u117 Z2729 117)⟩,⟨⟨(R u65 Z821 65),Z3810,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1519 96),Z2238,(R u64 Z2870 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2889,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z847,Z3823,Z847,Z847⟩,Z1534,Z2252⟩,⟨⟨(R u7 Z287 7),Z3158,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z3931,Z998,Z998⟩,Z1710,Z2398⟩,⟨⟨Z481,Z3412,Z481,Z481⟩,⟨(R Z1187 u32 32),Z4007,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1839,Z2615⟩,⟨⟨(R Z632 u69 69),Z3610,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1395,Z4086,Z1395,Z1395⟩,Z2023,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2921 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z892,Z3860,Z892,Z892⟩,(R u96 Z1567 96),Z2273⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3237,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u117 Z1045 117),Z3947,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1746,Z2420⟩,⟨⟨Z519,Z3446,Z519,Z519⟩,⟨(R u57 Z1232 57),Z4025,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1883,Z2649⟩,⟨⟨(R u70 Z673 70),Z3661,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1416,Z4117,Z1416,Z1416⟩,(R u57 Z2076 57),(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u122 (R u121 Z2980 121) 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,Z3886,Z924,Z924⟩,(R u96 Z1621 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3321,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),Z3967,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1780,(R u112 Z2479 112)⟩,⟨⟨Z554,Z3517,Z554,Z554⟩,⟨(R Z1316 u89 89),Z4045,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u70 Z1935 70),Z2666⟩,⟨⟨(R u71 Z714 71),Z3721,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1462,Z4138,Z1462,Z1462⟩,(R Z2143 u58 58),Z2815⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u64 Z3058 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z952,Z3909,Z952,Z952⟩,(R u1 Z1653 1),Z2360⟩,⟨⟨Z451,Z3353,Z451,Z451⟩,⟨(R u7 Z1130 7),Z3985,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1810,Z2551⟩,⟨⟨Z599,Z3575,Z599,Z599⟩,⟨Z1365,Z4065,Z1365,Z1365⟩,(R u7 Z1973 7),Z2688⟩,⟨⟨(R u96 Z777 96),Z3776,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨(R Z1502 u32 32),Z4167,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R (R Z2220 u105 105) u123 123),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2897,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3827,Z858,Z858⟩,Z1549,(R u112 Z2256 112)⟩,⟨⟨(R u71 Z301 71),(R Z3183 u58 58),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z3935,Z1002,Z1002⟩,Z1721,(R Z2406 u48 48)⟩,⟨⟨Z495,Z3422,Z495,Z495⟩,⟨(R u96 Z1198 96),Z4011,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1847,Z2620⟩,⟨⟨(R u6 Z641 6),Z3629,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1404,Z4102,Z1404,Z1404⟩,(R u112 Z2042 112),Z2753⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2925 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z897,Z3864,Z897,Z897⟩,Z1572,Z2297⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),Z3951,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1752,Z2425⟩,⟨⟨Z526,Z3473,Z526,Z526⟩,⟨Z1271,Z4030,Z1271,Z1271⟩,(R u117 Z1890 117),Z2653⟩,⟨⟨(R u70 Z679 70),Z3690,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1421,Z4122,Z1421,Z1421⟩,(R u57 Z2083 57),(R u117 Z2788 117)⟩⟩,⟨⟨⟨Z163,(R u57 Z3000 57),Z163,Z163⟩,⟨Z929,Z3897,Z929,Z929⟩,(R u96 Z1630 96),Z2336⟩,⟨⟨Z424,Z3325,Z424,Z424⟩,⟨(R u70 Z1100 70),Z3973,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1789,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z574,Z3545,Z574,Z574⟩,⟨Z1332,Z4049,Z1332,Z1332⟩,(R u70 Z1944 70),Z2676⟩,⟨⟨(R u71 Z723 71),Z3735,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4150,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R Z2165 u105 105),(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3076 u58 58),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z972,Z3915,Z972,Z972⟩,(R u65 Z1670 65),Z2365⟩,⟨⟨Z459,Z3375,Z459,Z459⟩,⟨(R u71 Z1146 71),Z3991,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1821,(R Z2563 u58 58)⟩,⟨⟨Z609,Z3581,Z609,Z609⟩,⟨(R Z1373 u123 123),Z4070,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1988 71),Z2692⟩,⟨⟨Z792,Z3783,Z792,Z792⟩,(R u96 Z1510 96),Z2225,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2906 u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,Z3835,Z868,Z868⟩,(R Z1558 u32 32),(R u112 Z2260 112)⟩,⟨⟨(R u71 Z309 71),Z3204,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3939,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1731,(R u112 Z2411 112)⟩,⟨⟨Z503,Z3432,Z503,Z503⟩,⟨(R u96 Z1207 96),Z4015,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1851,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z650 6),Z3644,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u96 Z1408 96),Z4107,(R u96 Z1408 96),(R u96 Z1408 96)⟩,Z2049,Z2770⟩⟩,⟨⟨⟨Z88,(R (R u57 Z2929 57) u58 58),Z88,Z88⟩,⟨Z903,Z3874,Z903,Z903⟩,Z1578,Z2304⟩,⟨⟨(R u1 Z370 1),(R u64 Z3266 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z3957,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1768,(R u112 Z2463 112)⟩,⟨⟨Z533,Z3498,Z533,Z533⟩,⟨(R Z1291 u58 58),Z4034,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1905,Z2658⟩,⟨⟨(R u7 Z691 7),Z3708,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1434,Z4128,Z1434,Z1434⟩,Z2126,Z2793⟩⟩,⟨⟨⟨Z189,(R u57 Z3010 57),Z189,Z189⟩,⟨Z937,Z3901,Z937,Z937⟩,(R (R u96 Z1637 96) u128 128),Z2348⟩,⟨⟨Z433,Z3331,Z433,Z433⟩,⟨Z1110,Z3977,Z1110,Z1110⟩,Z1798,(R u57 Z2496 57)⟩,⟨⟨Z578,Z3563,Z578,Z578⟩,⟨Z1341,Z4054,Z1341,Z1341⟩,(R u70 Z1950 70),Z2680⟩,⟨⟨(R u71 Z730 71),Z3743,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1481,Z4155,Z1481,Z1481⟩,Z2193,(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3098,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z976,Z3919,Z976,Z976⟩,Z1693,(R u112 Z2369 112)⟩,⟨⟨Z469,Z3382,Z469,Z469⟩,⟨(R u71 Z1153 71),Z3995,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1825,(R u122 Z2581 122)⟩,⟨⟨Z616,Z3593,Z616,Z616⟩,⟨Z1378,Z4075,Z1378,Z1378⟩,(R u71 Z1997 71),Z2696⟩,⟨⟨(R u1 Z804 1),Z3789,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,Z2232,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2910 u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z880,Z3841,Z880,Z880⟩,(R u96 Z1563 96),(R u112 Z2266 112)⟩,⟨⟨(R u71 Z313 71),(R u64 Z3220 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1037 117),Z3943,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1742,(R u112 Z2415 112)⟩,⟨⟨Z510,Z3439,Z510,Z510⟩,⟨(R u57 Z1225 57),Z4020,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R Z1876 u5 5) u53 53),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z664 70),Z3653,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u96 Z1412 96),Z4112,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u57 Z2067 57),(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u122 (R u121 Z2976 121) 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z916,Z3880,Z916,Z916⟩,(R u96 Z1615 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z382 1),Z3317,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1077 6),Z3961,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1774,(R u112 Z2470 112)⟩,⟨⟨Z550,Z3508,Z550,Z550⟩,⟨(R Z1295 u58 58),Z4039,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1920 6),Z2662⟩,⟨⟨(R u7 Z701 7),Z3715,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1453,Z4133,Z1453,Z1453⟩,(R Z2138 u58 58),Z2811⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3014 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z947,Z3905,Z947,Z947⟩,(R u1 Z1644 1),(R u112 Z2356 112)⟩,⟨⟨Z442,Z3339,Z442,Z442⟩,⟨(R u7 Z1122 7),Z3981,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1804,Z2541⟩,⟨⟨Z586,Z3569,Z586,Z586⟩,⟨Z1346,Z4060,Z1346,Z1346⟩,(R u7 Z1965 7),Z2684⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3756,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,⟨Z1490,Z4163,Z1490,Z1490⟩,Z2203,Z2840⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z3112 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z3925,Z986,Z986⟩,Z1701,Z2393⟩,⟨⟨Z474,Z3388,Z474,Z474⟩,⟨Z1163,Z4001,Z1163,Z1163⟩,Z1831,Z2594⟩,⟨⟨Z625,Z3601,Z625,Z625⟩,⟨Z1385,Z4080,Z1385,Z1385⟩,(R u71 Z2003 71),(R u117 Z2730 117)⟩,⟨⟨(R u65 Z824 65),Z3813,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1520 96),Z2239,(R u64 Z2873 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2891,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z849,Z3824,Z849,Z849⟩,Z1545,Z2253⟩,⟨⟨(R u7 Z295 7),(R u64 Z3172 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z999,Z3932,Z999,Z999⟩,Z1715,Z2399⟩,⟨⟨Z484,Z3413,Z484,Z484⟩,⟨(R u96 Z1191 96),Z4008,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1842,Z2616⟩,⟨⟨Z633,Z3613,Z633,Z633⟩,⟨(R Z1400 u32 32),Z4087,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R Z2035 u48 48),(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2922 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z894,Z3861,Z894,Z894⟩,(R u96 Z1569 96),Z2276⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3257,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1048 117),Z3948,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1748,Z2421⟩,⟨⟨Z521,Z3469,Z521,Z521⟩,⟨(R u57 Z1234 57),Z4026,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u117 Z1884 117),Z2650⟩,⟨⟨(R u70 Z674 70),Z3665,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u96 Z1418 96),Z4119,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u57 Z2078 57),(R u117 Z2785 117)⟩⟩,⟨⟨⟨Z141,(R u122 (R u121 Z2981 121) 122),Z141,Z141⟩,⟨Z925,Z3891,Z925,Z925⟩,(R u96 Z1624 96),Z2329⟩,⟨⟨(R u65 Z405 65),Z3322,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z3968,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1783,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z556,Z3519,Z556,Z556⟩,⟨Z1322,Z4046,Z1322,Z1322⟩,(R u70 Z1938 70),Z2667⟩,⟨⟨(R u71 Z717 71),Z3722,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1468,Z4139,Z1468,Z1468⟩,(R u122 Z2157 122),Z2823⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u64 Z3059 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z953,Z3910,Z953,Z953⟩,(R u1 Z1656 1),Z2361⟩,⟨⟨Z453,Z3359,Z453,Z453⟩,⟨(R u71 Z1139 71),Z3986,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1814,Z2557⟩,⟨⟨(R Z601 u5 5),Z3577,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4066,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1976 7),Z2689⟩,⟨⟨(R u112 Z778 112),Z3778,(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1505 u32 32),(R Z2221 u123 123),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2898,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z3829,Z860,Z860⟩,Z1550,Z2257⟩,⟨⟨(R u71 Z302 71),(R u122 Z3201 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z3936,Z1003,Z1003⟩,Z1722,(R Z2407 u48 48)⟩,⟨⟨Z496,Z3424,Z496,Z496⟩,⟨(R u96 Z1200 96),Z4012,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1848,Z2626⟩,⟨⟨(R u6 Z642 6),Z3633,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1405,Z4103,Z1405,Z1405⟩,Z2043,Z2764⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2926 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z3866,Z898,Z898⟩,Z1573,Z2299⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3262 u123 123) u128 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z3952,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1754,Z2427⟩,⟨⟨Z527,Z3488,Z527,Z527⟩,⟨Z1277,Z4031,Z1277,Z1277⟩,(R u117 Z1892 117),Z2655⟩,⟨⟨Z682,Z3691,Z682,Z682⟩,⟨Z1425,Z4123,Z1425,Z1425⟩,Z2117,Z2790⟩⟩,⟨⟨⟨Z164,(R u57 Z3001 57),Z164,Z164⟩,⟨Z931,Z3898,Z931,Z931⟩,(R u96 Z1634 96),Z2337⟩,⟨⟨Z425,Z3326,Z425,Z425⟩,⟨(R u70 Z1102 70),Z3974,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1794,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z575,Z3546,Z575,Z575⟩,⟨Z1334,Z4051,Z1334,Z1334⟩,(R u70 Z1946 70),Z2677⟩,⟨⟨(R u71 Z726 71),Z3737,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1478 u125 125),Z4151,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2170,(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u122 Z3092 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z973,Z3916,Z973,Z973⟩,(R u65 Z1673 65),(R u112 Z2366 112)⟩,⟨⟨Z460,Z3376,Z460,Z460⟩,⟨(R u71 Z1148 71),Z3992,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1822,(R Z2565 u58 58)⟩,⟨⟨Z610,Z3582,Z610,Z610⟩,⟨(R (R Z1374 u89 89) u123 123),Z4071,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1991 71),Z2693⟩,⟨⟨(R u1 Z795 1),Z3784,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1511 96),Z2226,Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2907 u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,Z3837,Z872,Z872⟩,(R Z1559 u32 32),(R u112 Z2261 112)⟩,⟨⟨(R u71 Z310 71),(R (R Z3208 u125 125) u128 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z3940,Z1032,Z1032⟩,Z1733,(R u112 Z2412 112)⟩,⟨⟨Z504,Z3433,Z504,Z504⟩,⟨Z1212,Z4016,Z1212,Z1212⟩,Z1852,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z651 6),Z3645,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1409,Z4109,Z1409,Z1409⟩,(R u112 Z2051 112),Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u122 (R u121 Z2973 121) 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z3875,Z905,Z905⟩,Z1579,Z2306⟩,⟨⟨(R u1 Z373 1),(R u64 Z3269 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z3958,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1769,(R u112 Z2465 112)⟩,⟨⟨Z534,Z3500,Z534,Z534⟩,⟨(R Z1292 u58 58),Z4036,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1909 6),Z2659⟩,⟨⟨(R u7 Z694 7),Z3710,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1440,Z4129,Z1440,Z1440⟩,Z2128,Z2794⟩⟩,⟨⟨⟨Z190,(R u57 Z3011 57),Z190,Z190⟩,⟨Z939,Z3902,Z939,Z939⟩,(R (R u96 Z1638 96) u128 128),(R Z2351 u48 48)⟩,⟨⟨Z434,Z3333,Z434,Z434⟩,⟨(R u7 Z1116 7),Z3978,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1799,(R u57 Z2497 57)⟩,⟨⟨Z579,Z3564,Z579,Z579⟩,⟨Z1342,Z4056,Z1342,Z1342⟩,(R u70 Z1951 70),Z2681⟩,⟨⟨(R u71 Z732 71),Z3746,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1486,Z4156,Z1486,Z1486⟩,Z2194,Z2837⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3103 u123 123) u128 128),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z977,Z3920,Z977,Z977⟩,Z1695,(R u112 Z2371 112)⟩,⟨⟨Z471,Z3384,Z471,Z471⟩,⟨(R u71 Z1155 71),Z3996,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1826,Z2586⟩,⟨⟨Z618,Z3596,Z618,Z618⟩,⟨Z1379,Z4076,Z1379,Z1379⟩,(R u71 Z1999 71),Z2697⟩,⟨⟨(R u1 Z806 1),Z3791,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1517,Z2233,(R u64 Z2867 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2911 u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z3854,Z882,Z882⟩,(R u96 Z1564 96),(R u112 Z2267 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u64 Z3221 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u117 Z1039 117),Z3944,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1743,(R u112 Z2416 112)⟩,⟨⟨Z512,Z3441,Z512,Z512⟩,⟨(R u57 Z1226 57),Z4021,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1879,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3654,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u96 Z1413 96),Z4113,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u57 Z2070 57),(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u122 (R u121 Z2977 121) 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,Z3881,Z919,Z919⟩,(R u96 Z1616 96),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z386 1),Z3318,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1086 70),Z3962,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1775,(R u112 Z2472 112)⟩,⟨⟨Z551,Z3509,Z551,Z551⟩,⟨(R u122 Z1310 122),Z4041,(R u122 Z1310 122),(R u122 Z1310 122)⟩,(R u6 Z1923 6),Z2663⟩,⟨⟨(R u7 Z703 7),Z3716,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1454,Z4134,Z1454,Z1454⟩,(R Z2140 u58 58),Z2812⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u57 Z3015 57),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z949,Z3906,Z949,Z949⟩,(R u1 Z1647 1),(R u112 Z2357 112)⟩,⟨⟨Z443,Z3341,Z443,Z443⟩,⟨(R u7 Z1124 7),Z3982,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1806,Z2545⟩,⟨⟨Z590,Z3570,Z590,Z590⟩,⟨Z1347,Z4061,Z1347,Z1347⟩,(R u7 Z1967 7),Z2685⟩,⟨⟨(R u96 Z771 96),Z3757,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1491,Z4164,Z1491,Z1491⟩,Z2214,Z2841⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z3117 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z987,Z3926,Z987,Z987⟩,Z1704,Z2394⟩,⟨⟨Z477,Z3390,Z477,Z477⟩,⟨Z1164,Z4002,Z1164,Z1164⟩,Z1833,Z2597⟩,⟨⟨(R Z627 u69 69),Z3602,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1389,Z4081,Z1389,Z1389⟩,(R u71 Z2004 71),(R u117 Z2736 117)⟩,⟨⟨(R u65 Z830 65),Z3816,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1522 96),Z2243,Z2882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2892,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z854,Z3825,Z854,Z854⟩,Z1546,(R u112 Z2254 112)⟩,⟨⟨(R u7 Z297 7),(R u64 Z3173 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z3933,Z1000,Z1000⟩,Z1716,Z2401⟩,⟨⟨Z490,Z3415,Z490,Z490⟩,⟨(R u96 Z1194 96),Z4009,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1844,Z2618⟩,⟨⟨(R u6 Z635 6),Z3620,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u96 Z1402 96),Z4088,(R u96 Z1402 96),(R u96 Z1402 96)⟩,Z2038,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2923 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z895,Z3862,Z895,Z895⟩,(R u96 Z1570 96),Z2283⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z3949,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1749,Z2422⟩,⟨⟨Z522,Z3470,Z522,Z522⟩,⟨(R u57 Z1235 57),Z4028,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u117 Z1886 117),Z2651⟩,⟨⟨(R u70 Z676 70),Z3670,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u96 Z1419 96),Z4120,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u57 Z2080 57),(R u117 Z2786 117)⟩⟩,⟨⟨⟨Z161,(R u122 (R u121 Z2982 121) 122),Z161,Z161⟩,⟨Z926,Z3895,Z926,Z926⟩,(R u96 Z1625 96),Z2334⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3323,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1097 70),Z3971,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,(R u112 Z2483 112)⟩,⟨⟨Z560,Z3521,Z560,Z560⟩,⟨Z1328,Z4047,Z1328,Z1328⟩,(R u70 Z1940 70),Z2674⟩,⟨⟨(R u71 Z720 71),Z3724,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1475 u89 89),Z4147,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R u122 Z2160 122),Z2824⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u64 Z3069 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z959,Z3911,Z959,Z959⟩,(R u1 Z1659 1),Z2362⟩,⟨⟨Z454,Z3372,Z454,Z454⟩,⟨(R u71 Z1142 71),Z3987,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1815,Z2560⟩,⟨⟨(R Z602 u5 5),Z3578,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4067,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1977 7),Z2690⟩,⟨⟨(R u112 (R u96 Z781 96) 112),Z3780,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,(R u96 Z1508 96),(R (R Z2222 u105 105) u123 123),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2901,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,Z3830,Z863,Z863⟩,Z1552,Z2258⟩,⟨⟨(R u71 Z303 71),(R u122 Z3202 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z3937,Z1004,Z1004⟩,Z1727,(R u112 Z2409 112)⟩,⟨⟨Z500,Z3425,Z500,Z500⟩,⟨Z1202,Z4013,Z1202,Z1202⟩,Z1849,Z2627⟩,⟨⟨(R u6 Z644 6),Z3641,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u96 Z1406 96),Z4104,(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R u112 Z2045 112),Z2765⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z900,Z3868,Z900,Z900⟩,Z1575,Z2301⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1067 6),Z3955,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1760,Z2434⟩,⟨⟨Z529,Z3491,Z529,Z529⟩,⟨Z1283,Z4032,Z1283,Z1283⟩,(R u117 Z1895 117),Z2656⟩,⟨⟨Z686,Z3696,Z686,Z686⟩,⟨Z1428,Z4125,Z1428,Z1428⟩,Z2119,Z2791⟩⟩,⟨⟨⟨Z187,(R u57 Z3002 57),Z187,Z187⟩,⟨Z933,Z3899,Z933,Z933⟩,(R (R u96 Z1635 96) u128 128),Z2339⟩,⟨⟨Z428,Z3327,Z428,Z428⟩,⟨(R u70 Z1103 70),Z3975,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1795,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z576,Z3547,Z576,Z576⟩,⟨Z1336,Z4052,Z1336,Z1336⟩,(R u70 Z1947 70),Z2678⟩,⟨⟨(R u71 Z727 71),Z3739,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4152,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2185,(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u122 Z3093 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z974,Z3917,Z974,Z974⟩,(R u65 Z1679 65),(R u112 Z2367 112)⟩,⟨⟨Z463,Z3378,Z463,Z463⟩,⟨(R u71 Z1150 71),Z3993,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1823,(R Z2566 u58 58)⟩,⟨⟨Z612,Z3589,Z612,Z612⟩,⟨Z1375,Z4073,Z1375,Z1375⟩,(R u71 Z1993 71),Z2694⟩,⟨⟨(R u1 Z798 1),Z3786,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,Z2227,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2908,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z3839,Z873,Z873⟩,(R u96 Z1561 96),(R u112 Z2262 112)⟩,⟨⟨(R u71 Z311 71),Z3211,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u117 Z1034 117),Z3941,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1736,(R u112 Z2413 112)⟩,⟨⟨Z506,Z3436,Z506,Z506⟩,⟨(R u57 Z1220 57),Z4017,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1863,(R Z2643 u113 113)⟩,⟨⟨(R u6 Z653 6),Z3651,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1410,Z4110,Z1410,Z1410⟩,(R u112 Z2054 112),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u122 (R u121 Z2974 121) 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z3876,Z907,Z907⟩,Z1586,Z2311⟩,⟨⟨(R u1 Z376 1),(R u64 Z3275 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1074 6),Z3959,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1772,(R u112 Z2466 112)⟩,⟨⟨Z537,Z3501,Z537,Z537⟩,⟨(R Z1293 u58 58),Z4037,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1915 6),Z2660⟩,⟨⟨(R u7 Z695 7),Z3712,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1450,Z4130,Z1450,Z1450⟩,Z2132,Z2805⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3012 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z942,Z3903,Z942,Z942⟩,(R (R u96 Z1639 96) u128 128),(R Z2353 u48 48)⟩,⟨⟨Z437,Z3335,Z437,Z437⟩,⟨(R u7 Z1118 7),Z3979,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1801,(R u57 Z2502 57)⟩,⟨⟨Z580,Z3566,Z580,Z580⟩,⟨Z1344,Z4057,Z1344,Z1344⟩,Z1952,Z2682⟩,⟨⟨Z735,Z3749,Z735,Z735⟩,⟨Z1487,Z4157,Z1487,Z1487⟩,Z2195,Z2838⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z3106 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z978,Z3921,Z978,Z978⟩,Z1696,Z2380⟩,⟨⟨Z472,Z3385,Z472,Z472⟩,⟨(R u71 Z1156 71),Z3997,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1828,(R u122 Z2587 122)⟩,⟨⟨Z619,Z3598,Z619,Z619⟩,⟨Z1383,Z4078,Z1383,Z1383⟩,(R u71 Z2000 71),Z2699⟩,⟨⟨(R u1 Z811 1),Z3792,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1518 96),Z2237,(R u64 Z2868 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2919 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z884,Z3858,Z884,Z884⟩,(R u96 Z1565 96),(R u112 Z2268 112)⟩,⟨⟨Z315,Z3226,Z315,Z315⟩,⟨Z1041,Z3945,Z1041,Z1041⟩,Z1744,(R u112 Z2418 112)⟩,⟨⟨Z513,Z3443,Z513,Z513⟩,⟨(R u57 Z1229 57),Z4022,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1880,Z2647⟩,⟨⟨(R u70 Z668 70),Z3656,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u96 Z1414 96),Z4114,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u57 Z2072 57),(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u122 (R u121 Z2978 121) 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,Z3882,Z921,Z921⟩,(R u96 Z1618 96),(R Z2326 u125 125)⟩,⟨⟨Z391,Z3319,Z391,Z391⟩,⟨(R u70 Z1089 70),Z3965,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1777,(R u112 Z2474 112)⟩,⟨⟨Z552,Z3512,Z552,Z552⟩,⟨Z1312,Z4042,Z1312,Z1312⟩,(R u6 Z1924 6),Z2664⟩,⟨⟨(R u7 Z704 7),Z3718,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1456,Z4136,Z1456,Z1456⟩,(R Z2141 u58 58),Z2813⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3052,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z950,Z3907,Z950,Z950⟩,(R u1 Z1649 1),(R u112 Z2358 112)⟩,⟨⟨Z448,Z3351,Z448,Z448⟩,⟨(R u7 Z1127 7),Z3983,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1808,Z2547⟩,⟨⟨Z592,Z3572,Z592,Z592⟩,⟨Z1348,Z4062,Z1348,Z1348⟩,(R u7 Z1968 7),Z2686⟩,⟨⟨(R u112 Z772 112),Z3763,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1499,Z4165,Z1499,Z1499⟩,(R (R Z2217 u105 105) u123 123),(R u117 Z2843 117)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z3118 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z990,Z3927,Z990,Z990⟩,Z1705,Z2395⟩,⟨⟨Z478,Z3408,Z478,Z478⟩,⟨Z1176,Z4003,Z1176,Z1176⟩,Z1837,Z2610⟩,⟨⟨(R Z628 u69 69),Z3603,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1390,Z4083,Z1390,Z1390⟩,Z2005,(R u117 Z2742 117)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3817,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1523 96),(R u112 Z2250 112),Z2886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460791 ok2460791)
