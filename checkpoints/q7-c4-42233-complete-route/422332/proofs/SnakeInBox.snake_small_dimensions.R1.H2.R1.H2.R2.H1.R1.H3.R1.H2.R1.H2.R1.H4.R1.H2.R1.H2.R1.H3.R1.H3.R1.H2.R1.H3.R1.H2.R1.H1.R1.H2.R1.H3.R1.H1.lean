import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2477037 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506473) (lf 155653) (lf 155653)) (node (lf 128104984289445) (lf 139653010145376) (lf 128104984289445) (lf 128104984289445)) (lf 48933703852103) (lf 16040927431)) (node (node (lf 1695879) (lf 3359083) (lf 1695879) (lf 1695879)) (lf 62126769446959) (lf 7449862223) (lf 16980484269)) (node (node (lf 84628054252196339615170568) (lf 16107217008) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12953526455) (lf 15101272277) (lf 17114816747)) (node (node (lf 35736342732825) (lf 109961363914776) (lf 35736342732825) (lf 35736342732825)) (lf 1144019871287656622) (lf 8265136760400524181660) (lf 9482770506747171569856))) (node (node (node (lf 172037) (lf 3391803) (lf 172037) (lf 172037)) (lf 95669055742114) (lf 8560226109437932765320) (lf 16712016073)) (node (node (lf 1812127763) (lf 3408249) (lf 1812127763) (lf 1812127763)) (lf 1466531) (lf 62128917192783) (lf 140203907735727)) (node (node (lf 10404368998033204142098) (lf 12885426183) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288604825) (lf 136904298930377) (lf 1153060609606910140)) (node (node (lf 1335331) (lf 131952670539816) (lf 1335331) (lf 1335331)) (lf 141300197744825) (lf 17114603743) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 3227973) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906218155) (lf 129207314768067) (lf 61030076604459)) (node (node (lf 14295408787) (lf 3383707) (lf 14295408787) (lf 14295408787)) (lf 1499191) (lf 51132995510293) (lf 13577312605488510795824)) (node (node (lf 14832345243) (lf 16912539772) (lf 14832345243) (lf 14832345243)) (lf 68723839311901) (lf 1126021967399051466) (lf 141304358887615)) (node (node (lf 11342749859) (lf 119859653066816) (lf 11342749859) (lf 11342749859)) (lf 1450199766641705027) (lf 106389051217826615441096736) (lf 3391763))) (node (node (node (lf 1417349) (lf 3391829) (lf 1417349) (lf 1417349)) (lf 7449600047) (lf 14832771277) (lf 62129722712109)) (node (node (lf 12282175639) (lf 11274616837) (lf 12282175639) (lf 12282175639)) (lf 855785096552530086) (lf 14899937478) (lf 991317)) (node (node (lf 86441664369572614550798358) (lf 14630920282) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823350956087) (lf 123709890978005) (lf 141304358969537)) (node (node (lf 11745435815) (lf 123159530176596) (lf 11745435815) (lf 11745435815)) (lf 14295867589) (lf 123709622460577) (lf 3359007)))) (node (node (node (node (lf 1204357) (lf 3440941) (lf 1204357) (lf 1204357)) (node (lf 8560118005452542083208) (lf 139653681234026) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 99135164195684672269221896) (lf 15973810374)) (node (node (lf 927837191354318982) (lf 3342701) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446953) (lf 16040730831) (lf 62129856929871)) (node (node (lf 101715094462613) (lf 16912523388) (lf 101715094462613) (lf 101715094462613)) (lf 106115288719529) (lf 15101272265) (lf 2072701)) (node (node (lf 87045020344130017658339344) (lf 128653061865496) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1581121) (lf 1826911) (lf 3162371))) (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (lf 1417261) (lf 1663051) (lf 16175145161)) (node (node (lf 12013707411) (lf 3506553) (lf 12013707411) (lf 12013707411)) (lf 12685090995) (lf 62128917192777) (lf 140203773485263)) (node (node (lf 120407194820755) (lf 14227767303) (lf 120407194820755) (lf 120407194820755)) (lf 9150449853405433495704) (lf 1794139) (lf 2089087)) (node (node (lf 1306066984232058915) (lf 105565330604086) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115288670369) (lf 14967070927) (lf 3178765))) (node (node (node (lf 7379454313395251101828) (lf 3260743) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992677) (lf 1679437) (lf 1630363545428901930)) (node (node (lf 14295474325) (lf 3506559) (lf 14295474325) (lf 14295474325)) (lf 11437260579666835849238) (lf 121510599237781) (lf 141303419347177)) (node (node (lf 12684861589) (lf 10201735192) (lf 12684861589) (lf 12684861589)) (lf 16980123837) (lf 1126021967331803290) (lf 140203773386943)) (node (node (lf 11611218085) (lf 136352327729216) (lf 11611218085) (lf 11611218085)) (lf 111063963566275) (lf 12986944727638820388896) (lf 3162391))) (node (node (node (lf 918828892453732484) (lf 3391835) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819243183) (lf 15906611405) (lf 16175177963)) (node (node (lf 12282224791) (lf 12885426181) (lf 12282224791) (lf 12282224791)) (lf 855784546461073558) (lf 14899789974) (lf 206716306915384)) (node (node (lf 14966595743) (lf 15704662122) (lf 14966595743) (lf 14966595743)) (lf 8523341871) (lf 121510733455565) (lf 141304224751857)) (node (node (lf 12282355879) (lf 138552693194836) (lf 12282355879) (lf 12282355879)) (lf 1468213065706651654) (lf 9445746397716005126304) (lf 3277089)))) (node (node (node (node (lf 1335431) (lf 3260721) (lf 1335431) (lf 1335431)) (node (lf 7181017131) (lf 138555109113976) (lf 7181017131) (lf 7181017131)) (lf 114912455614661) (lf 15973531814)) (node (node (lf 401425) (lf 3441009) (lf 401425) (lf 401425)) (lf 106114751783081) (lf 14966972615) (lf 69826438324303)) (node (node (lf 7969714099905612644488) (lf 1187847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297257) (lf 14564270233) (lf 141304224768189)) (node (node (lf 106113677893785) (lf 139648178307096) (lf 106113677893785) (lf 106113677893785)) (lf 11806208975238779568176) (lf 69825498701903) (lf 3227907))) (node (node (node (lf 188423) (lf 3473729) (lf 188423) (lf 188423)) (lf 7315267629) (lf 12175328513094859710530) (lf 15638012073)) (node (node (lf 801725406134829203) (lf 3375485) (lf 801725406134829203) (lf 801725406134829203)) (lf 12685090981) (lf 132506252353741) (lf 9372026984762365821102)) (node (node (lf 2214830107) (lf 15033171975) (lf 2214830107) (lf 2214830107)) (lf 172627486801946) (lf 1558297154291458122) (lf 210015244501054)) (node (node (lf 11476983971) (lf 123157516910646) (lf 11476983971) (lf 11476983971)) (lf 9445602264933595545760) (lf 17114587343) (lf 3293453))) (node (node (node (lf 237573) (lf 3424585) (lf 237573) (lf 237573)) (lf 1433647) (lf 5436448837) (lf 1126030764565946570)) (node (node (lf 30238247673875) (lf 1089543) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579666835849238) (lf 120960776315028) (lf 9445818464107210014896)) (node (node (lf 2214846491) (lf 12215001142) (lf 2214846491) (lf 2214846491)) (lf 16980091037) (lf 68725987057755) (lf 1153061708313116862)) (node (node (lf 1368103) (lf 119860189937736) (lf 1368103) (lf 1368103)) (lf 117111478853827) (lf 123710025179345) (lf 3375385))) (node (node (node (lf 253959) (lf 3342687) (lf 253959) (lf 253959)) (lf 16040452267) (lf 5436465223) (lf 139104127639757)) (node (node (lf 31338296188951) (lf 14227767301) (lf 31338296188951) (lf 31338296188951)) (lf 66524816023607) (lf 53332287332377) (lf 136904835801273)) (node (node (lf 12819095703) (lf 16644186232) (lf 12819095703) (lf 12819095703)) (lf 106115691372719) (lf 139103053766813) (lf 141304224686273)) (node (node (lf 10920724719606218145828) (lf 131956025983066) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 13893181639) (lf 15906709669) (lf 3227941)))) (node (node (node (node (lf 1597603) (lf 3473719) (lf 1597603) (lf 1597603)) (lf 96218878664867) (lf 128107132035271) (lf 1908905)) (node (node (lf 1450129) (lf 3539313) (lf 1450129) (lf 1450129)) (lf 8855234388183685070992) (lf 1712209) (lf 17114734831)) (node (node (lf 1269787) (lf 11274616839) (lf 1269787) (lf 1269787)) (lf 16711688377) (lf 123709622493337) (lf 141304224653501)) (node (node (lf 8264866511433774596240) (lf 116559507521576) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11806208974138999439392) (lf 12913153249393756454942) (lf 3350935))) (node (node (node (lf 1237127) (lf 3391811) (lf 1237127) (lf 1237127)) (lf 90673421238059478307651620) (lf 129207314784459) (lf 1925227)) (node (node (lf 10268876947) (lf 3473789) (lf 10268876947) (lf 10268876947)) (lf 103366442500244) (lf 8855446076609906933904) (lf 62129722499121)) (node (node (lf 6241361941) (lf 16107233392) (lf 6241361941) (lf 6241361941)) (lf 4362575917) (lf 122610379350219) (lf 141304358985967)) (node (node (lf 1351717) (lf 138550679928886) (lf 1351717) (lf 1351717)) (lf 1597507) (lf 53332690051105) (lf 3244303))) (node (node (node (lf 1286289) (lf 3342667) (lf 1286289) (lf 1286289)) (lf 7449485359) (lf 13758980293) (lf 1126030764498567338)) (node (node (lf 10256632915856606773254) (lf 1089553) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 101717107859607) (lf 14967054535) (lf 9445818463007429755056)) (node (node (lf 2080595991) (lf 13422960712) (lf 2080595991) (lf 2080595991)) (lf 4362592303) (lf 53332555767885) (lf 141304359002337)) (node (node (lf 10846928735012479320070) (lf 136352864600136) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14295802051) (lf 141302345474265) (lf 3490073))) (node (node (node (lf 1433745) (lf 3473761) (lf 1433745) (lf 1433745)) (lf 8781505959783715651750) (lf 6375989323) (lf 16175177901)) (node (node (lf 48930482233353) (lf 15033171973) (lf 48930482233353) (lf 48930482233353)) (lf 35737953443865) (lf 66526963769417) (lf 136904768684216)) (node (node (lf 1318945) (lf 17046839422) (lf 1318945) (lf 1318945)) (lf 140200686117023) (lf 139103322218701) (lf 141303956119745)) (node (node (lf 10920724719606218129416) (lf 128657893703776) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 13893165251) (lf 15839592612) (lf 3309863))))) (node (node (node (node (node (lf 286725) (lf 3522857) (lf 286725) (lf 286725)) (node (lf 128105521225897) (lf 131957099724906) (lf 128105521225897) (lf 128105521225897)) (lf 44535120453641) (lf 16040927399)) (node (node (lf 1433759) (lf 3391851) (lf 1433759) (lf 1433759)) (lf 35737416605737) (lf 100949364644900102929465414) (lf 9298240007368015970476)) (node (node (lf 84628054252200188107210760) (lf 16643981317) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416639145) (lf 14564368585) (lf 17114816731)) (node (node (lf 53328528777241) (lf 116558433779736) (lf 53328528777241) (lf 53328528777241)) (lf 1144019871287656606) (lf 9298167940976811278492) (lf 9482770506746634698944))) (node (node (node (lf 303109) (lf 3440955) (lf 303109) (lf 303109)) (lf 128654538801323) (lf 8560262138234951729288) (lf 16712016041)) (node (node (lf 1234000593027235859) (lf 3424633) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1466515) (lf 53331750395977) (lf 17114718443)) (node (node (lf 87421711769747) (lf 12886007872) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184553) (lf 136904298930329) (lf 1153060609606779068)) (node (node (lf 2617548835) (lf 136350717116456) (lf 2617548835) (lf 2617548835)) (lf 141300197744817) (lf 15101321375) (lf 3547567))) (node (node (node (lf 110512261243017) (lf 3342661) (lf 110512261243017) (lf 110512261243017)) (lf 11879686309) (lf 981897982156300482) (lf 1630363545496281162)) (node (node (lf 10537345173) (lf 3408255) (lf 10537345173) (lf 10537345173)) (lf 34638441930775) (lf 6241820693) (lf 1657386792661942320)) (node (node (lf 10805813397) (lf 17046683655) (lf 10805813397) (lf 10805813397)) (lf 11658900736126696652828) (lf 999920078253801626) (lf 141304358756543)) (node (node (lf 11611185315) (lf 123158187999296) (lf 11611185315) (lf 11611185315)) (lf 13356277955) (lf 12986944728738600517664) (lf 3178773))) (node (node (node (lf 1417373) (lf 3424597) (lf 1417373) (lf 1417373)) (lf 91277957943850287122169894) (lf 15906513101) (lf 68727060930605)) (node (node (lf 100615985488019) (lf 11275378728) (lf 100615985488019) (lf 100615985488019)) (lf 855785096552530070) (lf 14899937430) (lf 1024085)) (node (node (lf 10805829787) (lf 15033171985) (lf 10805829787) (lf 10805829787)) (lf 69823350956079) (lf 123709890977997) (lf 141304358904033)) (node (node (lf 12282306727) (lf 128657088397396) (lf 12282306727) (lf 12282306727)) (lf 7822338331541218279556) (lf 9445746397716005191888) (lf 3522847)))) (node (node (node (node (lf 1335429) (lf 3440943) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034123400) (lf 136355548954736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12101460469257547055112) (lf 15973810342)) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (lf 91882494582086001678942224) (lf 13893198023) (lf 62129856929839)) (node (node (lf 119307280490633) (lf 17046683653) (lf 119307280490633) (lf 119307280490633)) (lf 106115288719513) (lf 16711950553) (lf 1711436585126035516)) (node (node (lf 87046200935750735069642768) (lf 131951596797976) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356162593) (lf 53332690034767) (lf 3187075))) (node (node (node (lf 1351813) (lf 3375425) (lf 1351813) (lf 1351813)) (lf 3288703019) (lf 58829979623499) (lf 16175145129)) (node (node (lf 10403111059) (lf 3539321) (lf 10403111059) (lf 10403111059)) (lf 12416606373) (lf 101553901350691461298487312) (lf 140203773485231)) (node (node (lf 86871888846994) (lf 14228185172) (lf 86871888846994) (lf 86871888846994)) (lf 4093992987) (lf 52233044189259) (lf 69826438225983)) (node (node (lf 11208532131) (lf 109963377180726) (lf 11208532131) (lf 11208532131)) (lf 141300197695665) (lf 17114587355) (lf 3195149))) (node (node (node (lf 237585) (lf 3342663) (lf 237585) (lf 237585)) (lf 15906218149) (lf 5436448843) (lf 138004750246123)) (node (node (lf 7822122132367603810436) (lf 3539327) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1396149973103861798) (lf 119311307415701) (lf 141303419314385)) (node (node (lf 14832345237) (lf 11274616849) (lf 14832345237) (lf 14832345237)) (lf 139101174472877) (lf 1810525) (lf 1153061709118554334)) (node (node (lf 11611218085) (lf 138551351017536) (lf 11611218085) (lf 11611218085)) (lf 1613893) (lf 123710025212121) (lf 3211543))) (node (node (node (lf 253969) (lf 3490139) (lf 253969) (lf 253969)) (lf 16040468655) (lf 8707854109071898132676) (lf 16980484331)) (node (node (lf 6715326495144419672198) (lf 12885991488) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1515577) (lf 1777753) (lf 141303956185305)) (node (node (lf 10671579287) (lf 16107044881) (lf 10671579287) (lf 10671579287)) (lf 8523341855) (lf 139103053766869) (lf 141304224751841)) (node (node (lf 6715398561535624495238) (lf 139652204838996) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1468216364241534982) (lf 9445746397715736690848) (lf 3391779)))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 7181033515) (lf 139654620758136) (lf 7181033515) (lf 7181033515)) (lf 119310502125765) (lf 1974505)) (node (node (lf 663569) (lf 3457393) (lf 663569) (lf 663569)) (lf 132504104607919) (lf 16040714439) (lf 69826438324271)) (node (node (lf 7969822186296669536392) (lf 1187975) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297241) (lf 16711884953) (lf 139105067180221)) (node (node (lf 123708011454621) (lf 100066832859176) (lf 123708011454621) (lf 123708011454621)) (lf 11806208975238779568160) (lf 69825498701855) (lf 3252619))) (node (node (node (lf 319495) (lf 3506497) (lf 319495) (lf 319495)) (lf 4094009381) (lf 113813212455107) (lf 136905372803273)) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (lf 12416491669) (lf 8265082710607389065360) (lf 1974385)) (node (node (lf 4093878299) (lf 15033491552) (lf 4093878299) (lf 4093878299)) (lf 172627352436762) (lf 1558297154291458074) (lf 1720444884026638398)) (node (node (lf 12013854883) (lf 128655075131446) (lf 12013854883) (lf 12013854883)) (lf 9445602264933595480224) (lf 17114587295) (lf 3326221))) (node (node (node (lf 368645) (lf 3457353) (lf 368645) (lf 368645)) (lf 3288719403) (lf 6241787981) (lf 1126030764565946538)) (node (node (lf 30238650343447) (lf 1106053) (lf 30238650343447) (lf 30238650343447)) (lf 1396149973036613654) (lf 118761551593620) (lf 8892402629997261095088)) (node (node (lf 2214846487) (lf 12885426193) (lf 2214846487) (lf 2214846487)) (lf 1135012671898615964) (lf 53332555816989) (lf 1148555359906676926)) (node (node (lf 25841275035683) (lf 123158724870216) (lf 25841275035683) (lf 25841275035683)) (lf 13490495683) (lf 141302345490641) (lf 3408153))) (node (node (node (lf 647215) (lf 3375457) (lf 647215) (lf 647215)) (lf 12819226791) (lf 6376005711) (lf 139104127639725)) (node (node (lf 48930482233367) (lf 14228168788) (lf 48930482233367) (lf 48930482233367)) (lf 31339772715033) (lf 66526426865737) (lf 140754200363224)) (node (node (lf 14966579351) (lf 16912449553) (lf 14966579351) (lf 14966579351)) (lf 106115691372703) (lf 123709890928845) (lf 141304224555201)) (node (node (lf 10920688686960707141640) (lf 136354072559706) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 13893181639) (lf 15637979301) (lf 3211559)))) (node (node (node (node (lf 873787397950718084) (lf 3506487) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204361732267) (lf 119311039013061) (lf 16712081641)) (node (node (lf 1712273) (lf 3342709) (lf 1712273) (lf 1712273)) (lf 8855301943827497320592) (lf 53331750412365) (lf 16175194319)) (node (node (lf 6107144219) (lf 11275395112) (lf 6107144219) (lf 6107144219)) (lf 12416524441) (lf 136903762026697) (lf 141304224522429)) (node (node (lf 8265006124671624773776) (lf 119858042454056) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691421881) (lf 15101321435) (lf 3416479))) (node (node (node (lf 1368199) (lf 3424579) (lf 1368199) (lf 1368199)) (lf 11879686315) (lf 120410416439491) (lf 61030211084363)) (node (node (lf 117108257235091) (lf 3506557) (lf 117108257235091) (lf 117108257235091)) (lf 101167016476820) (lf 8855446076609772716176) (lf 1657386792662171728)) (node (node (lf 10805813403) (lf 16643981319) (lf 10805813403) (lf 10805813403)) (lf 4362575901) (lf 138003676373211) (lf 141304358985951)) (node (node (lf 1315075282931302404) (lf 139650191573046) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 4765294659) (lf 53332689952801) (lf 3260687))) (node (node (node (lf 1417361) (lf 3359055) (lf 1417361) (lf 1417361)) (lf 3154468903) (lf 14832738507) (lf 1941613)) (node (node (lf 10268893331) (lf 1187973) (lf 10268893331) (lf 10268893331)) (lf 105015642841239) (lf 14967054487) (lf 2056371)) (node (node (lf 4228112407) (lf 14227767313) (lf 4228112407) (lf 4228112407)) (lf 4362592287) (lf 68725987057749) (lf 141304359002305)) (node (node (lf 100616656707747) (lf 138551887888456) (lf 100616656707747) (lf 100616656707747)) (lf 117111747322053) (lf 141302345474257) (lf 3162395))) (node (node (node (lf 1695889) (lf 3490145) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 7449731147) (lf 139104396091597)) (node (node (lf 84626873552489231146975240) (lf 15033475168) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524816023593) (lf 53332287234073) (lf 17114833147)) (node (node (lf 35736342749209) (lf 92369177608216) (lf 35736342749209) (lf 35736342749209)) (lf 140200551833775) (lf 139103322218653) (lf 141303419248833)) (node (node (lf 97318121824421) (lf 131956428636256) (lf 97318121824421) (lf 97318121824421)) (lf 1630403) (lf 15570862244) (lf 3375401))))) (node (node (node (node (node (lf 548869) (lf 3162411) (lf 548869) (lf 548869)) (node (lf 6789194545579406164104) (lf 136355146301546) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 48933703852041) (lf 15637995687)) (node (node (lf 1695903) (lf 3457387) (lf 1695903) (lf 1695903)) (lf 62125695672361) (lf 14027448519) (lf 1957999)) (node (node (lf 84628054252200188107194376) (lf 16644087928) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12416639129) (lf 16711885013) (lf 16846250203)) (node (node (lf 53330676293661) (lf 119856968712216) (lf 53330676293661) (lf 53330676293661)) (lf 1144019871287591070) (lf 9298154428528259072156) (lf 9482770504547611443392))) (node (node (node (lf 565253) (lf 3506491) (lf 565253) (lf 565253)) (lf 128654404575394) (lf 8560262142083443769480) (lf 15638012073)) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (lf 12282388643) (lf 62127843418185) (lf 16040943823)) (node (node (lf 120407194837147) (lf 13422362631) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184537) (lf 136903761928345) (lf 1139548160517701820)) (node (node (lf 2885984291) (lf 138549740404776) (lf 2885984291) (lf 2885984291)) (lf 141300197744801) (lf 140202833862863) (lf 3383707))) (node (node (node (lf 6198790635083801870468) (lf 3162439) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12685025453) (lf 1053955576194228418) (lf 1630363545496281130)) (node (node (lf 117108525703317) (lf 3441023) (lf 117108525703317) (lf 117108525703317)) (lf 31339772698647) (lf 12544200349672429617172) (lf 1657386792527724592)) (node (node (lf 12684894365) (lf 17046757502) (lf 12684894365) (lf 12684894365)) (lf 12953559213) (lf 1126021967399051418) (lf 140204578824383)) (node (node (lf 11611185315) (lf 128655746220096) (lf 11611185315) (lf 11611185315)) (lf 13624713411) (lf 12986944728738600452128) (lf 3227925))) (node (node (node (lf 1679517) (lf 3473749) (lf 1679517) (lf 1679517)) (lf 11879702699) (lf 14832738501) (lf 13429734148749316948012)) (node (node (lf 10671546515) (lf 12214255621) (lf 10671546515) (lf 10671546515)) (lf 828762948696850582) (lf 14497136790) (lf 204517485248596)) (node (node (lf 10805829783) (lf 15033573472) (lf 10805829783) (lf 10805829783)) (lf 69823350956063) (lf 139103322218715) (lf 141304358904001)) (node (node (lf 11745419427) (lf 131955623329876) (lf 11745419427) (lf 11745419427)) (lf 1630279) (lf 8302034753247350751392) (lf 3178785)))) (node (node (node (node (lf 1597573) (lf 3522863) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034107016) (lf 138554572243056) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12101460473106039095304) (lf 15570878630)) (node (node (lf 139273) (lf 3375473) (lf 139273) (lf 139273)) (lf 91882494649641645491191824) (lf 14966972619) (lf 69826572574799)) (node (node (lf 119309428007061) (lf 17046741118) (lf 119309428007061) (lf 119309428007061)) (lf 136902151184567) (lf 15101272217) (lf 141304224768237)) (node (node (lf 87046201075363972919820304) (lf 136349643374616) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738221944865) (lf 69825498701915) (lf 3195139))) (node (node (node (lf 1613957) (lf 3408193) (lf 1613957) (lf 1613957)) (lf 7315234859) (lf 58829979639883) (lf 16712016073)) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (lf 12685041829) (lf 132505178595529) (lf 17114718415)) (node (node (lf 119857371906203) (lf 14630469639) (lf 119857371906203) (lf 119857371906203)) (lf 4228210715) (lf 51133398212635) (lf 210015244632158)) (node (node (lf 11476967587) (lf 116560447045686) (lf 11476967587) (lf 11476967587)) (lf 7121298999747529801888) (lf 14967070879) (lf 3244301))) (node (node (node (lf 368657) (lf 3375433) (lf 368657) (lf 368657)) (lf 15906349229) (lf 5167996997) (lf 131407546245323)) (node (node (lf 1237015) (lf 57349) (lf 1237015) (lf 1237015)) (lf 1396149973103861782) (lf 121510330671253) (lf 141303419314353)) (node (node (lf 14832607389) (lf 11275477032) (lf 14832607389) (lf 14832607389)) (lf 139101174472861) (lf 53332555817045) (lf 1153061709118554302)) (node (node (lf 1384613) (lf 139650862661696) (lf 1384613) (lf 1384613)) (lf 46734143692867) (lf 141302345490653) (lf 3227927))) (node (node (node (lf 385041) (lf 3342685) (lf 385041) (lf 385041)) (lf 11745452199) (lf 1695823) (lf 15906726093)) (node (node (lf 1253401) (lf 13422362629) (lf 1253401) (lf 1253401)) (lf 35737953558569) (lf 53332287332425) (lf 141303956185273)) (node (node (lf 12819095707) (lf 16107315312) (lf 12819095707) (lf 12819095707)) (lf 69823216672815) (lf 121510733455517) (lf 141304224751809)) (node (node (lf 1384489) (lf 123159932829786) (lf 1384489) (lf 1384489)) (lf 13490512067) (lf 9445746396616225063072) (lf 3178789)))) (node (node (node (node (lf 1335443) (lf 3408183) (lf 1335443) (lf 1335443)) (node (lf 7181000739) (lf 139654889193596) (lf 7181000739) (lf 7181000739)) (lf 128106595147973) (lf 2040041)) (node (node (lf 1187977) (lf 3482023) (lf 1187977) (lf 1187977)) (lf 132504104607917) (lf 16040845519) (lf 16175194347)) (node (node (lf 7969822190145161576584) (lf 10200743943) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12953526441) (lf 123709622493385) (lf 139105067049149)) (node (node (lf 123708011454617) (lf 105564391079976) (lf 123708011454617) (lf 123708011454617)) (lf 11806208975238779502624) (lf 69825364451407) (lf 3285391))) (node (node (node (lf 581639) (lf 3522881) (lf 581639) (lf 581639)) (lf 7315234853) (lf 120410416455883) (lf 136905372803241)) (node (node (lf 10182981046450943836164) (lf 3416479) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12684927125) (lf 8855378520966094717072) (lf 62129856946225)) (node (node (lf 4093911069) (lf 15704342535) (lf 4093911069) (lf 4093911069)) (lf 172627486654490) (lf 1558296054712582170) (lf 1720444884026638398)) (node (node (lf 12013887651) (lf 131953610063926) (lf 12013887651) (lf 12013887651)) (lf 9445602264933327044768) (lf 9371954918371161129118) (lf 3162383))) (node (node (node (lf 368669) (lf 3490121) (lf 368669) (lf 368669)) (lf 3288719399) (lf 7315529805) (lf 1071986469458493610)) (node (node (lf 30238650327059) (lf 139269) (lf 30238650327059) (lf 30238650327059)) (lf 105015777091751) (lf 120960574849172) (lf 9445818464107209818288)) (node (node (lf 4228128799) (lf 12886089792) (lf 4228128799) (lf 4228128799)) (lf 1564735) (lf 68725718605909) (lf 141304359002361)) (node (node (lf 30239321546787) (lf 128656283091016) (lf 30239321546787) (lf 30239321546787)) (lf 117111747289283) (lf 123710025113761) (lf 3424537))) (node (node (node (lf 9961593105864873607174) (lf 3408225) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452263) (lf 7449747535) (lf 16980517101)) (node (node (lf 48932092846103) (lf 14630469637) (lf 48932092846103) (lf 48932092846103)) (lf 66524279136297) (lf 48933972287513) (lf 140754200363192)) (node (node (lf 14966841503) (lf 16912621692) (lf 14966841503) (lf 14966841503)) (lf 140200686117047) (lf 139103322218709) (lf 141303956250849)) (node (node (lf 10920724715757726105608) (lf 138553095848026) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1646791) (lf 15906414757) (lf 3227943)))) (node (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (lf 129204227498147) (lf 128107132035269) (lf 16175145161)) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (lf 8855301943827363070096) (lf 53331750412361) (lf 16175194287)) (node (node (lf 6107160603) (lf 12214255623) (lf 6107160603) (lf 6107160603)) (lf 16711622825) (lf 119311307448473) (lf 139104127525053)) (node (node (lf 8265006124671624741008) (lf 123156577386536) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 141300197744829) (lf 140202833862875) (lf 3449251))) (node (node (node (lf 1630343) (lf 3178821) (lf 1630343) (lf 1630343)) (lf 11611234469) (lf 129206509461699) (lf 61030211084331)) (node (node (lf 10537312403) (lf 3539325) (lf 10537312403) (lf 10537312403)) (lf 103366039732372) (lf 1744981) (lf 1657386792662171696)) (node (node (lf 10537361557) (lf 16644104312) (lf 10537361557) (lf 10537361557)) (lf 8389140541) (lf 138003542139035) (lf 141304358985919)) (node (node (lf 95119098552483) (lf 109964048269376) (lf 95119098552483) (lf 95119098552483)) (lf 5033730115) (lf 53332287299617) (lf 3293455))) (node (node (node (lf 1679505) (lf 3342673) (lf 1679505) (lf 1679505)) (lf 4228243495) (lf 15906480331) (lf 68727060930667)) (node (node (lf 100615985504407) (lf 10200743941) (lf 100615985504407) (lf 100615985504407)) (lf 100617327796375) (lf 14564253847) (lf 2048178)) (node (node (lf 6375596055) (lf 14228267092) (lf 6375596055) (lf 6375596055)) (lf 8523358271) (lf 53332555767837) (lf 141304358969585)) (node (node (lf 11342766243) (lf 139651399532616) (lf 11342766243) (lf 11342766243)) (lf 13758963909) (lf 141302345474209) (lf 3195163))) (node (node (node (lf 1302663) (lf 3514795) (lf 1302663) (lf 1302663)) (lf 35737416622121) (lf 6375989319) (lf 139104396091565)) (node (node (lf 84628054144109948558278664) (lf 15704342533) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 66524816023577) (lf 66526963769369) (lf 16980599019)) (node (node (lf 53328528793625) (lf 100065759117336) (lf 53328528793625) (lf 53328528793625)) (lf 140200551833759) (lf 139103053717709) (lf 9482770506747171700960)) (node (node (lf 101716168335525) (lf 136354475212896) (lf 101716168335525) (lf 101716168335525)) (lf 1695943) (lf 15839297700) (lf 3424553))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3260715) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560081976655523119240) (lf 138554169589866) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12101460473106039095364) (lf 16040648871)) (node (node (lf 1695919) (lf 3309933) (lf 1695919) (lf 1695919)) (lf 62126769446957) (lf 14966989007) (lf 69826572574827)) (node (node (lf 88520954929301) (lf 16912449541) (lf 88520954929301) (lf 88520954929301)) (lf 16711622839) (lf 14564368537) (lf 1144052860663447770)) (node (node (lf 53330676293657) (lf 123155503644696) (lf 53330676293657) (lf 53330676293657)) (lf 1144019320927797406) (lf 9298167940976408625308) (lf 9482761497348356702400))) (node (node (node (lf 1122437) (lf 3309885) (lf 1122437) (lf 1122437)) (lf 128654538793122) (lf 8560262142083443753096) (lf 16712081641)) (node (node (lf 10403094675) (lf 3473785) (lf 10403094675) (lf 10403094675)) (lf 12282388627) (lf 62128917192781) (lf 16040943791)) (node (node (lf 120407060603027) (lf 13422878792) (lf 120407060603027) (lf 120407060603027)) (lf 136901614182553) (lf 9150593986187708924056) (lf 1153060608667254972)) (node (node (lf 2886000675) (lf 139649252048936) (lf 2886000675) (lf 2886000675)) (lf 141300197728433) (lf 140202833862815) (lf 3211529))) (node (node (node (lf 7379382255801213173892) (lf 3227975) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906250925) (lf 1053962173398221003) (lf 1630362445917274154)) (node (node (lf 14295441557) (lf 3473791) (lf 14295441557) (lf 14295441557)) (lf 34638307581975) (lf 121510599237829) (lf 141303419363565)) (node (node (lf 14832378013) (lf 10200743953) (lf 14832378013) (lf 14832378013)) (lf 12953559197) (lf 1126020867820175514) (lf 140204578693311)) (node (node (lf 1351843) (lf 131954281152576) (lf 1351843) (lf 1351843)) (lf 13624729795) (lf 12986944728738332016672) (lf 3277077))) (node (node (node (lf 1679533) (lf 3359067) (lf 1679533) (lf 1679533)) (lf 11879702695) (lf 15906480325) (lf 13429788191944845393964)) (node (node (lf 12282159251) (lf 12214902838) (lf 12282159251) (lf 12282159251)) (lf 855785096552431766) (lf 122060287819926) (lf 2039929)) (node (node (lf 12819112095) (lf 15704342545) (lf 12819112095) (lf 12819112095)) (lf 8523341879) (lf 123709890977949) (lf 141304358772929)) (node (node (lf 12282290339) (lf 136353669906516) (lf 12282290339) (lf 12282290339)) (lf 43435608825923) (lf 9445746397716005191840) (lf 3211553)))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 139654083887216) (lf 1400875) (lf 1400875)) (lf 12101460473106039078920) (lf 130857454583974)) (node (node (lf 270353) (lf 3408241) (lf 270353) (lf 270353)) (lf 106114751783085) (lf 16040714443) (lf 69826572574767)) (node (node (lf 6789122479188201341064) (lf 139271) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107875993) (lf 16711885001) (lf 141304224768221)) (node (node (lf 123708011454623) (lf 138548666662936) (lf 123708011454623) (lf 123708011454623)) (lf 35737953509409) (lf 53332690034719) (lf 3219847))) (node (node (node (lf 73735) (lf 3440961) (lf 73735) (lf 73735)) (lf 3288703013) (lf 58829979607107) (lf 16712016041)) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (lf 12013838485) (lf 132506252353743) (lf 17114718383)) (node (node (lf 1286173) (lf 14630838362) (lf 1286173) (lf 1286173)) (lf 172627486801962) (lf 52232909840411) (lf 210015244632126)) (node (node (lf 12013838499) (lf 119858981978166) (lf 12013838499) (lf 12013838499)) (lf 9445602264933595545776) (lf 140202699612367) (lf 3260685))) (node (node (node (lf 630801) (lf 3408201) (lf 630801) (lf 630801)) (lf 8707709976289488486564) (lf 7315497035) (lf 138004616011947)) (node (node (lf 17044108140563) (lf 1105925) (lf 17044108140563) (lf 17044108140563)) (lf 1396146674501730326) (lf 120960776315076) (lf 9445818464107210014928)) (node (node (lf 1302559) (lf 12214255633) (lf 1302559) (lf 1302559)) (lf 16980091053) (lf 53332555817037) (lf 1153061709118423230)) (node (node (lf 1417381) (lf 116561655005256) (lf 1417381) (lf 1417381)) (lf 11953868503918561476612) (lf 123710025212065) (lf 3277079))) (node (node (node (lf 647185) (lf 3318163) (lf 647185) (lf 647185)) (lf 12819226795) (lf 5436465227) (lf 15906726061)) (node (node (lf 18143619768329) (lf 13422862408) (lf 18143619768329) (lf 18143619768329)) (lf 35737953558553) (lf 66526963769429) (lf 141303956054201)) (node (node (lf 14966579355) (lf 16643981329) (lf 14966579355) (lf 14966579355)) (lf 69823216672799) (lf 139103053766861) (lf 141304224686305)) (node (node (lf 31339370061833) (lf 128657491050586) (lf 31339370061833) (lf 31339370061833)) (lf 13490512067) (lf 15906709701) (lf 3195173)))) (node (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (lf 10994736874783114616866) (lf 110514274869385) (lf 1908937)) (node (node (lf 1319057) (lf 3506545) (lf 1319057) (lf 1319057)) (lf 7084346957107568115856) (lf 8781650092566125297862) (lf 140203907735787)) (node (node (lf 7969822190145161560200) (lf 10201653272) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953526425) (lf 136904298930389) (lf 141304224653533)) (node (node (lf 7084274890716363292816) (lf 109962437656616) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11806208975238511067168) (lf 69825364451359) (lf 3326211))) (node (node (node (lf 1122439) (lf 3547567) (lf 1122439) (lf 1122439)) (lf 7315365933) (lf 129206509478091) (lf 136904835670185)) (node (node (lf 86321931657363) (lf 3441021) (lf 86321931657363) (lf 86321931657363)) (lf 103366442500260) (lf 8855446076609906966672) (lf 62129856716849)) (node (node (lf 6241394717) (lf 16107044871) (lf 6241394717) (lf 6241394717)) (lf 1548349) (lf 1558297154224209946) (lf 1720444884026638398)) (node (node (lf 801734203301724323) (lf 136351656640566) (lf 801734203301724323) (lf 801734203301724323)) (lf 9445602263833815416992) (lf 1843297) (lf 3211535))) (node (node (node (lf 9887797121271134814212) (lf 3162443) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228259887) (lf 6241755205) (lf 1126029664986939562)) (node (node (lf 10256524826167014998022) (lf 1187845) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 105015777091735) (lf 990910679573102740) (lf 9445818464106941382832)) (node (node (lf 6375612447) (lf 13422362641) (lf 6375612447) (lf 6375612447)) (lf 4362592311) (lf 51133398294557) (lf 141304359002353)) (node (node (lf 30239724216359) (lf 131954818023496) (lf 30239724216359) (lf 30239724216359)) (lf 13758931139) (lf 141302345490593) (lf 3473689))) (node (node (node (lf 1302673) (lf 3440993) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 5302214727) (lf 16175177933)) (node (node (lf 31338296188937) (lf 14630821978) (lf 31338296188937) (lf 31338296188937)) (lf 66524279136281) (lf 66526426865689) (lf 140754200232120)) (node (node (lf 8191210140627843104918) (lf 17046683665) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200686117039) (lf 123709890928797) (lf 141303956250817)) (node (node (lf 10920724719606218145800) (lf 139652607492186) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 13893165251) (lf 15839592644) (lf 3260711)))) (node (node (node (node (lf 73733) (lf 3359035) (lf 73733) (lf 73733)) (lf 129204361715875) (lf 128107668906181) (lf 16175145129)) (node (node (lf 1543675923) (lf 3375481) (lf 1543675923) (lf 1543675923)) (lf 1499315) (lf 62127843434569) (lf 140203907735759)) (node (node (lf 6107127827) (lf 12214919222) (lf 6107127827) (lf 6107127827)) (lf 16711622809) (lf 136903762026649) (lf 1153060609606910172)) (node (node (lf 8265006124671490523280) (lf 128654135607336) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115691389089) (lf 15101321423) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 3195205) (lf 40134926082057) (lf 40134926082057)) (lf 12684992683) (lf 129207314800843) (lf 59930564976683)) (node (node (lf 117108525670547) (lf 3359103) (lf 117108525670547) (lf 117108525670547)) (lf 103366442385556) (lf 6241820741) (lf 13577312605488510795824)) (node (node (lf 12684861595) (lf 16912449543) (lf 12684861595) (lf 12684861595)) (lf 8389107741) (lf 138003676356763) (lf 141304358887647)) (node (node (lf 11342749859) (lf 116561118134336) (lf 11342749859) (lf 11342749859)) (lf 5033746499) (lf 12986944728738600517712) (lf 3326223))) (node (node (node (lf 1286277) (lf 3375445) (lf 1286277) (lf 1286277)) (lf 7449468967) (lf 14027432133) (lf 62129722712141)) (node (node (lf 10671562903) (lf 10201636888) (lf 10671562903) (lf 10671562903)) (lf 105015642742935) (lf 14966907031) (lf 1024121)) (node (node (lf 6375858207) (lf 14630469649) (lf 6375858207) (lf 6375858207)) (lf 35738356211743) (lf 105181121517887267174711324) (lf 141304358969569)) (node (node (lf 100617059377319) (lf 119860995244116) (lf 100617059377319) (lf 100617059377319)) (lf 14295834821) (lf 141302345441489) (lf 3277083))) (node (node (node (lf 1433735) (lf 3539297) (lf 1433735) (lf 1433735)) (lf 62125695688745) (lf 7449731143) (lf 16980484301)) (node (node (lf 84628054252200188107210772) (lf 16107044869) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279021593) (lf 66526426767385) (lf 16980599003)) (node (node (lf 53330676293663) (lf 105563317338136) (lf 53330676293663) (lf 53330676293663)) (lf 864796144030826654) (lf 139103053717661) (lf 9482770506747171700928)) (node (node (lf 128105521160359) (lf 138553498501216) (lf 128105521160359) (lf 128105521160359)) (lf 1646665) (lf 129757942939812) (lf 3457321))))))
set_option maxRecDepth 524288 in
private def p2477037 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c54cc8130f4a2a62555c50f0de52a6e37f8544952b000c07980f102b2033402888d50002233454a88e501b21f243e5878b0f1e1f943ee81210dc21b7c54f88f1120e238414f8a9b0dba1e9437d88bf12162a9c0c68aa98b1a1cc2553c18711f21cc42808aa58b12138a551c29f06020b8a173c37505cd2a8628085a109c52a7e46b801d0dc21b7c4788907053e0c0c0e682b7069e0d4403483e10cfe17f254ec7a510260b2a54dc023003e2a663fd81f4952f16b42744a958596204c3d28a93913e1ba2548c6850c152a3e33f8068951b16ac3a74a8b8cea1b62541c34b00d10fa614f830305c9000e00188e103a203cc0788119019a0fa4481862315052a263b586f6950f0f942724a8382f203b446b88cf003a2a0c474832314ca011c105829111ae233c37c86f50c1a0e8c1fe84d902ee0222542ca7510992a0e0c388f91503142c53fc31d0df10fa6470861903a20fa253ec5090dc21b7c478890714c70f7c2ba84ce87d30fa44768025003e18341f28a63081529ee44f8a75918222fa534c8a3114a2242424c5ab09d1211e467801d10230a9c152801a8feb22743fa48018eda1fde18686f48f2b0c6437a449f91ae233c18682e706e60dc404440538eb61c7a001c0f301e205640668001119a014c06c87cf0f2a1fdc424800288e323c4476807387ea120a002c3df084d000e0e880250046007c0028003119a07641f4807304aa23b41f581f90816085e42a880080a7085c0e880f301e2056406682c703ae2044534890314ca23b413d817900a6014446a8025003e001400088cd08e201d43da87b70f721e2c3c787930fca203c3ee884702420fac205884d109e21443d2879b0f3a207c45f886110ee0cbc1c6849e88e311c442687a5103e22fc197827b02f20cdc1c688e914ea0c641db4a798a0a29de30a86f294eb1d843bb890b11fe1a343974a69819a056407880f303a2075c1f488ed14d22354012801f000a233403a87b90f26211c37483eb115229c620588558f422152534c0f301e211c4531c8530f3e229c374425b8cd61bf43904217842e056412d81d101e603c4066881094c30c643bb86f490b70fd4306481191aa0094011801f000a23340fc88010f4221541f488ed08e2102c03a83eb0f72201644e884687d30fd45328483100a240a10bc159042e0fa23efc301100d0fa612d80030002233406c87cf0f2a1fdc0ec421780a20564000825b0fbe048419681d101e603c406688d5004a007c00288cd042e240c1f480750f721e4c42386e907d6229c3cf8853081623b41fa8483100b1b8447844838a0613921f4c25b03a203cc07880cd07d223f4374889f114e1e943cf88bf10a611c447683f5100a184439886a312150fa60e880f301e20334534878b108a10b413d8179000a2334374889f114e1e943cf885b117e214c23888ed07d20fd44028731121620442418a6114c623a2530c49914c223e425088ff0eca187434c86d694c31d9c28485a10bd5204634286890c1e187447f48058b12162c273850911f1085e13d832d02f2014c02888d5004a007c00288cd14ca23b410b80750f6a1ee43c587930fca203c42383eb0816213442788510f4a1e6c3ce88bf10c221dc538849f91d2063414684a914c2009401085890b72296426288f0842f09ec0bc805300a223540018471109a21443d2879d117e21dc24f8a71042e23a4402878b0fca063424e858b14c111c6012801f08e1127e13d817900a22354012801f14e223a424f88110f2a1fa40c6849d0b16103c42688510f4a1e7445f887714c30c642df87310aa2242c4838761100f0d241db449f80a62354012801f051a127c207884d0f4a22fc236827b11ae233c02988d511d20a3418c86891466242c3b083b506f20ddc04447df84b6014c46a8003119a1f6c3ee87df0f161e3c3ca87b70f96201c03a821714d22982539c6e9120529ae14f830705c929a640787e503a203cc07880cd004a007c53588ed14d2240c37488a70f3e214c2384a6994d229c60c3828911f223fc537c50b14db186c3ba86f294d3014c02888d5004a007c0c6828d0942103c42688510f4a1e7445f889114d129ae40787e507ea299448186e9113e228c3d2879d117e2244534828914c623fc342861d0c1d29a6029805111aa23a40c6828d09421a2435d8a330cb61974485890714cf1bec3ad83490e4111c62058471081d29961fa86210c19298e0c388f91466142448585a109cd298600088cd01b1297e232806894bb0f8426582bd068e296e1a280689497116c5254a598a0a138a42bc857115a20f252bc5fb0bf2119c33c806894ab17ec2fc846707c529462498a5094a71abc2498088910323044404a5184ee0222527c75d0e95293646087fa9497117438f4a498d3e1d5c3a54a47945e001a522c56f00d1290e3298659049a117403447ab80ae062c3d588af0fcd29063db8a3f80ae1e3c3d547898f12001a51ec4410cad28ee00380570f1222b43d44a39913e19ce46088128ce319cc3388068946f10fc51ac5af0a8128ce1b3872e94630fd42704a2f80ea1e3445787b6945b02e415e4a2b8f6e01d2514c3c50ca1289e07084e4944b078c3064a238bfa1c5c26a4a21838e0a8c157801b07b2134a50fc0c709a528764d48a1b85f6264a50cc0c9018e01a44a4895105de255250bc029014e04f4095807700d1) (ReplayFast.packedGroup 6 0xc8c31a86f711fe142c25488f8950323a427587d094e7008c00f863715a51f4618c86f68f6f1edc48186df120e1d6c54047b78ec22a02162c00302b20334010801f15ee2a741628b03020a1f443eb87d90f4a1e7c3d088bf10a622a43db890b164229ca565c8f106922b2a590c025003e2bf44768795163e102c47c83e50b42142c2734b1f804a007c58ec61b081e12a447f47b78f6e29ca58dc59b09c51ede57e88ed004a007c3db873111f2162428584e7161f0f942054b03963613ac53b4ae989d62ba42758aa109ca23e41fa8b02953b2bdc0018b0f153a0bcc17b88e1156a240a587caf7019a13ac07a8b0f16372bec4814b198cfa01a2587c023003e1bdc19188e103ea0b2c583c6730ff52bde0018159019a008400f8b07058a2bdc08287d10f4a22fc58788f916361ede02888d500022334398872f0b22163412f87b6961f1dcc3bc8b18960f000c0668b07161e2c6e485875b0ec22c664838b178dbe240a58ac8a9162721f43ec4b0f953a0bcc17b88e112061db44838abd004a007c2828a5914fe13942c4863707ca1cc44768a7194e2232254ec021003e041454e87d0960f033457bcae311da13ac57a4adf89ee13c456f4af587ea1392571c4fb09fe2b7e47c8779120518ce4728003019a2b7c571835711ca2c1c3194ae991e213c427a88f911da1684584463389d60bbc574890b15ee18cc48188f109ea1bcc31088ec959b1884379463395ee240c2758023003e2a8437988f909f623b4319863711fe23840fa82890ffe2b341cb4ae985de0e24587890315d22bd2587c4eb05de2c2e58788f109ea2c2c4764b118c661bca585cb0d16152c3e52c85890e622c36462879d102e0b2a583c8e505de2bec4818b0715eb2bd44834b0b8e621624584c3f509cd2c1e3b58b0591f211c627d84f108e12bd619e82cb07262b9640988c110552b8e56f84eb11ca0bbc00180cd058e2b945718afb12062bd44858ae7960a2964379858915b62b9a582c8f109ea2bf44764b0389f623b257acafd11da13ec27a8af495fb07445324af38f3a228a571cae3120e2bbc4858afb12062c0c571890711ca0bbc5794afb89ee13fc23847db915a1f6a577c4eb0e86138a571c38915c62bbc481876b11f213c44788a5902ea0e0a577c4eb09ee13f427f88f111f2298c4764ae589d60bbc57d8ae512162bf457789069603228c452882e95df2bbc271882b0b122b6a57ec1d109d60bbc1c48ae912061bcc57387a5117e1cc42c48a5911e2299427a88ec95cf1fec5734ae989d603b446b84f709fa13fc47888f911da15d426784d10906138c20885a30bda050c0cb4ae589d60bbc57b890315ca241c19e8393105e1e743fe8ae895f70bbc57e890b1602240c57d890715de2c0e41587a5117e1cc42c48a5915792bee0e8876b15f52c0627584f709fa13fc47888f911da298c36f890695ff0f7c2674afd83a22bdc481875f15f723e427d8a6511d92be631b8a7e95ef13dc27e8af591e22a8447c4ae38eb21d5447c84fd12052b7e47282ef0006008400f81050fa21e944098adf15c623941aa82ca95c70d543ea879d105e0564571890715e70d545774aeb8e6212043974ae38fb21e8445487d50f3a20bc3e9879b10c21f443d288bf004a008457186e912062bac285850511f223c426283930a96153419b8aed91ea1bfc3914ac991ae00741c983370dc21c843918ac911e12b7e3ec87a111521f543ce882f0fa21e9445f881302b22bb456f89070faa1e74417833d15e30d5c1c94adf95be2b944858ae186c20b2a56fcadf12160d84397839704b22b82576c159058e2bb448387d50f3a20bc577c33d07252bb63ec87a111521f543ce882f0fa21e9445f805111aa00044668ae315ca242c374890315d6142c47c83970e621cbc12a84810b1a1ede03a81210f6e22bc3ee4aeb8fae1e7c3ff8ae98de62b9e573862f11c12b9e011801f03f20a2430d88fe95cb235c46786fb0e9a1d3c2d985b10d5e0222571c39704aa2b8456f890a95c3014446a8001119a1cc4397848100ea1edc3c787dd0242163447c876b14e52b7e3aa8a7295bb10cc1e44adb8f4a22fc3984ad986920c041d84ad787c2135456ac2b50bf92b4e0fa88e095a31ffc1c88acd8f3e20c2562c3e100d12afe14f830705c52ab63cf87fe951f235c00e86e10dbe23c448385750df61d64391871f069e0d44547400382f203340018355158a240c55688e9159a1d8455f4acf87aa133a55fc31907621bdc1a48abe958b000c1aa80cd0dc21b7c4788907158a23a41a48acb159b242c1b38aa311c92b2e46b801d0df61d6c3918721159315f42bf8ac78d0201a2562c0cd030e0d7447c8aa112152ad631183230de92ab60bc80cd11ae061c47c835d156a242a54ac3fb09d12a061b3890a916722d44594003800603c40668a9512062a0416588e5155a23a446b88cf14d62a8c0f4837301120ff42748495156f18543044aad82f2235c1c4818711f22ad455b4a8195022ab44704ac38a162b063bc86f29503188c54088f9030e23a419186f50df21db455fc505120e2af637188f09577141437c4ab78a160a7c535830705c607a455b4a4d949a22fa55cc31103c6188c172884707f6289255bc3850b46138a55ac50b0ebe16842f584e70bce12141fa84610de6186c25a4ab38a0a2ac630a86f8955f16243984aad8046)) (q (ReplayFast.packedGroup 6 0x73c2fe84cd0579102617b8021003e1b7c483840912161bec54788f9030e04143ea879d105e0d5c56444098dc223c4012801f06c21e6c0bc8187154e23e445f8a7d0a0215d43d288ed09ca17b442684088f370bdc46a440987ca1264204400381e2240c02880cd0f7e23a455e89070eb61dcc48588f905ee1ba4010801f113e228445388a90f4a1e6c3cf87a1117e218442987d90006041255ec0f1162d000e0018a9d86ce1cc2001c0250042007c2c485bb0b72131447884e309d2140c1f280028f7f03c448182f700a2033437088f10f7e061c47c8a8f12160d84374889f0f4a22fc55347bf81e2240c17b805111a91e6603a87990f7d29c625485c6893f0a8436e40f180a2033424f80f114e20bac37a8a9d11d22af428788ed0a0a23c428588f9004a008400f8adb098a21843cd884f16392af617586f694e329c428585050a1e23e447888ed157a2a744744abd804a00843b6877715792a7617782f9153a239255ec90711fe156c56f4a8d95a61312538c025004229c447487790eda1ddc47c890711fe2a34478855b098a21843cd8875154a170a546c2eb004a007c52c84e50b121be41f2862111da12a420585c715722142538c8d7119e0bbc17c88e511c22afc53581df09ca138c24881750111127e02880cd004a008400f849f157a142c282850f11f223c44768a7106aa2bb4474818716060414546890a96070d541b08abf11c929c628788ed0a0a23c428588f914e223a4576c02500422b6c26288610f361e544278b1e95b7152c2ad854d120e23d437f87fc951b1f4c3cd8861098a156c2a6890711ea1bec5464abd893e29da538c0250042007c0c381050fa61f543cd879d10c220bc26283930a96156c2a6833715da241a24fc051019a0094010801f14e2127c28585050a1e23e447888ed157a23a43b68777120e2c0c47f4abd804a008400f8187020a1f4c3cd8861098a156c483875506ba242a24fca7100a2033456d88e90eda241c55e877711fe1d84485876d120e1de447c88d7119e009400f8a5909ca16241f2849115ea23b4254840910a21e7443b85bf0aa223d42d6808906ce23940f4849e95b7014406680250042007c56d890b0ebe1d5447c8907030e04143e987d50f361e744308877160a2964478855b09892c162c485ab0b86154447a4adb86ba29c602880cd004a008400f8a7111d21de43b687610eee23e4483890b11fe2b6c282850f11e223b4581c55b09521314430879b109e21d42048b030b7d2b6e0128021003e2c1447684a915b623c42ad84c510c21e6c4278875081216fc1f2858909cd2b6e2548025003e2964272858907ca102456d884c96531c1436e4b0580e62af2538c051019a0094010801f14e2142c282850f11f223c44768187020a1f4c3ea87d70f361e743cf886110ee214c262855b120e1da447f84a90b8e1024581c58907ca13a2538c051004a008400f8a7112161d7c3ae88f911fe061c08287d50fae1e743cf882f10a60e5c14488e115f223b4254840e94e301440668a7111e22bd44768b0516052c2e14481f8960b0094010801f030e04143e987d50f361e744308877098a156c483876911fe138c25485890b8d2c0e47c876b0dc6241a573c3070df129c602880cd14b213942c483e507ea23b4012801f14e21cc2401c67700d11ff61a487228f1f1ff4455405180a21e3c48147fd83ea11c63d1880280a3014447480cd16061de458240f5914a1ff2028c05111ca03342758a6b060e1be430284e480a311c41ab80cd00a203d427580cd15ce13ac585447181ea03cc06683570046007c59488e108e223e43ba88ff05120e5c417879d0ffa07e2594c4eb164f188c53f4b258b221cd2591c3df0bed2c8633d8b1895f70dd45514aef83c6182a3c9c5b105871ab43a54003881223b2000c79300020b0c00180cd15dd2bde1fa860895df235417f88e115d3078c1f448d58042007c08288478fb21e843eec8a90dd11e4e000878f819a2bea000c2c3019a240c0008355157d18d639682c594ea21ca028cae912150006481805102b2000446682c3058203643e5878f0fba04843e687930f72000c066802500420b1442382eb11aa18d447486f70a16141447c88f10a9a1314430879b10ea2bbc4858375157d2bbe2c685c295c709cc044463585d6009401082f911c21edc37a850b0a0a143c31a88f911e223b447f854d15bf13142548ad390c62b2e2e48ab98f3a21da46ac84711aa233455c87790eda1d843bb88f9120e242c47f858d0aa2170c43987a5117e1ccc346868f00e92ae647482f9153b2ae44704847804a008400f81050fa61f543cd879d10c220bc43b8a6b157e09cc42387b70a16141447c88f10a9a1312423c84706ea1de43b6890b11f2241c2c685510b85211e4748393067a241c3aa876b12160e1447c81750b1a29642e1854d11e10b16481805102b2000446682c3058203643e5878f0fba048429480cd09d60b1418686f7061a1de43b08ae315be23b4478848307da296424888470b6a0dcc17142c589d6240c16287b694e7186c37947b7860e1bda162c4eb058a29ac55f8273070a18ce0ba84e2858b2bbc55f42c38006239431988e9058a0b0c16387b714e6240c1b3890b0dbe1b845658906950311d43964a7391d200940118021003e2a0408287d70f3e1ffc429879514e607d447688e1081e) (ReplayFast.packedGroup 6 0x1dc41a48b55076d1f7e2c6871d114a228c2a5872d0e621a141aa87df10ea22d4434853108522f5c4b68b7f172a25a25ebcba90dd20bfc315894c8fbf026404b8bbb0b8625b40c389550ee22e3238ec09b0132025c2a58877118a2eec2e1872d0e6225b40c3868506aa25543b8871c8e2b141c5eb89790b1a25244bc84eb0a96140c282895912e21c5438d8b8f0fbe25525c7c099012e1dc44b68bbb10ee21ec452887d11462324374873105d60d541d647df975a2f5238ac979129201dc489854b0fbe2ce436e8715171e0ae415e81cd06511c7638e86d48fbf1f7c14f89550dba061c5b78bdb858a170a5ecc6750da92f5e275879d0a961bec28185070a0a25644a4897117a62b2c3a786dd00ee244c16d8b3895971d5c3ad86e912da255445184a9030e2b2a5eac1870b862ae655c86e897a72f2c5d6895112aa2a063ad8a8097a30ed44aa4bcf90fa21ea5dfc0771226031c06080ea976303341664a8b812e025418f851f17911e763ce8bb1177e25d45458a79178d2f1603b891302120294075479d978a25445d88979151616242a585cd12ca2f3c4b885050c2a1be4175879c902f1aec3d2c8bf118222323cec319063e25544a483610006061c45f88c50f4a1e7443988170b860b3427d80cd00e625625e7cbb1177e2f3636f89749797025c04a82eb05ee25242838bc9818e045a5e2cbb1177e25d45e28bc78dbe25c25e2cbb1151601ec03b8505060e1bdc2e685b50a762f0e14f86dc9783025c04a80e1062604525dfca8b00f601dc2b585750b692cf604c80970eb62cf25dec3f508492eee25484f90b7d2a1e0668a8697730cdc32d87208f431e8443d4bb1951616ac02c805d0b42160c37d807b1226236c5d8866b088e1b7415182a100362ede1ec8b52976b030415e4bb180b201742d085ab0b061bec545807900b62ec45d9c6dd05420884351865297631bec2d5807b00ba111c36e891311b60a8c150801b07b217f41e484d914412ebe073812d01612eb604b809505d60bc417e895112920384283811491f3038447c4b9d818e0ca25c2c3cb09a52a2e02e8059151616842d5858095172e144ae8b9d151625b25d5c5130f3d2ea604d80990dae1c5c3694ba7813602643b4861b0dad2a2e04d80990dc225c43b4862715152e764bc8b85173a259402e80590b0214e429d854b174e25442c4895d175625645d28ba897572e7c43987a5117e1cb4343896900f2016c33586570dba0a941104ba792f225742c48ba717531b844b84ba7974a25645cf88730f4a22fc54e4ba5813602545d1c3f50c42143c2124ba18a1e1be25cfc4ed095216fa5cec5cb0b9a2e5c5cdca7712e12c361b08b0d00052e664528816972f1b844ae4b958dfa19ac3284b93812e0254070830b02292e46343865112d12e3e04c809700f201dc3ef838707652e361a483b29717026404b82eb05e2201c4aa4b8981c204523efc099012e1f7a5c3c35d0e612e1602e80590b0e166c2c247a196c21e8444b471d8e3a0eca55ccab911452e0e14481f697030a2435e4b37813202541888b3696ff1a1c3964b7d861a25425bdc31d0de92de60ae85c696ef14144b84b7583ce18425b9c05d00b213242c04b71888a15225b7c6ff12c22db61ae8aa896d71bec3ab872096d31bec3ab871e906b1bec38f47a38f4620d25b3c187007e0be40824b65860e0a7c15b4b6389521aea5b0c4a90d892d7e04c809503c608125aec2ff0dd12d6e1ab82cc96b31dbc3934b578a960f2c26a4b5585d61ba25a9c3fb07911b2636386c90c152d4615082a300352d3e05982ba969b0cdc15b4b4b8eaa1c7a5a4c2cb102e1e74462872e8f1b22bc3c64b47830a2906520807486bf05fc1af8396968b0c741064b4386ae0b2a3d4c7a900ad2d060f18b30967f142c4b8478b8a0225723c4c78b0f112cf61ba83b49677084410a85330a62046c08f842f085628ea59cc0ad01d52cde0f1820a95070d345414b3588c6117c2fb4b338d3a07943054b3186120b82596cb2d165f15e433f871e965b2b1c38f87210af62a0a595ca4b08852c7e3a5874f06f22942430c3fd10c12c760928542963311941f14b1787f62c1430484e90d3a1a6c0748088960b00641fd86090c1a1a740f54b038d3a1b5a56fc0970136259428585ea95a72b4c33f868115bd2bb6569867d0cf62b7e522806915b70d343914ad38e3e1c841a58a44959300fc0824abd8a0a27aa553c6fb0dfe284c2c689f2953f15242a084e9015615c40954a458ae22912547c3770d421d42540c3750df61d3a53ec349057123e628384e491db033457448e1828e11a458c48d583b60b92467c89510a5218634d8608903f196c2fb47ff83a218423ecc1d105951efe12480688f3f0c7c37b479b863e1bd21c6c5130ded0e2e0e882e481e3144c37c400386c21cc2000c0f11206033446b88cf003a000c472829f000223a4551830106e20dcc04486e10dbe23c4483834905720adc06480c1039e071c00d806907ee0f5c56e4051839a0ada000c00311ca03c448180510002008c010801f05fa2a7c47086e9113e229c45487a50f3e1e8440f87ff0fb207e4082838b071a0cc2204c4731501000e078890300a2033446b801d0006102447486e10dbe23c448383490f361a0433f80690afe032439184d109aa1b6c2fa8a5c8f37235c00e87270e4215f42bf86db00d2))) (q (q (ReplayFast.packedGroup 6 0x1cbc603c35d135130160f382e8870705c40ba8a5887030e0c0418380902f205c51940ff820203fc0c3899d007e274a601c57f0afa01a25fdc5790af601a25fcc17507092fb63ae86f297cf0aec15b814901952f7e1b980dd05c5295652a8ba7805a17ea539c463096529265248ba70df61d7434c8acb14e6186c3a685b309b2183c571c03b15c5292637d85b114912f76014802d09a52c462878b1097a314142684ba78d322e9a5dfc17109d11ed645687b497370f142224b8b805200b426a4b3d8eb60bac5c58b3d12a12e463aa8a2096a30a243624a17856617ea431c8db12262d42002c51b00091ede452886285bb03dc3ce807711b6244c5c889710f6e1bfc50b8513173613a436e8b3905ba2f7430686eb0c362f425cdc7b701ee1bfc3ce86dd17362f9c2a44b9b81ee1edc37f8b9112e2285c287856b00f2016c46d807b00ba0f1c22283e3173619ac5f64b9b80f60f1c02e84450c0219342fb4a1781ee1e7427087b70dfe285c5cd86dc8fab22943ea4b9b97be2fe44084a178f3a03dc5c889710f6e1384271856b0dfe025c04a807700b6236c489805d17361c5c5df86dd015a2ce408b82a1142e006c5fcc3c70a912efe37688db00ba2e941fd83e30bed2e6e5c88b9a8f6f1edc5c8897100b20174282850b0b0d22fe3b086f68f6f03dc5fc856112ca2e444b8879d09c61edc03b891315162efc4a48b3909a622fc4bc87030db922fe4a8836709c603342708975117e2fec600c7770fa12fee4a88955030e0bbc19e839315ca0b3245fc96d17f61cbc45f88c1105630041758319063a25544a6818705120e5a600c6f917ff17cc15d4bfd8dc625725fdc96d0d0e25a41fd870517511ede07b87b70ac22fe64ae8bf58dc625d23dbcb9112e2016402e858717ea1edc4bc80f70e062f0a3dbc5050e521edc183878317ef189c37c4bf58a0a0c345584851914a21425f9c50314612fc604d80990cb6184c36c4bef97320b325f6c6dd0ca606d41104beb87ca2fa606684e897cf01dc02c8be1815e04aa408c8db122620425efc07700b20a9c0954bdd89d2039c37f82a5153e110400d4bd180f201ec36e82dd05b618443a786b0977b005c1fd80eb09d12e465c88bcc9753236c4898b510db92e4607b856b172d2e3e351874a96fb13340884acb8eae1a6451048a38fbe20c21dac099012e0d541b38b7d076921ee0668a5890271a145c8471595e61ba207bc7150f3a026c04b805900ba03dc4ba85830bd6204c4bc875f178d204e38a80f700b201742c185850f3a204c40ecbc712e9204e04d80970bd601e403b89130ef229644aa80cd1516185437c8a7f05d60c1c4a880eb06c20b3400a881d03d620dc30588cb0d0a1cba38ec6150c151c6e27f86e8800b18b400240f781ee1c6c4b6861317511c6e38a871b12b2185c04d809517791c6e38e897110f61c3c07b87150f3a026c04b805900ba152c38d8be10eb625942c0895509f22eb43a984e30dd22b2c1aa80cd113e252446080e110262f7238dc71d12e21acc43d871b12c2152c45189650aea2e5a451c97912e216dc27c858d171e1e1243dc71d12e203dc38a89610f3a026c04b805900ba152c2f589650b022f444b688a3000a2564254887b144225344bc858d17be2f8e0e685f897bf196c335896917b31a1c40b8b7e800b026c04a800497a3026c04c8bd89147185c30c8959129a21ee04d80970bd6259427c8099144225e42c68bbb10ee21ec452887d11462324374873105d60bec1aa8bd08e3b185438e4a218df61d2a3efc89511251c7638a805911b6244c02e86f30e1e1c5c3b585810bf2288436e40f78e2a01e402d805900f6017438e80f712e21f7c5f186fd0c2a17dc2fc86f317be1dac2c083d90886088432b4be380f201ec358875514ed1f7e38b8a7681ef1c744b686850e2a1e7404d8097012a01e402c807b00ba2f8c32d87170cd617ac35889650b0203dc3ef89590c2e109a3efc4f909521aec44888a511461f7a07bc097012a152c1e583df099a256427c84a90d76224444988a5112a21444518879081e1ba42e480f705d6045c4a44be38e3a25b4342896117c625e45cb854b0aea25942c6872d117e23044398bbb12b22f9630b8b2297c71c543ce8be30bee18042704be38e2a1bec02e8059012e026c3ce8be10b02236c48983d90dba13842718601015a17e40d7801a97c31d642f54bdf80f6017400c81ad0886195a5ebc675013602643b48adf8c4e1b6238ec6750d0a1c544b0809b0132025c04a805900ba152c30986990bee1b644bc87690ee21dbc4b8895512ca16042c683df099a1cb44ac88c5117e13e445288c1114621cc2e1818712922d5408b47158f3a1c542db85d915be1c744b84bd3839a18642fd4b9586ba1cba403c099012e0c6440347b98f7201d25bbc6130bed2dce066810e945f001c0eb8a2e8e3b1b7c37089750aea257238ac96100b201742c0858316e6141c4b287150e3a2dda429c67516d51c7638e8979129225943ce854b17ae25b45ca86fb09d6229c451889f112a2294460885310ee204c281895909d22f4c25483e515961724206874f030e03bc1aa895515022f76166895097af1c744bc86fb0f3a1d5c34c874a972b13ac3efcbd30dd11c764a4896509d6152c2c6850312b21c7445288a3172a21ec43e88c90fbd2e5604c80971776170c4b6818712aa) (ReplayFast.packedGroup 6 0x32ce4e6835713752bd60708af4996332bc0f384e90b52329257ac51115e932be0f383fd194932b6046809103f13146166825f18a2035a655c3cb0bf9102620485be9673254459c89489953271434389c6994f1bfc2b88ada84ff1af435d827f09413296009800f0075328e322844f0c91328633785fc993f00fc2074c9d8c2617e2436c3fb0c21157e02b886d0abd326e3388720993312345cd4c978c2e17ea64ac6950c11324e3438a328ab315742ac8a3e959b143c5664c918c2a17ea62ac51318a9323e5cf898a991b12a427d85be90f7162443d4c8b87760f3a5ecc4a917b1322653d8a9c990f12a434386ba990b14143794c8383a61ed2640c0e109c531fe28384ce98fb153c25185be98f72cd42594c7985120e4263bc0e105c531d60fc81f703460762422c845107931ce144889a96571bf43358b2b18061c7a638ca0309522752595c6810dfa1c84124823f0bfa194c32b83d9091e2caa637c3cb18db06e42fd4c6b86ba2702634c14d0b01319e3d188ca98cb189c2fc4c6386ce0b32630c8c30e59317e1ec83c898bb09fc3614c5b86d60da45204a3b8c361bd208fc11f1475316628f8c5498af12a42064c538dfa314c2bf857d0ce22a0c390496192c2004c00780111015315619286f698a71bf438f8723069a19c2628c7cd0f71292e52583c908ce119438f4c4f83121e5c3f44c4d800e212a553caa713f9312e4fe855113e531262d885b30025311e24384910849129e1ab833d0721128625384a11481311606483470571310e621899305fe25f2621c2f705ea25ea620c2ff007e07e2603c16903313016401806917830f842fe4ba784e209d40db4b2d83ca1842578c087091a2bb632c889d0441251630e86089283124424683c8927b00f401c84e49273121c024493393f215444f7492f86ba0d9c4d4492b8e622a746034927953a26d45bf89b2924700ac5d3491f895200fc2064917922e246e48d84f909fe261a48dc9d309fa260248bc9fd131a13ec4ec4037812a00da489c91313260bbc4bd491385f20bb44be490989a6052c267490185461b7247bc0e705c5234e0158029057d230601e803b0c2122d6175831f060e262c4da818715e122be1ab82ed072122b628d88a58c5a1be244ec6510482196244dc18705f20e62445c773165921f637f8aec8037240400d486f91e621ba435c8eb10d521a6473886890cf2424433483b91f620ea41cc905107120de4868836905323bc414482191be2082406c8e31019202e47b880a8113236c044480991b62022132c265178100de0138036808b009c0224047804e011a020c08d005e0102044c8d30111004e009808880230044044400f801e022200dc939003521be495801a90d7248c00d4869923e006a433c941003520ee499801a907324f400d4837928a006a414c9270035208648b801a901b246c00d480b925e006a404c913003501fe03f801a80fb01f400d403d807a006a01dc03b00350206040801a807300e400d40579052015a003c829000d01d643780748f5f222c3d7479791161e5a3c8c89d0f211fc644e87f08f9b22743e647c5913a1f123f7c8af0fdd1f2645687c88f7b22943de43c1916a0f020d4c8b50351028e45a80a28fd722d443447e3916a20823d9c8c10f651f86460886684c720dc1314161906e05823e0c87d10d51b9644d86e4878320e41e047bd90760f02131c80d04c51eee40582628473202411c41a98fd606a20b0c7e302c11ece3f0816081471f0405140758f7a01d23d7c7bb00e9015e3d980568f5b1eb402b47978f5e015a003c797000d1e463c8800694bb00b452e4b1780262c5a54fc6ff153d2c160098b0491c3025c4704bbd80262ef258fc03d163d2bb63b88aec943300a450c4bdf854a3012547c30b17bd294e3808b8e87d71d94547428d807a294a06bc03101ad0a2e048828c837702441454189811e06220c6c08f0319062e047818a816b008405a4023804606ea06cc03101b1076601981d8879f00d41f54025804a0f3a51bc705146d010600f80408957024c2554c3d8e021b725d0c62d17412f0604c8c3c900f1db44034a73813629ca59cc51317812c660168b18966f188c59b44b980722ce2024c09b097100de01b80488977026c25d44b3813612ca25bc09b096d12d604d84b4819700a4065429981320a6214bc099052d0a7604c829c832f025c0cb419d812e0672022c0370089067e04b819e808f00dc0234199812e0662528c03d14a103ae01c80ea83d700ec0f543e3805a0f8a14dc0990535066e04b819a947b1c1451e413b812e04ea5cdc459173530fe31786f8987b08ec14d4c3b887e150261cc43f0cad30de1fe8610986b1b4424486d8986710fc3528650912b0f0c3064885912a2212618c1d107ca1832617c89f185b29d45bf4883916a220a615c66d0ca211642fb48e18e42238439147b58f6a01d2614c5a10e9d0986206840f07760f3a12fc26104be0b2a613c36f184b164c39847b180ae21bc3d84c238aa2277a610c27b0419224e449889510f1307e5f482ce8f1b1e340034841913a210212bc25704aa0b2a41fc8af107d30763428c1b87ca182260cc54b0b85305e1f684e082c716ac3a9413b82c604ec0cc4c15887a0f22609c3dd0bed304632d86c4900719e44014845915a2112607c7050ca530360f182e098170d9c1984c099466)) (q (ReplayFast.packedGroup 6 0x292400d8d67114e1f7c44f8673184e1d6c4758d750eb223ec6aa88a9179e16246bb8d730b7d35de6aa800d001600246b388a9179e1624524801b11a20074250817f0b8635ce6b985ab101535d6140825f0d7935ce006800b0012152c2a68b8a984f0034005800910ce0034005800900be288e36f88388de30034005800900be20e4016802909d613dc61345d7801200340058d4f001a002c004805f1072175c17582f110d6234c1a48d6a8baf003400580090bae034446f8d6310de141c5ee45d78de223ec51185d7059a28e46b34a239ace227c33982cd06aa1bc447d8a231adb0d9c4864a238db630a2395c00d0016002402f8839005a00a426a85751ad51bc65118d550de2227c33982cd06aa003400580091492006c6aa86f111522f3c45387df0db600b4014802b0bf617f432d861711de12a46b186bb10de1a1426a874d0a96243439585be8baf175c48687671ad935be3ad8d6d86ae23aa511c00d0016002402f8839005a00a401586df0dc2219c511886e9acf0034005800900be20e401680290de213ac2698d708baf0034005800900be20e452487291ace23ec6b688eb0efe357c1b085d7059a35bc1c68d718dc223ca2ebc029004e033406888df0a1a138c2eb81109adf2e6446287309adb359c47d800d0016002402f88390ee635ae36f88669ad314342714d678e52292402f85b70efa1e141a48d6705d6234a6b3c05f0e5229242db877d1aaa003400580091072006c01680290de222a45e78d6310de2f7426a838d0a962eec6b2c5031051358e006800b0012017c6b0c6e11071357e006800b0012017c41c82f11a9d35661b6825f0e5d3556006800b0012017c41c802d005213ac2778c2789a621ba5c5cb8b10dd2a2628388de94930034005800900be20e4016802b0dbe219c33a85fc81131b6c044874a9477184c2fd492383061722378c00d0016002402f86e910710e360168029001a002c00484d50ad615d4405858d11f5017e37888d3071a248c030805f0ed21ddc1a94923871a1bc451d438d8de2234c52488f3001a002c004838d10d60d24371886691cf142c1e7c7790fa10e3637888d300c2017c1c48353071a23ec2858a88871b1bc41c4800d0016002400d838d11c6188c6aa438d853e239c37888d300be01841c48353071a24341ab8337149223cc46c88d105da0a241c8882f105a20ac5cc88510fc629d416582cd066228cc5758c2706d207440508c510f722994278880511de12a41e746f19ab21bc44914d5d90aa20ca6adc6090c1a1a740f54d5992461bb453b4a87950e102a6abc0df03353556030802700560826104820d04ce0a6a044c74d0b6616c41bb80889aa70a244574d51822e044c0b2819a9a9f0a7c43446378c6e1be26a6c6a515d91bde2468546871b0034005800905520e3437b8820949314145ee46f78eaa239c46986f7066e0d24475835705de35342d088fb030e1624006800b001216ac282850f1492202c47988ef003615346468d139a260e4a6a6c8d306921d5437a86fb17221d3c13b837f02e21804274438d8eaa0e326a5c34f0e461c9c36d824b056d352628084d09a8f19bc33680689a8b031c15c4d43869e0d440344a5f8e421c7c1a7835114bd1efe390871f0bf205343df4d4185121b0a1a0c34103020e6269fc169032d34f60e6866f0cda0adc15d814900d134ee4b28011001e20ea23ec035147e11f269cc5b10d5a1d4a69bc16b01d511f623e815f82be28aa562c4d109a605345624a5b988a296a687c5f10be611aa576c6db15d90f6e1ed8d0e9a6b004400980389a670f845bb4cc3812602346614d31806e0c2a697c76b14ed15ee2bd87229a5b179c2f68487096934ae2858a769a53168c2cf8ca49a03024c680436986d21a3c3974ac78cfe2b1a693c1430bd9348e691809701361e742f64d258aea1342691c097013617aa64dc6fd1935348637f8ad29a3f1bf412d834d11153476633873086170654185850d1711298e2848a62946314245184d1b85f2332a66ec4fb19b9210601288410f59346614286c48fdf1fbc0118c409a2f0be40c38396998f0d746634d158c2a17e2689c7a310fd32ae0dc8caa9a230f7c687c503099d343628384d09a1715ac2684d098ad62bfa683c6fd19a534163318c5a9a0717e42fe862d07c5340604886c299ff147c55844a18126128267ec31301e133ee1928524879f00fc1e748a58c422bda292c525114933e625486c2879f327c20683cd079d33de24284b699cb33942a04cf58cd217da679c3fb107133c630986750bf133b62a98cec99df129432f86ba99db046c2994ceb87ca33a601f840a99cf05bc0584ce582de151a0c4c1890f5e1fa2229c5c708a6170a671c1e90c2133861988cdf8fc620b266ec03f19171034645840e99b700d40178c57124933663428cd78c2e2bda66ac7e30665334e335872499a319ac2fe4ccf8d1e3172666c36b06d228aa665c35d19930cf4663c1870725308e2878a30921f18b464248598ab6308a003c43110b2015c487800682b7056c0aa8102901b00444064cc5802220e2010c49d0b8d007e0598bd08003008400f80010201330e207895699830f6426744098b22102265fc1d10e3932f637f87230e421a0452248718c3a2bda2ccc79910e2166265dc9fb0d0e27e265ccab7196f0fec52a4cb583620882552c0cd1549) (q (ReplayFast.packedGroup 6 0xa640a183ac907715ac5bc482190161dcc41d875b106e1db441c82eb062e0c04410886909fa1ba444f8a75001200ec01e8a330d0a1842405c00908e60d2403f80811012202c43783150532018c1238c9b0e421bec5f7486f8012202c239834900fe202462b886f0db61c841238469053201a40a581cd057d21be004807f10120adc12182991806080443786f51ac1315e004880b08e60d2403f87231a961b6c02882989017002401d8039194e202c470c29f05c9202e004834910122384405807d00fe315a653c00906922024470880b00fa01fc1808c57984e2b1c39048e18012202c1a4807d00fe2024031839f076e0c641808839184e23843fe4c278df60e1a1cfc349073e051c0a1872317bb1b6c15c480b86920ebc1d982eb06320c5c1808839104221a45ee8147194e064c391880b10761bec27e88370dd216346444bdd80120d2403e880903322b1c0048039007a1c9c2e784e888e700241a4807f10121dc45ee847300c619f464d8227039e093a239c771069211cc33a872688e700242398319107220244704c19828e06625eec473063220e43b88349052a19d400488090e4e23866018b7888e70024404887d0ee20d2403e803b007200f403f808108e60a5433a8b6b0e4e2fec58f447380121dc41a483af076e11cc4708b210db6050c15c447396d61c8436d82e5070d057e239815e8d9319ac60c80090db62f741a887230e5219ac03f808117de002401d86c898330024394807f010220245908bef8d6223025eec00910122b1c2bf8b798dc221ba592c6a30c212c7e2da84e89603002458048358eb220d2580c7731a3d2a26351874c9493187c577490d8ee21c822abca2b0aae28fa0b0c11d06b60582482c0e905d11b361d883ad0d9a1df21c5c0cd071523ee25786ce91e71c54417402d8df61d5c3a7402b8eda1bd2014c15502ae1cc200ec2df09d10036070850d163500260048905005a00ac648400b916620b2004c02d005617f400e80290dba002438982bc8013003400580091ad523be0c785e484ab097412a839091c71bec36e48df851233e246dc22f0721236630f860a91a303345f747cf8dfa1b72395cb0107251bc6343872e8b331cc457585988baf2c4c41944758ce621ca1cdc1eb0c210e3634887b486df0dbc166815d0e610c861b780d30599035e15d839b057902261a482bc80c309ac14c405f8b121d4a013c36b18490076006800b0012353c006800b0012017c41c8061001a002c00484751ace227c33986f1059a236c36d8c270112007443580cd09d20c8448680d702a6138c27583e50e560b2c53a88a7119e292400d88fb071a009c07783f518ae23ba190c75b163d035e044800d0016002423a8d67113e19cc37882cd019a138c27588a9179e29d4524801b0642237c6b4851111f623bc1c684a916f2035a1c6c68d16490c8607688f301120034005800900be11d46b3889f0ce61bc416680cd09c613ac27488a9179e309c524801b11f60fd4477852709520e342e3418987ea149a06bc089001a002c00484751ace227c33986f1059a033427188a70fbe175c524801b11b2234446f80d718a235a428887cf11f623bc3d784a9021f095c361402791be002c006800910d623644688029004e05e40c4810f03ae0c84471472b80160034004805f10722a246b8800d0016002423a8d6711522f3c524801b005a00a45ee84d50e5613ac2a588fb0b9212a46b24a89801a002c0048d6310de2f7439588fb03062a225c6c397026a0e42479c72b1ac623ca5c5c89f11a729d4519401d801a002c004805f1072007447d80618e5635c200ecb8b07120034005800908ea359c44f86730de20b3406682cb0112292400d88d1003a234c254882900c22e3425080d311be14442714b8d8de211d46b388ab0f46061419d839280c307440308027005609440eb829b11c6189410348d3801a002c004805f107211d46b388a9179e234c6b84b8b8de20034005800908ea359c45587a31492006c14388eb86720e42469cd55005a00a45ee84d50a9617240c38a888de30d9c4868c2701121b6c1aa8d6f0e9d02262c484751ace227c53a8089121a1cc46b6808988ea00b401580890cb617f22aec75b0e4111d6613800d001600241758d5f10d60d244694089801a002c0048c271492006c36d88d911a200746b388a7113e22ac3ef86730f462e2c2ae83550e920b3404488eb171a35d435e86c5072e0e4423a8153066e04d419c87b50e4612843f2854b0de2062a5c6c749011223ac006800b0012359c44f867306aa0b2c0e88c271492006c36d8027005609ec14488e3040a2e342a582a90e452e36013802b001a002c0048d67113e19cc1aa82cb03a209ec524801b0512238c10286f10636237a378c589001a002c004805f10721bc45ea85a111f515765c5800d001600246b388a9179e229c3ef8589184e292400d86db0e9a1a1435e86bb04f6168447d8d550aba35cc4358349171a1c8c0bc8c189ae7003400580091ace227c33982571492006c1438d76971b2e34613455d984e003400580090aba05e40c28b8d10d51576006800b001235542ae4b8b801a002c0048d6711522f3c2c48c270eb61d6447588fb1aaa35cc0c2855d8b86152c2ae8b8a9ae7003400580091492006c6b38c270eb623ac45587a31ae60a1c19c8357072135ce006800b0012) (ReplayFast.packedGroup 6 0xbec17f82f512ba25544a4895106920a7c6a2479d812e259425486bb16a2321c342895512f22cdc3ad86fb0f3a1d2a5afc65b0cd62d7a362c6c50c2625b26b5c29f01c20c141724cd38cb619d45af46c58d8a18544b846c58d8a2bcc5e5c09712ca13e452989550dd20bac16e86e112ba2f2c26789510a0e0a7c4a482ff129a07342fe82b70cb60d245afc25d12e9294e5af86e88d8b025c37386b305ba1b1432d8cd312aa35ac52987850e3e2f32529c6c519a625546b5865b05ba294c39285fd1b1f0ab436e4a53812e259425484f90d8a334c4aa88770dce1acc16e89750f0e19744b48a531776171c2ad818712ba31fc4a44a538b12294a6b5cd8f12f21bec3808d6b12e9363e462809712ca2dbc5e64cd38d8a196c4628cd317991a362c8868d0e59334e16e8a1994321bf41a48cd294330b740298979012e259403c807700b201ec02e896916fe16342c489610dfe2a6c2a08a190889014e37d80528d8b224404b896509520b7412e86bb0d8a25d43428d8f1b2225a43438b3712f1364603c805b0dfa19ac32985fd035a08826c7c9550512360a6c6c62714c1362e27786e882bf28fc0af425d84ba2ff26c4c33d1aa5361e4a48d7d863e03c25e2c62f17892d163178099012a2d126bbc0c706360aea12ec25d0c32026404a86df12e22d160e68b449a470734600c315056d2fb65e880a514b12f1628f83270df12a4616e858917a2141437c8bc514b1097612e8bc688fb06cc0f5425d8a0a09721a0c1d115210976558861505d6025c4b2800512b22534545894909f600fc04588d717da25b4254831912aa061c1448b511122225c44c80f510a22f3c3d181f703f2327c20685c90b8e0e641cb834104ba08cc22b847c97db2fb46918c0112a9348e4bc809712ca0bac4a6800512b2252401f8187003e1f54665c82f1995007e04b8965000a256427d82dd003e041268ec09712ca13ac27782dd1ad225725d2c1db05c129a653486e8966f1bec3ad87fc8f2f1e5c3e380b4961f0f0c3084a9989fa1ba250cc01702551e9e54c82ce846f08c411b83988043164401040418f4e01023c5c58d0e5903de03b80591b0e03ce03c805b044103be2c68002812f025c4ac8d89174a25c204bcd2312ea2f1c69189751b160cf43c580f71aee257404d80970a2e1d7c2f289790b120d746a58bd107962cdc4a88a9d118a232c5cc88510f4628646c682cd0726033407980ef161e139250cc38900b6017450c4b379b161e2c3af897906ba025c07b809b1aee257428b85e50b121dd44b68d2312ea0cf41608b37167225346be82891a3a0e426becd7d05de25426c6cd7712ba2a2c4a44d8b8f1625543bc89711b13348c5e64d87802a04aa07bcd7712ba158407b4d8586261be26c1c61912990a1e14082869b0316842f24d7f8c2a1bd26bec2f9166e25326bdc1c705792c2e01f82f9161535e65d28958903f0f2c40f4d779a462fd26bac6871729348e3c5876b12e21d646ba4b3f8882150238ac7151189289630c8a2485530aa436e478b9a462cfc3c58d229aeb025c6bb809b1aea16242f2878b8dc21e2a6bac77312aa25e41ae8d749aef159407b4d7592f21dcc4aa8d7512921cc44628af31aee2d7e17582f105f625444a681cd16bd35de6bb895914c62e5a6bbc50d0dd213cc4ae80c71a4935d63b9895505fa1cc44628af30dc22574531871b12b135ce15d80a515a535c63ac87228d6b196c35a8725066e0e426b7c56b01ed05ee0bd83929adb061c5ed4d6b8cba25a26b4c0c709a12a263808a889acf052c58c8d65802e032a66fc357115e337c1974d6185760adc0a48d609ac70a8415d82b70bf217ec0a484671ac309340344d5f863a0c7c0224d558f8223226a7c277070e02143584d4b8a0a133a6a3c469029a01a26a1c6fd0ce20d443914d3d8cbe10ac3214d358e461c9c36d84d50bea0af2694c1e10c1534861bc874e9a3f1d6c37d86af06ee1d3267cc5611a9132f64e58b431371222615182a111820a7c57683c5078e18445e981ea8ccb015c44486648fff0d9c51982cb0d0a1ffa37bc6f70a89297e20f8b18850f0a1c52040098012297a52dc00914b532c60048d42995f00246944ca7801234d2563c009158d32960048d4698a700246294c9b801234f23dfc0090f7d2b160048ac498af002465e4c05801232ba601c00919492fee0048cb097cf00246024b2b80122caa03fc00900fd01f6004807c8073002401c40818012020201dc009007524f6004893c807b002401e4b798012300a401c00910052c860048bfa963f00246904ad380122f9a541c0091641295e0048ad2911700244454a4580122a0a43ec00910f9290e0048a4491c3002452b4069801201a241dc009148519c6004867090431b6c2a3879d0a91202e22c84428d9304fc0954473801200ec01c882111c20024405875b0eda1dcc239834900fa01fc0408387163e1b245bc8bef10761ac4460c009118120ee00487251072020432b845b1076110a5f7c23d04412de6004847310161d6c3b9876d10722c7c1a4807d00fe0e1c364872510420afc4378b790012202460184cd194121be004803b007a01fc04086b10c211b26410880b0eb620dc3b6883906921b2443782b6963f002403e8039007a020437f8b1e90df0024410880b0eb620dc3b6883908e60d2403f88090d92092c15c81cd158e))))) (q (q (q (ReplayFast.packedGroup 6 0xd5c664481d800a003c653481390b227842aa89ec833b077c170419b833606740a1804302252046355874c901300140088013001e219a403c17114a11f4613a801e8f3b03a4271401f800a007a362c6150d890e3e27e838e8eef0a9c47b46c599ae32e21c7c2fd17a90b7633b8d3285531254578425d8e0a30ca0d6c5011a4903de1368cb481e706b45f74099815634da04bc0050022003c009886a812b001400780130022230203cc00515c5007e0088c02800b001403c8971003e253404a82fb12a9025600f80971299007e00282eb003e256404c8095039a18c4106409780f225c4002801f12b20bd417f8951129214445c94005803e25640028955012e0c645d0409b86020dd4170409792e22e5c16e801f1a222562045c36705950016002807912e100160028715003e256430b808b12ea025c00f895901360254079842107da2ea2079c07912e2007c4ac83df172d025e04b89650df62dbc4bc408b978e01e600f8d78800b007c4ac809712ca01e44b8800512ba13c44a4807b863e2e8203cc09712ca13f468e894880ef1c9c37d878480bb1bfc36e4059802a071c569401f812e2594079895500b2334c02e897500ee25c431387d10bf21d740dc8979003e25445a28307053e253437c84eb00f2061c17c803f19961f5407a8103071607d203cc07712e22ce400fc05d12ea2ff4079895500ee25c45a2894d05da01e446287d5012e25945458949030e00fc00f407980ee25c402c8cd30fa21d744bc80990136189c369868501e62e544aa407780b2334c04d809900ee184c369407780ee1a6402c407781e6025c02e89750dce097402c878117e1017602c8cd300ba25e416e8b6880bb022c04b896501e6255402c8bd712e2334c362807900ee01ec02e889f14ea0b745c38b950b12163434289610a822a6c5cd80f70ca5022e04b896501e6255402c8bd712e201e403b807b0df61bfc4bc89610b1a2e1c4628af300bb025c4b280f312aa13e402c8cd30dd20bec4a6805b8c562f8a02cc05b00b225c202dc05d00b625e404b896512da12a4079895509f22f3404b896500f201dc03d86fd0dfe2dbc4b48961118a231c46486870b1a2bcc3ef8bcf0dd21b0c1c785c680b30174362805907b2016c15480f3012e01e403b807b05ba18542fc808b0f061bf437f86b10b6a182c0d58bed1011022e53c805880bb1b1440e805980b625e4154809712ca25b425486c507fe01744ae83e309da016404b896500f201dc03d877712ea2fd44b48a190e0a1a1404589608eef025c4b2807900ee01ec37e86ff12d22584343808a80b31b1402e83ff07c60f1400b809712ca2574276805b12f20aa44b684a900f201dc03d88130116258436e807700b204ac410408b8b1a153431a85be80b70aa404589690e0201e402d8bb281170aa44b68bf512ea1bec04582dd0e49022e4b682a917ea25d43ce89710eee197c330809712ca13e437d80f309520cdc04b896512aa244404588d714a6229c45587df0f46201c4a682891a820bec1cc868b0d1205fc5a348078c32363c2fc479d8df60b745a5477792da2fd44ba86fb05520b74392809712ca13e425480f312aa294c4538d8f0fbe17e45a88d828553025c4b280f312aa25b425486c5079617bc154897109f21ddc5298bad114e1e744678685100d1dde5cb897085532d7c02d805d0d061b141ff807900f60aa43aa86b10eee016c02e8b5f0d060aa43aa89790e1a25b436283d916be25a42f7865b012e259407989550dba20444a88a9100061cce46387df190d0aa616e805b00ba2d7c34186c50bde1ccc37d86f505521c8a40ec3d917511cce5af805d0d8a0ffc03c807b0d621ccc3bbc3e307862ada399c6c50bde3212079c6c507fe016c02e881d167a0f8c0798cd316be17bc34183b58eda3212079c81d0136026407986270eee1b62079c6c500ba0ffc59e83e301e625e440e82dd0796025c4b2807900ee01ec4b684a910c625a43438bf512ea1db41da8c1b0dfe2ad462c8961129a25242c684fb0e662a1464f4bf58cba0972431cb3d103a18542fc8bff10c62fd260dc76d0e3d2ffe0e3880897eb025c07986c500ba0ffc59e83e3103a0b7403b807b0dba1c142da8bec967b1b141ec895d103a2cf43b68bf4967b207456fc6150f2928661e2801900f2016c11086548fa3026c04c8ade81e72074362809b01321d843e88019078a03cc36e86fb0e0225d44b4825d0cb62862079c2dd00b6017436d80f3167a334c5af8b370d052cf63b082dd01360264029865712ea25a412e8a198cba2b7c4b647d1903a1b141ff805d07c61d8418c87d110c61bd42658bfe903b207450c8b3d12e128664b886c500b601744bc8a190bea334c5af896d12d21a0c3708687069225743ce83d905d6218c15b4a1992e2025c4b284f90d8a1b7c370897512ba0d246b783d90e4e218c3b8896d143223145798d910dd225341758050979716342a885be967b025c4b284f90d8a0f2c59e82dd00a6334c2f7879d12da1a1425486e9114e233c403cc1b080d1e7604b896509f2196c669896d095229a435d46c58d8a016c02e85f70cb6334c5af896d12d21a0c403897117a62f2c4a688a70fbe1e72403c05b00ba1b142fb8cd316be1a0c4b6865b0bf606e404b896517a6201c4a6895505122d8444880f51b0e364e01f82f903f1364637486e105d6) (ReplayFast.packedGroup 6 0x9bc71ec6db036d38ee00a812b0a8d38e62688e37827a04aa37bc085010e1bdc1c385f317ff0a940438085002a09740f381b717fe088c031812b0a8628d6245848f16e91bde51a8085002a1c0c2d785410dee122c095813d09a21c0c42486dd0a0e0a9425c4a35803228d421a8e2b8c2e0f8a6cbc3751b2d28d60438085146a38ac1c34e358dfe29143924e339ade38c618082b69c5f006400a8543025601941f1841f1c5b10542704e2b854a17cc043801904ba185c0f383e3036e019c1114a358e0628d2714c3171a8934ce18e8d329c4f0c7415b4e25856e0af418d80ca9c4718140db4e2188be0f8a70fc56d17a138763148b22967f1c1459f488b839a0c5415f457b8ee615ec445415d82fa170c0ae81029c37168c2cf8dd58022375233ec34f0cfa1c8270cc6f71736151a70bcd83057938562b58c050e3e19ac563813f02921bdc2a38b9b09a9384e0348d6f1ae138462328d6e9c1f14546f64df98d4637e2706c6dd05420a8c01e4e0b8c12184430c81ea9c1303942744e078c32070452a4a6985f60a245344e0585460a846f04e038fbe233c35d881f080d38062838df3018e13442328b79195e37fe0e482be9bfb141c6b44dfb8ea21d4c37d87869bf31c043a94df78c32182a08fc11b023d37d617d8c789be7031c62c4da187ea3682534c4f914d22d826f8c27303d536e62d98db89bdf2fcc03985b30b6220726f6c617151537ae3a88d9905d237146db4de9934a247e4c78a0d123e27fa6f3c5b30b62379c0f48de9054a37843084de983d20ba46ef84df1659379e153800f03d2294a6f2c2a500f90fc628183f08e8b24146ef837b0e8a36ec3084de386fa038c17448d98d3223626f0c3fb007936660748d989bbf24141748a531b3221b401c4ddd89ee13cc4c0490586fa24126edc7d10c19376630c860c9b9f0ff41b983711b9d375e4a084468f2f317c229c5f31ae504e64ee89910e3622a45e78b1309d625dc48586e71402149c0c3838f097a041422981390f2d37560078013106d08ce119828303f1374e07384e89ba30dcc03c829f06020dc440e82e49b9f00446dd4dcd8d4e1a9440e4dcb8d361a7440e4dc98dae1b3c12382969b8f1fc43d64dc58b6603a430384e89b87200c3694dc18d321d943a84dbf88822bc26dec29f060630326ddc3fb07fa003c01e4c3783ce00443568c3692cb19744b24db98b62007a6dbc1e917f613a26dac09f01b136ce19d84a0892f10cc24b845f0791058e38181629b6313f44798d369b5f052c065419d853e0c0c0ce4dad9b5a052c59880ca9b5b369c0658dab80d20f842674da780ca050c6d34da986a601940a2814d1b4f12d42f24b1585fe00fc3748b150201369617f803f0f1f1e3c3744da384860a626d0c6250c1d367e28c8b3109a136760e382ba9b3707a41bd82e09b331ab4357881c9b2f1e1c3a54d95839e32d42fe4d9197a6269a31ac6350b89361e0d981af040d360e15182a1106d35e61338298871b1a4c1c64d7181860ae26b7c347068a01a26b1c50509c1358637d8d709abf0c0c14f8cb49a7f34fc4bf82f112f934fe17e82f7135117b62f68d3f0bc5351e11f82229a8718840154d378512345a699c1bf056d19ee391871f0cf632ba68ec1c70bf9087e10f801099a715d441a4bc1885629025cecac71781236e15b8b9d057908ce11988da99970bb40ea8ae0998b27f42a689f2800b00146a34cb9800a357a65ac0051ac132c60028d62960300145804009800a002252dc00514b532be0028cb0994b00146574ac7800a2b1a64dc0051949314e0028c5298af001464d47bf800a1efa562c005158930160028c5697f700146024be7800a2fea5c4c00517cd2cae0028b2a80230014008400f800a003a009c00500252de60028b78900700144014b21800a2c8258fc005163d2c5e0028b16950700145414a57800a295a445c005111529160028a4490fb001443e4a43800a290a52ec00514b90a36002828c91c300144704045800a0112023c005008d29460028a5080d30014034483b800a20ea187c30f1711329e002856d0ad201a262cc50709a53126063814709a12f1e0638bc698671bec37f89f69837092c15e4c03800a004c6624bff892212545ba4bfd8e0a19425fac00517ea16cc2d8800e97eb00142d985b10022312441c4bf1800a2de43414bef800a07345f185fb08ce35825f6ca0f06c2271a5ebc28903ee03d44178d8897ab0d841664bcd8bce17ac23084b4978f00146a282bb14b62ece124814d06a52eb6126824b057d2ea637e8c2a8ce300143388652901b0014009880c972f001465886751825201e00282e50c1a201c3054b93891e2dbe2a488490a822d7e0a0886a9697138c5a2c0a501d52cf63068609167309d40f54b31800a15cc2bb806895e3195c328827104412b8e1378220952300146a1871e951700141ef8aff0bee17ec4848469049601a2542c48b078e110a42dc62510b5294e07382e8949f1abc3a94a198bce17a428484b490d705ac43549798286065a4bac6130c1525c630b860a87e30fc4270496d89d6138a4b4c0e500f90b4e1b382d292cb1f7c35e496183be2cc24aec699149d256628584e092ab07a43054951813a1e224a6c1e5036d252622d8444922305c41bf48f78a9215040a0812a91af018c2c3486b815604aa431c0050e9e201c3a5482185de)) (q (ReplayFast.packedGroup 6 0x1b360b98d0c825309743668085173633941f085ad0a862c74094816b00d201f427484e30c0a132c0e14e2382d613a2686c16b0a851b360428b9b0be6185c1f1808300ce088c67286db0b5a150c094816b00fa388c27445d58baa0eca09dce371a1a04ea101c6cd04060eca742c21b051f0a3c1274e83853e0c0c15b4e5987c235ba12ec70504ba1b7415082a30ace01fc72c42318d8608c435d4e819306266463989be9ccb399400685ab1bf1399600687031cc939fe30b8e689cfb02f420e4e519c8a394273dc9c706ae26d273cce7913592cb604a8b2d1181029605280389cf30d5c4df4e778ca209c432b4e75837a06da739c12900f937961538de49ccb16ac7324e718d5e07843084e658ea639342a04e5b83920ada72bc59b09c139362478b9a83871b6c0e181b7047e0af2720c3b3075e0c5c60c4d4f8a82353c2a34e3f86ae26e2716c3671359342e37f8e191a16353e0b78e36987327f44c684f113cd2ff61b389b894bf140458d4a5786ba272a3a4c35d13891d0e007812a8def284c2c3c6df14290e1e2d584e0855305c440e40ab936619744da400d815600343828e47070e1c1400c853f055205d4009441f898e297a1c3c41f001a1c1472385390ace0e1a29cc7051785107e00680ab083e14e43a48bfc8acf1b7424f82a300f9107e00687051c8e02ac36e853f083e131c65384e302e202b461c80388a7f1c1400b84410ded107e58c8a5f1c590b5e3b68a56858b0b145cf400d85ae0f0c20f800c882b159c03442d78c260b5c055800d02ea14ec2d480791cd609dc706861085af16ac00641b585420a8c49e400d815606d400b83c507860f6420a85490dfe1c0c36d85f308ca0b6c2c3800d0a7e0e02006c00d09d20b5c569453f81ae35bc0658317056d0b6e0a5814d057906d60558e4d036a184c16d43a38606397216dc4cd0be6119416d83811a9e2ed406b82a111810b6e26385f309c2138c1fe860502e20b6c0738039103a38fc36e41b58156393472086130369089e6b7888a836b1c0c29f80ab194e15ac2b085f30c2a1b7472b83770e860b0c1d1839d049e06d41134e578f0e0dfc13b874a9c831c0c1bd8e409c9b02ac30b8b189c670a7c7194db185fa36c2725c3051cb939063a18a230db930e6382821d1872004261dc17102da01f415380b094b70c0415c4a23854a0a9c04047438a7e2e6c00786f7882a152229fc08502da2e6c2a4441f82ea393413982770c2110560a0816d025502ae05587050dee17cc723841507b2392c1f0841f0e8610541ec86f71c9602ac3828e470be60f8420f82a90c2a003c29f441f8e0a391c20f838514b60e1a20fcc3b0072390220ac0ab0e0a391c37b841502ea0aa40098a23083e395a3a1c71f1c6a1d0a72bc1751cad105605587051c8e1bdc59f8a23083e105472d8c3b09cf00e42734c3b8e0a30ec0074e5b82da1512511ce6914460f8a3a1c7430709390601e88489447019c578453f9446219a055c0ab0a7e1bfc38f839d0e4914fe30a853f07c20f6473280ab1c8217cc37b86131cb60e1c5da807e9cb7390472d837107b2390473580811b76374a5dacd6f05462ed252dc29f0602296c15b4e6f8c7a0cba29fc6150a7d39b627484e10a26026229fc6f70156399429f8e6d1c820e1c13982770b120d5430986170c22136426f8b1b1ca239bc39888c70fbe1b7c50289d9141627f432e8c869cdf1b7c5094e6d9c820e1c0438b9b0be639842a186db1c6e035a29fc6150156390472d853e9cd71ac404a4e5b86e216a472d453f81561bdc1b8853e9cd311641e283e28a7f39042f98dbb09d20b7c16b80e11ae510766b782bc815739047328381070a021c5cd80ab0dfe1c942a3813f02560a9c02e40ab8156390473283850dee0e0420e83d900fe030426882a70dba14fc26d80b0883b185420e4e519c76284220ece65015639041c2826904e609dc04385f308392c3e37086df13d11b5605e80b0883b0e041aa859b1ad610743c086d51ae60bac1818b0f139627fc50889a5131e36c45064d73853e35cc1724b0f87020d541e582d706062c3c20f841509c92c3e293891709ca0f9436f8e68815739047328385010e2e6c37b826904e609dc1c083550a82150c36d86ff1c6e2c3c26883d907be2f4403f80ab05ca0bac1f483051ca1000600088dc9ca313ac1e58cf909d239441f28e690dd2229c46786df1bd337a44ed4e69939227644fe89a31416263401f8d371aba102a732c5ab1cc939060428b9b1c812c3e73286f7070a021c5cd85431c6e2c3c00b80ab0db617cc274841507c60d4c15e4b0f870a09cc13b8b0f00fd399e043837e9ccb1c0c37b8e609cc738dc095813f0579398636e85450a8202bc5cd83c50101397e6f084e49cbb0a7c15d4e539ca6150a72dc00f1cb3202436f8c029caf16a472acdbb103a1392729ce3709a139267248b869c9702147254e51883a1b543758780883b107422f84b29c9f0a7c53e4e4d8b52004a71bc0a71c6d38ee37089e886a7019403383529c73070c12746f78dee38ec725801104de09dc03c85f3181e38f471c8b9b0a8213645964e4b82ea05b42a285430e0a2e6a71cc0151c7a38e470c4e4998ce346a71dc6f70c2e38ea723c27704de194a722c6df0dc6279a721c7a31a6d38ee00c83e30be6019422c8e3b1c8305d40b685429c77004403c8e3b1c7f) (ReplayFast.packedGroup 6 0x391a33dc76f0cfa2c8433d457b8ee615ec5978a449dcf1a8c380875f0e9616742d2874d02ea391e03c8611012a09bc32c8e4708ba2a1213fcd0104fd2fb63948bec8f2f0f0c3cb4bd785da2f5a770c6ff1dc10a2e048828a9a17342c7864de78d5e379a6d2c4ff1b49369e0a58da69db73b9c2b74eab8e0a3aaa73ec0651cf9107e266841e9c0f00647034e5780322cf25b7c5ab16dd34ce3828eda9727169c5c94b3f8a02395a29fc53f167d2fc61508d328ce311a45f843a58dfa19c21cfc3a5073d2fee0f48bfa90c7166c4314f0d8ad6133a4b0c37112c10b5e37f82d69c9f0c047274e158dfe385270dc5a11c3536761508d9c9acf13346b3480b878a202a002c24d00093c2e047809107313c2633585f89dfb19ac2fb8efd0bf13c1e37f866b1d5617e23edc6d9186a12ca090c7db0241139e27187050cd21b742fc80ad035e139a782c1cd1d0532c60e38cb09e0711942fb4f018ec21bd26c2c5231b0911c623888989dff071c52a4efd9cd239de73b80f30cad3bee21d87529df325fc1ab897c90c7142c27189590e061d7c4314ef7860e1bd276fc8bd0f462082602c9bf1cf230144d6413d814e0ae415d83531dbd029e053813d019510260c3892f105e21dc4628cc7072e10242e4802718120ce419d825909462902602c2ef199115be37f8c050ade32ba6aeca0d051227fc4c7891f1aba226a77ace8708193bce3db84c49de3073c5d685fc917f0c6445f424582822f8202cc2a100b1090e121824505793bbe00b80ea8adf19fc2b7871e9ddb09242fe4b5f8a822d7c2a44eeb91022232774c37706f2158a773ca430e2e3b960e785fc9dc7123c2224ee189aa21745638ad50e49399e4fc818713110e8e0e683a288770214733412b810a005c21d812b0a913b7e124813f00d13b76249848f07920202690c24104452e4e3b38d20947b1c0c2498b92847b08f451e4ea388822cfc7518dbe9d3f0c5474f4edb887e227276cc16702e2045276bc315037e0afa404c37706f2202276ac3770ea11a5e34b866916e138de2a284d502da38da769c5451c6e13525b8ce470ca603cc2fe47438e86004c5b841bb807e06ea42ec06310b93b4638185ab0e953b3e15e80c306513b3606d80389d9713f427b89e09d93092412282049d8f2eb46534e118a2237cc70883d1036938466f9851d1c2238a2762cd6f075905160a181450571305e60b81b48a3b14746b44ec38852150a760c34b0e4d34ee0098d3a9d7b00540654ba5854a2e92735c4eb1cd63af275fc081088936fe38280191b7d3af62758a1f122d3aee65787229c73087471c4eb9811e02441cb480d801e203275bccaf0e493ad628084ce9d670334081496592ca231a6eecddd130613fc4e74eb19ba20b8a6cac0671b293abe17d82fd12f53ab627587149d573aac0e78a431a0d3aae124866b038e32bc21c8af09d53280c4fc8c710d753a9e51989b49d4b22144634ea38a92050464d4ea18a3a287a74fc1cd18ae17f274ec5f10cda32d2709c0c3057d21760648e1289571e6442e840b081a11442554e9b8ac204ea744ce8914253a364ed89cf0ab6274a745c69f0ea1384e65384d498070c5c7094563801e300a20ac563082939ae2b084ce945f1ba436f89a505fe263a145c7b5101e0a2a46bc1d5145d1b2621d80128ae3019c46b428f9d1a13bc735400d8c2a1b24745800d078615c437f828f078a15244358017152e04aa659c92f19650436657810c9d33278425489ce89cf00f4273453b93fe12a44ed428f8c2a16ac364853b1d16290c0068e930c26159423283c30be63a5c0048caf051e1e1274bc27104da18421d9c3b300c21d32364c6150d913a5618c82b69d2716a42d680129d2312543584e8f9362156c4d646c9801a0f1400b8e8b0dfe151c67286c90e493a364e784f913c1258636d89609d1700341ec8e5097db1cc40018b7f17d93a264db8361139139ae27989d2943b2874732c2f105ea2652001c9c5000626ca730c9b306c22712717ca0d0d0e28525f6cbed136904a609489e4821b0af408682b699f326b437189b89447285437189ea918307a4170400d8c2a003220fcd4f1c322e6c0428e36825328342ad89fa801b04a430b8b19099a107c2f9800d194e06d415e86dd048a08fc29d84e309c2181430083fd04f2070c46080e5012920e65da841d054220e22c3c1b5083904a673281290dfe1c7c3928613144604a437f87250c2e161c7348bfe980331d401f818a97ff166c2a04a2386921e122c3c3e1195d09763428c088253184c094420386ba26f209dc5191ad104a6094825d1cca003451186171ca233e43be858707c217cc6b78bff0406300409d86db1c312ffe67c85870be61bdc7178a0513b2284450589b713fa12a43438bfe9c5f0f845da8cf91bfa245c62180eb0dd2227c53a89270b1238bc52e84e299f3166c2808e531736122c27045878be618642c34bff8cba205a2c3c77f19f2161c6fe83291a7e2ffc48b86e9113e29d449585891c5e0aec2658b4a980335bc6004e2f8db60a847304d0d81660af267cca05134628445098a0b139226dc3438b9518ce3622511c12904ba39945114bff99f2166c2808be792f2179a511c5f3001a288c0738039054a2ffc5cd8e6b174e2cb426f84dd1ca638ba511cd0d17ce39ac51182e89d0f215444b4d0d97be07a403f82a705d1))) (q (q (ReplayFast.packedGroup 6 0x1d0c36e85410a9221241224a3593d226b44f2899900170cf46c4800b0e1521260d7802d02c618543a185ab0e0615042a485711e5a049478180688917188c5bd4163805a16ac381875517221d3c351845702c600b42d587030eaa0b0c7544163805a16ac5c886a30e061d543a78457051900b60d78e51005a2cfc2d587031bf21a8c5b8402d8b561c0c0168a3d0e961d6c51a402d805a2cfc2d5856308ae058c24580e91b8a21245ef8b2f19e5122e01685ab0e062cfc2b181af1c9a21242708b6f01be02645cd848a9c9b1c0c6ccc3fb1c191b266e28904886b02141fe86c9086a2dba016c1af005a394254fc6130c1128d604283fd0d9210d454f402d805a1c0c69c83fd0d5a212451a8a5385be184251ac5ab005a16bc3ad870314692366765898309de261a2b3c1d111b10a1e1438a2a805b16ac59f802d1dd61c0c6fc853f0acd00b62d58b3f1dd6115c01681af1ca1115e381817102da115c424402d8b562cfc7758163005a36646e2884917be294c6f0402d8dc200b21c3c2a100b905ae4d88ec7059900b659f81630b5600b4381874f0eb61a141c38eeb035e26b44df89e505e205ac77d884907ca18041fa8c1b139e1ba470188a682d706bc38183fb16de2a5c2708e4d01be05ac245c5450a4e122c5214eeb801e3caa770c1b103d52dc63358b711ebe3b82143cb8d050d037614f80dc98bb1a2c62e447d83c637da06ec0dd08f93b4e33082850d79225630c889517a53b461ab89b29d67061c4c04b3f8b561aac7598615167d1aae0d78e510e0616ac75986ab149e09bc3358c0e9d8f26c41ab89c2870f06bc38184eb051e0e1c27183ed1df53ace04180870b561c0c52786af04e63acc77d8e0d1091286e1788a1a91d733bc78942879d720a1c4758a3e9d7f0ce451f4eb3802e18441e388f69d53185479b4e378c463032711c66b1e123d7c2fe4d3393321d545bd4c538c4a3b1a60dce9913c92cfe04180871e7a37e222bc4570a9125260028c1a8917185c797445789160f1c4a4424f84f6093a0d7cf55035d105e20b820688a3115c22885be946f073c65046978cb62f8a273c75b18a5132663d86d288fb0c14171440387ca100c75941c5838a17e21cdc31b17dd06be38185ab035e37e429f847d0736184c34b84c709cd11f60d785ab07361584699439b9bf21c0c51b85451c6e05b47af8f3c835f16ac0d786990c26058c430847d1e7906be2d58703073606bc653856b09921d0c7978b5f098e138a264c39b0e0616ac0d78f53167e329c3428f5f0c022dbc270842909d613240e78ef10bfa0bac32d8ea90dd2276450289fd1416365e25486431dd61aea0d7c6dd0a82151472681af015e3b4c6f08e2287371c0c36e8b3f0b563d4c0b18ed11b2e15b42b4856b07363d6c3c386191bee07741bc8dd39b7618226cbc1630e0616ac2a085451eba38dc0b680951ebe3cd2364c5ab0e06021c1fe8a351ba61b2259fc5ab0e06297c59f83fd07f63bea699c7030d461d2c6fc8f53194e15ac6998f5b0f0e0de404a47439e6a2e6c2fb8f1b1e6111f60428ebe87371c0c7a98f5b0ea6365c1cd847d0e862f8479086109dc728344d28b81139506be00c81af1dc611742fe4f5f8bde00327aec541010e020c5cd8ed287371c0c042816d06fa25242a48019078e0e6a7adc6af149e1d2c1bb87869d53228445388830fbe190c75448a39146354a7acc9bd1356354c4cb4f5793622d0c4e14f558b562fca7a9c7030b5629646b183fd07f63bec6fc83830c2a3cf277dcb5f088a2524032886a9d8f07843074ebf8e061d4c0b689490a920f1c3044a358d5a3bea364c8f70d9228d475f4d298a3e35a4063831f1d8e147c18f8a1f001a1be22d7c7030b5e0b0a606c6a71a510c460f18311100e30327a8c76b0de53d3e79a83c71e6d3d363538658825715242a0814102553d2e4f08e8113c935764e589a51aba276a721c9bd132e390c4c04f498d5a0fe43044f47966600427a2c491092a18227a1c26b04ce182a2e9c5d10ba61bca138c26d04e2182a79ccf3913c93d061fe89589e7f275c34389d49e7b3cdc03c8a510c153a963218ea50e5d00ee01d803d0c193cae00980111e5539b66f08e6c9e77183430482750d61376e6ed8b2c9e731a1c4f14cbb9976280279bc60d0fa2182279ac48f09161822799c60b09261832798cf2f0bee11740344f2f8bf6092c2fb4967839e0af247ec8fd126a259c5204f2d88d21a0a795c03d007213a231bc50f0c6d3c7607083131e3a31da794c6d90d9e09ac14b4f2781d22072792c4b7139e13c44c044b789da13ec4c14327884a108c22f84b681e30c9c0784f23937e260c17789ac98e331c44e249498a9225242a24eb39d6613a2638c9f91cce31c42e34f218916152278fc1cb0bf1235607088d49e3b01e41724e27839a389a78dc06500c61a0a78cc063039e238278bc62f063a2fba78ac5fd001a17e2789c4a9050e1b0a788c1830b853c3e14086bc9e1b18bc5f14ee18cd63c240798c0e8daf1b5c539ca730da120461bb88109053003c00980111051118e23184b69cfb1bfc2bd4409871210223cbc3c50f2d391e76d8ee09a1715ac6854de786f6379a58ac4ff16292e5e3148b969c030a8c73e4de3863638025b7c70316dd2cbe1538de295231bf45484a53854e294a595ce15165519f63518ed10e022a243c9874b0b66) (ReplayFast.packedGroup 6 0x2c22363ca83098303240d64425864e1224212412985e2362a010c6d710a21f54588861501ca35f43c18acd09163a347928021025212a44f48b17131e26942608c9e80433c942ad88f1125226fc3638f23130620cc0c38c1b13322f3c0108b028daf27ac2ad8a1481bf1b5c5fb8dc881b7037c06d8f47007129ce2648f430d3a29ca6abc4df02e63cda68cc6611a3112e614f82a1097237846c141138a0a0c7c42480c7189a044c08b876d1aad387e311829f06212ce655b8b390c1924361a486751219386623282bd05b613342c04585800a05342fe85f908ca0f1400680690b0a08fc37e86569c130f6426a80050bf924f6480849f127a0f6420f8cc09bff061409983989a53286c2ce4c4d8a3e21246948df31ad211942c14bf78966019c14b4bdb8e0219425b3c33b1d7d2c7650a858d13e92c5e4c789a513fe272c5b389da81ff270c4ce898705f203fa588ce8f13712c0e01f81870faa2e6442881031996103464f8cdd01a20eec6264a6b8786356a530c851193d23864c789cb137227a450a89f5030e13c42c68bdb01dd1b1e2ad8c051305186e19e89e8882726bc1b089c081cb104c54f861b01ca00640e38c9d0d8e32145888a548827238430d80e5038e17ec00c86f30826321452a48e181ca071c64e861b11c20a8416d86c70d8a1f460648bd081cb03943e883fb156d1f463e880e50d8e2c5a3e8c0e50c363bdc5bd8b048dab32cc16544c99e862c0a204c087052d04f654f869b1d51039630d803b05462184480813d01ca3cdc00787d107ea3d0c264865b0cea200c3348677017a111436a86d70eba102437784dd057204fc05844098c361b5405e83f50fa22fec0e88d7d054629845fb82eb14d6033426f87071c3e2c742a58cf9144610244e586e3137d10261b082d1102a206c5cc88b3162620bc75c8dc3127e276c4c789ff1e4a00042044dc3867a1c2a535c0b109c6049c2da46d58eea142c37944c98da61b443ba8c7a81cb186c43082a31e2e3c64530808301ca0a5c6ff8177033e335c63d8dc2827b186c01d8a610c16183434c869d1b7603945358177033e200c1c0813c833f0a8c09186d482ef168c28584e2827b186c2fb83f510c235f41518f171e32298463d8f290ed204f42648bf6827b039415185050dde13641f18065033e04f40bb4dff81ca181c0f58dff1c112c5e30d85f70d3a1a6c5f183c3002618340f58b1701d237fe0ba8abe899306d464e8861038e0acc01d8ce71e6e003c1fa869d1e861322673c0e519ce138a6e5c60b0da63d0c0f54dc5907a210c3da8057046311fc1184dbf81d6360e0b984e09a1720ac53a882f173224ac684c87b18c533ce311850514fd331672d80689893145c7a84c35839e01a2375c5f70dd61c9a614c6751c39304e2a98f108b57280427e85aa978b33144f34813902627d44ff854d13d12e6e79289d309ea261a5b8cb810f4a302258ec543163a049c04a81e50075111679a8444967f11942c04b2f95de28941b98a5085230fbc1e98420841701a45638c1283c30784148820a947b35bc6ff806892bb09f41ac8d1690c7185c2fb4837906e146c1ef8908906f032403189dd10c6264451e89cd12ba141459789bb05de2cfc15e8e27038e269c01f84d10a962de45988141140213ec0c3890907b217cc2fa88370de602c43c180cd02061f5443b85c30b92162424c84e101ca372c6dd8b6f9e861b4a59fc0c9029a2f42597c0c9060e2b9c72e82b90be6053426b4a3d863231144aecd8307b214144844863978a00dc424c0c9063e147c624811688371b642fb808704d6106c36746d98bee30d436c841b883631ea381c76900111aae1a4876d0e41115e27180df1dd5107e64d85fd039e071c578845b00d108f637f841e82c708f46df41559bc213a209bc16308ae284409b89e7005a284c5058589140a2dfc4648bcf118e1f7c73e86ff0d0e1aac0aa89d88d5727f450584a9173e1aec2a5865b0b5f0d243924137941616245028a111cfa27f409b8d0a8abf00b42d484d91e7504de27584bd005a284c5bf88c9179e231c3ef8687142225bc4818529026e12a44ec85031a1104de09b85be88af115c2d7845702c61c0c50644578b361aac01686e113d616244f18b7f11922f3c46387df1e72256c47889e10a52157c4e781558c2e00b422b415382aa054c16646ab8b1200b44248a15140e26e44ff8b7f118a231c4648af30fbe2f3c0168a150d0e241c4b984bd0a52157c4ed83df1d42263c27e86aa90931c0c0b1484189d637b22afc4f909522eec09bc6bb0b8e04dc2af47038ad61bfc1a48e470e4a0f841ec8c991c3217d45da847319ca0a84731455f8cbe19842af445188a22102355c2f70dd116be37089e48b5737f44c841638b1200b40b18a15142226e44e58bed118a2e64579859b05e200b450a89ff1b1627a45ea80cd00e6276c2cec4f90dd1115e2d483f51e75058e016856f0b361e12016c02d10c6058a0d7c2ef1319058e381802d0b3a06bc0b18b8e886b073c2fc42458c322f8a0d7c1af0b5e06bc0168767086906be0d786ab005a1674381856302c6115c61441af835e3914122453f932a0bfc4bf42458d5600b42ce8703048a30a43a58457147a3baa122c02d0eb206bc71d4163805a06bc3ac8e50805b1c0c2d5802d02c637e4351853f1c1a2ada0b1c7030b5600b44ae81630c2a)) (q (ReplayFast.packedGroup 6 0x6c4d38245063a0734340820880370a245a8865b0035122e25e89cd0916269c1448bab159a26444ee8c07095221dc43c80f50fbe2c2c36181b90d0a1b1231bc31d0c6d16ce2d9800e980f12a40094bf78a2e19c42688cc1017f02fc03e4bcb93d627844ef8c1b17952fc614f8bbd8bf617e42338cb4976b05140cc4baf981e2a1432a423b939a37e44e241bd837a08ec73a4265854206fc04081b704ca081a477c5a311dd2e9e0f28ba70c15178e1fd84e10b3e124e2728d5709c106c642f84eb03620b743098f1900d237b451e89168363217c27584930c2e186448b84b9147a1b6c3388067039e06c43828ca107b2178c0608bb519ce0aec5d783288bc701f410e85e28ce32cc46d541b18ce213ac42f84930c2e12e436d89170c32019c0e785fd001a0f640d881ad0b0e0aec15e8707065208fc55082d91c7a1d120d8c0670db6217c48b84eb0182133403e85e3036208645de83fd096a003c5e3c5a309c605942f24bbd89c218442d08e908ce313ac42f84930c2e12e436d85ef0be22bb42678e6b018219c423482410bc601f46f083c909c22df624684468bc706dc0f386051b7e1392249c85f09d637b448b84b90db628f455e8c9b15da030424985a1154213846f083fd038e36b42fd8067099a12d42f285e302ca1d9c0cb4aed89a225243384abd8bf217dc0e783e100d128f6064857709a1124e275885f09721b6c6f68917147a01f40e38cb10bf60f8424986090c160ff40f381dd03ca003c25a83290b46161c0c784cd0bc9124e5d38e910d62124c2704a3d80320f6431244b98dba240425c489393221a1c4c4485f8ffa217c27584e509c205cc44948d991b230e2449c61710cb3d1479b44b989722f1a0b4c6a302d22c9242fc3f50ffb37744c689e709ea2762326cea7141d11763fe8623147a2fc4572885f08ba2a14326485f8cda1ff451e8bf115ca188c3ca87790ec2014401d8315044e315c29dc0b31026188c37c84eb1c6e196c14f82a315da0abc03e868517a60f4c1e58047041a09ec44984c510be219453a87df14463a9c371853b0d81224e27589e513be27a455e8c1b13c22f2c44986c095cb188c71b803b0e0a240436e807d15ca110467284691b5e089a51ec3471935285e4e9858d13b903c631180f08ffb1ff464d488b83ba06da3fec3470186222a028c34900a2222a312cde10c123b7479d405180a2030c56342019bc218445be807883f70384574405180a21864100834900760c5431284691b5e0afc76b8a3d1bc2051c30681fb076d189618a87fd0db62fba028c349062a0a8c0284201942e00ec3b9870d177a18942938bc312020d2418a8201178e0adc0df8e5e978f0a8472f420186920c54075817102ca0eb410084b9056d2efe4d7854d13612ef638687710eb619ac24f8bbf053e0a8c4378de11e7602147a28bbc977f1c3436e418989d206242714b7d82ea2efa572c00f1e9e3532437c2a1054621ba50bc623125f1db43ca407f8d0e282a01dc03b0102119c5e9407d80fa01fa040c315188a35bc662403b8c320a8c150803b07b22f4a03fc08100fe003a495c02d0eb6111c4a08a208c9b193430446d5894e2b9436a48718d3a1a6c0074841994a13a2414c30518ed145628a8afe861f285c36f89cb0df6273418786e9105226f43708841137d20a64388829139921c650b830f0dc21b7c38d86e9137e2df44e5430f925e21c44e3889f14ea1bc44e286fd061d21c643889c10dfe0c3a438ca1713521b7c4e586fb1966273449589bd0c3b21c41fa861d0d0a18340e88b48925726a436f89cb0df6273450b892b0d0a28cc4628af3178d24ae36f89cb142e24ac5e3c6e10dd21c6c4df8b7d89f225fc43489c2925726a436f89cb0df6273465986fd138a1acc50b89531242229c44f88cf14ea19cc604836f12561ffc5758aa90daa318c349858907ca270c0e880cd09c6143430584eb12fe187c1738994965b3d146ab4b038ec616843a84aa59a4e17b202dc67500b528960d581ea942f34fc50b89a91cca1b6c0e68d76942f1b844df4869818e219e28c8d2490531bec187c6df1395066e36d8d691be611945e3416981ee1962021c0431902038418781690335207623e8dbd03c62894528817105ca0fec6f2480d8c5e3c023dfcaad119e2e0c2edcc310815158e31688ad07be243c65c84270bb6285c26b44ab8ebe1bca239c71f0bee11943df40978a163d4204ac37d001d00f628283f50c422fcc6238326803f007c1d8874f028e301a00fc37906ee30641db82470531006e6c98cab193d004e0c384fb0b9100461a78720801f003c0088013007a2df440680951baa007c2b1801b165a376c342861710522c5c43386fb08e6025c25588a70fbe2e0446f865b1a7620d43ac8575164215e439083e31dd9158e04a8dd50022004c007803d0d322a7a04ac09508e6025a04acb030ac62df440682fb0956227c53a8095172912ae5818563154a1ba2173c03f0955007e5be880d1606158c40e80130022007c00782fb012e0bac17a82e710d12df60088013001e00f400f8dd8962f2c0c36f856296231a145ca423b8476081a04ac685012911ce58185630026004400786df08e6219a584cb210e4d2c0e0078011002600f47544aa589d6004472a45cf8b9e2df2541c9cb137224ac5528b5a91c327fc40988e08daf1e0c53b45098a12) (q (ReplayFast.packedGroup 6 0x1ba444f8a75053e19d41e18b1916d227ac5b6805d13bd067e01082490c262c3c33a85f9038e17dc78c83d304162e5c03e83f5053e02f415c89450c1a21c416c819e849300844f080af137e184c58786750bf2071c02d85f71e3226b46ad8a6b04923ca46e587570d0a27ac1b0872f118a2bcc69482b187ea273a124c4111c4102be0108613161e19d42fc81c700b626642fb8f190ee221f448683490db61bec39389eb08ca1604601814b1306393c17f89ad14d638b430e83e28043279c01080e513c902a62d285a68043092405789eb13ce0084030c50b0955008612480af13d602a435989e700c2278c15884b7139e2b343aa89e90cba00845d044b7937e27844c18187005a12a425b8521106220cc3ef8bcf0b8e301c2c4881317221d543428b7b11be2662290c983137e148470f8ef71d021d5430d4521937e301473c89e91a6e34ca158c2491afa279a124c61513cd02be4f3861513ce0ac404b89e1049223245e780a9137e018429080f1130602bc4e7850f14fd02be0c387290d660ffc27d84a9180e381c2e3854b0b1216344ef86ff00ba2a6c2a080af1cd21892290c9e70562025c4f0824911961e8c46387df015226fc03089e30d0e266429089ad06c20bb45a481d114ca237c4e7452199fa266404b89e1137e260c1ae8d368563279c03089e313d2197412488c70fbe0ac4285850f13c2321c4e742b193ce185403089e313d2197412488c70fbe02a44df868714fe2e044cc4249815226fc4f380611aea278a054c9e700c2278c05489eb0d0e256c49486151586278412489e9063235f432e8ba11306273c74c82b10b2616446438891111a214453a8a3306d233e43cc881d109633744cc42b1939e19745ec89e0849302a44f589e70c2a2b0c4f0806113c61a1c478895b12521db416b802b156a2b3462a87f713be0bac4cc89cf1d32260c79289ad0b1a2dfc46288c3118e23245cc885111061f7c7018bcf0642327c69e8c5d182637141dd80248153279c3b08ade80c31de412480611ade02a4158831d1e1a3c5c0e6862f187e2dec12686690db617ec52a8e69078605a469d42b18152273c3bc824900c235bc4cc861501ca0ac42908cf9060e3bdc5de81b90a761b563808bc28a7727944df89e913d61e0c1e28d8513051486124877900c235bc4f480e513ca26644df82ed1b1220bc4158b9914ea2d0c0e8871d0d0a1a8c5ca89ea8563185414f82ad054209762fd8a5507862ce2054c62d01522e841248061056214ec2fc865b004102a6124877900c235bc4df8637133201ec4c182f90c5a27a429084ab15ce1bcc4f5825d13590186030885901521484593806110b202a4316852109562664030885901521484124862d158226fc4f48ae7135a3c8c4f586f304bb1dd44f282891b121b5441581d114ea097438e485988ba01822c2cc35056d1176291831f156102a64e780611306011c53789e5015218542c2831d1e1a073422e8c0d041a19bc14d45859dce27ac124861505420a8c03e829f1332395c2c283c318d902a603080a91dce27aa054c06114de27944e782491c4e26644c187790b0a06e464880a907c516164f48615078a2b0c4df43c585f20a2419e835d15a22c2a054c01900c2389c1e180a9056e0c1c30a8b38815317cc59c850b15cd018607280a9038e0184151829f039a18540b1cde11671018630a82490ef202a40e7806902c6071c0e680210572051405e86f51bc230f459c8ab70f061a940308dd10759058e3bc8249015227a432d8615039e01a40e385f70e3e16140e6899902c60f8c03e80bd05720c1c1fa8b3882c7260c1e589e102c60f4c1e289cf18363c9473b8c9f0e02233c43c8bca8e3f1b6c1518af1078a01f22c2c31f1ae102a629d80a90cb6345229dc66918c902a61248021056e0a8415f80a900fa0a7c36d86150bf217ec3378c9b07860f142c280c3167205a46a7853a80430c1c18c802085330ec41db8269053100864f489bf067a278418e831f146a3d2c42c882f005a00822c2c54b02960b6c15f829f06320c7451a89be84931de468286fd0cd6096c38f814d00d209242c28d029a0b34146c586851149362e682876b13c21db44df876913ca1d544f58b9511961e8c4f589bf06ba01ec4c18d370c6e26626c1c9991aaf237c689c7a51729341637e86151df929866898c068b4f169c00748258b1a14c46aa872c8ef3209433686151e1a17dc2fc899907960f7422c83d70372071c03e8d051cee03944f289cf0c2a27a4380870513d61de44df833d05120d745308d4d95621bd469dc50b0f052986175831f0722260c417879581ea364a3bcc2a301ca27944e7861506321e5455882b90ef213ac05c8e991796260c53088769a0b209433680e513ca18542fb83dd139e0f2c2fc89e9089223c44ad8929066e0ac455886f509d634ec380870513d6277c1a9877913c2204c74c8bcb0b1a21dc43a887310a222cc3f58a75080e1c2c676872d0e6211fc6824d3b8cda18542fb85f908b239da412c06700ca1bf430a820b1df91f063e088249a4f12440b9800e816b040c082809f016933961fe8f451ac5331646f89cc99570214043838498631acc2db8c3113ba18dc62bc62100f6143c1fa8c47808a10962128608986330c461cc6151af930c627684a907fe27340238991180e21dc43c80f510a21f7c4e686b30c2a) (ReplayFast.packedGroup 6 0x217c4c1825b008a38042fa83f5051e1082148c291051f118c2448af684b7273c74c803f0d76307420641f98cd6278c563865b0c2e17c44e782db190e2cdc4f541ef8042010405789e501f226fc58783490212014433f8ac70d022664086889f0ce629d445387df0cd6196c150829f054626b403e82f51c0a395c3ff86170bde27ac74c83c90d761a14495410d933207e418b8c0301860a8414f82a3057e01f42f88de11cad042605789e5004201044f08b0f0212218c4e7828f021a07bc37d86fd04b627ac39989e2851f00840848863139e2c3c07c89bf069202bc4f2804113c2227c4548a75179e096c39087250eb6152c76d89eb177616344ef425b8df61bf437f89eb13c6277c124c58d16fd07be05789e5004201044f08b0f021a1bec37e86ff03de27ac4f189df109a1634616410d8042010412289990212218c14786e905ea04320f7c021021217f40e380af13ca01044f08245133207e458780f9137e218c14786e905ea26b472780b900fa0ee474c89cf11e2256c37d86fd0dfe27ac4f18f3913be19842c68b7f1186231c46487eb0fbe2f3c67686c308a207bc2074109815e2794010824513322c3c07c89bf069201044f081090db61bec37e86ff13d6278c4ef858d16fe231457981f9062e29f415b80c30172073c0e38069046b0f5c03e41f98dce217c5ae8982821309144cc834913c21b9c39087250eb611944f581090c2e0f4c0cf85f900d2290c0e3814b13be01f4727858d054626b460182f510be322437441098a9627844e7828f1cd22c641e18bc3135a0bd437488a9179e2eec2c4858d13be2d7c27440f9815e2794010804113c22c3c478895b125203e44f5802d0df6277c084899905f60a240fc8617139e3a641478a690dd2196c45388a90fbe2ab44678bcf1a821a146cc861103a207c40dc82350bfa0f2c734840717b611fc4f1865f18ba09242a58bbb0b92163c5a34249815e2794020802103f2185c74c810913320bec4f0828f0dd2229c3ef8d41139e29a434280f913d6196c5568289161e1bec4678d990c2207440f881b90bfa39a45ed89e30c7a317432f83cb080e11fc11a88ab0f4622843f188f112b624a439286b5066e0d6c19987b51bfe1ea20fcc0210212266405789e501f227ac58786fb008227840fc860d0492196c2fb83c31c19092653482b0829b05342fd41f9815e2794084899900420e2402089e10dce2c3c0e881f90bf217ec32d867f158e29a465789cf07a602f403e82a11962079c76740bd854602f415e41f9815e279408489990512008417d8b0f01f227ac37d81b903e21fec3398b43021b2f0c4d64109804202bc1c480f913d62c3c30c819f02120744122867f039a357c4d682f1158e04bc33589e30cb62f4c01689df13ca23c44ad892916862054441810d0c1205361e183f514a9043634286ad0c0e19143218d3d1e6e084c108842d029e2902084c1cd17a618646ec8df7112a1abc52a829b082d03e61c480af13ca008402089e10dce2c3c39487850ade277c1ae8b6d118a231c4658af30fbe1e8c07c810904922662084c2fb0512350437485bd072d002637e866b1522096c004814d083d03e62b786851e721bf433586511522096c22d8c68808302bc4f28021161e010430c899901f20cdc1a4834f06a226fc5908ac7106a27ac1ae8df5105a20ac3f18a75065e2e541078685074a3ce207cc021008218644cc8617006e273c05789e5161e23c44ad80f90db61bec37e86ff13d6278c79c89df021a26fc3b981f90616231457986e905d60adc2f881090e4d0c2e0108b0f0ee61cbc1aa8e2d15b20c04727882903261ddc06541f98ee61b9c27581b1062e06541db83b1061609a476c8c26821b0bec144835d172a231446188c7119603d457988830fbe1e8c3748d3d1da635045c687ad080a1fc40fc81f70346008a084c021161e03e436d80410c2e15e459081cf0bfa0adc15e8b191ace0f0c086810909c903e601080410c32266430b80af161e15ec4df84ab0eb227ac07c8725164217342ec81cf0bfa2c6425bc3c309c112ae39087230d022c82020c021161e067c59080411332091433f8caf1ac209260108b0f048a01444df867f039a357c4d682f1015e2794657866b13c62b1c32d89eb1e720d845a486f103a2230c4418645041e092436e889510dd09260e686db1c7a0af444a815f817a01f2020c021161e1b9c0cf8b21015e2794478895b125201044df8b01069239f42bd8773166e278c4ef86db0e4e27ac32d867f158e3ce4601812f10be260c17f86e91142229c44f88830fbe29d469e8ed30d761cbc5bf836902bd067e3408434808302bc0108b0f008219fc65780f91ac227aa07cc021161e19ac32d89e51e72344c5c04041815e2794144802105f62c3c478895b0bee17e441a81b913d60d740cf8d070e4a278c79c86ff0de2277c46288c3118e232c07a8af311061f7c3d181f90dd234f476986c3171a0e5c51f840501f201020cfc35d13ca00845878337195e37d422c882d10561f8c53a832f172a083c34286551e7102be0108b0f0c2619d402d8f19015e1dbc5908727069232bc59a8f28815f008405789bf161e016c4cc82fb0c2619d42fc81b90bee09240cf89cf051e1ba444f8a7509562a7c30686850d3221c40e889eb1b4a1cbc4c1835501b912ae0108b0f00b626644f082fb051e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b820f0c12b03c2011400f86b302d5078631b812b8256010402e86e313b618546be898f09ea011c210801f0d6608244d281e1005a288c6a68307167209741fd850b0b36383452a8b1b0e0a073c04c8743082a150a104c31d039a091410682470411078602086e300ba04ac4e589db0c2a35f44c784f5003e078403089ff102612a4603887710f203d442887df0035078602086e300ba04ac4e586151afa263c17c89db003e07b421086b3144635341838b3911c20fec2858a5503722c2c3fd8a750ce62a0a095c04100ba1b8c4ed86151afa263c27a801f0d660c644738f0113fe288c0958813163a323443b887310a229d43968685156e1b141f281cd1bd104ae02e80410dc6185400f86b302560c444d2412b86323c046be8047084207341228bd31e2e07845728a550d8a39a436d8e9102561ac2188c61506323c0402e80410dc6276c473801f13fe12a451186b31afa263c27a842103da097414f8bf10a72073c503868706221cbc1aa8abf0eee0b84074862500fa35e45da83d71d890c4646288c710a21f7c64f881f0d7509760f68d7d0d662ce45fe83e507f6247c706884d0e0a29d43788a0682c711d45cf405d8c2a058c77b875515ce0a7c183892f04ba35f4020809717360d0c00f8bc306220174388870d17ba17dc05983cb064e11841aa8abf09ba1824342846308a215343c58c3088c7270c5ca8a0088c3007c3598461140232ec3974461803e0104228854d155230c2193c8c5118e1edc26283270a9a1142193c9c3130e274c4ce82f9007e1efa0b1c92f04ba10846be8047003e1acc0b186f50eaa067c1048b39064e0fec37f8e0c8413073410443278686025c00f86b308c22ce44e189871402274c4ce89b119760fec1448a3314aa23140dc879484bb007c359862d1742025c65c816b8a1e18b45d183f519ae12241934163863a1854210816b0dfe058a0b5c6150842010404b8b9b068609743778755063a0bac00f8b3907f637841fe8e0d036a295438682b30bee339c1e585b509c6033423089c3130e274c4ce816b007e1efc40c44619966007c359804108a21534618858d17da106c72188ca84bb1854379850f084200242b7831d012e007c359825d03720aac15986dd0df62ce426e8de10162046423089c3130e28044e9899d136232ec5858a4d1465118600f86b3008211442a6848b0b1a2fb46aa853288a327dc4e089d113de266c3438d5684bb1854379850f08420c7412e442180323bfa20fc5f1055a1c8220dc6b3058a249a202ceb313790e1e46187e30fd6220c6768531052234f4216825a85af39dc79a880a83df07341228ac70e32384a0aaca4d1615007e02086e30dc207bc5058a0d003e27ec015c615012d007e02086e303de28343708a0b005605544f8858d003e283c3aa8baa82ab162401686ff0c2a01741c3819f1e0e0a8c6118a430c4a39a42a0401f803e16242c68a0f0df61d545c8874f04ee35fc1838911093e24040aa401f8b6e0c641a4876d05ae27c42c68a0f0df62cdc406801f0d5500ae0f780410dc2282c30a804103de1b8c50686e11416106c1a18405131613c420f805900561be437a8755141e105c2a5854d13e21bfc2af8bc315362404736441f808207bc3708a0b080a106c4eb898b0dc628341758319060e0c744d0803f083e1bec24f81639202058a20fc9c7030e13c45078417170e130c46287d50209106e02081ef080a262c27886e3141a1b84505841b141e107c4e38b87030e23245e785c709322e8465c8ba2883f0c646a1441b8eaa2aaa20bc9c71ada2e1a202c1ef00821b8461c8a0a86871bf477e41ef80821b8c37081ef01ca28420f7c61300821b840f782970dfe27cc37e8a050df6284c02d89a31276240c4b786750bf206e41a1876f0ee22a9c4fe8bc513922e1c1ae88c30fc61fac2988533167633b4215842f085a04741978339074b047c3d48c8303510d0e33a81ef0bf2071c2fb8f19052e016c1a183490e4e1194034814b1c9e356c53583f516310d0e02086e10dfa281437d8a1313461bfc36d89c903f23ca41ae8aa713fa2f1424c845f02b21cc46578069136e23240848bcf10be16fa14bc05b0cea36343b486270de63c640fc86d908360a5a0f7c67503de189c38185f683df19d45bb8cf1039e07342f981ef0d2a0d0a0f7c0410dc219d448681cf0be607bc50981cd1346272433d8a05178626dc74481591486363c392415985da010437089fd1276240c4b789f3178a163407788c511862e643f58ccb15c20b34298853303ae0564050842f085a291a1a1c90d0cea2ea451486511d6e2c64521880b010e12b4185c2970da50ac6150829b854601f212dca3f199a1ec441383430662047412d42918cc20844322425b8f521ec462d87b5104e084c1a1832e821b096c1a78351158e0432147c77306020adc2f881cf1611096e37d875909550426061810883f31dbc5908f290e4e12c465741ef96d62da43ab8caf08ca11842ff81cd1e510436590883482130c1415c40f99c321c92057c3490ee61c9c0cf8b20808300843738b0f015e279402089e101f226fc1a481090cb619ac028867f158e1a044f18999021a229c44f87df119e29d40f78c0310be260c02281f904b60a44147807d038e38cc16d8b3713d638b4378428f93ca196c0288999069219fc5638681021a229c3ef88cf0dce) (ReplayFast.packedGroup 6 0xcba00bc01f00ba0104370801113fa24ec481896f0dc615342c683870e590046008801f00821b8402e8e51021a284c12e8a050d0e16dc49d890312de005c2fb85fd051e06e40e681cf13462c8437888c3118e232c3f188830fbe1e8c14880af13922e0432f80cb066e0cec3928a3f0dfe27cc06a863f085e10b419a811d023e28ac0e981a881ab017402086e11ca2005c00885fd039e2c842db85f7051e07344d1801f021a284c12e8a050de2230c3f188cb0f461a1c4418291015e272446387df1702197c06583370e4a1bfc4f987eb0c92035419584bf0a69032e00f828900821b8402e890312de0cc41c8839505f204c40a887aa815f0d24051c7730e4d005e02e80410dc239440868a130cb62b1c0978017039a268c051835506ba0d9c4e489b70ee6064c56c40a3803e0104370805d1ca20434509825d140a1a1c3788ea51186231c3f188830fbe0a445c0805d00821b8412e8a051ca20434509893b120625bc37189c90ee62c7c4f9842d0856096a00bc05d1ca22b1c32d8011003e0104370810d1426097450286870bf60a3c5e989a30de23a9446188c701461f7c4f98b811cfa2722008c0410dc201747288017003e0434509825d140a004446286f0802f0434509835d06ce0a3c4e489b7015e0d2414f83010bea0ada008c0cb1732017402086e1002e27cc728801116420f2c00f810d1426097450286870d6603544e483490ee615ec39386db0cb619fc56385ef0bea0adc3218e3303260bac44289b7118e0b2c39b81d10b123ccc50c40d5803e0104370805d1ca20434509825d140a1a1c49d890312de2e5475288c30cc2197c3f588830c92084c06a85370a6a165c2ca855681ab017402086e104ba281400f8e51021a284c34388830c92084c10a893b120625bc359811d0236047c3d483c10f6a0f9423683e713b2185c79d40cb9732017402086e1002e27cc00f8e51021a284c12e8a050d0e24ec481896f085e10b421580cb01aa06e40e685f3134602bc4e4835d172a230c3f18883052205e4197833502660c4608e83a482f3007c02086e100ba39440868a1304ba28143438b95118e1f7c144863f0d79035602e80410dc2005c4f98b9901960974502842b085e1edc728801116420f2c00f810d14261a1c49d890312de17e406a806907ba0f5c14786f11186231c3f188830fbe0a440bc82150c7e047c19883370e4e1c943b986db0d7a2724144833b13461ea44a88e2482f30104370805d1276240c4b78e51065e0cd40bc8337023e1ff439281a10db628b403e428f821a284c1ae8367139226dc1a4829f051d05e6020805d1ca20cbc19a83370a5a1c9426286db1a1903565cc80cb00ba0104370825d140a1edc728801116420f2c00f810d14261a1c03283511d6e1c9c36d8773057a272405980c306ba2e5446187e3014618fc19a852d10be1312065c05d00821b8412e8a05085a10bc008801f1ca2043450986871276240c4b7865b0cfe2b1c2fa8caf0146230c5ca89c90af638cc36d89b7056e300c1b382eb062a263463182cb13460c8406888d6814704bc02e80410dc20974502842b085a10bc00f8e51021a284c343893b120625bc3f58883052219143d4821504261e2408f87b50b2e14cc26180a3019e03544c689b70186392a00bc05d1ca20044590801f00821b840868a1304ba28143438e7d13922e544618883002e196c321842900ba394437f8bfe802f017472886ff00222c8475b845917fd004602086e100ba3944340819f002200344f9401180821b8402e8e51069e073c340806300ce007c0cf80110e4e1c943b986db1392032c14489a30c62389400b83e28197017402086e104ba281400f8e51021a284c343834f0d020044393877313922e5446188831a7a232c3d188c51732073c39286db056e0bac1ae82bd033e018c03382290b6e240c4b78397171a28fc3f381790196005c715417985d60104370805d01da0c140c58153136d004602086e100ba39440cf834f039e08a41e5801f021a284c12e8a050d0e152c00886db0e1e0af415b80b305d60c444d18327062e27245ca8289118a05e4779432780ba073c728834f0db60af430b8d66862318c418d8d6682f313ac02e80410dc20974502801f1ca204345098687172a230c4418d3d11961e8c46387df0fd60d742db890312de1b0c1cb8b8d093205e451f85eb0fce1624299811d036203b40c5401180ba39440cf8681002217642e6861700ce12dc1f1425d80821b8402e8e51021a284c31c86fd0cd62c044e4825d1a0e159459089f30452073c0cf8ca106220c9c12289a2864f007c14480410dc20174481896f0dc60d745ca88c3118e1f8c3ef8b810d86115433388870f620cec08d833086231a1473f889c84bb017402086e11ca22c044e486fd021a284c00f833706a20d7412e898d0622268c14482f9072220b441587e314ea0cbc5ca820f0d0a20ea188c05d1ca219ac122425d80ba01043708e51160227240868a1300120d4437e801f04ba26dc18889a3063607ba188c3370512354c66f882b041e29d4588883a84bb0174728820d8dfa2f0a0f0c1e71ad504ae2878ae680c3188428783f515f2311a02ec12b00f60104371805d025618b45d082eb06320c1c4e58cf903c201845118361041a03345ea8b99118a3364397420d86c208345cc88c50e621624284420d95fa)) (q (ReplayFast.packedGroup 6 0x444fe801f1ebe0f741eb8b19178a06a407c89d900a6341c553841b1425003602e8e5100120d240658011001a341c711814d0b01003602086e100ba029c15182a10db626dc7288009003e1acc3718a05001a196c56380bd166e05e4509868706ce005c75289f3085204dc09288f6817b01dc02e800d0bde39443408ac700821b840048349003e1acc38b8a43028e052c4f98227002e284c05e8ee9076502f603e89411dba288200bc0090712007c3438016814f017472880090692032c00880a70dfa19ac6688e2301f1029e00480410dc20174065841d1ca20d2415b8317014e2814006865b158e0b6c0bc400d80ba39440048349001a1bec2ae400d80ee00241c480410dc20174728801f14261a1c00b89f31c6a003476d4077819617e402086e100ba3944065800900ee3c241a4865b0cfe2b1c3408e33017a17ec1e9807d0542107416d8c03014e05e600f805d00821b845028e5100122cdc5098687136e0e2435986e3002e0d9c4f98ea5026e3b0a03bc349084217e433f8ac7017a01f42fd83c31c6601dc4d181ed167901de02885f88013017402086e11ca2002400f801101961acc0bc8bc500ee0d445638caf03c227f44e48337131a08944d1830303c635ca0f0ce4b017217f41eb81e100f90896144889b10662f3c60389d907ba17f203bc0410dc20174004829f0022007c3598e5102f22f144e480cb13fa24ec4818e83057a0adc4d180b305d60c14144898d11b2061c1128d37073225741ad83390676128454685c9079621e403b87df1821089602086e100ba007c3598e5100220024065829f057a0adc18288d9131a02cc0bc8bc5139227f441788330f6e2f3c2628c070796325c4ec41b586ba2db46338d1682c71e846034077819617f2004c01f0d660174728801102f2032c0048ac702c606a42fe80f91c3201da0d4cac70db617f459f872482c701747288009158e032c65781630dba0a8415182350bf9058e02e8e5100821b846578009158e004400f86b302f22f1406589fd0df61bf455385fd1426106c1ee89d882b3061c1778a60829b0d44031866b1a0e334416d80d585421c7a004c05d1ca2002437d86dd00ba39440658351017a0354004815900220a8403e8bd30c3205341e98f490a4e124a0acc31b1c25002602086e100ba035472889b70022007c3598179178a27cc4e489fd1276240c4b78a130f0a03bc2c680091186106c50287eb110627643438b3b0c621a5c32240d580ba010437089b7003e1acc728801102f227244d1816301aa284c3c28cb302b20024502416382c61a1402e80410dc2272400f89a30512032c7288351017a26dc00889fd131a0ca402c807d03520d5c4158d1681ab017472886fb02c61a1402086e11346007c0658351017a00443598179178a27f406182bd054201f40d48873036a03544ec41b5973e16243a9843b040106a602e80410dc226dc4e482ed0ce62d0c0e8886c82c7017402086e1136e27244d182ed019639441a880bd0022007c3598179178a27cc4fe816313b212a446f8891112e2e645e78b9f002616244c680c3057a0a845ad8de117d105e601687850add058e02e80410dc2272400f89a30512032c7288351017a26dc00889fd0a5203544c6832900b22b4c15f807d0db6052c1f683d31a0e1c941e48a050cb60d5c2148d170c86220441540d586a2019428880c3057a305c0da83ed07a60f246688dd68197017402086e1038e035472880cb0df600b40e689a3037200444fe801f0dba2f0c15182ab055a0abc4db807d1bc2395c2f985f10c2e107c1e4872513b200dc3ad845b139216041ab82ed11be051c44880f517322c2c1668b731319035602e8e5101961bec0e3868501aa058c6cc8e0a82c7032c02e8e5102a31bec5e141318c762d8206ac05d00821b8472880cb0df603545e189b681ab0104370805d039a268c00f8e510d0a035450280cb1a3e272414480110106021c3458689038e27f449d890312de0d5c17681311e7a01e430b861113b20f9409982cb03aa0544418835f1a2e314404e8de082a3010402e86e1002227f4276801f095207344d189c905121a1406a8a05019600b45e289f31276240c4b787df119e2d8468c84070cbe18ec31e83cd023e0cd43e0853482670d5c40c8b990fbe20bc5b0835f0cbe0a1a098c0410dc201740e689a31ca2007c34280d50196347c4e482ed0d66073c14e8011038e08940168bc513fa37ec13c858903a2335c5a1816313b1035602e8e5101961bec01680410dc207344d181cf003e19ac0048e770ca61d6c10780f713920a245e189b719be0cdc683845b150a2c92065c05d00821b840e381cf002227f4728801f1426032c3428687140a1bf43358eab1cee194c4f98bc5085208842c68531010e1fac405887510c62e7c4ec40cb80ba0104370801113fa284c72880cb140a1bf43358eab1cee27cc5e284291049032e00f805d00821b8400889fd142607344d181b91276240c4b78e5101961bfc55389f3178a1cb446187eb110633b42988b3b0a660a4469e842f085a0c42065c639003e017402086e11426073c72886b30dc6032c1c483490dba005c14f89f3136e04dc52183670a821c94214865b1d49032e02086e100ba284c00889fd1276240c4b78e51003e1acc4e4878506ba2e542b788c313e62f143f187eb1106163459d86451772) (ReplayFast.packedGroup 6 0x3ce430a86f309d6199c65481a90c7a1a1c394850b159a32ec79f854d024a155c4cf46678c2a24ba31ec9f10d0e27ba112c31f0a3e212411246318a16256427285a31ddd089e30a82268c4f29d4312c9b1140232ec519461d8c2a17da218c8570861186e2cf800e8c0f0afc0e78ac509a60ae41ec82b0857f0aec30382be8b931b7c18789ca8307272c0c186df1391060e07289c309f6265401f89cb07fe271c3c184a903061a14351873f138a19741d288910012214420683e51ac5060e4e589c3005a27042a889c70952185427d8995007e24844748953156e0f94206884f119e214445987eb110621e44488c8d0b92163c0c180f9187a271432e8d1918ba1c2c071832b8a6a0cac32346079c120ac2187c30f0a9f2de41a7854e861f0c3c2ffcac70bb703241a884d50bea0f6425f430f8bb602cc063897f0bfe133c2fe85f70372073415982b5055e265437587250e4e238c4e4830f071626f453186290f090e2e58a838b1b4917fe2ed80c712fe032405983cb07c20f7c1ec84cb1d6e32bc03489bd05621c9c0e7819f056e0bac37689c9061e13fc38d8303114e2654467803f150e2c522edc4d109aa13ac1e583e107be0f6475b8caf137a0ac45ee8727057a0bac37781b9039a17cc4e48995061e1ba42de88a712fe233c01f85db1b49153e2bf8b79158e073c2a782bd056217ae1ec85fc8a9f2de40e7857f158e13342fe449b8b16153c24d85be896f264c4d588df1351058e2a88162848f141400441bd848e361c0ee81bc854b0a9425b42a98ebe34aa13bc277055112d659a84b48bd30be463c45dd8c462bba1b2c36518490fc62cf83f08bb3168c3ce45bd860a35122d9c5b10b6516ae6428008815302a43a545a596ea078407385a48b4f00fc63a45a58c1e07a442043d5853e02044b0830915462e9407480e7001e0fdc1ea8adc8b231dec43888fb0b21164e3bd859f0b4616464388b1705261b4206dc3fb07fa036a2c0c29f1d6115ee6e882a68af3167c2bc40a792ea029c51245798a020ff4270456f8b2e0d943984565864630fa2afc5231ea1157628b8a6c8aaf301c29dc51110f114e628b8ac089af145c15981cf0bea2cc426b43998bf22af40e781c70731149e6e686548a43145c2b140778c4201da289c2b10db9144617c803f155a1efc6378b0a89bf12f400444c583722d3a261c51f0df1121e25a8085090e2f9a240c48104b21ed225fc2b1057912de6b5842103be32921b1c68f06c61cba014c5930052170a256c619165e2d02255cc9b157912862808b1b0b3615843668e5288eb17e455e81cf019213442bf8ca70e0d08f630c8c0d08da08f20e0c6db0382222a132c47517a60f6436d8be307362f4c576804707c201f40ee8264892b140c545448b80fa1352244c03b17c511fe0e3807c817734942ba80c519822b1c33881c5017511d636d81cd17a62f8c26583e1057a1c4c1268682847b08f46e68dd2847b021411e896888db1b6c0e081dd0bf2193c0db446382e63732230c03908ab048c0584451896a12142cf84e0887714041fd8cc118be13842b98b7c88431434640441f8eaa1bec3a6441b93fe12a450644159616301c4ce44078582342a1f6c5ab14250f8e00c8a6a853b1a8c14e43dd89f229c2152c2a511a90d7e150835e82130a7c08442a7853e20a2075c6a317b5030615280ea80fb030403e4123824601f2073c0e700f902de05b807c817702ec03e40b9817201f2056c0ad00f903ae153807c813b027403e4015802a03aa1ebc9a51b4a276a1e9ca0d134a272c58589da8783263c4d28b1513b50df614f882901c235ac1be837b1b7236da1d9c7a516c5050e2bb8d49028634b21d8cc3913150c464c089870622323a0c9c1931a590e9e4ff89cb030e263a1d2cb63170226f213fcb63124a09fa1ccc57717ed0e1e489897f132a0bcc4d4435f838e06da1a1cd8912f50c9e2f286ef0bd10c464c3858d13090a461db829107610a6e33787050536110475183fb1d263a5c7a6429b8e0a2ca424f829a85df33ec3c14127824e01f20afccb102be0ae210fc21f1e990a8e23483b1075e051c1238068853b22740b4405186920144390429184d2368a147c61900a22f8a143c03b048909e601b811382262eaa13ac0c71c95099e461873084bb1d54379425b8a261e7c59380370012044e18f85131ad2044c2ee8bc8847b0fec249422780320fec59c42018626144c6408a2704021ddc11342018a26289c1fe8c8102ea3c7452882a5054e080211acdcf06e6183443282df1b6d089e6f084df17bd08960638d5080ef01dc57b40f9854203e2101c3b7075e059c60c41a9835200220f0c3fb0c1106a62b581a9047a2f420d4c56b1a9505e6042818f0b462f320a6ca0d1396263c4ff8c0713b504de30a8f090686141437c82ab0f9d0496679800881f30a7c1518de11679038e2168bc0816302c403e40cb8e9a05d4510403981c600e205ec9b3138a27e407789ee814f09d413386d080ef143c31083f518461254249405d96ce28aa020c6d3074e1b3a00fc9a11aea267a00bc9d713aa080c37840018002330c507899113ba269c01f8c9f1616129408280230302371a008c57516b100361ac835b067236ca004c05d1ca2032c0048349001a0a7c718400d80ba3944065800d0cfe17f402e8e51001a19fc032807700821b8400483490196))) (q (q (ReplayFast.packedGroup 6 0x219c26140f38c2a25bc17f80f3128d10de4b5896f0122023404986e9114e1f7c55688cf195a103c0dc83cb182217f2079c4c70c2a25bc17582fb05ea254c4a7829f1d3a2a3c21e860303ce07a4079800f05760ae40e78d6f0443088421b8654887b18446e682e481e7180c0f381e90172003c21e865501ee03cc0338e32898f185470286dd12de1bf4261c6df12e5123e14f8a5a89170ac404044558cf2327220fc0e7016102a63b388110e021d9c0548b930d522c5a20ac93b1206291a054c74d06ee02a21dbc4a904c10ebe26684c70c0d0c4e2fb8f2f0d05006e37b8a0114260c4c4ee8a0f0f0a27341d784a909f2364417d86e9114e1f7c55688cf0036264400483b58a9e31fa1d7c6e113d6153c1f08caf0e4e34d41cfc0c9158d0c4e3c2800905030f7c2a784d501922b1c56a872684ab22ac3d18af3050209541ac868b04261eea0aac1551729078600c81e085df1bfc2b58724833325a422a413385de0c4c0728133001218b40cc866b16450dfe0638606848f091c558431386260022192c6150aad0c8e0c382f902050c4e28282ef14ee2ac40728133026e0c643c142ef85de29bc50742ef8a160c4c17781c71a290c4e69582ef001220dc1cc86710dda073c30385fd07b201f2177c6b30266326c41b800883c3194c32b848f0885066648782ef03c104ce26f89eb0266145c6978a09141e285432e84df13d604cc28b8003079e273459389a71702185444c8ae70f4636244dd413389be27ac5008133033226440f08cf313ba283c4d384a9007e13ec0018a09142a19745b1889110a210341f2840f079627ac30a87430bf618747978c5f038e3cb424541e1921e22b43c183230bb9066626f831f19fe27aa099c9eb0c2a04ca0b3c3af076e059c1cf81988267000c1da8cf3134e07840998991008a27345008a0f007a277466282c982c6225a0f0c9a7139a28045078abb1afa32e46598991007a34dc4ee8163106506ce03d8278830701140b5416385f200fc0c384fb09522c4c42a8bcf020a327c60380b316ad0566304860b07ca074426c41338626130a02ec3250985000e30a855f0c2a14ec0048615190a000c34281e100ba296439d851280bb000c30a868503c2182c0e888a5190a0174154802d063e0dfc20f86890d160bac06682d9036602940ee8133030602ae05589a51336265c4ce8993067a15441ab815881570a240fe89b9135e02ac4d88163135507f6144835705922e6441784a71a6e27fa099c987128e25fc46e8915130225f44bd8ef9051204cc16441b38a0a000c30a8685114a182c642805d055200b418f841f06fe2f44269854b08ca160c78d85f9037207f40d9898f12fe25f44bd865d001506ce0c181b313fe276c4d284fb0aad06ce32e81b28307060c4de41b3867a370c45b88bb117a03d45e787a3082a3d62001c05d063e185434281e1000602f42858009190a2bdc3058ce5096a158c52c860f1a922cc40d980ad15da0e620d9c1b315da0712307c2d9014a2d140d581650bf6133419345638b9a386c6a4852183ca01f202ec6150d0a0174342861500060c7c04b82eb06fe27344c88cbb024a335c55b89a70c1627741f281d109f600fc25484d9881a085c5c1441f863e26241bf800314120aa44fc89c5060e0c744cf8289083e3b4468b441f9312000c50482a913f200b44e2837f0d0a20cc5e7841f140e24cc6038cd713a9107e0018a0905521854342875517221bcc566858909d631c21bfc61506fe0ec6183853a86ff18540018a0f01961a14501805d141a00b44f882a913f615441d889b5138e39ec19e8821105a22cc3f18e6f0e15032e18c8f0080bb1bec3aa8b91083e032c379892f1dee0dfc13984d90c1d000e39480030a42283430a8097197606a431e805d1e7215342c68663076224bc20b405d8006148450681a90c7a1ca430a8097197616343318563136a280c3488693076230e44b588ff126e321455d8cf30eda0bac0228ca917da00f446288c911963cfc5cc8bcf0f4631f445a832100b9198e0018521141a0ec461c87290c2a13ac7a88cbb09e213ec79c89d719e61776022803c8ac718542b1850515cd158e30a80030a42283440081a90c7a1ca41d88f391dee2b9c3b584eb197615342c684168a43002430a852119520c6455d45218e121ca430a86850712141437c86f30f06078429082b1147a2adc1cc867107fa135c5768f2f096a0806266807d178e2e9c00740038e521854001820109be3ce4261851f0de60c943c1845d0403002430a8687040227e428b86f905d614e4654872911261a142b18307063a1c7479f89b3133e074401f8ae10b572c1c5c142018c2a0804654855f863214ee55d8008858b0a143318b60840316dc00187290c2a0e2405ec7830b55000e34387290c2a1a140d486671952000c6248cbb0402224c05e85dd0c2a06a4333800318921ca465d82010c7a1634022803d0d0e267c3948893197632a479f84fb0a7631c205ec0bd1cc2232c3d18d3719e6267a100c1a90c7a1ca430a8003189232ec2c6866719521a1c34284c305d60c4c4d98cbf1619000e79c81a90c7a1ca430a80030abe32ec2a6858d0cce1a1c3428201114a02f41628f3e800706a431e8f390cce32a43438729112619ec3b58cbb1cce16342a684f10b8621cc43f8a750f46000c3a48e1f1a6e267a33dc7291126) (ReplayFast.packedGroup 6 0x3a2a037c1270161014614f81e31b7a0c0c403404393e20a5c4f9404180a2010c4b78041063a252a028c009008625bc020894b0c462aea021c043008209144a540438082252c0218953062a073400486df057e0e7c4b9404380de0744021894f00a202440478357072e20bc5cc8b42813719d45228010811b140c6f6406f8082252c30c804112960024244809b12c601bc4ab805112a603ec4a384ff00121c6c028808d011e22a44558b130f46040c07980cd154225da07dc09b12c60024021894f06ae1434021894f00a202440478397105e20ac5cc8a7517622a842718aaf12ed03ce021894f00a202440478361072d02ee28c80ba813701bc4ab84f900a201044a5808d011e002436f8973039a153c6fe8947012602cc0648105158e1f5c2fe88cf0a45024e2a784d507c20f6465784be80df010442d894a80db0c2440e404380da251c02180510082252c046808f00de22a458988ed020501be0378963128e014454c406f80de0022044c303103901be4a385010bb215e402180510082252c046808f001e06740ef83551ba20fa44a980cd1d72175c0814043853e01044a5830300a2023404784eb0086251c27e84f709fe258c4ad89570bb20fc4007819d03be0d546e883e912a6033475c882f0faa03ec05984d11a4a0aec5d982b8808713ac020894b06060a944b1855b09f2010c4ab405180a2254c178894f05fa251c036c04103f6252a028c2eb0082252c36f897300a201b44a782f703de251a036c04112960734027405185d601044a5834900da0adc36d805080db01040e6894a80d7031c6bb81c91b3d013e14f83491c61012e14f809a808307b4025804112de01ec07e40418096010415880090dbe25cc026c3d90769012e020829f129e0134037804f00da012c03580f311fa04ac04989730112254c3ad877112ee25ac34383670de21e94680408981e6010414f894f128e04ac0498973031225bc0448091011e0d5c1cb882f15e606c43744189812206a43b687550ed6257c4a98977036a258a049c12b00820a7c4a7804d00de013c036804b00d603cc47e809101260d04072896b00061974360888d031229d44a98a330ec225da095c12b12de130c095896f128e06c402082b101121b6c3ee8bcf162602340478093020603341fd84e5149613a475d85890a96172c2e089628257089402086db009a01bc027806d009601ac07988fd0122024c359800315be254c09586bf0313010414f894f06ae251c15888990f4634dc4b1813d87f618c2095c65b0cba25cc30a84728113010414f894f01120bcc4a34089808202244b782eb03da149407ec2790011022617a829f129d010604481b901e6024404680930256255c020896f0c2a04f44b5800301fa32b40f982eb03a21be430684eb07ca3bd4680413d808203944b74041808225dc36f88e312e5010604481b9009a01bc027806d009601ac07988fd01220234394804112d61a1c6808891111a03d453a8cad03e61bc417582f503a20d54170894e808302240dc80f30c2604f40208cad155a002436f88a712e61ba433a84eb08e90106309808905d60bd417d82ff129e254c4a381cf038e2a3c6018871166a19dc30480410bee0ae41e180b8827b002436f82dd12e619d42a78eb6825707b404483f5033e04ac30b89450c1a1a1443886990d3a06ac4bb8a25011e024c0748a9710822bd4241818912be258c4ad85890a9a18d2095c617027a1834041812a833f06e40cf412b825628920cfc96b0c2e0244046860d0c12074434281f301fb11c4680408981e602244b780fd05760af41758319066e254c78588310fbe0e7207ec08912de07b40cf8947008a03f4275834f04160c641e786f9098e18844ab420b81e625cc072896b041622643d1895305f217721a7c08912de03cc14b843712d6254c10582f911321e8c75c834f09b110de1a48e9481fb02244b780f301fa0e76105822581ca25aa105c6b30006340207ec19f128e02cc044896f011a023c44887d5020a03f417582f305f2033415b894f12a62a8c1ce8d7e833f02244b7831f0c2a2ef2044c4c3044a02240cf820a869f0cdc1a48f0b12a5089617582fb056e0d244a9420b8166023404786e9114e22a44678b13020a251c0618ac70bfa17e41e58617198502260cf8225128e0bfc36f897301120af41058952844b08944a98317057508960cf82fb057a082e19b88f31e15067e3738225069e255c36f89730362185c061819f04150d3e27984ff086d089627586df12e60af41a78ac5001103ce2b1897301e608942af83408ab713bc27c84fd12b6255c70889468a470f2c66142258ac625cc11283418dbe25ba112c5230ac625cc072896b12a607b430780370ab6256c112894705f20d022adc1ed01e6158c4b985230c1e00dc4ab84c701ca25ac4b189530ab6155c6be89468c1f039462b452392a603cc30782eb05f21be429189468c1f29bc4b589530ac625cc1a0c3410bbb0cf478544598cd233d434a8c0f0caa11645428c948ac703cc16bc66b0bee3c2437e8f0705ad0d060798091011a20bc41880f50fbe0d0226cc35709b10d06680834103ed13665b2894e898f258c27684fb12b631344a3446381d237321e8c3d109a510f61fd861109c2118c272443792b6031c4a340f38c2a25bc30b89570c2603cc21b81b109e613e44ad8963018e)) (q (ReplayFast.packedGroup 6 0x1bdc0af865b00121cbc46288c715e61f7c12588030192217426883d90bea13ac1588b550575092e36f89ff001228345b18d1113b5057e36f829b140e196c373802d0dee00242b084690ada27fc4018a0d1c5e1bc446387df16c6276c1ef8617062501be13f806f000a1b9c01686f700121b7c2a085430e0a3c5450381cd038e057c2fb84cf09aa184c27580c71c5e1cbc53d8a2e82bf3d7c0af406f800a1b7c004858904fe092c78a81cd134a01bc15580c905490aae373802d0dee002436f84d109aa13ac1f083d900d20ac462289cb0e620bec38a406f838e002415582b309a213541f083d900d2136c037427f8012329c125c1cf1e290016373802d0dee1b7c004824b000a09fc52b8bfd060231141528569194e073c71942a580123c5455e81cf1ebe184c30b8069099e11ac2e8893884ff092c1aa800914ae2ff41808c451e2a2a8c0e7886b194e150a125c29f17f90016373802d0dee1b7c14d827f10060d540048a5717fa0a8c1258569099e001426d8aa284971a0c1258e328547119c2fa8e3284ff002403280c910ba0f642fa82b1083a295a002c355005a295c5fe8301154621ac2a18561000a1df4151426f8a0227fa012c44d004901fe001807e83330324049407f80fe28120c2c76506ea1d420bac6db033105b636d846117f504d637d8a130b6e2a9c4f989030fc6220c0b68645194619244ec8661085a1cb446388c90fbe2f3c09a85530a5a085c19a4135895232342e28135023a046c13f82a4826b0ccc19a8135042d05b6441816d0cb61912091c11f024505b65f280088247085c39a88c30fc60cd206bc3fd07f6035c03e80c90682071c13785fb0bfa020c3028c9b1a420d7a06bc3fd07f61b6c06b816d1e7a185430c812301ce3b3426e860709a60ca41f085f30839048e1fd80d702da1b6c058812309aa050429e812c8247035c1fe83fb07c2048c184416d8db625a40b680b081af0ff436d81c71b3a09bc15e809301ae020c0b8817507060cdc1a984e3061213ac280850705b613540c281c106be079c19441858db60b6c03183f507ca088c3278245193a357436f818513190d0603e84cb04de05c4319426f801e01e4137835e861301a40e783fb0db60afc15e8093083a08fc1268245157a3c5430a86050c02070c5d787070e8a1d1c19485071d9a138a0c2c9c913460be41fa89d907fa0fec07683550db6018c064810309a227f426e81870246071c6ce82bd06520b5419b835f072609bc419822302c6193c64e8a0a82471b6c058813f02460af42f98f3c824306140bf812103110bbe0fe81ee85cf07d40c442d383be0622020c04108290b460208664854b0104627402f805e01042cc40e3808200bc0714295808200bc240428b80822d9a006c02f00190a06017804105cd09fe017804111d509e6017828a823f00bc020811e849300bc020838c844f01042ac4225805e01046664217808200bc62d420b805e1e320fec02f0f2107d6017878883e700bc0208a2a83df00bc02087b883bf010401787b4835700bc0208798833f00bc02087ae80eb00bc020807480af010402b419380821eb20c4c0410f5105a601780411675057e1ec8127157904ae4018abc82072cc46a440fb924e163431e40919c520ac406383d080a7167c2d1800e805f024449d802f020500c6158815e805f00bc490800901f600c45f28053126e1dc416e8613148a01c63ed8727052a2de2029c0fb1262024449d800900622f9449284f9005e248466d884d0692153c53a8d0705de014c49a892d0492250a018c0fb126200bc490865b0cea19ac49b893500621d6c4a186870066024449d892509f22d8c7438cda80670234004403181f624c433a8937158e04bc01789210cfe2914335893500121a045bc865b006601c401888cd1c2a1c8c49686db0df6250c2c6868716fe23144638b990fbe0b4c48e84ad12323b4c140827e81f700bc49080090ee615d470780fb0e4e19d433f8ac70a02064a07dc009005e24841a5834d006b1404338402f812224ec0818091127600d448e82f100622d6c07d8091127600d448e82f1006600bc0188819155a04ac49b8cf103721e9a095c0fb012224ec01a891d05e200cc0178b8281f70024095893f123203ec48a8091127600d448e82f1006600bc01882cf103606c40e68b13020202cc049412b81221b7c49d40fb812224ec07d81038dbe24fa07dcde3001100d60048091127600bc01880350112246417d80fb1262140408189150216249458a84ff0e3602cc45388cf170a102a085ce0f0011040e00480fd8a02176447c8bfb1ad503ee048893b01f613e427e892515ea245207dc0911276022448c82fb005e00c407d8915108e0c8a07dc0911276022448c82fb006600bc01a8af5124a1ba407d88a703722ab44678b83081624dc1e58a3a81f7024449d8033005e1e3a079c8750b7d025e18f8ab10c2a1e6c22e80e5073608245e98be3039a07bc36d810b1cd2119c5d68cb70f0605a43414091848e0c1c12382eb0c2a00cc01780f3127e0a5c0928097126e2464113893101222b3453b8c8509d629540dc8cdb042e07d2048c0f3127e24743aa8091128503ce48e8709048e0bac019803101ca0c7c18c831d126e245449089190122250c15481fc8123091c18e891901ca24dc18c892105d600cc017803106c216ac168408f8b62) (q (ReplayFast.packedGroup 6 0x233c62086b90303103c20683cb07ca135462f807c813b196c00485fd07c2000436f80090066196c2fe83d905620f2c4d289db013a35bc7198a5d083a38a462180b3131e0f0427f871b01f7033445388cf19d6139204ec0010dbe28344d289cb05120bec00486e70cb617f41ec8429013a1ba40d880c704ea0af44dc833719be22bc31f882b140e29d40758c090ded027632d80010dbe1b9c214889f14ea027450380eb172a1bda04ec8a91626229c55682fb089e000436f803313b6241c37380090cc218fc04e80b3018e01f44c781b1034200fc5858105004606043f88192813b22843f182fb0dbe00044838005057a0cdc00b82550666046c07140078dbe00040198429001203ec5038007013a17f46508c9b1662032426a409d8dbe276c373800907c20f64158809d0cde03ac37b81a71c6629744dc8b8b049d069e4e58d131dc5027600483e100d20324081400780021b7c07d8a07141a269401989db120e10a400481b9039e071c598813b131e13fc1eb8a2f114e1f7c4678ee30d7a1aec1428499089611bc0d383cb07c20f646748d6f00d201f404e83bf025e123c00381d51371069e00484d50192326c235806881f7000436f8a0d134a16dc01989db120e0014004842f085603ec0dc81cf038e2cc409d898f09fe0f5c51788a1114e220c3ef86451da6069c120826f099d09061f083d900d2027409782e681f7002428080fb00021b7c01989db00120904484824a84831b7c00483e107b20ac4120824f137209d44c784ff145d090600488a704821f7c0348ee301921072127c6df134a0bd400483d905620f84506871b131e031c15e8587066e272c4518ee28483283445088a711061f7c3228ee30d7a083c6b7824e81f70014217863900661b7c000890700123c6c15583e107b201a41588229049a090415e80b3018e132c03e83c1131e03ec0d0835f1372074406883d703ea1fb401142ab8c72000478d80090a02092e00486df000200cc4ed82a5141a03ec12589b8854b13fc129cdf3131d092e36f8001134a0bd4002842d085e18e401989070a52002437488a1114e220c3ef86450d7a094c50f898f09a602cc21d83c100fa034c06881a105dd03ee36f89a513b6002413a898f09fe0bfc37488a70fbe3b8c71980670ce102be4c784fd145d007e0648ee500d1005e1ad811d19c237d2000c429001200041ef806f00910006004842900de01241f08caf046e153c12586fb0dfa0f6413f80fb000202bc3b882a505560c04313889e80030024214806f00920f84657854f04961bec1ec83cb04fe03ec1878017140221a4008899105fa1ba445388a9155a233c589824513ba283c4c882fd195e00244d3803f16162e0c0dc81a30332385c03480b30452000200bc009061e10a4037804907c232bc2a7824b0dfa09fc07d8005002e004402d89f9133a0d7417d86e91142227c3f18a75172a2e1c320852f0669005e004830f00de01241f08caf046e153c12586fb0dce1e144348017118a2bcc1228eaf0dd1005e004854f00de092c37d86e700920f8465782370f0a21a418786fd0db60f641e5801705661a14122801f1d5e1ba445388cf098201a40e7809311b601f45ba83e519d2224c4c542b380122e54187427f89d61b9c004854f1ad206c207dc0090b6e03ec13f891b0537153c6fe427f801213ac2a78afe81f710a407d800484730ecc5bf40fb801203ec14d8237801204e62a7827e81f700242a785b70a5201bc024824b07960f7c1f083d90dfa1bec6fe81390ee20a942458301046e0aac453889f119e29d411c84a9081e03ec4c8803f134d03ee294858d01f61cb211cca0f01f6193211bc9d7142e277415989d4827300242a78dfd0e221bec37e86db0b6e1b9c187878500b63abc37488a7113e22a44558af3119e29d458987a3061204e450b8b8713b904e62db8b6d141226440c3803f19d2327c191810507ca100c06680b3013e13942c482bd027206e41088283067208dc11c430996da269a15dc86110e2255400742b3985e0aae5aa82a484ff09fc39342a5856200241a48a7d08fe0ada14dccaf07c219fc024427f958e176c0044267977613e455c42179bce16ca0b4c331065e14b40b4415f830e0bf4395871a800b10a4002815f042e00242b586ff0497002475b83e10091085e0af80050852085c024c0090a9e133c26a80c9157a17f40e781c7056a01a403e872708d6317c36584190bbe12140244217800a057c004854f07be0f841ec89d1195e3adc1588d07186627bc10b8069039e024c15b80c705d6261438d889f14ea32744f88c930de226bc1808c6a842f0014004854f07c232bc683815f1d6e30cc39383df13a20f64373812f019206642688bdd039a071c2f984eb05d6266c37488a7113e1f7c53a82170ee20c3c5ca86851bfa05d4304860b17f60ca210bc9ef11ea27c431e8b7f1da61bc46778479042d057e002806f8012153c2ff40058dbe27d436f80090dce092c74d898f08520014037815f0a2a276c27f80470cb600b437b82670e5e23144638af30fbe09fc5068a2f0e361af40e6861905d6308213fc6df001216dc401826f1479099e14d8a07005a10a41338008849710a4002806f02be1b7c14d8a070dce00b437b80090496099e71786411006032442e83d90bea0ac415e8337027e0cbc2a187e30b12099a125c6e7005a) (ReplayFast.packedGroup 6 0x141406c86db085228f43388067039e11445db861519ca0e642558f2f04022bb212bc00904ab0c64559425399ba094640281ee849f213453a86731a122a72125c009060e2aca121c3d3131d090653c80088467015c42141a580ae1b92011c1a5004508be28f831f06fd08963ad800914ce2b1c2bf8ada840f021c34f830a82630a2409888de83ef317c15841a78012073c2f98b3109a9057e14f85bc82bb01f4268415b8012181c26884d3065211941ec85f31071044e08985050971053607c86dc828f0e1c4fd89d31eae261c4e1899d007e16aa06cc6dd085200245db82b081a700240638e291cb2135204fc0c70636073415f409d9e521f6c20484b2800b002416e8f1900d203240e3800507b217d4158809d09a2140443086dd167a12cc0ba8dbb10e22dba04ec009038e00141ec82b10bea0b7478c806901920ebc2bb8141065202c44308969167a12cc6dd887105261b4a002c00905ba3c6403480c9000a13540a080f9160a2cf426e80b0812b0b6c2c140079316271c4da84b90e760d5c41084e311a220ba002c009121204aa000c0010dbe00cc4ed80050012001c04f8095019202744d28245100600ec06c8a0c813b025405980010dbe00cc4ed800713fe13e404e89b9013e263c17b86e911522c4c45388cf000a00fc58a8181020a061c06986df13fe276c27c82f70dd2227c53a88a7119e1b9c0a68147058e2aa437b414d8dbe276c01f81ed09f20bdc374889f0ce6229c4678aad07ae07dc12b822f035609e442584a919b9025600280010dbe001c4ff809f131e02744dc803313b613e417b86e9113e22a45e78b130ce629d445388cf155a241c3738095029a304c63e815f134a00fc0c0815b034e0f5c0fb8257045e0b4a0adc67302ba056c0a980d30a5a1eca0d3c1d703a200fc4838009097a051c0ef86f7107a1cb4130868512ea106a0c0c47708de10320afc6df0012073418a89cb071e152c26a83d905620af41ab833702bd053604a80010dbe001400389ff013e263c04e89b90066276c27c82f70dd2227c4548bcf0ce6229c46786e70a52162423c852b0b1e2c744ed8181134a0c540a68567197906064c789b903da0ca40a382cf059603341aa84e91b820f9448f414793fe07440eb8146812b000436f8005000e27fc04f898f013a26e401989db09f20bdc374800911522f3c58988a7119e2ab429482bf037207341eb89a503a2075c620809508f2163c58e81478356212c66e841b02231a644ba409580120afc0e689a5131e27fc4838529097a304c63e80951396060414187c50325025600482bf039a044426a83e107b202542f98d6f006104464ff854b0b7e106c16e86130b0603e4622409f800e00142948001006600240638c590a0e37f41f083d90c0e160c158831b05b6051c01b81c71d9a044204ec0010dbe00cc4ed8007000a002404e809f141a077406cc9cb13fe13e44c783a705fa1ba44548bcf180e14ac1ee409f80021b7c0028033000e02744e582c113b627fc27c8907001212f407d89a505f61ba445388a911562ab44678b13179e1e8c0d381dd131e0e9c01f8323020a02cc04f80d919d2103c23b8403089616242d98181182609443e187c50326077c0ad823281b3002425e83cb077a009426a883d0a961f240ae80d883bb031c18285070c0d069e00086df0066276c00389ff09f2001404e89cb0dce03ec4d282fb0dd2227c53a8b6d0ded06064ff898f074e00fc60980b481f718ac028409d853e00241808c45015e0b7436f829f00120c0462280af013a0f8426a854b057e06e41d189a513b627fc2948a0d01f62c7413382ff04a503ee02581d107ae094a057cc351c65027600486df018e02cc14f89ff13b6112404e841b015e2bec1ba80cd07820f5436e40af8dbe2834373829f0dee12b436f8009018e263c4ed84f9120e12f44d280af007e229c44f88cf14ea09843468aa9107e089204ec2dd0011025600483e107b235bc03482b112cd005e1bd8094800f16dc00086df0066276c0048007039a005c1f083d909160ac44e5806b131e011c27f82fd0dd2228444f87e30ce609bc51e8671013a0e8c1218cbd03a21864103409d8452000436f80090916272c0e68907000a01f40d0809d137207741af820f043a281c1ab842f0856047c19a409d9d060c0c0ed8ec8802f2f4c003c5b7000210a40038017034e002406488030bfa073c5988069096211aa00bc00700120f6400b80c900fa200c0e38c9c802f001c00b84550206002200bc009039e040a003c6df0002269401989db0852002450680070d0a02740c083d90562005c27584ff131e35a41bf80c704ea0c5c59882bd1372272c1268337047e0a2432a8cdf0c82281a00bc0010dbe00240c083d905620f841e584290066276c4d28a0d000e027423d8005002e02cc06384cb0782263c07d8a2e802f1b7c00482bf083a0af417589cb066e1ba400b8289114e22ac55687a31aa637d44dc835904ea07bc4c787f50b4d060636f8001006610a44ed89a5141a001c04e85fd0012060400085b7034f1b7c004826f09a5060605980c701920f0464d80cd140e2a84717409d8dbe00240dc81cf038e2cc409d898f09fe00fc17f871b114e2ab44678c410d6e0602003c0010dbe28344d2803313b610a40048007013a06e40e781c7166204ec4c784ff007e0bfc38d88a7155a))))) (q (q (q (ReplayFast.packedGroup 6 0x243348e1d013e031c38086db09563c640328d9f18061e0404e406f8002001c00480d9004e281437e809f1346031c38289f30e02284c50886db141601bc255806500c6367c60189fd012a2722037c0d90002001c00486db00de27240698317075e37ca037c0d90002001c0138a050e021bf45058009013e268c38289f314262844144806f13fa02565b688cb0f463624055406f8002001c06c8027140a1bf4508833d0e02284c1ae8009018e1b6c21485190276367c0d3837f12920af413a82eb047e26dc1c8865510561a14469402780de001c06c80010066276405d89fd004e1bfc37d8aa7012a284c5bf863b020d009e000800700de009c35986390852002408089c901c617ec2fb8f2f038e3cb426a8bb700f904060378001000e284432e80d9017627f4013803313b21acc31c80090202284c0168c4b1b8622e43ef813104ca268a080c65d0d0e344c5b140e380120f641f083cb00de00040038a110cba00cc4ec80bb13fa12a406c86db1ade122c71489a3131a245c64f885111222d8c643847b142600b44f98c4b0856038a05dc027006601bc3598639000e036436d80090a0202ec51e8671157a019c7978aed08a213340638bc701ae0a8c5a28a5f15421c1a06bc5ed032e36043bf40bb801214040138001000e00cc4ec806f01b21bec05d857514262634267868707c2048c0348ac70bf2028c0dc81cb139205544d140958df6284c34389fd154e08e2013c001000e00cc4ec806f1206036436d842900122edc30c89a3004e00b437d89f3142210b4217842b0cba02542808a3d1542168433880cd09c208a40e780d70c0218143a8876713920cf40b0898d036200fc17c8169016601f408081a1036e1f4c08f820f19a905a600380d90c321b6c000815b0386377a0b0c0c703863b3204ac007000228444f986191346276406c86db001227f4625816101c637cc6b483e10be60252071c001000e27644fe84a91206002425e898d122e038a0b0c4a90002001c4818009097a13ac283898d01c7038c42788cf10a222cc43c88910e16323416286bb16c20cfc2c782950311038e01f8cdd108a0982013c001000e18644d1803313b201bc06c800914261a1c07184eb0a02141c4fe898d0952009c50886ff154e0582013c03f095219746438891111a214453a818119ba009c1b4825081c701bc003800114261a1c30c89a30066276406c84290012038c4f986ff09423d7c50889fd1212133c32e8d57095215a44e48817015e26da071c63901b214a4383852900de001c0008a130d0e00cc4ec80d901c627f455384a902c32dfc46188c7026a1f7c31f86ba81c700040038709085601bc3438009120612f42ba84cf07c217bc09186710452028c4e4835d172a230c3f180e306760692051ca450145048e2608008820f230c31f813480df000400380091416048c000800700de27245058005800e036436d800905ba184c0408d6f1e3238a403480c9083a123c00240718cea1dc416e8613148a026c038408f869208da037c001000e282c004806f06aa0d6c1ab835906ba26dc50981070ec62c0c280808f0d42176400741078002001c01689f3085a07bc3e680d90df628440008007001226dc07d89a303ba041c091c6290929041e003800113fa26340c38c4b067a27cc4ec8917007e04143e987d511661f8c43b81610b8618fc2978332820b061c17c83231b6a0412037c001000e282c06c806f142600b437d89f314220cf407188231732041c34c812282c3312c6e141238002001c00480d90a0e07740cd89b705d61f644ba41078002001c0378a1314162634003800101b21bec508802d13e60cf407187e3105a048c08389fc8247332441082f9136e03ec4d141078012140451e86710c263c62037c429001201bc250806f0e520e240008007141618e406c800913e61c1c3b7812301c61f8c4618b870aea162428081ad09c6179c083816512f1038e000800712060cc4197811b023a084c10880e28247002419b80cf8d8e0042037c001000e282c0b08001000e01bc4d180d913fa1bfc0918a11067a033a0b0c001000e03644fe87290c72240c00484bd13e61c1c215858d16da1c2446187e30fd633b40b08339034905860008007120605a2091c00701b21b6c00086ff0c3e28441cd8bef131a0bac664406f800e036400089fd001201bc4f986ff14220cf43098f19194e033c68d8dfd1319033e416882b0fc629d419786410e5d02ae0ee89b680df001c00089fd120610b4217842b0b1a2db446188cb0fc61fac3d18ced00de263405580cf0246084419c832e824706240ef82490426098c0e98122819f001c06c800113fa1b6c004817f072e0e5417583371a8902ae2c68b6d11861fac6768001000e240c004827d0506038c08e85330a9637f2037c007000227f42c68b6d11861fac67688cb0f461f8c215842f120606d40c3895d0506038c0c4811d02c20cd4067821503e9001e03b8006804b0ef422684310049001e004850501b2001c37e86fb00de185423a40078496096c09280090a0a080409988bf070e0364072870100060aa40168a770e721cec39e871d14b20744066814704ce0b3c40c8b990fbe20bc0558007141902ae1338387047602ac1a1898e847726544e5823b0cba0e92133c38712fa26d405589a884031ca407280090a0a095c36b80e50012) (ReplayFast.packedGroup 6 0x63653d8c9283031dec25784b1001e35bc1f58377052617520b1c14302c505de0a9818c82d7003c1fe8e0a82c727d40adc773011d00be3398a75008627cc6ac802e82b32b3c0ae406b808627cc17d82f105fa266c4d78985053e01aa048c04313e613ac27c84ef09fa27444ef80911309050e02186df13e504f618a8180820b019428081428177122404f8d3e807b024c26585fc805718540728159007a021461c816b005626b428280bb136204f42d18177147a0ac41cc84b502ca12ac3388aed064e133479740bb805626b42828159135604944c980e5136a056c4d48c3912fa16dc0b180bb106626e469b825d196500ae07289b5024a264c61c897d02b226ac01f815b135200f40a788e50dc613d401589b103421f5c4188879020a31cc60387cb0672089a0d0c159135603944da8c3912fa13d40ad89a9024a14444c9416b81ca26d40ac89ab02b626a40928993187225f455d86f50df226b4275850b0dc626c44dc8755196634dc288883082b3039461c815900c1056e56f876d13721b8c12a89ac807b00f40ad89ad0dc6199c4dc415b84aa00f60728125187200f401586e3135a145c09e815b0c2a2ac400780f9147a0e6425584d715da2e9c03e415980561b8c4d68c39024a0114056403d81ca02ec4dc89b1135226d461c8125008a264c4be861505ae06a401e89ad09e22efc2ab816b135500f630a8125017626e416b8003136a30e4022803d135230e44be89b1024a264c0d089aa817726c40928c39070e26a44da8045132625f438486e3135a185405d89ab007e13ec25481590d0a068616484b683370f841da418b8cea33c430981cf03f1029e3098c9d0d32029a0c1ceaf0a7d00be4c282f706ce0c840174181839a2fbc2fd82b102ff0f640044169894616ec145839282c30004321402991522f3c44f8a750051056e2cf8f4082ab1884566850f07ea1d74212414b87fa294c274413b954a117c243402b8056017203dc07b0315048e34781d7169102b601e8bf3174618842e9407b833e1fa202ec0e5001202b402e86150a71017603b89db0a0a02b42b286151576017418689ff131e13ec4dc8abb05d601ec4d28505142a339424983e5049e247a056c50500f61b5c04bc61515760c1c04b807708ba2aec28280ad14b200540428165096a0c9c5988f2f038a133459380f9129102b62cf85a3001e09c40f2835e812f321428280970b9a2f44660807c812f296428285e3014a02b46a4810312920e6203dc09700f6048a098c26d1dc1048e091809700120fd43ae82a91ac637bc01e873f18a60112091cacd012d032e01f8322812f18540928037134a276c15489ff019603944e58a0d0836048c117898f007e13ec17c8159012e3212091c0e5141a185406589cb024a26944ed82a913fe00b440989e909da155c6be898e823700641fc8e0a820f0a846bd410180d235bc0a58bdc81770f7c28d80ba81c7000475240ab807e2574055810481b30fdc60a40d38afa2de42b586fd043a0782055c7cd03dd01ce66787a506d1010e00486150a0a010c4e083190df1010e120804302660aa43ae807313a201ec055818281773cbc2fb842701762cd434140bb8bee109c211866d19ed02ae039863713a101ce0218133055227b4039822f130a13ec1ff804704821d744f884a907121854104899b007e0be40ac80978e72044a039c3ff0482010c099875d13e20aa44f687550712277c40984ed00e6266c61c8325130901ce0398097008d017e342805e8103074434289748087010c4fa80810dc6277a040c0ab0c2a02044cd82410eea27c4144804313ea0e2405d841301a612ac2bb87d081a727c44f7800312ca1bc205dc0ab0a2e0c1c55840ab80861ca41c4824101ca1e0a040c3890c6e03c402380e500e718bc104404384821dac14b86e7008604944cd807713a201cc09b800280e7355c4f6406f8e0201ba038c6fb0eb6347c3c98bf51dd21d3a037cb8f15123ba424684910539009e0a583510571009637e866b004a15d46838ad71d6d0096595866b0dfa153c75b8d0707c20b741a4861d0f09008e37d8224800f30a403840058c261162000c009000203640038903004e281437e87010e0a284450989f300de263400289c906ba0cf40398851036200945c388c311661f8c198832f023614b46e1865b089e08b45f2824503260b444ec89a30fe2008c1e24025940a1c144f98701142612f42c484790b1a00944fe808117e6140411e89d909c233ac4d140818b121634271850113f901ce000800701b2009c50286fd142200144e4833d0e02284c1ae870513e6208c46283310a5e2e1a002c0730012036436d8001000e009c50280810852383c00280ab060231142558c9b015e019c1f085730ce217f426a8d0f056a177c2f08290815703640008007004e281400480731c1e001403786db0102140451e86710956326c03381cf146e0d140ad84511d0a133447780958c362d2a039c001000e002406c86db004e281437e8081134601bc4c6870513e61c045098a1113fa312c2c68095136e0d9c54e88c511922e645e782f3059a033403989d9000a323450540819d3e0f840404095800e000406c8027140a1b6c2148009060231142558c9b015e019c1f085fd038e025417082e506e62b8c293409581ee180c32a406f80de184c06c80070002009c50286fd00de)) (q (ReplayFast.packedGroup 6 0x2dc0584077800627242e4800880c3000c3bf813a8007095c001405d869204e2022c2030e4d00b608f8536805700b400640038056011434282970006229409b404580560a5c04b81250c2a35f416b80f900c206a403b86dd0df604cc022800d0b1a3c9404b872d11922f3c02e854d0622023c20b405d80ba279203bc1250c2a03e416b8505015a3214471870d08e901764df8d83139d00ae30a83b100560c7429d402b9afa039405e802d001a002455d802b00ee26f407289c70012011c02e80450002044c3808003138a19746cb402b870e002402e80450aa200ac19e8001019620844bd8d891169032e417882d17321fac5ad887b0a6102f604b80bc815b18542a786dd00520ac415783d90bf5011637380ad0072091c183802b012e03944fd80cb01da0494022899d138605544e9803f01ba1414078861503a209745eb805c81e3141430a811314ee1ce430540dd812e049437380ad00722784371805d0df618540a640ad8012141412383070056037402e8729012e03944fd80cb01da0494022899d138602b40a381d101e2000c5b8865b0c2a11d408940f18a0a10f437e851281bb025c092899d138603944fd828901960be437184a7080e2782065c0cb012e03c44c340cb8196002203dc82f118a2e341cb8aeb0ade01ea065c0970366261a04bc0090aba025a05fc19301a207f2048c0bf02e9023e2df85c30952101202fc7eb0aa201360008530808713ec06540398266284a017c68b1e1d00a626a809307c217d475b400d808627cc01c89c1001a0bc417d82fd135e266c0fd8984801b050c4fa804313e600bc4f6800d09de13e427e89df13a226142a7851c801b00340044013860a0a7c65781090b090036026814313ea00e44e0804313e600bc4f6800d06ba23d4374854f113e22a4455802914ea2f3c3d18b95170e2bac6888dfd13a226140c38013072e05a412c81f2809b050c4fa80391382010c4f9802f13da00341ae854b00121b8404786e9113e22a44558a7516261e8c1b28b95170e16e46fe8393072e261419b83390676096414a87c3101e02d46838d1113de274437881ba801b07140068caf08920cdc619804313e600bc4f68039138223d402f898509fa0bf4048804d178626ba048c0430dd227ca02fc9f7001a32bc2248337008627cc01789ed0072270447a819b13be03744d782f1025201361ab88a1113e22ac3f186730f462d6c197833107260e4411580a10241003661989f710a627c402f82b1009a2614006899b039a00240cc8ac70bd50136026800880bf30cc36e400d8072270402189f305fa00bc4f684fd0dd222ac3d188a9179e229c3ef8039138200bc4f68187008627cc27e88f51b6231cc1aa800d0b8e017c6a0408f805e27b402189f309f234444e84039838a00e44f786fd17860a3c01c89ef135e023c01789ed0692024402189f313360bd4374889f0ce629d44fb86fd1b321ffa047c03913de139c0044039808606dc01c80498ee2023a01cc02f13da27c401c81c5069202440868049038a27dc61985b30eb61d3c1bc82c3001d01260e2802f13da27c401c834901220124086c18d02190126041802f13ee30cc1bb8048821b010c4f986e10dd2277c17b854f1bfa2612024c75b009209ac3a6404b838e0d7c6a382b680930d2459b875b1c8100e64d7804b00920c041fe83fb03ce07a46dd80390b01012602589af005e078c0f481c5009e0d240868da302ae37441b982df046a36dc2f885f3091a01220abc29f06020a9c55183ad01d22ed2086c9af0096078c4cd81d10ee204344c2857b0d362a7a086c04f03720d24180802f008627cc076810d05fe229c55681f104f6059a025c9af0602012c4fb80fb1ba20d5414f82e51ad62614086889f14ea1cbc34283fd14a5043601789ed008627cc27e81430dd227d417f81a5009d03ee180829f05c1034e33580d3038e3adc1f08cd081bb085c02189f3021a078c4cd80dd02860bec4fa8a811381037608681e313360744017804313e607145408acb138227c4144829f01f6229c45580dd155a1e8c6fd81f106aa0b540dc8b4d1be90436086811113e10436086804b1381043602189f3053e043417582fd03420b92086c0fb005e010c1c486b311561e8c06e8dfb06aa04346b58984821b00bc4f68d3708fa266a06ec8ab0f46229c3ef802f13da010c4f988f50d0a1ab43578017001e36f406e899b130a35046d8800d18e501ae70284e0805f010c4f986e113be01ac01789f7021a0712035c16300d62702017c0fb005e229a07dc04313e61b7c374827f13e900be556802f02c6270407d818b051206744e885b7113e22ac53a87a306c631ac5c6873115d60e5c0ab81df03de1f943fa8c00831700bc4d78089133503ee01789af13e2062c07d899a831727c402189f303da06d40b1818a834f13fc564402f808627cc36f819d13a2010c4f9816313820bc44ef85b713ea21a44c2802f09fe2a4a0d2c1cd133506764ef8bf3038a058c4e0804313e616844fb8053034e16245c388c515e606744d782f1034906760b189c1008627cc0ce82a7130a3abc38d800914c627420d3c5a100a616240b189f7034e0e020e2c043036f27cc0dac6df13e9069e0b189c1008627cc1398b87118a35ac579898505fa1b8438d86df13be274453189f4834b09fc37441a181c22612054c7010151) (ReplayFast.packedGroup 6 0x2af409b87110061019633a854f1d6e00a4392806500ce0ad45c4401382de0544009818f030605fc2be816f05d6064c023817102b219fc0e6803c82e30a7c0df8170831f066c0bfc01302de0a7c1758caf02be0ae415b80c900d207240c1401382de047c00980ad05f204a41d181cd1e0a03245ce8cae82e3076c5d282e5040a05c4134838482df025c6f1814b844e287408f41418192091430c8bd307c20f6403481bd00f9040e36d800d03fa05bc5f040a381460714578800d03fa05bc08141358a1a04d2051c6a5014504d602984568207087c00740f38aa2017c07940c586ce038a051c1d70ca1013633880c5020500b6016804d014608a406584df004215d42bc8501035a1764007812f998207a4090c07d147a0d7c10c8670823b230479382e2823718445298b7519c62102051c009009a00b428085d90137184c15d404d801200b432d809b0c2632740268f19038e01f408140118022140469282b519e1026e04d8109005a043432d822901e2032c66985750072055437888c51732140466084cf07c23adc6578d69147a05741588475012e01a40e382b7059a051c0ff80cd1cea138c10c8052813700b432d809b0452032c2ba80a307c23ad204dc65b16ee00b4280802d0cb60f8404d80cb0c26046c2bb8abc823716440c7877b0b26179a038cdf307b20ac42838df31ad2119410e82db0282071c03840ed85720af40e68136805b00b401c802b0cb60214080822901da032c36d82b1023605fc2fe82ad0e4a0fec1e4845b040504061228613193a044434c85f7038e37c40f58a9f02963d0c369841118f503b601680390452238c06540c18c260f8c2fb408f967a3cdc074819c805b002432d80ed005a032c11482dd0c2601342458c9d038e1ca4309804d0bee040415d80c1011e1b7410881f482030234309886118f6013459e80731c1a024455e408f8c260aec07380c1010602c436e84cb0422050c271407390e2023c6dd404d87b217da016c0ed021a049432d804d000e03c403f81e50b1a16bc0398c610cbe198409a863f005901ce32d810d01da0134003807f01e2198432f820707c20f2c0f285af0db604942c6808d016e04842178073025212b40e9892700d22314461812f0f7a1fac09a810107ce14dc109811d03bd01ce092808d016e0484217858d09521cb403988c511861ef43f583e70a6e33b408e81df0201081e09281e50b1a16bc1a485f70c3204a426784eb09aa001c36d80f1024a023405b84a9097a04847148d1d015a01f401f83b9176e10a4016884f10ea09846098232805b04843f5802d026907960dd85ae809b03b4086812503da16342a5800701e201345bf41d38c323c7a076c0ed015a074c14d80ca805b085401640ed83a6032c394865b01da153c0f28113048a33c416e8613038e3adc65785f7157a0f64018813701220aea0f2c13915ae32ba0e9c7290e120374114865b02c7023412281628313023405b4163993a0b7430981628027066c0094163839e0272080c6610cbe0622052c4eb02c62bfc09d40458c262af2013c04f039e07340e38e4f06020d24387854f004e04040228d6508ca02942fb82e50c2635e20a1c1e503a6003a026c04d1185021614f86d5003a1bec00b81a70e72005c6de82170cb6335c0428b030222184c0a58dc103d23c6463d830a810b335c00b82a7042e0a7c042820701f6377c17489050c22050c1af81c709ba003c10c8da9057a369c3388ebc840f005c1538dbd042e196c0e881e9001e03a427486050bf206e410382290361021600b82a7042e0a7c042808707fa30dc308860909d20b6407380090f2e125c2bc8d9500d231140a1414b8d5a052c54f42078dbe06c20a5c491090a37041034017802e1ab410b814a803b0a7c00e822b0f26005a00ec22d0e820072103c2450c263c64103401d86f6005c1fe801c845b0a7c115c2171a721d4c52786c9001d06c60d8898e8453043432e80f0803b0074308404d8fd60132113ca1b02120bb409442259ad609cc153416d83ce05b2028c61900a1046e356811a843b14a42c142118a521c1a104c5290b69080e2948446840314a4221412d8a5204b2006c547001907f62a0800c83f3151400641f59ce60032093c127001907c62b4800c83df15b400641ed8ad600320f2c5ad001907862cd800c83af10fc00641d38b5200320e5c4410019071621c800c83771bfc00641b78e0a003200cc01907f62cf20dac401080504d637f813482470db4091416d87f605b207fc08714e502ee09d80fe80a3014405d41b388a212ea0d8c3d7019506be1e080ca8353172c2e741a7842e37aa014c54f0051069617f81a683430a94065411b810e046a012c0250011067618085808333186423641938afa0f6a0c6c66f0869062e2a1800c82d31524006408f8da61b3c14980dc80e33b340474003800601c209ac003026901be001806e81af000c06b401b8006006a020c0030081059e00181b082c7000c46c415780060fb20aac0031d11051e00188da8287000c6fd413b8006245a09bc003065104ce001877e8253000c4d14125800627f2090c0031205047e00189c88227000c3c2410d80062812084c003136d03c60018a0a81cb000c3be40dd80061e02065c003142102f60018786816f000c4ec40ad8006263200ec5b3003a1d4a04bc0031a7e26dc0d789c8811f))) (q (q (ReplayFast.packedGroup 6 0x143098f1905ba01a406481ef09aa0f6409381e7020e2ccc6a3835e814f196c042824502021d8c05340ed811209145e9809f022e119c1ec804700d20ac40a0824d01d9027605f809c827b13ac6b48166824f0ac409380b1088a2cb40c540998c3204f2021c1b703c21b746cc8043056213a40e5809880873664286804280b71c0402d416f8a0212e205ac1770169057e1f08d6f07b20ac406484cb00fa01a40e38e39056e0eac1d48d2c82a30c5c28c837e817706dc64d80c909aa0f6428940a38056030c14f8301028a02bc0f880bb09a9007e0db80a302de007c24f815e803f28dc00f815109a905be0db85f7031a035436e408381ee184c3b2811102de020a047c0f70c26366404740f78c2604f2041c1eb010603fc0c084c8809f13ac027816680a70b746b786131e3201a40648107050e07bc26a84d107b20ac409380b110c2137404740058c263c6400280f700a502e6180829f05ca2a8c274837317f501862808dfd1a9201842674079854e35ac0f38079017230ea009c02b0c2e1a8c380818d185625c430480f707e60fbc00940a3836e019c0f880a282df0a7c34c830115f606146cd81731a4e2192074c861011d035e380893c80cb140455080e9099e28f403280d680af015c206416986b605ea0b2c71b0125058e0db8bc282c316740244115832a0c5c286811482bf0f841ec85f302bd0516180829f00c60d1c0a28f050531057e158807d0839056e18b850706fd003e3b385a10a0215e42708179001e0a3476a407386d601ca036c0650bc9001e036800682b3126c1294057876e20f442181df0462015a087c25f021d00560b2801482af0784210407780ee163c0be83dd0a96344401341538b66370206fc68501bd05460f7806880e7165c3984003800601ca038c00300e1052600181b0828f000c108413b800638fa030c00300c104e600181a0826f000c12140d78006035a099c0031c5d04c600181ae825f000c20d412180060e9a08ec0031dc5045e0018f1a8227000c404410b800615c2075c00317f903960018a5681bb000c65e40d38006241a067c0030265032e0018a068187000c07240bf8006037205ec003137102ce00180ca8137000c4e54095800602f2049c003131d020600189e880bb000c5064049800627fa018c0031429009e00189da804b000c4d24023964a39c40e885b3183d00460e58b52800f042c69840038022056c0088023000600940118039001204940138109005a043400380f11926231c3ef8c870311001e0038010804700440248022804f00c414f801106921dc433a890d0e4e009c547809a8063008c0088003004604940788039004a01fc016810d006216345bf88c311060582018c02300720434016807f01e200240b081ed110634444478c87016d008e0188023002100c60188008809f0c5c0c880c3022d00c600883490102024c02e854f00620a6c68386db03761c344c88a09012a269c05f89bb1c9e013c18080b3019206e41c580af0326277205fc157141e0bfc37488a9179e229c46787df1402242c04689dd095200fc0148c9f1a3210341e583bb0bfa13540dc80b3003e369458a844903aa02fa049c09305360022049c0090126004414f8e4f009e0c0462281c7015e02ee03e8bb7086602966e8811c812700240498c43010200441a4854f014a341c01881bb0e2a02ea018c54f0061026604c81688177249c2c68624812b00441a48d2281270a3c0084081801200443b9857514c614040828671158e3b0202ec05d002101de2c781530b85016e35180eb048a194c0988b25078e144a029c69512e9011653a867318120204165404383c2138201ec03d00861a9c0294043807a118c284403d87ea338c0298a308023004400440298aa6248a006c149027e003426a401b893a162c2e34011802232bc2be80d28027080432c401180b600445318012801b003464c81f8802704e461481128023153c683805b0022004c01e829f02be01140dd8095027600a400d8a01132227744e681871e0a19d44d386e9114e22a44678b130086069406680b30126041c26a81b90be60f2c1ec8da5157a327c674817503a206d41748cab041100a601e815f012a04ec00880130dd201140dd803d012a01dc187867502be02ec05980288177227c53a8b87113e29d42b788a91626229c46786b3027616242c68a170b2a27e44c38b950d0a1a4c524899d01762fac140407782be04ec00880130dd2227c53a807716da32ec5ca4095807a057c06781ad0a0203242ec84cf032e01942f2812f00a5019622f81b2808b2f0c01ecdfd007a140426781ad0192033c6608671158e2af41f082b1039e051c15b81b303fe2f1c0908094807b37f409c811300ca19d436d804501d90046008820d0a9e00f2069ccaf0cfe2b5a01ec03d00b600b4086811f007201fc060c35d01c500f601e82dd195d00f60088675007a01160648044807b019433a80298126135408385f307b22af4048809a8023153c02d803900221bf4683866b0052034c65782b5007a056202dc54f0df600c601480c9158e3adc39283e115a90046086801101e2042408f801306c21bc446288cb17321e8c018805b021214045d884e280b7153c0d6850100a63304290812080631ca408f8013024a044c09c8337195e331c0cd80ac802319d4008806500b6184c14d81630182) (ReplayFast.packedGroup 6 0xc0038017001a00440098109007201fc0624013800e004c0a38bc2802700240018007002e0044006803900fe004c060811e8027000c003829f06023114057806707c2008c01480a3010e079c0254011800e005c086400d800e009c00180170451001e001800d000e19f404a8025001100360138005002e001c00980b701520494254806f005a00dc3518701005600740a6800d0cda326c2f8804f002216246fc83770742222465a401181e6009a006c05b000f00140138017005a04a401c800702120d9c006811f02960cf41448d890246337c417882d1056083c5cc87e314ea332c5ad8ae118162bac1b780cd03a2046405086e306be010401083b9056201f4058400d801a0024001808d02a2008c0b78067039e28dc33786db083a359c0af400d804e005c003810900720494008858d001a2a72008c019036e00b436e82b101f200440e585ef01aa018c08581028033007c64d81ef0175001e0138017008a009c0028017000600bc01e8007019e00e408f835d067a058c0168129016e0a7c07e80ad007e0be400d882f01ea2e0c0e88023178601842808105146e133421e85d9025a070c20f4007805e00c4180829f000e00a402c80870d4a167c1fe80b90b4a114c00c40318602010a017c003002e009c0618031023e011400b8039002e058c016802f025100c60018145001202bc64d830107c234740148067006101163718020805b00241228c9b17a6022430c83d905621b7460681990122192c0b540258046140403180d68037005c00285e9023d006607380d900350016001801701e1000e00486131e32008c01380170006047c16e86131e3201a40128125000a00ac34c80a70222154454f8019021201c402280ac803305b45e14005802e009c0018125023e00e400c8109000a03bc2c6800d80be230a002c017000600640aa80bf00720b743098f1900d2009404681ef09aa0f64002810d005a049c083800d027e03fc2228223031607047a280df01c5006600186131e320b74046829f01121b7404e8669028e0402001c6131e32008c0468613004a0b746b781070106123c02980f71e3201a4430801901d2023c63d8091000619a40a34045804e3b7c6e140358a6a0cb4323402f804e005c09280710b1a39240564027802e02ca012c0c90255008e2808a3d0069005e0178017004e00bc01180170dbe0df4012402f8012014400b4023802e0bac02280230306287414f802e8047005c0228023012e36f45748cab04ee011c00b80450046025c6de8ae9195609dc0f18da08047011400b81fb0045011600480170132056c013c6df004d010e2bc80288063021c352822080471b7c0114025804a0bd405e402f98ee08946558bf901c22a5403c4029853e0292013c02505fe024a011c09b05e202f200dcf270339005e00486df00460094019802700360174018802f0dd222ac3d1889f0ce6005c05e802b0052026c09d828916b60e5c0668aa100e20482014c4bd004e017401786e911522f3c44f8673114e233c3ef802b01a6003c0ad8049025e024c0878029007e01dc0ac805680471b7c0198027003600c401786e9113e19cc00b80bd004604f401dc245007603b2017c4eb02ce13cc27c8081009204e455085790b4204d402683d91d9a01ac0e782191299006e36f80310066005c01381110c260744430801b0dd2227c33980dd0106044c599815280371a6454f861302ce13cc27c80db01022a840244017804e00ac06982c1053e02240428217002e30f401282a701f6032c04981670136069c374803f114e22a445587df155a2c4c5e787a300361d8c02e8137023a2e0c0178b5103461a240ec84a50fe61fe4145816900e9008e0118e051879006e04d8dbd004a0a9c049803f053e0b0402481210646006c06680ab05d2053c6db40318dbe00c4022805d0066009c07280bd01d6010c013803100aa23145cc8af318c61c6c0b086e9019a002404984eb0272027c6fe84e3006e06a202ac0270e622aa4378872f0b120124065868500aa1c6c3748009012613ac2bc8139018e04d46cf84e107c219bc10d8bae80ab2bac1b480730356212c0cf87e90f8e1cbc34281f31552009c453889f115222ac5798aad119e19cc58987a30116318c3ff81d107ca37dc012803703aa015404d828900f637d419c87ee80ab033402480d3071204540498167007e03446748c8b04161adc1e687ef00aa02d2021c0bd0062010c4628b9915e6318c0b086e9019a07844b64043817a00c437880cb036e010c6cc816114721ffa072c6df008a0174019802700620b040448025022e046c04d80e502660a2444f8a7506d22bac0398aa900ea1fe409841338dd200240ee81668263229c5798aad0b4e01ea08dc089004e00c407d8dcf0236231457986e902c2001c0b3411b86aa1cbc55486850236012208bc6df011200940228033004e00c408b809b01ca01740188163019604cc3788d57118a0124579815702c9045e36f804500ba00cc018808902c6032c07d835506e2373c37881431d5a138207dc301053e2a8c07d82a7019a074409884c50291011e18181e315d207ec436804702e2039a022c005008a051c00482dd0c26218436e8d99040607da022c6df0062045c022813d8dc20202022c6df017a03ac0a086131e320b7403481ef027a0114549414180a6002208bc0090203)) (q (ReplayFast.packedGroup 2 0x1f8405680350035007e00380110026000c00b800500321a2c3448033007604a400a80b7001e056c09280ad0952323466e858f04a1007601380190022003445987eb11060cac3854015804e006400b8013000600cc2a585550aa200840928dfd0a02003c2d08aa100ca3304267815d002a01b200cc02b0027) (q (ReplayFast.packedGroup 1 0x213c43a888f000e003c00f8b630249001e0018007000a009c00b80190022003400a801d105a00cc01d8129023e0cf40058dc3021222e445881dd110a) (ReplayFast.packedGroup 0 0x98003002e00140068033016e00540048001003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477037 : (runProg 6 (evenMask 217) (s2477037,get4 s2477037 0) p2477037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h29 h52 h58 h64 h90 h105 h107 h114 h115 h122
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2477037 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3514,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z990,Z4146,Z990,Z990⟩,Z1804,(R u115 Z2626 115)⟩,⟨⟨(R u71 Z310 71),Z3801,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1172,(R u7 Z1978 7),(R u114 Z2797 114)⟩,⟨⟨Z551,Z3932,Z551,Z551⟩,(R u90 Z1402 90),(R u107 Z2250 107),(R u121 Z3142 121)⟩,⟨⟨Z751,Z4020,Z751,Z751⟩,(R Z1582 u93 93),Z2377,Z3313⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3591,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z1051 u69 69) u93 93),Z1848,(R u115 Z2681 115)⟩,⟨⟨(R u1 Z379 1),Z3859,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 (R u90 Z1251 90) 121),Z2019,Z2841⟩,⟨⟨(R Z602 u5 5),Z3953,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1418,Z2266,(R Z3206 u122 122)⟩,⟨⟨Z792,Z4044,Z792,Z792⟩,Z1620,(R u107 Z2414 107),Z3337⟩⟩,⟨⟨⟨Z163,Z3635,Z163,Z163⟩,(R u70 Z1093 70),Z1895,Z2716⟩,⟨⟨(R u90 Z457 90),Z3881,(R u90 Z457 90),(R u90 Z457 90)⟩,Z1322,Z2135,(R Z2883 u64 64)⟩,⟨⟨(R u70 Z668 70),Z3976,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1497,(R Z2323 u105 105),Z3246⟩,⟨⟨(R u114 Z875 114),Z4093,(R u114 Z875 114),(R u114 Z875 114)⟩,(R (R Z1661 u41 41) u49 49),Z2457,Z3403⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3708,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1130 7),(R u70 Z1946 70),Z2757⟩,⟨⟨(R u107 Z510 107),Z3905,(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1370 u123 123),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z709,Z3998,Z709,Z709⟩,Z1541,Z2356,Z3297⟩,⟨⟨(R u115 Z931 115),Z4115,(R u115 Z931 115),(R u115 Z931 115)⟩,(R u114 Z1736 114),Z2479,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3530,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,Z4161,Z1001,Z1001⟩,Z1821,(R (R u115 (R Z2641 u113 113) 115) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3817,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1181,(R u71 Z1994 71),Z2809⟩,⟨⟨Z556,Z3936,Z556,Z556⟩,Z1406,(R u107 Z2254 107),Z3158⟩,⟨⟨Z760,Z4027,Z760,Z760⟩,Z1587,Z2382,Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3613,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1057,Z1852,(R u114 Z2685 114)⟩,⟨⟨(R u65 Z402 65),Z3863,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u90 Z1296 90),Z2028,Z2846⟩,⟨⟨Z619,Z3957,Z619,Z619⟩,Z1426,Z2276,Z3211⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4064,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1630,(R u107 Z2419 107),Z3372⟩⟩,⟨⟨⟨Z190,Z3647,Z190,Z190⟩,(R u70 Z1100 70),Z1905,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u90 Z466 90),Z3885,(R u90 Z466 90),(R u90 Z466 90)⟩,(R Z1343 u25 25),Z2156,Z2896⟩,⟨⟨(R u70 Z676 70),Z3980,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u90 Z1520 90),(R Z2328 u105 105),Z3257⟩,⟨⟨(R u90 Z882 90),Z4099,(R u90 Z882 90),(R u90 Z882 90)⟩,(R (R Z1687 u105 105) u113 113),(R Z2461 u64 64),Z3422⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3735,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1144 71),(R u70 Z1951 70),(R u114 Z2780 114)⟩,⟨⟨(R u107 Z519 107),Z3913,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1374 u123 123),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R (R Z3077 u52 52) u59 59) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4006,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u29 Z1549 29),Z2360,Z3301⟩,⟨⟨(R u115 Z942 115),Z4121,(R u115 Z942 115),(R u115 Z942 115)⟩,(R (R Z1770 u43 43) u51 51),Z2485,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1013 29),Z4165,(R u29 Z1013 29),(R u29 Z1013 29)⟩,Z1826,(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3828,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1194,(R u71 Z2002 71),Z2820⟩,⟨⟨Z575,Z3940,Z575,Z575⟩,Z1410,(R u107 Z2258 107),Z3188⟩,⟨⟨Z777,Z4031,Z777,Z777⟩,(R Z1609 u64 64),Z2390,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3617,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1073 6),(R Z1875 u5 5),(R u114 Z2689 114)⟩,⟨⟨(R Z417 u105 105),Z3873,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u90 Z1306 90),Z2051,Z2856⟩,⟨⟨(R u6 Z635 6),Z3963,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u29 (R Z1451 u25 25) 29) u61 61),(R (R Z2297 u41 41) u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4069,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1636,(R u107 Z2425 107),Z3378⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3654,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1110,(R u6 Z1918 6),(R Z2747 u113 113)⟩,⟨⟨Z477,Z3897,Z477,Z477⟩,(R Z1347 u59 59),(R (R Z2166 u105 105) u122 122),Z2907⟩,⟨⟨(R u7 Z688 7),Z3986,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u90 Z1526 90),Z2332,(R Z3262 u123 123)⟩,⟨⟨Z898,Z4104,Z898,Z898⟩,Z1721,Z2466,Z3432⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3757,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u71 Z1152 71),(R u7 Z1965 7),Z2787⟩,⟨⟨Z533,Z3917,Z533,Z533⟩,Z1382,Z2236,Z3098⟩,⟨⟨(R u71 Z729 71),Z4010,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1565,Z2365,Z3305⟩,⟨⟨(R Z973 u52 52),Z4136,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u107 Z1777 107),(R u114 Z2580 114),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3577,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1031,Z1831,(R u115 (R u114 Z2677 114) 115)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3832,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1212,Z2011,(R u115 Z2837 115)⟩,⟨⟨Z580,Z3945,Z580,Z580⟩,(R u90 Z1414 90),Z2262,Z3199⟩,⟨⟨Z787,Z4037,Z787,Z787⟩,(R Z1613 u64 64),(R Z2404 u43 43),Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3623,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1079,Z1886,Z2700⟩,⟨⟨(R u90 Z450 90),Z3877,(R u90 Z450 90),(R u90 Z450 90)⟩,(R (R u90 Z1318 90) u122 122),Z2062,Z2875⟩,⟨⟨(R u6 Z651 6),Z3972,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u29 Z1483 29),Z2304,Z3239⟩,⟨⟨Z845,Z4075,Z845,Z845⟩,Z1640,Z2439,Z3385⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3670,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1120 7),(R u70 Z1938 70),(R Z2752 u113 113)⟩,⟨⟨(R Z500 u43 43),Z3901,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1356,(R u107 Z2201 107),Z2911⟩,⟨⟨(R u7 Z697 7),Z3992,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u29 Z1536 29),Z2340,Z3293⟩,⟨⟨(R Z924 u51 51),Z4110,(R Z924 u51 51),(R Z924 u51 51)⟩,(R u114 Z1727 114),Z2473,Z3437⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3761,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1158,(R u7 Z1973 7),(R u114 Z2792 114)⟩,⟨⟨Z545,Z3923,Z545,Z545⟩,Z1392,Z2240,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z739,Z4014,Z739,Z739⟩,Z1570,Z2369,Z3309⟩,⟨⟨(R Z977 u52 52),Z4142,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u115 Z1784 115),(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3515,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z995,Z4158,Z995,Z995⟩,Z1806,(R u115 Z2627 115)⟩,⟨⟨(R u71 Z311 71),Z3803,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1174,Z1979,Z2803⟩,⟨⟨Z552,Z3933,Z552,Z552⟩,(R u90 Z1403 90),(R u107 Z2251 107),(R u121 Z3143 121)⟩,⟨⟨Z752,Z4021,Z752,Z752⟩,(R Z1583 u93 93),Z2379,Z3314⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3593,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1054 u69 69) u93 93),Z1849,(R u115 Z2682 115)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3860,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u121 (R u90 Z1252 90) 121),Z2022,(R u115 Z2843 115)⟩,⟨⟨Z607,Z3954,Z607,Z607⟩,Z1419,Z2268,(R Z3207 u122 122)⟩,⟨⟨(R u1 Z795 1),Z4045,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1622,(R u107 Z2415 107),Z3339⟩⟩,⟨⟨⟨Z187,Z3641,Z187,Z187⟩,(R u70 Z1095 70),(R Z1900 u69 69),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u90 Z459 90),Z3882,(R u90 Z459 90),(R u90 Z459 90)⟩,Z1328,(R u58 Z2136 58),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u70 Z670 70),Z3977,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1507 u26 26),(R Z2324 u105 105),Z3247⟩,⟨⟨(R u90 Z876 90),Z4094,(R u90 Z876 90),(R u90 Z876 90)⟩,(R u65 Z1670 65),(R Z2458 u64 64),Z3412⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3710,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1132,(R u70 Z1947 70),Z2768⟩,⟨⟨Z512,Z3906,Z512,Z512⟩,(R Z1371 u123 123),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u71 Z714 71),Z3999,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1543,Z2357,Z3298⟩,⟨⟨(R u115 Z933 115),Z4118,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1741,Z2482,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3539,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,Z4162,Z1002,Z1002⟩,(R Z1823 u52 52),(R (R u115 (R Z2642 u113 113) 115) u123 123)⟩,⟨⟨Z315,Z3823,Z315,Z315⟩,Z1186,(R u71 Z1997 71),Z2810⟩,⟨⟨Z568,Z3937,Z568,Z568⟩,Z1407,(R u107 Z2255 107),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z761,Z4028,Z761,Z761⟩,Z1595,Z2384,Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3614,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1060 6),Z1860,(R u114 Z2686 114)⟩,⟨⟨(R u65 Z405 65),Z3864,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u90 Z1297 90),Z2035,Z2847⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z3958,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,(R u29 Z1436 29),Z2278,Z3231⟩,⟨⟨(R u65 Z821 65),Z4065,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1631,(R u107 Z2420 107),Z3373⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3651,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1102 70),(R u6 Z1909 6),Z2728⟩,⟨⟨Z469,Z3886,Z469,Z469⟩,(R (R Z1344 u25 25) u59 59),Z2158,Z2902⟩,⟨⟨(R u70 Z677 70),Z3981,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1522,Z2329,(R Z3258 u123 123)⟩,⟨⟨(R u114 Z884 114),Z4100,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1693,Z2462,Z3424⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3739,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1146 71),Z1952,(R u114 Z2784 114)⟩,⟨⟨Z521,Z3914,Z521,Z521⟩,Z1375,Z2223,Z3095⟩,⟨⟨(R u71 Z723 71),Z4007,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u29 Z1550 29),Z2361,Z3302⟩,⟨⟨Z945,Z4122,Z945,Z945⟩,(R (R Z1772 u43 43) u51 51),Z2486,Z3479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1019 29),Z4166,(R u29 Z1019 29),(R u29 Z1019 29)⟩,Z1827,(R u115 (R u114 Z2674 114) 115)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3829,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1198,(R u71 Z2003 71),Z2821⟩,⟨⟨Z577,Z3942,Z577,Z577⟩,Z1411,(R u107 Z2259 107),Z3193⟩,⟨⟨Z781,Z4033,Z781,Z781⟩,(R Z1610 u64 64),Z2392,Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3618,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1074 6),Z1879,Z2690⟩,⟨⟨Z421,Z3874,Z421,Z421⟩,(R u90 Z1309 90),Z2059,Z2859⟩,⟨⟨(R u6 Z641 6),Z3964,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u29 (R Z1453 u25 25) 29) u61 61),(R (R Z2299 u41 41) u61 61),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u65 Z832 65),Z4072,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1637,(R u107 Z2427 107),Z3380⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3656,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u7 Z1113 7),(R u6 Z1920 6),(R Z2748 u113 113)⟩,⟨⟨Z480,Z3898,Z480,Z480⟩,(R (R Z1348 u25 25) u59 59),(R (R Z2167 u105 105) u122 122),Z2908⟩,⟨⟨(R u7 Z691 7),Z3989,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1531 u93 93),Z2333,(R Z3263 u123 123)⟩,⟨⟨Z899,Z4105,Z899,Z899⟩,(R u114 Z1722 114),Z2469,Z3433⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3758,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1153 71),(R u7 Z1967 7),Z2788⟩,⟨⟨Z534,Z3918,Z534,Z534⟩,Z1383,Z2237,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z730 71),Z4011,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1566,Z2366,Z3306⟩,⟨⟨(R Z974 u52 52),Z4137,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u115 Z1778 115),(R u114 Z2583 114),Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3578,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1034,Z1836,(R u115 Z2678 115)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3849,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1213,Z2013,(R u115 Z2838 115)⟩,⟨⟨(R u29 Z590 29),Z3946,(R u29 Z590 29),(R u29 Z590 29)⟩,(R u90 Z1415 90),Z2263,Z3200⟩,⟨⟨Z789,Z4039,Z789,Z789⟩,Z1614,(R u107 Z2409 107),Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3625,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1086 70),Z1889,Z2703⟩,⟨⟨Z451,Z3878,Z451,Z451⟩,(R (R u90 Z1319 90) u122 122),Z2063,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u70 Z661 70),Z3973,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u29 Z1484 29),Z2305,Z3240⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z4076,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,(R u1 Z1644 1),Z2444,Z3386⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3680,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1122 7),(R u70 Z1940 70),Z2753⟩,⟨⟨(R u107 Z504 107),Z3902,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1360,(R u107 Z2203 107),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z703 7),Z3993,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u29 Z1537 29),Z2341,Z3294⟩,⟨⟨Z926,Z4111,Z926,Z926⟩,Z1730,Z2475,Z3441⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3762,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1163,(R u7 Z1974 7),Z2793⟩,⟨⟨Z548,Z3924,Z548,Z548⟩,Z1393,Z2241,(R u121 Z3132 121)⟩,⟨⟨Z745,Z4015,Z745,Z745⟩,Z1578,Z2371,Z3310⟩,⟨⟨Z978,Z4143,Z978,Z978⟩,(R u115 (R u107 Z1786 107) 115),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3517,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z998,Z4159,Z998,Z998⟩,Z1817,(R u115 Z2630 115)⟩,⟨⟨(R u71 Z312 71),Z3806,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1176,(R u71 Z1991 71),Z2806⟩,⟨⟨Z553,Z3934,Z553,Z553⟩,(R u90 Z1404 90),(R u107 Z2252 107),(R u121 Z3148 121)⟩,⟨⟨Z755,Z4023,Z755,Z755⟩,(R Z1584 u93 93),Z2380,Z3315⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3595,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1055 u69 69) u93 93),Z1850,(R u115 Z2683 115)⟩,⟨⟨(R u65 Z396 65),Z3861,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1257 121),Z2023,(R u115 Z2844 115)⟩,⟨⟨Z610,Z3955,Z610,Z610⟩,Z1420,Z2269,(R Z3209 u122 122)⟩,⟨⟨(R u1 Z798 1),Z4046,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1623,Z2416,Z3341⟩⟩,⟨⟨⟨Z188,Z3642,Z188,Z188⟩,(R u70 Z1097 70),(R Z1901 u69 69),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z460,Z3883,Z460,Z460⟩,Z1330,(R Z2139 u41 41),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u70 Z673 70),Z3978,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u90 Z1518 90),(R Z2325 u105 105),Z3252⟩,⟨⟨(R u114 Z878 114),Z4097,(R u114 Z878 114),(R u114 Z878 114)⟩,(R u65 Z1673 65),(R Z2459 u64 64),Z3415⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3712,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1139 71),(R u70 Z1949 70),(R Z2776 u50 50)⟩,⟨⟨(R u107 Z513 107),Z3909,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1372 u123 123),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u58 (R (R Z2972 u26 26) u50 50) 58)⟩,⟨⟨(R u71 Z717 71),Z4000,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1544,Z2358,Z3299⟩,⟨⟨(R u115 Z937 115),Z4119,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1746,Z2483,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3543,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1003,Z4163,Z1003,Z1003⟩,(R Z1824 u52 52),(R (R u115 (R Z2644 u113 113) 115) u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3826,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1187,(R u71 Z1999 71),Z2814⟩,⟨⟨Z569,Z3938,Z569,Z569⟩,Z1408,(R u107 Z2256 107),Z3186⟩,⟨⟨Z763,Z4029,Z763,Z763⟩,Z1601,Z2385,Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3615,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1067 6),Z1866,(R u114 Z2687 114)⟩,⟨⟨(R u65 Z408 65),Z3866,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u90 Z1300 90),Z2043,(R u115 Z2849 115)⟩,⟨⟨(R (R Z630 u69 69) u93 93),Z3961,(R (R Z630 u69 69) u93 93),(R (R Z630 u69 69) u93 93)⟩,(R u29 Z1442 29),Z2285,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4066,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1634,(R u107 Z2421 107),Z3375⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3652,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1103 70),(R u6 Z1912 6),Z2729⟩,⟨⟨Z474,Z3895,Z474,Z474⟩,(R (R Z1345 u25 25) u59 59),Z2161,Z2903⟩,⟨⟨(R u70 Z679 70),Z3982,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1523,Z2330,(R Z3259 u123 123)⟩,⟨⟨(R u114 (R u90 Z886 90) 114),Z4101,(R u114 (R u90 Z886 90) 114),(R u114 (R u90 Z886 90) 114)⟩,Z1695,Z2464,Z3425⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3749,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1148 71),Z1958,(R u114 Z2785 114)⟩,⟨⟨Z527,Z3915,Z527,Z527⟩,Z1380,Z2234,Z3096⟩,⟨⟨(R u71 Z726 71),Z4008,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1552,Z2362,Z3303⟩,⟨⟨Z951,Z4132,Z951,Z951⟩,(R u107 Z1774 107),Z2487,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1022 29),Z4167,(R u29 Z1022 29),(R u29 Z1022 29)⟩,Z1828,(R u115 (R u114 Z2675 114) 115)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3830,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1204,(R u71 Z2004 71),(R u115 Z2833 115)⟩,⟨⟨Z578,Z3943,Z578,Z578⟩,(R u90 Z1412 90),Z2260,Z3194⟩,⟨⟨Z784,Z4035,Z784,Z784⟩,(R Z1611 u64 64),Z2396,Z3324⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3619,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1076 6),Z1880,Z2691⟩,⟨⟨(R Z446 u26 26),Z3875,(R Z446 u26 26),(R Z446 u26 26)⟩,(R u90 Z1312 90),Z2060,Z2863⟩,⟨⟨(R u6 Z647 6),Z3969,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u29 (R Z1454 u25 25) 29) u61 61),(R (R Z2301 u41 41) u61 61),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z835 65),Z4073,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1638,Z2432,Z3382⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3658,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1116 7),(R u6 Z1921 6),(R Z2749 u113 113)⟩,⟨⟨Z486,Z3899,Z486,Z486⟩,Z1353,(R (R Z2168 u105 105) u122 122),Z2909⟩,⟨⟨(R u7 Z694 7),Z3990,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1534,Z2335,Z3291⟩,⟨⟨Z900,Z4108,Z900,Z900⟩,Z1724,Z2470,Z3434⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3759,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1155 71),(R u7 Z1968 7),(R u114 Z2790 114)⟩,⟨⟨Z537,Z3921,Z537,Z537⟩,Z1384,Z2238,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z732 71),Z4012,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1567,Z2367,Z3307⟩,⟨⟨(R Z975 u52 52),Z4138,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u115 (R u107 Z1780 107) 115),(R u114 Z2586 114),Z3501⟩⟩⟩,⟨⟨⟨⟨Z35,Z3579,Z35,Z35⟩,Z1037,Z1837,(R u115 Z2679 115)⟩,⟨⟨Z368,Z3854,Z368,Z368⟩,Z1215,Z2016,(R u115 Z2839 115)⟩,⟨⟨(R u29 Z596 29),Z3949,(R u29 Z596 29),(R u29 Z596 29)⟩,(R u90 Z1416 90),Z2264,Z3204⟩,⟨⟨Z790,Z4040,Z790,Z790⟩,Z1617,Z2411,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3632,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1089 70),Z1890,Z2704⟩,⟨⟨(R u90 Z453 90),Z3879,(R u90 Z453 90),(R u90 Z453 90)⟩,(R (R u90 Z1320 90) u122 122),Z2117,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u70 Z664 70),Z3974,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u29 Z1485 29),Z2312,Z3241⟩,⟨⟨Z872,Z4090,Z872,Z872⟩,(R u1 Z1647 1),Z2453,Z3388⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3696,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1127 7),(R u70 Z1941 70),Z2755⟩,⟨⟨Z506,Z3903,Z506,Z506⟩,Z1362,(R u107 Z2205 107),(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123)⟩,⟨⟨(R u7 Z704 7),Z3994,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u29 Z1538 29),Z2342,Z3295⟩,⟨⟨(R u115 Z928 115),Z4112,(R u115 Z928 115),(R u115 Z928 115)⟩,(R u114 Z1731 114),Z2477,Z3443⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3763,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1168,(R u7 Z1976 7),Z2794⟩,⟨⟨Z549,Z3929,Z549,Z549⟩,Z1394,Z2242,(R u121 Z3136 121)⟩,⟨⟨Z746,Z4017,Z746,Z746⟩,Z1579,Z2372,Z3311⟩,⟨⟨Z979,Z4144,Z979,Z979⟩,(R u115 (R u107 Z1789 107) 115),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3522,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1000,Z4160,Z1000,Z1000⟩,(R Z1820 u52 52),(R u115 Z2639 115)⟩,⟨⟨(R u71 Z313 71),Z3816,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1178,(R u71 Z1993 71),Z2808⟩,⟨⟨Z554,Z3935,Z554,Z554⟩,(R u90 Z1405 90),(R u107 Z2253 107),(R Z3155 u93 93)⟩,⟨⟨Z758,Z4024,Z758,Z758⟩,(R Z1586 u93 93),Z2381,Z3316⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3603,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z1056 u69 69) u93 93),Z1851,(R u114 Z2684 114)⟩,⟨⟨(R u65 Z399 65),Z3862,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1258 121),Z2025,(R u115 Z2845 115)⟩,⟨⟨Z613,Z3956,Z613,Z613⟩,Z1421,Z2275,(R Z3210 u122 122)⟩,⟨⟨(R u1 Z804 1),Z4047,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1628,Z2418,Z3352⟩⟩,⟨⟨⟨Z189,Z3645,Z189,Z189⟩,(R u70 Z1099 70),(R Z1902 u69 69),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R u90 Z463 90),Z3884,(R u90 Z463 90),(R u90 Z463 90)⟩,Z1339,Z2154,Z2887⟩,⟨⟨(R u70 Z674 70),Z3979,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u90 Z1519 90),(R Z2327 u105 105),Z3253⟩,⟨⟨(R u114 (R u90 Z880 90) 114),Z4098,(R u114 (R u90 Z880 90) 114),(R u114 (R u90 Z880 90) 114)⟩,(R u65 Z1679 65),(R Z2460 u64 64),Z3417⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3733,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1142 71),(R u70 Z1950 70),(R Z2778 u50 50)⟩,⟨⟨(R u107 Z516 107),Z3910,(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1373 u123 123),(R (R u107 Z2221 107) u123 123),Z3052⟩,⟨⟨(R u71 Z720 71),Z4005,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u29 Z1547 29),Z2359,Z3300⟩,⟨⟨(R u115 Z939 115),Z4120,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1747,Z2484,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,Z4164,Z1004,Z1004⟩,(R Z1825 u52 52),(R (R u115 Z2645 115) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3827,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1191,(R u71 Z2000 71),Z2815⟩,⟨⟨Z574,Z3939,Z574,Z574⟩,Z1409,(R u107 Z2257 107),Z3187⟩,⟨⟨Z775,Z4030,Z775,Z775⟩,Z1604,Z2386,Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3616,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1069 6),Z1869,(R u114 Z2688 114)⟩,⟨⟨(R u65 Z411 65),Z3868,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u90 Z1303 90),Z2045,(R u115 Z2850 115)⟩,⟨⟨Z633,Z3962,Z633,Z633⟩,(R (R u29 (R Z1450 u25 25) 29) u61 61),Z2291,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z826 65),Z4068,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1635,Z2422,Z3376⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3653,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1105,(R u6 Z1915 6),Z2735⟩,⟨⟨Z475,Z3896,Z475,Z475⟩,(R (R Z1346 u25 25) u59 59),(R (R Z2164 u105 105) u122 122),Z2906⟩,⟨⟨Z686,Z3985,Z686,Z686⟩,(R u90 Z1525 90),Z2331,(R Z3260 u123 123)⟩,⟨⟨(R u114 (R u90 Z889 90) 114),Z4102,(R u114 (R u90 Z889 90) 114),(R u114 (R u90 Z889 90) 114)⟩,(R Z1718 u50 50),Z2465,Z3427⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3756,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1150 71),(R u7 Z1962 7),(R u114 Z2786 114)⟩,⟨⟨Z532,Z3916,Z532,Z532⟩,Z1381,Z2235,Z3097⟩,⟨⟨(R u71 Z727 71),Z4009,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1553,Z2363,Z3304⟩,⟨⟨Z968,Z4135,Z968,Z968⟩,(R u115 Z1775 115),(R u114 Z2579 114),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1027 u5 5),Z1829,(R u115 (R u114 Z2676 114) 115)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3831,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1210,Z2005,Z2834⟩,⟨⟨Z579,Z3944,Z579,Z579⟩,(R u90 Z1413 90),Z2261,Z3198⟩,⟨⟨Z786,Z4036,Z786,Z786⟩,(R Z1612 u64 64),Z2398,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3620,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1077 6),Z1881,Z2693⟩,⟨⟨Z448,Z3876,Z448,Z448⟩,(R (R u90 Z1317 90) u122 122),Z2061,Z2869⟩,⟨⟨(R u6 Z648 6),Z3971,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1481,(R (R Z2302 u41 41) u61 61),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z840 u113 113),Z4074,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1639,Z2435,Z3384⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3661,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1118 7),(R u6 Z1923 6),(R Z2751 u113 113)⟩,⟨⟨(R Z496 u43 43),Z3900,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1354,(R Z2169 u122 122),Z2910⟩,⟨⟨(R u7 Z695 7),Z3991,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u29 Z1535 29),Z2336,Z3292⟩,⟨⟨Z903,Z4109,Z903,Z903⟩,(R u114 Z1725 114),Z2471,Z3436⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3760,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1156 71),(R u7 Z1971 7),(R u114 Z2791 114)⟩,⟨⟨Z544,Z3922,Z544,Z544⟩,Z1385,Z2239,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z735,Z4013,Z735,Z735⟩,Z1569,Z2368,Z3308⟩,⟨⟨(R Z976 u52 52),Z4139,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u107 Z1783 107),(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3589,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1043,Z1839,(R u115 Z2680 115)⟩,⟨⟨(R u1 Z370 1),Z3858,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 (R u90 Z1246 90) 121),Z2017,Z2840⟩,⟨⟨(R u29 Z599 29),Z3950,(R u29 Z599 29),(R u29 Z599 29)⟩,(R u90 Z1417 90),Z2265,(R Z3205 u122 122)⟩,⟨⟨Z791,Z4043,Z791,Z791⟩,Z1619,(R u107 Z2413 107),Z3335⟩⟩,⟨⟨⟨Z161,Z3633,Z161,Z161⟩,(R u70 Z1091 70),Z1892,Z2710⟩,⟨⟨Z454,Z3880,Z454,Z454⟩,(R (R u90 Z1321 90) u122 122),(R u58 Z2134 58),(R Z2882 u52 52)⟩,⟨⟨(R u70 Z667 70),Z3975,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u29 Z1491 29),Z2318,Z3245⟩,⟨⟨(R u90 Z873 90),Z4091,(R u90 Z873 90),(R u90 Z873 90)⟩,(R u1 Z1653 1),(R Z2456 u64 64),Z3390⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3707,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1129 7),(R u70 Z1944 70),Z2756⟩,⟨⟨(R u107 Z507 107),Z3904,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1365,(R u107 Z2214 107),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u7 Z706 7),Z3997,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1540,Z2354,Z3296⟩,⟨⟨Z929,Z4114,Z929,Z929⟩,(R u114 Z1733 114),Z2478,Z3446⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3764,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1170,(R u7 Z1977 7),(R u114 Z2796 114)⟩,⟨⟨Z550,Z3931,Z550,Z550⟩,Z1395,Z2243,(R u121 Z3137 121)⟩,⟨⟨Z749,Z4019,Z749,Z749⟩,(R Z1581 u93 93),Z2374,Z3312⟩,⟨⟨Z986,Z4145,Z986,Z986⟩,Z1799,(R (R u114 Z2593 114) u122 122),Z3512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477037 ok2477037)
