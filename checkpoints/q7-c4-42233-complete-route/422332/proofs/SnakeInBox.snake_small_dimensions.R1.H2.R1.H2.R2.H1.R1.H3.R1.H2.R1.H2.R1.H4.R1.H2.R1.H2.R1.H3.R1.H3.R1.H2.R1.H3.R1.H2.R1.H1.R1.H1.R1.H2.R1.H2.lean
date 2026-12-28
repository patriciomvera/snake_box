import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 14295916691) (lf 2081002) (lf 9518817198302440767492)) (node (lf 6789122479188201341064) (lf 195720318328900) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15906349229) (lf 140754468831452) (lf 15906349229) (lf 15906349229)) (node (lf 106115691372719) (lf 3383707) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 1122439) (lf 14899888326) (lf 1122439) (lf 1122439)) (node (lf 10805829787) (lf 16712081641) (lf 10805829787) (lf 10805829787)) (node (lf 12148170899) (lf 17249018097) (lf 12148170899) (lf 12148170899)) (node (lf 55530505183301) (lf 2064517) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 1695903) (lf 16980353243) (lf 1695903) (lf 1695903)) (node (lf 55528894275619) (lf 62129722662957) (lf 55528894275619) (lf 55528894275619)) (node (lf 828762948696850582) (lf 3244331) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1695943) (lf 2080903) (lf 1695943) (lf 1695943))) (node (node (lf 117110136283283) (lf 17114587355) (lf 117110136283283) (lf 117110136283283)) (node (lf 26940786663461) (lf 16040943791) (lf 26940786663461) (lf 26940786663461)) (node (lf 7084382990303170461848) (lf 3318163) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 14832738501) (lf 16913006656) (lf 14832738501) (lf 14832738501)))) (node (node (node (lf 1204359) (lf 14698569923) (lf 2081020) (lf 1204359)) (node (lf 1270031589472165906) (lf 130307497681093) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12819243183) (lf 140754603065566) (lf 12819243183) (lf 12819243183)) (node (lf 140200551833759) (lf 11275378728) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 40134926082057) (lf 122059885166742) (lf 40134926082057) (lf 40134926082057)) (node (lf 14966579355) (lf 16712016041) (lf 14966579355) (lf 14966579355)) (node (lf 169328817643540) (lf 3482023) (lf 169328817643540) (lf 169328817643540)) (node (lf 117111747322053) (lf 12080701492) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 1319057) (lf 16980353237) (lf 1319057) (lf 1319057)) (node (lf 99517413531813) (lf 139104127639757) (lf 99517413531813) (lf 99517413531813)) (node (lf 136901614297269) (lf 3473717) (lf 136901614297269) (lf 136901614297269)) (node (lf 1044945627757707400) (lf 2080785) (lf 1044945627757707400) (lf 1044945627757707400))) (node (node (lf 10256524826167014998022) (lf 14966988961) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8560118009301034107016) (lf 1657386792661942320) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1548349) (lf 3539301) (lf 1548349) (lf 1548349)) (node (lf 16040730831) (lf 17047289928) (lf 16040730831) (lf 16040730831)))) (node (node (node (lf 1597587) (lf 12544200349672429617172) (lf 1597587) (lf 1597587)) (node (lf 10537361557) (lf 1062975421309026468) (lf 10537361557) (lf 10537361557)) (node (lf 16040452263) (lf 141304359002353) (lf 16040452263) (lf 16040452263)) (node (lf 1581121) (lf 13422862408) (lf 1581121) (lf 1581121))) (node (node (lf 1417349) (lf 122610379350219) (lf 1417349) (lf 1417349)) (node (lf 1318945) (lf 9150666052578913616040) (lf 1318945) (lf 1318945)) (node (lf 846777897163571348) (lf 3260685) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 8412634141899923931268) (lf 14228185172) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 1812111379) (lf 139103053717661) (lf 1812111379) (lf 1812111379)) (node (lf 11342766243) (lf 139104127590605) (lf 11342766243) (lf 11342766243)) (node (lf 101717107875993) (lf 3522871) (lf 101717107875993) (lf 101717107875993)) (node (lf 129207314768067) (lf 14631108648) (lf 129207314768067) (lf 129207314768067))) (node (node (lf 12282175639) (lf 140752254009504) (lf 12282175639) (lf 12282175639)) (node (lf 95669055742114) (lf 25233924184) (lf 95669055742114) (lf 95669055742114)) (node (lf 139101174472861) (lf 3252619) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040714439) (lf 15302606948) (lf 16040714439) (lf 16040714439)))) (node (node (node (lf 1220741) (lf 120960574963860) (lf 1220741) (lf 1220741)) (node (lf 14832607389) (lf 130857051930790) (lf 14832607389) (lf 14832607389)) (node (lf 91882494582086001678942224) (lf 17249067201) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13624713411) (lf 15301910628) (lf 13624713411) (lf 13624713411))) (node (node (lf 1302663) (lf 990912328639266970) (lf 1302663) (lf 1302663)) (node (lf 11476967587) (lf 1062978719843958954) (lf 11476967587) (lf 11476967587)) (node (lf 170428463505446) (lf 3244315) (lf 170428463505446) (lf 170428463505446)) (node (lf 13893181639) (lf 16107233392) (lf 13893181639) (lf 13893181639))) (node (node (lf 12013756563) (lf 2089183) (lf 12013756563) (lf 12013756563)) (node (lf 11745419427) (lf 17114734831) (lf 11745419427) (lf 11745419427)) (node (lf 136901614280873) (lf 3547567) (lf 136901614280873) (lf 136901614280873)) (node (lf 14832738507) (lf 14631223350) (lf 14832738507) (lf 14832738507))) (node (node (lf 1253401) (lf 1859779) (lf 1253401) (lf 1253401)) (node (lf 11611234469) (lf 25233924184) (lf 11611234469) (lf 11611234469)) (node (lf 1135012671898615964) (lf 3473785) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 8855378520966094717072) (lf 2064602) (lf 8855378520966094717072) (lf 8855378520966094717072))))) (node (node (node (node (lf 1204357) (lf 1794259) (lf 17047617648) (lf 1204357)) (node (lf 720660063086346376) (lf 195719848296484) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3288719399) (lf 140754468831420) (lf 3288719399) (lf 3288719399)) (node (lf 140200686117039) (lf 1106053) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 1237127) (lf 14899888278) (lf 1237127) (lf 1237127)) (node (lf 12819112095) (lf 16175145161) (lf 12819112095) (lf 12819112095)) (node (lf 12282388643) (lf 17249018049) (lf 12282388643) (lf 12282388643)) (node (lf 55531042054213) (lf 2080901) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 1695919) (lf 139103053766869) (lf 1695919) (lf 1695919)) (node (lf 55528894308389) (lf 139104127639781) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115288719541) (lf 3309867) (lf 106115288719541) (lf 106115288719541)) (node (lf 128106595147973) (lf 1785873) (lf 128106595147973) (lf 128106595147973))) (node (node (lf 117110136316053) (lf 140202699612367) (lf 117110136316053) (lf 117110136316053)) (node (lf 1333091880732491784) (lf 17114718415) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 9150449853405433495704) (lf 3391845) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 15906480325) (lf 17047224384) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 1335431) (lf 14698569875) (lf 1335431) (lf 1335431)) (node (lf 86871888846994) (lf 130307766132933) (lf 86871888846994) (lf 86871888846994)) (node (lf 12819226795) (lf 140754603065534) (lf 12819226795) (lf 12819226795)) (node (lf 864796144030826654) (lf 12080685108) (lf 864796144030826654) (lf 864796144030826654))) (node (node (lf 110512261243017) (lf 66526426865737) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819095703) (lf 15638012073) (lf 12819095703) (lf 12819095703)) (node (lf 169328347742228) (lf 3514795) (lf 169328347742228) (lf 169328347742228)) (node (lf 125908377215173) (lf 12214919222) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 1450129) (lf 16980353229) (lf 1450129) (lf 1450129)) (node (lf 125906229502117) (lf 139104127639725) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115288719529) (lf 3522869) (lf 106115288719529) (lf 106115288719529)) (node (lf 120410416455883) (lf 2080913) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 10268893331) (lf 122060556337312) (lf 10268893331) (lf 10268893331)) (node (lf 1342097980676988962) (lf 1859795) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 4362575925) (lf 3285391) (lf 4362575925) (lf 4362575925)) (node (lf 13893198023) (lf 14631469140) (lf 13893198023) (lf 13893198023)))) (node (node (node (lf 1597603) (lf 121510330785941) (lf 1597603) (lf 1597603)) (node (lf 12684861595) (lf 130857454813382) (lf 12684861595) (lf 12684861595)) (node (lf 16040583343) (lf 17249067261) (lf 16040583343) (lf 16040583343)) (node (lf 1441187619047702576) (lf 14228168788) (lf 1441187619047702576) (lf 1441187619047702576))) (node (node (lf 1679517) (lf 999920078253867210) (lf 1679517) (lf 1679517)) (node (lf 10805829785) (lf 1071986469458690250) (lf 10805829785) (lf 10805829785)) (node (lf 828761849185206420) (lf 3293453) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8412670170696942895236) (lf 1785863) (lf 8412670170696942895236) (lf 8412670170696942895236))) (node (node (lf 10134659219) (lf 1827035) (lf 10134659219) (lf 10134659219)) (node (lf 100617059377319) (lf 139104127590573) (lf 100617059377319) (lf 100617059377319)) (node (lf 136901614297257) (lf 3391803) (lf 136901614297257) (lf 136901614297257)) (node (lf 981897982156300482) (lf 17047027752) (lf 981897982156300482) (lf 981897982156300482))) (node (node (lf 12282159251) (lf 15772459235) (lf 12282159251) (lf 12282159251)) (node (lf 128654538801323) (lf 3080313) (lf 128654538801323) (lf 128654538801323)) (node (lf 139100905971885) (lf 3375481) (lf 139100905971885) (lf 139100905971885)) (node (lf 16040845519) (lf 1917146) (lf 16040845519) (lf 16040845519)))) (node (node (node (lf 1351813) (lf 117112082825364) (lf 1351813) (lf 1351813)) (node (lf 2214846491) (lf 16712016101) (lf 2214846491) (lf 2214846491)) (node (lf 8855301943827497320592) (lf 17249050873) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15235326147) (lf 1917061) (lf 15235326147) (lf 15235326147))) (node (node (lf 1433735) (lf 999919527894007962) (lf 1433735) (lf 1433735)) (node (lf 15235063971) (lf 1071985919098699946) (lf 15235063971) (lf 15235063971)) (node (lf 170428463505430) (lf 3277083) (lf 170428463505430) (lf 170428463505430)) (node (lf 1646791) (lf 16644104312) (lf 1646791) (lf 1646791))) (node (node (lf 1220629) (lf 1826975) (lf 1220629) (lf 1220629)) (node (lf 12282290339) (lf 140203907735759) (lf 12282290339) (lf 12282290339)) (node (lf 136901614280857) (lf 3391829) (lf 136901614280857) (lf 136901614280857)) (node (lf 15906480331) (lf 16912924726) (lf 15906480331) (lf 15906480331))) (node (node (lf 18143619768341) (lf 1859747) (lf 18143619768341) (lf 18143619768341)) (node (lf 12684992683) (lf 141303956185273) (lf 12684992683) (lf 12684992683)) (node (lf 1564735) (lf 3539321) (lf 1564735) (lf 1564735)) (node (lf 1745107) (lf 2080986) (lf 1745107) (lf 1745107))))) (node (node (node (node (lf 1335429) (lf 1728707) (lf 16913465464) (lf 1335429)) (node (lf 828750302635278472) (lf 1603340847750348836) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228243495) (lf 140754468700348) (lf 4228243495) (lf 4228243495)) (node (lf 140200686117023) (lf 1187973) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 1368199) (lf 14094483606) (lf 1368199) (lf 1368199)) (node (lf 10671579287) (lf 16175145129) (lf 10671579287) (lf 10671579287)) (node (lf 1482805) (lf 3227907) (lf 1482805) (lf 1482805)) (node (lf 117111478853827) (lf 10201653272) (lf 117111478853827) (lf 117111478853827))) (node (node (lf 927837191354318982) (lf 139103053766861) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 99517413499043) (lf 130307900350669) (lf 99517413499043) (lf 99517413499043)) (node (lf 101717107974313) (lf 3260721) (lf 101717107974313) (lf 101717107974313)) (node (lf 936859236700815496) (lf 1786001) (lf 936859236700815496) (lf 936859236700815496))) (node (node (lf 117110136348821) (lf 17114587343) (lf 117110136348821) (lf 117110136348821)) (node (lf 6789194545579406164104) (lf 17114718383) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9150449853405299277976) (lf 3457381) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15906611405) (lf 14631370824) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 1597575) (lf 1531274456747122756) (lf 1597575) (lf 1597575)) (node (lf 2214830101) (lf 128108474179749) (lf 2214830101) (lf 2214830101)) (node (lf 16040452267) (lf 140754602934462) (lf 16040452267) (lf 16040452267)) (node (lf 1144019871287591070) (lf 12214902838) (lf 1144019871287591070) (lf 1144019871287591070))) (node (node (lf 9887797121271134814212) (lf 48933972287513) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 14966579351) (lf 136904835899593) (lf 14966579351) (lf 14966579351)) (node (lf 103916265447603) (lf 3547567) (lf 103916265447603) (lf 103916265447603)) (node (lf 125908377247941) (lf 12886007872) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 1712273) (lf 16980353181) (lf 1712273) (lf 1712273)) (node (lf 6641602578041397330052) (lf 139104396091597) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115288719513) (lf 3359031) (lf 106115288719513) (lf 106115288719513)) (node (lf 120410416439491) (lf 14630977560) (lf 120410416439491) (lf 120410416439491))) (node (node (lf 100615985504407) (lf 140752388325536) (lf 100615985504407) (lf 100615985504407)) (node (lf 96218878664867) (lf 1728691) (lf 96218878664867) (lf 96218878664867)) (node (lf 35738221977645) (lf 3457393) (lf 35738221977645) (lf 35738221977645)) (node (lf 14966972619) (lf 16913170516) (lf 14966972619) (lf 14966972619)))) (node (node (node (lf 873787397950718084) (lf 120960574963908) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 14832345243) (lf 130857454813350) (lf 14832345243) (lf 14832345243)) (node (lf 62126769446959) (lf 141304359002305) (lf 62126769446959) (lf 62126769446959)) (node (lf 1441187619047702560) (lf 1785861) (lf 1441187619047702560) (lf 1441187619047702560))) (node (node (lf 1679533) (lf 999920078253867162) (lf 1679533) (lf 1679533)) (node (lf 12953329817) (lf 1071986469458690218) (lf 12953329817) (lf 12953329817)) (node (lf 846776247694688404) (lf 3277079) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8412670172895966150788) (lf 1785991) (lf 8412670172895966150788) (lf 8412670172895966150788))) (node (node (lf 10403094675) (lf 17114587355) (lf 10403094675) (lf 10403094675)) (node (lf 12282306727) (lf 8855504637150434525356) (lf 12282306727) (lf 12282306727)) (node (lf 136901614297241) (lf 3440961) (lf 136901614297241) (lf 136901614297241)) (node (lf 1053955576194228418) (lf 14631206964) (lf 1053955576194228418) (lf 1053955576194228418))) (node (node (lf 12282224791) (lf 15369789603) (lf 12282224791) (lf 12282224791)) (node (lf 3020251173) (lf 25233924184) (lf 3020251173) (lf 3020251173)) (node (lf 139100905971869) (lf 3408249) (lf 139100905971869) (lf 139100905971869)) (node (lf 1712209) (lf 16107913328) (lf 1712209) (lf 1712209)))) (node (node (node (lf 1613957) (lf 990909030104334484) (lf 1613957) (lf 1613957)) (node (lf 2214846487) (lf 15638241481) (lf 2214846487) (lf 2214846487)) (node (lf 12282405043) (lf 17249050865) (lf 12282405043) (lf 12282405043)) (node (lf 13624729795) (lf 16107217008) (lf 13624729795) (lf 13624729795))) (node (node (lf 1695879) (lf 1810525) (lf 1695879) (lf 1695879)) (node (lf 8338730055520019054755) (lf 1941613) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 855785096552530086) (lf 3457321) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 13893165251) (lf 2064519) (lf 13893165251) (lf 13893165251))) (node (node (lf 29138736029715) (lf 17114587343) (lf 29138736029715) (lf 29138736029715)) (node (lf 12282355879) (lf 17114718443) (lf 12282355879) (lf 12282355879)) (node (lf 136902151184537) (lf 3490133) (lf 136902151184537) (lf 136902151184537)) (node (lf 14027432133) (lf 17047142454) (lf 14027432133) (lf 14027432133))) (node (node (lf 101715631349911) (lf 15772442819) (lf 101715631349911) (lf 101715631349911)) (node (lf 15906218155) (lf 17181909224) (lf 15906218155) (lf 15906218155)) (node (lf 4362592311) (lf 3187075) (lf 4362592311) (lf 4362592311)) (node (lf 14698586323) (lf 17047519332) (lf 14698586323) (lf 14698586323))))) (node (node (node (node (lf 1597573) (lf 1728659) (lf 17047683192) (lf 1597573)) (node (lf 828750302635262088) (lf 128108474425541) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11879702695) (lf 139104060407996) (lf 11879702695) (lf 11879702695)) (node (lf 140200551833775) (lf 10201636888) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 1630343) (lf 14899789974) (lf 1630343) (lf 1630343)) (node (lf 12819095707) (lf 16712016073) (lf 12819095707) (lf 12819095707)) (node (lf 169328817643556) (lf 3416479) (lf 169328817643556) (lf 169328817643556)) (node (lf 125908377182403) (lf 11275395112) (lf 125908377182403) (lf 125908377182403))) (node (node (lf 401425) (lf 139103053766813) (lf 401425) (lf 401425)) (node (lf 125906229436579) (lf 130307900350637) (lf 125906229436579) (lf 125906229436579)) (node (lf 101717107974297) (lf 3391797) (lf 101717107974297) (lf 101717107974297)) (node (lf 8560226109437932765320) (lf 2064529) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 1237015) (lf 17114587295) (lf 1237015) (lf 1237015)) (node (lf 8560118005452542083208) (lf 1974385) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1414164371881672730) (lf 3506533) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 14027448519) (lf 16913072200) (lf 14027448519) (lf 14027448519)))) (node (node (node (lf 1335443) (lf 1531272257522401300) (lf 1335443) (lf 1335443)) (node (lf 10805813403) (lf 1062977070778040484) (lf 10805813403) (lf 10805813403)) (node (lf 12819226791) (lf 140203706269886) (lf 12819226791) (lf 12819226791)) (node (lf 1144019320927797406) (lf 12885991488) (lf 1144019320927797406) (lf 1144019320927797406))) (node (node (lf 1286277) (lf 66526426865689) (lf 1286277) (lf 1286277)) (node (lf 14966841503) (lf 128108474212521) (lf 14966841503) (lf 14966841503)) (node (lf 103915996995733) (lf 3178765) (lf 103915996995733) (lf 103915996995733)) (node (lf 7822338331541218279556) (lf 13422878792) (lf 7822338331541218279556) (lf 7822338331541218279556))) (node (node (lf 1543675923) (lf 139103053717709) (lf 1543675923) (lf 1543675923)) (node (lf 1368103) (lf 139104396091565) (lf 1368103) (lf 1368103)) (node (lf 136902151184567) (lf 3424567) (lf 136902151184567) (lf 136902151184567)) (node (lf 129207314800843) (lf 17046896664) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 10671562903) (lf 140752388227232) (lf 10671562903) (lf 10671562903)) (node (lf 129204361732267) (lf 15168323762) (lf 129204361732267) (lf 129204361732267)) (node (lf 139101174472877) (lf 3482023) (lf 139101174472877) (lf 139101174472877)) (node (lf 16040714443) (lf 17047388244) (lf 16040714443) (lf 16040714443)))) (node (node (node (lf 1122437) (lf 990909030104334484) (lf 1122437) (lf 1122437)) (node (lf 12684861589) (lf 127558517047462) (lf 12684861589) (lf 12684861589)) (node (lf 62126769446953) (lf 17249067257) (lf 62126769446953) (lf 62126769446953)) (node (lf 13356277955) (lf 1785989) (lf 13356277955) (lf 13356277955))) (node (node (lf 918828892453732484) (lf 999920078253801626) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 2885984291) (lf 1071986469458493610) (lf 2885984291) (lf 2885984291)) (node (lf 846777897163456660) (lf 3162395) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 13893181639) (lf 1917063) (lf 13893181639) (lf 13893181639))) (node (node (lf 10403111059) (lf 1827023) (lf 10403111059) (lf 10403111059)) (node (lf 100617059360931) (lf 1957999) (lf 100617059360931) (lf 100617059360931)) (node (lf 136902151184565) (lf 3522881) (lf 136902151184565) (lf 136902151184565)) (node (lf 13758980293) (lf 17047126068) (lf 13758980293) (lf 13758980293))) (node (node (lf 6715326495144419672198) (lf 1925347) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3288703013) (lf 25233924184) (lf 3288703013) (lf 3288703013)) (node (lf 864795044384964764) (lf 3449251) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 132505178595529) (lf 16644784248) (lf 132505178595529) (lf 132505178595529)))) (node (node (node (lf 188423) (lf 14966907031) (lf 188423) (lf 188423)) (node (lf 4228128799) (lf 15638241449) (lf 4228128799) (lf 4228128799)) (node (lf 12148170915) (lf 17249050817) (lf 12148170915) (lf 12148170915)) (node (lf 55530505150531) (lf 16644087928) (lf 55530505150531) (lf 55530505150531))) (node (node (lf 1433759) (lf 14832853205) (lf 1433759) (lf 1433759)) (node (lf 1351717) (lf 62129722662989) (lf 1351717) (lf 1351717)) (node (lf 855785096552530070) (lf 3162411) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1630403) (lf 2080775) (lf 1630403) (lf 1630403))) (node (node (lf 46732801155093) (lf 14967070927) (lf 46732801155093) (lf 46732801155093)) (node (lf 1384489) (lf 16040943823) (lf 1384489) (lf 1384489)) (node (lf 136901614182553) (lf 3539285) (lf 136901614182553) (lf 136901614182553)) (node (lf 14832771277) (lf 14631305280) (lf 14832771277) (lf 14832771277))) (node (node (lf 101715631349909) (lf 15772442787) (lf 101715631349909) (lf 101715631349909)) (node (lf 12684992677) (lf 17181909176) (lf 12684992677) (lf 12684992677)) (node (lf 35738356211743) (lf 3416479) (lf 35738356211743) (lf 35738356211743)) (node (lf 14295916739) (lf 2064618) (lf 14295916739) (lf 14295916739))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (ReplayFast.packedGroup 6 0x2cc03e806f03d209ba059c3850032005c0418227016606ba040c11301d60e1c0408106858f05f421c416183f6085a075c003000a001c096838f02c20dfc0bb839302d603aa0f4c1e9008905860018005000e0e0c03c812d024a0c6c17f82fd0552058215ec1fd043906e60dc81c6825b04b41d14211874205de0fd8444825b09640968319061104b60968267030a0c64186412d85ca041e1718044810b001c0028003020e0dfc0968397023a0d4c19182c707260af4195830502d208440018007000a04b41cb8323023a00c401782bd06560c14042817686570c8c18983a2857b0c8c003800500060af217dc313061104b6195812d06e60d3417d813b00ce0bb411142fb87460c8c195817b05f60c32195c25907450c8e003800500060e0a042c01701090bee18a817d071d0a1612c8308842303ac1a2415785460daa09bc2f906fd04b600380050006041c179837e8103006400b80b301560202083c1070716001c0028003025a0e6c1918156825b041c1c5812d026e00c40178191083a05e2096c21105f6041c1c58007000a000c09684590705084617e83170745041e003800500060e0c18d821081d300c400b801b01ce03a4083804a8423084417e428381860a0a108c3bd054e0e441638393050a0eec116805f0346000c00280070706084422b8282850b0aa4142421186ce0da4195834b02520f04108415f82be0bfa142c2a707220b1c1c98003000a001c1c1833f01860a141b4834b024e05a422cc305057b0904198428583460494018802f050a0af40bb830288af030c1548388839306ec0e440fd822e03f20f6c1ed04710b1e1768444858b0b1c1628036882b05cc0ba8036864f0c0c180817302ea1052174c11705d10c8612481a905590bde005800d004503d6193812881d708bc02f82f7064204a205bc0b701ea03aa0aec32302b9115602d81708847070c0cb81b082e307f411f8218816b05c412680b485a30b44211445384e60b0c00d801d052105be1248442816b05c41db816f088d021605a808488a306640eb81b0855b07ec10a428f851e0a44156811a876305ac1d840a9815208ca05cc29101720ae2218c12304fe0bba054c0a90471037606e8298882707f410c43c1847a0f02122c30506060b4c12243c584e60a3a1e0c16906090ef614d8398877705741c343b9801a0024012428581860a121dbc2cb06050ed616183b504a20c021dac2d304e60c0c07f80fb05220ad415c81a703de10c21d8c11703250ebe1e2800d0012002c198415d82ba0bfa0b8c301060a05c416543a582d60e92077c0ef056d0eb60d6829081b3036414c40f9808607b415d80f901e10eae013802304490ea600d801902650e9e019808a826f006c00c8136819b009c0128298817302e406643a58186049a07ec17d032503e615980fd0575033607c80cc802b0e7400a43a187260eaa1cdc38f07510e5e1c683a687070e841d2437f873e0dfa1bec3a306f90dc61cd837086d70e441b5435387160d4a1a2c38706890cfe1c4833e86630e5c1984045870a0112010c017004101161c18044801b0034022400b80160112004c009008900561dc801487570ec400a43a9875a00521d3c3ab00290e961de801486ff0eec00a437d878200521b8c3b700290dae1d7801486a70ea400a4345874a005219fc3a700290cc61da8014807700ec00a403980720052013c0270029009601280148043008400a403d807a0052011c023002900b61b5802c864b0dac1a2400186e2000208cc37d067d01a61bf8352805b0cc40164001864a000200fc01f00d1011e0238118868f00741a34247803a091a0d9c01d036507e602681f8835f009c2094077804601da08dc01d035d012e025811a836b00740da41b1803a06c2066c01b01990d660eb8358886b007421a444f839e08ca226c1cf04ee0b7c159444b84ee0a62043c203044100ae015808686c309641864333805a0d84199444981aa04f2128c251049e00da223c24b049a00da214c0250851099613282da888b006400e821a888707ec10c4359833207521a8c35906a10f1e1e382410789110616e8308887b0c4421e442f837e08821b7c05704450db61b7836c85e30c6c17e420d84560bc4217820c887f07ec110443d85b20c221bbc1fb08150d3e1bb834e86cb030c093836505050216038814d01090d5e06d829885ab0b54183432d865a0d5a21dc17d027510e60b58194886f05ac093413982fa04e2197c32f005910d60cc81d7036910ce0fe8234886310440e9434783c206ba123c1e1036909161238244864f0c9c1a3442f86b60dd2193c32706ea0bca0adc15b05fd10b613b8292884b080c21240e3822e038a215c2e3061110a60878044884f0dfc1a3442584a6088a1b1c37f06c50cf60dd8226866f0df419b432986520cf2211c2d3006d055e0ab82fe8843096c111441f84b2088a1aec1fd047e08d21a5c32d06950cae195835c883b0c6c17f435b86fe0d6a1b2c365069106ae0d582490429106e1308228883306ec207441785860c0a207c1fb04490c86207834685430a8419082fc882b078401b428383460a0a208c1d90821104e0f88113008910460ed830085b70b6c1888308881f0dfc1ba436586520d921c0c27705dd09161228036869b0e041a642cb85960b2401b440d839e098c119440b83760882068c0d1052d) (q (ReplayFast.packedGroup 6 0x824105803a8027070c0cb81b2801f021409180d90016042c089801304ea0ad400740d9815e029c2194013802609fc0e2400f83fa003c06d81828027044c00981c301b1004e0428359007e004c00781b10066022c0dc4123810a048c14e81b6838b044c08582b4836f021409181c3086a06bc0db41b9840608e20dbc00b02260362091c0130366046c13a828d0066075c09181af815e029c11b4123801e002c075808b021608e417680bc81b70864048c0910115021606d8041001e021404580910825036e00981af01b6072c14e811a81b706bc0218041036e036c0c740f38386088206dc123051a09d40218013089a0a7406d811b017a00d407941b784c6080c11941af808210d40078013036a00cc045825f046d039610480e482af096c12b800b02ad06460b982cf0605060e0fe808506b208e204bc40702d20bcc1ba842708aa04a2025c24303fa012c18082c300de024c04b808504720d6410e417985ba0c3a069c1fb01a505de12c843c829b0c341848189029a04fc113416d84ba0bea0acc1bf004d053603a814c82af0024006837c82ab01cc103822882a70b8416f8070829f06fc0e08009004d053617182e500e1052e189836082930c1418082cd00f1051e124800682870bb40628173026903360a1817302ea03320a1c2ed026a050c109814580de0c1a0a1c2ed00ca04d2066c2eb003601bc1d640498092033205ac049016900160248004800701240014079809201e2037c04900dd01b6024806c80bf012402f404b8092012a01ec0490079002e024800a80130124004400d80920032017c049005d0076024801c827f01240d7401b8092006a00cc049003104f6136826f03be07e209bc1ef0267080c11d80e7046604b604a810480a7014c03b40f185720acc08680f082570acc15b827f021603c2093c049016a0c02092c1eb033a074a082c0a50209045e0db8220822307640ea4109847608cc04a808a820b015c045410380920c34081830880e301240048070820702ac0d740458222012402240f983e603e206cc27b01b1035614480d4802b0124004800d00160052075c04908510116005804481d3018c09a40e78406106a071c19705310136160832e80930f2c0268049078e096413540298052038a072c1d10465037e0cd81b481ab066c00b40d380c60862066c1e50132006a05ac01902ea0c12059c31505ca060c185408583fa07b4219400380060c9a03cc003082901c600182f680df000c168406d80060b1202fc003076d012e0018244808b000c1dc403d80060ed201dc003007500e600180388047000c0114037800600f2012c003004900c600183aa804f000c013402f8006094200ec003088d006e00180368033000c165401783c606c200ac003019900160018004800f0c4c1804005863e02d2001c01500de007400c8017000e0014001805f00360dfc115822f06d60e1c03880830376089c13481c48037042402f801500de001c002800302aa0d14116806c802b000c003800502060e640378031002a0e1c0a3835302a20cfc061814d071e05541bf82f906ea109c21b401580de00c400380050006012c1c58149028605141bf838f067e0be41bd832d00f201141d1801b0626005408b819306e205ec16e830a803701e4025838b010a006400d8135006201bc0a182d9005e0c441854079806201bc025838b028602ca02fc003000e0014108404b8006001c002821102060e64018806f000e0014001805f00960e6c0a7814b06fe0cfc06182f906ea109c095404b82060e64025807906be0d2c1d2407980be083c081839900960644018812500f2037c0b28007000a000c0d1806d86d60a9c00e80170391012e1c4806d00960dd2036c007000a000c037803102a604da025c38900be040c1cc801d002e001c00280030096068c1b582ab0391012e1ad820e808b05ac0754031825a021400c801b00620e4402580d480630e3c0038005000604241bf8031008a0054074833f05f20de41b681bb003a005c00380050006071c0fa82e905ae10b41b84045871e0014001800701ca0d4c0b5810906fe040c1cc8177072601bc042804b06d601b407382f9027e04f41ba8427074a04a41c4805f01a601141c340e787460414037406d8062007400b81f70371012e0188007000a000c084837f02ee0e4c037801700360be41ba83630096039c1c44031810a006400d803101a9011603680448063001c002800302120dfc17c837506c605dc1c98031073a049c1528388824f001c002800302ae012e0818283073100c60038005000604241bf82f906ea109c0818399071e00c41d2833e80630b9c03780850062005c00d804a8213001c0028003083a0e0a083c3110619039604283a881ab04cc1c5404b81aa112407281090095039e06a80e6820b061c0c480448207001c002800306e2114c1c1402f80de00c40178187031205e4132804481ef0414081819281d70e2c0428019003605a409a40b3810a00c40178019003605e409a406f825a0e3c1c6817d00de0e2c096838f010a006400380050006006c075834f06a20d541bd82f301660e7a075c38d0276019c00380050006109419840b3826604d40ac8169067e064c08b82a1073902060b6812701ee064a037c003000e00141c1806f074501f611582f480df03ac1c3825906260c2418681130102) (ReplayFast.packedGroup 6 0x86a018c30b015e0c2200ac127009a012400a401d8062010a007c11f024200da003c00f02e605d40378006801f0c4c02f4007803a001a001c2c3024e105c0018099001d017e181830505a6007201cc25d0071010e13982c3082e0c0404c801b01fe010c147403185920c0420881e1006100ee1038205006d00e6133800a806f00e401b803b001501560c4800a809b0c14126805e809700bc1098142806709640194031858609cc05c401980320c1a005c00b04060eba005c00b00610116032816e8087012404c827d052207840cc801b01f60ae201fc3c300120f22008c1fb044a08840568010804f02b4029402385520bf2008c05300ee0864008824f0361008615f804c802b0c6c1818301049601e2009c41f02060882007c27300da0a4406580c701e2076400d400d813e027409d40098126002412a8441001a0c4c202400d84aa00242208009001a073c12a8203012100360048255001a05e40c38014801b0954101840b06260c6400783db07c20fb41f3807d06e60d34013400984aa004c004808506110026009802304aa080c1b0800d0011004e011802104060c6412a801301160022019c2e506110086101825500420882013c43b00ce1092011c2030086095402580330849004e02082030382004c0e580d8801b080c05580a70042039a004c009001900560bc82dd04ee062400a4021847607ac0ce80e2801f00fc0228261004208fc0bc827703fa103411a8083014e003c0114021808a09840bc802103fa01c411f842506ba02ac02a401384c2010c0e0802702aa004a022c26103fa109404781c1037e00ca007c28b001d00fe13083768067021c0ea80e300660412013c2e30129004e0848013007e07bc0f580a88047009c075813f05290036006800b0045009e14b80450525008e01380230451038e11d81110469012e102842e807b012c01e40df863a064400e814881b70b7418b830904aa09dc12e830b015e03ac14c801502160aec0e281db0249036613081328043008407240a984f60d5a052c1fb022d024e1298092814309640ab40498202012204bc2c307890256012830e8127080c1118221062e040a048c425010f08cc096823a804b0104012408583e204da02ac055042d020e21982bd014e0152035c1870615015e0358022807f00dc0ea4013839a0032007c00f04a6004a007c00f010a015c01f82a70105021602b800f054e06ca02bc29b001f003c042829d047e0d1a007c00f080202140078087053a0a1c1838057035a01e404b83d680af113402b408b814a1092043c00f0811015e0718057040602a2007c087001e09840bc4087811607f400780868117080c048405781c6015c045800a8123098411980f301c5022e159810d057102161018084810f0984187808b04650216042808703c20aac0d84087810e0aac041408f84a610fa041c1b103ba11440414087855606ca042c085010d020e1298082811707bc1ac408784a603cc158408584a60a8c01f8451036208dc01981050849020e11b826b0142074a038c45103620784119403f847e091a01ac0ab00e10086104801103a20082007c253001e004e10481970441003e009823f001d004e009800f053a0d1a009c013001e07842118035015e08c412f803f001a01c420781b48027003c009824307fd00d600981fd001e00d40088199004100d600781e10362070c0434021804208ea009c00f03c2037c1238013006a02bc06d810f02260a6201ac00f0026091c104822080430254053808a801f00d404181a7001e0364010828704a6071421980850116024c18383828107008401a8287038a003c04180af04060242041c021006a0a1c0e2800f01ca015c0e18083010a008c11340858416113c0044083814e00e4105823480af038c02b811a806b003c010803501b20214041800f004200d406c81c8810b07f40dc82348107008413b81c4806b10d40d7803f0106060c11980f903e6037c01a812a810710d4091800d047206d41758057806a03c201fc11301de04aa010c00f007e015c01080850106063c0878113050e0a6410f8424810b020c0c7804306b202140878113046e0a1c14c836f02b100861298021001e060404740e383ae066408d408f8106053c0434057807e003c1438203011d00861298083004206340218359001e021411b805502e2015a010c03f050e003c01081fd011f09540db402184c20082041c04106b206ba02bc021007e003c0c6804306b208dc1b7818d021e044c14380e300750086007802100ae082410580850072062a02bc2350466029c1ac80258086062a010c03f051a0a1c0078189036e0bb4104820b004a00840118057028208dc02a808b0066024c047811b051e04d4157808302c906de17782350466016402bc359033200da01fc05701b2003c0db81c7037a00fc0c741bd837a03640c081c8837b060406c81fd0379074e11b805502e107260fe8090837b088c21f807100e606f401341c780ae03640db818d007f094c02b81fd008600fc1ac82370373015410c41b784c2015c0fe823306b207ac0434057801e015c21a81af036e048c0c1825f046506de21a81b88307082410580368247003400483a70369036e12f800c8123097c018c00d001200c202bc00f00ad015602a809080af02140878113086a08e4009822500ae008c0cd8298810b))) (q (q (ReplayFast.packedGroup 5 0x88a008c1fb002100061198000807308d4000403784a60002018c241000100b60e880008057080c0004027815e0102010c313006100261fc80090811007e02581fb043604c409a819b0176032402b806f02c5001e00f80068007000c203401f816600e2003c31501660c340c2842b0015000600f83df004e00841ec804b07ee007c1ef800707a20004179837b065a0fec07e83f902d20c4c026402187f20fec010802a800f0fe402583f7005a008402183e5000e0fc40d18037047a083201bc3f3024e0c4c1fd4007800e0fea000c3f500020f5406f83f8805b00b400083d4805b0fac1fd83f9028e01cc029402b86260532014c061005200da000c01f00020f7a013c00107a9008612c83fa803f01541fc400d86ee1064013844280030fe4000817b02960fea000c07506ea109c21b80bf07f205ac094837b065a0dcc1a6806906c60034040819503260ec41e8811500a600041f8829f012d0006058808d02d60e54060801f016e059c04d805101120ce419d8337000200b4010819f0501007e02d839506860d0408c804900420a040cf81a100020f94027805d08760f3401583d8801b0fec12c83f502d6011c01e83d902fa01d41ba837306f60034213834d065a10dc0948139087602040c980f701c2013c03d801e807b00f41fc404780960fdc179837b065a0fe4163803d07b1007e00f8047064a0cd201ec10705b600f203ac04b05e60fda01bc061006d01ce1898249016900361bd832d06e60d340bf800d032901ae06a82ee80570544015404d809a0fca02ac00507e5012e0358002807f012c0304037806e086201ec18700a9008601f8020800300f4000402d807e00b2024c03f0665005600782ed00c6005201ec03d077d010e0dd82ab00e6102a01ec009076500a60d28214804701d40a94015834a086a001c00306361022001c02300060a842014003880200541fe8409063600f4001401585ce100402183e907a6102418d8005002a0f8c1eb80c3074a0d2419480290091010e1538042809301241e7406d84f209ec01b40498092056c18d80788093012403c831b05fe01b418d815f02ba01ac1fe83e907ae0f4c1f7806b07c605ac1b2406d863605bc124807f04e201b4156407980d61022024c06b0536010a020c041009100d6089803480d7036c029403182da00c4035800a803b061c0c482e30015000e001801c80ef095c052407385d6034401d406d83ba01b2038c0cd018e0182036c1f903ce095c21f406183fe01b201bc061006d01be039803680b3016401b406d840200da02fc0750841014e1f9800908010126051813c80870bc420440118442089400880ad00a6) (ReplayFast.packedGroup 3 0xf2000c3dd006e00c40158001007210c41c0802d00b1000601b803100560002005c00b062607ec12c80128017000c005816f00b60f5c1f1816b01e9002e00581fb02de04bc03682ee8017092400b80110016018c00a80e9001a00bc01f80c50436069402b8418801b034c005c0110016092400c8029043205840a181a901be0b52005c06500220c8400d81fb04920ab401481a5018a003c006805f00ee002c06b80ed003e02f2006c0110492003200cc071035500461248010802f011400c40118022047418381fb00d60ab2008c0d3008207ec10a8307002e065c008404182de01940a2401f883201b400f403d806e)) (q (ReplayFast.packedGroup 2 0xcc0bb803503160cf40134003804200740a5400180060f8c0008053001e002c008800c801f000402982f306e60d341ee843b0272019c067833d001e004617080a0801f06ec225400d8016008c19e400b84ee06ec05480dd0076028420540018006002c1f783e907c6014c000807d06e60d3421d80670056) (ReplayFast.packedGroup 0 0x2400180070001000e2008005000300040018001029600941898259050a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 5 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h29 h52 h58 h61 h64 h107 h108 h112 h115 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u61 (R u57 (R u29 Z3112 29) 57) 61)
  have u63 := (R u61 (R u57 (R u29 Z3118 29) 57) 61)
  have u53 := (R u61 (R u57 (R u29 Z3123 29) 57) 61)
  have u45 := (R u61 (R u57 (R u29 Z3124 29) 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z2100 121),(R (R Z4161 u53 53) u63 63),(R (R u1 Z18 1) u5 5)⟩,⟨Z574,(R (R (R Z2562 u49 49) u52 52) u58 58),Z574,Z574⟩,⟨(R u70 Z1103 70),(R (R Z3205 u122 122) u125 125),(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1565,Z3881,Z1565,Z1565⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R u107 Z2217 107) u108 108) u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z714 71),(R u115 Z2678 115),(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u121 Z1252 121),(R u112 Z3307 112),(R u121 Z1252 121),(R u121 Z1252 121)⟩,⟨Z1705,(R Z3936 u62 62),Z1705,Z1705⟩⟩,⟨⟨(R u71 Z312 71),(R u112 Z2358 112),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z854,Z2766,Z854,Z854⟩,⟨(R Z1372 u123 123),Z3521,(R Z1372 u123 123),(R Z1372 u123 123)⟩,⟨(R u115 (R u107 Z1789 107) 115),(R Z3978 u63 63),(R u115 (R u107 Z1789 107) 115),(R u115 (R u107 Z1789 107) 115)⟩⟩,⟨⟨Z457,(R u107 Z2420 107),Z457,Z457⟩,⟨Z952,(R u115 Z2845 115),Z952,Z952⟩,⟨Z1422,Z3756,Z1422,Z1422⟩,⟨(R u70 Z1949 70),(R Z4100 u62 62),(R u70 Z1949 70),(R u70 Z1949 70)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z2107 121),(R (R Z4167 u62 62) u63 63),(R u65 Z25 65)⟩,⟨(R (R Z602 u5 5) u45 45),Z2573,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R u71 Z1144 71),(R (R Z3258 u123 123) u125 125),(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨Z1579,Z3906,Z1579,Z1579⟩⟩,⟨⟨Z161,(R (R u107 Z2222 107) u123 123),Z161,Z161⟩,⟨(R u71 Z727 71),(R u115 Z2682 115),(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R (R Z1292 u25 25) u28 28) u58 58),Z3335,(R (R (R Z1292 u25 25) u28 28) u58 58),(R (R (R Z1292 u25 25) u28 28) u58 58)⟩,⟨Z1730,Z3948,Z1730,Z1730⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u112 Z2367 112),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z882,Z2787,Z882,Z882⟩,⟨Z1405,Z3568,Z1405,Z1405⟩,⟨(R Z1849 u108 108),(R Z4013 u63 63),(R Z1849 u108 108),(R Z1849 u108 108)⟩⟩,⟨⟨(R Z496 u43 43),(R u112 Z2470 112),(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1003,(R (R Z2884 u52 52) u64 64),Z1003,Z1003⟩,⟨Z1481,Z3783,Z1481,Z1481⟩,⟨(R u71 Z1994 71),(R Z4112 u63 63),(R u71 Z1994 71),(R u71 Z1994 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2143 u58 58),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z664 70),(R Z2592 u122 122),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u71 Z1155 71),Z3292,(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨Z1587,Z3916,Z1587,Z1587⟩⟩,⟨⟨(R u70 Z275 70),Z2304,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z739,Z2699,Z739,Z739⟩,⟨(R Z1318 u122 122),Z3376,(R Z1318 u122 122),(R Z1318 u122 122)⟩,⟨Z1742,Z3958,Z1742,Z1742⟩⟩,⟨⟨(R u1 Z373 1),Z2374,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u115 Z928 115),Z2796,(R u115 Z928 115),(R u115 Z928 115)⟩,⟨Z1409,Z3579,Z1409,Z1409⟩,⟨Z1895,(R Z4039 u45 45),Z1895,Z1895⟩⟩,⟨⟨(R u107 Z510 107),(R u112 (R Z2487 u108 108) 112),(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R (R Z1051 u69 69) u93 93),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,⟨Z1523,Z3854,Z1523,Z1523⟩,⟨(R u71 Z2003 71),(R Z4133 u45 45),(R u71 Z2003 71),(R u71 Z2003 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2166 u108 108) u122 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z679 70),(R (R u115 Z2646 115) u123 123),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1186,(R u112 Z3300 112),Z1186,Z1186⟩,⟨(R u65 Z1673 65),Z3926,(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩,⟨⟨(R u71 Z308 71),(R Z2327 u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u65 Z824 65),(R Z2751 u125 125),(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R (R Z1344 u25 25) u28 28) u59 59),Z3445,(R (R (R Z1344 u25 25) u28 28) u59 59),(R (R (R Z1344 u25 25) u28 28) u59 59)⟩,⟨(R u115 Z1778 115),Z3972,(R u115 Z1778 115),(R u115 Z1778 115)⟩⟩,⟨⟨(R u65 Z411 65),(R u112 (R u107 Z2414 107) 112),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u115 Z937 115),(R u115 Z2837 115),(R u115 Z937 115),(R u115 Z937 115)⟩,⟨Z1416,Z3620,Z1416,Z1416⟩,⟨(R u70 Z1940 70),(R Z4068 u45 45),(R u70 Z1940 70),(R u70 Z1940 70)⟩⟩,⟨⟨Z527,(R u121 (R u115 Z2528 115) 121),Z527,Z527⟩,⟨(R u70 Z1089 70),(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨(R Z1531 u93 93),Z3862,(R Z1531 u93 93),(R Z1531 u93 93)⟩,⟨Z2060,(R (R Z4138 u45 45) u62 62),Z2060,Z2060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u107 Z2102 107) 121),(R Z4164 u63 63),(R u65 Z21 65)⟩,⟨(R Z575 u108 108),(R (R (R Z2565 u49 49) u52 52) u58 58),(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u7 Z1116 7),(R (R Z3206 u122 122) u125 125),(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨Z1569,Z3898,Z1569,Z1569⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R u107 Z2219 107) u108 108) u123 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z720 71),(R u115 Z2679 115),(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u121 Z1257 121),(R u112 Z3309 112),(R u121 Z1257 121),(R u121 Z1257 121)⟩,⟨Z1707,(R Z3938 u63 63),Z1707,Z1707⟩⟩,⟨⟨(R u71 Z313 71),Z2361,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z860,Z2784,Z860,Z860⟩,⟨Z1402,Z3524,Z1402,Z1402⟩,⟨Z1828,(R Z3997 u45 45),Z1828,Z1828⟩⟩,⟨⟨Z463,Z2422,Z463,Z463⟩,⟨(R (R Z977 u28 28) u52 52),(R u115 Z2849 115),(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,⟨Z1426,Z3776,Z1426,Z1426⟩,⟨(R u70 Z1950 70),(R Z4101 u63 63),(R u70 Z1950 70),(R u70 Z1950 70)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z2109 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z627 u69 69) u93 93),Z2579,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,⟨(R u71 Z1150 71),(R (R Z3259 u123 123) u125 125),(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨(R Z1581 u93 93),Z3908,(R Z1581 u93 93),(R Z1581 u93 93)⟩⟩,⟨⟨Z187,Z2237,Z187,Z187⟩,⟨(R u71 Z729 71),(R u115 Z2683 115),(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R (R (R Z1293 u25 25) u28 28) u58 58),Z3337,(R (R (R Z1293 u25 25) u28 28) u58 58),(R (R (R Z1293 u25 25) u28 28) u58 58)⟩,⟨Z1733,Z3950,Z1733,Z1733⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u112 Z2369 112),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z889,Z2788,Z889,Z889⟩,⟨Z1406,Z3570,Z1406,Z1406⟩,⟨Z1880,(R Z4014 u63 63),Z1880,Z1880⟩⟩,⟨⟨(R u107 Z504 107),(R u112 (R Z2483 u108 108) 112),(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R (R Z1027 u5 5) u53 53),(R u121 Z2942 121),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,⟨(R u29 Z1482 29),Z3823,(R u29 Z1482 29),(R u29 Z1482 29)⟩,⟨(R u71 Z1997 71),(R Z4114 u45 45),(R u71 Z1997 71),(R u71 Z1997 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2150,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z667 70),(R (R u115 Z2641 115) u123 123),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u71 Z1156 71),(R u112 Z3293 112),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R (R Z1609 u28 28) u64 64),Z3918,(R (R Z1609 u28 28) u64 64),(R (R Z1609 u28 28) u64 64)⟩⟩,⟨⟨(R u70 Z278 70),(R Z2323 u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u112 Z772 112),(R Z2747 u125 125),(R u112 Z772 112),(R u112 Z772 112)⟩,⟨(R Z1319 u122 122),Z3378,(R Z1319 u122 122),(R Z1319 u122 122)⟩,⟨Z1743,(R Z3961 u45 45),Z1743,Z1743⟩⟩,⟨⟨(R u65 Z396 65),(R u112 (R u107 Z2409 107) 112),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z929,Z2797,Z929,Z929⟩,⟨Z1410,Z3591,Z1410,Z1410⟩,⟨(R Z1900 u69 69),(R Z4047 u63 63),(R Z1900 u69 69),(R Z1900 u69 69)⟩⟩,⟨⟨(R u107 Z516 107),(R u121 Z2519 121),(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R (R Z1054 u69 69) u93 93),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R Z1054 u69 69) u93 93),(R (R Z1054 u69 69) u93 93)⟩,⟨Z1525,Z3858,Z1525,Z1525⟩,⟨(R u71 Z2004 71),(R (R Z4135 u45 45) u53 53),(R u71 Z2004 71),(R u71 Z2004 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z2167 u108 108) u122 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u7 Z688 7),(R u115 Z2675 115),(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1213,(R u112 Z3302 112),Z1213,Z1213⟩,⟨(R u65 Z1676 65),(R Z3930 u53 53),(R u65 Z1676 65),(R u65 Z1676 65)⟩⟩,⟨⟨(R u71 Z309 71),(R Z2328 u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u65 Z828 65),(R Z2752 u125 125),(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R (R (R Z1345 u25 25) u28 28) u59 59),Z3446,(R (R (R Z1345 u25 25) u28 28) u59 59),(R (R (R Z1345 u25 25) u28 28) u59 59)⟩,⟨(R u115 (R u107 Z1780 107) 115),Z3974,(R u115 (R u107 Z1780 107) 115),(R u115 (R u107 Z1780 107) 115)⟩⟩,⟨⟨Z421,(R u112 (R u107 Z2415 107) 112),Z421,Z421⟩,⟨(R u115 Z939 115),Z2840,(R u115 Z939 115),(R u115 Z939 115)⟩,⟨Z1417,Z3708,Z1417,Z1417⟩,⟨(R u70 Z1941 70),(R Z4075 u62 62),(R u70 Z1941 70),(R u70 Z1941 70)⟩⟩,⟨⟨Z528,(R u121 (R u115 Z2529 115) 121),Z528,Z528⟩,⟨(R u70 Z1091 70),Z3096,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1534,Z3864,Z1534,Z1534⟩,⟨(R u121 (R u107 Z2093 107) 121),(R (R Z4139 u45 45) u63 63),(R u121 (R u107 Z2093 107) 121),(R u121 (R u107 Z2093 107) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 (R u107 Z2104 107) 121),(R Z4165 u62 62),(R u65 Z22 65)⟩,⟨(R Z578 u108 108),(R (R Z2567 u52 52) u58 58),(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u7 Z1127 7),(R (R Z3207 u122 122) u125 125),(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨Z1570,Z3902,Z1570,Z1570⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R u107 Z2220 107) u108 108) u123 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z723 71),(R u115 Z2680 115),(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1269,Z3321,Z1269,Z1269⟩,⟨Z1721,Z3944,Z1721,Z1721⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2363,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z876,Z2785,Z876,Z876⟩,⟨Z1403,Z3548,Z1403,Z1403⟩,⟨(R Z1847 u108 108),(R Z3998 u45 45),(R Z1847 u108 108),(R Z1847 u108 108)⟩⟩,⟨⟨Z466,(R u107 Z2425 107),Z466,Z466⟩,⟨Z998,(R u115 Z2850 115),Z998,Z998⟩,⟨Z1427,Z3780,Z1427,Z1427⟩,⟨(R u70 Z1951 70),(R Z4104 u45 45),(R u70 Z1951 70),(R u70 Z1951 70)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z2138 u41 41) u58 58),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z644 6),Z2583,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u71 Z1152 71),(R (R Z3260 u123 123) u125 125),(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨(R Z1584 u93 93),Z3910,(R Z1584 u93 93),(R Z1584 u93 93)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z2238,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z730 71),Z2687,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1296,Z3339,Z1296,Z1296⟩,⟨Z1736,Z3954,Z1736,Z1736⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u112 Z2371 112),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z892,Z2793,Z892,Z892⟩,⟨Z1407,Z3572,Z1407,Z1407⟩,⟨Z1889,(R Z4023 u45 45),Z1889,Z1889⟩⟩,⟨⟨Z506,(R u112 (R Z2484 u108 108) 112),Z506,Z506⟩,⟨Z1031,(R u121 Z2944 121),Z1031,Z1031⟩,⟨Z1492,Z3829,Z1492,Z1492⟩,⟨(R u71 Z1999 71),(R Z4121 u62 62),(R u71 Z1999 71),(R u71 Z1999 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2164 u108 108) u122 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z668 70),(R (R u115 Z2642 115) u123 123),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1172,Z3294,Z1172,Z1172⟩,⟨(R (R Z1610 u28 28) u64 64),(R Z3921 u45 45),(R (R Z1610 u28 28) u64 64),(R (R Z1610 u28 28) u64 64)⟩⟩,⟨⟨(R u70 Z279 70),(R Z2325 u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u112 Z784 112),(R Z2748 u125 125),(R u112 Z784 112),(R u112 Z784 112)⟩,⟨(R Z1320 u122 122),Z3427,(R Z1320 u122 122),(R Z1320 u122 122)⟩,⟨Z1744,(R Z3962 u45 45),Z1744,Z1744⟩⟩,⟨⟨(R u65 Z399 65),(R u112 Z2411 112),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u115 Z933 115),Z2802,(R u115 Z933 115),(R u115 Z933 115)⟩,⟨Z1411,Z3616,Z1411,Z1411⟩,⟨(R Z1901 u69 69),(R Z4054 u45 45),(R Z1901 u69 69),(R Z1901 u69 69)⟩⟩,⟨⟨(R u107 Z519 107),(R u121 Z2523 121),(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u6 Z1063 6),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1526,Z3859,Z1526,Z1526⟩,⟨Z2011,(R Z4136 u45 45),Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2168 u122 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u7 Z691 7),(R u115 Z2676 115),(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u121 Z1246 121),(R u112 Z3304 112),(R u121 Z1246 121),(R u121 Z1246 121)⟩,⟨(R u65 Z1679 65),Z3932,(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩,⟨⟨(R u71 Z310 71),Z2329,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z840,Z2753,Z840,Z840⟩,⟨(R Z1370 u123 123),Z3512,(R Z1370 u123 123),(R Z1370 u123 123)⟩,⟨(R u107 Z1783 107),(R Z3976 u62 62),(R u107 Z1783 107),(R u107 Z1783 107)⟩⟩,⟨⟨Z424,(R u112 Z2416 112),Z424,Z424⟩,⟨(R u115 Z942 115),(R u115 Z2843 115),(R u115 Z942 115),(R u115 Z942 115)⟩,⟨Z1420,Z3713,Z1420,Z1420⟩,⟨(R u70 Z1944 70),(R Z4076 u63 63),(R u70 Z1944 70),(R u70 Z1944 70)⟩⟩,⟨⟨Z559,(R u121 Z2531 121),Z559,Z559⟩,⟨(R u70 Z1093 70),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R u29 Z1535 29),Z3866,(R u29 Z1535 29),(R u29 Z1535 29)⟩,⟨(R u121 Z2096 121),(R Z4152 u63 63),(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 (R u107 Z2106 107) 121),(R Z4166 u63 63),(R u65 Z23 65)⟩,⟨(R Z579 u108 108),Z2570,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u71 Z1142 71),(R (R Z3209 u122 122) u125 125),(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨Z1578,Z3904,Z1578,Z1578⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R u107 Z2221 107) u108 108) u123 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z726 71),(R u115 Z2681 115),(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R (R (R Z1291 u25 25) u28 28) u58 58),Z3331,(R (R (R Z1291 u25 25) u28 28) u58 58),(R (R (R Z1291 u25 25) u28 28) u58 58)⟩,⟨Z1727,Z3946,Z1727,Z1727⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2365,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z880,Z2786,Z880,Z880⟩,⟨Z1404,Z3564,Z1404,Z1404⟩,⟨Z1848,(R Z4012 u62 62),Z1848,Z1848⟩⟩,⟨⟨Z474,(R u107 Z2427 107),Z474,Z474⟩,⟨Z1001,Z2859,Z1001,Z1001⟩,⟨(R u29 (R Z1449 u25 25) 29),Z3782,(R u29 (R Z1449 u25 25) 29),(R u29 (R Z1449 u25 25) 29)⟩,⟨(R u71 Z1991 71),(R Z4111 u62 62),(R u71 Z1991 71),(R u71 Z1991 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2141 u41 41) u58 58),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z661 70),(R Z2589 u122 122),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u71 Z1153 71),(R (R Z3263 u123 123) u125 125),(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨(R Z1586 u93 93),Z3914,(R Z1586 u93 93),(R Z1586 u93 93)⟩⟩,⟨⟨(R u70 Z274 70),Z2239,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z732 71),Z2689,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1301,Z3372,Z1301,Z1301⟩,⟨Z1741,Z3956,Z1741,Z1741⟩⟩,⟨⟨(R u1 Z370 1),Z2372,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z898,Z2794,Z898,Z898⟩,⟨Z1408,Z3575,Z1408,Z1408⟩,⟨Z1892,(R Z4031 u63 63),Z1892,Z1892⟩⟩,⟨⟨(R u107 Z507 107),(R u112 (R Z2486 u108 108) 112),(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1034,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z1034,Z1034⟩,⟨Z1522,Z3830,Z1522,Z1522⟩,⟨(R u71 Z2000 71),(R Z4122 u63 63),(R u71 Z2000 71),(R u71 Z2000 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2165 u108 108),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z676 70),(R (R u115 Z2644 115) u123 123),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1181,(R u112 Z3296 112),Z1181,Z1181⟩,⟨(R u65 Z1670 65),(R Z3922 u45 45),(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z2326 u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u1 Z798 1),(R Z2750 u125 125),(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1321 u122 122),Z3441,(R Z1321 u122 122),(R Z1321 u122 122)⟩,⟨(R u107 Z1777 107),(R Z3970 u53 53),(R u107 Z1777 107),(R u107 Z1777 107)⟩⟩,⟨⟨(R u65 Z405 65),(R u112 (R u107 Z2413 107) 112),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z935,Z2806,Z935,Z935⟩,⟨Z1414,Z3619,Z1414,Z1414⟩,⟨(R u70 Z1938 70),(R Z4062 u63 63),(R u70 Z1938 70),(R u70 Z1938 70)⟩⟩,⟨⟨Z521,(R u121 (R u115 Z2525 115) 121),Z521,Z521⟩,⟨(R u6 Z1069 6),(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59),(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨(R Z1528 u93 93),Z3861,(R Z1528 u93 93),(R Z1528 u93 93)⟩,⟨Z2043,(R Z4137 u45 45),Z2043,Z2043⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u107 Z2214 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z694 7),(R u115 Z2677 115),(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u121 Z1251 121),(R u112 Z3306 112),(R u121 Z1251 121),(R u121 Z1251 121)⟩,⟨Z1699,Z3934,Z1699,Z1699⟩⟩,⟨⟨(R u71 Z311 71),(R u112 Z2356 112),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z845,Z2765,Z845,Z845⟩,⟨(R Z1371 u123 123),Z3517,(R Z1371 u123 123),(R Z1371 u123 123)⟩,⟨(R u115 (R u107 Z1786 107) 115),(R Z3977 u63 63),(R u115 (R u107 Z1786 107) 115),(R u115 (R u107 Z1786 107) 115)⟩⟩,⟨⟨Z437,(R u107 Z2419 107),Z437,Z437⟩,⟨Z951,(R u115 Z2844 115),Z951,Z951⟩,⟨Z1421,Z3715,Z1421,Z1421⟩,⟨(R u70 Z1946 70),(R Z4093 u45 45),(R u70 Z1946 70),(R u70 Z1946 70)⟩⟩,⟨⟨Z565,(R u121 Z2532 121),Z565,Z565⟩,⟨(R u70 Z1100 70),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1540,Z3875,Z1540,Z1540⟩,⟨(R u121 Z2098 121),(R (R Z4160 u53 53) u62 62),(R u121 Z2098 121),(R u121 Z2098 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2176902 ok2176902)
