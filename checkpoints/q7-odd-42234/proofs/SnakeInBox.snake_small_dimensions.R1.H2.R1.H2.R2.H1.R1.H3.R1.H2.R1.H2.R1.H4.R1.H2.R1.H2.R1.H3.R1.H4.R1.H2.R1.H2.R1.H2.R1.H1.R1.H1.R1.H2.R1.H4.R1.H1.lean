import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2444671 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3178789) (lf 548869) (lf 548869)) (lf 12684992677) (lf 128107668906183) (lf 1892455)) (node (node (lf 663569) (lf 13422362629) (lf 663569) (lf 663569)) (lf 12685090997) (lf 14966989007) (lf 131407546245323)) (node (node (lf 12819095707) (lf 16644186232) (lf 12819095707) (lf 12819095707)) (lf 106115557187765) (lf 8120967257) (lf 8855513644349823500462)) (node (node (lf 8486322024707362447494) (lf 119860189937736) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9445602264933327044768) (lf 1826911) (lf 753724))) (node (node (node (lf 303109) (lf 3277119) (lf 303109) (lf 303109)) (lf 12819243183) (lf 12175328513094859710530) (lf 130857387475110)) (node (node (lf 954862087519248516) (lf 16643981317) (lf 954862087519248516) (lf 954862087519248516)) (lf 4362543145) (lf 62128917192777) (lf 132507057873125)) (node (node (lf 1008911880453062800) (lf 139649252048936) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 1432179870104240174) (lf 136904298930377) (lf 132507192107185)) (node (node (lf 128105521160359) (lf 123159932829786) (lf 128105521160359) (lf 128105521160359)) (lf 1613893) (lf 140202833862815) (lf 140754602934462))) (node (node (node (lf 630801) (lf 3277149) (lf 630801) (lf 630801)) (lf 62126769446953) (lf 5167996997) (lf 136905372803303)) (node (node (lf 120409073885339) (lf 15436144742) (lf 120409073885339) (lf 120409073885339)) (lf 1116998273120764072) (lf 8855446076609772716176) (lf 69826572574823)) (node (node (lf 10773096719422698307588) (lf 13423263816) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 140200551866527) (lf 121510733373595) (lf 9445818464107209818288)) (node (node (lf 10994736874783114616866) (lf 16644866168) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7822338331541218279556) (lf 141302345490653) (lf 1157564758855778496))) (node (node (node (lf 647215) (lf 1105925) (lf 647215) (lf 647215)) (lf 8855234388183685070992) (lf 14832738501) (lf 9150666052579048063144)) (node (node (lf 6241361941) (lf 13422960712) (lf 6241361941) (lf 6241361941)) (lf 104466155389082) (lf 14832836821) (lf 132507192090831)) (node (node (lf 56628003282983) (lf 126456320278586) (lf 56628003282983) (lf 56628003282983)) (lf 106115691389105) (lf 6510321749) (lf 8121147495)) (node (lf 3020251173) (lf 927851487757353094) (lf 9445746397716005126304) (lf 3244301)))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 128106595131529) (lf 4353927054535982596134)) (node (node (lf 1712273) (lf 14630469637) (lf 1712273) (lf 1712273)) (lf 104465954168998) (lf 16040714443) (lf 130857723322538)) (node (node (lf 1318945) (lf 12215189544) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 991321) (lf 1974385)) (node (node (lf 57728185999399) (lf 128656283091016) (lf 57728185999399) (lf 57728185999399)) (lf 5033730115) (lf 6510338127) (lf 2089087))) (node (node (node (lf 1351813) (lf 3195205) (lf 1351813) (lf 1351813)) (lf 16040452267) (lf 120410282221763) (lf 62129454243881)) (node (node (lf 270345) (lf 1105937) (lf 270345) (lf 270345)) (lf 106115288719541) (lf 114912858317001) (lf 130307900350637)) (node (node (lf 3422855203) (lf 109963242962996) (lf 3422855203) (lf 3422855203)) (lf 106115691405487) (lf 136354476007624) (lf 132507191877809)) (node (node (lf 101716705222793) (lf 131956025983066) (lf 101716705222793) (lf 101716705222793)) (lf 11953832472922519257092) (lf 1008928926708908190) (lf 141304358969585))) (node (node (node (lf 9887797121271134814212) (lf 3318163) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 91882494649641645356941328) (lf 6241787981) (lf 136904835915945)) (node (node (lf 120409073868947) (lf 17046757502) (lf 120409073868947) (lf 120409073868947)) (lf 33539064487979) (lf 745555) (lf 69826572574767)) (node (node (lf 125905692565667) (lf 1867958) (lf 125905692565667) (lf 125905692565667)) (lf 9371810785588751483038) (lf 999920078253801626) (lf 811091)) (node (node (lf 129204227498147) (lf 136354877866086) (lf 129204227498147) (lf 129204227498147)) (lf 8412670172896167501956) (lf 141302345490641) (lf 3187075))) (node (node (node (lf 1695889) (lf 1089553) (lf 1695889) (lf 1695889)) (lf 3557187619) (lf 1695823) (lf 9150666052578913616040)) (node (node (lf 12684861595) (lf 14630920282) (lf 12684861595) (lf 12684861595)) (lf 33539064504365) (lf 121510330671253) (lf 132507192058031)) (node (node (lf 96218610196643) (lf 139650460008506) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744817) (lf 6241820749) (lf 974951)) (node (lf 4094042157) (lf 1646665) (lf 6913024067) (lf 3162383)))) (node (node (node (node (lf 1597575) (lf 3195179) (lf 1597575) (lf 1597575)) (lf 3154468903) (lf 8560226109437932765320) (lf 131407277777095)) (node (node (lf 3557007381) (lf 1867781) (lf 3557007381) (lf 3557007381)) (lf 12752183462) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 10625756967207516209168) (lf 116559507521576) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 864795044787683484) (lf 5973385289) (lf 508967238281003088)) (node (node (lf 3837174995301750308872) (lf 119860995244116) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 6644359235) (lf 8523604059) (lf 69826907979838))) (node (node (node (lf 1630343) (lf 3162443) (lf 1630343) (lf 1630343)) (lf 8781505959783715651750) (lf 129206509461699) (lf 66528037642313)) (node (node (lf 1269787) (lf 1491079) (lf 1269787) (lf 1269787)) (lf 136902151184567) (lf 123709085556937) (lf 1080994218402152620)) (node (node (lf 6644129827) (lf 15302295604) (lf 6644129827) (lf 6644129827)) (lf 106115691372703) (lf 51133398278171) (lf 141303419347153)) (node (node (lf 8560081976655523119240) (lf 126458870415456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907571876035) (lf 1843297) (lf 141304358904001))) (node (node (node (lf 1417349) (lf 3309933) (lf 1417349) (lf 1417349)) (lf 106114751783081) (lf 7315628109) (lf 132506789388457)) (node (node (lf 2214830107) (lf 12080783412) (lf 2214830107) (lf 2214830107)) (lf 270248416591036442) (lf 51132995625029) (lf 69826438324303)) (node (node (lf 6641602578041397330052) (lf 16644489336) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356260913) (lf 53332555817045) (lf 2040037)) (node (node (lf 129205167055019) (lf 139653681234026) (lf 129205167055019) (lf 129205167055019)) (lf 6912811079) (lf 141302345474257) (lf 3260675))) (node (node (node (lf 1433759) (lf 12080021509) (lf 1433759) (lf 1433759)) (lf 33538661834773) (lf 7449747535) (lf 61030211084331)) (node (node (lf 14832378013) (lf 1867921) (lf 14832378013) (lf 14832378013)) (lf 4094124061) (lf 778311) (lf 131407411994831)) (node (node (lf 127005338443943) (lf 123158187999296) (lf 127005338443943) (lf 127005338443943)) (lf 141300197728441) (lf 123709890977997) (lf 16712016089)) (node (lf 7315365933) (lf 3837319124235667931144) (lf 15906709733) (lf 3293455)))) (node (node (node (node (lf 873787397950718084) (lf 3309873) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 1663051) (lf 130857454854342)) (node (node (lf 99516339626131) (lf 15704342533) (lf 99516339626131) (lf 99516339626131)) (lf 66524816023605) (lf 62128917192783) (lf 7315742765)) (node (node (lf 123708011454621) (lf 126455112319016) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244527) (lf 8120967257) (lf 508966138500743216)) (node (node (lf 128104447402149) (lf 128657088397396) (lf 128104447402149) (lf 128104447402149)) (lf 13356277955) (lf 123710025195727) (lf 141304358756543))) (node (node (node (lf 756683911430455428) (lf 3211601) (lf 756683911430455428) (lf 756683911430455428)) (lf 62126769446959) (lf 1053955576194228418) (lf 132506789404901)) (node (node (lf 102815008792731) (lf 14228185172) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184553) (lf 8265082710607389065360) (lf 1957999)) (node (node (lf 93469629776035) (lf 136351522422836) (lf 93469629776035) (lf 93469629776035)) (lf 105015911309487) (lf 414381199000682522) (lf 141303419314353)) (node (node (lf 1400875) (lf 139653010145376) (lf 1400875) (lf 1400875)) (lf 117111747322053) (lf 436900847076180000) (lf 141303956119745))) (node (node (node (lf 1679533) (lf 3342703) (lf 1679533) (lf 1679533)) (lf 132503030833321) (lf 15906480331) (lf 136905372803241)) (node (node (lf 2214830101) (lf 12483436602) (lf 2214830101) (lf 2214830101)) (lf 104466222637226) (lf 414379549934632980) (lf 110620845065368920025317422)) (node (node (lf 8412526040113757855876) (lf 116560715481146) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 292768064666533920) (lf 51133398294557) (lf 1876149)) (node (lf 1053944579064430763) (lf 113812943986883) (lf 123709622460577) (lf 3227913))) (node (node (node (lf 1187857) (lf 12482723845) (lf 1187857) (lf 1187857)) (lf 270246767524986900) (lf 7449731143) (lf 495455339820105770)) (node (node (lf 8117414157133615939732) (lf 15704662122) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362575901) (lf 5973385289) (lf 140203773452495)) (node (node (lf 127005875298467) (lf 131954281152576) (lf 127005875298467) (lf 127005875298467)) (lf 7121298999747529801888) (lf 123709890928845) (lf 1153058409375531192)) (node (lf 15906218155) (lf 128106595147973) (lf 128108474179749) (lf 3277083))))) (node (node (node (node (node (lf 548899) (lf 3227941) (lf 548899) (lf 548899)) (lf 15906218149) (lf 119310502125705) (lf 61029808365639)) (node (node (lf 1187977) (lf 13422862408) (lf 1187977) (lf 1187977)) (lf 12685058213) (lf 16040730831) (lf 130307900137643)) (node (node (lf 14966579355) (lf 17046683665) (lf 14966579355) (lf 14966579355)) (lf 106115557187757) (lf 794713) (lf 9372026984762365821102)) (node (node (lf 1384489) (lf 123158724870216) (lf 1384489) (lf 1384489)) (lf 9445602263833815416992) (lf 6510338139) (lf 7248511036))) (node (node (node (lf 565253) (lf 3309887) (lf 565253) (lf 565253)) (lf 16040468655) (lf 12175328519692063703115) (lf 1908841)) (node (node (lf 270357) (lf 16644087928) (lf 270357) (lf 270357)) (lf 66524816023593) (lf 101553310987325458780586000) (lf 132507057873101)) (node (node (lf 1335331) (lf 12215287860) (lf 1335331) (lf 1335331)) (lf 1432213955031851054) (lf 123159866671304) (lf 141303419363561)) (node (node (lf 128104447402121) (lf 15302606938) (lf 128104447402121) (lf 128104447402121)) (lf 46734143692867) (lf 140202699612367) (lf 1153061708313116862))) (node (node (node (lf 368669) (lf 3342685) (lf 368669) (lf 368669)) (lf 91880723694654925561987088) (lf 6241755211) (lf 132506789404873)) (node (node (lf 102815008776339) (lf 15704580202) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 696403) (lf 62129856897103)) (node (node (lf 10773132750418740527108) (lf 14228570196) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 140200551833775) (lf 122610245001371) (lf 9445818464106941382832)) (node (node (lf 102816082665643) (lf 17047519358) (lf 102816082665643) (lf 102816082665643)) (lf 8412634141899923931268) (lf 123710025212065) (lf 1157564758318907584))) (node (node (node (lf 148439304618000) (lf 1106053) (lf 148439304618000) (lf 148439304618000)) (lf 8855301943827497320592) (lf 15906480325) (lf 8855486620552901755048)) (node (node (lf 6241624093) (lf 14227767313) (lf 6241624093) (lf 6241624093)) (lf 1548349) (lf 14564368581) (lf 132507192090799)) (node (node (lf 56628003266595) (lf 128655343566906) (lf 56628003266595) (lf 56628003266595)) (lf 106115691389089) (lf 53332555767837) (lf 991351)) (node (lf 4094009387) (lf 1035937878814244998) (lf 9445746397715736690848) (lf 3260685)))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 128107668971721) (lf 4353900032388126785574)) (node (node (lf 10403094675) (lf 14630821978) (lf 10403094675) (lf 10403094675)) (lf 12752191671) (lf 14966972615) (lf 1071986469458493610)) (node (node (lf 4362346525) (lf 102265856147496) (lf 4362346525) (lf 4362346525)) (lf 106115557138605) (lf 66526963769429) (lf 62129856946257)) (node (node (lf 3837174995301750325284) (lf 131954818023496) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 5570601027) (lf 8523620447) (lf 69826438225983))) (node (node (node (lf 1613957) (lf 3227973) (lf 1613957) (lf 1613957)) (lf 12819226791) (lf 129206375243971) (lf 66527500755017)) (node (node (lf 466953) (lf 1187975) (lf 466953) (lf 466953)) (lf 101717107974313) (lf 123709085573321) (lf 132507057823949)) (node (node (lf 6644080675) (lf 116560312827956) (lf 6644080675) (lf 6644080675)) (lf 106115691405471) (lf 1794139) (lf 141303419347177)) (node (node (lf 128105521225897) (lf 136354072559706) (lf 128105521225897) (lf 128105521225897)) (lf 11953868503918561476612) (lf 1144037465621479582) (lf 141304358969569))) (node (node (node (lf 1286289) (lf 3342687) (lf 1286289) (lf 1286289)) (lf 97318524526761) (lf 7315529805) (lf 128108608430249)) (node (node (lf 837756402579759250) (lf 11274616849) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064487963) (lf 680003) (lf 69826438324327)) (node (node (lf 99517413531813) (lf 15436529766) (lf 99517413531813) (lf 99517413531813)) (lf 9371810785588483047582) (lf 120960977551514) (lf 811059)) (node (node (lf 129205167038635) (lf 139653412798566) (lf 129205167038635) (lf 129205167038635)) (lf 1630279) (lf 123710025113761) (lf 3195139))) (node (node (node (lf 1302663) (lf 1187973) (lf 1302663) (lf 1302663)) (lf 3959840803) (lf 5436465227) (lf 1925227)) (node (node (lf 14832345243) (lf 15033171985) (lf 14832345243) (lf 14832345243)) (lf 33539064504349) (lf 14295802005) (lf 140203907735759)) (node (node (lf 100616656707747) (lf 109964048269376) (lf 100616656707747) (lf 100616656707747)) (lf 141300197744801) (lf 6241820701) (lf 2039929)) (node (lf 7315267629) (lf 44535120453701) (lf 6913024035) (lf 3211535)))) (node (node (node (node (lf 1335443) (lf 3244331) (lf 1335443) (lf 1335443)) (lf 4228243499) (lf 8560262138234951729288) (lf 131407277777063)) (node (node (lf 5704491029) (lf 1867909) (lf 5704491029) (lf 5704491029)) (lf 1515577) (lf 1712209) (lf 7584194667)) (node (node (lf 106113677910173) (lf 119858042454056) (lf 106113677910173) (lf 106113677910173)) (lf 851282596235411612) (lf 8120901717) (lf 508967238281003056)) (node (node (lf 97318121824421) (lf 123159530176596) (lf 97318121824421) (lf 97318121824421)) (lf 5570650179) (lf 69825364451407) (lf 572022031244836926))) (node (node (node (lf 1122313) (lf 3195211) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 129207314800843) (lf 66528037642281)) (node (node (lf 50031738724379) (lf 12483354682) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297257) (lf 132505178579145) (lf 1080994218401956012)) (node (node (lf 11208532131) (lf 126455917625396) (lf 11208532131) (lf 11208532131)) (lf 140200686117047) (lf 423388948615282762) (lf 141303419347121)) (node (node (lf 8560118005452542083208) (lf 128657893703776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111747289283) (lf 53332690051105) (lf 141304358772929))) (node (node (node (lf 1679493) (lf 3342701) (lf 1679493) (lf 1679493)) (lf 132503030849705) (lf 14027432139) (lf 136904835899561)) (node (node (lf 1946378261) (lf 1490961) (lf 1946378261) (lf 1946378261)) (lf 105016045559963) (lf 51132995624981) (lf 69826438324271)) (node (node (lf 8412490009117514285188) (lf 17047142526) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356260897) (lf 6510321755) (lf 2040021)) (node (node (lf 129205167022243) (lf 136355548954736) (lf 129205167022243) (lf 129205167022243)) (lf 6912794691) (lf 123709890896033) (lf 3326211))) (node (node (node (lf 1695903) (lf 12080685108) (lf 1695903) (lf 1695903)) (lf 29140480991253) (lf 6375989323) (lf 59930565173323)) (node (node (lf 12684861589) (lf 15435874321) (lf 12684861589) (lf 12684861589)) (lf 35738221977645) (lf 531476438982475846) (lf 131407411994799)) (node (node (lf 127005875314855) (lf 15302393920) (lf 127005875314855) (lf 127005875314855)) (lf 106115557105825) (lf 123709890977949) (lf 16712016057)) (node (lf 11879686315) (lf 3837319128084159971336) (lf 130307766132933) (lf 3326223)))) (node (node (node (node (lf 1089541) (lf 3277117) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 58829979623499) (lf 130857454854310)) (node (node (lf 117108525670547) (lf 15704563818) (lf 117108525670547) (lf 117108525670547)) (lf 3825639465) (lf 53331750395977) (lf 7584194637)) (node (node (lf 864779649745649808) (lf 128654135607336) (lf 864779649745649808) (lf 864779649745649808)) (lf 69823350956091) (lf 8120901705) (lf 132507192107241)) (node (node (lf 101716705222823) (lf 131955623329876) (lf 101716705222823) (lf 101716705222823)) (lf 13624713411) (lf 140202833862875) (lf 140203773386943))) (node (node (node (lf 900799099506311300) (lf 3342673) (lf 900799099506311300) (lf 900799099506311300)) (lf 35737416605737) (lf 1053962173398221003) (lf 136904835916005)) (node (node (lf 120407194837147) (lf 14630838362) (lf 120407194837147) (lf 120407194837147)) (lf 864792845495992488) (lf 8855378520966094717072) (lf 62129856929895)) (node (node (lf 1351717) (lf 139650057355316) (lf 1351717) (lf 1351717)) (lf 105015911309471) (lf 423388398255423514) (lf 9445818464107210014928)) (node (node (lf 58827831894059) (lf 15436906598) (lf 58827831894059) (lf 58827831894059)) (lf 125907840344261) (lf 436900846807679008) (lf 141303419248833))) (node (node (node (lf 918828892453732484) (lf 3252619) (lf 918828892453732484) (lf 918828892453732484)) (lf 132504104607917) (lf 14027432133) (lf 132506789159081)) (node (node (lf 4093911069) (lf 12885426193) (lf 4093911069) (lf 4093911069)) (lf 104466222637210) (lf 396363501956268052) (lf 110621361578709332567638062)) (node (node (lf 1368103) (lf 119859250413626) (lf 1368103) (lf 1368103)) (lf 292768064398032928) (lf 6241869901) (lf 1745077)) (node (lf 1053944578930204834) (lf 127007083520195) (lf 9445746397716005191888) (lf 3326217))) (node (node (node (lf 139273) (lf 12483338298) (lf 139273) (lf 139273)) (lf 252230719546621972) (lf 7449862223) (lf 495455339819909162)) (node (node (lf 10805829787) (lf 16107044881) (lf 10805829787) (lf 10805829787)) (lf 4094074925) (lf 8120901717) (lf 140203773452463)) (node (node (lf 127005875364007) (lf 136352327729216) (lf 127005875364007) (lf 127005875364007)) (lf 9445602264933595545776) (lf 123709890928797) (lf 7315628093)) (node (lf 11879686309) (lf 119311039013063) (lf 15906676933) (lf 3211553))))) (node (node (node (node (node (lf 141841429446660) (lf 3309861) (lf 141841429446660) (lf 141841429446660)) (lf 15906349229) (lf 128107132035269) (lf 61029808136231)) (node (node (lf 1319057) (lf 14227767301) (lf 1319057) (lf 1319057)) (lf 846777897163456660) (lf 13893198023) (lf 131407411765419)) (node (node (lf 14966841503) (lf 17046839422) (lf 14966841503) (lf 14966841503)) (lf 106115557187741) (lf 8120901705) (lf 9372026984762097385646)) (node (node (lf 26940786663433) (lf 15302459464) (lf 26940786663433) (lf 26940786663433)) (lf 1597507) (lf 53332690034767) (lf 7248511036))) (node (node (node (lf 1122437) (lf 3350935) (lf 1122437) (lf 1122437)) (lf 11745452199) (lf 120410416455883) (lf 66528037642343)) (node (node (lf 172041) (lf 17046683653) (lf 172041) (lf 172041)) (lf 8120705081) (lf 101553901283135817486237712) (lf 132507057873069)) (node (node (lf 2617548835) (lf 102266661453876) (lf 2617548835) (lf 2617548835)) (lf 1432213954964701230) (lf 136354476007636) (lf 132507192074449)) (node (node (lf 128105521160357) (lf 126458467762266) (lf 128105521160357) (lf 128105521160357)) (lf 46734412128323) (lf 140202699612319) (lf 1153061708313116862))) (node (node (node (lf 630813) (lf 3162463) (lf 630813) (lf 630813)) (lf 91882494582086001678942224) (lf 7315497035) (lf 132506789404841)) (node (node (lf 120407194820755) (lf 16107233392) (lf 120407194820755) (lf 120407194820755)) (lf 34638710399027) (lf 6107603027) (lf 62129856897071)) (node (node (lf 95119098552483) (lf 14631223386) (lf 95119098552483) (lf 95119098552483)) (lf 140200551833759) (lf 122060556427466) (lf 9445818463007429755056)) (node (node (lf 129204361732267) (lf 128658296356966) (lf 129204361732267) (lf 129204361732267)) (lf 8412670170696942895236) (lf 141302345490649) (lf 1157561459784024256))) (node (node (node (lf 1302673) (lf 139269) (lf 1302673) (lf 1302673)) (lf 8855301943827497287824) (lf 15906611405) (lf 9150634525732254580904)) (node (node (lf 10805813403) (lf 14228267092) (lf 10805813403) (lf 10805813403)) (lf 35738222026805) (lf 14564368533) (lf 140203907735783)) (node (node (lf 1324083581899038754) (lf 131953878499386) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 141300197744825) (lf 6510321741) (lf 8523800679)) (node (lf 7315234859) (lf 1035941177416278150) (lf 9445746396616225063072) (lf 3293453)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 8560262142083443769540) (lf 4353927054535982366758)) (node (node (lf 10335977619) (lf 15033171973) (lf 10335977619) (lf 10335977619)) (lf 12349530278) (lf 16040714439) (lf 129758144315562)) (node (node (lf 53330676293661) (lf 105564391079976) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138589) (lf 6510288981) (lf 62129856946225)) (node (node (lf 3837174991453258285064) (lf 136352864600136) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 6644342851) (lf 69825498701903) (lf 69826908110942))) (node (node (node (lf 1122439) (lf 3342661) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 129207314784459) (lf 66527500754985)) (node (node (lf 2214764553) (lf 11275395112) (lf 2214764553) (lf 2214764553)) (lf 136901614297269) (lf 132505178595529) (lf 132507057823917)) (node (node (lf 2886000675) (lf 119858847760436) (lf 2886000675) (lf 2886000675)) (lf 140200686117051) (lf 52233044189259) (lf 132507057856721)) (node (node (lf 6789194545579406164104) (lf 139652607492186) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 112713432342723) (lf 1144037465621381278) (lf 141304358969537))) (node (node (node (lf 1679505) (lf 3178861) (lf 1679505) (lf 1679505)) (lf 106114751783085) (lf 6241755205) (lf 136905372803301)) (node (node (lf 981871590655615122) (lf 11275477032) (lf 981871590655615122) (lf 981871590655615122)) (lf 279256166205636650) (lf 6107586627) (lf 61030076833871)) (node (node (lf 125905692598437) (lf 15704965226) (lf 125905692598437) (lf 125905692598437)) (lf 9371806279240076607646) (lf 122060489179290) (lf 679987)) (node (node (lf 102816082649251) (lf 131957099724906) (lf 102816082649251) (lf 102816082649251)) (lf 4899528771) (lf 141302345490593) (lf 3219847))) (node (node (node (lf 1433735) (lf 11274616837) (lf 1433735) (lf 1433735)) (lf 1482805) (lf 5436465223) (lf 61030211084387)) (node (node (lf 10805813397) (lf 15033573472) (lf 10805813397) (lf 10805813397)) (lf 4094124085) (lf 990910679573102740) (lf 140203907735727)) (node (node (lf 127004935774371) (lf 116561118134336) (lf 127004935774371) (lf 127004935774371)) (lf 106115557171377) (lf 105180088500219139439820828) (lf 17249018089)) (node (lf 4094009381) (lf 48933166964805) (lf 7181459523) (lf 3244303)))) (node (node (node (node (lf 1597587) (lf 3309867) (lf 1597587) (lf 1597587)) (lf 7449468971) (lf 8560262142083443769480) (lf 128108608413863)) (node (node (lf 5704687637) (lf 15435874309) (lf 5704687637) (lf 5704687637)) (lf 35737953542185) (lf 53331750412361) (lf 62129722712141)) (node (node (lf 123705863954589) (lf 123156577386536) (lf 123705863954589) (lf 123705863954589)) (lf 864795044384964764) (lf 66526963769417) (lf 508967238280806448)) (node (node (lf 101716168335525) (lf 15302557780) (lf 101716168335525) (lf 101716168335525)) (lf 6644392003) (lf 8523604047) (lf 141304358887647))) (node (node (node (lf 4899282953) (lf 3342667) (lf 4899282953) (lf 4899282953)) (lf 35737416622121) (lf 129207314768067) (lf 62129453998121)) (node (node (lf 155035032059931) (lf 12886007872) (lf 155035032059931) (lf 155035032059931)) (lf 106115288703145) (lf 132506252353741) (lf 1067481769849749676)) (node (node (lf 11476967587) (lf 128654940913716) (lf 11476967587) (lf 11476967587)) (lf 140200686117039) (lf 423388948615282714) (lf 132507057660081)) (node (node (lf 8560118009301034123400) (lf 131956428636256) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907840311491) (lf 53332555735073) (lf 141303956250849))) (node (node (node (lf 1417373) (lf 3285391) (lf 1417373) (lf 1417373)) (lf 132504104607919) (lf 13758980293) (lf 128108474212521)) (node (node (lf 4093878299) (lf 1491089) (lf 4093878299) (lf 4093878299)) (lf 103916399583387) (lf 51132995510293) (lf 69826438291535)) (node (node (lf 8412526037914533249156) (lf 105565599039546) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738221944865) (lf 51133398294605) (lf 2039989)) (node (node (lf 837765199746654370) (lf 139654083887216) (lf 837765199746654370) (lf 837765199746654370)) (lf 6912860231) (lf 141302345474209) (lf 3350935))) (node (node (node (lf 1695919) (lf 1490949) (lf 1695919) (lf 1695919)) (lf 33538661720085) (lf 7449731147) (lf 59930565173291)) (node (node (lf 14832345237) (lf 15436226662) (lf 14832345237) (lf 14832345237)) (lf 4362575925) (lf 1777753) (lf 140203773485263)) (node (node (lf 100617059360931) (lf 126456722931776) (lf 100617059360931) (lf 100617059360931)) (lf 141300197728433) (lf 121510733455565) (lf 16711884985)) (node (lf 11611234469) (lf 3837319128084159954952) (lf 15638241477) (lf 3162395)))) (node (node (node (node (lf 73733) (lf 3162431) (lf 73733) (lf 73733)) (lf 11879702699) (lf 58829979607107) (lf 1071984270166769830)) (node (node (lf 810733704834072708) (lf 16107044869) (lf 810733704834072708) (lf 810733704834072708)) (lf 66524279119913) (lf 62127843418185) (lf 7584194605)) (node (node (lf 1008894837821505680) (lf 131952670539816) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 69823350956079) (lf 123709622493385) (lf 141303419363565)) (node (node (lf 97318121824393) (lf 136353669906516) (lf 97318121824393) (lf 97318121824393)) (lf 13624729795) (lf 123710025195679) (lf 140754603065566))) (node (node (node (lf 237585) (lf 3178845) (lf 237585) (lf 237585)) (lf 62125695672361) (lf 1053962173398212802) (lf 128108608659657)) (node (node (lf 102814874558611) (lf 15033491552) (lf 102814874558611) (lf 102814874558611)) (lf 1116994424628740264) (lf 8855446076609906966672) (lf 69826572574827)) (node (node (lf 29139809902627) (lf 12483739706) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866551) (lf 122610379350219) (lf 9445818464107210014896)) (node (node (lf 58827831861283) (lf 15705342058) (lf 58827831861283) (lf 58827831861283)) (lf 125908377215173) (lf 436899747296051232) (lf 1157564758855909600))) (node (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (lf 132504104607913) (lf 14832771277) (lf 136904835670185)) (node (node (lf 6241394717) (lf 12886089792) (lf 6241394717) (lf 6241394717)) (lf 855787295844155546) (lf 414377900465750036) (lf 132507192090855)) (node (node (lf 25841275035683) (lf 123157785346106) (lf 25841275035683) (lf 25841275035683)) (lf 292766964886405152) (lf 6241869853) (lf 136354744402100)) (node (lf 1053944579064422562) (lf 127007486189767) (lf 8302034753247350751392) (lf 3178765))) (node (node (node (lf 270353) (lf 12885426181) (lf 270353) (lf 270353)) (lf 270245118056103956) (lf 14027448523) (lf 486447590205374506)) (node (node (lf 12819112095) (lf 16107315312) (lf 12819112095) (lf 12819112095)) (lf 4094074909) (lf 729173) (lf 9372026984762366017742)) (node (node (lf 6715398561535624495238) (lf 139650862661696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9445602264933595545760) (lf 995415378645057692) (lf 884828)) (node (lf 12685025453) (lf 128107132035271) (lf 15369543845) (lf 3277089))))) (node (node (node (node (node (lf 1204357) (lf 3162407) (lf 1204357) (lf 1204357)) (lf 8707709976289488486564) (lf 128107668906181) (lf 4353927054535982596166)) (node (node (lf 1450129) (lf 14228168788) (lf 1450129) (lf 1450129)) (lf 105015777091751) (lf 14966972619) (lf 130857723322570)) (node (node (lf 999903581619609754) (lf 98967321215016) (lf 999903581619609754) (lf 999903581619609754)) (lf 103916399665325) (lf 729161) (lf 9372022478413690945710)) (node (node (lf 57727649128487) (lf 126457259802696) (lf 57727649128487) (lf 57727649128487)) (lf 4765294659) (lf 69825498701915) (lf 7248511036))) (node (node (node (lf 1220741) (lf 3178821) (lf 1220741) (lf 1220741)) (lf 12819226795) (lf 129206509478091) (lf 62129454243913)) (node (node (lf 466965) (lf 17046741118) (lf 466965) (lf 466965)) (lf 8120639529) (lf 101553901350691461298487312) (lf 130307900350669)) (node (node (lf 2885984291) (lf 105565196386356) (lf 2885984291) (lf 2885984291)) (lf 106115691405495) (lf 136354006204616) (lf 141303419363505)) (node (node (lf 128104447385737) (lf 128657491050586) (lf 128104447385737) (lf 128104447385737)) (lf 46734412161093) (lf 1144037465621479630) (lf 140203706269886))) (node (node (node (lf 630829) (lf 3211615) (lf 630829) (lf 630829)) (lf 91882494649641645491191824) (lf 5436448837) (lf 136904835915977)) (node (node (lf 120409073901723) (lf 16644104312) (lf 120409073901723) (lf 120409073901723)) (lf 34638710399019) (lf 5704933443) (lf 69826572574799)) (node (node (lf 99517145063587) (lf 15033876576) (lf 99517145063587) (lf 99517145063587)) (lf 7084410014100092207262) (lf 122060556427418) (lf 974899)) (node (node (lf 102815948431523) (lf 131956831289446) (lf 102815948431523) (lf 102815948431523)) (lf 8412670172895966150788) (lf 123710025179297) (lf 3162371))) (node (node (node (lf 1433745) (lf 1187845) (lf 1433745) (lf 1433745)) (lf 3959857203) (lf 8707854109071898132676) (lf 9150666052579047833768)) (node (node (lf 10537361557) (lf 14630469649) (lf 10537361557) (lf 10537361557)) (lf 4362575931) (lf 14832804037) (lf 132507192058063)) (node (node (lf 1324114368627269666) (lf 136351925076026) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 106115691323553) (lf 6510321693) (lf 1040503)) (node (lf 3288703013) (lf 1035941177349128326) (lf 7181492323) (lf 3326221)))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 7969930299079227113608) (lf 4353927053985891008550)) (node (node (lf 1220629) (lf 15033475168) (lf 1220629) (lf 1220629)) (lf 104465954168998) (lf 16040845519) (lf 130857655943338)) (node (node (lf 6510092321) (lf 109962437656616) (lf 6510092321) (lf 6510092321)) (lf 864795044787683500) (lf 66526426865737) (lf 62129722695729)) (node (node (lf 3837174995301750325256) (lf 139651399532616) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 5033746499) (lf 6376087631) (lf 69826908110910))) (node (node (node (lf 1368199) (lf 3162439) (lf 1368199) (lf 1368199)) (lf 16040583343) (lf 120410416439491) (lf 57731273269289)) (node (node (lf 396347555681828872) (lf 12080701492) (lf 396347555681828872) (lf 396347555681828872)) (lf 106115288719529) (lf 132506252353743) (lf 1080994218402152652)) (node (node (lf 3422871587) (lf 123157382692916) (lf 3422871587) (lf 3422871587)) (lf 106115691372719) (lf 52233044189211) (lf 132507057856689)) (node (node (lf 8560118009301034123428) (lf 15302656096) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 117111478853827) (lf 1144036915530023070) (lf 141304358904033))) (node (node (node (lf 1286277) (lf 3195245) (lf 1286277) (lf 1286277)) (lf 132503030849709) (lf 7315497029) (lf 132506789388489)) (node (node (lf 1286173) (lf 12080021521) (lf 1286173) (lf 1286173)) (lf 279256166205636634) (lf 1744981) (lf 61030076833839)) (node (node (lf 125906229469349) (lf 16107618416) (lf 125906229469349) (lf 125906229469349)) (lf 1581121) (lf 1810525) (lf 64877763379250)) (node (node (lf 129204361715875) (lf 136355146301546) (lf 129204361715875) (lf 129204361715875)) (lf 5302198343) (lf 123709890961569) (lf 3227907))) (node (node (node (lf 1695879) (lf 11275378728) (lf 1695879) (lf 1695879)) (lf 33538661834789) (lf 6376005711) (lf 61030211084363)) (node (node (lf 12684894365) (lf 1867793) (lf 12684894365) (lf 12684894365)) (lf 4094124077) (lf 6376022087) (lf 140203773485287)) (node (node (lf 100617059377319) (lf 119859653066816) (lf 100617059377319) (lf 100617059377319)) (lf 106115557171361) (lf 123709890978005) (lf 17249018041)) (node (lf 7315234853) (lf 3837319128084159971396) (lf 7181459491) (lf 3260687)))) (node (node (node (node (lf 1597603) (lf 3211569) (lf 1597603) (lf 1597603)) (lf 4228243495) (lf 8560262142083443753096) (lf 131407143297191)) (node (node (lf 46732801187861) (lf 15436128358) (lf 46732801187861) (lf 46732801187861)) (lf 4362543157) (lf 62127843434569) (lf 7315742797)) (node (node (lf 123708011454623) (lf 15302197288) (lf 123708011454623) (lf 123708011454623)) (lf 1564735) (lf 6510288969) (lf 508967238012370992)) (node (node (lf 92919941079177) (lf 126458065109076) (lf 92919941079177) (lf 92919941079177)) (lf 3615931174303144902723) (lf 12913288357932669026382) (lf 141304358887615))) (node (node (node (lf 9740205152083120300036) (lf 3178833) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 62125695688745) (lf 981897982156300482) (lf 66527500509225)) (node (node (lf 155037179543579) (lf 13422878792) (lf 155037179543579) (lf 155037179543579)) (lf 136902151184565) (lf 132506252353737) (lf 1080994217999302828)) (node (node (lf 11476983971) (lf 131953475846196) (lf 11476983971) (lf 11476983971)) (lf 140200686117023) (lf 423388948615217178) (lf 141303419314385)) (node (node (lf 8560118009301034107016) (lf 136354475212896) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377182403) (lf 436900847076180048) (lf 141303956250817))) (node (node (node (lf 1679517) (lf 3309935) (lf 1679517) (lf 1679517)) (lf 106114751766697) (lf 14832738507) (lf 136905372803273)) (node (node (lf 6241361947) (lf 12482723857) (lf 6241361947) (lf 6241361947)) (lf 105015911211163) (lf 414379549934633028) (lf 69826438291503)) (node (node (lf 8412526040113556504708) (lf 109963645616186) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 292768064666533936) (lf 6241869909) (lf 1876181)) (node (node (lf 1053937981860438178) (lf 139654620758136) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12027736546106405347394) (lf 141302345441489) (lf 3211529))) (node (node (node (lf 927837191354318982) (lf 1491077) (lf 927837191354318982) (lf 927837191354318982)) (lf 270246767524986916) (lf 6375989319) (lf 495455339820105802)) (node (node (lf 14832607389) (lf 15704342545) (lf 14832607389) (lf 14832607389)) (lf 4362575917) (lf 6510288981) (lf 140203773485231)) (node (node (lf 127005338427555) (lf 128655746220096) (lf 127005338427555) (lf 127005338427555)) (lf 141300197695649) (lf 121510733455517) (lf 141303956185273)) (node (lf 12684992683) (lf 114912455614661) (lf 15638241445) (lf 3195163)))) (node (node (node (node (lf 172037) (lf 3211583) (lf 172037) (lf 172037)) (lf 11879702695) (lf 12175256455500821782594) (lf 127558852591782)) (node (node (lf 954848892909928580) (lf 16107217008) (lf 954848892909928580) (lf 954848892909928580)) (lf 8120639541) (lf 62128917192781) (lf 13429734148749316948012)) (node (node (lf 1008911880453079184) (lf 136350717116456) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 69823216705583) (lf 136904298930389) (lf 132507192107217)) (node (node (lf 128104984289447) (lf 139652204838996) (lf 128104984289447) (lf 128104984289447)) (lf 111063963566275) (lf 140202833862863) (lf 140754603065534))) (node (node (node (lf 368657) (lf 3195229) (lf 368657) (lf 368657)) (lf 62126769446957) (lf 1679437) (lf 128108608659625)) (node (node (lf 120407060603027) (lf 1867911) (lf 120407060603027) (lf 120407060603027)) (lf 1116998273120780456) (lf 8855446076609906933904) (lf 62129856929871)) (node (node (lf 29140078370853) (lf 12886392896) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866543) (lf 122610379350171) (lf 8892402629997261095088)) (node (node (lf 10994520702001000833058) (lf 16107995248) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377247941) (lf 123710025212113) (lf 1157564758855909568))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (lf 7084346957107568115856) (lf 15906513101) (lf 9150666052579048063176)) (node (node (lf 4093878293) (lf 13422362641) (lf 4093878293) (lf 4093878293)) (lf 103366643761306) (lf 414379549934518292) (lf 140203907735787)) (node (node (lf 56627600613411) (lf 15302344762) (lf 56627600613411) (lf 56627600613411)) (lf 141300197744829) (lf 53332555767885) (lf 8523817079)) (node (lf 1417261) (lf 127007486173379) (lf 9445746397716005191840) (lf 3195149))) (node (node (node (lf 401425) (lf 12885991488) (lf 401425) (lf 401425)) (lf 270246767524872212) (lf 14027448519) (lf 495454789460115498)) (node (node (lf 14966595743) (lf 16643981329) (lf 14966595743) (lf 14966595743)) (lf 95507501207548606221221916) (lf 6510288969) (lf 9372026984762366017710)) (node (node (lf 8486285992611741450374) (lf 116561655005256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9445602264933595480224) (lf 1008927826794610844) (lf 884796)) (node (lf 15906250925) (lf 114912455614601) (lf 1062977070777794724) (lf 3326241))))))
set_option maxRecDepth 524288 in
private def p2444671 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eb64b182e712ed2eae22f84b8954300bc5504ba98dda2e9e19f879e974b094c376874297470d143d04ba184ce24f25cfc8c700ed2e761cd843897371e9c3ce832d0f892e661338276972f1da42794b958b72028c59f4b9384821c625a9c08901060f2c1e88b52972300d41f94b8f82f20a425c6c6ef0f392e2e2a7877c97131ae434448ab8112020c4558069082a105c1d783e6970f043c1ac4b5b89fe2d6a025c04b11e12e163608606809b1d8c3b389010f562412025c04b009a1d5c2be4b838a1213ca581c4c91605294e044808314a52e0618d878e96ff1b043c64b7d8c9e1d123f6c7ed00c52dee2f7874e96f319444664b778d261df25b6c01501922d0a5a9c40f11c12cb65b68b5311ba2cb45bb4b7396e623325bbc8d116ee2d4c46e8b6d0a9e2dd446c832d010e02142e08b5706fd2dde5b6854f00d201942d4853f11aa23445ba88d916ae2a9a5bac2ed0f012dce57a88f496a72d4c2a78afb0eb623425b8c33d0f3d2dbe32788f096db2d4c03480650b5a15bc2d74b6b8e0a1a1a5b4c6910ef92d9e17388d896cb1aec5b1c5e70c0d2d8625085150b6d0d4e1a985b896bf14645a64b5d812a09ea5adc4a10b6d2d662898afc96a716042a7806900ca2d6448285af0ece14fc5a988dd0f221e0418b831b05c60b6c46c4b59809a012c2bf859b0af92d563b484c316052d4e5aa88e516a624042a784fb010e021459f88d5012a2344154838316af0b8c3c04b55809a012c2e0857e96a723942a7875511a22d4627e8b0e969f09040c74b4d821e16e25a5c2410e252d2626184d68fd31af43c647c98f921fa403147dd8092107c41887dc968f05e43104b4582f2187a5a1c4390a992d064728b3f8986136259ec4390a952cee365860696731af459bc767163d2cd6250871896671b2c3044b318996282a597c4c7140d2cb655688d49427284c0314b2b89421c42594c09104f129f604a8a7c964f043c2dd47cd87a2182a3e5c7cd0f952c9619e829096470a64590c26705ca09da58fc58b0f192c76261858b09e52c6e04a827e9633192c30c4b1782e60a4258ac7dd00912c4e1498a1c962305cc5764b0f89862bf2586c5610ef92c2e3ab88e496132be44804b078d721e32582c8e50eae23c2581c3d109e52c062618afd15ff23443ac88f095fb025426c4afb85ea1e0257cc75111e12bde03186d90fe2212442b483190ba20c2188c39b08aa0f1a187c31100aa0c3a558c4b515612bd61578af382e606d2578c6e915df05dc30d4aed855e0a22575c79d0f420cdc5184ae988ca1ad2573c46107812b9623083c695c726fc4c28635122d2b86374874295bf0a6c56ec035015d2b6e244847d0e852b6619a87a58dda1e9256bc6eb095a1d0a56ac3330f412b4e1ee861895a316043c84acf8dca1cea566c6430c3506360ad818c959713ec5404ac98e8a088c39d4a47804600743158a46958f056c1464ac58dbe28ba561c06306421fbc42a8820949f293c54088850eae2242560c7630bce18945004ab78192023254ec46f15392a1615a8a8494db0ad4536484590ba211253bc023003a18c455b47f38046007c53b47d580c61f543f94abf85da0b3a55ec4c90b0614d255dc31705152ae63b286d50f192ade25083f4956b03241704ab38d56016a558c6ab0e892abe19382da955b0ccc5374aab864e0a2a554c1730c352a9e19e82da949f142427e8a4f11412a9637c879c954705cc5324aa1845601da54fc58d0b762a76238878c8c1f1b2c30747f590ba1fd254dc10506952a663c8847b0f1d2a5e03180b70fd61fde42f87f6952b162c3c84a938b162a463b38790951f0ac41454a8d8042007c13d4a8b862e1e42544c4f308f21e32543c6c70f192a1612e838095070acc1454a818046007c53e4a7f8bce182253ec4c309b529ee156828a94f30b9c3c04a778ac2137a53ac6e50f3d29ce19689fa94e3161c3c84a6f85520a2a536c25d070529ae159828c94d310d42a64a678ade151a532c2ab0519298e360878e94c319544484a5f8aa61e0252ec3170521202e42d880a94b7008400f826704f52966154828c94af0ccc1484a558c9e294e1de841694a30f54279847b0c0d293e3a98884949b0f2c2794a4b804200740c84a498bce1d3a523c3d107e129163b484c90b1e0f542794a438ea22242520c2ad051928fe13382ed04ed28f61c48441083e0ea4418885d104d28c62468a3094771bec24680769473074c3474a3782da192430f4a358dba1a3a519c75f0f1d28c61178076945f1ea43ce4a2d8d7626c2515c4590a9528a604a892e93df27bc0024a2781720b6a512c0eb05b5288e064854694430d0416d4a1f8dbe1e7a3e5c7cb0009287604a8278942b056c50a4a1b867e0b8250cc6890d1e081422c805a942f08ac09c4a158522251a509c7eb14230124507c7cd0fbd283635d860894171f243e38004941310d43464a07800a01243e3885d0fb9280e50187e8940b07e416c4a0390ba20da500c3d10c0d27fe21989fd8b4615124fdc30105b527e617a877e93ef1da430349f587b227ce217839e93e30b5c2a349ef80c61f2c42f87ea93db1fac03149eb87361a1a4f4c1730c3d279e4998625126d279614c893e93c7265c312899a93c31404282898293bf24fc14c892293bb27044dd8625137d276e28089ae93b3276427d8501132527664ce84f7136d) (q (ReplayFast.packedGroup 6 0x16da644c5ed190f13343a7449b893616da642c10906fd320e120835685d30ba409f8276905f06440c7812502cd209e4178826990320c458a4c7f898631f62a88c7b89ee2bf263ccc79132613e44c14c7989ee13fc4bf4c77846a284a63ac3d1172d31ce120829506ad31c624683e098df18ec30c4c6d846e284a635c3b7073d31a611b871698cf0c7c5094c6586362a4a631c08100fa16ea630c60918bf05840af89ee98bb26bc62dc583134523a64748011001a003c41f4c5989fa140c4c94005875200144164c5784ce1d3a629cc530169034606880b498ab1d9c4e14c538fee27b2628c9ed101e1082627cc4f05460a644834c4f921a0a744934c4d989a162c2c889a0989b26e42c189ac985730ac49e4c4b838a1a2a624c9b70aa626aa623c1d31565311624f84991425310e153890898830a9c01a8190987f03fc08e4c3d845208b409c4c3b82ee188261cc1d3180a1a2261bcc050d0d30d603a84870d1e07e40ea4c338c861862618c481097d30be24583e69667179c3b28b32985b1d944a54c2b977a1e42614c94f184f1fa44a64c2593a227544e58c238d7619da610c1030195232646489be8b57123c38280710b59169e2d580730b4d307e037806b0b593076391872b0d0d145e4f089b70a2e263260dc3b9081d22ee28488ba945b28b44d94bdb8c662702464c6931379231e4d78553134522c659685751161231613081ff118707cc34448c18a02222a45fcb75126122f630d8621080219a245dc503136d009e013802b09d922e64978501127122de02b80ca916b00c4017862091671a1c0fc86b6915b04d445648b18a7a15dc0fc805a915f10d41cf41f98d0e07e434742a1821e0a841ae48ad83ea054244fc4f916a9183e3b2860e8033227c00c48a9910e22d2451c87f1165225e43b88b09117223c4574873914622b2435c8a71151218644d886090bf220c42f485d90e6217242dc89710b521564498854909f21bc427484990f6212241fc88b107d01de4358076906721a4419402d804a00b2412c01b1049218e0148bda8073009401c403b804a00ea01bc07b006d01de43180768023004403b400f801e01da006c00d00ed00664628018916b22e400c48b3916a0062458c8b1003122be45e8018915b231c00c48a991920062430c8c30031217e45b801890bb22bc00c485b9182006242ac8bf0031213e4568018909322cc00c483f91760062419c8a9003101b6036801880d701ac00c403180620062017c02f003100b60168018904b218400c406f80de0062024c8250091001641280048fff20943ff47db904a1f6a031c84900c51f8e42a87e28fa721543e947d190aa1f423e7c85b0f9d200e42d88028fb3216c3ec481d90be213a408c85f107d203e42f8832900f217c40847f190ba20723f7c85d101d1f9e42e880680c71fc403147e38fde018a024c7e700911f863f080488fa71f8c02440058fa600123e8c7d100091f3e3e78004953f1d7c54f4a518ed22942531c75f14c52ece0188bb2979f1d7c5e74aeb80622baa3e3c0210f8d2b0635d8ac08c1f179c3074bb180622ec256cc7b115b129de28a8a76948f14145234a3b806228ea123c07f048d091603f8244849301fc124411180fa0442121c07f0485050e0108142828300840a043a980460ea251ec02314790eae01183aa8947020425144a78102129a252c081094900de00e803697b707d45ed4bab81122eaa573c02b15cd2b960158ae4897f022425f43e780620f9a1f0c03107c10f8e01883e287cb00c41f243c580560f12260c089098112e604484b8897b022425e44bb811212ea04ec0270139027e013809e84c3021c130425f810e097a132c08704c9046e042811a823f021408f4039805a00e2090c085024100ee016803a823b021408e4a31806228c20c0c02f030105f6017817c878300ac1e040a1804e0282131c08704c50566014815882ff00bc0bf43c780560f1a1e1c02b07850f2601583c882af00a40ab41538052054a0aac02902a905460148150979702145e54b9d88aa2e72188c02b06211f1e2f485eb000a05043e3885d1001306607b857f182f016418a4c1588661512609c4330d19304629385da981f10cc3434c0d891e12043a14c0b8e7a120c3a24bf588661bc434347eb886612423efcbf90da2018c3f5885f0fbe2fd434c8697009130260e18230980f040c16d4c058d461a9402d4c0383960b62600c1f903ad2ffe1e88b6297fb04242de4bfb83de09da5fcc56717ef0bf43c04bf58efe1df417e82fb0aca01225f9c09105fa09e25f8c0e104f11f9602488490fc92fbe2c88bed899213ca5f5c6930efd2fa62a989908bb317643a24be78e7a117c3a14be581fe0e025f1c11906fd2f862a7854497bf154c5bb4a0f8486012450788169057216c4154bd382762f4a414c85f10512f765e3894297b704d40ab4bd9826e0b625ebc5530ef92f5637787a697a71a442ff4bd18d961e32501c4a51406018a5e7c5870f192f360e982d8979703ec072811c97930b8c3bf4bc7855e2aaa5e2c4c913212f0e3dd84b70e852ace17082d901d22862358c6ad15651abe35780590d6120be42e882e978305cc1444bbf8f1e2ef618d893e97771d9c4a94bb98ece272a5dbc58312592ed62b3878101b616e25d9c3e108fe123439f4bb1867628c21afc37106be0a225d7c4f71691) (ReplayFast.packedGroup 6 0x63a6b6c4c90a0a2dd4279878d01c2156c1e883cf1ad9366614b8a1c9b2f130c4884d958bd21d3a6c9c3f907320f0a6c8c39d090a0f826c7c4c30e9d36363c687e90d8227126c5c08100fe1c5a6c4c31f1b0f1b243c74b2d9b0e02140448b2d0bc9361e04280890bc536162518d83809220ea6afccab140d22e614e829512f51f0e04a84da874b0e946af893b125e22e43e1858b0f6e359a6c0c4ff07a235fe303874909e51f0e6af893b125e162c3e14d7d9aea35e458a8d7b8aca1a6c3be4d798ace35c617887809aa313fc6a8849b14251f0e6af893b11720e946b887c29aef2ed424d8b149aeb0bbc6b9c69d0efd35c63c88317151e248a45ccd5f127624bc2c588b89adf07bc3bf4d6d863e1f54633885905de1b646b5c6990efd22e649888cf10e224bc45c8bb51a6215846b4c7571255359e64689269acb17ac0af86089ac70e6c22a83c29abf08544dc8cd71a2535761e883ee8fb31f643f0449f893e113c3884cfd898a135a67dc5ed0f9d33961e68d5a826304c467e421599f60854672899299db099c6b04a958fca2054176826719d9085610a8cfb19ae2442526c4c31499085654a83a519f635743c88cd70536357c5fc88850429357618d8d5d19ae25b26b0c29b143935763db858b1ab9357e471850d8ac2143469e4d5d97f20bb45ba877f0aca158444288e313361a746a6ca8718cd33b651f8ced1a99356e26584f29ab308f434e87129aaf007c010827c9aab06e435c86c9038220543f2868911ed31160408c449a9b0b4409e81c09a4b13243a74d1f898613ca68bc31b1a130b946394d0788fe12f2682cc210a9533ee3a98a9499e71d5c4b94ce99a9a151254acce9123e0a6c4db8a9519ae267254ac9b7123e2a5468289aa99d333cc44688eb122a34942958cfb132633a418f8ca299e70a7c6798d07152533ce66b8d1f19e63414684899099e7345c66b8cf29a3f347c2c38d1d152b133c6798a949a3f133c3c88cf31a3d354e27f8d5189422d6c06e85ba8d2b127434a87109a9f00d41f8418d831a0a426a6c1030a95352e2dd84490b71339e31b803519cd35260bd86209a8f1f2c265874f07230e442794d458c3226ea6a1c0e717e3022c04e42eb84ce0baa54bc267152d0bae1758bf09a8311445084d3f827a09ea594c26705d62ca269ec08100fa16f269dc1b90d1134e614e8caa9a6f0bbc3bf81e5059931a63648c689a6b0c7c4f64d33892a0f3c1f94ce7953a11e41f943a599ce24ec1d28d2d125534c63c8831f0f021df42db8cb905de34be2258a129a5b1d5c4984d2b88a612e2694c2e7170d0e9648383a51a43318449c4cc791a20034008800f10b931863a88930874b24bc2b0850b0f021df453c8cb905c60bbc178892715261a442858561119e21c41618317063e27b450883a50d361a5c225844f126e24d42db85bd09ae1e2c0848749198e0dfc091825b04aa075434486dd126618b46304be98ac22fa2673cce71a423492693c2cf0a5e1e42692c9a1135e1d5c4c98d238aae2dd2690cce71a2e347e6828d1d8eae268a68dc751132934664cb86c11335345e66b89911a0b154c5ba4ce799ce34146894d158b1227b2689c99f1a1f1d5c4e14d0599ce34146874d1184ce0bb45ba877f08a20ba45f988418ada1f4c4204d0f932633ee3ab89ae9087114413382ed0ada20f442187f519f60122682cd0515293436007884e9a17003c43942158b1a2dd42b282e9142208544f64d0991c62214295899d053a099c1768b7517f20b3c2b28cec9a0b339c68289111a121d4c48f449b8aca126a684c29f1a0f21b4465831f05da2dd45fc877f173215940f7858b14221f943c689ed10a21f7c363869e9a0b339c14d8cf29a07096c3a24d018d96272267fc75311c533f633a81c099f707946504cf9877a17fa679ccf311c61d5c4774cf3949e14ac6794cf78eae270267ac68903723282679cb750aca2fe418f826705da2e641748ced027a28443f282d113da20542c681c10fbe1e32678cb9905d233be09e8a0699db0ba43e987f9016d08563c7826705da08541664ceb95321f245ba85690ad60ba458a4ce984ce0bb43bf82cd0f1e1a4433881b90d721a244d94ce799ae339648a8ce38536338613382ed1439337e3a889ae951316545444cdd8b2a2ae266dc4f7161d328e14e826705da2dd43bf8c91173232ac13c8451027a134c58a87e10f9e1d3c3fa87ef0bda328a66cc1c105a1335e2b08b749973163465c4cd18f9233444f64cd5926e1b044994cd3926a1af449b4cd1962a0e943e54ccf88f213ca666c0a3153d332e36589b299931fdc05b4cc7898e1f2a662c13703a9330e03d807f032133060588546997f083c10c818a9927142c6494cbd871a1d3a65dc0b1059d324e3e487ed13da2c5464987cf074b131c1d284d699732a742db4a97859e2a5c1664cb78d8225d265ac9bf0d7a26f2659c9770d7a25e2658c7130e2208dc6224caf83921a22656c09504f932ae13382eb012e09e2654c011001a00ba653c035031d32963fb880719470704650c0b705a1327e01a83f4993b056c1484a97842a2a5a64dc4871739326626284d70a661e443c6844108ea319a64bc6dd0c3132564d886c11369324e2b1855f1421324614e82e984ce0ba2597c13d027e2cba647c4c71415323618d8790991723cc50943ed8c6e26121f5c3ed07d6))) (q (ReplayFast.packedGroup 6 0x8942f38dec9aab1e9c39187a0831b002c00480070eae221c261875910ba35540c6888f1bc7158463d4d55801600240038de3109e1d444398757110e399472c885b0ec21c243ac885d10ee21a400d831706660c9c4538d5510f506363dd800b000e002472c885b0ea221cc6f1884f0c5a1d5c44384fb1cca1d843ac885d10ee395c44183d10522056c0bf821f0c1606343a58d609caf002c0048e5900a200ac0128029096e193c20885ff07ce1a4435080751cad39960058009000e1d44439875910ba0a6414e88a31bc621ba731c83f1cc3025471e4e5f867a1e9a72ec0070012002c3ac885d0d2227e272cc00b0012001c3ac885d005600a431c85ff0d2239644fc887e9cb30024003800b0eb22174014802b0c7217fc34888771cb2396e1938deb10f539660048029005618e42ff86a10d22014472c86e91cad39660048029005617fc348887700a2186c0bd8e5783ae39563bf8e53800e0024005875910ba0b8c17682d910913946115817e9c9f05ec148418d85c621dc1bf8109006a02bc13a818c9c9b132c4f74e4b82fe0a42723c7b11c8d392664e86089bc721dc15786511bc5391e199879e9c87085c7214e45825e049413b4e4384160d5a720c3a3140d38fe2ab87809c7b13142ab84d885e70904250871683cf0bcc13b81e706ad38ee17182da9c731b7c3e24e2f85c638ba71bc56115f538d60e882e09c67200c0a04e31844a1a22717c2db109138b6117834a9437074450d4e2b8aae2bea714c2f506ad389e0eb82de99df04fc6774e258f5e1e72711c595079e13ca710c6bd0f1d387e17a8a1c9c3b1edc32b87789c3705f430d4e1982fa188270bc54f0f01385636887c89c272a742514e11890a1882707c2fb1ae5383601580290ca217fa705c5690ef938261c4841e90370d8c2ef42ff8fa6206c17f4e01818e38042a64e078b4a1512702c00b00a61a0421c4e03818e151a700c68505c137fe18082d89bfb0a7c50e4dfb888e11245a440d99bf20d6406e80d9167d37e607180df167d37de2ca8a869beb04440574df384a208c26f8c59b0f4137be2c18b5a9bdb1a244304deb85da1dfa6f4c16f065e0a3a6f3c1d10d1137963b188729bc70094014825d036d06ce0288025005206cc0db821f04c5378636087129bbf15a450349f787a2179c4fb4d078826341c20b4ddd8c8e0f826edc7ad1145376619687ad0f41375e62f860a9bab04042a64dd3890e152a6e8c101068d171e090811b0b8e03f43d049f78d7627da6e7c6a90d4e016a6e6c05700aa1ad26e5c76907a218bc3054dc98cae105a6e3c3d307aa27ba6e2c0c10a95370e26184fd0f85370625b84149b7f0e641f34dbd85b607dc1704dbb81f61772108c211025a06fa6dcc2410c661c5a6dac2f902160d726c2c77f0efa0be417b84491b0936ce3a582769b6303fc08d4d6d867a0b626abc8ed001e00344454d118a8e153407b845700b533ae15682889947284452a4b2985da09e252ac47713d928360b982b3036522e62f38a0c9087164c55c402799c6290c38483a5004e210c17682670b620a6c4ca851d1aae0ba413c89c111de26146518d6d1a21210e17682670b620a6c3ab899d11c622146488ca316ea1dfc5948a3f0f1a210c09e8cea8bf71b7430d40278636290c1d28027117225ec18d897310fa25b446d88dd0b6200e452a896b0a3632446d8402794860e942fd875d0f762cb417682670b620a6c01c80271aae0ba44e088ef1b662612013c7bb165a0bb425b8b750efe153c34885db0bca009c2c08119022e1e3435c874104aa096c02d83b9183613b4245800d013917ee3dd8b2d0b621d5c4ce8885110e00e42fd8c911b6917ee3dd8b2d096e193c20b85fb07761d1412d805b023217946dbc54f16e936d614d899d11c625fc6d9c51b1b63328c3c68b751a22339c6ce4daf8a222b7a1fac08100f60fd446f4dad8b261e326d5c4b50bc936a61cc83c09b4f144c5874da5898a2d626d1c591134536862628534993f146c64f4d4784b61d0252ac4b714a933ae28484c909e6351c23c8d34848f091c0c54cd989961d3a521c167148532665ba8d750ad215ac5088d89153227b20f0c12703c20702053c0a704f9290e5218751122d290e48f829f14852a56095814094870bb41338a43143a2442521c757122d059e0b38a9514860a6c69c8d4d149e3262521cceb152a353469c8a4319b135561768b750efe15a42b582e90fca214434f8267194933ae3c88a95053633aa6a6c7531a3533ae6758d398ea223ba675c2ed0efe1a6c5ba8d7514860bac6a64a958ea226fa0b3ca9502cd33662ca8da0993336246754a9599322a544e08a9505da099c3ab8d6113392a561768267053a18cc5ba877f1aea355c13b8d8905d61a4434d8693027a2a541668d550f1d2a56175826705da355c3c58d8b162a2a543f7852f19b1329616686710f1d328e5ba82ed0efe114414e82eb063e319c2c98ca3108532661768267193235844cd4c998eae26fa0b3cc990f220a6c18f878d0fd21b046d188ef02ce1d5c6524c9993a626fc3ab899b0f2223ec44e84fb063e324469c8ca30aae32626d1c6c705d2099c54682ed16ea1dfc175869b18cd36865ba8d751b3f15ac2b48c669b3b156c2ae8c66994b348c4714167947e04f41748d9d02ce202413382ed16ea0bac6524d9d80f601fc47f8d9b8c66) (q (ReplayFast.packedGroup 6 0x1e443c686b904361cfc47e86c716f21a6c4f688e51bf22842025c54f0096019c03280690b1623b42b788e50eb22c3c6634b798a9e012c2b788ed0b162d82529ca5311e12d4e04480850b02162c2ee88ec94a722ac47a8089010618f45298415082e23941e583a109861d8c044808509e616042c588ed0bba153c26b48ab8ec602240418eb51d663adc4788b5311c222ac47284c309e60f2c20a864f16fe23f25a9c089010e01e443383d118ea35fc3a484cb0d721b0436586d50c1623f447c86a118be2de439f48ab8c0222ac32783bd11fa2d4c3608d7e9d6f13ec5824eb39d663ad63008089010601a4311862b1d622382759c58b11da019403380690b2223a40428581011217742b788e5098613ec2a785950ec601e443384d707422d4c26c877d0f02037c22781f1142227b436b860d042e28ca758c4151b7e105a757c3e7073a1a1a406c80d02c93ab6343848d073d3aae1938eab01ce27ea755c75900aa0c9c154828505120b6416d813701ca054c0c983789d53097439e4e51851a39441454ea78eca1e3a752c1d30d193a8e183830900b5285e3408203142e2aca750c33f0dee1e9a74fc1d105b208bc3444d87841a361a74ec77d0f021a6c1788b149d3708bc1a680730e053a662838c7498a7119407b805a899b13343e7453b8a7614cc06b8c529d2f12dc28e85da9d2b1914749c1710c353a4617682fb06421fc458a4495893616dc2dc849501b6284a747c94d16ee253a746c3370f413a2e37d8e89866a1e7a743c8d5001e003400888969d0b1e04741c5b306b13a063c78a99041e27b273fc4b70f76179273dc61b1cf6186273ec3db006139ee1ed8179006139e602488530d3d374e6e985469cef13dc73ac10d0ac616e2739c6bb1269356e11f8a129a230e1c6ad4007800e34426e7c0071b9d32a60038ca89873001c61c4c47800e311a036c00700d930de0038c369163001c458406b800e01aa037c00700dd00be003802e8063001c01848b5800e22d2358c0070d612ace0038ab2980b001c602405b800e016a50cc007143139c607b80eb05b939be23183c29cdb16443c64e6b8c96187a734c7630e9d399e22a8436983f001c60f4e6581d2032a731c6b90c4139760ee82069cb707d40ea4e55800e395272cc0f10239395e23789ec9cab1ae436088b510b51e1e17a87869ca729441e98e4188460e5a718c4b70c861042717c2af064e2f02712c007005e099c44b8b25109138361998aec9c0b148470e4ded8cb21de26f3c6f31bcd3796377879e99331d8c2c88c8c854308ec1504bfd8b221fa252ac71f0bc128363228aa8914f1dec26c489b8d72056c30d48938992160c279488f89262ff2443c59b1c49220e3ad82c090ff0be42ae878090ef0bf4048827e831b06340bf4869822e0e02131c56116a106ce0ea8688831b08b4718405386fa0de439c87bc80a309a45054007800e224a027c33d051500ae257873a80531d343e140258b221e4200dc5611691002e370868680131924506400780160024003875110e61d5c4438513004a002c00480070eae221c3ac885d009e014c039801b107e03342ab8b751c5e1e0200dc05300ea01443ab88870866006c3be854f0ac215142cc888e80370024003800b0eb221740c680190366014c03a805110ee0bf42198e0f04c6056c434802b003600a4348869b0bfe1a1c3f086230d72184c42d86090bd221ee2f587ce90ef10cc3c0877f0a9e1a443b0c54500ef123c3434051804a002c0048007031a0064028889b03ae1a4c72a405380160024003875110e6063400c81b30eb2217402988a71c1e1d84451826302b61d5c443887710d2006c43f856b0ad2284443d8077041205ec42d86250d82183452a878c90f7001c00580090eae221c2ab883f0ac2223c2a788a7036600940c6875910ba21dc2ce8547018e21ec14582af148521fe004800b000e098c0128757110e1d6442e8b750f0221241718e5305b6089403b80c71cc5014e004800b000e1d5c443875910ba014c587476180160024003875910ba1d84453805315f521be37a85a30f4d014e13180250eae221c0038009001621dc01580530052153c2b08557111e20fc2cd87a70a8a08b424484391c0a0a2c37785ff034205fa3b0c051009e1d641a7831504c600940058009000e063400c8757110e2174434802b003600a44fc8afb1c1e1a4434d856b0aae17fc58a883f0ec20c6c18e88490f920b6c16c8469018e089403b4263804a0a4443b41b38016002400387511bc900960058009000e1d444398763062e002c00480070ea221cc0c680190eb22174437888310fe0a6417a80251906213a012c05104c621dc012802903660a1c0d842638442098a441c029005621bc2ff869100160024003875910ba396c43b486f862e002c0048007031a00643ab88870eb2217443b886900361d844518333064e229c64c887a8ec3002c00480070ea221cc0c680190eb2217414c82f506ae090443786551106002c00480070ea221cc3ab88870a1e063400c875910ba0bd414c8357047e03643ab88870986002c00480070ea221cc287875910ba0a64434801b012a387c58784db04d215a4720418d80160024003875110e61d6443b802b0052396442d8761031a21fc72e85ff1c1a188c327888307a237b4160828c9bdb002c003800910b6056c0bf822d0c16) (ReplayFast.packedGroup 6 0x32a2748cbe90ef91dbe3b7828a96770bd4748402784da009a10ac26d04291bfe3b28b3a8dfb1bf403a86fe9d230bf474840278306009a014c513005136063b48d809dbf099c5944b2f80422cba10ac789042935fe3b48d7e95131d9c5444e1f854a387a645c89519153b763af878c9db70a5c70f4e238ece388a699c4ff1a6530d62478c34988318dc6204b3b8bce2cea76cc62713ed3a9e3658ea69d2b1ba474a4ed789f62cfa012c7670049395e0408e569dab1bbc3104de9855e37a2098c1e5026133161128cc49cb704d472d4ed3882611fc20b4ecf8ea226ea766c04b001e0034008885a9d971d444b94da78096003c006801111452b4e5698d829477012c37c8a3b1542187a6c1c04b001a004400788b49ab7185c1484aa180962a82654c00f1951333e09d83a10bfd2dbe2f68cf096cf35943e78b538bd20f4c3034b4185522406199828891e315845d748ed8bd6282a387cd870e1d239634c86971425012e478804b11da1d5c472856109861d445a08900965b1aec3884b1d8c1a17a462f4b0f8ac2369a543c75f0b1a2a1a584ca111cad2c162b08b0e9603163455c4aff83da07a40c54af983a61a22566c16b051127a62a182da848b0d641ae820d048924161ac835d1422083440b824491fb1b7c3d888f9865a1e7a47ac525081d23763728acc91b31ae459b48d5862e1e3a468c767163923366e48dbf0829219e0f581f106b9212e228844b0b7920de0bc815902711f5e170813705211c3e364871686ab03741ac43518992164463a420f8aba156c508404b80962c12044c6b9010f0c5c519408585f201e62b5878080d315a41d384d680cf08e46ad40658d3a08fc389404f8a661df420c86910d0d012e025804f120a01942c08089010a17842a788d50f420ccc0334065809e241402584fd0112021446a80650bc2153c58788d10f422ab4033c33d1b050196027890509fa019c03280690b362d4c4748b0f1b4238fc46880b105c62ab45538d82809f012c59684cf0112021c0428767009e23f403c85e10b021e3435c8743041e2dbc293420f8c9a23c203cc4cf00962cb457c8527009e01e447e40838d7228ca03cc54f0112021c3be869116de1d12027caff09fa130c3b38a8900960224042807910ce2c3c707854f0ad615a450885e113da1604364878c80972c2402582a511ba020c46a404b80962352026c7d51096165a025c4fd0ed6019403380691602155c47485690ad6153c02684c3099e0224042807910ce020c46e8ecf0e96012c5448ccf120a1ebc2cd88fd0bba211c2938a110fc21f5c027820f0efe0d5c34983171d9a23e2107cccf05ea1dec46887151daa11bc279404f87d21d2c12088cd006e013c3bf870f041e23c441b83cb0caa27a2027c35106aa013a107c6930e1e23c447c86070caa23d43778aa8809f13f40578359012a0b9c46888d90556013a025c4fd010623743b5806500ce01a4580855711d215a42b5854f009a130c2678089010a01e4433804b0f5e166c47e85dd0a4e0fa44238a11041d211e17b8d72841f0194033806911d2166c3c485b100f220e442389ed0946165c11c84f30796083c6dc8717119a188c31289e993d223d2107c6b904361e9c1ab833d16cd012e04188dd0ed6019403380691602155c474854f099e01e448287bf009617142938ed71da63b2c4f68a3311ea083c35c864306ae39ec1738a2311b13b5e04188dd160215a42b5807900ce0194433806914220bdc3bf81ef11e21d6458d8cc6906f1d2c43386070c120f4c09787ce81071dac58085690ad6013426184fd099e16c403c88670f761ecc47e890500962a2429383e901063b5c36489ed0f92284441b869d1c261dfc0f487189daf16c476b869d0efe07a43894ed780f2219c5b9c049142220ec4f68e131b0e1c5a041c0870106188c312863316e53b561ea846d11ea36e455188cc999f11ec6674ed380f20c744f64ed18bd21f3a767ce1f15fd3b3648088fd0f4e1ae437788f50c4a3922765c07919ba27b4764c31d0dae28ca580c4fd16012d0628984d9012a2d02763c6910efd3b16173877e9d870bdc1ab4ec188de11ec3884ebf886a151275ec63f13d12876120835c80530a7c0148a1c9d7707ac1ab4eb9852206841454eb781920b7a75ac2af05153ace299866f0f19360e46e8a7911b12de66c184a496a7019c03280690ac2155c476859b11d12c2e2828c7494a715845bb48e18192152a455c581113d08de14f8b9882bb2f640be404b8a121d8c52988e100962d4c672404b8096188c45588f511e218fc46682a70c7223f452988e10ec6019c0328069046e2d4c5bc815d198e02545854b799d662d4e02588ab11ea23c431c88fd14a623845a9854f16f223945878b418eb2234211bc04b115623d4478863911fa294c4708b410096188c45588f511e218fc46682a70c7223f452988e10ec6019c032886700d23acc0ae8cc71a7e1f3a0aec80b11aa219c01a87cf02ba20bc12088dd151629ba0aec23702ba063a69fc2691a7d3ace45588f5009623c431f88cd054e1d8c52988e1115623d402588f10c7223f4543863f119a188c03c80350fda1b2411b8793042e063a5a0cb530a9e2de45a0404b91e21d8c45588f500962d4c3c686b916a61d5c47284c309e60f2c30c404b94a623843b18089010e01e4433854f0efa1e0434881f10096)))) (q (q (ReplayFast.packedGroup 6 0x2d27efc2ed17d53f7640c82449fb705bc1484fd986860d140084f7f8df23dfa76fc0951dbe25527ebc2f506b13f56770861e9fa705cc7e8c2af05193f3e006801110d53f362478105045e003a7e5c331154229627e4c7430e7607fc12f4fc790061f827e2c6e50f621e8a7e1c4351ec92f061558bc09f8303bc08d4fbf8d261c4a7dec54f19813eee1558ef49f73186c0bd8ad29f6f11fc1f04fb584be2eca7d9c17b06860a227d8c7c50f393d6e2ce8f5a9f5f1b8c129873e9f5b0ae41bd837d04ae03c402d4e158da638527d5c3370f3d3ea60b9828c86a714042c585610f020d4c5494e818e721cac103430d861a0c2c02d4d418a8e1514060842d00b507ae17a8e2906b227e457d81eb1d0203746a04b87854a2e1a7d3c1f919893e9615980389f470a9449f4fa1854a25da6d8c5e51b62176a7cfc6330e2131c630d8c710c3d367617682671a4e2dd23afc2c90cf1083e3af8d89041e36742c9c6c70b263b726cecd751b3a1f2474e420f9b1235d454c87c913da083c74e4f9d8072103a0e7c1cf001d3e6e310861b0c7a0f827ccc6fb0f3d3e5e39b85de9f2b0c14181805a9f2718f45694f91864e0a2275dc1f11d753e3e0e382d89f1b1b84371800c942f245c31689ba8097012c50b4c538096314a003c04b000d373e0258dce9873012c61c4c478096311a61bc04b186d003e025800e801b012c006401180960042358c04b0d612ec60258bb09567012c5594c0580963012575c04b15d500e602580388077012c01d4a31809628c202dc04b00b528660258a189f1707c417f4f8998c23e1e49c875913813e1602582d905b6072c060805a9f07113c3f04f818c861b9c7bfc3dd0c393df60258ca9001a004400780310c393dee02585770aea016a7bcc4c90b0631d27bbc20102ad342e02580111a152e7e02585a30b4a2e7a7bac79f1ee73b841484f718bbe178c22e84ba9d47012c7514f6f840a080c1424f6d8ac22d627b5c3170f4d295638e8a549a1b012c0088d0c980f0cfc16c82290f4d15ee0828c068af3012c2bc857b00b53da627f8c749ecf15d42a54f658d1a1a1c11481d49ec7012c007800d002221227b0c22703a937b615c87b71bd93d76242839d086d10c600b843103ad3d6e025842d00b615cc05d85469eaf192430d4f558df61e9a1b4cf4b18c224e4785893b0ebe0c5c3c8858106d21a443be854f1eaa12142a28f5a9eab318449c8f0b12760c5c5198f55126a3a9c49983690d7218642f889309eab3c2c49d83690d221df42a78c6112721d7c18b87910b023d2c7ae8c1512590da663089391e1624ec18b8a330d723d2c1b489350d0e10cc7ad43699e1624ec18b8f5b1262318449c8f0b12760c5c51986bd126e3a9c499875f0f22160435c8f4b0eae18e430c83dd07be121423f8bb30a8a1cec7ab83690f813d4634989349e973d446968f0b12760c5c63089391eba24b47b1875d14661df435c854f1eaa04046638aa1044e3d2c3448f6119a53d8e3488f5d125a24bc6968c6112723c2c49d875f062e28cc3c886b90b023d8449b8693126a1a241138f63198d3d8663089391e1624ec3af83170f2216046968f5d125a24bc7b08f6382023d5c2a34f6198c224e4785893b062e28cc35c8d2d0eba331c55082270d1224d475389331ebf18e430d4f5d9e1624ec18b80249eb700944964f598c7a186a7a5cf4b0be2186c4994f559eaa151a7abc04b18c224e449584fb1e1624ec18b8025125a1d7c46788710a9e15cc2b88b4900b6077c519877d15321e042278df9162a01243e488530d921b4c34f4f5598c224e4785893b0ebe0c5c5684f5381820b7a7a8cf0b12763d3e18b8a929e9b072c3444f4b9e1624ec18b8ea7126a318449c86a114c624da7a4c6cb12693d1e0828f458202151a7a0c7bb1d513c4615289269e173c444938f0b1e1a3d042d1892d12623d0e3ab892b05ce38fa7a0c923068a0d0c6634f0d9e1a24dc491833d068a0ccc1a18925198e249c7628a790d26153c498893513fe1d5c496855712553cf617b823f06ad3c367868f3c9e7f158453c4f3d8f3a1ec449387af125e24c43ab892b0ac229e47854f3b816a14e279cc6eb0f393cde32d87449e5f056c7974f3581ea0232513c07100aa097c195836d144d23364668f33809606a401c4f3188fa34aa797c29112453cb63b8876d0bb53cae1588f29820a0a2a793c1f304bd3c9602585cb023230143a04f238c823c7a790c17b0c3531863aa8c609e3f041430d861909162a826f9c1331be6056278ec20105b13c6e0258435085a0304064805b142e01b278cc4f918e92bde3c8878d0a66086c23a8af69e2f155c3be4f1596ee24d2789c43507c138760258657096e148470e85db057200e46e4841507322b92788c33312453c3637686eb1e1a331a787c45708713c361a289229e17249419e89229e13130c4954f078a9a151407580ca9e0b01542bf4f0392622bec4b94f01932e24cc4d88e3712e939ce49b8e7312653bfe5f489930aae268277ec1cd05b13bee77c854d0a8a03ac22e857e9df311f422984bc9def0c442a6854501d611842bf4ef582de0a22779c04b03a22aca778c1cb1ddf03cc18a4eed85220a2c15982e1026e05fa775c3431dcd3ba637a879c9dcf1bdc3cf44f789ee2d52772c22f0e013b8e348868711913b861168ca89db73b6c49f4ca98096) (q (ReplayFast.packedGroup 6 0x8bc115833f067240f42a249e593ca254281ec7930b02188484748b7a13e0c446e98317216a40f484a88b70a8a166485886470cba40c485bc755210142d618889fd2167152c45bc011001a22dc1e350b18b0242be81d90ad8ec61d9c4eb50ab8ec627243b289d6a13f0c442a585450b020c5c84f90a721560cbc842507f811641fa855c3110a9615148538071212a160403a83172156191c82bd057138542ae188854b212a101c2a290930f7e16b42f290a981ca046a853c59b214542966f5893ca14723244ca90a1961a26ba84fc071212a088411790930e82190c32b83170f32414c3b1858120754276464877ea13701c484cc0750b59425e4c4850f133142561e283c9002a22da849c40508b60f2241bc45b0e811e4e1fc8399078907660ec8f47001e416c3c98753106d42464b982f51261423e6169058906f20dc0ec8f47001e0cfc5ce85450b020ce418b895320361e4241bc1d91e8e003c1138aa1106e17e409c4837a0b61e4c3a98836a0fb09044b948378f2601c411582270272004c0ec8b9d1e0e41f441b83171ff6032c02a875b02b206942c090530ec60a3482c508d8232016a83ec22f20fa0fe461d507d80e2005c00983c300ae032c7fd4f4b91921dfc4af82ed126120de82d81d905a61e4c18b8ffb01621d6c83e8f4a8f27076400b88370f2617e47e6908b001e031c0828549173a10b40e983c10d1218f43278704a11708ac844c1cd02713f3619f8341001d1e4e41b81d9002e0c441e283f90a8a04147e6800f18761e4a843c581210b2eec82c4793820a003c19c833f0b023a9418b903112a641443c948378bea20da839c7910f1e41143609046a0bb259c6fe8958a0b708bc1138688906f005c1e3831100ae20da616cc2d12a541563dd8740a0a741544eb4fd19d8a25f2786d03120a6270a41bc8371ba704140808548906f004c82d42d3868a0d0c00741d985a641747869073080e10141de81d908661a1c7e6854483b301cc03a834d0692004c6e980cb00aa03940ec875b06d220dc84285991fa142162ee8fd1a062270c7e89083842a257a41bc64b106d42061d2895e9fa305ac7e8507f81ce032a839c5f520e541ee81886230ca60e944ab896912c2412c4b1507380e60b4c00b80130786015c0658dd28f9b40c44e587cd131d3c3682e82d30b4615146e98425016241cc1de875b20f63c3283ecba1157e257a83dc31720f3257c83bc267157d41d64648deb12bd41ce00b85f5078541c649989351db224a282ec5f520b90dae2ed836b0bb941be4e4891f12f6273c836c2410d763efa835c4c3128541a6261899aa0cf26642f38996a0cb0ccc7d8506393322ccc4cb50618986256282fc7630ed22722816d02d1329417616980730622004c00b83c700ae416e065854aa07b0c442a542d38bea40f43a982d2a0b31e444a9504d937a26ec4c2904b87a21bfa169c2d3062e413482c85811386412c322905797721e42825d059090e3a94169904d0b32270c240848f0b020c5c82b83272095415e03a80172092016482b505985a6413400b8545084a10cc82bc3c30c86270c5dc831720a541564e78ea71391414e828878e9a0334044e75051937a1b2c4dd504f8f5e176a826c33d129140f61698017207a195c32683c4a07b17d481e502b933e40ac4dc503d85a6005c1e38311078a016422d865b00ea0c5c2a285810b32168c2479049064e40f2825cbbb0f21412612f87c10e8140664d889c9132e2c3c49942d385a61d4c80c4d8d937e270c5dc8d8ca08f162c4d8504593aa162c4da501985a61d4480c50418c1a0f444c4501985a6406400b83c706220f1402c845b07f2191c32e904120292ee63b28bb8a08726f42f389baa0831664752854b05ae41043aa8158a08301d409c8181064e40fe8108c6085a717d4169503993a6273c4ce8a53136d40c63b48bb8a057158426b50159d4a1bf424842d3a032005c6e99031084a150c23e83c3080e0b4c2ed85dd06d64052169d0191ba60b5c1699031090a1094060805b091240ac82050358b1626da815c317206a40aa818d0311ba60b4c06082d720321514245848f20720ee402d903f208319840a28207033e04e281fc581062e40ae815813902f240f65dd903b8f22270a81cc65f0cd205b4310503187420c4481850378ac2251a81ac9c32067162c4d750318a8a40be2cc9028a05b15844d75029a0522652815c1330c4140a64ec801b135d406680c875120321d4c2d1902786221512812c769129540662fa9018a04724bc49b893514a624aa80cd0190b461514244879ca043232480fc9f90efa25b480ec56112e1406e3b18950a033168c1968073002e1f142a2842508fa0c441e18dd30a3a030480bc11b0bb940563b687bea02717d41e3501188b60f02807c293051a3a1a806c449108130de02d842d186d402e34486a3180a40267518f52a00f155c4d2500580ae0164189414f829e0ad4142500382c240063678608848f057c1234fcf801e3f3a6d5c7bb1b553ffe22d84610bc93ff612e864503693fee6e98b9d0a953fe63a0873b043a07cc328825e9fef13242c1850109e53fd630c86210c7e05f27f9c14b05093fc631f861a9fdf02cc5034c838546320a7f6c7b10f3d3fae1a285a10f4d3fa63498b4a99632fe47078cb09fcf040c170857b03ee075a7f2c3431ee93f8e58a8fe18fea) (ReplayFast.packedGroup 6 0x89481e512f82ea08c40dc895f1262099c87a82d0a25b0e843ad8ae522570c442a2859b205142ce0ec90b31ac60f0c1e2866500ae01642308f6713fa381c0658013001a076c376912984a64456118816f129142ce32186e51ac60f0c1e2879f0f4e015c02c8f670e7216942d180cb002600340ed8f0d8462304e0bd894883b317d40ec44e989d21b0435e89c489d3271c36589cc83b3076427384e9222a304c78681d908c2153c85983c889231664248512788c2139c1e34f0d8bea3c32892c2270442081a891c9cf16ee274a890c69312f1389e19c8e269e1b13a488a8c1303b2153c786836a98270e6c346905b13d60b5c2a681051825447e04f8284a23b265456889c0a2370cfc2d180109e1b3c3427381d8a177072c3464f0d83b211841e4864309d244541cd83992126446c18b90bb0a9a0b5c5048f0ca17713a488a839b0732424c85d911b867e0d0400885a30dd6124288cc6510cb60f0a858c105216144560ec84e722291fae2d186f50fd5445e36f8688a22b0764889c5f515c9444682d81cb221f1a2434684330e0944364a68693129d41b64e7891f1392274c836897aa2171aec5a544e98bea13a2568c4c315a1442629e8687091e1c12883c96716ea24e2882ca7912d90d2600a84350691440e4908d61127544062b9805aa18b43f4862877ca1f7266487d899ea1fb2dd478acf15126d0d9685690cd06ca290c49590fd125143fe5ba892286cb25644ab84f906c943f627c8b48a1f73a9c4cb434d80e60d3287cd071126d43de4c18d5d13610d964ac906109ad0d8e1b183650bc543be09c806c997725644cf8a4312552b4627d84d689d307645688cbb020a14f487784e913d6304e247801089d32b440ec8cbb0a7a43bc08290f71ef6304c274856f0a7e43e43cd88b0a1f3023460f50f795ca005c61a8010997707642738cba98270724609800ea1eb0bb41738926a1e7257c53c897295a307642738ad0a1e342b4840434d80ea0d32876c0112197003c84f50b180e604045ce854c9ba72d244ca4ad183b211841e48ae521260c442a7831715a2374c85890b38cae0daa6e9c1d919770c44572801506930d242a64ad1802a0d242a7854d020a1e643cd85a3002208843a0836b91921df21a4c0eb0202032a0ecc5f5219643b47a38349197642cc875836b03b20c5c6e983af10d61d9c5684dd39ac6374a865cf47069232ec859833d219532ee7a3834906d6076475f8a231a8215140e58d6321e21a24435806d00de0c5c35c8cbb1466342a878c1d906d60d245118ebf00da01bc7a3833d1d0d43b61a4836b0622374e34682d70a9532ee32b86470e090d262fa8348982b0034685876321d92a4660a800c869342cc0ec836b1ba63d1c65d875b0ea6138c1b48349152230d40064349869a0d242a28433215a2a847b18fcf051a0abc40d8214952316040ec836b1ba63d1c65d831721e20ebc548886aa1e3358c2a580cb00aa3d9265dd0b303b20dac6e98f47062e27fc7b18011001a1d6c1b48e2505da32ec3cd868903720b3265dccbb0a8d42ce82d836a9ba70c446e990ef216630d42a250b3862242ca877c22f0d0d0dae2fa836aa1db2b4443550579446415c2a250eb801a121c47050e9939e26344e490e78bce1b2c5004d4f931e24844e583d11a9d4396753896104ce0bb46528deaa1c7437c4a950e18f0215844cc8beb1335437e4918a43127943762618b0aa1b71c0c6c150d985da435e1338dfca1ab141427d897ea1a743244cf4cd399a624ea40dc36510350f0622a839b078143464b389d7148624e2867c78f219b25a44e889d51fbe24ea865c5a31d0d432627c898ea18f263c5aa89caa18b258c3498964a187274434989d4a17b25ac4ba8ed912f142be2f38d8ea11f0e944b4508785ca37f252dca5b10f142164bb8ea712e9420e4cf896912fa24ec4eb905984ce387a45bc075068d0dae45b836b03b23fec06490570a8a16047a3831720b2421419f908ea0b30cf48415057973a0e6c037436b916e416485e905706d6420e2c083170ea642ba1b5d08306d6101c861436b8a8a2e7423e836aa1070c5c841903120e6270a841d0830c8e430a841d0ad12be15146b1864b0eb60e927a4cf491265415e7a3905920ae0d34843858117760c5c81d5057a0ae42f482c88b71e8e0c5c1978753210616042cc90c51f9d420e45b90bd20ae1eec74b90c2a0af416445b83172106160482b85810c8242ba862d0ad0f21420e84186572187358c2a25083938642b43ad83690a8a420c32d8d62a1830fe483a50bd916e1d4c85e50bf8d9625d285ecf4720b20d2484390bb8b020c5c857508780ea2e742a2507587320f8282cc8b703b23fec08090590b461e6c3cc859b210e41d485ac011213f003442a507584420d0c3a0875b20ea248a843c40508b612e282cc8b71ff607642a28b9d08aa12241cd8075078601bc0ee80bf00b61d6c3ce8f4b207b1ce432d87b102aa0c3c103502782aa081a45bd03d116e076418b909f20b2409c85a90869c33192470c50b9801a006285ad0b5204e0c446e98327217200442cc903ea1730f14323865d1ca31dcc7285059916e40f485a909f0622374c84983170cae196432083c50792004402c8545091e1604818876d0e82097c1939058a16b427c18883172162151284fc3111ba60cf4847c9fd1d0d40f645b8311062e))) (q (q (ReplayFast.packedGroup 6 0x46ae4a891a99282253c4a58ac11299469e36f87a29abb25044a384a11ab946963ca837ea33b250463a894a9abb25046ae894aa2e317743d990a8a2df26cc45c89b0a14f1a24853908d80aa02fc03681d4a0fb318c475505d973a2c7c2d187a29ecb41744924dbba0fa245a1bbcd83187622d20eec561136106ce0d9912d03ba167489d8547080e10146dd41dd83ba42340d9917103b20ddc2c085991eca198486590ad233a45bc344519d844a467457691a2a27b1a1c114868c9ecb42340d9917106ee42b42cc90c103ba3d9489e91a5001a003c7b18fcf14861d6c42e51a58de61a248cfc2250c410dde0ee908d036645c489681d9227644fc20384050f7e17741bb9199851625228b8d12d0b3627fc89d85450a8e101c202842d0bba03ec07290a7a26607de8c3805a836742340ee81d9214e44f48b89199233e01cc03880ff0e0a46940d990ab0f7a160434481f703e60dfc8d141b380e206ca8d2d0ab0b0232bc3448cc5052246728d1c9c3234345143c8519f83ba4234853913d22e246642d58c0f0b5946768b689c312961b044a75193838a464c0365199a2e2077484690a7227a197c20283f90fd61694893919909d6432c2d286f722b21a1c036919b8a8602328ccc3c70622015c2a586870dee44ca8cbcdeb1271465637b8c4aa32705a409c518fa2b201b28c6c00f10a945c60ee908d214e44f432f8ef7077245c489385450a8e10cc8c7918ca323051409c518d83b246328c7c0710e0a45728c6d0b31291462e4058164a2e33bdc2739170a31325945ba8936a30f1bdc8c2c1c50d1145fe062806aa2e34234853913d03ba197c1fc84050fd63bdc1dc81d90a8a151c3d386f70d0a45c405d80c500b601ac8bcc145027205ac4a45171a1663a1a89ec64b17ea3d946b183c322761a1c7b380570de6040c89950f1a1e22f52853d08d03ba19a433083f91eca0764853913d21e32fd46f285a50f2a3b5434482251b05429e84681dd0cc23d940ec875b17aa43c27b2cbf515ca0f1c18880590d1a33a40e78f64a11b07740ec9127211a429c8bf858122f216742cc90ad22e2192c859918112a542ce7ed90b2a307270c8c0c4e90f1945e68be83a122f21d728bfd1270a8a45f418850a7a14e45f63ad8f4aa2ef1bec0b88620a11b077433483f90cc207648bb917d0eb63fec846810321e216644a48e4f21b54236334840507f2101c330854521e22e7458f913f0bba01cc03a86210f7e04641bb908d019545f61d083c706221d7402b85450a9633a48bc8599226645ee7278948a2f3265446489d912be374c762856112e229bc4a35177a2561d6c1dc8ffb22e644d437d86211876089410f806d02aa02fc02d820722eb0b8c84e51738f4e2c7c2a2512b874244aa8b8c65f1ac615142c0859d0b32436c86090ad02e218848b7c6b922db1e344e1516ba1ea1dfa897cdeb125d429e5728311214e1512846c013051605f258fc489173907768938b1f225e07748468ce9085a0c446b19119080e190c8b4875b22cd45a608b8e7ea2cf42ac840508d83ba076484686e31f1a1b84770800f22cb0a4444b508d963e44bc0ee8687085a0c446b1911909c61d6c20286432156257c84683a4a2c70bb4491516192d224ec8afc2ed05a142363dd8e7f1a8e42328acc1cf0d112c7e8938b1ea2af07243464b1f83ba2c7c88c865b00ae016422a913b0a9630840098f64963f44bc0ee81d92292101432190ab22b233a4188875b09d6454435c8723163e16042ce9156963f44fc58f515199d210b4038915d0a8e167404691512091457605d80c522a2016a8acd1590dc61b84770915b85223a1a8acc6870d1210cc2168311039e1d6c275830f213e01b410e81c50e82016c3e080bf0a8e173407c5157874a1e344b44b1f874a257458f8968a2ab016c0ea809b00d9454e2a2903d0a9545266b186650dba1a1a897d12703ba1b7c0ec8fed03b207748a48407080a44bc36f86871aaa0c442d285430eb613ac187811f01f230dc0468caf10a94546657806aa29f0634148514b823e03e28a4c1dd0dbe358c3434ba19742248a81ec10320fd077681e81dd2292452c2038405225a270c8568581229e0ee481d87bb1cfe046402d8b071a8d40ee856903aa29f44b42ce8599138642b45ce83c70a96015c2c0913320761eec12a8b070e8140ee8a2903aa29707748a4912d03b20f0c02b914b12914536374825520a9452e2cc8b9d0b3a452c332854b1fb644ca8a5c54b1c9e44ca8a4c1dd207a07648a484050c86196c4a4913d15ca0f1c188854b00ae01646108103002616b403a848f02fe412414782a921e145262c083c5138644f432290ab228d27964f28922a28f41443c641dda07a077489d865b228e1eec896913ea28f44f477b513f880e10142ed41dda27e44b42a2854722762e7422a847d0622101c32d807300ea3a5c2ee875b01ca0c3c02d80cb002605540ee8e80a28b257c18d8972a28724644b0802712654506062800ca27f44ec77b865b207a44f63ad90f0a277358c1e184610a8944e64b1831b12ed40f681e8948a26f09543a051358b4616948765133801a032a898cbcb06fd44be2cd87af0bb644b62b78ae4a07b07646aa85a50b4640f47b98e46a16732a4148503d83b235542d185a521da0764859912d0eba139c7fd80b107721bb43cf8739225e01b405f829100b6) (ReplayFast.packedGroup 6 0x216c00c8b7f10d5492e4f491cc960f1d8492590ab0b0227a44708687160e21aa925c6df0b4a491434391590a862a9c44b52498a960b5434652458b4a032450d90ea987b17d44f281b31a82072c2a380c70a8a10cc0ec82d91446080442a8c47187a003a917c9190d96246a4f2d22f0bea27943c990f1a156405e4e18581228d27964f2922f036643c42fa81d9227615142a39149080e101458f80c70182071c16c81fd06061d0480b87c093cb1e4c2fa865f245e06cc878828303b2279464d854b19d203041d0909d05c60b640e381cd00b6003c1dc902e93cb45240e382d9060619848558623138613a48c8815b02d627943c6522fa1e217d40d981d92372031c91792450cb6358c4fe800f0dda07340b482530461491691781b321e217d43c9828303b2199420292452372030489a86ed039a0b649238315049e08c40ba8948a48f1bb43d89136a48b07648b9522f836643c42fa879303b2198432f91b9018e45cc2d1800f02d2030489583b900b6051491a50f18f2606cc82b858119362384439885b10c21d8c87881b30bea415c64d88e100da44d28f8c5810b32145c8f8902aa29315142a384550182016a4f2c9e5229213a44a58a7f1299452648188a5139624ec4e8922f14fd43c65e8886a8f2706cc0ec879317ea379c2fa914921e2074c0079243818e0b828a4c6430c8a4522920c6b91db943c63c990f10bea06cc91c858124820324470831109d60232920c873003221ac3b18e550f1948e65118854a1e32fd40ec90f107f20f823c9c5f503661e4c321913b1ac633a4141864511c221541e1805902b248dc3739238a47b1b4c44889310fbe26ba91cc48b24711e4e2fa81b303b21e4c7fd80c70192215491e864b227605b491f800f039a48ea91fc48b091e188291ecffb018219a41dc805b038e48ee8ba82d88f2717d40d98283078e0f14188879300b2192c4708ce90a8a056442a9237091e48e65a38948a46f42240bb800ea46b071c09c52338f421e7c2d18c3d0e0106660cc8230a46301b4037806b21b548be91789d5244625f2917c6bd0f1607ac4bc522d95962212915c7bb182148a65ff8940a44f48044cd522592ea271c911c2f517d5485e3658b3723f141b60e3805a943b41b46278a1d17d629fc4e34a1d939a25dc50e891aa227074c17042838eb6444c14184070bea0f128dec16921110a0e3aa8282a1c715844cc42838bea0e8481485f5078a485c1e380590366076487188e12436488c895828306020b648de806d03ad46f618082d924362f6409a91bd21110a0e32187bf227e166442a800f02ee0734844828305b1488e0d981d921c62384752802f22c948863658b36a43f003c8448c3d043e1d0290ecb371365486600781752111485e2fa83a1205206cc87188e10bea485c1e2865b2126486482788e10c46410c82f889111de26ec48b89c310aa26f409190031b8e1bfa90ccea510a9485e0d990e3243617d41e380570f26424c4708661242e215475281470dfa124490c521b818e16742a45219a11205a486552178b3615242ee85db018e1ecc08d5215938e265c4e2921383ba2dda908cbeb138d4226844800ea41f14144c3504f8b36413a906c6df186d482e752806f239b1a1c89e8704a1c717d41884a8f938640cc6c641b383661d4c5474fe9948624c25d7d20b16d705ec1444a8f8bea2ebc0d983c50cba191c8e68a8f138642043b289ba951f47340d985f5078a191c32e8657175e07645b58a8f21c52dae8e681b30bea0f14323865d0cae101c1e380570622424c5728baf03b22dac3118fe924160a2a8e6c7550365431e863899e9fd330b44a991cd121625844b4896512aa258c3608fe896d744f43b08b6aa4171ddc6d850e3a062438a904c63b0c8e481e3a983c4975f06cc3a98baea40b09941034baf83b206cc1d085f51be248144ca8baf135d48166f8902c803731e44ae801b12b1480e0ee8996a06f40dc4a152018ac226d26f8c7ab1be106ce2fa81b2a3ff26dc54989d6a3fb2b444ac51fb95a225b28fcc98313622ffc4d951f78f0243d449291f595f625528d6d0f5235a24928a1c7810efa2eb4349896514f225e2873c96312ae439c4b04bbf977e24f2406c0630bd62032410d0ab22861f8e36585e70dfe2ccc3c6821708ee1f8c41083211402243c0138928a3e703741ae51f18a2e1e348f786cb132e006c4d851ef9366006c4cc51d992ce247c8298027127144e63c891d9227147b6855896913a2272c8e9893b23d7099c52451e999520a3a8ecc6cb23b1479e4cf90d323a6136a8f2c5810f19470652791c0a3c725945218936a3c3258c52189349ea33d4449b51df92a62ef449e47cd93a2272c2f387cca3bb252c365894ca3b725742b08958a057474c81551d992c20c6c4ba5035a06a275a8ebc6931d89475617190e0a3a7130c4cf4ff99ff21a228e8d0ab139646c44c751cf8b3a151c8ae80fb0e461c942f051cd9486248a0d5c05303560dfa3b0c4330ec1472e0e291c9849a081a8e3c1cf027147160178aec80ef10cc03b51c392760a644be4cb7996e25e28e0c2eb108146fe21991bd8b321512877c6891dc243bc38251bb92da006c4b851b98a8e152c2d18b9c9abb35744a751b7932629f449751b58a1213f44ce41c185a20b3c10981c0a36702ec02d51b187a218328d7c00d017e07da8d6c2f512a9)) (q (ReplayFast.packedGroup 6 0x446f8854b018216042fa90930ee2270c8748baf177630a2874d031230142563248d8c8bf30ed44e183b50b0217e47278bbb2129425e16c821d06f542564de87e9137d17e66c683b58bf20ed4427cf95109e016a840c25506fd3e5e141839b1f2e006c32b864d002a40ec1e48d0580ae34127cbc01b0c821934141839b0ec233a47cb89c30b022ee65dc9146a0771d4c00d4f978b46376c0084e65a12a152a410c9850a22265200dc2830736006c2a247bd9f2e17723c9c9c9131a227c4ce43f592fe14544c943b7a1d20f120d5d0ab0b3a0d3c2c09139061a47b41db878d0356425c365920e876f42ac8ec41aba3da42ac1fa87911042394200dc79305060e6c0ec8ce90ec206ac2d1859b00221ef473287c51f32006c32f83af2255006e1d083b1076e145c81c89e9237647bc8eb801a9ccb0e6c67485a30022166c00b80150a96308402a81db01ca39940d0903b22560ebc334503b87320e841d883b70a2e199c81c89e9207647ba0d0c1a104a2469281dc6fb1bbf18840bd903716ed1ef60d5859b0b460a0c1cd8ce90022005c3b08793002a152c610805503b60e640ec83a10bea1ef41d790288f7b1bb48948c130cc906ae141839b0a961e4c3b0915319d207642fa8ddf0356160481d89c28357005461080e500aa39942c080170356054c85689c321e230a41548284835742043de81aaa103166400882512231377e0ec82830f260e6c674854b002a399461080e50bea420402a8399226e19148a487c12132377a8a4c59900221ba460951378b0242ac8d15081a272014c84086430cb6459c1548948a103014c89b864513821d8c4a482a9210144e63dd859906fe095400851378cca097488cc379222b0abc4a450f1a15a478c3f491e0834309441bc81a1046143a689c878ca18f08941148620a05f474c5854efd96aa26723c9c283073633a41cc87930b4600442fa8efd22560ebc32f9017a2ee19a277ec2830736152c06087930b3633a42d180110bea0e640ec86ed1dfa304e60986209dfb17d41d090290bea1bb41d783b30cca016c12581c3222920de10f82068f270a0c1cd87610a960304674858103b21e4c41b85f51dfa405c1d686690eba2f044a9901b1851405e1d085f5205e00440ec805b03861d7475182d89dfb17d477e876313813bf62fa88c9179203041d9805b0bea0ebc33481d913863bf40088f0d83860b6277ec581185205cc91f4d4f8606213a4f4c99b244e2b42427c1c3239120de3c9828307361d842c085f52156460a3c9c28307361d84674854b03b220dc39187390f2618e442782d51a9e0c044f44d4f8c721ce43918efd0736152c16a8ce91f2a27a63e085991e1a0042427c7930c8a190c31c87390e4603041cc801703b2188c42782d9202e01648cf81d6909f3bf400b81550b020e8402d8207038600442cc90ad1386145c1fa878d247a26f23c9c0c103b2213c16a90f105c642ac39c87230742188c1d883b70ca20ed48f88ea3002208c40ad89e9236a1e4c6a75063930a43744ca50578a1e260a80bc75b0791213e42790f09f1f3d2436582f512e939464c48999138a425c5aa4b0783860664103484fa1560e842fc83b1076e0ed48f8805b0022070c740483785060e6c3b0854b018233a41cc81d9160e191442788371d460c1c180845b1bbe1ba43a0821f0c41377e008825f187920de16c8ddf043a20da6efc0171bbe075a427cb070c8a0a0c1cd854b19d21d8442780c103b239447c780110dd2405c02c845b226e0c5280bcb0705060e6c674854b01821d84427864503b239447c780110dd20b5402d81fd1e193e3e61e81fd1f1d394600b81551ca23e3e02d8efd87661d72728cddf049e20dc1034ddf802230f40f982d8987b12042478740960f42ac141839b0a9633a43b0884f202d27968ee878c906f070c114883700b5213e060838503b20e8431185f907620edc31c8651076a42ac02d91f103be00440e1824f040e0b8c75190ab109e240c45289d7139624ec3e691e7133e24840af8ad1012e377a427c5810f1a1ae47a4823102b61e4e831802921d11d866748761227a00421e2d0d3218d0a0e3c982830a8a17d461e42838366213c4f28c9b19d21e4c14181d91ca22c1c2d1800f1bb617d4904876d24661d4c10083c50cba05626edc7a917512c1e3c989e52412160458385f51b1927a649d8933166624d2427c9e50f2606cc0ec884f20ae3e3c8a4484f9936238467489e90b46213c77e800e909f446442a886100321a4c03686230c76194c42d8701109e1aec3cf8b4b1bb54466326885493d3326c67489e91ca22f6416c81cd001e122c24785990c4217d45474e519936238442a88e10c76194c728889693cb27940d992490bea1e4c61ec75306212c1e3c989e98c9a195c90349e5836607644f2854508aa3e124f2c1d903662f342fa89e922a11e4e4f287930366076461e85f5160e4464924845524a2493c92651198bea07640d989e5187a494488c915191c2215288cc1d9036627a461e4b07836627945839151223211549245151960e07640d989e5187a49442fa87930cca10148a852519d4a150c8895151a49211548a8924fa48a21528a8d2490a860b840e581d10d0a016c18280f310aa45448754b0793ca06cc0ec8bcd0f2630f44f281b303b22c1a926d2490a86444c2c082e10396016c079808d2156) (ReplayFast.packedGroup 6 0x492461b842d060a12e48244c158f2640ac83d81d30022305418b915aa0f71a24829c6b923c90226141865101121d643c9902b1a1624e482987932056342c063854d085a151c2a7907b000e3d6c7c2831723fd41ee0e583b715f625ea829c0c7115a414c0a8911306762542829c20105bd342e0068d0a81131d64141902b0f26193c82989e120f6031c2a3902f039636f40448688a0f7003c008800d0a0a217a829d0ab0eae414c06385470a9a10b483d50818d7232ba83dc54f018e1e041718f8505be0c5c1b4832b03961e4457d902f0b1625c2829cecd1952003c008800d10be22a42618c750b16355c82986b90d12072c82bd02f1a81414e5199041862e4592817c571220140ae82d8f8e9e3b3c740a84f8f8dc63bca3c9c43300150a0e3c9864f131e0a0c3ab89d71396160481747938eb21e4a7b6c32921011e4e14185810c9e42ac3ab87931eda1e343c88e51130e265c499920f04361b4426180691f1e15ac6458d6b85f635aa7c7cb3f0f02025c17d8c8a9edb1e343658e5091cb0bec3c044958f221e3410d854f1ef61e040ef849485071d5c14147df8da61f7a141c64f0c460a0c3ac88e5133e275c4dc893b23a63db2472c9d92156406447292171366162c7284f05885e01ba5d7c42f0021279602c8f0487eb0fd4285905691cb26744c6903516a9101e2c5888a86230b6c16f822703ad0a0e141864f0ca2101c91584b50a8e0304188805a8fc71f8c75347cd9a8e016a203c64f0ca21d643118407062e2392203d0ab20a6313c20390fb120622944e589d121a624843e6898f1276474c4be80850bce29440b089f900d21f2475d8b1491cb42ac5d789e5114223fc4e4899d139e25ec49c9053063a337404288e513f12ebe3118953193a1f324f2c623189e101c4f2829102b62ebc4e2899712ea24cc90789f90d321a5c04284c3063a2a246454baf966639443c58a8e93cb313c20389e512961e2c914894c880f42143c78f49080e3a9c479889503d5101e47b889903d50d961008314850715c42b9805b0ca20a0c188c7590f760c4418b832906560c9c829895314661ae46a3894d095e3a9c76643119f2a2ebc16c81c703ea40aa141c6230036194432785710ae6016c2a790ab0eb20c441f183e5002e01d43c08ceb02fe0a0c14883648623153c855878119d60b8c1888283862e0a0a1b2cceb0f0242ac4a98f8f2452252a188cdbd05b203242a080c703ea0e7c16c81c703860934037915a85070a0c49d8afb12f90a0e7c7878e83570044063854c80370d94141801b08c217d41e49041078e00542039093062206ac2a78ef70a9a15cc06580fb0bc61ee487943658506006c23085f520820d9418881ab0a9e3bdc2b9805b21760daa820c01b050617d42a783a1223940ee4bd82f5127140ae148824d849a05fa809c96714f225ea7cbc993094225fa732c5d306fd36363c0877d1e2a33ac17a912099d724d457d8976975f1eec12d8f95057a0dea547ca7f208127a62578490906f0064331cb7710c1194e17389688b573e540e58bcd02aa0ede12d8f95040d0d963268657079107667ca82dc83570edc2d285a303b206ac6f88365003614f423086530bea0f1c008913d21450ede1b281ab0036160423081d90bea0edc84d8653078e0f242bf80170cba191c02a85ab2212075c7388a8e8ca71d4c0d545c386fe1ddc1bc43b78bea0d940d5801b0a7a1604230912d0ade17e41e4913d0c8e36321b2c01b0356193423086570cc5093611288368367276481c89e916ee47ba0d5c28303560e842fa902883570a0c00d854f074244741d0801b0a9e166c14181ab08c215cc02d85c30b8206cc2fc86530b0207641d89123175e47f41db863f06ca29e48fd824d061a0dfa1dbd0ad23020f120d5c01b08c215cc02d85bf0b8206cc2fc824f0e821ae40d5859b215a16048b641ab836617e400d85c10b7e11842b9805b049e1d0437486530b3642b42e182830b0207641d08623076219445d781ab076d2ebe00d84610ae6016c29f81d91b79194e0d9801b0a7a0e844f58077227a1ae42fc8011050627642d290ad0b021e34815428389ce006a0d9c01b03b206cc2309013034314fc6de8f7a80370a0c1cd85451f2e0a0c1cd8761003600540ec81a10ca637c42fa8baf075e428a5d7d1b91842015c331c7530791194e0d08f9705060e6c3b0801b03b2194c03a80710b5a1d4c329839b002a198c8498baf080e152c61080e50eda17925d7c0711cc9198e3a983b10b0218ec1e2858121d1194e2c085f90cc6194c84a8a8f8ca61d545474653802e194c31d817f076243c4675907a972f1d9c1d24a8f98aa423c1d291e123c62ce44ae4663891e1c0a2fcc5990b3a00420d0c5f905060e6c7cb8761003606843a985f5207d0ed685e8976834317e4141839b0a9603046748f970b021d8400d81d9151e168c3d68011175e3e641da81a10cc619745ee8c79098648545cb83d11309198e1da801702aa198c1d6884e83431eb43cf8229075e0ecc3318f9517960682547c5f905060e6c6748f970ec2006c0ec903b21322a3a871d0e313652a3e2c08011091e44643298649151d446600b90f105620a242fa817f0c8e0f2402c81d7247543c61cc80171c3243a44a94baf86020adc84b45f985060e6c674859900221d840ec801b1be2152c0608f970bf21d4c1cd8ce90b32))))) (q (q (q (ReplayFast.packedGroup 6 0x24f48b19084858b13a4855862323c6478459d8a4312661d5c65d84c3219e29241628bea967747848f1869309d221e446b8961121624942f38711219e2fac5bb900308922cea3f1c0530fc61d644b486511276099c17687572206267a3f1c7590fc52e2603588a300da0aa48f4480d817e151a3f1c0530fc61a84328880d17110fc63ea883b07e12e2649c896704ce0bb448f90ab004e2c76166878f03722e22406c0530fc61a8432786510e12188c855852b223a448440688f3123224cc1768b75004e0a745198a9905d62a5a406d0ab0a562c74465890f120e0bb45ba826719ba203435c86890372448c1688d3501ae3322406c3d114662804306831f10192c768558b1d0d721a240dc875721ba44a48918369052144a609b818ca2470bb413382cca1bb1e2c013892921ba24aa58ed0ab1466009c4678871163a24a2890d0ab22461ae434481b912122e84855912122c60b3288ec87911ae255c4b0890b124a0f442828cdd163a1b5c3ab89590faa20ec587911c963b33741e88b1d1401448e51989092243009c491511d806a0fc61f883f3088e129a873c0d71425439607080dd15b91f8e3ac87e28be717cc00d47e38c46014c328864f215614ac3f18903114a272c4eb8969211e2744490893b04ce0bb42d8829d04f229245ba8deb1922134c1758f4988a221023f1d0ab23b242ac87288cf124a24d44998f490fc54396855852b21ce2dd4872911d1196246c36587e397021f8a88ec2ed004e0a747538a3315320bac47b8a96a1cb24644e2802721c9014e2f88052a2333e5455750fb9f2a152c34182dea1d70c0c50243958cf619e41ca85e7083e23cc64050d39ef6151a84cd0af240627c68358c7490d70cf4782485b887223820c0c64f0ca2014c43587570bee1d6442d833f067a0d040c090bd1d0e42642d189f10271216e00d86231aaa168c2d290fb10b6003c8448ba9039a2f643d882e101820c5242dc5a307ca169488c90d30f622ea4875801110b5434e171859b062a030417081d7044a0a442c08f019e02145c82f894321a6347a88cc2d905b6075c06491098a8644061cf806ca1f7166c2d183e50b4a16046de80c90a860e7c42d81c7027227d490c82d902b60b8c4a8905f1ca23c04878c5e70c16434e3c083d1215f25fc2b0898290b7417c42e886110b622a471290aea17b43ac5115099984a3a1a782c33f196f0d047434c259e0a27f2435c0530a9e1d5c2fb875910d640bc65b87b11832309419e83691e6b2bec49f4cb7a05e2ea47388cb718320cb46aa853f0b4a0b8400781d6996f39c4612833d06823f3465b4e718b463ce265bcba903ae3adc16f88970a7e3ce40084c2585b614fc6aa486b80b227942cd87af1aaa1e745d4833d06821c94375921f16da213e0088896834b1bac3a0408986720a4203bc33b0672003a029c01b0112213c7388053196e21ac0d28077184a416c0828fce9ce33a940e98ead085a10cc344814900b61c14060905b2225014e3ac884f011242ac0298077239a14f421a8c2520b6041476690eb001e006436091e4984b01dc8e684350a7a10b4926924a80a7006c8558089109e309465b81a52416014c216843303a605243448d4100b61c1482d8e70834b03247008a230a9a44442168f3500b5014e00d8cb721562174037806d2416216c00c8705085a1b04344878f039622b418b8d4100b640bc0d2854f01ee03c457d8053114532de21a839f0d0e12348e64c259d5a32dc6124ead9d4a074c09c84330d1208b43824cb781923804511854d062e416c1b4854f08661e3c0068afb065632da612cc2508663ab40374c25a39a10d4035806d10b6006487786c10396350459b902f1aad213e04490ab0586213c61290958eb224ea612c9d11396275435d85e721862294481862316ee2fac7078c250cf2038c22187e5102a084445c484f8eb2022427490ab11aa213a80cd0190ced424e2a38545018210a402d501597161512427c84f011240541718eb9210b253c83dcbeb1299405616c81b91d72405280cc54f0832151280ac4e9129e25344a585e70d2619e2700c0c9144636f416d854d1ef640bc07b84570afd213e044884f0b0242ac8c04c1583720b62427c089182a213c6c6c0c7000f36f40034c1589d242ac46a484f8bee213a50ed02f2091213e0448757109d27d61818bd92469213e33384e92156006c31188d5109e001c060805b13ea2874844921902b62f641718c152422271260acb331299287627484a9084a119c80a902f0796406437f921c93eb13a446a8007143a27d2003c00705b5287610483e901920304036805b070a10fc2148545073e153c81783cb036640641d488290dfe460447b8d15136527d64fa81d71569213e31190ab09d2235433386fd0036016402a8e010386213c16c87bf0f1a0b8c0fe823102b6199c8558623143a363487081090a9e3054824c5e10816177a700d0ab09d223546de80c913ea071c09c800f05b2056c17183030f7e1e348558a1d1b1a4384084854f0a8a11f42f08c15a2de41124fac17f22b60a0e4fa806e8113193c1418793205602247e789cb131e30542c0859d13723da43ab91d2982b1e4c8158fcf018e3054700854705b636f407b8c36982b0cec4a9408981120a0c32786510b0240ac855907b0396074c0bf8c150b3a15ec171902b0f261e043c6854f0d72) (q (ReplayFast.packedGroup 6 0x28762a2842d00b602ec05f880d9f86215208ac01b143a40bc02d8115101a215208ac65b022a3f0e3c99163001d1ef600b8fc2822b045429387bca2c71b8c8ac50818f7629b27c6c3b70b02014c02290ab2066257c477889103be19ac3848f8d132a42044988b751bd601e42b48e78a1033e344af825900aa052c8d18ebf22c625cc8d28b81210221528d1c54f16ae43cc15a87bb14da0a148d1809ea39325745ba892e9f1b015402c856f14ce3afc8e780cb1f1a461454851bb8196151a8dcc1450392081a8b1c14b00aa016415a830d22c6472c1428a91013d46962a391bf018a00347c69184a347045c2e98f8d20a945b64248b7510b9459e21a81f8a2cb258453c8974a2c71eec08b8a6ca2c3255c53c896aa25703143c99132876f16041db86a50d221df42a78d40876f014c0228581003644ac49883b720653a962168ea4876f287482b915103960edc2a78a230a8e46fc42a80c722710ede57d878112e60b8c1db8eb7028a2152895c581225640ca445c8a90ac2222a8a8c4350f2640ac0d551498f263a1a8a3c0c10a994026804805aa27340ac007512ba1f6415a50ec4b5143943ee18382590396052c10350df961a26da829c0c71b7a434a6cac1eb0b670c7489545ab8daa0f543034045808a014c4e0440786760ce468542a194f2259a022c0530cca437c02284b305421a443528c051ef61d6c49889f91bd625cc87d895e8543014c48b89bb11de011486f866b0cca1c248558d95135e44e449883a512be101c3c6905315721b5c4b989ed13f20bd457d881d0aca0a8434f440780a642ac89c90df008a36541d2895f0cca12cc2c085b3080e1ae451983170b5644de7bd8d408b67014c8558917227224c414e90df008a36541d2895f135e23bc4488665096625cc89b89f915f60c742d9856510ce3b0a89cc75b008943ee06090faa0a71e4418b84b31f073e547c24eaf81c209fa6cac01b00a6199485584b70a3a15bc6ca91bf20a63abc7ce44b38d4610b425983b90aea119a203cf950b02101c7c18d4104b6072c65790269f073e547c1513780a6199486f80450b0236548558a330d72101c89b8ebf1446350465781eb10b944de7a68f7a880f16047518f831d7e288c6a08caf080d3e0e7bd81cb1f061a2a6cac56f1d2e1eec6ca404580a601144dd5121801a3432873c46d0c0d3e0e2a082de9a5f10b42598466808b011402990df0cca42ac44888ef132a3e0c4d7902d0a162ed458687810f1a2ae42db81f10dae34ba7c1c9170e1212dc7c190e712e61eec25b8f8311de22443c68ab90f221ae436b87cd0ae6046473f84f5098644dc30184f2a1cf23bc33582a3191a1e344af86d50dae1e4418b89ed103a3e141718ea30efe1e0449885690d3e04fc58d4a0388da280a65fd07d11c6142c47547cd980a1f320c5ccbf1466083410b818a9f071a8c00d8a1c9d8716344f68a110ace394e17c87809ba73a8c7c24a1d8d4610b42b8846686ab0be41aa8780808b014c86f8665215626ec48b8045143a394c2f585e919ba374a729c2090dae28cc18b831f063a257c4b98949060227ec75582a9018e30143c991e89ba723bc44889ee943b40cc1538623112223bc873878f0dae2a6425b858109aa077c8178b1d12e61eec50e913f0232301402d8cd1885a119a58ec23b1d8513564ca88ef112213ec89085691ba6011e227877c808b265447788910c4624c402287490bd217ac03c8047135e40b42858b0d0f02135c3e782fb1f05011e311874b11de22442c084d50f163374023816109e2183203cc2fd00f1135614e88ef112207ac3c78b1d12e61ae44af89490f760c9c55981cb143a046461b40478bd617a44f74045932a0a7447788910cd614ac873878f15321b5c27d84c31b1e1fb43ea8269106a01143e7804705f604fc72984d50f01011627d9121008a15a466850e78f16181c1e990e6a26f13ec6c784c309e6018c6e3882304d60c82895c0851425437e86f80531379448627d89ed1422443e2b58df90f01437e02989bb00a6245c855862311de2244365904321bd439e30386090f1a11dc62f50df8dfe400c6b28dc6a19b084433f50838ade3a5a6cfc32705b13656533851d0ade1ef4563c0fb2151135626a827e8fc73f2c53742c59f960a2a029c759058a365432a8d9f00a625a43f189d5139622944818623127643341338d751bd62dd4348869b21062b1c35c86c50d861a240dc90e722c12b1e56391d0a1070abc3ab90829983330483b4d95858a014c3f189cb21561d64490896913aa275c45289031276099c14e82ed04f21d5c65d80970efe2dd434d84d31b2a33c2842c7c70e9d367e1628952967715ac2b48b14858b0b146cf89c921561f8c4e986c1167642143c750dd863607aa867c54d01d6373a6cfc7e3058a014c855896714863e2259dc951058b1d6402987e321560b1459d8655219e1d5c8558cbb148621c446791e321ba13ec261831f151235d43e48d9f1d39433e32a90df23c625843608a33062e17c4148818d225205d48874b3b858a1f8c02986671676433c33390ab210a437651990dd04ce335288ec0eb0a99433e4b089650d82433a59dc05316761d5c5d089231286440e1768dfca1bb28cc66a8b1d85da37ac3488b1c9677014c49e42c580a61f8c1628b3b09d2433e5199085862e3ae2664c95712c2259456089629677) (ReplayFast.packedGroup 6 0x1b7c3d787370e5a0c3c8fd8665214e168c2d287991f8646543b08cd1213e01b40cc805b013614a629484ec83331ce474081c5033146562d285a30a9e3dec29e919523f9429e39687370036011436f91f11d7e27fc2a38cd1214d47f6006801123d947ee02281cf0e5a0c3c3d78d2f0dbe196c8fd85a30b4a3f0c0aa88b10ec2427c259806d1d02016c8a5c0bf0136452a740c1c51d0147ee69784b30e5a011436f91f11d7e27fc2a390a7a2ba3f0c85351f1839e1cb465bc54f23ed203619e8cb68e5b34bc022872d1ef6350492287610b4a20328a4c8a30b4612e2895c05700b24832451c6df0f391d8621a876090bb003442e8afb1145447e2db91c89e9b23f40224d2f839e1d72443c00d23cd1cb602286df1e990c2e0068896839f1d6c022830b0e56073c36f88f51c8e1e7c73883fd866a3a1a0e7c045110e1b7c185872b13b21a8c3528c050e5a1a441fe865b1a5e073c3bf82e3223e005c0a383e30fd61e7c3ce85a51542471a88fd11f0f3e1e747b085a5023e03e42a1868ea23f02648a9843523cd40268579160839f1a9439586df0f3e1e7473885a50a7a1a3c0e78f609a5f196c36f80c11ba6402450d81d306821e7473885812236003476688a916aa217a1fec045110e1b7c185872b0d461a9439686910cca0ff45c5911f002e0f1c01c85251a5d447e01c8525223e10d43478f610f3d447e1e38d2f881e27fc1f343fd8d461a9460286df0182374c8048a1b03a60d043ce8e712236427a185c887008a1b7c88f912b0f6223d47e183fd0cb609743a0830b00ae27fc25c430b8dbe1ec447a920d0616047453648f5866e16943d143fd808a221c895801b0cca0ff401c88fd00aa1ef436f88f50d110ff6895801b223e199469780450f62221c36f87cd00b6124c25683fd195e276445787b11f561e7c3ce83350b0200346ab888b0b6d44ae88f8887008a1b7c8a4912b00ae01543de868923e242368f38099211a02348f351f19f8616948ae854691eb3d8447a512b808a483402288872292447c36f8caf225523d60228d550f3e30bc39b88f4a2571e4c3439187086a479c895800d0b4a151a8f6c84914f2228a8f3c8491146222c53c5149a23e011436f914900ae015418480c11ba6402450d8aa706821a1c0e990bd086a225a8a4c0450dbe48340e5900aa23f221c02286df223e27943d891490d121a1c29e87a31ec20cdc7e15149865a1e8c29f89faa23f221c2a78045223e43ca89fc08f1dad447e88f805701d603dc7c28a1b154e0d048a4511f93ca4832443c0450dbe221a86bc0e50a8d42ae2618c568fb71f6c41650639332435c4b14eab98f62492709c29f1249350e0e58eb697e303240374b09884a10a41f34053897a103a022c053008a270a26ac1f9226d01160228053215644fc0228053215626fc4dd86c10f1a014c85580450cbe27044dd89bf0d8223bc44885b107d2188c2c08bf1126213542b7851d0a8e350c276801b0d221df4584877e89ab383c2ca88ef1122265426a807916a2361c2b48717142220e47094bf180a601143308bf10eb626ec4df86c1138242ac51983170b2a16044a48eab12be36246ba84d49d570ad41808eab20c6380488f4b0981c61c4c38881e91b0e112458451e18eb6350a8eec1d302712fc6022805321562fc489fc9bf13761b04819878ca1cf15943be4bf1808a1efc029865f2156439c5f8858113762dfc4df4bf18a3a15bc89f904909da1d6c53380ed17e1476619c828ea1cf014c4dd804500a6270431189bf12e61b044ca84c309f62a240328a33063a1352831c14b028e40bc84992389f230abc7c84fdd8a322d7c08785650ace16ec5088839094a11c4873404580a601144e14ea58d463a927b4c26b14153d9e1358f53824e3282792c1cb05bd3bc61ea87c89b8b08743a04d359ea60304625c22705b52fee6f489508fef09543718f248a2b00446ab4495980a1b8c62541e59f2a0ca41bf4115856a052c0d640ab92ba099c49740a58b16260a022c0a500a6011432d86232099029602989c120c6045402980450cb61c2485586230a56224447789bb130a02944d78515176a1e4455c849b0156257c69a8c670fee0bbc3bf81e50eb63da4498874d016e457a055c053022a42ac31180450cb626143849063014a26bc28a8791062e26ec3c686d70d7223bc448849509362ae426781830a5637148ec89311de23da44b98fdd0e9a0bd414c8bfb13f102964c289bb11de22442d8850507a235fc3c88ab918ea339436b831707e21d243a687ed0c161f3c0ad812512920294055828f04f60aac4984d679ace2492778c65b04ba3d9c2948ef09fbb3f743e48d769fbb3f744b84f678d4610b47b384670d160b5439b9130a3b31d6c83151d7810201ec1e883f29b8b006c6b18dc5180947461938f829de313b47c28ab31f2a3bc2831c0531382045402980451376196c8314fdd85ea0a6457d884100c603747ee51cf8ad635c28e5c25d056a1eec186837aa34b02dc0e051a38a0e263287dc6a521f5045602980450cb642ac3118115208626ec8288a011309458e09681649f1b0bbc3bf4a1d853e0baa1dbc06f087104562c080450cb6014c1db81150d221cac39686a512be28743ad8deb126128764ca90a1205e304208ac3b70b02014c7c687bd022a3dec50e90d2822b0edc7c687bd0b02011402981152065))) (q (ReplayFast.packedGroup 6 0x151475f8a670d021a1400d84f71eb603143ad840980d60c3c0cfc1450272067c8dc41ad94ce06b4202c1010f4d06b628e856f09ee1d6c00d840508121e9c1b486910d6e177418b8aa103fe080c08481ad052637ac7eb89549687011408e866103021f1435587a70dee43b45a18ebf0a8e381c06280bb085a1a04342806b00b6051412b820706e22b344a44b438a9e1d6c4f8c8bf12bd1aae3e28335066e43b20c0c045023a1aac3d9818113c3232482181cf0a8a1064391877f12ea0b9c4b047238efe2eb433b86bb12ca3b144bc46ab8d5604740c090a28e3740dc3be46ab823a06048be44f78ade299c28e907f09d9060608e80450dea10cc0c088b3033311942a241818866011437a8686823b01140cc864f023a27244c681810b02166c3ab85171df9060608e80452452066408e89c9008a32ac327859b0a2e16044c687571df904760cc864f008a047438d85810b4616942cd89e10eae13dc5a181810d561ac4060914b0e460cfc16d82e31d463e547804723801e00440068ecd13e2217a27bc64f0d4248cc89c80111aae003476688a909ee217a38dc199023a011490487231d422d0c0c0871b1e0a1e8a750c0450332047490487231ce22d0e39581808e471b7c3508ea122a21a243c981d31d0e0ff61a08e0100d504760228cab0b36066432785a50b46160431187230eae27847fc8b43201247a41fe8e87213209543c0877d05c61a441bf92470972015c08e500993c240248468e4721313fe636f86a12256452434491591ff2351c92381d4a11b1e043be911f19261a442499246a0131d8c35c86ed23f20034766800f0022360442f4cc186660ff2391c0451956166c0cc864f0b021944311872b0f621c8c3cc908d247a2d0e52787590ec640244f08b431fba39448fb872d21ea3304336920321e22d5436786cd12da3914495508d8b3616942d186890d0e456489484350eae479c00681c5241a42348fb8291206d32ae0228cab1aa947c62a385e101cb03ec072913299831d8c8f891f923ee2ffc2b089969957011466081990eb232aa7e1c4570a9932ae738879d0dda1b7c7e185470a9a153c22b843923ee0cdc5d74c93998e0bb47b14c9185462c8c6488cab027a324a660c04503321ebc91e83170eb23c2c91c854f1982476a8facb7523e948f63ab8198a473011491ac7b123ed48ce8158c050182286a914d20912a14476219921f223a27fa26ac43309a9487e6028792a43b1bb43cf5211868a0d0c7388d0a9a770b9c76282cd0d2234ea0ccc199138141f61a18d0a8e4b1d6c49c4199808a066482187250f6226ec4de907d0b364872903c3371d0d41f63d889af20fa257c908921ca0fb188c47788910f6235e490389850cb6245c90e85a30b4a41f4498894923d30aa419991e90dda391a83ec763053a37ac1338c91147e1a5c83e521d95aa252290bc3170f45481e3b18bff0d72475e72389489fbb23cc8eb88de8e4b01143928fdd240e48462d185a522962522904c33d1aa9213e007884ea40f011439290d70dd621ac6aa514b867a3dd27eec19920861d8c02286230f5e452c2c08fdd0eb632fc903865b137a276444889bb122e26544b989af205240b480184c3010a16dc3c0877d14a2111c0f88a12a40f2764744ce89130947fe8168f02a3e324d44bb90e315f53f76022914b0f321ebc0cc90430e12188c8f889bd07d216043b1889111de26ec4b989af12623f744fc51fb87a61f3a8f8c665232b3ae44a4514b808a1c9439190d79cbe2522827c10f048941263ad8f029d1326ec5aa8994968725844ab906118e923d637690ec90bb44cc0088b428e4b3a2402288f50e4a073c25b859b2092413c86b85c68e4b011474488f510ba43cc2a7859b0f3a1c94293904e9f8702c4738879d1aaa1bb418b8101198e41dc7b1485d808a23d42cd856f10b923d647a8e809c9b0d0c3cf4e458ec6099c14c82e50e9e391472648f591ea16040cc8fc2a14f25cc762895e90bb1d6c42e4e89808a1ebc74080451d1216040cc87af1f871d6c7e14fdd8d323f727e1d0f320861d8c3118fc30cb62244477891712e6257c4d7893119222c8c5fc856504ce41f609e8b1516621d3a7e1d0f30a2e1cb4228907d130a22444dd89af126226f45fc8d810d32284436686cf13d93a2602287af11ea3a0681690f291eb1d6c02281cf10bb151c0588d55062e41e478541cf8a9e43ca0ccc0450dbe073c0cc872b10ba23f447a4d2f8232178247ac04511ea1a443ce85a31d123d8c6f58cc690bb066435280451a5e21742cd905690bb01140cc872b1a5e30140608a1b0dbe1a440e78e810f3a168c2d2885d248a00446d38cc7001e222c3c3485d8b4a168c2a78c190a7a0b6c51c833f22362172740c199180a34bc06080450dbe1a9434881cf0aee44dc4ff854b0b4a491421a8e811e9b0cfc623806c9d03369c4fc8cc69a5f066434881cf0e5b45ac49289f912a906660cc8f4d008a1b7c0cc87b111ea3f0c697872d0ec227fc84f87cd8f623a22396c0450f6244ac36f88f51f8615bc2bb87cd229212b445888f515aa1e8c19a8349061506663968045039e34bc0cc8e81214e1d842d28fc30b36168c89586df232a196c84f8fc302aa0c3c3b0806d23e2452c90651f1861e1b7c892879ea32b199425c874104a6427a853c6df11613a0602288a3033334bc00d81cf008a) (q (ReplayFast.packedGroup 6 0x340088f071dfa015c22b91ba813f26bc4dd809f138642bc59b4cdb852e07aa04fc09f135d30b69019164813f1d5404f8c2d18cb15848fb4c2d81ce2564632896c81cf267c4be8e371275027e3aa809f05720ac4616894720261584755409f935e40c43db8cdb0eaa151c04f8bcb0ac2267c809825d1e9e0e0204fcc61013e2d44630409f96ea2562045c08b01ce027a66dccdb0f6e153c3aa91f699b742dc63087550a9e47248828cdb12b1441666d9104a16f40c463087550a9e052485b82b91d562d444c950b7a19e097485b50cfa19e44ac2bf50cf88ca433a895c0f701e20e0a867c45d0e893aae80983a520c23aaa809c3a512b12d5629187788c9b18bc48b414982921d444dd81490ea205243a9894916aa0524809864d0c4640647408df10f560c5c3ce8d570cba26fc4af8917126234244b94d57868a0d0c4df898507a21da45b289bd0dea355a5aac149219e19743268b55225240a48958db798c236dc4af512b9e5a46fc25d5129937a26fc76c898496ab0524867865d16a9433e3269013219d447e48b8167138543fe81890f1937e418e83189c2a1bf40a48df84bb1bd247c2867d0cf0eca270a867c95f1fd2270a857c9bf0d82270a84cc4650d6d2d565aa89c2a11b09841c04053806201bc029507d89d21aec4e8506f801e42e2832c47d08a612ea831c6c112be2e044b95029885a15c42a250198f5a2b525aacc79130a2d544ca5015937e26f459c89ae8c9b05243a981490c9a19644ca895f122e1d546718930a0271d540a44b55a0662d52807c26718c140262a78b509ff32624365898e9f3b41444e14e8f8ae210942a24d5785a63f6484f4181868a3f646ab41498c4604740c08ff90292274c4e78e8f0caa26344e486bb20be2ffa747c11d030205247fc80450c46274c3ab89cf0d2641bc43990df1339067e0a68206829306047fc80450292067c4ff8e8f0dee342c3ab87591d6a26744db8561220d21ce2fb8950833f06042a78ff90eb2441a0a4cff9030204740228e8f0dea1bdc6858f9d1d7e151c2a280c5017610b4340868510e6016c0a48759061e067c9024f9d83024022747c181023a01144a88e071d1e3e72804c54f20253fe60c089c09f7b0cd419b8d0a9f3b381c7f5907d0f4d3d164e39069139a47ac49b4f0b926a2c8c4bb4efd891210e2772ce431c8922de03988b69a1b0d0c3d34abf87aa2d9225fc073002a10bc065854c8813331c6d38b231ec5067e05d80c500b6067c0354181830212fc08e8efd0eae102402286230eb23c2c55f8caf1a1a43142a7854509123b9477082911e8934363118f0b0bee253c49182ed17d634327a2d10d22d52afe3ce87a70f660c5c87a8abf126a2fac49b4f0b927a25844b2890b12c617dc35d86931696255277ec045023a12fc20481810caa1d6477e91ab195e3c2c2448ee521653c2e2a2854f21893bf63ce87a70f660c5c7858efd157f099c8628fbd157d3bf64b289632446255277dc48d09120e7c0374d0da0c624d2657c07300e21c022fbc7b315a9102625f8181023a01143ab84091d1e17c42fb8759195e1bdc68686671d6a099418782070d0a32dc2a24eb58f663a32686c76300223d8c766800d001e331c6498d0d106622a400c8825053a37ac71282791b1e1a6c04b85e919e13a3e37a84330be73a842ead02f0a8910260228caf0dee06042f88c0f0eb2195408e84bf0eae17cc747866700b212ec1f288af1df61a142ea854723e203143d984088bab32bc02281810be2047425f87570caa1d6460786f71d1e199c2f983e5115e3bec2a78eb50f4217542a081069df715348ab917e9d6b0cdc8fa8f0a9d1f1d8c0088ee11ec63b346638c93001a003c807826704f220cc4548019104a363c04b8deb0bd617a434e869b140d32be02281810be2303c3ac84bf0eae1e9c343868920b63c2c2168435037201143d383171d1e3fac8ae86670a8e32bc4a1854f00d644fc0464e8fa2463d8a607c6f5181d199e8178f5b0a8912fe0c0811d097e1d5c3338cc18eb24312333c54f244e480c87185450d263a3a25fccc1030217cc08e80450dea12fc32a8efd1df6199c1f3888b8a4a3e72333cebf13ca3d1225fc1810be6330402286f50dee0474333875707ca22bc3ac85f10ec6188c25f86b911163fe475a854f215e480c2a2854719a20f4434280bb018a183402d806b02b6464275aceb521fe24f275ac3371d693fe63e28fd7a3ee197c3d04f45886a3afc86787bc9d1f10646114cc1808a04747038cc11dfa40dc7474cc19dfa011408e8e071e8a1e743d387c5066e33027a2c4330d0e1a4438d4f05a2b246bc036488b801e0034445916c9e032c344a344c189820f8c3f54efd8eae0602611c5e718453a8621981f89c0f41943d34a61a0321df24f0c22f240d1aae21988b28303011408e81810f421e7411786ab21da0d144a446ab8dea12240d6c8c92029060602281ad0f6604744f08045023a19840c087972329060602281ad0f6606043d390f30a9e252475f8feb0686432a32fc54f1e8906b608e865f035a1aac35c86610ec626ec4af902d07d2188c3c082f105de1df453088ef137e40a434d87e110560ea41c683870c0d06b608e81ad22f932ae4648b8a96870cdc3d346ab823a060402286ab0f4d13de19a87a6835b060408e865f0cc201145a187b30ade151421681ad0ade) (ReplayFast.packedGroup 6 0x115c0ec425384a605bc0da4c4b98960b7a927c3391f1d49368168780a497094c0da5249812a02ba22dcafb1245104e20a841308b612f2787c54d1e1e151a77ac3391de903ce07980a0a48b252c5e8894ca47b0ce419d90eca47308040ac523384060562914c2050629487e1028a2aa43b00bc146500b8ea2402c3b591512423442c4a451f590de3a1a885c2b11555402e3aa91f48c5326ec4b98917137a18a48854ea583a6484480586e1001e031c16f8ea51d45484637181d120150ff650d800f1f9a0ff2515c6b7213228aa359c05700aa1aca906cca9164a3a1a904c2f50d8a418c3c3870b0d3a1a6c2db8a111a29481e6de81d696a71da45a947db806e1f6c1d452058d221a4c4d98a1b181e42d428a51ff81820b828fcc5a506821e828fac75123fd47a6033835aa16b0d041fe4f4da16a0ff48768a1b9e9a032450d43fd818e444c1fe50b5867e42d21fec0710b4a0ff48f3c43503553d3637b81d11e9a10d434751bb93ca4262777c57b1b7a3bbc04651b98f221e3418b86b9188d451e2199147243d46de5e889bca35f01c406385470a9a115c60c89e50afe0b7c07a8ab7235e10e400b81d6a35f10d40e9806aa16b3f341a090b4a2a34544439c8731f0d46563d891951ce22e7c7de921ca32b1ec43d08e711f7945961a2828aa2a321cc63050ab99aa2cda53dca7b129541f61a1912aa03b3b1480e877c97f70d0c4a1487390e617344ce905f1392259c83e859d0b32166c68589d7008a42ac8a885e71382273c8b28bfb148545963dd82550d421b8c39e51518986417c62b507d8b9a41f2855cd990b9b21cc8a890ab22ae166c81885990b3a16048ca91651d9a272c2e68a431bd2252a2e6cecd0f7209544a582b10ea20cbc82185cd0701459668d916d22ca1d4444f8984a2cb1ee4818852122ca290c8d0c2b90cbb19743bc51958b02166c818916d0ea246828b6c751138542ae8ab8873215645428b2c65722c942ae2cd90ab1a35459629084b71bda457e01c8eb08bb30ae42ec8dec95931ed432b84b7159145468a891578ea2257a8a8c75122912f963db82b904ba30342d6810517c945268168b7497571d0c5d5873ca15740c48554ee7866a3b9a88ec00d00224472895c7a92439217e0068011001e217a88ec00f11514096350905a999f117c25e4873813e05244e4911d204a44ac66789c10bce273c439895104da417c868896716ea40a42a78ebf237e151c6f487051a16457405d8dce999f27042f389cf0d42259c1768267133a02546e18ccf04f944fe10085fea23f447c4a8512b813e44ac4b34d9992ce25ec17282671b32267289cc47b08de1c52896c7af114544ae133899d0986417c3a7511fa4221e8288ec09f20fb267483e89668ac7025c2b184d8a0fb335c4db5025813e259c136902499cf1d8c6734e9d9aea3a72839c78920e5218e43181569fcf16c47f34f1b820a3c6a538c76314e134c6384907c88b31bbc3d5879d0b36167c3cf8105154218846c182270d1e416c22c8f5c98c7318c6984a9788f62a5a88dcc63142536160408d8499cf146c67345d98f761762839d03120e52dfe3b38b7e80a700b402950e98f1243a26f9cc59236d218e4318df2a20b1d9c6fb40278f12009a547c769151d425e19490969fcf1d8c10a4f1b80e23f9a70ec6831e35363e3db8e1c8fef1d8c6c7404b83a6012a2e6c5cd0fed43fe2d1911ca1e31d9c2d54bff8ed22ffa5c4c06f1711400e2f3900294031da4500449580aa12525e8c76517a13d3637b8f4c9d6b168475a411584ae045283ec60120f9437e9228a22a1bb099c8af434986923afa85bc10522353fde3b18ff69ef313fc7bc4d3f853a34fa704c48b07c110c603a84309a5b1d6c696444188823822733c39b1ccd314e1028c5282c7284458a89ed02c6282a854c0970ac63b5a831c07d00fe0d72772c29905ca238c44289971332419c5b288b907aa3b92812c09f133a24e4575897a82c71b140b18608a0331b147218608a0271b0c4f64fe984d2371a7b5c3451ec51e4e3508792970f3dac5c34db7a0861d3a6abc745181612e204fc751013d206e40d874e91db17a44764ced87a6183a66dc4a30e2d2ef62f090a90a912bae17282671b31233653c893e903717a42f58a0b1af9197e45b87a6856f1ed429088cd0ef1027e32f809f02922ef43dc89bb12be1da415b894918c240648948db721be447a15bc7b90a42206c3bc89c3056e0ae47f4481b8f7214843bc82b9007237c45758eb5066a206c1b18413095600448964bbd8cbe027c4ca89bb137e1da466d8521130a189c4a48bbd0f56418a66dc9bb0ed2197c04f8cdb0f5643c266dc95f12e60b9c0a4877912921d541598cda977b197c87f809f1be2355c3ce465f977a197c15889488cbf197c4af4cdb926233b448b48cd8f6a12dc2f185db01e240bc08d807300e223343a287430d4a1c1a5dec95f013e05243da87790cbe148401d87550bb231841768267132a27866b089168bb309740da81b702663ddc0ab83830406176232fc09f0cbe27848188c61112223bc4b989c3158b0a5c86e49e18f6a37c45628a2f1ce20d0c1a28eaa8cbf027c81287550cbe248c4a9893f10ea234c5de8cda8cbf37c451786ed18c20d1c32f8b74813f257c04f90130f5a31843d083170f3a406483b80b10a9a12244f050138eaa26bc63289949d57)))) (q (q (ReplayFast.packedGroup 6 0x170c0178a6904c20e740d5854d0dd2030430d857f043e119422e873e805f00bc018861e94d315142a380c705760e7401845c39c0238b436e8c05116a0304534426193ca012c320861f0c321ba477081d7018e1d5460c82dc82bb012c70e8e0102ba2794566807300ea1d447c28e031d5a0a5432482611f1e39642e14ef78eda0dea756cf8f17b1380e0259231188f3bdc4f9c3df13e52b360ae8acd0ea232aa566c15d00963874700925d159a46ec7168de70c8e380a566c63b1c5a1a9c7c1415d9c3a012c5118acd188e3ab4918815d0a893e3e171924c82bb01d424482b7084a12145a386491f2a05743104acd959a3bee3a8901513850d961b292369c3b38743a8804b1df6153c1b58f85a3762fd277dc751009638746238ead144601bc4e1804b171e39f65dd8e7c9d5b01d40398baf0a8939f64a3858b1851311e51186f11d7e311c0374e1d8ea2012c3aa8e01235e38743238ead2376306471682d921b62ef40e68e7c9c3b1d44756854f237638741b54ead98c21d4456690209c5b380492e8de70022003c0188a369c3b38043a8804b24ba379c701c0110ee92ef630f8619045a1c0a5dcc64902e2187a566ce010ea2012c92e8ebf0eea191c51b80311517311c379800e946f3f541bb477587c20ddc37990ca8dfb1c0c70c45cd8d7a2662248c61b02ee04dc9218f7c878b18841bb813724850aee30f8ee10c31027e32483e1146e027a15bc489090a186214ac61b091a187a04fc3e1005e187a025d00b00961eac2cd8df1013e0cfc1a082951ce2483214ac04b0ea21d54805859b0f56027c6f88dd90b361e741a0886b0dea122424188c9177a25cc2a787871261012e3b58c610b9a012c88581a98ea22522025c7510eaa402c02587b5052a16642ce82b7078a148432b84b70ef23ac415d865724de4a1c0d443c5856e402c14a8581009640c493b8953248a2a2c7c742b7a0160a542cc804b0f6a0adc2908657096e1de47d28eb0856f402c14a8581009649dc92783c50ea22ee214ac7511292402c3a8804b056e12443aa8c610dfa0a543ba83171c06153c56689c29c0712bc03a87b50a8a3cb42448fc8959b40c43c78afb217e33aa541cff9130d1dd6805804b056e0a5437e807524ea0a2c3da87730eea49ca15bc657056d0a5663087512062402c92d86fd052a0ce4700800700961ed41f2828b158e1dd42f185df052212d42a0817507920e7c01742958022369c0078fcf19520034890882510660a4414a831703d51bf6805925b00961ed43a88659056e49a425786fd01922b1c2f08a6b0ae240bc0b583c904b23bec3a146fd8a8e1534817825915b51246025900b228e124482b86a52056451c743903124ba199c18b81cb0d4a1a244a986b90f1d12463a8924f24b643b2025d0310ea2402c025858123061d442ce859921da1d5484481d10922486c9418e2d1c39124616c82e1018214fc2a192292415012e3a88949150640c43a8804b062e4a044e1404ba016496c3a88a830dfa012c70084910ea218a2248c2b321663f6c566849110a92a0e3a8875520162a0c6a08ead1c064a0c1178e1d8d6e08144598e1d18953ab66a080071c0203047c2926324520d9475688549a8301642b88d409507402c3a88a83247a46fc2a7902f16d24442541d00b24b61d443aa800701822a0c84591bf086615c48178f85245242ea845d0ed03a23bcc16c8ee124f5012e3a889952062402c02585810b32167486490ed12924604844c3391ee63bca025c75118c2012c4648e9f93f225ca025d00b0ea21d5474f804b07c60f949328ebe809743bc025921b1c064a0c1e481d10d6e080c10288af21163adc44b404b9c0249f4930804b179a311c9328ee1211143be877921b1c064a0c1e481d10d6e080c10288af1d6e464a877ce0124fa498402581d3188e40bc9328ee123213a7e80587510eaa496c0258573205e072c932923d1d3e3804914836524c643ba932d02f039615cc2b8926508663a7c914868ca2bf1ee429091a122bd06a632b81a91d0e1d0c3a282292513373491482d8a4df38b4937834aa50f195c0d48e870dc61d0a90dc571085a486c716834b044e1a3a905c8e10ec2482a942c9c7139a497e2f386789c070d2c2ce80c71c06497c3335283a0b644441a5902f0b3a3502940c4e90f1d124625583d9175e1242912c933244a2712359c6b3245149fe14183b100dd49f62ce925ca4f7380403a926300da422684488ad23ff47fc1b24367895e16643a1825b06ce40bc2f0464d8c9a26125f1cbe30d61176632c803b0bb149e656385e08c9b19344dd52778b0216642ce885f223a227c766527584be07cc0fe82d8a4e712bc60585db205e314c5024f0d9e1a016a849d02f212549c6038807504523b8417082d9036203041b2526f84421d0a936c6a1205549ae0e58dcf0d1943264e591d3219231d44c75269856629ac550828aa4cf095c0a6803b036d499618b90310d561ae43c789c29d3f40bc6a18bcd24c1012e5118545237e3504930800f00963a7c1008eaca4c710d475f902f18a642ea930c855086a3afc2b883c9116622bc77d83e4a4bf44440e58c5305bd49768f380c71c02444c03551e780e201cc8f3525b818e01c419d8eec8c53232431489bea4b30cb43d0525780e646ba92ac89911ee284a929c89111de284a928c07300e2031c03581ab03ae) (q (ReplayFast.packedGroup 6 0x98602582650c760554050826116aa2d5e6f386f303a21a3c2a1921f18952d562ce90ec84c302842ce804b04ca18ec3aa81550b02436c130861513ea1dcc8ec49f59776248c46489f9185225f2130c265009618ec357801b02aa02848638261156a442417042618b860982132c26502aa02842d689f504ca012c3aa80a1018e29a60828a19005e10d46748c1905b528660828eee93eb09943bac0a12136012c0aa80a121b6031c08285cda40e0b82132c04b02aa02842ce82bb11a20b5c201875104c9100e37981d10d1e2ad421a803085af16742fc800d005d099602581550142167446890db02ba48ea10fc223043e186a0aec2250452186a0aac04b0142123c2458c6f247e01d4039815516da05e41a5826482ab012c3aa80a10916123c6378619090e166403a807302aa2fd445991bb08c642f44f98c1e82ab166403a80730d5e006c4f98c1f217a279460c81d71d6d02860ae804b0142055432087b50dce12bc15b87430e7607fc2ea4265a2ea2f620aac0a102ba0b5c0ae826500960284201815518c20a5415b8179026615142a7902f13ea0c5c4a986fd16a217344cd46fd97761e3a132c0a102ba099416bc2d70a8a11f479642d78142012c0ae8751080632aa132c04b0142055403a8073052a0adc0bc85450696153c5ab8bd882ab012c0ae80a1080601d40aa82650c761abc00d89f324620324700854d064e122470c426580960adc2a2854d0ae2032403783df073e186424182070ea20f22103c7b90a4210548d0803882ab012c050815d0806055431d86af003627cc918804b0c7632ac511415582ba012c0508755080601d414a82b70a8a15342a78571205e032403783df073e18642418b570dfa09940be87510d5e0f240aa82070a42105416b8fa505151bf62a781731e6a31822f9cb51133d100e21986f10be502860ae804b0142190420186fd002e2bc40078771818e3c3a37ec15d00960284320840306c200bc84987710eea06ac1ce86fc8eeb190403881c311a20b6237ec77100960284320861905761ae406386fd05b51dc602580a10c820574201836114d200bc84987b503fa314c39e86b90dd2004406380070dfb0c5c19d8bbb0f1e254a201c6dd20ae0f160e586a50d110d9600b801300e20cac38183c482b304cc09a81590c4105de09981350c3605662e182d881431bf400b815d0142012c3aa875111923c3c063923702ee1924323815900b212ec5c58f2c82ef005c78780c7001e05dc0e692370ea21d545de88d10922088c16c836504021ee40ac82b9036a1de4201803a86cb005c60b84390a8a15342b980c706c91bf60ae80a100961dd431d86af0c921d541b0815524621dc484980591a9e0c0c86d80c722321bf23b8c7710ee91bf61b092310c9218ec3aa81550d5e15342a3839d205e1bf40e1912505b91dc650c804b0c8e02840ae876d0ee23dc45638007189603f486d4a198096191c0ae8755182e12ec1718e171e591dd6050815d00962ef43aa8361006229a41ce83db0a9e15c481781ab00e2234450c87510d5e1dd43dc8d4f1f2a3eb40aa47758096186c35c875516aa0a443ba4b55844600ec9384a1983861d5410f81710ea21abc0aa8b57040d282665a89c28eeb2b8c464894f1b761c4a050c04b02ba02843ba86471412415c3b687711ee203f400792370406379a504d25d15151dd605081d302ba012c82b805518c2282418b88d106760cac06382df05c6286410086b9027205b45dd8774941349747168203246d02860258a090c7605746a0905701422d5455b86f321d92d565118d43001a314c6f34ab7916a10d445940a1a0ae01543aa80a0941305740258d4120ae1d5402a8a090143479c03580a1156d28264688e011c5a00bc354843500221bcc45947758f1e27544be8c7312410d860648a091445057602587750c82057472c801715e2380c03986e7052a2b4c30c81791f6e0d2c3db874306c22d52756cc190a8d305e02b8c169cb3012c3ba86411c061b9c15b86190a9a0f7c5f84e038eea057402586411c05389e4f2857f03ae03dc75b4e1da06e0daa5b6c4331c391dd63ba8b6d1df506b615b81ac9c3b1bc451c4e19890a38625b6c04b0ea22fd421991bb0a8928267e18b6c8eeb05743ba8a0906560ca40074a098096387431d864702ba1dd400b80131412170c1f083770c42031c09b8f8f05bd28260258e1d0c7619243ba804b0eaa282400792372466379a70ec15d0096380e468832b14112b3649f903708b528263aa91ae8eeb05740258a0906560ca4468877521b528260258acd0c761dd44e1815d1412031c86d83391cf92826025875502ba2b343ba85c30a9a151c22b89e5183210e4713839d04c21bf23bac04b0c8e18ec0ae8e03018e032416b87751d7e46ec5044e038096191c31d854d0a8e115c21a857f01ea2adc0358774959b057402588d10eaa495a468c2bb154228c430d45c3845e1c0a130c22b0c4105760ae8e0100961904130807300ea1b9c14a82b715a618641ef847f00de05b40bc813717b20b8406085c30f6e3e540cc873a8b870f2c320927517661ac44e18c79128623444a342618096190413085c315e2363400745c38f6e380402586410b8600bc53489e524a20aec00883db04aa1ba45d54261809619041308af1001e031c16d812101ee151a090c121020d0986700804b0c82) (ReplayFast.packedGroup 6 0x14fe00d839f0a96119c30a80c11812016a1b0c75706160d84357801a86c30c2c3a986690a7e1dcc1b0856f14ce151451180c7106f20dc534816d0df2384241bcc2521d90d863a9853f188e31bc2a78b9b0df20d8478780c714d220da637c7530a7e1dcc2a380c717361be48764c478a7e1dcc4f9801118530d046c6453f8eae14fa583cb311aed14fe2d1830b0ea619a429f90c1003639bc8bb8b548a7f16942d1920d06161d4c33485a30df605c429f83e10c4114fe3a9859b067e3e6429f830b0cd21bec6189177073a152c06086af0f8a119c7ca8251160e016a29fcf7b0aea14fc0e181d90f890c2e185875718521dcc89d8d630d0a06aa614c30b0b46169483a82ba86170c2c55a8ba78eae252255ac7731cbe0cf437c905324190c2e2d185a50b361d5c18586e5174e3df43d887990eb6057410f82e105b203049148c1709721cfa1b2c2f504f10b767bd85750a7e070c12784b906ca0b72248c1711fe10c2e2d285a309222ad4185449189220cb42cd8c310b4a1abc60c8b55080605742338c279f2a0b62248c32d03410c2e3a985a30b4a12442cd87c5174e1bec5aa830a983f273c4d98b61131130662d185a50eed2e9e5d38f7c97cf0e7430c465f8df2197a5c5c6e5145d2db61a18e4e96b70d0c7cc4b579b7e104a5aac5a30b4a004259ec5a30dea1352578c00d002200b2125c1c5049608c2545c5a315490556320815494d71eb42d28e8c918b1bcc749485b8de21aaa3bbc3e1057512fe0b98a6a88070adc1ce82ba861319240b982b31eae187c518828e855b1bcc34741218a9a151407584be805f028401785a50682031c6ec8df105b63ab41848120835b0d0416b402f8142012c01786410f52376c73881558dca3df2017c0a100962a2c20181ad067a1ddc01780150192216c16d85a3241a3ecc50d82ad02a91dde19e8b8e805f028454581ad067a012c01788c50b4648347d987771f3100be545802e956b483437d8f209517028402587ad065a37647cc85a3241929a600b800f07c21bec61d41ad814206b40258a690c76168c8768a1b0eaa253c4de909117d529a605081ad0b46012c248802f001a0cfc1324491801e3f3437d8490805f1d440174a19867e3e62017c403014206b42d1804b005e286c81f402f802200ba4fac6fb00da0f6c30c41ad88060284025877310b606b4462800f0eda2a92462c04b0c76100c42d804b01421dcc876804b188e01ba42dc04b01421dcc00980c9144600342a68433084a389a3b9c33f1ea906b63a88773001e012c5b681ac8ee70284025802f0d0a23447aa80108d0b1be41ef8618880702846f8804b0b361eac1e4caa510d50d96629873e83cb05ec30e4155982e306442d40f3844a2ad2050c0a103ca167402580f30c8205545f28105018e01c479583650dba444c70d43658096055407981e50142031c08286411e562eec0bb858105ae124435c840285af01c42e641e580960284079864102ee05543db81e50b590986578800e83cb05dc0f2800f05ad0796374825515c22f9c2e581e481e702841308105018e012c0aa80ff00e203cc3248dbd0eda1dcc84640f38ea2028413081551e562eec1b2859d00e6160407983c907c20e74674854f13ca426434386b913e90f2605082610b3a03cc63c81551e56041406383652226012c03886190c3e05f45ee83c900d62ad40468685011e33a42a78b3e879310d41cf83c919d103ce050826102aa04140638365222627ec462806b011a03cc2bd49f58f1a26e44ea8b5b131d0f2623083c8918b0d9421a80a104c21674025815519d2279484c86870d72031c2c083db073e118488c8bbb08071e344a943658142098408280c700e2055402585cd00e201cc381801706ca3774248426184c20284025840313ea18ec5ab88c516da003a462c04b01420554130840313ea18ec5ab90ed0c762d5c324923f090e123c5fa8ea102fa1a3c4628a2b064e0ac416a8ef693eb05dc2d6440380961664201863b16ae43b2201c59911a20aec545859908060b5a130c04b04c218ec324815501421d544fa876d0ee6286491f859902f2387250cd0db246e48e484b49f58096098431d86af003619240aa80a113ea286491880c90b5a426c7c7923f155e05f250cc9f30b5927d602582610c8e0554050859921b60ca44fa923107c2431c55a49f582aa012c050859921b6098431d86af003627d430a8155009602842cc90db0652098431d858105222eec4df8c2712a527d619490c7073e18462a1842903b1098602580a102ee234486d815d05b20b8c3a8909c82ab028402581550c8205dc130801715e2003c2ce80c7020a15ec88987551832305c59e4261809602840aa864102ee1d5413086dd192e0f1461b80c10c2216745344775a0d613ca308c8d108063df2130c04b0142055478d86410eaa05dc4688261005e0034132c15d15690986320817711a200442d686e902ba087c3da875125121cf20bbc48b091e18620acd06909e505560aa80a10b02012c3aa82610ea205dc3b98159018e0414794911313e9056602580a102aa1d54130875102ee191c3248017001e48dc5ab923907c205620bbc17700e2031c08291130e0612420bbc8d1001e48dc0e68b5723fe05da130c04b0eaa055405082650c7609843ba8b5721da031c50c806b086a33a48dd86870036184445747758eea))) (q (q (ReplayFast.packedGroup 6 0x1ecc92c47a58c4a18ac4c5472385ba071c00d87530e4626344e789c91db2274c3d7911e8e471d6c16e81c70ade151453387230f5e2eac25a84af08721e743768baf02021e82391c2dd038e1e942b78545083216c400d84cf0a56332459584f5140a1c8c4c58fdf1251281666488f7139a24d44bb8fa1108e37ac8a1869b23811c8e6648a050bce18ac8a187231ea21a5c34c8fdd076a0a648e04b2b85ba15bc2a28a6700362cac83f8405995e1012571c84702c51e9616e81c715c6299c063856f0a8a1ebc5d584b5095e10e45d7833f0f492eae3d78a670ade49e2571c75305ba071c2b78a670a8a031c571801b23552cae2b787571ac613b2571ce5f067a12247b94a0592ea271c9118932838f1d4c0e38cf68d9b397c4a841c78eb6071a0a5c259029606da0e3c6cd038e006c16e81490aea3dec2a78a0523ee1ec412d8b691aad2816366801b038e153c87e8cc8838f1d4c00d82dd0d9a3dec2ba8a050d9e0cb470083030a9e46ac7038d6d2232301c38081c70a8212340378c6b06d52816366854f0eb6281255ac0c7241928163ab8f0291eb1ec43d0485586c241dc3bd835712a91b3636682dd0a8e02c43ad875710aa0c5c60c485580361d5c82182dd0ec61e9c35c89bb0f0639244a446cf8f624962366c7570d9a0b742a380c70d9e435a3c1c62b13091b3e37588f48d9b006c16e87530eae46ac4ee8e070d722caa1e1c73f0d220d821d9c33f0f410b762cd85a3076615d425c8f7b0a9e1cac3a9801b0b4a04741e18d0b0dda1e5412782dd12f61cfc4b382e70d221e0a1e1c72b00361d4c08e859b0b460ecc7bd85170b4a160436687b104b61e541e18baa8d9b1cac00d8753023a166c2d183b30aea12e47bd81df0aee153c28b86cd0dda093c16e873f0d6243ca366c59b0b4a168c2c08b551d9a003442f800f0a2a18ac1e88861104a20cc6bf8d770d9a1b3c3e442dd8b36168c376833f05b90ece3a98cf70e56006c3a9811d0b36145c2d285a30b020ecc3ca8ecd10be0f443158d7f0d7219c67238e8687671d5c1d945299afe215430543b387661d4c2cd85810036145c2948ffb01621d6c4de89bb130a24c44af83d10c5637ac6bf867121b914a63ad852912e624c44af826705320d92294c08f0a5121563668e4487671d4c1d98cf68f2b1bb43d8825517550ece39587530b36145c2d285a30b02006c1d987b1065a2ea43cf83c39d9a217c35c83d10c5635fa1d9c79519363fec47087570eb60304395801b0ea604742cd85a50b4623d41d984b900b60f0c5aa824f0e7e1a444b989f912610ece1d98c17039a21523cac7570b361d4c3ad872b003604742d183e50b4a25248a5920d0f2a2adc25c8ab500aa093c5024ab780b2305c5344ab58b46016c35a80c10e7e1cec2a5879908720b8410e8b5494d3168c2d281cd067e312c0648a68940b2eac39f879924522812534c2db05b2150c88081d6839b003c0e68fcd05b11cae3ab872a8e6f0bb4499472b803644a44dd41a19f2a0b6a00dc01b034215bc2cd8a6713fe3afc5ea810107c22a8476a41a18eae006c37781a10e6e2f543ce8349106e43fc1f08ed50c322a8411586450e5604041a2868921a607240be4837906e1ce6377879d17aa1d4c7bd8ea10e721f1419b8d82906f2f5437789ff0a8e2ad40808d828e6f006c37781a10ea6168c2d2830b11621cdc60982ad8dde0ab421a83e11daa2a841128de50e561a22156c2ad183a089c6f247378b461694534801b0dde22c418581a10ea61cdc1f08015086a341455b4737a02e0aea00dc757106e006c0d087370ade31bc3d087af18e51cde571854f0e6e1b941b5473795c6153c00d81a10f3a31e439b4c478f4e197c4684c098f4e30241a181731efa121430e4c0998120d1a571c837003631bc3d386b90dca2cac6238ae298df151415b8c6e988f068400d88370ea61ce462386f918de1e843e28b11129131be2a3810111a1311e2a287a718de0cdc15b8d82906f1d5c00d81a1106e3554623854f0dca1e7463cc7b121e5311e18b85470eb602c460cd07906d120de6558753003606842a2854718322324623883718e71ecc46490a698df151c2a287a702020d1c0b98e111b05311e7aa833506c234b260cc01b0a8a358c2a387530c46068455a88370f8a2cac35c87a7066e41fc2944b2b919226fc4c28b2b135d20de3348a8b0f4204040068836956b1d4c39cc6fb1eaa1e7419a87c480371d5c55a86e50b4a168c0d0801b1efa30642a7873898332ad42d286e500361d4c2cd81a118273064201861922a60e64294401b956a168c2d281a10036153c8768739a1e6076e3d88e8a8037168c2d28a6900362d5484f401b8b46006c1f08ab50dca304a00dc5a5034200540ed801b1ff6373406541db8ea6166c55a86e50b46169453481a103b61e7c1158621073a454c29441db8dca169439c8799182600541ce86150a9608c4065805503b52ad63ab8ab498131bec7494ab5834245f24f9d12f12b91cde3ab836a89ab1d5c876436193f237ac4aa41a183421bbc50d830b09aa2f541a08d828617168c2d28d8283430d840d0830b0c722ad44a4453f93e600420d0c5a30b4a14fc906833f034114fe2d285a314d20d84372853f1b062ea403687b10192238462584390eb6305a29fc36106161b9485b8b5514ea1ce439587370a7e150c1ce919f05c1) (ReplayFast.packedGroup 6 0xa0e141879500b60edc05d80108f2b015c214806b01950b763ab82dc80a7004402942dd99560b743a985450a8e031c5cd88c909121e543808bc9180d1e563b990ec85bb1d5c16e47378e6e2582396c34305210b7616e879b0b4a168c770829112910b76655875b05b91cae1ce8c2e888f113422385b68e4b0d0c7ed42dd85ba3d2a308c3db073d145e1a1828b1fb60b0227bc661097300e420842dd8b4a168c906875b09720cfc16e8f9507f734d478642dd85ba006c02c83b907f6152c584917514d10fee19f84b900b2218c00d83b90d5e16942d1854301920fec1cf8a6900da0b8c90c907b137d0fee1dc846700ae0fec04e84ec89731d4c191c33f0f8a1e7a16ec33f0b4a168c00d87530f3e1f1419184b908723e5416e44b98f8a0164431923700da03248ba8c4a86470ebc1ed8621073e089430842dd91c20734036401b8eae1d4c00d89c0838f1bdc0b1c4f71f61048685a8d0a8037058c0e38121225a1d5c3ad81630242071c2b789ff0a8a10b425d8a6705ba03ec2ee84f500361d4c4ee8fdd1d7e03140358123216a01c48f887b30cce077c05885b10cd6133c3c4852b12be24c487a826716ea37ac86e90770382114410988072382207c14c832285bb1d6c090856f038e27fc16e86f721d90b760b181210ade151453382dd038e3afc21689ff0f3a1ecc5028f0521950b7609081c70ade27fc1b241218eb6071c09086df02c60b743d343ab9d7e15142a3842d017630148ae42dd82420b741d58163066e12e21d5c1c7024243fc0e3816302420b7436f87a70f3a0c5c1a483690f620eac006800f1ec6369c7128d3a8757281482d42dd838e058c0c2c6df078a44da090c75b0e4a0d3c16e801b02c61d4c3c48517024206143d28fdd075622044c589831252255c6be8b750fe2153c2a380b120ee4374109832287571e947ee86b9099e13043ab89af137e35e42508a77117e15941e88b53075513063ab895e830b006c3ab89ba82430b7409087530e4a058c0c28e0716863a1a090c163038e006c4ff8433024215d426047258ea6058c16e87c51fae06140e387250dea0044395472585ba1d4c3e2818502c6381c3d183470973040465b854685bb071c0c282dd0dea42d490642dd8ea6058c5cd4185830a058c0e386f709ed06163a981c702c61bdc7d8416385ba166c2d1801b0ea6058c5cf818513a604743ca41858ea6058c4c6859b136e006c4e481c7173e286c4b388ff1142145c82f84cf0e4a099c0c284a116ea159c2b2862707a20eae1f78d750fc220ac1d541858bd233620b1c1c705ba1d4c2cd801b0b4a168c0b186df023a391c3ca8e8682c71d6c3a9859b0a2e1cb43d2801b20be16942d18581038e12e40c28b550a2a3d8c006885f001e331c24d8d791066209400c8c7519ca058c6c04185838e1bdc3a9859b0a2e12e400d852b1fba0614440898b130624a44ab8d7d1af20bb41338deb0fea1a4467a41858b02166c3a9851705ba1cb40e384b900363f7419a905f120a22bc0c2854f0eae22fa457c3a107a231d43a4868b1ab906160e3801b0b460f9445785810b361d4c82f85170e5a0b7425c8fdd069e082448286f71862169452383d118ea1d2430581850d224564668806d230e1a247829155011906164f98deb0efe126c6bc893705de128459a83f3030a283a482c95d10f22594492849b07a235fc63a8ce51aa6058e36187491c1e058a396c7530b36145c00d905f0b4a168c2c081c7099e261c4d889c71d9a2d8431884a10412286c4b08bb50aca35d4672889511e61f8441583ab07de0f3c64542dd8ea60b7467b468b993a182a2dac75913750b763ad82dc897316942d183659436483216ec68b0742071c2d1859b05ba1b7c00d8753023a12e4384851720be16942c084cf06ca2b8c583872d0a2a3d8c006885f001e369c6638c931066209431583d105321dfc5da91fd16460fbc672849b03de16d467889048e5b19ac29582091656220446f896b130624a44ab872d176a4584591856503de1f943e988150ff2078405b90dc96571b7c295862b16560f4463a8749127e182c1a18c9c965718ac3968b2b0d2218ac1e883ef092647dc39f8faf0ef616d41198c4f06b92cae7ee888d12ba24bc8e490f716460a6422482eb03de2102583c52b112a23cc4ba8987136224cc4b087370e5a2ed45918ce5093607bc58a87f51ece282a571c761140b1a4439643658b3616942d1858114362d541b2468b838e168c2cd82dd0dbe006c3a9851707ca417c2d28581115e1d6c1b28a04897315dc7bd85750a7a301425c868b03e61cfa502c11d0eae1cb434890ed227a1a24695821d0e7d0d9650d83fd0a2a003442f8ecd1b4e331c7128833104a18ac1e8829905ea09dc63a87490efe182c0f78125160d0b763a9859b038e0b745cf87c51dd6254216ec75b06ca1d4c2cd85170036071c2d185a50f8a1c8c57183a105ba3bac5aa875721950d963a9859b0a2e006c0e385a30b4a1f1482f836507ca22bc3958757140a1e7a571c85f1dd62502502c72d21961a4482d472b8eae1bdc86547239d9a3bac4a543658b3616942d1858114360ff45aa8515001a217c7668da7198e20cc41280190c560f4414c8e2506ca2d8407085651afe13cc67286c30e922b8a16ec62b1ab9071e0e3872305ba1cac56c8a0516561bac755833711e92cae3d9879c940b)) (q (ReplayFast.packedGroup 6 0x47e37d832281f3130c325817109e60f2c30e40cb84ca27d204ec01b0b0203e408f9151019633241da90f91ca20b941338dfd013904e64c583eb02b1047e07c801b0f8a2d6c8118947218a0d843bd90e081f316942d1833f06461bec77082912355032e3d289870c62271a04ec99b12fe27dc4cb40539362264c44f89828037006c029809d0b361ebc841409d80a6032c36f801b0ea605d407c85771ef6301404e87b1031902763ad80f90196153c04e813923ed03e608f809d00a6032c36f89ff075619c4065809d00a61b7c1d5811f13fe006c548800f1d7e1d4c6858031118220cc412851502ea369c15280f9021e06147b191fd1d8a35e4694856510ce065650883191a290616065809d02730614029411f8036014c06584b3027215dc08f41398eb6032c50d8071013a151c75f80530dbe343403a801b09663c1415e87a6813b032c2d185a5027202720c6c25b0e7904e602981390dbe19c209cc0530f623b9a07cc00f15e2043c2dd849308220ef4876409d8eb616942d1805301961b7c07c8f7b013a1d5c29e9167092a427a07cc13900a616942d180cb0dbe063407c8b55198e00340078f631b4e38943cf83171a7506362d285a30f3203e4654915a81f3014c00d80cb096603e408fcc0503ed03e62d280cb023e04e43a9851712a20c3c457808f01f2150c502913c827316942d1836501971d6c09c87530036014c0ba80cb077a0ee40c68ad90f6206540d185450a9a153c2bb8f7b04b62b5c89990b1076d068e3d88b1f173a12b456b873b04b61ad20cac0530f62006c1dc8f95065a41742a2854d1ef6096c898418d8036032c1de8139031a065458f81cf0a8906560c6801b01960ef40e780cb031a014c00d83af077a1d4c09c81750a8a151c5ce8485016201d4256819522e60c5c87981a300aa373405f873f00de08cc12f816b051a0a4c42a893083470ee402d84e306d2068c20a41958036032c1de8948819704e402980cb031a06543d882dd0dd60c2c2bb85751d1a21721dbc8bb0efa1e048e4869105c61d14447837e8617014c375854711ea040475542dd80a60a0e3d8879c832b1d5c0c681cf0329092e0b98f7e833b0edc2a64195831a014c18780cb02721d4c00d85450a8e2e9c0ce86eb1d56031408087a105220a2c38e8727058205ac0ca8e5d050506765d381390a8e006c029875302ea06342a2875701961e9c1a28369175e067489984ad084a121402d8411034700e412c83c2833b015c02a8dcd087212b4242873f08223ccc12f819d0519063609c80530eae1b3c0c6854f1e05063606581390a8a151c51180c7175e063477e848900b2305c007884f03ae35b20c6c13921ad032e09c80530dda1d5c06541758c8604720b4c17b11b904e63ad8138828b0d0c0ba8290827316942d184d50eae014c37687cd12921d4c28b409b81c2446c420405385ba014c2cd856f0eae299c4ff809b017e437c06291330dee032e3d383431291026e3ad82dd00a6166c533801b0eae15bc4ff8ebf01361d4c28e918d0cce01ac7a380fb0392177c3d991790582466204dc0710dee068c065405380a60b743a9809b0272139c0e389ff2282151a09cc09b0036014c1dc83bd05ba168c2d2800d0dee13ac8cd88b28137006c02983b9075e0ef416e8753013604e40b484e3038e432c85a806b028a05240e48b570072092c8c84169967a069a0a2d1b321a504e600d83b9075e0ef416e873917aa1bbc4ff8f4711a2364c1bb409b8036014c1d783bd05ba1d4c2d185a50136139c2718139226a1bdc0d181690cc200e45ab409d8b4a168c04e800e8273168c7a6409b8b4a168c3778377061622d41fc8aee80a71d6c16e809b02721ce42ba8f7b003605142708053002a0f9c0a483fd0dea12f40c643fd85ba1d4c7d887a71d420cdc00640538272138404d8575028a014c3ab854f13e10f9e59e90b50019069e03984331e0d014e16e801b167a0ff485a8052828b0b743a981c6819701c450d80ca8273026c2a382dd0ea6071c09c80c5152104e600d809b0a8e1d4c16e81c70eae151477c842d1d7e27fc0d3883702920f9c20884f7005a003c05d805b028a072409c824b82d62e9a0d3c09b0a8e1d4c16e81c713fe2ad20c6c3e70819026e3ab809b05ba44d404ec6f71161026e3ad85a50b461d5c876875300360b743cd809d0eae16942d186f70136069c0098015185e092c1a1840109ee0a44667818c880305bc7758e0d0f89092e16e808d0a8644f434890a51245069e0d18c2102d2152c33080391df21cac20841a380ae015445986b7086a463a0b4cc210a9610d4216806d00b605140b491c681370b7437b875300361e6c04e87570b4a168c2729153086a10b477c872b081e103427b81a70346471c03687250136016c8c3824b057b1a448528368838b0a7c491409d8eb6006c16e86ef0616218c3cd85a50b461d4c3ab88810a8610b420084ed011e027404d8c3f00b6461c0e2820503fe2db44a888af066a0de41188171057922be5d089df12462ca449e409d813a22d402a8a2b22b11006272808d06ee22d42008aee9103454c34784ed044a057432588bc90c710d4308479b8b4a168c1b282dd80360b742b7859b0a3a299c2a2879b173a01cc25591710bb51e6e16e859b0ade006c533851d23c213b216ec75b0eae0b721dbc485073a3c3a16ec2dd1e95) (ReplayFast.packedGroup 6 0x2740bd861b0c76265208ec01b00961bdc2d285a30456089c4688ed50d1e191c789409b8136014c08f811d1436006c0a2915120be27642c082bd0dee391c50d89b1111a23ac4ae89b51a3e0f4c5568de913e6472449789150d361dec2b5829d19e1047e08e801b13b2160415e8946823b014c50d801b028a454482f809b13b208242c0888511c6264c4cb8959023a266c4f189431afa3bc444284f30e922cc43058de902be244208ec01b00a6026c0a28993066a276437b85810f62095408e873d0e861a44249811e828b006c0298a1b028a26dc4ce856112ce2dd47c44145830a1d8c029801b13b21bdc2c08145149a35220a2c1850ec6014c00d89d90dee160468f83cb1daa089434486911e01026e00d89d900a6286c2d285a30b02053c82f915102d2047404d8145057a25c20a2c01b0b02014c50d814f22a2076c0fb814506863b143488725229d07de4ae91db16bd026e295801b0b02014c50d915103b6082444288e3132625b44cb8959040a07dc1ea8a791d8a159407982e704ce0a6413c8a3f03de026a102c62d132a24443508faf09262c9a0fbc3430b0213cc3a4868a83b724fc0ed893c82d3417c4ec82090f8a3bac39189431a3e0f5449f8cbf02d2076e81b8a7882d32a044ae896523b639d447885b7088e31140fb8d72829f006c4ec80530dee16942d181db029e25440b4817b055a186a0a7c053040a0f2c2c087631a3e053a102c6f70b4a168c64b8c330559053e37b8a1b0b46006c4b6895905ce1dfc34891870d12053c3de822511ba0f820edc0530036276450d85810f8a3bac6f2901b0456416c76a86910796347c4b681cd9d8a25620a7c6f71a92250a04ec01b1285014e00d8053013a012c3d68e8a813b014c00d809d0197465481c409d813a006c4ec8053066a160406586ed0f62095408e8e470e7a1d0c3488493029d03be1bd83811f2a0c3410280ef0625053e4a3811f8efe16ec1718c848197027482f801b13b2014c19a85810196047c4da92271729023e2618a49167e1e0404782e304e2053c4f3411f823e26cc8718b94823f03e4312921281f3294c08f40cb803614ac44288e313262664833899b132e278c35d8d7f07aa0f4c3498bb516ee2fac33b8fbf0aca07a43ee409d8036014c0ed9039013a006c4ec80cb0ec6014c0ed85a50b46160400d8d1f07960aec31e90a28197027402981db00361604065409d80a6027400d81db1332266c4ac8693003637ac079c0f91255027600d805303b640e43b1809d0036014c37d81db13b20cd42c08d1f079630ec06581cd13ea03cc30e41cd8c7a04e646490a08197276406589cd21c6307a065c7631a3e032c2b088f116ee04e2065c3cb0df6377c4da409d8036014c0ed8335041216942d18581133a26644cd8bdd12222fac17181cd013a265431e80ca813b18cc4c9869311c622144bf8f97166a1c4411e86bf1aa1014e00d809d0dda014c0258f2322550af62b08b9483ef39d43e482f71629068e1738bb51d8a1a6434b8b1503461d3c27981bd84d609920d1c7f50e9a2cc40de8ca0831b30b40c689b312c6335c49a418d8bce31940d140538036014c4db897b133a38dc7c340538036063482f89d90b02014c3ac89950412347c4dd83d512e626bc816808511e21e0422382f724a5014e00d8581013a1c244ec818d20be07dc02983e904122a0468f8cbf057a158447885b7088e280a15ec4c3136226cc497897107a627e452480790d321a5c1348a0683ef221447189931332419c4b6899712560bd414c877f0d321a5c5da87e5162a20640fb874f09e609a4132c3d3141507de3a68b3104ee04f4827405380a6006c0c689d90b021d6474441dd8f0626ea07cc7591329014e0c6905f00362764104858100a6454407c91f721c607742b084c30bce068e055874e81f32214471899920ce25b44cb895912fe24ac31583d10a51014e00d8581031a0cfc07c8053067e168c1f2856111e21e041d08ab705c60fea07cd05f133a419c4cb897f0c560f4407c860a831b02740c686390dda186c0bd901b0036168c2d282bb079627642c08774831b006c740833f22f5027604e8751013a006c017818d0eaa02720c6c95f229224c204ec09d0eb2006c2c0818d13b2417c04e85a31d12265468f83cb034625341a18fbb0cc2149401c8412834726fc0c689dd20be26ec45c815b0e5a25220c6c09d0eb22db44a4418580362fec7278942813b02740bac9cf127225ec91189d2813b027482f801b13b216040ba899b139a24dc4e38d1f030a227447d82091fd1061600d9069149105d600d809d20be05d40c281a313ce18940c641a382ea027400d905f030a068c49a8e73126629fc0ad872d1245068e0d1897715d6258a0d1c4c320be06342f388b918ae056c396893c831b25d45758960830b25b449589e31dca25620bac09d02ea18949124175867e027482f8175126a39cc4998f2f14fd05d600d858113b202741048175133226cc4bb89c521520a644d9889921c616dc9048065188905d604e905f067e488c4ba88b902b60a4449f411f942a45ba07cc15b0522250a04ec01b023e02746cc8938813b047c37d809d003627642d285a30b021d8c07c863d1eb205ec15d83cb0ee903e64df858113b232fc37d8995135e24c44de8763041203e4627889112be25cc48b8e7705d2324462286bf1b71)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a2c3d6865e840b001c00d802f050629ac02982050f420d143aa894317423b6c630435f873a0f82141c205000e006c017804b011e014c55282278022003c0068f0f1e0e00343ca8438840b006c003802f0f52257c46480071bd631820d3c6ad0e7d061631c861881973c2c4b140ab8ec6181a003c01b000e032c05589b7133a45440c28bf50d222c320c2c0070196014c00d80ab22a2023c07c89508157014c00380cb01561bd443784331d421a3c7b08013034d02ae00d80cb000e023c0298227050603e41028333030a1e9c35c835f075602ac2b083b50eb227642b084c30ec62a045ba918913ce233c74e881b16a63da21dacb510eb22492055c75901550eae90189610eb22dd4499435f910a238c4c98959132e278c4cd8d791afa2d4c1af83658eb224aa1afc7f5110a14ac13382ed053e28fc7a98a0a840b014c0478007040a0a0e00d80cb044e0a0c4a142d39aea2cec74e42278196006c4a48227066626544af89af0ac22dd4150ca6f1261089e029808f000e2524102c01b019608141a482d3068a221a102c7a71c721e820c2c7b1234d05f609b817c828b153c5ac411f8d22303a07ccbd50dde0d146c140cb800e023c02980cb01e70cf4437925d2419032e003805301961bd487f8b9a8197032c1a0808f1d0d032e029800724ba023c8fa4007800e047c00d80ca800f047c00d80530a56001c079833315aa1e9c3d886b9030a081490a82270036014c56a87b101f214ac0c284c306661e9c35c8763028a438c6604145828a1d647a24227993a0a82102c11f01e6001c0298ad50f620ccc3d38a5702b61ae400d852b030a0a8410280531c02023c3d387010986056c35c87630036089c2b08ed706be27343128a8f24fe47545ec435f94921e043be82710eb23d42150c76320862774304820481e703cc04e89490507251c49e875919ae248a079c053023e0cb407988f5129d060614f893281e7006c08f800712860cb41508709044e26c2003c08f023e001c0298ad5032a381c37c818101e60a0c5568561032a4312141c08f00a62b540c0833314de02ae4ae80ab220624ba0c0c1812419001e08f80f3000e0a0c185c75912910a86529894c8507014c0ca89470ac24312003c0f300a6047c0ca8b9b0df2014c1968195011e251c2b0894f000e031c04dc0110135060619980c7075617340bc835e81e7014c08f801b13262664079801b032a266c34981811bd625620cac6e5050506064718885065a2f747e287a71222266c35c86930c6632c208fc0530036060408f915112a2397c19e87a10f8a1bac04780531852342a08fc01b030226dc4bd899d0ac20a840c08053023e1b94366418d868a3f64006921c8303065426183b503021d8c00d818d03471d647404181832a0ed41b2801b011e014c0c0830b0dca1e9c18b83451efa1a141db854f0ac2476c0d18971122a0b9c151877f0d2226bc1ab8f9304662ecc30c43b7876e1d648fb43b780363a02185c7c5154a1e847ec83450456026c2b0851483033a0431c87c522862a943d085610301068e3d38345181227f20cac3b506ca006c4ec852b110a238c4c9899912da2564185899720ce29e42b28567054a0b9c3b1877f03461a640ca8e848617006c4b6895905ce264c047805306161f143728b8686172a9418587a0876b0d9404780531cbe0cf43d087c50dd6363490643ab818e28821b2c01b12921d6456643239b0a1c420c2c1851325047e3e280530f3a023c8fc811e86170d1488e41f583ea075a172cd8b15021c4c3888dfb00cd08ae1a282d31fb242e20edc1731fe1071e0638b8f0b9905a63188633121d058e0b68294829f26fc09ccbdb122d047e37c920c811f006c047804b00a600bc03886fb1eaa1e741a183350eda311a07cc95912ba258c5298964811f014c00d811f011e454450d90390dda34344a8408f823e006c029852b011e03e409c86ed15b234344a38561119a1bb4686893c8273014c0e3801b00a6047c047852b20be03e409c820902c61ae40b484c313b218940a289b323de258c6bc82bd093e35d411541458bce294c3498a4917d61d7c4ae4139840a1bdc686894a81f3264c0a2814f0309023e029833f011e1bb43d3408f83b6286c08f905f0036276409c80f9040a18943169201139a2474172808f12f10b9608f8a1b03b604e407c82050c4a480416ecafb055b1d6449b41f7936218944da40f98036047c50d833f03b6417c4ec8209040a07dc11380f921c627343be8781057a1a6c34e8df90457162492a40f9840a2a0426182c301f223ec9008a490f022cfc3be8df904e21a5c7c54227936a48144d98a2d044e497c1718c1483ef014c19f834f03ed089e4da92050efd08164d889c714a627120fbc7c50f41076e0298a1b023e006c2958993030a05163768144830b26644cb88e3110a266c4f186930d762ddc8708c230e261c445a985650ace07a423587dc823f006c038807500a63d543b986fb066a08ac08f8f9b1d0105a60388075129e34341a18f72829f1bdc0a2cd0d1285047e00a8621073a3c1a029c5a50b46014c28a801b223a3a1c9068f631e7e369c3f18cd7198d04766638a652241026e006800f0cc5014e029809b023e006c025811d1bca1bdc0bd876d0c35047e00d80531436026c025811d1bca1eb408f893d127e3cfc4a3411f80a6026c00d804b0dee) (q (ReplayFast.packedGroup 6 0x52600d80070f661ebc04e859b02920d2407c836b037a25944cd89c712f20d9415282770e96099c49b875913ba0c9213bc2e7113a23ec3bf87f70bd217ac4df8a790eb215a449b827703de357a1b2c01120dd06f604e8149000e166c1b5834901f2006c3d9836512aa236c4b6887d12ea369c3128feb0d720b4c5a98f69003625b446d81bc86cb001c2cd809d02920dac1a4801b0a56019c1ca836507561d2c3a68267076a0a4c1519165023b32a408e43b585ce35d4091808520c61d8c312901909f62b2c5288a1287570a941b282e720c606f63b184c3159606f41694365854a006c4718885000e16c42958a791d8a35d42288841132a0bac1b24395800e166c07c801b132e0e5413385b512650e564dd87591c3e24ca192c0071fd61ae41a287631c91019e1b580f90b62256443c88d720c225847b184fb0c4a0c947f586b900ca0a9406c83950e96048c5288a011422019c41c8cda872b189427d8b5300ca036446b887902460ed4734436b8dee3432192c8d710f21e2418b87a70d7218940328123010a2c5450887f1108a20e4192806104720c8c66d40f997aa0d0c07c4349800e166c50d80f28293001c3d7809d0292253c065801b05931d8c49e894b10ea234c4a1906b05a625240de8759174106f6476874e8293027400387b30196166c5ea83170dde24fc49e8d3b06162e82065ca1b216a3a1a055c5691421027605580070b360274065911f13a5032e04e89cf029202ac54580ca815702744e780070f5e274c05580cb93921aec2f38693059102ae04e89cf000e1ebc4e986930f6625ec0a4859b0df21e9c055833d0195052604e83491a16052404789508293027400387b312f6273c3d789d30d260eac065cec512cd02ae4a8809d800e166c04e83950bee253204ec0cb000e166c055836b151605241ca809d0dd60d9c3d1409d800e166c1ca85f701560dac54580cb0ec60f0c04e84c3127a253c88681bc813b001c2cd85f701390f0e003859b0bee252a1cac0cb000e166c055836b0f3a39c41ca83bd8a9e450a1cac489000e166c2a24227800e166c113436b869202ac1b58395076f001c2cd85f7011e369a1cac007069224fc75a8e8686d7032c0558349000e166c1b5808f1d561e721b5c0070b361e841a78dd1127a0d3c003859b0a8e153c46640cb819602ac003859b02b22532065c3490156032c003859b02b247e49068e71129d0b9634b86990fc10b26003859b14c1032e003859b02b2032c92c893e8197001c2d8859b23f2032c906846907aa056619e87a0819747e4545920c815702ac0ac80ca855b0044006800f10c1032e4b18899000e1ecc4bb87af139a23dc00d8999175a14ac3bf88471192021416987f50fde1d645d6896301963d447b38267234906f62f386bb0e9e497c1648bea82b302ac0ac81bc84570a9c48641bd800e1ecc3d789790d2625543bf90f50eb225e434990a682b302ac1a482e5054a001c3d7801b133613ec4b282e720d2227447d87630b621e24295877f11921a5c34c8085162a21144a7822b08d2056415689c7037a2922156c0070f5e227447d89650df21d640ed8937072a2472115c2e7003641a444e88fb13361d8c003859b04561e9c380836b123a0ab41cacb6f18ad0dae5e09059126d0b9605580070f661a4c3bf82e705ea0edc16ec75912bd02ae1d583bd0156271400d8999000e1ebc4e687b312ee11a42cd894d1cbe1ae424482dd11922f8417243238b2e227a172cafb0eb23c5216ec4fb010a189417241238d36382a055c3bd075602ac23480070f661ebc2d8801b09f614144428997133625b44f186bb0d260c8a055c3bd075611a400387b30f5e006c2d8852b07ca048c4bc897511b621f434985e70c4a1aec05583d316ee2fac611925f0ad615a420f81e31901048e1de80070f5e0e544e3889d11f6006c2d887b3075611a41f280730692166c3c4852b010a0f0c85e8c2502460b744a785691cbe1ae41b586990fc22c5442291fb02b31d8c2cb815886d71dfc94282e3037235b216ec2dd06d50f56349894b10ea18941ea43958d26006c00385b10f5e1ecc1d58469077a0f9429588470efe0b8c17c8acb16ee15a41f386b90f2e0b640dc839487cf006c00385b10f5e1ecc1d58469077a0f9456586930b36397c8d4894b07d2189435d832287cb22144cb899b12da278c34983d58d762b0419143bd87561be4003859b1cbe0ef44a643c38a9e2ddc3be878112f2232417a82ac877b0eac37c80070b36397c3d7894f0df2001c2cd8e5f0f6624fc37c80070b36397c911830b12450ece6c28b9287570d2490680070b3630a21a4c0070b360d241d583430f410eae003859b06920ecc1dc8149077a0eac56c894e87570eac37687a304421cf43488282877b0d24003859b07661c241d583350f410ee637d879c87670d24003859b07650ede87a8924876b17ac5034349800e166c1a48d0d045a1cb21d5c93f127a44347624349800e1ecc3d789490eb2248c4a6893f2446253a141c93f1d8a24f2102c2e712e5023e2d28ba280a71bb47264007800e1d4400d8007005e023c029804b040a2f54377879d0f5a2e2c0cc8dd10506191c30d854713ca46ec6628688833303e42198bf50332216a141c01b000e014c02582050dde1e740178bd506920a0c1f0876d0c310816003875104090a0e00d802f0096) (ReplayFast.packedGroup 6 0xe5c2b4842283cf104c685811d224218b4206813d1f9e28cc0558605002200340078a930a2a1b5c3b18a6306ca2a643008031106600b4012883f008a0a3c42f80d9806a0fc2055c74b0826342c09e8fcf00220034007811d224218b454985150ec6298c1b28601006200b430580ab115200941e8883f10be011414740ab8826342c3b1874b023a448431680d31b4e0a8c206813d1f9e182c008800d001e2a4c28a8a330dae298c1b28a990c0200c4419802d104a036401283d1107e217c4f68045096e10441d08ad1163a02aa069c13d1f9e0044007800d01a622a40f3840107f9079e008800f195200340f3889687fb104c6858cc700f2047489087630022003c00688331092324c0138d9d092a2a5c3c842e995721b5423b860c83631d2c13487cf18be1fb436b860881a70044006800f112e06c426784131a160474890813d1f9e1d8c419882519521f8c663829d07fa1d2c0f3884919263f9c0138d9d20ee0ba45ba8deb04f2034c7a443fd98ae21240f3c327052106c626584131a1604f47e7876307fa0f9455c879106ca3a1c18b84131a16047489081b1055a1d241a7813d1f9e1d8c008800f001a20cc4128b89198e13240f38027107e217c42484b323a10ff62098d0b023a4484316813d1f9e1d8c008800f001a20cc412874919ba13bc6eb428f8a3a37020f3c62d0ec60f446eb41b1827a3f3c08e91210826342c3168bd109de1bfa09ed20d0826342c206800711d204748908011001e003441988251952212444b84c9148a079c2ad855d027a369c15182e705220c5c1ab8b1d18ed04f600388e903ce15742ad8011001a003c42484131a16047489087631066209465481b1155a331c71282e9147e1d3c3f0813d1da1079e008800d001e21245ba91ed155a331a0d8c2931202225a08ec00f002200340188ca921da1394766811d09520ff40d88da7051e3f3c008800f001a38942098d0b03ce09b400388e903061d8c264920d210a102208ec11d1d0d139631f861e87fb06c46d381830826342c008800f001a0ff2271c539088a1df2147c011001e00346549041051d138641e8451162a15b40f78b1a89ab13242c8853b09e60e3c210428f8022003c00688251066104c68581b11b4e12ac3c4828f023a0d2a255c763053207aa08ec18302390a3e74381b11b4e104c68587630022003c0068833104a32a41478293055607ac66344a98022003c0068ca9208112562098a331a1506c674381b10a2a12547e78011001e00347a791c4892b32a424a41b1995206c424a8fce893f104c685800f002200340188ca90c46189430f8ecc83630044007800d005a32a425584a904ba127c0d8885f082612ac766840d02920d4447444ab9fa63a1a0d8c00f00220034018802d195206c473584a8836309743dd84b70cb606c420a84110e8a14742fe84aa89533b34008800f001a00642098d0b0d820044007800d095228ca25ec25d0cb62f0a255c463078d12a618b91c51d0d127e0da82af1d0d104e24f8fcf0ece003c00680110826006465488971caa2354148449f98c2001c4748011001e00343a9808f115112567068e8688b316445bf44139d0e1d4c0078011001a32a45208cc70062104c3208a368827003c008800d1152012c4748557012a103459f440f8a42104a206c40f0ea6003c008800d0819104e32b8dc0881f1424685440d89fa22a2200c7e3112d0ff614c811d112d0fee26585ed0e9d0fe62b0899e87d7024c26c43e78e9a0a7c13c43e58d823b7208dc0f102350f863dc852123410f66003894512de26a44d386df1c8d0f5623984208787162c2c18953000e25121dec9c3000e268a1dcc17905190ede329897c876b130c4c943ad8b22347a1d5d1d3000e0daa1cac3e11f6e01d43738fc886d7130c5e2434989922512192c55712850c8e2ab896c8593087c570416f82de383213bc26916f61a7a113c2b7087106f65548ebd066228c20ccc3db0762104208fc3ad00220f6408f418d8b52001c2d64115822a016a0a4c007008904861ee811f8952104207cc30d1fe6016a079c483091e178a04ec04b097e254a047c55716a1019e8cb8966803713ec4b6400781e6019c003859b0f56006c0258a8b077200bc22c809d011e089a079c067000e166c3d5801b00962a2c1dc8459005e29ac113409d800e006c033802f0b36012c22c8df10f560ee46e88b8b077a151a033c09d00ce03cc0de8967000e1bd42cd879d0f66047c4bd40f380ce001c079801b013a166c09080f910e50486033895081e7019c04e8a1b0241019e04e80070b360524774809d0292019c07980070b363bac047879d0dbe0d92079c0070b36228c4a740cb8d4a230c39e4067813a052400d80070b362e34065806705923bac1db40678196001c2cd8b8d003614ac1648eeb011e019c3d0911d001e3b341d584c30e96063414983b48197001c2cd8a1b01e6032a0a4c09d000e1ebc3d98149037a06644b2811f12f1066604e8149037a001c234801b0f661ebc3b185b10f1214ac13b895511b625b443e84fb033225d41698845064625ac25587eb0796165c68f419980ea06f403980070b3621bc1a3819917ea1a443ac916a84ef02740a48277023f047c7624277813a05240de8277124a047c4fc42778eb2001c2cd8e8f0dea1ebc35541bd88661bd4003859b1472415c2a6916717e1))) (q (ReplayFast.packedGroup 6 0xa5c29443ad8ece0eb216bc0c305ad03363b38e6c817b1bbc343406b817a01aa061c0c300d50326064806a802b00540664013802603323b6c9130aae24423afc32312dd1ce628987c28e5b1ecc395ceeb0bf91b3636689968e4f25bc262896c8e0702e48894397872e25e208eceeb068a047237ec7ab0bf20d0419f811c8bf31eac3d0879f0dee168a2eac95912da34a44c945c3a00e265a2dad1db1d8a40744b6458987f226e2184c8c5061114f6817853c817f02fc035453f898613ec2794523898613ec54443c985ea1f242704361853e27e45e98528861300343788ad2857b1d3428584d8857311941be837b01e207fc02d41b78b6216d20dac5010579066e06d80e303cd064e4ea80071351058e08288d082af1d9c4ea40c59362332c4dc409d8ea60272050c923052e24fa04fc3c3128d02760258649000e1d5404e809f05721edc12e8e9501420f845f290cf0a8e15145e58adb0702040400640a19bda1764291409f8eaa012c324809f00762524159817300122bcc2c481fb02ad027e393809d0096192400380a11d0214843da84b70ef212fc5dd809f0d722efa04fc61b03361d0a04ec755000e028404e88c906c2249c669893b124a1d9c5c0409d813a004c3aa804b000e02840628163057219243dc83e1007612fc04f81b682c7012c0038fd30e55031604e804b000e12fc3958649002a001c1f080c502ee38245de40c584ae40bc1f080150c9217542a382b7018a1dda04fcf770325027600380a1013a012c0da8f5702e2027c2fc81630c9218644a983990a7e0f2446487550612170c37e87b9022e17546ea83808b871d54464804b0c9202741e48007013e005c0b181b51eae028430c83db12a605c42fc83090076334c2e181b70baa27e465945d584ae17522e1ccd30c923ddc4fc8cb30f72064a184c0071776028415c91df127a1e3c6f58cd2836b001c025809d013e058c5dd80a10c921ae41848bb902e2087c1ed803b12a606d415c8bbe8613012c32483c9000e02842fc870300e63c1a0b1c04b0c92001c1848aa900e601c4381409f800e012c25f872a813b012c324800700d6058c0b6861b0b8602745c7872a813b012c324806b02da186c35c8163000e028404f83e1171e027437ed1df0df90f26003842907911cae73e89528e4f001c04e43c987922f9c11343c989121c0c77e80710805046e1e487a081e703cc241811a8e471a746f0471d92da31ec4b846cf8d9e26ca380c96d1dbe249a37ac6f50dee0032371c0b905c11b3e4cc89a718fe24d2366c9a5136231f449946bf932e497c4cc400f9bca1bbc5c68105031a003c61a848b168d1aee27e89428d6b13244d146ab80e601c43834011802226ea345c91b2096243a046c08d00d519ce006818d0dda28ba008c93112be1da413380108ce30cdc1bf46678f5a23e2331c8d700c5197e02985fc86eb1cfc1ba873a8a2b119462985148ca716943cf4603853e241a2fecad51d6a17f2097c5eb0e9e04bc30545fd8b3e00322ddcbb70b16001c49d45b58b6a160c4d445b5800e41122d6c1fb04bd026604c806a8b530fdc80845a38b3e168a179c63505e51696247818c8b471684006459b97620a422c4c01718e115de37086e3001914f67ad8ce88a77004c5a28e7b091a1c0a294c2f51635145e19c8e3486970b7c16c81010695145616d90eb01d6016a27bc1d305bd13be36b831f146513b63dd8d2e89d717a464340d3866e0cd406944e78a12468a101c20302a5139619582d884a31bc4379800c835f0cac0064193835e13941bd82510326186c14a870289cb03f41a688d0835f0e0c1be81931d36186a037c6bd13a501b6322825d035d01ae035806f00da0032265c6dd0d461cfc259c4530d0d12a635184b50e75127e24a8952892f3e54195837e892b05cc32285fa8893267c2ab89ac888f26742ab89aa88471ba4373800c882717842ef84b70a4d103637387b1171a23f4243923f1f4e28d2204c3dd186510062248b9287e31e344eb4397935224dc4da855315f50dde3d98e8a8237046c2ed424b86860d14125800c86cb19cc29942ad8f1a086c3c841e78a0216e208ec00d0b3e3ba204dc4c50b223c62018c953177639b2016c70d06b900661a2800c80230eac3a7400f916e1e7c24787a0801b43b40168ecd002202ac7e7800d001e00c451b863d10be0ddc35c81e70032127c6548ed5055a047489084131a1620cc412869301363e7c3bf80e30892125c6ac8c6d1f7d079e0558fcf005a3b343728d828157003c008800d19524104055413d8ad2036634b877c81570044006800f0826342c0168ecd0ec600c43c786b906ed00b66548011001a003c44b8a5d0059011622384d6805b0044006800f0826342c09e8fcf0c0200c40168a6314662a4c1b285150156009441f804501b2180c1e887f710be0a3c45440d98c0204f4209800d001e00446858fcf14c61d8c5198a99152602ac012883f008a1b5c41989ed0a2a0d94018802d104a036442f828f11521fdc2f585e90f95036609e8fcf0826342c08e91210c5a103451986d70ec62a64008800f001a20cc5318a9301b102ae0078011001a079c45484131a160474890862d081a04f47e78a33015618143a6874b1526145436b8a6306ca1d8c54c8ea70c0200c4419802d104a009441f89ed008a203c62f80d910be12dc20883a115a2) (q (ReplayFast.packedGroup 6 0x1eec211802b0b8d176646487bb0d221d543a98931132a17644c283e11b1e381425b85d70e8a455c1b6857a8bb32654464875512620fa42ec85d72422455a2ebcce3122d171e211800d04aa1cf2036c14700d9126e28290330ece26bc5da849b0bae32e42e345d7a06611443b3878d0ace171c36889bc8b8f1d9c15685c5937a14f634c9252865f0cbc198800c8983245c14d82a7090731844e042dd8f760c341be837b023206f612d805a81cb168c3d14053822e19c2028d2470b4500a601491570982133c16e875d124a120c4b3805312ae143c43c88d70efa1a44709809509b2137c71e874d098e0e841d3895b16ba04ec677853c8053130416e8925012a24f401484c10aae256c2b48561099e476c2a7915705ba1d74492848312ce014c4ab850f10f2235c4fc877f12aa0bec3e987fd0222014456f890a80a3455c1578051037a2584145800712d20c5c0728ea7237e258a29ec5ff1216014631f8148805313042ab877b0ac20b74492805312ae00a41d1892509061304267915712ce21e446b8e131eca01442704029a2ae259c01484c089071e5403c84c081a71ec436f879f0f3a1a1c24380d2873b1b742fd80cb19890d86322825d1d521cfc3dd8f3085930bf475740e5865e0cc47b1405380a603944b0863d12bd03963ca805301ca242c32a895e81cb014c072864f12bd0396029915712ce060c300814912b619843ab89590127155c6d240538f2a257c3ab895900f21ddc1f4809312c216c402982c9073a25543dd875712d225641b0915712ce1d8c072879086c3024c4b0877700a625a41f485b105921d5c4ac8361073a2554830915712ce337425b887911ae16042c8895b0cc61f244118b59008e0c842a78b151d4e28cc27681df12c61ae461b439da2ae259c14c879886c3455c4b386d71466039418e87bb12a90b264b4915712ce1d8c43c88d712ca257c31286c10eae256466e8e0f00f2048c5b940538eee001c4ad895f0eae1d6449e805312b224942ab8afb12aa1ecc39590c480a71ebc0294093812613020a2c32f16d5024e0498955028a25a4003895b0aae2bec3ca414592aa1ddc8ab89670b8e011c2918145010a16c443c88d7063a16cc17b895f0efe1e0471f8759079224920a2d15712ce1d8c43c88d703d61e52049c93d0eee455c4b381450ec60b244b48093096e1eec14680e5022e1e442c085e28127455c4b38777127a3f4c48582c912d2148c2d883e910f2235c4b281230c66024c03c8e0f00922c5441d84a318d21f22049c4cf124a1d6404942c98f660e72146c4b70f760b242118ad2828b1ddc28e895909ea418449e83611fa6455c4b380930eb2249404a84d90aae256c00389691b860e842a78039051a0c5c07285c50bae10445c78e4f02890a363b18a330f221ae42c08f210c3618647c9854702f20f6c8bf409392b2455c4b3834f10f2235c3ae826d051a3b5c049877d0f02011c7c5428d927a155c4ad8a6f000e25a449e877722ae259c18b8fcb1466166414643618eee14744ac915712ce25544af8759124a370c1d08360801f3794199800e826704cc0a843fd823a17e21cecb5b0b462a947b587a086cf21e4262855109b21e0406f84d70efa113c46b853503e23f8a05ac4c5016a14d21b1c56b07d50a3649e828d22ae259c26184cf000e25a435c877714de393c5c78925028a18642418b590f76153c3ae89650be21af41fe8962828b0d8c7b18117020e45fc1ce814486c712140a2c1450a890a3626786b922ae1ddc49e832f06623d8c14682870c420f7423f852706c50a3649e832f06623d8c00389690d721ddc146853d0a8a40bc0fc89630d7a25943dd89e90c2a0d9a29ecf63000e25a435c8433090a258c35e8965030a257a241d15712ce130c26784830eee24f4537892516b2153c2a2895f0c7218f48328c1081cb455c4b38523062e455c2678483069e24f446b8ac301ca14f43ac80791249039618b820d0426086c8ab89670ec60ab42c8895b0b0208242678483127a039429eca6f0eb903968ab8967008e1ddc2d8893d10f2235c3ac892501ca2594707804910760fec348869312c640241fed0290f12151c8df876107fa45fc8ae8b8f0e090fee38987150c62128a072c759124a455c4b380470986133c3b1877710f2235c384853d0fc2012442983fb0a9e15142a384190bfa19ec4b1879301ca104a2fec2770d3e33ec33f43fb808e13ec26187630f0213643be827104ee1a7c1fd87ce808f15a40238ad08a7b24940ef8d6b12c61e4c29e83fc8907455c4b387770b6221e446b8955090625a42e3895f0eb21d5c492895905ea1dfc57d85570ad6148c2fe84aa827b021409e8b150b663854519479985ba24943ab895912d221e446b82f515f612ac4fc808519ba38fc2fec31d0791171e14c87948aab1b2418e878e890724f4241807500e23f92241d15712ce25540298965000e256c3bb893d10f2235c2d187a10f3a0c5c08e83451ec611a455284831992450c2a785e10bb6042428e85c712b2033c152855523d1014e3bb893d00a6168c3d0879d068a1bac7b142898f560ac42fe83331c9a08b414447778eee130626089588f2f18fc0dec1bd16211dde3bb879585ba24923bbc95d099e41846f147478b461e8226ac76709a906c63a381b085d31d9417447758ed6009a202c103080914fe3b1853e8a53) (ReplayFast.packedGroup 6 0x5843b188c9130a146c15d823304ba05842c08763130a146c15d89c30f220c5c3c686b9046623243dd869120aa172c14742bb8b0212940038b031345058646481610f760aea1c9c7bb04ba140a0b0c8c90f761d8c3b5834f094a021c821869113860e4c48b8a170b5608cc4c284b70936096c6a387450d720524519860913460584260803d0aba35c4561449b91920e4c1198985010e285c82189c3094a1d8c2d589170f7611fc4ca85130936130229bc69917a2328c37f44c1894a1d8c20485c5200626f224dc8c9093611fe2bc8e968467021c50b84c12086270c25287630b56245c46487bb0ed6102434883e9006a199423f823304b631040c781610a6e1cec35c8a008a6f07bc25a805b019e494a23fc51b010e410c4e184a50ec616ac46487bb08121a443a2873d0c2a12d4104822f1292171423f893105520b72281c4b71e6d0e4e46489c3094a021c8218393096e26140ee89bd0d96280227fc55d17ed129604389ba8727232412e89c30f761dac043869120aa1d1435c8149019a268a07fc4c50aae1d8c204878d055a14cc23a80ff0b890aee32f8948851f44541c041a5895e069211aceed1291021e043894882ab1ebc5d481458b461e72080c1170f761ca425a849681ff00f42ae878101aa14dc29a839308ea19bc628408781fe021c4e040ff82aa0ac40a282ba810f08d4464808701fe283448b810113860a3c49886370a0a1d9c204803508fe17141e78a9d07e50a3e464808701fe283448b8101138608d4204828f094a171211ac8c9010e03fc50684c1122e04044e1820905762704282823508fe24c4252c5050eb6126e887899488ff0bf43c080dd01c22b7a15dc15501fe232434886410f6e1cec30c847f0b8e003211ac05d081218dc0c5802103de2c544de8e151466083410b8ca682ab04044e1808712e6198448b84c102aa270431b82bb046a0c745198219194d0aee14784090576394c2e244098d2e26f215dc50508a20a3c87285c48543038456e428f8c6e14143b383cf153a2e420e3c76717dd055633084c10202270c4b9876701fe232434887550c8224c40aa915706360e943da873d046638a20aac1551192190407f86611e42003434881c683cb13fc5f641c78676190479092750ede1cf20aac8c90c8203fc30c88c90eaa1904330810113861d9c04383e907960f7c1ca87b5135e40cc1d284ff17da455c4d18753005d040607f88c90d22001c4d181c7062e0ccc1a28343067a00342348155138204040d583cb09161e743d78ff7135d040648b84c10201071e464869102aa071c2c08007134603fc46489c11c8e29d44b987af135e154c5af41c781fe1e9a080c97321e60d543bd8451020106ae32281730c3903fe46481ab0eaa24c437289c30ece1ae43a984bf01fd06ae46486e51386108c37486e70d72021c0e389c081ff26542eb895f005e368c3c640879192261404380a38dce1022043c9850cc22324321808707b6186435c86e51386028c07f8b37135d03fe01c840e814723241ed86430c321b944e189c10ece1ba435c82bb0cc2033401c89a3166e28cc3c689af062e1604718828f07422e744ca81ab1b860a8425240879192261432180870146108c0f2800c8147198401c88c90c86028c49880ff0a062704284849b1c620a3c1d08a7d1329126e3b188c90c8612944d785090bfa126a281c8c9081e455c2ec89ae81ff23243218b4506760b5a051c8c90c862d143aa89c10ec6028c15480ff05ae129633084c1122e2324879877b094a270c00386e51346297c7f589ae894b43cc228877b12e6257c646831b0b2a0d54080c357046a171207fc317068a0a1c4e180830c39028e1458317020a0d1408089c3004a3c3c4d140878796261404389af0a06028c4e08ff71346001c4e190330949028e4d7875512621d4c1318994810f198401c88c90d2212dc051808713822b2429087b50ea600346e480ff1ffe0f1a043c581119212dc1e586430d221d8c28480870e761ebc4e1879109e60c5c2648291134605ec2ce800c8147232425b866100720f2c26086430d22198c4e080870e761cfc3dd87af046625cc4e180a3132a1474338831711060a2a338c02506b6268c084856f0bb9028e28484c30a7e0d8c2ca80470b8a0c741ad83570146229a043c8c90d721b9430b89c3010e0a42331c4b70a421ed43a98dc915ca176a330c8c90cc21b944e186b91f520acc4e08a33062e2c5a330ca0d1191071e1f48767119228cc3c683171b46071c8a28661122e0abc0b9803b1ff919863b58767228a257c01387e3126106963d881a48cb3176486c89c08c2b1cf460587068bb309b42d885d9000e18544d145d99386176413685b1172d176632c85d913851966176800714be268a2ecc5b120661d9c32c85610bb1196646486590d221e3453c86b912e61edc7544615935e154c4988b510bb31d4c4ca41558c821ea45ad86e5171629d439d8345090205522e3c94905620cc4145409b91921a4404d86410bb200aa04dc9490ea6265402589a3137623241588e05130a0a2404d89c2893723bc4de869711221a644d78bb5162a232434884a50936171c4e184930f622b3a2fec58b18ba001c4e144a58ec626f434b869911de22444648709176a012458a883b0b8e12942368a9d1fee0ef22e3c8ef137a16dc2a989a3000e270c70a8b368057)))) (q (q (ReplayFast.packedGroup 6 0x1cde176826716251ba63748eca8dfb1bf4382c75113451bf60478d1a8dd31ba43848afb063641dc06b89f908a2099c69b8673052e2a343f288510d3e19ac3a880508dd32bec18d907701ae27e4228912304ce34dc33982ed0dd2007c3f288050dfa0a5c5cc46fd824e050418d826d0586060c68481608dd30a5c13c4673808200f402e805f007e19cc92946d19d6a15dc77381448ce719cc35ac75711c5034e02f805d008200f401f8eb50056322c0698a4924a919ce5a8855711ce436447f809505da099c13c84cf00960a6c46584bf11a50e2e1c58cbc87af0ea441383d682a70a143ac81528ce3001c8b6466f9552199e75e859b82e6166a332cde70019198e31c8148857b09c415e45858f2649b4006832b0af6497224cc4990b0a16da320c6410cc338bc4a94659938619644e18d0f133e1d645a8893a8cbb343c2c489c312fa2bec84a46598eae162206dc0db01be02ba320c64112d1103e00b840e8a6f1a5c29b464d934e155c4cc464789061a22320cb751275176608b8496851b191c2908233096e1d441038039051a0f6c20b912722d1103e344868d091210da19cc2d906760ce4006419b833645b2119c4b70f6a195c2908039081e105c1cc82330ea21d4c1e34397872e00442ec4629865e0a2a313c8290751187677f8b748813092c5e043978ea61764003839708123bfc5bb45fd891618722ecc5d922d917e63cf85d79e3e1e721cbc5d913aa1d5435c800700220e5c2eb894e8bb31d4465a45d786661eb43cf45c7865e2dac00645c58dba1a222dec0990119147e03a91bc8a0f0bec6b78db28a071ecc74587468a031f2470a8dac8937374c752842d0d4615d42a587610191120e0ae8f270e7d0ff62a988e48217168c085433f8aba1f82008c75100210a86362901285130c944a2411b8f3a39342d1401180220a244a440f3822e0032008c7ab1292046c1a185a30f3a252408d8343068a00342d187ab002203ca08dc7ab1292004408d87a1093616042d189bb20fa3a644c282a105661972150c7ab12920ff4314411b800e1ad2008c11b00221eac0d48343068a168c552800c823700440d48343068a00342d187ab07fa046c28f87890756001c3a88f3922ae0a843b4900f1b6d0a864e389c50b862dda08dc01106820cfc00687ab0b461e74375833d129e046c00886fd067a0a844a68ed912950a862908011067a2502008c51f0a4213d43d585f90022046c3cf82a10f4232bc2cf8f75090513064c48beb1315120e3d085810f120eac8ce40118bf21e2428f83ab0a42001c8ab80110eaa126c26085c30e6e1d4424144c1a0e21da413384c114922622260c76909820f445b284088983189c76744a59e42039224dc7ab03c900463d58011093607944e3449b8a42262c28f899b0f5622ac3d040118bf20044204c75113790046204851f000e00444d282cb14f624ca241c4a50f0910263d58a748597023c4cb42bb812a2642008c5e70c021e2428f87550ea20042150c7ab1bb61d1a0f2cf990e8d046e3d5811b1432168a0cdd15718c21d9c52141618f12055c8f1410b901a1e82028c051132a02740b04051813a270404384cf0096268c2ab805112e62bec241809d813a01444b988910812042c4e180071346066c15081e5132a155c26285131c7e29e426b81f1162a01243fa882d1e760e241d441e58a12066c08589c3000e268c04e8985094a102446481e5135e12dc3d7851d0576153c2ed85a3041229142e242bb80a24122150c40900ba017c2e241e58216270c00389a30aa6066c0288973013a224420488c90e120a940878b5f0b0a171402e85bd10ce2de20cdc10b1386001c4d1805110fe25ca085c4a500a225cc7648763010e410c4488409137a23bc828869917a22e040858b150b8a328c3f78473219a183a085c09d130a232402889730812224425289bd0d3223bc7648bd11d8626bc25b858105f202143c089950a9e157428e85dd13462b1c533409d8216270c1f48087013a27040ee904c8217066c1f48087013a27040ee805112e61d8c2529043081223240f289af0f5e14141e88a0114a20a3c15d86b90f46171418b82f902160a941ac428f8c160864303419b87d2021c04e89c103ba129482184c9033508d608582a08467015c25a84611b6102764a48c610a0e08cc04e89a31cc235320f2c4a507a21da400389a30b060792119c4a50ed20fa40439043119219344de8233046a26bc82589c3000e268c264874f04ce455c6ed85a302b108d6252808720863de40cdc9a3000e066a119c4a5010e410c46487a903373e74500405180a227043a9805113821d544ca80511382021c02589a30aae2324498819b138608cc4d7823516ea455a11ac7b71bb6168c92c423380a227040cd89c31262265404388c90f6e16c432c91570cce376c19692590dd619cc08182348337066c04dc0511382021c04d89c30466012c6d1423380a205863a989c0813701444e08161013626ba0b0c00718b501460288161138640cc0cdd1b70949058602889af010e410c4488409000e268c07fc5830aa61e040f887630a0213240cd8d3d0e9e14d458a82cb1fc10146464869102c208cc25b80510d22232404387bb046612dc1c9803902c216043b1876b13861e3435c90550e76351c12a8149134603fc4ca85790a3a17948b48119001a016c2458c1a8467) (q (ReplayFast.packedGroup 6 0x37ac0f782ed0f0211443b18021026219cc1338775053a41dc13c82eb1cf2009c2698236859b16c40538021026219cc1768267059a1d8c6f5878108a207bc1678775053a0bac6528e7884ef029c6f581ef05da1e0422880210ce609dc19f42cf814e37ac0f782ed0f0211443b180210ce6099c14f8dfd17e6210413b87e0859b1874166891f0ca22702166c61d04ce0bb413ecd61029333dc4ce40b384fa16c4166861d08d2029c01081310ce60bb46f5878108a207bc0a489ab0aba319c0598e78859b11a430e8deb02920b3c26780a71bd607bc176878108a21d8c010867304ce0a7c5f982cd10810b3e0538deb03de0bb43c084510ec600843398267053e37f45f98991059b319c69341498d22198c0a48bf500a109f625787bb014e04ec30e82ed1bd61e04348854f18161cec12d86e1091e0144276827d0bfe016c1dd8c1084fb12bc3dd827d181617fc12d83bf0af213b402d427d8d5a1ac42bc84ec846f14c442040ab84ba0cbc1c08769022e0e4c055803b04a507862578c0b0e8630346298a54804f37ac30e82670e9e009c33a9122814f099c17680a682630bb41338131014f029c5cc41318c3a0704856823705da07043848beb1c1e1e046f584510ce6157401087e5102a078429888050262099c3a78a9502ce343a11bc131099e0bb430e81c10f0237ac2288e0f0ce609b4856827d046e00841668183053a0e9417585b110810b3613e823705da1e047078beb0a5d09f630e8cf7026318740e090ad0ce6187426688a10382267416987ef0fea01e44eb82cd05da1e046f58267072209f4269831f0e9e04c416744cd859a07043848e0f05da2fac3c08763046e13344cf81670a5f0e4406b90dd03c2049c7198812872300846f582ed0f0211447078beb0ce61f4c3f287f9102a0e42266c23700420bb45f5867300f20b4c3fa87ef072302dc0f0431f80f202da11bc2ed046d04c618f813119410b36176861d03821c243c08deb08a2383c339852b1c7e1574223899f110a1f843b18167046e09de17687810aba37ac228867304ce133439541c18ce60bb4133800704ee37ac3c084510da20a7c5468a3f05d607bc3e987e50ff22054166831917d607840e080b6863326a4168ce3f13350b3613386710da20a7c54682ed0f020bac3398deb08a228fc0f7804910a61d8c2d884cf10820b44166869e85a30bb43c086d1053e0bac3398267151a37ac2288a3f03de1f9440a8beb05a207861768267059e437410981e085a337ac33886d1053e28fc0f782ed0f020bac1338a8d08a219cc26785b110821d8c298874f02563fbc17682d10da20a7c6f58a3f03de1e041758267151a114433987e504f2201454a8633142220242f48cf3048234241ae8319015a20ba0e0c2ed0da20a7c3c082eb1bd611443398267151a28fc0f787e5102a20143b184c90a121d3c54a812b038214bc1c88cf08e5719243a746d185da18743c0800719ee111a168c2670c3a0b4400386710da21d1c3d98503066a1be47de46d185a219c43d9861d139e1cac368476f8f661bbc19a46d18c3a2544168c6710f6609dc14f86d10b460b4456a8b8d129e001c4a282ed1c1e1e041758267151a37ac22886730fc228fc3b184cd0e9e04ac3e785e912950b46176827705a2001c3b746d185da09dc16880070da21dbe84e87810eae1932368c6710f663b9a168c29f000e09dc1768beb135222743b18a3f059b19cc1768deb0f0215743bb42778ce2001c33982ed04ce1c246f587810d22114416686d10cd61a64028876f0ec61e545468a3f04f20bac172804910a61e4c13b826705a226442698cfb0e9d09de34c845104ee0b4426989908f2719c46f58691059a1b4433580510ede1e4c3cac7af04da0a4c14e860304ba19440d2873d0dda003419b88688f2737ac26787630d320bb43c084510b6219cc1338a8d147e0bac420877785ca0b46228867305da099c16884cd0e9d1dbe16686710c3a254439bc7af0cbd0b361768781000e187416684471bd61cdc3ab80508e6f0b3433887af0dbe1cda166c2cd0ede0bb43c08deb08a21c2433982670ec60a64591874f151a0bac283812b0fc233ec73c42cd8ede0bb43c08deb08a21a4433887af000e1874339826712f621f44b787630e9e1ddc16889770d1206e43c9921705991e4e13386710f5e37ac3b7861d12f61d8c3bb874f0b461e4c3cf42d18bde1a6416847938d220c5c891905b0cea25da3bbc6df0dca25dc52489748edf001c3b784c912dd1dbe17687811bd6114433885b1000e187433982670ede111c14c8b23151a09e417581ef09a6210426687e08edf133c33885b1000e18743b782ed0f0237ac228867304ce0a645918a8d05d607bc26488408edf13244d5476986f640140774761932a155c4d14747a0be272437489aa866b1e7c3ce83350b451cde08d861d12a11bf62ab89948da319c43d786d10cbe2532059c61d114219cc8919077037602cc50946e989922922338c00705da1e0477f8757118d0b46644867505a1133629884cd024e4372168cfef05a119260f78fc7152918763a980098c920024176861d135a38fc4cf461d8c92004430e4649801219c20b1c17702c500263a980091a9a335c66f40099a9a1ba437e804b0e6e1d441768267001219244f040098f721d4417682670ef214846568d610076252409d8009122d) (ReplayFast.packedGroup 6 0x2b1217fc03d05fd0dd601e8d9486cf00f42d9435b807a3b0a19fc03d1fdd07ae01e81ea863f00f46584309807a3852107c03d041d0bae01e8f8a859f00f457b42cd807a35f214ac03d1b8d09f601e8ca284ef00f45974275807a319a121c03d108108de01e89ec844300f43f64215807a1f220eac03d0fa9018e01e8062838f00f43e941c1807a1f92024c03d009106ae01e87e0831f00f4508416f807a2c520b3c03d18bd057e01e87de82ab18bc5004131891e16ba08ec5b50ef9042e1f68916810f021c3be40d78dbe3bac08e80e481ab192c18440d392b625641b3895c817326a42ab899a813b00f427d8acb1bf23e2a04dc09d17ad020601e855317ae1e04299853503e2111406a8e7880ff190c570822114e901f62dd892e80f7074c0e580c3017210ac02d406b80e201cc19c834a806f12fc0d4401d807a00743ec8036807b00f469c88fe80bf1b942fc405d8c4a2cb2029c65b096e2e942d184bd07260974375800d022e014c62985e080831ebc0aa8ba90dd6042a01fc06b00b500f6284803d0262233c03f807b00fa057c057403d807e010402e805f007a494a03fc07f053e233a03fc07f11d6146404085610eb6238a040c07f1a7a23aa03fc8d30a120a4c14f82a5119e236c040807f11f6034c6c588fa80ff02043b1807f11961eec32f890301ae1eec12e878f0f1a0c5c54282dd06f6045c17185770efe026c0a1c6511561035e3dd807f1196197c481825d01021d8c3c7831705ba0dec25a82e31d8e1d02040c07f11961ae406b88fb04ba12f446f803b0102188c3158af511e5020603f88cb01ae23ec35c84bd11be01ec04083f3079606ac7ee40d780fe232c35c81431206034c06b41438f660ccc0b780e481af1ae403f88cb00f6020436088f302e6188455483cb0c960fcc46f40d380fe232c31288ef0f2e23ca03fcd3911fe0a9c0b388db03aa070402e803f00be00f402080d3191634e447f862d20c60b9c46b80d7119e050c03e807f06b61e2c18b86cb11ee01ec0c786050a1214fc0e388e30936239a0b3c05d007e017c01e804101a6322c03f807b1a7223fc316818f11a6056c52c8d3911fe14240b388cf11de057e04a86b48287017401f805f007a01040698c8b1a7223fc31681c103aa2d4c76e807f00f6063c0af8cc30e122194284816709e2282c37f8801109a1a7c0a182750efd07560e0805d007e017c01e804101a6322c69c88ff0c5a23ec3608d8a838334e447f82a70382233c481805d007e017c01e804101a6322c69c88ff0c5a01fc03d807d031e056c4698b4111b629741ad41c19206017401f805f007a01040698c8b1a7223fc316807f00f60a74013818f02b6235c59288d2833b02546d740d785ea418a069c03f00be010402e803d01ae495409888cf038223fc3b1829d03aa23ec47786390eae238c33988d7042a18dc46f80d318661ae421186e5120628cc3c683170b0216446c688e681a719cc46b876307960f741ed84fb1a3e16040ce80d311cd06763b8819d04c20322069cd1f098638fc2ab8e3d075a160c17a877d04e2240c47588db0d22034a10ac03f00be010402e803d01ae49540ea88fb0c7201fc03d818f02b6187c7af829507961ae421186e512063b742c0821511be0f6c3b8859111cd085603d80810a1e0fca0eac07f010218cc3498718838304c446781c111d6143467f41c1807e017c020805d007a035c92a81c10536060c03f808103aa23ec1cb871483ab01ec03e828d0ea6237c47180950a2202ba0e0c05f00ba010401e87510a79059e03d807d054e02ba0abc0510ef9035e01f804100ba017c01e80d70eb2494a098c75911dd035e02f805d008200f401f9253026223ec46780d70ea223fc319815702b6186c35c8d8a82af01fc03d829d1b3504c609880d703061b740ab816711de1a842ff87571ebe325c0ae868713d604dc22a85a91eba1cfc241858504b607520b3c1570262035c0c1805f00ba010401e803f24a61b7435085ff0eae325c4f585a906ea120a0abc03f0082017402f803d0292494a098c05f00ba010401e803f24a6060c456813111f6052635085c48263233c09d81310ea223fa098c29d0c66330a06bc03f0082017402f803d24a6035c31c88fb0c7623fc311807f00f61d64467829d031e056c7318d8a81af0f2c31e88df0c7623fc311807b010214141f940b79b0e090a059c9b90a16267a055c9691276009e0e080270c3a275c14f81c1004e0bb41338279012a344a053c51d1cfd009e05380b70ec60bb4055878104da3f9c6278215004e08da053c0b705da1e040c18a1d016e1d8c6f582ed0f02114405381ef004219cc13387d30ff209dc7a980b2816f029c30e80ab1bd60bb43c0845112f60c6c0f78673004241dc06b87d30ff2009405b40b3814e37ac0f782ed0f02114433980211c661f82055c0a7004204c40e0861d0ce60bb413380ab02ae274c0b38deb0f0209dc14f8bf303de11440a440ab815602cc3b18215030609dc17687810ec608540c18deb08a2029c0f780210ce6099c14f8bf302931f4c3f087f910063d4c0a040b38c3a02ac4db8cd7029102ae30e82ed04ce0b3c13e861d059e0b34059826d0586247c4a887bb055e02aa167c5b105da1e04013829f046f0bac3b182670ce6029c01082ed0f0237ac22886490e9e07bc2d8827909a609dc4204027814e))) (q (q (ReplayFast.packedGroup 6 0x113c3c343bd800e1e24013892d0eb20ef220dc00712b60cb43d992591d6a167c7ba89448803272c00389a4866f13543be40119512011c27840098eb21d5c31e840114760d0419b8317001200445d089511286248c49f9087127900263ab800701421754004841a88031d642488f930eae0cdc1a08007080200444a1841b974246b47b280271c7e24b2200c0a10e023bfc22d43a788463d7a1c5c15d03ad0d2636e873e835332e424d409f929a251c0d48951000e251404f834910ea0d962a9853308360d921c3c62b17fd0d962a98bd706ca03fa1aec55316c10a2649e8027124509be5da85b70efa1e04631844b05d508fe3eb8f1a84573ecc342800c83170a9411541298252156c2ab8885031d04a644489910ad2063a001c70513562644289809509b60a7c26c856b0ad2378c013895b1112383c0c787fb00062d74294827f05461d2c144896f0ef60e8c1c38389025200746fa4129864e1c144d58eff0ec6264431981290b861c144d58503135a148c0c5823682533bfc3038c230d821934396844880071c144d589910a26025426c856b111215a470781ab1006136c1d08eff0ec604ec094800307460e1c1c5838d028226044d1826f015218cc5f5877f051225bc32686910e5a17fc4d6863d170a170a094c0950a2613642b58569053e383c0d5882b1006063c3fd816f047e09e40948a0a847f144c04a84d90ad615a46f184db0ec60bd4137874f02560ea411f814085470a7c04a8b5d04fe09a450582fb02dd08fe0888ade824f22244c88705135602544d1829f0e921d3426383e717e609ec17d82a3135208fc1d38127090619444894127827622241d083a70bfe06ac02486910d421f3c41a89a7024e19e433e847508810a8e4c880950e0a26ac14f874d04f604ec1f382fb17e6131c3a4888913461d8c3188123047e120c0c781ab0742134448987cf0efa049434885ff0c7e26941508608847f1c144d58991012a143c1b584da822b12bc25a87bb23960c3453680fd02322a8408a42198432085410486990aae222400484470d2602e43bd8eff0a9e04f422487af0b4604241ac820d06b904260848412843308642ab856b1112143210cc885047e2642054c2a317d218cc1208a4b08021c2c05483571e7a1dec0c78b4b172620e42388219094502a615182410e1618cc2008a4b17d211ec6ac8db9031e02a441c8e5708de085c32b84a281530a8c12086330e1611ec5a5877b06ba10045258d5902de36e43b1836b0a1213cc23680a9042a085c5a7470b85f247ca23dc633054610041208a4b08f5100634d840088f7086c31987630e162e4c34e816f042a11ec23c836b1705086612086330e16086432b470b8e1611c43bf821505ee05ba390c69d15fe1dfa32bc2a7194d079e2c181e68c531ebc12a872101c9069625b851d248e168c23f85e304b6045c0d2800c8a430aa425a84af065e0b721bcc3790e660df227ec7bb0ca209745f18ea886bf24645e8891a85673bfc57d42b1829a33e206cc56501b10a36156849a847f157428642338ea61d440048994840f210c10a419b95f625b2025c2b706bd00de11f8722805f1a247938740801331843a8819b099e002401b8705098a155c4108afc80131d4448b800900962522004c4cf0012004463080790ea222448b689731c562bec4fc87050ad20144017866b22ae45141338d171a6e1352025cc610ea2133c15882070ec2012c01791571bd61a440288bf50c51081e6308b7509f9066e3a880090a42133c0cd87b50cae1de4630820704660acc01b87051c5624fa01bc0370095066e630828d0336455c004801122da25cc62a83e18722008c6e1419b8012004414683e103350a369088755099e00bc38285571e05081e32b84b7051a363c103848b22bd17e62fc83a88ca71e8479486528e8f15845a6472b8b0e1e441568b01093500266308263001113f68859156801313f400487050eaa28a471e4009899e00bc3aa9157001224ba38cc2f104e90a361f0828c8e2b030c16d46d1855a08da35ac4a3009220ea0bec22502f91ab64e78beb13a519d64038236836f06dc4da4097812e0fb2339c2170935198e66a80cc8cbf1dac45d44ad8aba063a1eec3dd095a105232dc2f710ce1dfa1e4c085098613ec5448afb08d227e418e83c88c93190c372807f1f91176682a84af096a1764006440f80b2096c0e5840f204d18ee36382368c5f22b478e461f971a058c6f2461d864e2512305c07500e20632302d18b044117e6024882c8bd320c40b745b582ce182a00cc343003116ce6b3893a8b0b26bc4ed8b4c8417320c48b40018c4a000436087651d821e32000c7650fd2189410581d5106a08dc3608c2324be1dfc3be80e303c6110c296818f0002107a105c6c10e26082c599453d8d821d941cbcd870e2501be1cb806e8a5f14bc00645379d46312a298c0e3048514be19d85cc80df01bc4e745118f620ccc3d1450d8d321a5c0b7450b936e40d42c18007135514064d28c75130113c610a816e89c33e541bd403d807a192226ac03d1cf1134e01e900c899b00f44f744bf807a14da255c03d0a010a8601e82a0879300f41e4449b807a2b0a09ec03d0279120e01e8cee836300f40d84469807a12aa215c03d09a90fce01e84e0809b00f402642d3807a0b4a172c03d05c90fb601e8a06875b00f45074391807a) (ReplayFast.packedGroup 6 0x42608181ac80672514001803300bb347477f403380662ab44968b5108dd00ce4b78033125a347400189a11c6e2642019c96f0e0a26ac00180330b0226843ad8eff16bd00ce001803312b62684338892d00ba0ccc3ad8bd51f8a26444d38a5313510176001896f14f21d6c77f4033867a0a4472f87730df2003437289a9067a2f5435c815b02e605e4309891305ae0a2c149805d125a29bc4b780331345017638289ab1cbe1b944d48173122618cc001833d17aa269c35c89a111121a4c18f40338e0a26ac3198003134236e45a782f3092600cc0cc8980800712cc38289ab08de133c02e800312de26a44a28491056226b43d7804101ae256c4d382e7098613ec3bf8699010a29e40948817021209141ac83170f46086437289a50bce18b452841099352000c4b7870508de133c15889ad0082256c53c87af0a9e017408442b18006268c248870508de25bc2d889ab11121d641e4892c85471b046fb83d1140218342f58604846b146c56e41a58caa0ac2093c4b70f5e192202ec05d02031344496405d8922000c4b78705135601744d685b111120f24237405d928a01743d785a10b46167c09381010b02000c4b787051356452c06b895b05ce11c44968fbb122606944c8836b09f614fc3bf83cb0d2201440c284430a010696001896f05ce124438289ab134e017408085b11112133c3c08ec50d22114434c80510a12110c1218235130101760d289ad0b4626a40938101054626941de895b1de61c144d5800312de16c444489a70d2601745608c2308d63612151c127128a06944d68e4f0b45069638289ab0f12000c4b789a90b021d8c64687e90aaa1e346fb895b134e25143608215134a049c0808ab303961c14001896f135216c444481a50b5e121c91f81770d0e05cc31185f10d22244c33483e90765069624880030b6222242bd8f2905c60a0418a877f0f0224b406783f282631cf42e4873e824f049c0988343128904c60938075020a16ba093c3170b021c144d587630b461e444d641018d72000c4b785b10e0a26ac3b18889020226b42d186ed0df61bdc4d489a5134e18943498ac10e222afc6c241018e0a049c4d540038e0a26ac08089ad084e000c093c58124810406268892d004e106a001c003135a17dc4a240a78e0a26ac44489910576144c26c84c7024e137c03c85f88007040438289ab09a224b405389a913461a6c34e88890eae264415d85130006187403c84c707ce01243bd882d0752137a080c0a71352109c35c84d1125a0d3c2d8877d1c1e1dfc17e83fa814f109c053871f0262153c0d284ed020106962138581034a26b437685a2834b109c35c87051dba26aa098cb69014d040635889a2814f029c2a7810113020e4c25b87bb09a224b4013895b026215e412d83030efa1d14327840f00a104c64c8870513560dac5ac40a78862269419b810113021eec1c98913084e0a8c0d280a71d2e045c09842a389a224b415d870513562644268892d084e1ae44448b531dae15a42b58483054510c638289ab0202260425b87bb084e1ae43728423135a045c2f085811db90cde0808981096e1eec1c98913084e1ae438289ab0ec618b44d286e5084626b408b91e50bc104064d187bb084e1c144d584d1125a0cdc31186370c56244c4d2825d08461d14080846c828709740a14337866e269c3dd84270d721c144d584d1125a0d3c2d88889086226943728639005626b408b8edd0b02009c6b5895b020217843a2854f04ba096c3be8781122615e434b82fd1322063c3fd84fd82220672218c4270d722ffa19bc7bb0e12109c35c87051356134449688890cd61b7c2bb89ad022e3b742c0802712b60cac08085e10a9e1e0417182fd05f60cdc1be837f087e097412d8a2700b5109e268892d0baa12cc4d48427134610c44d386a1004e01ec4ad4443896e193c39d44318862110c4d285d5096626a421389a309fa244c3dd84d1125a0d3c38289ab004e256c2d589ad0f46039492385cb1ed916ae3b1862d2006179c2d5849b1d4d110e2ea84b31352109c4d184fd0f761344496863900561cec39e8117096a096c1be805b004e289c4ad44318baa12cc4d487bb084e268c358811906fe18a44d6872f0e6a0954348866b09a224b4013877d12b6153c2f0858117a2269416c857b180200345ec85fc80f70b645e6807b0d0d109e268892d096626a421384b51f2a11b2213c2e31d8e0b8c25989a90f76175439d874104ba0dcc12a891301ca26b43c0854f0bc217942c084f513461c144d587630c4622243278639130226942808ce515720f443a485b480f70b6c01fc1d1039601ec0068427086200fa1fdc70513561d8c4448edd0bd2063c221883900c2361c1fd45e98ad211ba221c76302de063c10a88171cae44e47cf80b6883f19e433d85ed088611cc2f4841e896713444968d1d1322130c001445f88be12ca30ec1270005181e5578944835f0ca40d745d589a224b4013861d12b5112622481108b87443c008437784ba0ad41bd43358f660ddc75a83350df20032281c70513561d8c44489a11dfe09ba248c4d109210b4e6c4821505a513463ac89a289231c144d5829f125911ee2d187c481bf037c17f41258f8e18243038125052911d63828509135511c6161846c88df34744c8446d804e256a224c7d10ff908fe19e85a5020608fa220c56915a2)) (q (ReplayFast.packedGroup 6 0x8cc20943f184660fc2218c23309cd019e1198066827308cc09c44078466101a213c2331115106e119922a881f08cc856440d846646d2202c233220d0fee11990d087eb08cc80d43e78466417a15fc233057d0b0611982c0876708cc3df439f8466247a1c3c233136d0dc611988a0863308cc4bd42f38466149216ac233139d0a0611989d2849b08cc3e0422584661d720dcc2330f8906ce119898c834b08cc4ce4195846627220bfc233138105161198668826f08cc4ee40a9846626dc4ce89d90a161d1a04dc02315a22212003c007000602a404d8105026e05fc0a24137846622ec09b89b682ff001c46341758aa624ba0a2c145135d043608685b881f70f4c07d8b52828b160c5af404b8096186209bcc490a162d32094cec517ae2572084c23311750416054897301521b7c8eb40ff8f62026c36f8195081a3eac0c640fb851e1b6a04dc0a90136252206bc2331f462542069c2330a4d02e61198950815302a43d786df017240940a240b981521ebc50f40a9815223f436f86a10d0e106400380030f121d5c3ac83ab1dfe02e42c085328173001c77f80030f4e0da40cd8e2b0e3902a636f800701521d5c3ac879d1dfe48d2054c0b90dbe1a8434384190152001c2c084870c1606347338e5b020a17fc7f6864f0eae001c0018eff07ea034c2998a790e4d02e636f86a10d0e10641198007000613242858c490a6502a6350911681371ebc06b4041802a001c001809b017201043728e4701f61d6c05440fb800e3bfc04340b9802a001c46480fb02b202e43d9877d213a42443ad87608173005446480070172000a07dc01501360cf4148817b1192001c00185a301732f5c4d7409b84660cf4148815b002a001c00180b9026e05ac17081290206101472f80410d72026c4e040b981f6005419e828b052205fc5e380b90556424484e40fb84660cf4145829101f61c9411282d906e20a0416040fb80e201d48a540b9978e010419e828b05560054003800301530144179409ba0861d8c50b8609013626c200ac233002a35b419e8291044a04d45ec8c01154e02c400380030f121d5c3ac80a90082109c77f81731d722f1c2ff83a1081e0eac81d84e30d9e1b346f982f3149e179c07f40a98eb21d5c00a8d6d067a0a445ec822503ae04d460081b9015209345e383b30d720fea054c757002a2a9c058833d052235b4112800700061e24054800d0df20eac72f85810b463bfc29a40a9867a0a440b980151ada2f6411281d700b2001c02a87570afa1d64553878900e61c5408480fb0876397c0ac83ab0c2e0e7c1d083b1097602a43d985dd09ea111c05c84d707ce2662054c2331dfe06ca00ac33d0522005409b822505aa173200ac33d05160a4420d801502ea2e3c0b9817b015210c4006875902121acc1b8815882eb005420d833d05c20a2c14884050be21d643598bc706e210c47ba4015883605d400a80a9867a0a2c148861302f62dc41b883b2802b08cc20d833d02ea3ae417080e905c60a2c1488007080a04a400a817f00ea08b42fa8f75087a397c1b887c50b82172423387571d4602a20bac41b067a0b8407482e305160a440ad81750e4a05cc1558bc7062a0ecc35c8319034a08cc35684c108d627341c389c688d72fac3188a8f13890c66003878106322fac32644478466111a0bac41b067a0b84171828b052210c423584051eea0dc400387590eae02a6054817488d708cc19e82910862106c171828b000e2e3c0bd800d0eae04240ac83710152111e4e789d3088e2dda218c33d000e01cc03a812902fe1be40bb8e5e88370b8c020841a884f05fc37281850c72397c2458f1b1ef9106e3ab840f800e3bfc3c040a98f0202a418c40b9817202a63b680a90ebd05d6119817487f7001c1fd864d19d50fee003800307ce155c05c86930d7d0f9e78a878116ee0bd44bc412985b204a417043d98bfe1d6431743c9867a0ef677983b384661e7c23d87a686d708cc6f2847b17a90d6e0ea885886b31b9408d434398d2085219bc3330ca50c7e003800283eb043c4b94135826a07d20dfc675037d0bce5eb877f125e0bd44b842b380e601c429742b1803e008413f4299a2ae259a080d16d13ad017617a82990ec62bec3bf85670aca1a640f5818f063a0172053c215014e2ed46a5816e814f0d6c42590e6807f0c6c3b18e831919000e00181008067189c11b40039a3a000c01982b312dd00ce00189a1014e2694019803f134e0ac44d6819513521a4c68e8e9085631c1400189ab0ec61e24179800313421c144d582b1125a00fc5fc8889134e03646b5818f0ec6017615d858d046d00fe001805d007d0bce62682ac807f029c4d28033056224b4013895b063e0bcc4d486dd0efa1e0434882e30d0e1a240e9803f0c0d0bce0018c4d0e0a000c4d5876308ea26b415682b1125a383c4d08bf911120bcc622818f0aca16da18fc32d17a90bce3828003135626843b189ad150e1b4215dc15f0f1900ce05389a5000600cc2d3423f82e60c5c57640a7856224b4053846c835b1a1c798873e814f000c05389ad13422c04161834f035a2cdc10d849a814f029c4d487b1069e000c4a283d91c8e0564335823e814f000c158892d1a3a264477f81231c1e029a158c9450e0a26ac136834f0006197c55689ad189a1d6c28142198d323e320d6c00315262682094c0e90025) (ReplayFast.packedGroup 6 0x14cc0d24231822e108a0e1c0b9065e041402f87bb038605645568fc5053234841f38c568387070c7c442298f76178420d837316f9070e2078c5705324024009410582fe0d3c05c81c3020a2ab40ebc299004e34820e1c1c30c9e18e40ca8651073e04042a581b305aa179c0aa41c381721a4402f87bb0452070c0eb800d04aa1d1429085bf1a42004c116c027053108a6257848f0e75075e0ca87bb0b4214043558101088606cc2188350838700ac0b18071020629bc5c78d210eae3ca42e681a50526338414c415b8eae1032009c05f0f7602e4348832702fe004c114838f155e0b64060815b00b6096c0e185d9001a123c244852682b70c9c11482d90f76016425a81d702b508a602083271f2a12d43dd828b05220db41b7822d045217820a1c7bb0285004e34880b902fe017c1188012845b0954116874084633e5425a804102021eec26485910b0a09548a68ab1032a193c11845859f2a12d402087bb0b0a17841b78aaa8b0b3e543dd822906da2aaa114c4b515621d0461e86390e0d075e12a82290e81004e02f80b90d2205fc19382d5155e0b64009825b04aa056e0eb8bd90521004e19387bb06fe046408b801302b508c674c81b282b70c9c3dd837b055e0e7c1bf8117023216142c59055096a016c0e1823102b61cf431c864f032a06cc2f38dca8b1701d47b94585864e1eec2ec800d0dce392a2bec4e509ce06f43dd8c0b0e8a06bc73245758f7615ce2808571822e104a2b7c4af09ea178222bc5ed08ad07ce0f9824f0695159e7b6800c8a9b12dc5be454b8372017c3dd805105aa0dc434886b9046618e439e873b04b612d4184805b019e143224bc6510f76097408b8ab1092d115e2f7801e884304642ef42e199c2348202fc2e102020c7c26482d50842017c0ca85e707ce1d3a02fc2e102020c7c0bf83871f1206e42a9863900be1ec457d831885c314cc16a84210a95089e223852508ae089a130c00d04c20574170454b8f12069421d840f098615263a7866d0f19151e7e980b88a73194430a873d045e08a416c41bf842606fa29ac3671d4d14ce3ab817e85c3032417044ad8532010405c44458b0e09ba210c17f0eb205fc1c384210ac21072210cd210e9a05fc1c38c7b083b1d5c0d2406b80e204d403543c986121e3a1c7c0c705b50cfe293903d000509ae135841d0a6509ae3a78da104d60cfa168c7af01c905a60b4891d0c6e262a007c35d001e1d6402841b985aa1a4c140400f86ba2db4377800705a2003c0dc8b70801f001c00781b9955a06e2168c6910dde02f4003831f066a3fac2d1836b001a397c18b84850c421d6c0b9875900520814168835992e6082c0bf417580ca05d41ac892e86bb01940ba892f06ba24dc1acc7af06b2248a1b4c8c506d50d761ae806512621c2418f8f510dde1d5c1b4892b17aa1604027435d9262111418f41758b6201941668d21063e0e3c49b81b902ea24a41ae8bdf0b022e3449a4175859a16c41c7831f02ea24c40dc80650c7a187c78a438f8b62001c49a8421063d02863b18d25063d01964988065014235a2061c5e71c864002050c2cd235a38fc18f406580ca001c0504065871e249403280a1802a248a032c923071e249405082cd124e24dc23d887107921bd40328d69067a19ac18f84c50aae38fc042812305c605bc5538bcd106202c406185350a720e141ea438f859a249c7a1831e81430e3c2c0893712661b1436186b9059a249c438831f046e12b44928e5f0142151c3be877f0ab6157417b818e8a8f1c3434e869b1b6a063a256d16b1aea29e422884ac809f155c262804e871f39cc35c831f071e1a44222cf171ad10e3e18f84c90d0e10643ab892b0aae14ca166c31f071e0b3449b8007126a10864978d2110e201f41b2438f92461cb449a838f126e151c498438f8e6e248a166cd21125e0d3c438831f0cbe01f426481750a663fdc5da8bd717be1e0424c838f088a0bac21088310599151e18f8b770aae35a21b2c4c906c915163758510874f2a841d345438e26112c38b45418ec61e42124c1d1067102de05b82488a5f1d3479d410d8ace04320dac58b03690006349800080ab0154935452b8a5615f2009c52b002510de29584368007152c00145278a8a000a292c5470005147e8bf80028193032400140bf817e000a217c42f0005146e2ba80028a17150400145038a86000a05dc0bb000503060608002818f031c00144298852000a280c59d000513d62cc800289cf15cc00144e58ae2000a271c56f000510ce2198002884b10940014435886a000a216c42d0005137e3848136816b155c05a43f385620fca1f1c58502fd0e561ca83e289a30bbc38c43638a260d8a266c0f71449131e1fa8c2a8137026c1b842358c6e195a04bc2a70469007e00f8096881318dc64f406b89ca01aa125ca4f0999001601180048013092c00443dd8c860f7201ec64b08110086010803c80a71ec402944c180e2147a15ccc530571092e325824a81f30ad407c41998c7a066225dc6e51ebd12ce284817e893f14240ca4493800e127a0fbc1f7070d006e00d8318892348b41b84487a41e0652241d1c3020111ee4f38d2087330e642d444758c060e7a238cacb06e111be2118a0c820b0414020446d8a92000a235c29f1e21111e2a68002887b18943044233846634020a7c233029d10ee119850a8827))))) (q (q (q (ReplayFast.packedGroup 6 0x2d6439c8e69074609a41e78a0b03560bec1f9877e8497143c261806907a201e43b1829f0e720e8c505824b02de141c14745a9892a250a2d3c763008e148c1ba893e8b43149c21a811a8b1f0c142c744a98f761b7432184b7178612a4065825500b6094c08c84ed0ade11da237c97300a227e2157c7bb04ba0abc2cc846e8b3f031c2ba8dbd04a5112669f83a308910df60d7800d022e0df2162c2a901460b122cec29f1269166608b83310701163e0d7837e83b324bc6d2899280ab076421980548b1b0a7c495423f8ec608fc3c84429867210a228cc519136901c603889328aa3085c11a44eb869e164401282ad062e126c5888a4288f316444cd80cd004a14fc10d847906b512667e98455854e11d2224c449012d10de22a843687af13ac43d874e808b154424c84d70ec6160c7fb8def1a2201141eb458b98fe24ea2afc1491d2a396a022c55f008916164d98bd1136115663118aa9029d152e64c89588a8b1ae42218a828a87031c28085248a232584521893282cf059c21e44b19bf61ad2247c4b10776123a285c48d1a4111b62a1846c89f319cc3c744b989360092255c44f08a22d22247c42d08cd123614b83188913030402d442f8de211dc21744858a2e003223bc501001911b635a8716885f1bcc3788429801a031c292417393763514310817302890d6e1ad86d887d715641f5441d890a3fd21e7c2690f9d0d4621a835086df0dbc4b843af885a000c173c2e7018e15da1cdc92912660e66264859116150e3e20785910b650dce331893a86df26e418d895c86c31d8c2c9898f079e163c5f64357804a275209ac42f02690d461d78610867310cc2934315864e2e3a187c42d0d190a4618082908517379c14542e781820a7461c80c885c30d84343429d886a1a1a0ecc1cb217606bc28581d8852308b46f386f1051706bc1c7800c84af10cc0d7419f84ae0c0c0e5819e84d744f400685010a4d061e2198055030d08b66f38af90d0e10cc21a842d035e00347ca871484531b2431d42018de20802111c687078a0846216805a838b071405c420188661a1a0fcc04b03f2094c29341898d36063a0c3c25302b310cc09ac4f50a4d04ce35e8712825b009c49e41058182000a07bc76320661fa2074c26d053a11d2038c59107c9017e0d782da803300640dc405980c2179c23b84730dfe183c33f8211025a0b9c18d805902c900660bf841d0032017c0804019899e006403883e7032a0c7c2ab815880bf01c400c858105aa2f440ca401980e20b5402f801302fe0c6400c87af0eae06940ca81011d4e040418e8371010a143466e821480b3061c0c48356803301c4348805f0172004c082817f00b20a640748019020103a61f3831904662e0202cc059008203a43ab841301a62b1c2ed84af080e0b6a074c101046612dc32784430bc21d143558223158e003424480cd08d901661f3819501ee0a640208101046601641e881b3096e110c2f086ab1f81016616a8b630c460334293852501d204cc02c87590629016602c81fd181610e2099c429073644fc02d411b8192149200cc7a102361bac00c40f785861d64187407181ee1a4402f80b9002605fc31c820100e204d409980731f120ce4116420188462834790800d095e16b439f40f782fe18e400980b90d2217fc3ab80f70402016411440f782fe1a443ac8d210c7217fc05c805f00e62e741358feb01ee0402135c6e502021a440bf86390bfe01cc5ce87591a4203de116817f0eae069409981050af603dc293413382fe18e400980b90d221d5c0d281330eb217fc1878c17008204041008071067609ac6ad8b450b9a03dc063426b8c7228340c2927507321cfa100c639084606147908ad31b5104ce0bf80b9040209ac2118a0d1ebe1d64099426b8172004c0bf820100e204d43ac826a81ef155c07b426b80e60c3c18a84070dc508a631c8423141a06147908ad320ea0f7c7da41fb801a108c6a441c380ea01cc37386391f2606140ed873f07be097c0fd85ff0eae2b9a07bc2d5002603dc18c415985aa179c0d284c30b0202e41b8804105321a6434b826a820b153c009831915f63e2207bc76706e216443c082f90a1a0ab42554013851603dc0098299004e3e2207bc54f01ee017c3dd80b90d2205fc08282910c7200ac197811706fa0aa40aacb511a4104160bf80f7020a017c05c869102b206cc16a81950bce13e411481c30ca20e7c17086b902a90b863dd85111a8e04041a8825389ca139c02d42298f7612d425785d3065e0dfc12d872900b6144427383510201070e0ca82d50bce1eec3a2873b04ba1ae40aa839e82b305fc07b84cf020a017c3dd80b90d2212dc327839308861d1401c8255081a070c2e78229065e1c1c1be8159155a0a4c170829884531a441c984b70a9e123425c83a11691070e20a848d1d61056e1c9803b04a6185207bc4cf020a017c348815b095e03dc114817e81ef1a4402f810502b601cc0e180b90a8a040407b8291032a08cc1b9836f02fd0dce25787bb18161cec12e825b091a016c27284610b2212e444f81b286df1944327839f06db05540d9429180be12bc3dd86910dce1cec31c817e83870b540bf85e7032a18e4015415b899e041402f82d50d22070c0bf85e70bda17bc0ca82910a9e3e2434c869702b6007c59f42918c721eec2b8802a83870a2c26181c28517) (q (ReplayFast.packedGroup 6 0x11be0da892a885706d44ac4419925e009c4ae43af936226cc2d589148353161c2a98a71055a06a201fc927125e24948d6803f23ed0da63ab81be835b1a840d64257803227e2103c54305ce0564242407580ea1b842ec41f589c6150c0ac8251001a06bc77941bf810205fa056d22105a902063b1807b112224c44dd8081137e04dc70780ad063e10bc27f81ab031e0a840d0c4c902772d4c1e783d6815b24c403d89bb010226fc013895f1c1e22443b18225099e270c85780011dba26f42c08b37135e02b44b98f030aaa27e42a7869b02e6068412184290a4a10d438582c9019236ec09d84c0815b26ec4df89c3215e2cdc4d78edd0b0200044de8a63062e009c4af84590143138c0d08429085a081a040c081000e01ec821850f0141020649880ad010211ba0d0c4e30a4d020633580ad12e602042d889c30e1201ec4dd8931044a133c021cafb13f211440138cdd1d9208dc4078811103a1a7c021856d0a1210aa056c931004e02b44e1859100f626ec76e86d50dae0352086cedd0efa14b433b40ad81021eec4e1807b137624c411284e3015a285c3c181bf1d2e26f42c08bd0815b138c3dd89c3004e257c0868f9d209a02b476e410d85ce068412b8002810302048488973135e270c38489311122197c819805d15f61dfc086856509aa07d44334081935e270c384807b137624c44488763044a40cc59b90510d96009c4af8791062e02040d0c36905ce06821d6c36905ce446207dc74f14a203ec1e743698a361a8c1d743518b02111a1a0c433088d081e0e88c26837f147425e91690aed06263dd85770e761cf425785d282e7081c43f816e81ab00941a7849a815b160474b407b815a05cc377831f01aa26bc2a9835d0f021df417182ed21221a444af832d00f505ce056831f01aa26bc2a9815681ab02b41ae81890ede42440df876f21221bbc003835d0c02009c3bf895f1dc603546c88173129106fe4b98007137e245c013895f0efe320c34883171bce0daa0c4c0ad06ba0cd423740d58c9603541a0836881ef132462b40ad938602b43848931044a062407b8183037e10644d78351166e1ae42ac894886a326bc4488763004e383c5fc895f150e0d444c284a10e1e17e43be89f9166a15941d644198e1226bc5048b36837f06fc112818909c603dc498802712be150c12f869113f225cc7178948837f089449880ad031203dc3848a09137a232427187630fd23884882858109460b0c29384190cee19ec2f78e0f037d128e2fa914481ef0624056870912621d8c11281391486383c25180f7122e26bc4af8bf9150e0d444c284a118d217e4269877c8bf31a6c9294351935e1d8c1a89033055a1e448dc831701920b6c171878109a7159492940f7894602b407b89bc894708940c480ad1262133c2d884e3094616c470787090ec6290c448895f0a86094412f869113f21df43bf89730a6210fc45986b7086606bc87544a38272383c3848225099e232484e815711220bf42698a090e21062605689310312128a2eace2f128d128e27f8e0f085e22444d7818f04522f3a0c4c0ad031210bc4988e0f09fe26143b184c90b22141415685d4885f1a6c2ad877c86870a3401241898686424444880ad12621d8c2c884ff1c1e1dfc88281890da10d0e2fa80ad126204e448b88911c1e13fc2c983e90b620d0c3be855b031e20e425182290e210d0e448869b02de063c41c84a3068502b64e18931085e17e405645f18a86097e1008664843b009c4b2410580960412056c42f015a24c411289bf12e627e410e824d005d0876028869109c617c4013895e805f1a4402886dd0d121a1c06586431e62371401740cb8d12032c39e821d04bd17de01380288be31b74100829d1bce2be423b811a885f17d421745b3804e17c2217c225015a24c43b189bf122e10bc1d2895f0b6626bc44887632066197c3bf82fb05fa1df415685650baa05bc5988d3f199a446a2eaca8924a516ce34885b300a110be48b8891099e16c427185d5130a009c4af842f0efa1dfc17d82fd0a62134c204c44d081110be3488051045a379c21740ad926202b42fb85f9937e11bc24a89488bef02b42facfd3129117c64b28e2f129d173e2648591019a2a24156835a8af3191434880510dba3d02167c715001908ee26485911d660b3a056c931044a270c0568e9f137e2244300877d0a9e154c2ad855d135e1dfc2ea82fb130a06462f4816e815b26fc4488601044a1a44028866b015a188c08581910af212dc4b985cf0476114457d45cf869225cc48b81df027e097c5908de712bd08ee27f84d4832316442648763135e154c16740ad80a219ac48b8891044a13fc2e7897321222bec2ad84d510ce04fc11d8191015a09fa2e7c0510cd622442e789af0b0e020626480808b9f01443358691137e18042bc85cf130915e63dd86430baa12dc68185788bd3173c18480cc8bcb1b742eec4b70c86191a2eac6430a3a45a401c842307ba2f0c2e9c2550019173e28284c9004a0334711821b06b5172e25b86430e75172671780b88b8313141eb41658bd636e40b245bf94661d8c2dcc217236101860308d8708d916d62618523096231a400845af9a423f4c2d745b38dba08b2256c267095916be14d839e8b5b1bfc5998ea7042e0a52287c35d1292099c020895e85cf030460282e680d30a7c287807900d2) (ReplayFast.packedGroup 6 0x16ac483405981260b0c1b4803f00ce062402c8895138a25d44cb82f5008e1dfc34c852306ce11a202cc70903360674238807913f22bec22880a90d9635ac5e882e50a1a14d440587ef00b1067643e8977008e179c3658cdd0fee09a403c8d6b09f205bc132860e833716c4384888512da266417a89f915f635ac66e8ec908a2018c121881901c2037413c824504d218b42d640a9815213520c4c067012600fc0df86a1030e40ac006818912ea2bec2a78542831300fc0df809300ce0da433586a1033640ac0c4419b8b621c24021896c8313061c006850116a2153c214406781260da401f85b1037e0d3c02a805f00ce22544e28919132e130c02384fb0a4601e46b5818f02de012400887fb061220b40888a33042606240ce898683130fa46e18a3d075217b433f4067837e00fc049805500be0da40c482c3069e057c23880670c5a16ac4c484c307a2148c097c12f0495019e033868a831306fc01f809300aa017c01c8369081a193c25b83e905860d3c0af87bb012a06243168d3f008e2cfc6e1854f074210441e580050a7e2d4c2c0854509da1ac20c4c15f06be48bc6cb891b0b2a28cc26d85e7093628f4109867e82bf24442d5899880ab1a840c381af059e15dc2a184e500aa094a02fc1430ca2017c7ca84e70d6215f2049c0ab0126075a0aec7bb0ca209742cc805c81cf0e4418c409386d200fc04990d50b621c242fb8871125624cc4928f09125213bc02383d119ba18ac11b81d5025e20ec25383ef07461f2a049c369007e024c8d680e710e224ac4998927124a3c2418d84fb06aa1dfc2778ebb0021039e01391ad12aa258443c89590197011c66e877f01670dd4054c1ef0a51024e3dd81bf0c9e12dc2fb8871125624cc4928f0909f6443c277801103be0864129893500ba045c28085e080cf18ac487405f84ba050c3dd8f950a721ac408c856f0b1d01763508188807f103c01f83690152017401f838700be06fc03383a50532091c0494067807e01741c3805f0b92019a049c01317ad019e2a9840480bb00fc1b480a9007e0e1c1b481a5037e017c02e83a50532091c13e405d837e024c00985c900cd00fe059803f125e25c402e83691c56264a02ec03f125e02cc4b882f5137222341b4899315f61dfc2b581eb063a148c10a83f2807f02cc02f8709007e0da407386010aa608ec5eb403f81660da4073805f06d200fc059824d037e18e40ae901f0d22032c0af856121c6221402e896c82bf06d40cd40cb8dba032a01fc0b306d2039c1b480b300be00fc0aec92b06a6249a01fc03f037e05740af887504ee25320afc63915523af40af842317621e040638e3a82bb12542d488750ac223942d340b3816624bc0ae8369035b264c62c8e6082bb02cc4dc888d125e06fc02f863906d231644c9802700f225740ae824713660ed46b5801104120ab44a38581064e005c2118315001a061413185cc802f031c1598017044d057601385d512b902ce1a7805f0c021c241b480b318b203642c5899e816706fc02f80b3035a091c1b48c5902ba267c1fc893b13a20eac26c87810efa1a5c13881f108ae1d3a0aec46f052a06fc0ae887504ed0a560da899884ef0f0c15d415d8c720c9c0af878105c62abc16c80c702ba108c18a800d030a098e1ef80c882bf1584871888502be2cda123c6390dba0524350822d0d0e22b415b85ff13d610da0d6c36901660e94215908e81b3154c2c3878d055a32e4527835b057609ba059c05f06d202cc1fc8640818b19844b440b389821212049c25d0c721b743508349012608b42af85ff07ee2c62049c6390dba06b202fc1bf06d203141d2805f0202024c054c0a90631024e0d2838704fa0a641c3819501722c041a784a30b0e0a343c8405f86d2017c04980e71371024e02f80c506d21c2404980b3136224bc4468971122a0bd431687810ad215ac80f8ec9097e135409f852881671c241b4805f0a59024e28e899280bf03141b48709069e024c4e5899f137222941fc893b1242423c059862d00f21df43c081f105c60af402f89d101b22924801850d031e323c13b8817048d024e1a780c5074a0da40df8263052a24bc4ae83af0126128c4a3429586d203141d281b504c70d3c0df8993132e256448885ab133231644a1834f0352128a062c369018a34841c38263034909f60098b0c818b0da406289cb133e26e445283f9127602cc66b8afb12d225f403c877d0f0207c417182bd00be27441d58a4880bf1c2433584d50896113c2db84d70b02131402f40c583060da420c836f0ab226c44978993111a25c417a8c5915f61dfc2b4856b128e3b2414a80c5136616142f38d6b0a1a04f413e87e708e6183c8b1867e852b264c497897115f6155c2b585690a9e0bd43bf888d0e1219ac17384d50a2e141c21483b50fee16042798269052915663848369083214b60da851d925622144b6819b203e2fe402e856509aa043c32d436f807e24bc446836f03d625c201fc03f18ca134e013895888330da40df834f08320b0c5ee847109a626c449783b500f2011c291808f128e128c06289b31ad6292427c81ab19da0f3a251c6a1064e128a287c58100bd134e1b48419098306d45ee44a3859e0b9c35c91190f1a10b41a842cf85ce444c344868704460a740e88433060a0b3a02fc2e7088e10cc02f441986d21064242c42b004e))) (q (ReplayFast.packedGroup 6 0x792004c6e50f5e049c25b800900fe039200bc025002605d4003831f037e0da42648017002a0172031ce3f0099005e0138016804b009403180b880d71d5c62c4063804a004c0ba831f06d2132402ec0a9128500960098175000e0c7c0208369004a0a6469181a4804b004c0ba8737004900ce8ed8da512b100960038041063e009c52d895d12c6160c1b24013881e00944a98033058600941b480131286155c22d803f881a13242c88a89068500ce012836900661804009870900d610345d084c90b22173c02685491e2d00961b48033002606fc01f805d00c60b0401281711275009655d802480c718e4337405f88463ee202ec03f06d2004c20680ab00ba0e3a026c4d3125500fe1b481bf006618e4009803f0f760abc03983310146034c026805f099a14ac28a8461171e0f6202fc1170f7636ac2098103223101361b481bf007e00cc009804d0052018c02f893a80c7018c264802701e20d8c49540a3837e00fc01983690f7601cc19882af007212dc0cc80a3048e2e3c16b40a3807e06fc01983690026013406180cf014601ae035893a814700a405180f1881a13240788027004624ac49a8219004a033410d801081e30174495855715a1030e0df803f00660da43dd8073055e00e419886b10b96153412d805b0776356c71840a381463482039c63908463ee4790818501a600341ef848b1f6e176c2f1873b01e21ac2031cd2101460a6202ec0271cc22562021ce2b034900ce0828013007e16c4384805d006601cc031813115f6155c1658043133d018e3848135139622944be898f05ea132431583d10a0a1e043bf855b0aba29140618221046e018c10a818f10ae143428380fa81870bd4061828f0a0e135209ac709027e0bd409a8895130e121c57d877f0aba173c2f4850c826b04fc2678134827f25d41cc896a80670174009803f037e0fa43ab813f127624cc493892b0aae1644023802515a214fc18e8032827f1d5c09f817192fa0546715899e827f1d5c098813f029b38ac4cb413f8eae04c471581358b621c24021c0cd0d96010a098c01b1cc225b2083c13f04fd017600981bf00ba24ec2648757133e02a62ab8b5880bb02a4009803f037e041c4998399125204c402e41078026041c1b482cb0732023c4bf4107807e06fc3ab80a90026041c1658131807e0cac0df8497022e193c3dd82c3026238fc78b82e30d220dfc221825b0d562f3438a8151076217fa098c7570f760d3c0af85910d42490422141078eae0b2c02ec64f00ba1d5c1f487bb020e3c5c34885450199041e1a782c317ba057a054c0a9020b004c69081bf0eae023c0d240a9802606fc054893b0eae023c4cf40a9802602a44388933124a0da449580e78aae011c0128cdd09a21e02054c013004e0da40478958814733840d2403399ba0f4c0194073873624ea035c96900bf33844cf401792b2155c8fb4013807e06fc009863900d601cc05185010172017c00b407380d6348401f80730a9e138c5a881a480e700fc039850100d60a640808d2106d206941f083190f7615c2039c06b1a420a640808371037e004c31c803f00e602a427386b10056039a054c013084601ac0df8639007e02e4790800d026a06fa039c4230c723ee405c406b837e004c31c803f0152028c28080c700e6150c223854f09c6139c6c883c10f021ac42ff82e300d501ce063850100e606fc08384b70a86139427382530d62111c08280390bca066421c41058c7209640a68349173a17fa051c6390846028c08284e704a61ac40ce8131001904160518423026a04120a4c171249504d631c84f50335028e21181070c7212dc09a8253034e093c12c927501460e9a09ac4b7026a00e40cc8148826b06247c084f5026a05b408d406b992e01aa098c24f0e7a174439f4105884618e4006819b020a18e4358821f026106760838639095e13d40cd84e704a61ac40d381c303fa07ca0cdc04b0a4d062674a800c8293028c0a441078312045c280832b018e041a0c4c7bb0c72108c0c48119033506263dd8639084606240cdc6b10e761cf425a81bc83131eec27383050ade159a0a4c639074e0982054c0ab002600fc0df87090bee24940a48927235a1d5c18d88711256011c27d877f06aa02a475d84d4829324940df804d126a14243ab80a9843221c44958f09008e148c887801104ea024e3698a3280cf148c1ba404d8f7618e41ce8148802700fc0df8093009a348400983190172095c02fc6a105ce061c8158407001a01566de82530a85004e1b4804d032a04046908093007e06fc02a82d50466017c2f3839f06da069402a82d500260fa4002405987760ec47ca91191b3e030483680c8800b130c2f38a491b862d4433b8269089a0e24002404d81260da401f85b1037e01644e5899f114a24ec026897d05ea0eac22084fb15f61dfc2a7856b00ce27442f3869905ca14345248803108a09a41e783d30a7e165c2948a510c5a0502033c6910e1219ac0c3826b205613542168435001a077c75d850100b60c5c381811a809b267c4e585b100aa274402f85e7124218b41d584fb149209a48018a5100ce263c026889e80cf267c2d883e90be6370c2b48005009a344202cc09306d200fc0df805910e224ac4998f0909f6443c03389271d9200440ef82f704a61dfc34c8935040e248a033c93305860d3c02a893500be) (q (ReplayFast.packedGroup 6 0xbcc02c8d07082e3b4c77c845d0a4e000c081818c810706d44a140719c5e076c46c895c80d7383c5fc8a87046e35ec0c740338b2610bc2784015802a06040578033002a01ac3128065002624c449d8001126a030c66a81c507ca01c42ca80831465030e0578065126201ac49d8015124a21c43b187570b1a337416940af853e0052050c72d00810056009801500ca0dcc00a893300d600cc032893b14c6004c23d8cd51dba000449a80c3010216544918083862e0b0c1a78083093614f434880ae802b030c040803301ca02844e580151295028605085911dba01ac05080c305861b1c36480d4814303944a580e50802030c18f82c3010201ac019834f00260c9c07d80a1123218cc8828a330936083410487131f7e1a444e280af830e4734006842d018e4462050c0130066020406180e508020c9c07d806b1dba16040688e0f015e01e417e899717d602844e240d1808e0342057c183112a16c41a781c7031e1ff440b8111020a18c400e849f015e025406841058306100419380fb063e1d8c1a780b71f7e1c4c4e28691030e067c8e6842d00b903ee35c84e91de62acc05680ef8396094a072c0c300d600cc3b186251c1e039421784ff01de21d40d581a101ca01ac27f842f1c1e063c15040ef88b213fc7078625085e020400a88a50356063c2648763054204ea072c31f01de2294072892100d6383c31280810ec61d5c4cf8079024603340d582a116cd03be072806b018602040198a630d820b0c2d8834f0eae03bc24887630d8218940788bf30e9633745a9816681e3383c078818f0d36337429e849a81e31b0440f8321042e46c403040ef9c1e1894488886d00f2048c5a9801e81cb0c7c03580c3010200cc0728953063e00cc03580810186039445281831c1e18941938757133e048c27d80ef16a6443c00fc1c1035620141e787f70bd6007c0a0827a81df0c7c35c8d311de602b42a785f281cb298c3b186c10f1a060c7078625058616c41a7875717ba11c40668817103e02dc190859509f616fc887846c819b383c0918079031d030e040806b0ec6004c061887100ca24ec4928cd51dba16541698d6881870334061812c81a31d5c4cb40c381a2020403580330b620d3c00980c30e5a43143ab8557009903460358033063e16c41a780c3019b009c4b040c38ec618940138e0f14b625a488286c114c6126c6c38217087a18343a583d117e611b2035c033069e004c4e3893700d603a448e821d01020b0c4a7801513aa16ac66e89cd018612e436b80cc8187004c4e38033129e00544ea8cdd064e24dc1a7875713362d442a78083015b150c0ac800c81070b0c1048ef30936020a035c013126e0a7c0c185090026227449b89c7006616c43b1834f004e25940398bdd012a398403c831f13aa01ac8348b5119ba011c6e1854f015a030c31583d1025d030e1d487db105a02bc3ff8110815b1d8c1c28d110b02046c0b58f90802b1cb400a40738eae0202019c033128e01cc166831f0066154c0618875004e2fe470780ad17ad030e019806a80e71964019894700d6033c4a5406b8026253a019c06b063e0b340198455010201cc3ab80b19326155c0ec4073863e004c2a9802707fa2fe45eb8781149e0b8c03980ad8d36028e0b787f5157a03440f34073863e154c10e8aa701622af2019c06b059a0a7c03582cd063e009c5e380810eae00ca035c0130cb201ac4978933126e16ec1f2406b802619643b1834f014611541d280ad1c1e41cc527806b192a26c40fb89151dba16545a981b109362fcc061406b88aa004c1a7807301021d8c0678511208e01aa061cd87042e08d403040ad88aa1d8c1d280130cb20d3c4da81610a3206a405681b51335028e14f8183002619643b1834f0186009c7079073149e039464a89b103ee3b74051859507d2126c10b80610c121d2c5f940e580260d3c01380730102033c823896100d72cdc0da90e90d7201ac68c40cf8d822cda061c08100261d8c4da81b70f1a06d43ab8d18815b004c0408763036e460476e86b900d502a63b185c0814741cc3c69047036e02942dc82a280e7197c3b180cd03523252035c3271566072c02e86a70a360efc216845f08cd01762449118804b0a9c035401380260094235850a804b004c0e280251fa611d402e806b8536348202ec013004a12640e24025802600940ba805d00d600940098737038901ae009802502ea01740128013038a0a4c3d8833680bb11ac246402580260714149805d004a348414d8297073e0c6412e87bb00d605740a1865102b61eec35880ef02320cbc0f0838280d705fc012c05d002607141498025127624cc22a846b04ba1eec039815d028619442ce806b1d4e0c5c1c0837b01de0464189839324cd01ce012893080d70c9c270405da06201746908101070e04240358757160a0692035cd21002606540e28225052e0c640138299015a0d3c39583ac80bb004c012893b12621d5c49781b50b19009614f801280330b642e68f95018e047c0644017804e10ac4ae4013837e004c18f800702ea005c3b18019004a1b9431c84bb030a0fd402081db053201743d784a506660d14143812704560e5202ec2ed070e154c3c2402587ce005e009831f037e005c02e86e50c7206141e58025070e01ac449405d802e004c00382d502ea12b418f86e9032900963d786e50bae) (ReplayFast.packedGroup 6 0x5e2aa86c10c4a05cc00b824304821c2a00bc17304862fcc3a58269087a43c430240158cb200540ca801305021b0459b8386802b19648188015003a006400b4025806a36d423640158026005200ec00508d601ca00cc013000a11ac80f8e0f00324414248869b12e20dd44c94019966e2c3c68c4017800a004c4da89791c6e266a00ad0ab125d001600a8005002e16bc0e240058032005c0e280151a420654002831f0e5a028416a82990bce0f9c07b4005809e00540ca8019002e004c1408d21020200941cf8005036611640138299003a025a002c0151a4200648188017004a0e7c034819500260a0408086c1009e009c14c8005012a024200cc017038a00542d78015070e004c1408d2100320c7c2a983e71bde01a402c404f802a05fa00cc015032a0e1c0098281019e040200bc019009e0cd400b404f87ce005400c805d009e01ba038c303180501be00c831f002a06542648d21053201bc8f582d480df005400c805d0e5a02e202ec01500320c7c00982811a420e1c2a983691bde016662c843b034a13141c3837111e2158c5eb869b0d3a01244168d110751013e05080b88033103c00a801906d2069400a810100260a045fe82d50b220fc435c804e8033005408080190366004c140910501460e7c31a8071037e0174037807b05860b540dc834f1c420e5c24d4019802a028c03881bf0026017403d80b9064e00e47278059064e18f429d801918020f62051c015014501ee0098015015d01760df8071002e02c402e8f9500f6061c145407b80ba3e543548dcf04a601ea058c015037e01c400980af87f61e5c05c40a38a8e01c6009801502020a040ca86c100e202562c883f080e3005469080130502009c14c819502fe005c03881b3012a025e76c82d4812b025402ec4e5012d007600e8253012e017405c40978d4e10b40c3826a80e30054080806900e2001600a82d5002606e41f481a50502065436080051a4101c600a8d21004e0a640bf801700e2025605c8f9500ba072c6cf407189ca01c2048c01d04a601c47ca805b00f7030462580ac80e31a9c2474069802a14ca00ec6a9033d005e00a838706d2069400a856102a9005600e8017066a005201fc08f0099007600e81c508aa3f4c00a401d8026005c2d880150ec60d3c01f801d1276275445289210a12009c4b48e0f01ca267c2f9808f019a370c03c81230a9e1fec02484fd105a0ea44a983851a220c9c5c785810235007601f801500f6004c00b85b1003a21c449b89070a1218cc01a89290eae18f4495910f0b6a356444d8720806b142405880350146036c3c080dd01c2025a00ec03f002a01ec00980170b6200740348757081a13240388a89015e0312034c01d007e1d8c0098a43069e10c40348361015e02da034c76306ae13242c88a890519007600a80170b6200fc048801301ca103452780951c1e0074062816900d202d4061910f128503167078a4f07d2031200ec013012a383c2068a4f0ec6290c00a807b002e16c400e816900d202d406182fd17e621dc3c0827301a9030e52780a3a20a028c0c780d0816b02d44bf4069921e24446cb80691b86011c03c874b071a2d7409583ec803b383c2068a4f069e0fa431e805901f6030c3198911019a011c00e40c387d203a406140fb85fa21dc5e9877e81d344143b185b501d21b2403040e9864e1d8c1a7849b046e3884519818f13321ae421f822d21d60172061d1050ec624446cb8079002212c43874095881a004c5278015002e16c43b1834f123a41a44cd8b591b8602540238363129e153c19380c30022063c02482ad0ff620b42c08b8f09fa0ea41c2811a81870bec083409181860242072c0150eae01ea048ca4f00261d8c52181611216255c7079105014603440c782fd01221e0406ac0dd012d03463b18229046e28cc6c38550816f21d405b40c592121aec4a186330169030e00981610ec6290c4858e0f0c6621e403d83e90eae32ec27d80b580f216d201fc03f002a01ec3cb8922807f005401f8027018900fe00a807b0eae02d43b1834f004e00fa05ac34f002a060c03d80c3002e1e5c06882890862383c43a8013128218c406a8bdd20d6033403c8b51002202d42a782090159035631885b1099e07d4886894d0efa1dfc35e86950a61034600a801700f61e5c06181830b620d3c1f48757081a21d4707828917ba03340918079003b1fec00e81112491030e00a80130b6502de2178e0f09fe00c40c78228816b1d8c40b80b7221a04cc4a640b18d3a08f43bf81ed1881028e34d849d08121df203ec3d50169005e00a8017059a028c0e2807b063e004c3ab8c59004e253c03e81ac814b2f5c3be85571325028e00b8333059a00540518b1101d1028e32f8017059a0c7c009801500f61d5c0388027016201f627f855307fa2f5c34d80a30fe62212038ce611335005e32c8017038a01c403e8455047e0052038c29f002f196400a807b002e24bc0da8d68802f005400b894700f61d5c0418658802f293c013801500f619641a78071014a245400b89830eae264c6f98079012a1122057c0150ec6004c2754017802a004c32c807b004e01c405280390eae02c400b40a5802a004c32c807b0cbe009c0388039149e1d8c1a781a9002e05a4057806b055a1c3c25080a4815f262c48e81b7006a1e441568d330935005e3ab863d002e)))) (q (q (ReplayFast.packedGroup 6 0x540048a4f007a01a649e806792a601863b1894f220a0b4c4a1403d800a008400a8a4f009a1d64004866b0042180401e804f88f22752026c00504021f8a01fc20f1335007e3b18659244e438c6c48b39003d00f64af8031841e270a004c0050042190c01f84b70062013400386e50f5e049c004807f0b961d0c01e85a305a207fc23f834701fa2ba4209404d8062013c348804c809f00140108061002a00c401f85e500ce1d640288029009e43ca033c0050062008400a840d00c200fc2f2875900a21dfc5d6877d00ce0eda030c0610d2200c4026c04d05050186002801500621d6403080510efe2eb487980690646155c0e6406980620054206804d00ce254a030c03f096e0084321834904b21b743448cc50bf5013600287590062008401f8015081a013402890f30efe01845d680671fa225a2033c77f01c612443b1895f1d8a0bbc4b684c300220ab436981bb083d0196291813c809b005402b86dd009a01843be86910bb9018619185570a96267a026c6430bf605e402f8c9707b6015c280851f0bca149404680f5180900c601f8021066a009c010803f009a00540308a4f00a2055c3bf854f01c60b8c031803912be0bbc01585750aae156c4cc816f133e0c24018402b8c86108c0158bc31b9a095412d805b001a118c0904063800a12f4118908080c31eec00a86dd0952172c3488059864a1df2026c04d004100fe02c8007013e004c0108059063e003c01f812917ae25c202cc00500b200540d140598042005402c805d92a6020c4a34059800a0bcc02b803907ba1f8a02bcaa3000901361628004804300143ac801500420c7c02686fd21e5015602a8f1712b101563be804f9d8a0c8a026c021008700145568948807f2ab40024021800a1d64010403381161492016c0050f760aa402b811909ce0b742b7832e804f1d6400240178026005a010c9c3004226ec8a28a63228a22444af8973004e43cc7628ea71d76114426a402786360d52010c949000a1d8c15489bb1386257c4488015132a06d407384fb098626bc66e91cf09de004416981df05de08644df82530efe26f4290869100420b7402d832f09ea13b2010c7bb04a610b434385730aed007e62c8993076a170a00ec317065e1e442c083388037004c71f80df1c79006600285210f760aa42cc869100a215dc3a040178aa6111200ac75b0009004e1368005802e02e400b80050202004c01680148027005c0eb4005800a005c18c87890032004c2078757034a0a0400f8d20803305fc00bc01706ba24ec0098937000a249c438876312621d5c4958f0909f6211c04285550021005e0098017003a009c010801905ea00142358081002a1e044fc92230d2200cc18f855700c6266437780bd1bce006a019c0270065008601081928067254c00cc017002a006400e802700660544016c33d00821bbc01640278026006400b801d004e0082019c019003a00fa013c01705ea001423587630f02157470782b10aaa00ca00cc01d063e005c17a801500261e042a789f90d22009c00c86590be2430a00cc31f004e001423580170032488c70782f50f0227e422886910562153c3b180150aaa01ac03389990be2264a013c00508d60064707801705ea1e044fc845105621d8c0558067009900660098005002e0bd4235878113f21144158876313aa266c29180b2802f001449f800508d6020400a801312f200643ab896d0c66243400b81db1d7a37f42cd91ac80370dac57c841d10d50066002801d12da023c002846b0026009c4aa897910fa00744b680cd1c1e005c5f98763002a0c7c4be801b161e130c4b880110452361c5198fbf0e260c5c4bb869104be031c02a4017802600144bc801508d602041338955127e005c319890d0cce076a00bc00504ce09a43a6887d002625e42358e0f00e625b409180790356071c3e787f9002e0c8c71f852f04e20e2426e4017800a21f4009846b0e9601cc4b6807912f2383c0918049106a09a40d587cf019a1d343b1831f12fa006c5879105002208a46c380611f7e0e8c1e68e40802b005c0028319002a019418f8019008500b60028013077900662998017803a005c00a8065063e05340098015063e0194010878907560bd4002846b0ec6189421787810aae15744428e0f13f206ac00c813a804338ac4cd4017800a0054032846b01020c7c009897512f221f42178e0f09fe06ac3ab896d064638fc76b82710151005600a8017020240c46908005034a004c1408319003f0dc40668555220a08da00bc533002b00548188013000a005c241893b13962754452897d0c4a0bd43c08e0f13f21a6c00c8021133e15ac5a9801f1aca0fb2010c0050906004c4ea88a512fa24ec17a86250f02383c4fc869b0032008438582c9048208e40924021800a25f449d801313aa189424188a505ea1e0470789f90d3600645a984cf0b6206ac12183cf09920f5a00cc02d054203740c74017800a11ac00e90310042013c00a85b1000a383c00b889512ea265c0918066802f383c36086250f1a016417a8afb13f23b241588451002e021406683751cae006202cca630c4a009c002887d003625b488780f0809f40c40098005138e22744bc899b05ea032a010c013000a21c423d8933124e24dc66a892b006e298c18e8123010a0d9c0d58a9d21e20ba44058164803343c46dc80211b65) (q (ReplayFast.packedGroup 6 0x135c0f88023089e006a000c9bf1376270c00089bc810f410c4e189bd20a20432041c69104be2322002c291000902061bb800480ff37fc00240138026027203dc153000901e600982fe80e73dbc002406f80260baa036ca6d000901a6154800480cf0c1c002406386020012030c1470009017615a800480b70aac002405584a6000a027c0651299012e173804b0007000c002400d8012013c3c0815705c60b9c28b800c809f285c44880090a9e081c028877f132a15a4026d04312e626ec4de82f721e214d2001c2e70005012e07782de808b06d44b84043800a43ec17382530007000c056842d0a6d00fe0048029004300141738020805300241738f8f05be312c16d8317153628cc22386b9005100ee00482e70a2e3e3c0064029886a1a0c01982228043074c27b8ea30d460c3a006c00905ce0b6c18b833b0a8200342c08340803b001412e830114e60cb43d8913080170014004830105ce27ec4e183170a1e1502004c0050eb2002401080050eb225240028aad0015006632c89af036a2652005c0050eb2002c4af8015132a270c44887630a460b4c4df400f800a056421984e709ca010c223400b8012007406b801d0012310c002801d0016191412e800f0f7600a401d81150e861d1421180190eb6119408b80d31b5500a601385791792018a007c00b004e00740148947002a250c2b081570efa1a4400740298016009c0048293002a0bcc01486dd007d00a600e8028807f191401f804507b6325a022c00504ba1914265830d005a30cc2fd83ff032e1cfc1428099180900fe002825d0c8a132c18680271ffa05240a583dd198a003402d811314da00fc1ed8689078e1cc420b403f882a1cc42e240338b7a0012016c00502da01b200ec00b0012007402b818a803b00143ac800b00123f4c00e4017802e264a005c00b004e0024010c2a512e5002e004800b004e007200fc4f508ed002e00287590016252200cc005061a472c840834d045e03ca005c00b004200143ac825d0032005400f4021800a1d6400589c3000a0024149875904ba006429087bb0ec60054010877d0efe153c171841b005a0dda010c7bb097a0e4c35c802111aa0ae2010c0050f762f241bb832f09ea0082016c4f5065d00860168021084a149a010c005006603e200fcf171329002e002830b000a1d644e180050026002c3ac865f069e1d8c4d785830aa6005404d826e803b0a9c48b400b800a1d644d780050eb2270c00287590cbe1d8c00a842b003e0074351842d0016008200ec01d086600863f18004803f014400f8b0d1602265a00ec491069e0074009854f0afe03ac1a8826e803b0074002401f80a235e40ab877f07f21584871856505de221400f401d803a29ba00fc16f04ea0f22008c4c30021002600287590012007c02540098042007c0048015063e0cd402880a48013007c025801f00a201143be8015007e011400f80150012270c4af805111221df42a78021009a0514030804f065e058c15b8526809f29bc002404d800a32d45198949062e2f02022c01f008a012e02890a6808b0054384801f00a200240108601010e22444af877f05e20bbc4e180450aae156c0c8897e808b0054004801f0042021c2a7902d1292001415485210836140427a85c68053014438d401f803e00a48798557006300544ca4029801200a4010801f0cd6180400a90d50992257c018876f132a26bc02289be80631244018804e8053008407f8709003e19ac00486010ec6005486a85cf1385007e00f831f0052012c4af89c3040a26fc8a2820b12e5012e00f831f0042015c00a8491009900a618f801f00120084014869111221dfc3be82e30a9e01540a2801500d2001415483b904060a1419f868100950156002831f003e2244010875b1fa601364af8061138500a618f801f0042013400a80288087022c07c401f803e010c34890a68087008402180090dba1a1c3448d9100aa008436e80090d0e364421686890402007c021801500ba07ec0338501039e1492033c29d00ce016c8c281c90a3e0032033c29d0176456405f405d863e0934017811c8087007c01086dd001212543228493002a3a04263858103f1007e18f866b00421d8c00a801f00ce1a44602806f0efa153c4a9800901a61c24021858100ba1eec210406f800a1a8c18686a5180a1a4418f82a913861df42a783b902a60074076837880cf0024010801f0dba1a1c344804d1b2201560be86208087002401086010ec63b7415689411212339c1ad401f800a002401086dd056a191400786a500763ff4662804b1469003e36e82e0801300143ac8009063e007c0078015064a43ca007c0130042007c004831f001e005402a40098012257c00a80430922019a021c02100ae007c4af820500860d648a289c2808700244df401f804e010c00f403d864a055a00fc03d003e1a4400480150efa00fe5278557007d00f600f8009007a00143ac86ae807b009c00a80090052001400f80210d220aa47e9877d0a9e1dfc17183b904060a1419f84330fc5007e0028009007a0054527801f007e155c3ac8156807f267c01f8958803f005400f80090053293c034401f800a1d640108009007a00542068a4f07d201440ab909d00ae053c01482ef003e16c44df89c305de038c3b1806f0d7a1fa471082c7083d01be4cc85b5123501ae8168156807b) (ReplayFast.packedGroup 5 0x6c002909d02ae038c2b4807903d226f45048fbf137d0016004808d000a1a443be854f015a40da005c00900d22aaa001c00b002a26540018973138601443bf82f7112201944de4017802a01aa007c0510efe224417b804e80171c2400086010ec619ac00a840d0016003c000801500121b741e2800300420154126802f0efa162401d8028801f000400a840d0cd6000c24a800f0046250a007c001092612540048043007d000e1a78015081a000c00d899480070054001800f00720004028877f02ae038c2a78891069e002416180170aea26542b4807903d207b401589171882261200bc015000601aa007c001081a01443bf815701c622440048063069e0b0c322805d17ba00b400d856900f2077c18880c70192108c30c838b0c360f7c550807e8007000400a840d0e12180400487630cd61b741e2800300aa002e01185cf133d000e3358015069e005c005400180020c7c004800300020c7c3358018801b001c001c041002a00f2000c003000200340018051010d0036001904300a2003c3b18015081a00944b9877d0efe0bdc0718891001a267c49089cb13a20eac2b4900314a213c2006c025001e005401a800d129100d6001806a804b003c0018015069e01c400482c3133e057c4cb40038cd6000c00cc0150061000e001800f0a12224400a89950032062c4b9804d0b62270c284800f221e224401289c71232211c01a85b48033000c00a850900320024046806f0a9e02b2012ccdd122e26fc8578241006e0092026c9730ec626bc32e810f0cb62a7c0538ec90aaa271a001c66b002a00c4001404980462652001c00905ce0124001804d04a5012602489c2809b019c7924049802a00ec4a440178ec631640118885002e267a007c015001e012418f86fd02ad012600a800f063e19ac018c031081a008e262855700120b0c00d878109ae0be417b80230efa113c02481c7106a1fe479d838900f9003e02d8051001e00543bf889102ae26542b4804d1385016e00a840d00ea2654037855700b62522037c995221e130c448800905861df43c089c3095601bc0f88a8906ce00444df86c91465016e004805b0a9e15844d78ef5015901d600780150cd600243848995010a010c01080750052254a042c40d112225cc26485571c7e021417b84d70efa113c26a4075802a0024021803b1385003e00a8009069e2f74007807180a20024161877f1122055c2b5856900e9003e004808d002a10345ee834f00360064056801f04a6003c0d780708037155c00d877c80eb01e40f189bb138626f4828925e80db01b412e837d0232301403a408d8652074403f401b898a155c00482c30f02))) (q (q (ReplayFast.packedGroup 4 0x154033804a801f1eec046806300ba01b2000c00900020c7c00a800f00a2010402c400f802a1034000831f0cd60122001c02b0656167a000c015001e055c37e8001002a003c0ab8003213a0b8c4a480090016153c81685430036006400f817b0111006656383b30a4e00642ef906508a611f420584030871006e625801f0a4900661d99278801f0054206866b0092003c00080150006006400d82bf00421dfc3be82e30a9e002401280090a4a10a4293808b1bce10b403986b68043003c00c8003002a006c15f800100121a440418de7018e00843c082e3069615ec27b81cb0b4201ec22380f50421006e004800100361dfc3be82e30a9e00a40118159049202b2011c0090af60634011814502ed00a62d0833900ee2f32011c0090af606342d2825f0866120424588b308c6109a00dc00900021a440418de7018e0cec16d82e300421e0200cc001002a002c002400f8002005400d801900ae26544a9800f127d006e00a866b00620024000801b002a015c011877f0efa0b8c2a785a1004b15ec1289037015a074462585030d1d008e004800100360064001801500ae1a440418de7018e00843c082e3069615ec0e585a1088e094c2168435006615fa010c54f015a40b200dc06102da477200cc00300020054206889100120b0c1a78bdd1c5e) (ReplayFast.packedGroup 3 0x36006831e801f001c300876301b2251a002c005000f009c0008137002a2654007831f000e155c0ab400f8966003c0008015132a137c09b89c3149e004c00b80510efe148c4de897305ee04f200bca4f001219ac00c855719fa38fc78b801f089e07c426a40138966293c0008015132a137c81681570f021df433581f1008e443c26a400f8002077450b81370012003c029801c801f000450b813704ba002403181dd0c46003c00b87bb1786020435c83171466270a007c34f000200544ca8a17026e0024161800f205a31645a487810efa113c0094021808a25b2000c0270001007e262851307d5006e18e80928033)) (q (ReplayFast.packedGroup 2 0x26f2003c0070002188c004854300bd000e0098001002a2654003800500a2042c0a7803900122c340ab8557000626ba002c0130002270c09c814f002a10344ca8005002e0084816903307c500160098001002a2654206814f138604e41a7800b002e003c0024013804e004a008c01b0021004e00380571291) (ReplayFast.packedGroup 1 0x13817f004e004c0008009029e003400980010216053c4e1800500a20054206899500062c343bf8157135e153c07185570922001c49f82f70022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444671 : (runProg 6 (evenMask 217) (s2444671,get4 s2444671 0) p2444671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h11 h12 h43 h50 h58 h61 h62 h64 h122 h125 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2444671 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3488,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u70 Z1100 70),Z1833,Z2594⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3915,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u122 Z1308 122),(R u71 Z1993 71),Z2729⟩,⟨⟨(R u71 Z726 71),Z4010,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1508,(R u43 Z2229 43),Z2855⟩,⟨⟨Z949,Z4104,Z949,Z949⟩,Z1638,Z2382,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3610,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1144 71),(R Z1875 u5 5),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z473 u76 76),Z3933,(R Z473 u76 76),(R Z473 u76 76)⟩,(R u12 Z1392 12),Z2028,Z2780⟩,⟨⟨(R Z791 u76 76),Z4047,(R Z791 u76 76),(R Z791 u76 76)⟩,(R (R Z1555 u15 15) u27 27),Z2266,Z2889⟩,⟨⟨Z986,Z4132,Z986,Z986⟩,Z1693,Z2418,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3746,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1181,(R u6 Z1912 6),Z2678⟩,⟨⟨Z616,Z3968,Z616,Z616⟩,(R Z1427 u76 76),Z2063,Z2811⟩,⟨⟨(R Z868 u50 50),(R Z4065 u27 27),(R Z868 u50 50),(R Z868 u50 50)⟩,Z1576,Z2311,Z2909⟩,⟨⟨(R Z1027 u5 5),(R Z4150 u50 50),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1741,Z2464,(R Z3313 u126 126)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3896,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1212,(R u70 Z1949 70),Z2695⟩,⟨⟨(R u6 Z651 6),Z3992,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1480 u89 89) u125 125),(R u122 Z2155 122),Z2835⟩,⟨⟨Z905,Z4084,Z905,Z905⟩,Z1618,(R u62 Z2341 62),(R u57 Z3001 57)⟩,⟨(R u6 Z1063 6),(R Z1794 u107 107),Z2485,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1110,Z1841,(R Z2616 u179 179)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3921,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2000 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z739,(R Z4033 u27 27),Z739,Z739⟩,Z1513,(R u43 (R u12 Z2233 12) 43),Z2859⟩,⟨⟨Z960,Z4108,Z960,Z960⟩,(R u1 Z1647 1),(R u43 Z2387 43),Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3633,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1152 71),Z1883,Z2654⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z3941,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,Z1402,Z2038,Z2786⟩,⟨⟨(R u1 Z800 1),Z4051,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1562,(R (R Z2274 u76 76) u107 107),Z2895⟩,⟨⟨Z994,Z4136,Z994,Z994⟩,(R Z1716 u50 50),(R Z2430 u107 107),Z3295⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3756,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1189,(R u6 Z1920 6),Z2682⟩,⟨⟨Z625,Z3978,Z625,Z625⟩,Z1433,(R u57 (R u43 Z2076 43) 57),Z2815⟩,⟨⟨Z878,(R (R Z4070 u27 27) u50 50),Z878,Z878⟩,Z1584,(R Z2326 u125 125),(R u57 Z2926 57)⟩,⟨⟨Z1037,Z4155,Z1037,Z1037⟩,Z1745,Z2469,Z3318⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3901,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1225 57),Z1958,Z2699⟩,⟨⟨(R u70 Z667 70),Z3998,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1486,Z2161,Z2839⟩,⟨⟨Z925,Z4089,Z925,Z925⟩,Z1622,(R u62 Z2346 62),(R u57 (R u43 Z3013 43) 57)⟩,⟨(R u6 Z1071 6),Z1799,(R u57 Z2502 57),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3519,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1122 7),Z1848,Z2626⟩,⟨⟨(R u12 Z433 12),(R Z3925 u50 50),(R u12 Z433 12),(R u12 Z433 12)⟩,(R (R (R Z1374 u75 75) u89 89) u123 123),Z2005,Z2753⟩,⟨⟨(R Z763 u15 15),Z4037,(R Z763 u15 15),(R Z763 u15 15)⟩,(R Z1530 u126 126),(R u12 Z2238 12),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R Z977 u148 148),Z4114,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u1 Z1656 1),(R u43 Z2394 43),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1158,Z1890,Z2664⟩,⟨⟨Z580,(R Z3950 u27 27),Z580,Z580⟩,Z1408,Z2048,(R Z2801 u126 126)⟩,⟨⟨(R u1 Z811 1),(R Z4056 u50 50),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1566,Z2283,Z2899⟩,⟨⟨Z1000,Z4141,Z1000,Z1000⟩,Z1722,Z2435,Z3299⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3816,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1194,(R u6 Z1925 6),Z2686⟩,⟨⟨(R u6 Z635 6),Z3984,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1453 u61 61) u157 157),Z2122,Z2820⟩,⟨⟨Z892,(R Z4074 u27 27),Z892,Z892⟩,Z1589,Z2330,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z1045,Z4161,Z1045,Z1045⟩,(R u43 Z1754 43),Z2475,Z3323⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3907,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1275,(R u7 Z1968 7),Z2704⟩,⟨⟨(R u70 Z674 70),(R Z4002 u50 50),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u62 Z1491 62),(R u43 (R u11 Z2188 11) 43),Z2844⟩,⟨⟨Z931,Z4094,Z931,Z931⟩,Z1626,Z2357,(R u122 Z3092 122)⟩,⟨(R u6 Z1077 6),(R Z1823 u164 164),(R u122 Z2578 122),Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3550,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1129 7),Z1852,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z453,Z3929,Z453,Z453⟩,Z1388,Z2019,(R u62 Z2762 62)⟩,⟨⟨Z781,Z4042,Z781,Z781⟩,Z1536,(R u12 Z2242 12),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z981,Z4118,Z981,Z981⟩,(R u65 Z1670 65),Z2410,Z3247⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3690,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1172,(R Z1901 u69 69),Z2674⟩,⟨⟨Z609,Z3958,Z609,Z609⟩,Z1419,Z2059,Z2806⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4060,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1571,(R (R Z2301 u61 61) u173 173),Z2903⟩,⟨⟨Z1004,Z4146,Z1004,Z1004⟩,Z1730,(R (R Z2458 u64 64) u176 176),Z3309⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3825,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1202,(R u70 Z1941 70),Z2691⟩,⟨⟨(R u6 Z644 6),Z3988,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2140 u58 58) u170 170),Z2829⟩,⟨⟨Z897,Z4079,Z897,Z897⟩,(R (R Z1610 u64 64) u160 160),Z2336,(R u122 (R u121 Z2981 121) 122)⟩,⟨(R Z1054 u69 69),Z1773,Z2479,Z3353⟩⟩,⟨⟨⟨Z315,Z3911,Z315,Z315⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1977 7),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z682,Z4006,Z682,Z682⟩,(R u62 Z1497 62),(R u43 Z2225 43),Z2849⟩,⟨⟨Z939,Z4098,Z939,Z939⟩,Z1634,Z2366,(R Z3103 u123 123)⟩,⟨(R u70 Z1093 70),Z1828,Z2583,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3491,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1102 70),Z1834,Z2606⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3916,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u122 Z1313 122),(R u71 Z1994 71),Z2736⟩,⟨⟨(R u71 Z727 71),Z4013,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1509,(R u43 (R u12 Z2230 12) 43),Z2856⟩,⟨⟨Z951,Z4105,Z951,Z951⟩,Z1639,(R u43 Z2383 43),(R (R (R u62 (R Z3182 u61 61) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3611,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1146 71),(R Z1876 u5 5),Z2647⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3934,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,Z1393,Z2033,Z2782⟩,⟨⟨Z792,(R Z4048 u27 27),Z792,Z792⟩,(R (R Z1559 u15 15) u27 27),(R (R Z2271 u76 76) u107 107),Z2890⟩,⟨⟨Z987,(R Z4133 u50 50),Z987,Z987⟩,Z1695,Z2422,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3749,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1184,(R u6 Z1914 6),Z2679⟩,⟨⟨Z618,Z3970,Z618,Z618⟩,Z1428,(R u57 (R u43 Z2067 43) 57),Z2812⟩,⟨⟨(R Z870 u50 50),(R Z4066 u27 27),(R Z870 u50 50),(R Z870 u50 50)⟩,Z1578,Z2317,Z2910⟩,⟨⟨Z1032,(R Z4152 u50 50),Z1032,Z1032⟩,Z1742,Z2465,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3898,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,Z1213,(R u70 Z1950 70),Z2696⟩,⟨⟨(R u6 Z653 6),Z3993,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1481,(R u122 Z2157 122),Z2836⟩,⟨⟨Z911,Z4085,Z911,Z911⟩,Z1619,Z2342,(R u57 (R u43 Z3002 43) 57)⟩,⟨(R u6 Z1065 6),(R Z1796 u107 107),Z2486,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1116 7),Z1842,(R Z2618 u179 179)⟩,⟨⟨(R u65 Z399 65),Z3922,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R (R Z1371 u75 75) u89 89) u123 123),(R u71 Z2002 71),(R Z2750 u125 125)⟩,⟨⟨(R u12 Z751 12),Z4034,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1518,Z2235,Z2862⟩,⟨⟨(R Z973 u148 148),Z4109,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u1 Z1649 1),(R u43 Z2388 43),Z3231⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3635,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1153 71),Z1884,Z2655⟩,⟨⟨(R u12 (R u11 Z535 11) 12),Z3942,(R u12 (R u11 Z535 11) 12),(R u12 (R u11 Z535 11) 12)⟩,Z1403,Z2042,Z2791⟩,⟨⟨(R u1 Z802 1),Z4052,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1563,Z2276,Z2896⟩,⟨⟨Z995,Z4137,Z995,Z995⟩,(R Z1718 u50 50),(R Z2431 u107 107),Z3296⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3757,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1190,(R u6 Z1921 6),Z2683⟩,⟨⟨(R Z627 u69 69),Z3981,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1434,(R u57 (R u43 Z2078 43) 57),Z2817⟩,⟨⟨Z882,(R Z4071 u27 27),Z882,Z882⟩,Z1585,(R (R Z2327 u105 105) u125 125),(R u57 Z2927 57)⟩,⟨⟨Z1039,Z4157,Z1039,Z1039⟩,Z1746,Z2470,Z3319⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3902,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1234 57),(R u7 Z1962 7),Z2700⟩,⟨⟨(R u70 Z668 70),Z3999,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1487,(R u122 Z2163 122),Z2840⟩,⟨⟨Z926,Z4090,Z926,Z926⟩,Z1623,(R u62 Z2348 62),Z3052⟩,⟨(R u6 Z1073 6),Z1800,(R u57 Z2503 57),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3521,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1124 7),Z1849,Z2627⟩,⟨⟨(R u12 Z434 12),(R Z3926 u50 50),(R u12 Z434 12),(R u12 Z434 12)⟩,Z1375,Z2011,(R u62 Z2755 62)⟩,⟨⟨Z768,Z4039,Z768,Z768⟩,(R Z1532 u126 126),(R u12 Z2239 12),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z978,Z4115,Z978,Z978⟩,(R u1 Z1658 1),Z2396,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨Z141,Z3663,Z141,Z141⟩,Z1163,Z1892,Z2665⟩,⟨⟨Z590,Z3952,Z590,Z590⟩,Z1410,Z2049,(R Z2803 u126 126)⟩,⟨⟨(R u65 Z821 65),Z4057,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1567,(R (R Z2297 u61 61) u173 173),Z2900⟩,⟨⟨Z1001,Z4142,Z1001,Z1001⟩,Z1724,Z2439,Z3300⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3817,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1196,(R u70 Z1935 70),Z2688⟩,⟨⟨(R u6 Z638 6),(R Z3985 u27 27),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1457,Z2124,Z2821⟩,⟨⟨Z894,(R Z4076 u27 27),Z894,Z894⟩,Z1590,(R u62 Z2332 62),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z1048,Z4162,Z1048,Z1048⟩,(R u43 Z1760 43),Z2476,Z3327⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3908,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1277,(R u7 Z1973 7),Z2706⟩,⟨⟨(R u70 Z676 70),Z4003,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1492,(R (R u43 Z2191 43) u171 171),Z2845⟩,⟨⟨Z933,(R Z4095 u50 50),Z933,Z933⟩,Z1627,Z2359,(R u122 Z3093 122)⟩,⟨(R u70 Z1086 70),(R Z1824 u164 164),Z2579,Z3390⟩⟩⟩,⟨⟨⟨⟨Z35,Z3602,Z35,Z35⟩,(R u7 Z1130 7),Z1860,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z454,Z3930,Z454,Z454⟩,(R u12 Z1389 12),Z2022,(R u62 Z2767 62)⟩,⟨⟨(R Z786 u76 76),Z4043,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1538,(R u12 Z2243 12),Z2886⟩,⟨⟨Z982,Z4119,Z982,Z982⟩,(R u65 Z1673 65),Z2411,Z3257⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3696,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1174,(R Z1902 u69 69),Z2675⟩,⟨⟨Z610,Z3962,Z610,Z610⟩,(R Z1422 u76 76),Z2060,Z2807⟩,⟨⟨Z845,Z4062,Z845,Z845⟩,Z1572,(R (R Z2302 u61 61) u173 173),Z2906⟩,⟨⟨Z1019,(R Z4147 u50 50),Z1019,Z1019⟩,Z1731,(R (R Z2460 u64 64) u176 176),Z3310⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3854,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1204,(R u70 Z1944 70),Z2692⟩,⟨⟨(R u6 Z647 6),Z3989,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2141 u58 58) u170 170),Z2830⟩,⟨⟨Z898,Z4081,Z898,Z898⟩,(R (R Z1612 u64 64) u160 160),(R u62 Z2337 62),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R Z1055 u69 69),Z1775,Z2482,Z3359⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3912,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1978 7),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u71 Z714 71),Z4007,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u62 Z1499 62),(R u43 Z2226 43),Z2850⟩,⟨⟨Z942,Z4099,Z942,Z942⟩,Z1635,Z2368,(R u62 Z3178 62)⟩,⟨(R u70 Z1095 70),Z1830,(R u122 Z2584 122),Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3495,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,(R u70 Z1103 70),Z1837,Z2613⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3917,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1316 u89 89),(R u71 Z1997 71),Z2742⟩,⟨⟨(R u71 Z732 71),Z4014,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1510,(R u43 Z2231 43),Z2857⟩,⟨⟨Z957,(R Z4106 u50 50),Z957,Z957⟩,Z1640,Z2384,(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3613,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1148 71),Z1880,Z2652⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z3937,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,(R u12 Z1394 12),Z2034,Z2783⟩,⟨⟨(R u1 Z795 1),Z4049,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1560 u15 15) u27 27),(R (R Z2272 u76 76) u107 107),Z2891⟩,⟨⟨Z992,Z4134,Z992,Z992⟩,Z1698,Z2424,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3750,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1186,(R u6 Z1915 6),Z2680⟩,⟨⟨Z619,Z3972,Z619,Z619⟩,Z1429,(R u57 Z2070 57),Z2813⟩,⟨⟨Z872,(R Z4068 u27 27),Z872,Z872⟩,Z1579,(R (R Z2323 u105 105) u125 125),Z2911⟩,⟨⟨Z1034,Z4153,Z1034,Z1034⟩,Z1743,Z2467,(R Z3316 u126 126)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3899,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1214,(R u70 Z1951 70),Z2697⟩,⟨⟨(R u70 Z661 70),Z3994,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1482,(R u122 Z2159 122),Z2837⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4086,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1620,(R u62 Z2343 62),(R u57 Z3010 57)⟩,⟨(R u6 Z1067 6),(R Z1797 u107 107),Z2487,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1118 7),Z1846,(R Z2619 u179 179)⟩,⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),Z3923,(R (R (R Z417 u75 75) u89 89) u105 105),(R (R (R Z417 u75 75) u89 89) u105 105)⟩,(R (R (R Z1372 u75 75) u89 89) u123 123),(R u71 Z2003 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z755,Z4035,Z755,Z755⟩,Z1519,(R u12 Z2236 12),Z2863⟩,⟨⟨(R Z975 u148 148),Z4110,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u1 Z1650 1),Z2390,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3641,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1155 71),Z1886,Z2656⟩,⟨⟨(R u12 Z538 12),Z3946,(R u12 Z538 12),(R u12 Z538 12)⟩,Z1405,Z2043,Z2792⟩,⟨⟨(R u1 Z804 1),Z4054,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1564,Z2278,Z2897⟩,⟨⟨Z998,Z4139,Z998,Z998⟩,Z1720,(R Z2433 u107 107),Z3297⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3810,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1191,(R u6 Z1923 6),Z2684⟩,⟨⟨(R Z628 u69 69),Z3982,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2081 57),Z2818⟩,⟨⟨Z884,(R Z4072 u27 27),Z884,Z884⟩,Z1586,(R (R Z2328 u105 105) u125 125),(R u57 Z2928 57)⟩,⟨⟨Z1041,Z4158,Z1041,Z1041⟩,(R u43 Z1748 43),Z2471,Z3320⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3905,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1269,(R u7 Z1965 7),Z2701⟩,⟨⟨(R u70 Z670 70),Z4000,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u62 Z1488 62),(R Z2165 u105 105),Z2841⟩,⟨⟨Z928,Z4091,Z928,Z928⟩,Z1624,Z2351,(R u122 Z3089 122)⟩,⟨(R u6 Z1074 6),Z1801,(R u57 Z2505 57),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3524,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1126 7),Z1850,Z2630⟩,⟨⟨(R u12 Z437 12),Z3927,(R u12 Z437 12),(R u12 Z437 12)⟩,Z1386,Z2016,Z2756⟩,⟨⟨Z769,Z4040,Z769,Z769⟩,(R Z1533 u126 126),Z2240,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z979,(R Z4116 u50 50),Z979,Z979⟩,(R u1 Z1659 1),(R u43 Z2399 43),Z3245⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3670,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1168,Z1895,Z2666⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3954,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,Z1412,Z2051,(R Z2804 u126 126)⟩,⟨⟨(R u65 Z824 65),Z4058,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1569,(R (R Z2299 u61 61) u173 173),Z2901⟩,⟨⟨Z1002,Z4143,Z1002,Z1002⟩,Z1725,Z2450,Z3307⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3823,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1198,(R u70 Z1938 70),Z2689⟩,⟨⟨(R u6 Z641 6),(R Z3986 u27 27),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1462,Z2135,Z2823⟩,⟨⟨Z895,Z4077,Z895,Z895⟩,Z1601,Z2334,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R Z1051 u69 69),Z4164,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u43 Z1763 43),Z2477,Z3328⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3909 u27 27),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1286,(R u7 Z1974 7),Z2707⟩,⟨⟨(R u70 Z677 70),Z4004,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u62 Z1494 62),Z2223,Z2846⟩,⟨⟨Z935,Z4096,Z935,Z935⟩,Z1628,Z2360,(R u122 Z3094 122)⟩,⟨(R u70 Z1089 70),(R Z1825 u164 164),(R u122 Z2581 122),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3606,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1139 71),Z1869,(R Z2643 u113 113)⟩,⟨⟨(R Z468 u76 76),Z3931,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1390,Z2023,(R u62 Z2768 62)⟩,⟨⟨(R Z787 u76 76),Z4044,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1543,Z2260,Z2887⟩,⟨⟨Z983,Z4120,Z983,Z983⟩,(R u65 Z1679 65),Z2412,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3742,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1176,(R Z1904 u69 69),Z2676⟩,⟨⟨Z612,Z3964,Z612,Z612⟩,(R Z1425 u76 76),Z2061,Z2808⟩,⟨⟨Z847,(R Z4063 u27 27),Z847,Z847⟩,Z1573,Z2304,Z2907⟩,⟨⟨Z1022,(R Z4148 u50 50),Z1022,Z1022⟩,Z1733,(R (R Z2461 u64 64) u176 176),(R Z3311 u126 126)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3866,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1207,(R u70 Z1946 70),Z2693⟩,⟨⟨(R u6 Z648 6),Z3990,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1478 u125 125),(R (R Z2142 u58 58) u170 170),Z2833⟩,⟨⟨Z899,Z4082,Z899,Z899⟩,(R (R Z1613 u64 64) u160 160),(R u62 Z2339 62),(R (R u122 Z2998 122) u126 126)⟩,⟨(R Z1056 u69 69),Z1778,Z2483,Z3372⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3913,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z1988 71),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u71 Z720 71),Z4008,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u62 Z1500 62),(R u43 (R u12 Z2227 12) 43),Z2853⟩,⟨⟨Z945,Z4101,Z945,Z945⟩,Z1636,(R Z2380 u126 126),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u70 Z1097 70),Z1831,(R u122 Z2587 122),Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1105,Z1839,(R Z2615 u179 179)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3918,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1353,(R u71 Z1999 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z735 u75 75),Z4032,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1512,(R u43 (R u12 Z2232 12) 43),Z2858⟩,⟨⟨Z958,Z4107,Z958,Z958⟩,(R u1 Z1644 1),Z2385,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3632,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1150 71),Z1881,Z2653⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3938,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,(R u12 Z1395 12),Z2035,Z2785⟩,⟨⟨(R u1 Z798 1),Z4050,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1561,(R (R Z2273 u76 76) u107 107),Z2894⟩,⟨⟨Z993,Z4135,Z993,Z993⟩,Z1704,(R Z2429 u107 107),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3752,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1187,(R u6 Z1918 6),Z2681⟩,⟨⟨Z622,Z3974,Z622,Z622⟩,Z1430,(R u57 Z2072 57),Z2814⟩,⟨⟨Z873,(R Z4069 u27 27),Z873,Z873⟩,Z1581,(R (R Z2325 u105 105) u125 125),(R u57 Z2922 57)⟩,⟨⟨Z1035,Z4154,Z1035,Z1035⟩,Z1744,Z2468,Z3317⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3900,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1223 57),Z1952,Z2698⟩,⟨⟨(R u70 Z664 70),Z3997,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u62 Z1485 62),(R u122 Z2160 122),Z2838⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4087,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1621,(R u62 Z2345 62),(R u57 (R u43 Z3011 43) 57)⟩,⟨(R u6 Z1069 6),(R Z1798 u107 107),(R u57 Z2499 57),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1120 7),Z1847,(R Z2620 u179 179)⟩,⟨⟨Z421,Z3924,Z421,Z421⟩,(R (R Z1373 u75 75) u123 123),(R u71 Z2004 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u12 Z758 12),Z4036,(R u12 Z758 12),(R u12 Z758 12)⟩,(R Z1529 u126 126),Z2237,Z2872⟩,⟨⟨(R Z976 u148 148),Z4112,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u1 Z1653 1),(R u43 Z2393 43),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3642,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1156 71),Z1889,Z2657⟩,⟨⟨(R (R u12 Z553 12) u140 140),Z3948,(R (R u12 Z553 12) u140 140),(R (R u12 Z553 12) u140 140)⟩,Z1406,Z2045,(R Z2800 u126 126)⟩,⟨⟨(R u1 Z806 1),Z4055,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1565,Z2280,Z2898⟩,⟨⟨Z999,(R Z4140 u50 50),Z999,Z999⟩,Z1721,(R Z2434 u107 107),Z3298⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3811,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1193,(R u6 Z1924 6),Z2685⟩,⟨⟨Z633,Z3983,Z633,Z633⟩,(R (R Z1451 u61 61) u157 157),Z2117,Z2819⟩,⟨⟨Z886,(R Z4073 u27 27),Z886,Z886⟩,Z1587,Z2329,(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z1043,Z4159,Z1043,Z1043⟩,(R u43 Z1751 43),Z2474,Z3321⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3906,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1274,(R u7 Z1967 7),Z2703⟩,⟨⟨(R u70 Z673 70),(R Z4001 u50 50),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u62 Z1490 62),(R u43 Z2181 43),Z2843⟩,⟨⟨Z929,Z4093,Z929,Z929⟩,Z1625,Z2356,(R u122 Z3091 122)⟩,⟨(R u6 Z1076 6),(R Z1820 u164 164),(R u57 Z2506 57),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3546,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1127 7),Z1851,Z2639⟩,⟨⟨Z440,Z3928,Z440,Z440⟩,(R u12 Z1387 12),Z2017,(R u62 Z2761 62)⟩,⟨⟨Z775,(R Z4041 u50 50),Z775,Z775⟩,Z1534,(R u12 Z2241 12),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z980,Z4117,Z980,Z980⟩,(R Z1661 u161 161),(R Z2406 u15 15),Z3246⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3689,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1170,(R Z1900 u69 69),Z2667⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3956,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,Z1414,Z2054,(R Z2805 u126 126)⟩,⟨⟨(R u65 Z830 65),Z4059,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1570,(R (R Z2300 u61 61) u173 173),Z2902⟩,⟨⟨Z1003,Z4144,Z1003,Z1003⟩,Z1727,(R (R Z2456 u64 64) u176 176),Z3308⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3824,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1200,(R u70 Z1940 70),Z2690⟩,⟨⟨(R u6 Z642 6),Z3987,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1468,(R (R Z2138 u58 58) u170 170),Z2824⟩,⟨⟨Z896,Z4078,Z896,Z896⟩,(R (R Z1609 u64 64) u160 160),(R u62 Z2335 62),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R Z1053 u69 69),Z4166,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1769 u3 3),Z2478,Z3352⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3910 u27 27),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1976 7),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u70 Z679 70),Z4005,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u62 Z1496 62),(R u43 Z2224 43),Z2847⟩,⟨⟨Z937,Z4097,Z937,Z937⟩,Z1632,Z2362,Z3096⟩,⟨(R u70 Z1091 70),Z1826,(R u122 Z2582 122),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3608,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1142 71),(R Z1874 u5 5),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z469 u76 76),Z3932,(R Z469 u76 76),(R Z469 u76 76)⟩,(R u12 Z1391 12),Z2025,(R Z2776 u50 50)⟩,⟨⟨(R Z790 u76 76),Z4045,(R Z790 u76 76),(R Z790 u76 76)⟩,Z1549,Z2261,Z2888⟩,⟨⟨Z984,Z4122,Z984,Z984⟩,(R (R Z1687 u105 105) u113 113),Z2416,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3743,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1178,Z1905,Z2677⟩,⟨⟨Z613,(R Z3966 u50 50),Z613,Z613⟩,(R Z1426 u76 76),Z2062,Z2809⟩,⟨⟨Z856,(R Z4064 u27 27),Z856,Z856⟩,Z1575,Z2306,Z2908⟩,⟨⟨(R Z1025 u5 5),(R Z4149 u50 50),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1736,Z2463,(R Z3312 u126 126)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3868,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1210,(R u70 Z1947 70),Z2694⟩,⟨⟨(R u6 Z650 6),Z3991,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2143 u58 58) u170 170),Z2834⟩,⟨⟨Z902,(R Z4083 u50 50),Z902,Z902⟩,Z1617,Z2340,(R u57 Z3000 57)⟩,⟨Z1057,Z1784,Z2484,Z3373⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3914,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z1991 71),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u71 Z721 71),Z4009,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1502,(R u43 Z2228 43),Z2854⟩,⟨⟨Z947,Z4102,Z947,Z947⟩,Z1637,(R Z2381 u126 126),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u70 Z1099 70),Z1832,(R Z2590 u113 113),Z3475⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444671 ok2444671)
