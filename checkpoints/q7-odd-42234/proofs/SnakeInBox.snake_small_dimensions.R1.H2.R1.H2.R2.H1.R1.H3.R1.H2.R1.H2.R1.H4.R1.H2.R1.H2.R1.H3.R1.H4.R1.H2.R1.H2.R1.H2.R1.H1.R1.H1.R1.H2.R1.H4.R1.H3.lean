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
private def s1846902 : Store4 := (node (node (node (node (node (lf 141841429446660) (lf 66524816023593) (lf 6510338127) (lf 12885426181)) (node (lf 46732801187861) (lf 292766964886405152) (lf 66528037642313) (lf 14631108648)) (node (lf 95119098552483) (lf 8560262142083443753096) (lf 131407411994831) (lf 2080986)) (node (lf 15906250925) (lf 8855446076609772716176) (lf 141304358969537) (lf 15906250925))) (node (node (lf 1122437) (lf 105015911211163) (lf 53332690051105) (lf 16107044869)) (node (lf 837756402579759250) (lf 1613893) (lf 128108474212521) (lf 12886392896)) (node (lf 100617059377319) (lf 7315497029) (lf 508967238281003056) (lf 16644915320)) (node (lf 11745452199) (lf 5973385289) (lf 3178765) (lf 11745452199))) (node (node (lf 1417349) (lf 106115557187741) (lf 59380608049188) (lf 15301927012)) (node (lf 8117414157133615939732) (lf 8412634141899923931268) (lf 130857655943338) (lf 15436562534)) (node (lf 3837174995301750308872) (lf 6375989319) (lf 2040037) (lf 3837174995301750308872)) (node (lf 97318524526761) (lf 123709622493385) (lf 3277117) (lf 97318524526761))) (node (node (lf 927837191354318982) (lf 140200686117047) (lf 130857454854310) (lf 1785873)) (node (lf 1335331) (lf 1646665) (lf 1067481769849749676) (lf 131954818023496)) (node (lf 102816082649251) (lf 62128917192783) (lf 892989) (lf 102816082649251)) (node (lf 30789882642452) (lf 53332555767885) (lf 3252619) (lf 30789882642452)))) (node (node (node (lf 1204359) (lf 101717107974313) (lf 123710025195679) (lf 14227767301)) (node (lf 954848892909928580) (lf 141300197744817) (lf 136904835916005) (lf 12483723316)) (node (lf 6641602578041397330052) (lf 120410282221763) (lf 140203773452495) (lf 136354475212896)) (node (lf 8707709976289488486564) (lf 50583441154068) (lf 141303956250849) (lf 8707709976289488486564))) (node (node (lf 1122439) (lf 103366643761306) (lf 436900846807679008) (lf 2080773)) (node (lf 6241394717) (lf 55531042021443) (lf 136904835670185) (lf 15302312036)) (node (lf 127005338427555) (lf 14832738507) (lf 141303419363561) (lf 17047683192)) (node (lf 16040452263) (lf 8120967257) (lf 3326221) (lf 16040452263))) (node (node (lf 1679533) (lf 106115557138589) (lf 130307766132933) (lf 16644104312)) (node (lf 12819095707) (lf 1630279) (lf 7584194637) (lf 2080954)) (node (lf 128105521160359) (lf 14027448519) (lf 1876149) (lf 128105521160359)) (node (lf 132504104607919) (lf 136354476007636) (lf 3227973) (lf 132504104607919))) (node (node (lf 401425) (lf 105015911309471) (lf 1908841) (lf 15302008932)) (node (lf 11476983971) (lf 3837319128084159954952) (lf 62129856897071) (lf 123159530176596)) (node (lf 837765199746654370) (lf 101553901283135817486237712) (lf 141304358887647) (lf 837765199746654370)) (node (lf 12752191671) (lf 6510321693) (lf 1106053) (lf 12752191671)))) (node (node (node (lf 1597587) (lf 136901614297257) (lf 140202699612319) (lf 15033171973)) (node (lf 270345) (lf 9445602264933595480224) (lf 132506789404873) (lf 14631206964)) (node (lf 8412526040113757855876) (lf 129207314768067) (lf 8855513644349823500462) (lf 131956697071716)) (node (lf 7449485359) (lf 14564368533) (lf 1157564758855778496) (lf 7449485359))) (node (node (lf 9740205152083120300036) (lf 35738221977629) (lf 9445746397716005191888) (lf 12080701492)) (node (lf 10805813403) (lf 97926090784102505085681668) (lf 9150666052578913616040) (lf 16644489336)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 141303419314385) (lf 8486285992611741450374)) (node (lf 35737416622121) (lf 53332287332425) (lf 3260687) (lf 35737416622121))) (node (node (lf 1433745) (lf 851282596235411612) (lf 1892455) (lf 1491089)) (node (lf 1318945) (lf 113812943986883) (lf 13429734148748914294828) (lf 126456722931776)) (node (lf 8560118005452542083208) (lf 14966972619) (lf 17249018089) (lf 8560118005452542083208)) (node (lf 7084346957107568115856) (lf 121510733373595) (lf 3211601) (lf 7084346957107568115856))) (node (node (lf 1450129) (lf 140200551833775) (lf 57731273498665) (lf 16107315312)) (node (lf 55528088969251) (lf 128107668906181) (lf 132507192090831) (lf 136353669906516)) (node (lf 7315267629) (lf 132506252353743) (lf 140754603065566) (lf 7315267629)) (node (lf 1515577) (lf 123709890978005) (lf 11274616837) (lf 1515577)))) (node (node (node (lf 73733) (lf 1116998273120780456) (lf 1144037465621381278) (lf 15435874309)) (node (lf 120409073885339) (lf 13356277955) (lf 128108608430249) (lf 15704948788)) (node (lf 1324083581899038754) (lf 5436448837) (lf 1974385) (lf 131956831289446)) (node (lf 11879702699) (lf 990910679573102740) (lf 3195139) (lf 11879702699))) (node (node (lf 1286289) (lf 4094074909) (lf 9445746397715736690848) (lf 13422878792)) (node (lf 14832378013) (lf 117111747289283) (lf 130857723322570) (lf 14228602964)) (node (lf 2066251531580122365960) (lf 8707854109071898132676) (lf 8892402629997261095088) (lf 2066251531580122365960)) (node (lf 62126769446957) (lf 8120901717) (lf 3227943) (lf 62126769446957))) (node (node (lf 1695879) (lf 106115691405495) (lf 131407277777095) (lf 12886089792)) (node (lf 864779649745649808) (lf 927851487757353094) (lf 130307900350669) (lf 14631370824)) (node (lf 129204361732267) (lf 16040845519) (lf 16711884985) (lf 129204361732267)) (node (lf 33538930286629) (lf 999920078253801626) (lf 3318163) (lf 33538930286629))) (node (node (lf 1220629) (lf 1581121) (lf 62129454227529) (lf 98967321215016)) (node (lf 55528357437477) (lf 7969930299079227113608) (lf 132507192058031) (lf 15436824678)) (node (lf 11611234469) (lf 8265082710607389065360) (lf 1153061708313116862) (lf 11611234469)) (node (lf 3825639465) (lf 121510733455517) (lf 1490949) (lf 3825639465))))) (node (node (node (node (lf 1204357) (lf 8120705081) (lf 192420978090062) (lf 12885991488)) (node (lf 99516339626131) (lf 141300197744829) (lf 66528037642281) (lf 15704850472)) (node (lf 99517145063587) (lf 181424653697099) (lf 131407411994799) (lf 125359358771296)) (node (lf 12684992677) (lf 1744981) (lf 141304358904033) (lf 12684992677))) (node (node (lf 1220741) (lf 104466222637226) (lf 53332689952801) (lf 16107217008)) (node (lf 981871590655615122) (lf 46734143692867) (lf 136905372803273) (lf 14228570196)) (node (lf 127005338443943) (lf 7315628109) (lf 508967238012370992) (lf 2081002)) (node (lf 12819226795) (lf 8120901717) (lf 3195149) (lf 12819226795))) (node (node (lf 1679493) (lf 103916399665325) (lf 57181383196708) (lf 15436144742)) (node (lf 10805829787) (lf 8412670170696942895236) (lf 1941613) (lf 1917114)) (node (lf 97318121824421) (lf 7449731143) (lf 2040021) (lf 97318121824421)) (node (lf 132503030849709) (lf 136904298930389) (lf 3277119) (lf 132503030849709))) (node (node (lf 1187857) (lf 140200686117039) (lf 1071984270166769830) (lf 1786001)) (node (lf 2617548835) (lf 3837319128084159971396) (lf 1080994217999302828) (lf 136352864600136)) (node (lf 129204361715875) (lf 62128917192781) (lf 761917) (lf 129204361715875)) (node (lf 270246767524872212) (lf 6510321749) (lf 3187075) (lf 270246767524872212)))) (node (node (node (lf 1335431) (lf 136901614297269) (lf 140202833862863) (lf 14228168788)) (node (lf 954862087519248516) (lf 141300197728441) (lf 128108608659657) (lf 105565196386356)) (node (lf 8412490009117514285188) (lf 129207314784459) (lf 140203773452463) (lf 17047486560)) (node (lf 1433647) (lf 48384216432660) (lf 141303956250817) (lf 1433647))) (node (node (lf 1368199) (lf 104466155389082) (lf 436899747296051232) (lf 2080901)) (node (lf 4093878293) (lf 55530505183301) (lf 9150666052579048063176) (lf 15436529766)) (node (lf 127005875298467) (lf 15906480331) (lf 132507192074449) (lf 127005875298467)) (node (lf 16040583343) (lf 794713) (lf 3162383) (lf 16040583343))) (node (node (lf 918828892453732484) (lf 864795044787683500) (lf 15638241477) (lf 2080903)) (node (lf 14966579355) (lf 6912811079) (lf 7584194605) (lf 109964048269376)) (node (lf 101716705222793) (lf 14966989007) (lf 1745077) (lf 101716705222793)) (node (lf 132503030833321) (lf 136354476007624) (lf 3342661) (lf 132503030833321))) (node (node (lf 663569) (lf 140200551866551) (lf 62129454243941) (lf 15436226662)) (node (lf 93469629776035) (lf 128106595147973) (lf 1648379043718479918) (lf 125358553464916)) (node (lf 1053937981860438178) (lf 101553901350691461298487312) (lf 141304358887615) (lf 1053937981860438178)) (node (lf 12349530278) (lf 6241820749) (lf 1187845) (lf 12349530278)))) (node (node (node (lf 1597603) (lf 106115288703145) (lf 1144037465621479630) (lf 15033475168)) (node (lf 396347555681828872) (lf 9445602264933327044768) (lf 132506789404841) (lf 123157382692916)) (node (lf 1368103) (lf 981897982156300482) (lf 9372026984762365821102) (lf 136354743648356)) (node (lf 4228243495) (lf 14832804037) (lf 1157561459784024256) (lf 4228243495))) (node (node (lf 756683911430455428) (lf 4362575925) (lf 8302034753247350751392) (lf 1491079)) (node (lf 10537361557) (lf 97926681079912863791333380) (lf 131407546245323) (lf 2080950)) (node (lf 8486322024707362447494) (lf 14832738501) (lf 141303419314353) (lf 8486322024707362447494)) (node (lf 62126769446959) (lf 66526963769429) (lf 3293455) (lf 62126769446959))) (node (node (lf 1695889) (lf 864795044384964764) (lf 60480119693382) (lf 1523729)) (node (lf 4362346525) (lf 127007083520195) (lf 132507057873125) (lf 15705047104)) (node (lf 8560118009301034123400) (lf 16040714443) (lf 17249018073) (lf 8560118009301034123400)) (node (lf 8855234388183685070992) (lf 122610245001371) (lf 3342673) (lf 8855234388183685070992))) (node (node (lf 1712273) (lf 140200551833759) (lf 66528037642343) (lf 16644186232)) (node (lf 55528357404707) (lf 128106595131529) (lf 132507192090799) (lf 17047388244)) (node (lf 4094009381) (lf 132505178579145) (lf 140754603065534) (lf 4094009381)) (node (lf 35737953542185) (lf 123709890977997) (lf 11275378728) (lf 35737953542185)))) (node (node (node (lf 172037) (lf 1116998273120764072) (lf 1144036915530023070) (lf 15436128358)) (node (lf 120407194820755) (lf 13624713411) (lf 136905372803301) (lf 131953475846196)) (node (lf 96218610196643) (lf 6241787981) (lf 62129856946257) (lf 136354877866086)) (node (lf 11879702695) (lf 6308954182) (lf 3219847) (lf 11879702695))) (node (node (lf 1417361) (lf 11658630518499183001628) (lf 1876069) (lf 14228185172)) (node (lf 12684861589) (lf 125907840311491) (lf 130857723322538) (lf 1786042)) (node (lf 3837174995301750325284) (lf 5436465223) (lf 9445818464107209818288) (lf 3837174995301750325284)) (node (lf 62126769446953) (lf 66526963769417) (lf 3309863) (lf 62126769446953))) (node (node (lf 1433759) (lf 106115691405487) (lf 131407277777063) (lf 13422960712)) (node (lf 1008894837821505680) (lf 1035937878814244998) (lf 130307900350637) (lf 123158724870216)) (node (lf 102815948431523) (lf 8781650092566125297862) (lf 141303956185273) (lf 102815948431523)) (node (lf 33538661720085) (lf 120960977551514) (lf 3342701) (lf 33538661720085))) (node (node (lf 3557007381) (lf 292768064666533936) (lf 62129454227497) (lf 12215189544)) (node (lf 55528894308389) (lf 8560226109437932765320) (lf 140203907735759) (lf 1917146)) (node (lf 12684992683) (lf 8855378520966094717072) (lf 140203706269886) (lf 12684992683)) (node (lf 66524279119913) (lf 995415378645057692) (lf 1491077) (lf 66524279119913))))) (node (node (node (node (lf 1335429) (lf 8120639529) (lf 123710025195727) (lf 13422362629)) (node (lf 117108525670547) (lf 106115691389105) (lf 66527500509225) (lf 17047027752)) (node (lf 125905692565667) (lf 113813212455107) (lf 140203773485263) (lf 126458870415456)) (node (lf 15906218149) (lf 51132995510293) (lf 141304358904001) (lf 15906218149))) (node (node (lf 1351813) (lf 104466222637210) (lf 436900847076180048) (lf 16643981317)) (node (lf 1286173) (lf 55530236715075) (lf 136905372803241) (lf 1786038)) (node (lf 127005875314855) (lf 14027432139) (lf 508966138500743216) (lf 136355548954736)) (node (lf 16040452267) (lf 729173) (lf 3244301) (lf 16040452267))) (node (node (lf 1417373) (lf 103916399665309) (lf 486445941139210276) (lf 1917063)) (node (lf 12819112095) (lf 8412670172895966150788) (lf 7584194661) (lf 16107651184)) (node (lf 128104447402149) (lf 7449862223) (lf 2039989) (lf 128104447402149)) (node (lf 106114751783081) (lf 136904298930377) (lf 3309887) (lf 106114751783081))) (node (node (lf 139273) (lf 140200686117023) (lf 127558852591782) (lf 15033171985)) (node (lf 11208532131) (lf 3837319124235667931144) (lf 1957999) (lf 17047289928)) (node (lf 129205167055019) (lf 62128917192777) (lf 7315628093) (lf 129205167055019)) (node (lf 846777897163456660) (lf 53332555767837) (lf 3219847) (lf 846777897163456660)))) (node (node (node (lf 1597575) (lf 106115288719529) (lf 140202833862815) (lf 1785861)) (node (lf 270357) (lf 7121298999747529801888) (lf 128108608659625) (lf 109963242962996)) (node (lf 8412526037914533249156) (lf 120410416439491) (lf 9372026984762366017742) (lf 126459138850916)) (node (lf 3288719399) (lf 14832836821) (lf 141303419248833) (lf 3288719399))) (node (node (lf 1630343) (lf 1548349) (lf 141302345490653) (lf 1105937)) (node (lf 6241361941) (lf 55531042054213) (lf 9150666052579048063144) (lf 1917110)) (node (lf 127005875364007) (lf 14027432133) (lf 141303419347177) (lf 127005875364007)) (node (lf 8781505959783715651750) (lf 8120901705) (lf 3211535) (lf 8781505959783715651750))) (node (node (lf 148439304618000) (lf 864795044787683484) (lf 15638241445) (lf 11275477032)) (node (lf 14966841503) (lf 6912794691) (lf 7315693645) (lf 14631305280)) (node (lf 6789194545579406164104) (lf 16040730831) (lf 136354744402100) (lf 6789194545579406164104)) (node (lf 132504104607917) (lf 122610379350219) (lf 3195211) (lf 132504104607917))) (node (node (lf 1187977) (lf 140200551866543) (lf 66527500755045) (lf 1916945)) (node (lf 1351717) (lf 119311039013063) (lf 132507192090855) (lf 126458065109076)) (node (lf 1417261) (lf 123709085573321) (lf 141304358756543) (lf 1417261)) (node (lf 104465954168998) (lf 6241820701) (lf 1089553) (lf 104465954168998)))) (node (node (node (lf 873787397950718084) (lf 136902151184565) (lf 1008928926708908190) (lf 15301640197)) (node (lf 120407194837147) (lf 4765294659) (lf 136904835915977) (lf 125356405981236)) (node (lf 56627600613411) (lf 1053955576194228418) (lf 9372026984762097385646) (lf 17047519332)) (node (lf 7449468967) (lf 121510330671253) (lf 3162371) (lf 7449468967))) (node (node (lf 900799099506311300) (lf 4362575901) (lf 9445746397716005191840) (lf 1523847)) (node (lf 12684861595) (lf 112713432342723) (lf 130307900137643) (lf 12886425664)) (node (lf 1384489) (lf 15906480325) (lf 9445818464107210014928) (lf 1384489)) (node (lf 35737416605737) (lf 6510288981) (lf 3326223) (lf 35737416605737))) (node (node (lf 1302663) (lf 1564735) (lf 60480119693350) (lf 1523857)) (node (lf 53330676293661) (lf 127007486189767) (lf 132507057873101) (lf 17047224384)) (node (lf 8560118009301034107016) (lf 14966972615) (lf 16712016089) (lf 8560118009301034107016)) (node (lf 8855301943827497287824) (lf 122060556427466) (lf 3277149) (lf 8855301943827497287824))) (node (node (lf 10403094675) (lf 7084410014100092207262) (lf 66527500755017) (lf 2080785)) (node (lf 55528894275619) (lf 128107668971721) (lf 140203907735783) (lf 15034171488)) (node (lf 7315234853) (lf 132506252353741) (lf 140754602934462) (lf 7315234853)) (node (lf 4362543157) (lf 123709890977949) (lf 12080021509) (lf 4362543157)))) (node (node (node (lf 303109) (lf 105016045559963) (lf 1843297) (lf 1916933)) (node (lf 120409073901723) (lf 13624729795) (lf 132506789388489) (lf 17047126068)) (node (lf 100616656707747) (lf 7315529805) (lf 62129856946225) (lf 17047535718)) (node (lf 12819243183) (lf 1777753) (lf 3350935) (lf 12819243183))) (node (node (lf 1679505) (lf 106115557187765) (lf 59930162274341) (lf 1785991)) (node (lf 14832345237) (lf 117111747322053) (lf 1071986469458493610) (lf 15033909344)) (node (lf 3837174991453258285064) (lf 6376005711) (lf 9445818464106941382832) (lf 3837174991453258285064)) (node (lf 91880723694654925561987088) (lf 6510288969) (lf 3178801) (lf 91880723694654925561987088))) (node (node (lf 1695903) (lf 106115691405471) (lf 128108608413863) (lf 14227767313)) (node (lf 1008911880453079184) (lf 1035941177416278150) (lf 1080994218402152652) (lf 126457259802696)) (node (lf 129204227498147) (lf 1712209) (lf 1153058409375531192) (lf 129204227498147)) (node (lf 32989107363876) (lf 122060489179290) (lf 3211631) (lf 32989107363876))) (node (node (lf 5704491029) (lf 292768064666533920) (lf 66527500738633) (lf 12483625000)) (node (lf 55528894341157) (lf 8560262138234951729288) (lf 140203907735727) (lf 16107913328)) (node (lf 15906218155) (lf 8855446076609906966672) (lf 141304358969585) (lf 15906218155)) (node (lf 8120639541) (lf 1008927826794610844) (lf 1523717) (lf 8120639541))))) (node (node (node (node (lf 1597573) (lf 106115288719541) (lf 140202833862875) (lf 13422862408)) (node (lf 810733704834072708) (lf 141300197744825) (lf 132506789404901) (lf 12215287860)) (node (lf 125906229469349) (lf 120410416455883) (lf 140203773485231) (lf 15705309280)) (node (lf 15906349229) (lf 50583441154116) (lf 141304358772929) (lf 15906349229))) (node (node (lf 1613957) (lf 855787295844155546) (lf 436900847076180000) (lf 16644087928)) (node (lf 2214830101) (lf 46734412128323) (lf 132506789159081) (lf 15033876576)) (node (lf 100617059360931) (lf 13758980293) (lf 132507192107241) (lf 17047617648)) (node (lf 12819226791) (lf 6510288969) (lf 3260685) (lf 12819226791))) (node (node (lf 1679517) (lf 106115557138605) (lf 15906709733) (lf 16107233392)) (node (lf 14966595743) (lf 8412670172896167501956) (lf 62129722662989) (lf 16644522104)) (node (lf 128104984289447) (lf 14027448523) (lf 1876181) (lf 128104984289447)) (node (lf 132503030849705) (lf 123159866671304) (lf 3350935) (lf 132503030849705))) (node (node (lf 270353) (lf 105015911309487) (lf 130857387475110) (lf 15033573472)) (node (lf 11476967587) (lf 3837319128084159971336) (lf 62129856897103) (lf 14631469140)) (node (lf 129205167022243) (lf 101553310987325458780586000) (lf 7248511036) (lf 129205167022243)) (node (lf 104465954168998) (lf 6510321741) (lf 1105925) (lf 104465954168998)))) (node (node (node (lf 1335443) (lf 136902151184567) (lf 140202699612367) (lf 1785989)) (node (lf 172041) (lf 9445602264933595545776) (lf 136905372803303) (lf 116560312827956)) (node (lf 8412526040113556504708) (lf 129207314800843) (lf 9372026984762366017710) (lf 15705342052)) (node (lf 4228259887) (lf 14564368581) (lf 1157564758855909568) (lf 4228259887))) (node (node (lf 4899282953) (lf 35738221977645) (lf 123710025113761) (lf 11275395112)) (node (lf 6241624093) (lf 55531042086981) (lf 9150634525732254580904) (lf 16107618416)) (node (lf 6715398561535624495238) (lf 14832771277) (lf 132507057856721) (lf 6715398561535624495238)) (node (lf 1450033) (lf 991321) (lf 3244303) (lf 1450033))) (node (node (lf 1302673) (lf 864795044787617948) (lf 1062977070777794724) (lf 12080783412)) (node (lf 999903581619609754) (lf 6912860231) (lf 7315693613) (lf 125357211287616)) (node (lf 8560081976655523119240) (lf 13893198023) (lf 2039929) (lf 8560081976655523119240)) (node (lf 132504104607913) (lf 122610379350171) (lf 3178833) (lf 132504104607913))) (node (node (lf 1319057) (lf 140200551866527) (lf 57731273498697) (lf 1917073)) (node (lf 29139809902627) (lf 128107132035269) (lf 140203907735787) (lf 15705210964)) (node (lf 3288703013) (lf 132505178595529) (lf 140203773386943) (lf 3288703013)) (node (lf 12752183462) (lf 12839366271999003951132) (lf 1187973) (lf 12752183462)))) (node (node (node (lf 1089541) (lf 136902151184553) (lf 1144037465621479582) (lf 15301910628)) (node (lf 120407060603027) (lf 40686628405315) (lf 136904835915945) (lf 126455917625396)) (node (lf 56628003282983) (lf 7315497035) (lf 9372022478413690945710) (lf 15705358438)) (node (lf 7449600047) (lf 14295802005) (lf 3187075) (lf 7449600047))) (node (node (lf 9887797121271134814212) (lf 4094074925) (lf 9445746397716005126304) (lf 12886007872)) (node (lf 14832345243) (lf 117111478853827) (lf 131407411765419) (lf 13423296584)) (node (lf 26940786647049) (lf 15906611405) (lf 9445818464107210014896) (lf 26940786647049)) (node (lf 62125695672361) (lf 66526426865737) (lf 3227941) (lf 62125695672361))) (node (node (lf 1433735) (lf 21341134894) (lf 57181517430822) (lf 12885426193)) (node (lf 6510092321) (lf 127007486173379) (lf 132507057873069) (lf 116561655005256)) (node (lf 102816082665643) (lf 16040714439) (lf 16712016057) (lf 102816082665643)) (node (lf 1482805) (lf 122060556427418) (lf 3162463) (lf 1482805))) (node (node (lf 10335977619) (lf 9371810785588483047582) (lf 66528037642341) (lf 2080913)) (node (lf 29140078370853) (lf 8560262142083443769540) (lf 132507192058063) (lf 15302606948)) (node (lf 11879686315) (lf 132506252353737) (lf 1153061708313116862) (lf 11879686315)) (node (lf 66524816023605) (lf 121510733455565) (lf 12080685108) (lf 66524816023605)))) (node (node (node (lf 565253) (lf 103916399583387) (lf 53332690051153) (lf 1917061)) (node (lf 120409073868947) (lf 111063963566275) (lf 132506789388457) (lf 1523894)) (node (lf 127004935774371) (lf 6241755205) (lf 508967238281003088) (lf 16108044400)) (node (lf 16040468655) (lf 6510288981) (lf 3227913) (lf 16040468655))) (node (node (lf 1286277) (lf 106115557187757) (lf 59380608049220) (lf 15033491552)) (node (lf 14832607389) (lf 125908377215173) (lf 129758144315562) (lf 15302344804)) (node (lf 3837174995301750325256) (lf 7449747535) (lf 9445818463007429755056) (lf 3837174995301750325256)) (node (lf 91882494582086001678942224) (lf 8120967257) (lf 3211569) (lf 91882494582086001678942224))) (node (node (lf 1695919) (lf 140200686117051) (lf 130857454854342) (lf 14228267092)) (node (lf 1008911880453062800) (lf 1035941177349128326) (lf 1080994218402152620) (lf 15705112648)) (node (lf 129205167038635) (lf 62127843434569) (lf 893021) (lf 129205167038635)) (node (lf 32989107363860) (lf 1810525) (lf 3285391) (lf 32989107363860))) (node (node (lf 5704687637) (lf 292768064398032928) (lf 66527500738601) (lf 105564391079976)) (node (lf 88253503491431971867082756) (lf 8560262142083443769480) (lf 140203773485287) (lf 16644784248)) (node (lf 12685025453) (lf 8855446076609906933904) (lf 141304358969569) (lf 12685025453)) (node (lf 4362543145) (lf 1826911) (lf 1523845) (lf 4362543145))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9c16242c1804e0b02163c027058d043e012810e82170094085410d804a0432084c02502111fce19387f2849b009c126483181ae07d413e482f817e0ff4416c04904a520ae18783d490530c3c25f4827861e12e2412c359069614f2411c30f0a0212e2410c30f06b5207e25a83da903b055c0d6481b8196089240cc4d509ae012a40bc07b0472077a40ac537066214f2409c0c705251816302804c8b4706f401b85a30b7d204601b82b10b4a17262f085c8901f200c351480d81ce043a405c0e90445202627f857a8b9f0da42e7804c900f059c111480585920d7417c4803841a1e9226fc22b044602d43ab44dd89ba012426f45ab837a01342d585bc88f711ec3e64801880210a419d839a85070a2c14181e68fff0e7c1c347fd88da115a3fdc33106f11e6e015879a8ff313f43fbc26d0ae51fd613985748bc7192403045ab8bc616aa3f9c29b06291fc62bd857104be164a046c427011a0e223f6c1bb0a491fa6235843e807700ec33b47dd825607ba3e0c4710fc91ee626184e509751e5607d81e08b5f035c13e459b874e1f72216c5af00990fee008809f0f810946262843e807300e4339854307f500ee328858100e201bc130820f052500e63f487ed0cb21ee401d8667075200e201dc3fb07e2198a01cc7e907be00e41ff8053009e199c20a8427079e194432786550f4208b404681de8073193c3f686590fd201c40378053009e00ec01c81f10b361944216856d082a0a341e7879504a11fbe2a5864e8fdb1fa41ef83ff0cc6101c3e786668fd719bc277853a8fd30fec029804f08320fc420d47c985921f223e7c3bf0f9d1f9e07d84408fcb03ec22147e3891e14f23f0c4c3087d1f7e03f81e087630ec43eec36508491f6e07d81dc8fb30ee43ba43fb8cee00f401c83fd080e0fea3ebc3a50ee91f5611980fb03c51f4e0dd813e8fa3151432747cf81ae109a3e6c1bb0a411f2e15683868f931394229415380e201b410881528f8f0ffc3e2c4e50ae1165e2cb85ab00991f0e09584668f830c541ee47bf862a0f6a3dec3650a491eee155843e8f731e9c32847b781aa16b62d6804c8ee305cc0b782808b3701c403781f70ee219622ccc59b0b311ed6272811308a91ece13581ee8f5f09ac32845a18b4200da3cec25f05211e461308787824a18523c2c47d0c491e0e165839a8ef705cc3a647718ee219423bac07f07111dc613082928c4b0ab421f424d85360c9c162424b849a01141254153824a054a310c4f90c3304a42304615841a079a308c3330589182627c853c8c0300ec01e807309c214fa2fcc353068e14f22bcc4fd0af117c6130857485ab0b5422f45d789221182242c4ef0ea904e63d786250bf204e410281fd0be217d43bd81250c321e742eb41398bf21ebc3128771003a006c3c186290036006409c86010f1a024c30480d70c221e4424246058b62177c2e1413984c21e1c2fa801d003600640f18093045a03440f481ef041a044c2f88139027a06bc24187b3052112162f585e7002e07a40f78209022617c401987850906121423f84690c42181430a83c106ee1dd23d9c5850c411e2e04f80768baf1de43c545b58bc6175a2cec04d0b3a16d23d8c36508511ebe3b885430f1a18223d6c09f07b91eae04f822a8f53096411247a784c21e1a3d2c25903d11e8e09284608f4309ac1124771875e0e943b886248f3f14242b8479d88da1e2a3cdc1a700c11e66262846b08811e5e10781e88f2b07a414582248f27007400d81e08f2317f413586288f1f08440f4478d803e006c1c5478b8a9218523c4c4f50ae51e1e10381e88f0b007400c813c8f0707842fa4781842207aa3bfc31107b91df61f883d68ef708240f54779803e007422145b98bc216e23bbc26103dd1dd615f83008ee70b3c1cd834508a51dc62a186088edf0b241cd476d803a00640a0475f86ae1d7a3b5c50b06ae01823b4c16709811d7e0d580608eab15f42b8475386560f6a39bc7530e0d000639b80008ea71d4c3aa816502ce057c333863f0c261c2c37a8311061e0c2c00a806100961d7c04f826f017e08923b3c225019a0f5a3afc7530eaa05940b386670c7e184c38586f506221d7c00a8765813e0f5a3b0c25d04491d2e07a874a8ea71c2c3b0875502ca057c333863f0c261bd404e80990ebe1d4c02583d50ec70cdc25c47618ec20f7437a47618eaa059437a86670c7e1c2c3afc411081e01822ccc59900011d6e03f81de8e97000407e874a8eab18fc333870b0eb61d4c26087550dea0c3c030875d84da08aa3adc70b0eaa09bc11547558cce18fc3098755016a1bd404e87570ea61c2a3abc4bb0982061c195804a8eab199c31f86f5013a088c3aa84c1061e1d5c0304759834e03aa3abc26d0e151d5606486670c7e06ac03085050e151d4e283850500c116b62d68751806e168e2cd85a28b2b165c2ca80008e9f0c4425f474d80021d2e01b85950bc616823a4c4770881173e2e785aa8e8f05f4111474585920a7a2e7c5e30b9d1d0e16584528e830c3c39fc40f07a91cf611e822485a30b4439dc30d053d1ce611083d68e6f01342cc85e50b591cd62d6804c8e6701e403b4731853612e2350c1f70d411cbe1d483ad0db51cb635081f70d0d1c4638887130e3611ac39247118e5a1c3423987108e5b11b423b87188e571cac1d183a90dd11cae378839f0e11) (ReplayFast.packedGroup 6 0x10e00380050006150430f85470c160ee4021862a91ef0f543bac3590971010e00280070006151c30585490bce010c3ba48cb8a0a103c2bd404391fe23dc2a3860b0006001400385fb004e010c01283df07c6184c2e684070af60f540d48353062a232c0f484ff089e052409848ff91ee07bc2fd48f7800e001400185fb11fe23dc31848ff8a8e182c00380050006150430f85490bce07dc3ad48fd8af614a42ba48fb87c6214247cc5fb11ef098431548f584d615ea479c1e90bf523c60d4813091df13fc31548ed825a07ba474c58511d123ae42e845491d309842b948e38326238a473c5ed002e1d32472c0e303b9238e0c6827a86d30cec1b448ab81ae1f3c215833d0061018603088ab11a90186003800500061d7446a857b07be141428385cd1192018242bc22f10ad238611880d504f9237e277859291bb059411548b78a1222da46dc1a1097523660d582768ebb001c0028003080e173207bc1650eb903be07b80ee90c308c443048d78b0615c23adc2330eb52356262856691a704bc23048d1869e119a467c16500c123362d385c10475231e04e88c707b9232e003804309660c52464c09d07ad231e25b822a918b07f43ad48c386320c6c1c348c1815e09f405480a7071102be05788bf81560e2245ec1c5035922ee2038574917307f42f348b78a16018245ac16509751ee63dc85ee91671f7c30b48af8042009445748b188fe1f9a457c1cf02a922b6230819b03a11f062f287c10bbd22ae1f186129153125416c48a784be16042ba48a5898a00522cac2af0b29228e1a883da9143032413a489f89b61364025489d808e011427042cf89460c02000c2cd059e000244dc29905bd2266112817b0455225e0dd84830a45225611a80d30501224e135822291231cdc35e488f8cce002c004862c911b0f5c1ee80bf0652012a445c4ed08c107360e6853a9113131428f488785d60a64160488580d601a429145d3806e174a441c29b064e0b023efc0fb0fbd22061b183210a3d21fe06a80ad084d06de0db84cb0a4121f631f83da90f321e41ea487b805e0b9243cc0cb07b521de0598075010d18e6267863890eb0c941bc48738c9e0024006800b0bcd21c61f186e690df151c37b440188021cd22eac5470e290fbe1f785a70ba921b600585de90d7002c30f40ef81de1d322cac5a105521652434c2af0b590a9e1d985970e6a0f841c4807d0b420a9c2cc486781d205a2432c191032a04ea153c2a7070d218e0ae84ba90c302040ef485f801a0024015413f805e04fa174c02f05d1131e26383630a3d217608981ee90b70d443f9485989da117a1f0c3e507c21d4242bc0f703b921560dd817890a71c7c1b286de90a30e7c3ba484f909e1ba41d086da909f0e7c1d386d6909b06ec0f9827a9097122422f484983761ef2423c4690881211603580670851210e08b81150001198e331800d0012002c2e6468b87c219fe15783868cf319fc10081f70cf119fe33f81fb0d1521060ac84bc907f059c26f4141840a00bc0a0483d8e2a11fc342483b834a06a407548398252119a41bc819097120d602f8351098218ec0b448338922117a406c35506a20a7a1bfc34b06fd1de61aa82de8c7f032c05044178c7e1c7a209c41700ba104a3b5c05900aa1062384c5290a5a12e233dc72f0e120ef437143ab875e0eaa325c1ff0cf518fe262870e807300e41fb863e8c93074c0c0817709750eae1d587088c8f008c01383988c8b011c0504643805a00ac2334641897218ec271410981ce042231fc3cd07f218ec025463d86220a7a31dc4b902fa13020bcc0d703fe0a02084c179021118e607c84408c6f0e843c1463588da1de200ac623002918ce305863a8c63180c31b462f8bf618ca316c6130c71187e31386348c1f18ac31845ef8c3e18ba2f4c6070c59179e2fb85e68bcb186c2f245e18c2e17822efc5f30bbd17662ff85d88b9b183c2e640618bde01822e3c5ed0b8d00a601080288b6f005c2db4065804a2032019c021006500d601080348033019400c40618bd20182006c00d00c1002e00580608013002403040158c8e005231dc63b002918de31b80148c6718cc00a46398c7e005231ac649002918c632580148c5f191400a462d8c7200522f3c6310029179632180148bc3190400a45df8c5e00522ecc6350029173631e80148b8f18b400a405780ae005202ac055002900b60168014805700ac00a4029805200522dbc5e70029016602c8014806f171c01b404d8bb201322d4c5df0b51169e2ef85a68b6717842db459f8bc2167a2d8c5e50b9901362d9804c8b5316c402640378b5200da2d2c5a5006d169e2d380368c4b11bc312460180e218021b5c4710fcd0ace016876a837f01a40df41bd80d206f207fc01d01fd007e00f82b28563007c158436780d60d9a1b4c06b06d500c6035836880330064018480d82f220323fdc0730ff5054e24b81528c23009c308437f80e60dfa16fc02d05bd0b6601682d885b700b416d42dd805a0b72161c02705850e06039838086f301cc1bc437d80e60df21bdc07306f5021e01180868113008c04441d380e2074a0e8c07103a1075603881d481b301bc06c40dd80de0372019c0290065037e03780de806b00a401a40db80de036a3afc02d0ebd04ce0158132825f00ac097408b8046022a088c025022104c60158130858b)) (q (ReplayFast.packedGroup 6 0x90c122804a8abf12cc0c2875902a1147613685070af5137e0b28223035612ea268c3c700660bea10ac2150fae1a1a21ec337017e012a1e1c377078210c21d2c12308c10da626687ba864309942ba43178a160c0e131857285d319440058009001a18ba14bc461052e117a172c2d300590a5e169812b005901060fb8233008607742af886102ea010419080370bb6134211bc8a307ad035606a83e5084d08c613e8281031e08be0dc85ac807f03f401f41ed852a0e6a001c0031119078e001889e83c3000c42f41b5800620fa02bc00300ad065600188368073000c01c40558006015202cc00300b100ae001802a805b000c01641798006190a0a8c00309bd050600188188097000c025413b80061d5a08bc0bf016e089a08ac335058103e6001876a81e3131422040d3867a1cd2047c1f103da18ba021c2330acd010615782a90e95009e08b886508a9005e07c80f10e99001e07a81e0800b098430a400380060e9400b400380060014003813a8047140c45a402189fe15ca00bc141004e17dc010854b0c16000c00280070be617ec1038603046a023c105861f0086185c10485df08fe17b400b8441087e03c42ca402180060014003808f004617cc2fd80270bee082c30f80430c2e08242ef847f040e180c010861b0bda005c2f780d3032a22540bc8115098a133421e80410ea2181c2e8802f05d20da4172411591de0542020c0210c3617ec2f980270bee082410380430c2e010426184c50c4613b424888ad022906560038005000617cc2fd80270bee081c30182090bbe17bc010861b0376188c276814102a317ec00380050006159c459862b0bb2184c135875d0af5050600380050006010c30b80d3087a157c09dc633004e152c2fb40d38042186c0038005000617cc2fd80270bee008c105861f0086185c10485df08fe17bc22084c3098a188c27680d3035e110c08a8607055a147208ac5f30bf6009c2fb82070c06008430d84910a720d741bb861301ae22cc21540d38086185c23f8007000a000c0a0813b0bd2044c2eb408f800e001400185f30bf6009c2fb820b0c3e010c30b82090bbe11fc31c403f846e0772013c027000e001400185ef008200fc0eb827904a617ec0038005000618ac2e685d904d61e8444988cb013a233a013c003000e001402186170bf617cc0118631041a177c07d81dd000e00140018631000e001400185f30bf6083c30f80430c2e08342ef847f01f6158422040218086185c01181510c06001400180070bf617cc04782090bce084430f80210c1601fc013846d0bda005c3b9838b055e0aa40f080f511ce08c446080d3050216640c78734804f08bc07e81e2804304543098007000a000c2fd85f3011e08242f381510c0608cc4188255032a001c00180050be617ec04781510c06035c02186170422187c2368027004207bc08981490ffa115416484e505f60d7421483ff0af618aa0cac60702a2180c0028003000e17ec2f9808f0412179c08a86130086185c108861f046620c412a82cb10ba1ff208ac0430c2e001c00280030bf617cc04782110c3e11b410485e7026a054430180230bda045432383c10c0e0b2c3fe8453032a08cc47281190b761dcc0264115800e001400183f10b99023e00380050006177c0a886030086185c0138021011e184c0da8383022a0f2406b887b0bd20a5c1cd880508510a5e0038003000a010c30b85df036a045430f887b0bd20e0c04783c908a2009c01083ff0c560a5c16482f905fa12b4298852b0ae104560da8007000a000c2ef85f3004604542fd41b5800e001400186330a86000c00380050c66054445b85f2826f181412b408f800e0014001808f0b99045610585fe811f05442f983c30c16010c30b8007000a000c2ef847102a2180c2f980230bf622e4105861f0ee60a5c08a8455036a0c0c078813d0276023c09b83ed071106d627284e90c56188c0d8c40711ad04de02186170bda005c0da81b1026e21a42214115852e001c00280030bbe045c08a83038bda005c00042978086185c00380050006177c23887730bda005c3fe811710861cd415482970b6210fc18b83029173001c00180050bbe008c2ffc5ff0bcd21ee23882cb055a21ea1e1c3f10c8e0f0c45bc54b043522ce003800500060f8c28ec54b0c6505460218617000e001400185f30bf6083c30f82070bce008c10685df116203ec236862b0b9a17ec13080430c2e001c002800302a210442ba8585114905462fd8261000e001400185df03de044c0a88455027615cc28e85850c4501ee11c807b03c522be09881a911b51ee613581e88c4f0954418455f8abe0e1a2ffc043116517ce479862b0bf609ac2ff4023800e001400180230c66150c30f854b1171054600288b711e100961f183868047001400180070046189c2a285e7004a07d4301402591f20092030c4f10971009647f85fa804707c402186170bf601040118021000e0014001802500c2188c0a885e508da080c318820503fa17cc2fb81cf115e07940a684a7047a044c090860702d211543dc878482a307c42fd8021004a240430182010be6124c0928150920307c410285f3092622ba47fc1f103d10186021861703e217ec020803f0046001c0028003004a23fc30181f70bee0794116824f0bde18ac135806091ff07c4011802503fa17dc0f2823d0bfd) (ReplayFast.packedGroup 6 0x21cc13886868c03151434e84070d2117ee18882d888df0b2c23784528bef0ca418a45ed8d1209ac34345eb8d7e03ec33e45cd87ba0f5405b80a08a1f0934192850f05ed170602283fc8b7f1b1426286be8b7716ac37e84c50ded16ae34880430d99169e43886f48a1f0a7416f450d82c2088a23fc32507ba0f5405b832f07f90c961a3832506f911e612683dd07aa02dc19983fc88e304840f3445b800e05940a843b98176094a1dac35506960d4417b8641066a12e21c8c1ef03d2084411580e902610856107821486c709c418043058a0a15c2180c5070ae50b9e1cf878285ab06ac28842cd835204f6003813c803b143402f850e802f007400b428d860a0a320f9c1f310ad0a9e1ac8834852f11c431c40d387460e22035c06b01a508ee27f8466845f068443341ff800e002c004800d0bc907d6003800b0012003431841e185aa06fe0038009001a002c0bc4153800e1e6a09ec00b03c101f61d9802480e70b34229407187c61ffa003c0070cd2173433385470cbe0f8c2a083b90ce5018e13581e6809f039c085403d80f20792017c1670975001e33b80070ce200bc027803d0afa161433987ef0cb2014e101823303b901461e98224807b19dc2f688470079013e337802f000e19c433b85cd0cce018c028804f0bd6014c2a1854b0ce621cc0fe80fb01fa205c03884cd0bda1d442c285bf0cb2035c119827d0502063c0df407183fa1734333867100c617ac32a806f0cb2035c021823307ce09f41408751031e16fc0df406f89de1614036c25f0ae500be32f80070ce219dc017857d0bda00f423484a30bf610fa01ec677087601cc038853d09de1802017c65f0b9a199c1f183b5000e19c433b80630bd619cc01784cf099a17b42c2865900761d442e887cb115500ee03e8388805f173433383b5005e19ac23683e3000e018c2f58625088210fc2b382af02e60e24428807d0ea2169c2e885c1115608ea003c06d005e19ac262846b087e03c42e686670a32018c028804f00a6150c2a5867310e600ec0fe836b01fa164c13c8817007a001c440836309d2139c2d5852480db00bc335846b01e203b4262807100da014402780530cbe189432d813d02a615142ac806f10e605541b5864c82a7197c09e85cd079104f62e68667005e19ac23584c50c4a196c1f1843f05520abc1da82a101e201cc03680630bd60be416483890ace115c03e80e30ef501be028804f00a612a42a286030c9900ee017866b0b9a199c23584c5087e03c4028804f00a621cc0fe803f01ea01bc02183e7000e0a9401d406f80a601440278873005e19ac23581fd102e13141b5803f087e19dc32c803d000e0c7c2b38655045a01ba003c02f0cd611ac0fe8817007e131421f80630bd600dc2e5813d000e114c14a82b0827b00bc33581fd102e17ac031803f0b4213a42738596807b13142e6866708d6018c2f5836906ca1ef43a8851f0b7e13a40de403b80c617ac0fa88170e99001e017866b08d6173433384550a3e14841b0818d0b9a199c03f800700c617ac22080fd054d00be017865b0076054c09e849103fe0a5c01e822e852f04f422e862a845f1734039806d07920be201ec43b007a093430b41ff88b61164311413d82a600ec017865b0cee10ec302813c82a71f440ff867302a600ec32f81f983f21f7a0ffc6770cde13fc01d865f005e196c21d854f03fa04f424c87df0c9904f62e6807300da00f422f82d307920b14180403b8cde150c339867700a2013c02984ff0a9621cc01d82a10ca2184c23f81250fca193201dc053009e173433b84ff005e196c039806d00761944309845d06020e4409e8655082a23d209ec2970f16195201dc67709fe117c4198469093219c432684c50c8e1102017c64308f204f4338802f0ce600ec32c81ff02a7054c32641ff83fe08ba01dc02f007619ca017c5cd0cce04f4338854f06ca11e41de8677098a00bc32c859301ae147c3e38428805f10ec2a782e1027a00bc25886770f221942017c13d0ce213142e6866706ca11e41de851f09ca117c16482e7005e16ec326413d8cee13d409e864d092616ee3d18650827b11e433186770bee19cc2c286590406190c017813d01f6193c2dd85cd0cce0f8c2d8466380e201cc33b84f50a7a124c326853b098617dc339847908821e1432f864781f61fba23cc67708fa11e433986710bef15f42fb40e381c61102321c1130c571944309c6770c2607ba311c67708ce181627f866e8baf13d42eb42cf859e226c17f447f88d211fc302461b83ea1d6a30bc6410cdd08be01787d2836706cc1174615899606e429045f780e601c427a87e28b9b19dc2e686510bee15d4309c26b0ca917de33b8051009e014c2fb460b84121ee22e6c051009e014c33186770caa19bc2c184070afe1ebc32886730ce215ec27284ff0cd611cc47543b987720e2403f85cc8c0f0c441ea415382a61942302c7a30c99180e07d8872829307bc0a481e88bff027c11445fb855a196a106c20d03d1029e05385d38ba600c22fbc4070cc50eb61d687828be7027c1ed45ed80e601c426187ea80df01c4037879c8bb7202c09745cd8a92193a2ddc54b0cbd0aee17f889b06010a3626c82bb09720d5c14f414384b2050c059873c828715240228259040e07940f38223044a03a4058810b02860a322d8c3b70f9516b60b384be8b33))) (q (q (ReplayFast.packedGroup 6 0x1cc41cac35900190a9e3618347107e0f3447780cd054e198c414839507e20f3c479856f007123ce03b80f8854f184400982a7001920fe1a38393107d20a60ae8829001516be11985ae91e3003446bc00b1155225602e80c90fe60f7241fc24d0c220044322c3dd016e032405043478896235c47985ab0c8a23fc41f88eb112a0d1c47c888311e1235e2d5864511fe20fc13588d691ff191444a83470c0e1d943078347112a19143b2860700ae01642d5826b05d123ce3228895049a23c625f822107b519162258644905720ac0044645907e0d1c44a85ab11e21914153800891e30f5418786428c8b0d1c44a86450b5623c447988f9856e183a479c88307b60284022864691e320fc44a85ab0e82190a41fc85711291916126883f11de191415383d48c8b093432248ef835612e245cc76511720f52475c00906a217ca473c72b080a003400483a30c65239628981be91b70e8437948d7881e0ba21d0c3a10dc9233e37287830e3922f602f8274912b1b0c1a3879d013e22e42d588bd0e4609b444a48bd84d61c8a45cc7f30536016245bc5eb0d1122d617588b385320b62456c00d115700242f748a38466213244fc0090029225639f82e88d431a84358464587b60034004864505892236076814c816701d4059487f8162036243dc05b00be1062436c6df076e1bba435c2ef065a0b1a434c2eb05320b0a1a3c3470b56002c42b8869068e16ac005826d0e4521a61a385ab0016215c3614867834e21960b080ea90bf09b4137800a90bb1b1c46286b890af06ac0d184ba908f163429d484387461bca41fc0cd01920f6241bc27304e2002a1a3c3470e460c3c25c875b07a902ce05980a0868f0d1c3a086c2906709843a547038e061baa1a3c44b068d2066221869901f61a0a1a3c347106620641a887ee90330d1c419881907a920ce11b805f002611a4135873f060e0b0424884a7026620ca41ac583086120ce1358221054203ac07684430d5120c637980250e151f963f2869c903703b422187148fcb1a143f2871483a307442c8853a900b1c2c03886f2868f0d1c4028819861e1c8a402c3470fdf16b439147eb8e160ea4394470387c61c0a3f1c6ef0e5600943834347868e15041a38543081e09341ea434788960d1c20783d506a615c23e8c417087e1c3a1a3c40f04be0174009859307aa0c1c1a3824d058208dc1e0809901b210ca3e3c44b05891eee025830b03291ee625d84d502821ebe2cc86028f4711b422a475d80161d723cec2370fe60f6a2dec481109106f62de81bc8f3716142b9479184e610342bd4785819608ac327817b02d51dee09081ee8ed709c4139800c84fb08cc13e475f859a11923aec009001a183a3adc359019a06ac00547598a7a14d40c081d08b6716cc2d247578622191a238c20908e10d261a482d883cf04b413881e68e97164c2b8469b8a921c52311c4090c4507ae09281ea849314cc2968188848f0924123804a8d270f5c1ea80990616012a2d7c2030b5d19de10880328ce700cc17c416382c6002a338c50b0ae519be120823f0095157e0ad8222800f001c2af443d800e10f2001c0070005078e00381e2836b001c0da4195800e0652005c007001500260038008801b001c0064151800e05420a0c00702810ace00382b28067001c0194035800e00d2335c0070ebd012e003804a8277001c09d4669800e088c112815f0132012a231c007027a0024006800b005a118a333c46d087d198e00383f907ee012a32fc007001a21aa2f1c007081e10442f141f383e61d4232dc5730cb30b340f7437b886a10e4197837a8b33001c2cc45d3884a21fc2e94655800e0034436465184da088c0d2857a8c9f033440d43a7874e1e0a326c3f707b5191e25f84b9034a05a2321c0070016002400685d88c73068c0b44313869e0a741894623800e0c2c02583f5012a0f5a30bc50b0af50b8e1db847d055a0b8a301c099045118062f6869c8b77057c25d45ab819a03241eb400189d200022a9c4fb0ae10ed6253853e869715141da869b0d320d2c242869c859f02f403b414b859e001c0a58032876b14642a286990a821a2434e8691076a09bc13688730a0a1d0418784b9066e19021dac5450d221a74344834b0d3215ec46388cb076a21ca1cfc5550aa210c21a5c5450d320d2c1ac83b510e60e7c343850f841e13421cfc545073e1a1a1dac5070d390e7e2a2834b06b2188c34c8541073e0ed2268c0cd03d10ed634d8695098a16ec2b386890d3a08b44498165082221ca1cfc34b0a8a1a64277869c8697151434e85450d320e7c2be8573019a0ed4346850f098613541a586030a8a188c20785aa8697001c25180cd0afa18042a286990a86150412f826310e60d541a58825054e0a140e780130aba0b14268450f819a151434c84b909760d440d18872876b15141cf857d0ae60ec434b83ff0a8618dc34743b1891e185a1cfc5450c021a4c31183ff0a861a3c34d839f07621a321cfc545073e03341da840f0d210ed62a28602873f18042b985510aa618e42a085450d320ed434983ff0a861a3c287839f0972190419883350ede0bda31cc5450ae61544300869307fe150c347845f05920e7c1cd462b825a1182311c5450a861a3c1f186010d25185e066846108be0d540a9461381ca22f40884605800e0c441858099013e012c2af80568c07) (ReplayFast.packedGroup 6 0x24ac483822302be02743b2818311de027428e893d927a197a495c44b003a148c058869302be0f5c04e83d5061e191c10e82a104461d940c187c1036a20ec00547c18bce1f042f0491989de15ea291c72312de112c058821d0a4602744b88919094e220c39f800b09fa058408d81c7035924664b880b112de112c323801d043a12bc177892b0a46026448284fd02c2088c48c82530386257c0d6491989fa161448c492b843a24aa4b8c0b112de112c323821d08d212b42558523013a24ac207800b0236026438182bd00960404481496f816222e44b6c85b0be617ba4b2c3d507ae0c9c04c804a811f00ac0474647816208744b288230046191c0b3800b12d7027411549698be6183a323c9650c8e112c058860f013e17cc126839700ed191e411821d0c8e0bac16c4965816208743ce809d013e2594391496786aa0d6423349659256103c45a85ef0016142c222491590ca04a4005490382b603aa434c5750ae6103c41d8510828b05140d6485d80ae016402a88e4906b059c115401d8a96240c00e82f108960b0a00ec54500391ffe1f186ee8fdf18cc038862c803b02c43ff85f3003a1fbc307401d88960b0c00e849110d2087423486470e051f8e00588651076066c29d461f8016049c432401d81621ffc15085f3003a187c2d687e2868f110c1a3461f8c3e18cc02b805900aa18b41d9885c9037187c02b805900aa24f200ec44b10d60a84234801d106a206c05887ff0be6112c00e886b106a24544b185f307aa10142f78961801621944afc1270d5924562d6860e803b02c43ff896308960b14023886910d617cc256895f0c1e16b4081801d122a25824b1c09d08120f624b0c86502361d724afc40707b210cc218809d0b0e0362432c865001520d6203883492bb13bc3dd495b8b5a01644acc4b9128a14523ffc44b049902c6058854308961ffc05882a108d20b0c251890892af122424a854305851ffe0588543043a02c415088bb12ae1af43ff86b892af254445dc57f117502c622580b092ab20fc35c49538d6e1d0c36040a981520a02012c707004a1bba4a8c6bd07c61ae247bc30f11ed253e0b180ea8eeb0c3c3ba494d8d3a07dc36a494b861e10141ea48ef89760b3447785148a470f5c1ed840f0fe505c629181710a3d252604a804a925f002404b892e8f2713bc2bb45f58f2617d20f9c1f30e69242e219858710fd2176005888f004a18ca0b4c045012e015c0b44731908a19922d9c85d0d1103fe2d980fe888b06fc41c817881631cc43618445016211a448549458972069425f49418342119a058c6eb080e1d0448d83d507ae0bc4177830b0866030c0588895125f24e40254445888a1b22485c2a1121118460ac894100ad111649787310d86111430884ab05de0bac15088210822242c4a28397129224f42f149498822141c49384b900ae251e1e98076928b0b14126804707b612e428388949287141c4204941823603aa49ec009127924fe4938056927b07fc00585e1127700542628666925f24bc36445b9820203aa08cc5b9023124be23c8393125d16fe2df85669273141c0ac84ba926f026c02a49358e260944392492f8d861114308873109560bac177882108f20af410e846907aa0f5c2bd84e50a0e12dc49780950136012c02a8933820224c6075811308aa1b02497c39505d1184624c88230c22220c160891b09721934023850301962252323c809104600842088569047612ec0d081be888b1b0c39884ad0c220a84234854b0d7e22dc2df84448c23208c30882c5049a012425f887902c6191a1cac77b072924b6285812308cd24ae2bd892907a91c0e20b82a1049a0f542038917087e1c0a494c3530fe5249e0b184ba9243057425f47318e621b220e8c8790616016c48f83d7081201dc49381d0923f025404d892700951e6e1ea891f07b51cc648586c309de08743cd821d0d86248417882ef0e6213bc25c88fd049a10441e9854b072e092c06e80c10f7601dc43185d8924f218c02a492581ba0302491c21b03d1248636184ef110612e248fc0cb0165247604d80089237220c160833307a924660e4853a920b103c20888f0912b00240504731880e160c21886eb87e218421cac13d03dd0d1e38986eb0e0620fa153c12d0d590876225834707260a9c4828395112a0a6c398834706660b1c25184a9043a1c8a48ac40506b50876009826d04be243c0ea83dd016e088410e804b031215140864913801618ba485c33307260b12398c44b0e6106760d1819d03111cc61538905072a225414c829b068e0ccc485891307e20adc1c084ab122a1c8a1cac29b097e215c398822107ba03341ca49178dde20fc390491584da0034207850906b5244e1a3890b07be0a842348911882e10fc375883f0e25243e136840f0019242e4858393068d24360af84be92170a9c482829b053221ac485890d07ba08843a78722921b0a9c482829b053221ac48580cd0e46215c39884f10019242e136826f001a103c27d835a92131c5412887268b5f1c2c39486d50b5e1a72483c49f094e0b0244ac0cd112924161a38393120920862078505104124161a3890388961842480c85702be12ec25f830f0a2923fe41f8632854f112c15348f9879a12e41ac85148c8b0044188864491e70fd402548ef81d6015a41fc3a3070d0a9e1a386c3107e03341e688ef054e)) (q (ReplayFast.packedGroup 6 0xc2c1f9833892230c2c19c47e188d20a843f0824c920f0abc266843e87870fc41e148ff818621fa47cc71f0e0e214c28f48f187ba02dc0f148eb816e0f72082c1050d91233e07488ae889311241264105888e0412405c66f0f511ce61f1870a8c3f198c1eb452b84d61f8a24fc3150be504ce24e849f020a14ac2a3844d0a92187c136826b04de04cc46d82e9119e103c39c80ea8c3f007447e840f0822187c475800b10ca1fe40b0880b0b0a08ac04c825291d7103c16e841111f223c42c287f911d600342f748f184a60264115816b034207bc1ff88f091f3088c112816b013e0f4c479c29f00ad187e20782dd08220ffc44c809f07a60a7c2f7861f11e3148c35848db91d61d92467c3b705d11f8e136877584de0ba21dbc3b70e7d14ae0828547089a152429586eb0fc6161441787750fff09ac35647e38dd61fe42a987e3105e097c47e83cf082208ac005816a8fc7154c3ba826b04de217c3f14553881e154a3f1c7f902d617fc114862f079e154c0064775844a0f3c47e452b80920a9c203858311fa15c43fc826b04de14ac27d87e307f61456006862e859f09a4133800a820b00743ff8723020a233c30782cf0eea236c42b80cd0eb904162d68167118e0c2c18784bb020a012c28a809910ae20d246dc77512b20c441e6830b12ee25d2167c09f10da1d941ee890106160b3c02548cf86220a7c25c835712b1231e2d6816701d60c3c25d81a90a2922e62a4869c90fb0f5c1ea80990612012a436c09f0eca226411283dd0cc61bac05f886b86520ff2434c09d1063226441842f58dd60bd2418c00304490bd621b82f508690b4616880588fff127439180610b821d7438e86e50ffe0ffc20483a70e151ffe03085c10eba02743f788c707ae089444c80bf0f751fbe13486b28cbf002432f47c78d261bae1f988f28b83215c279845a80c30c3c030457990ee08aa1d6c7290e3a0ffc1d643b7861a0162178c30d00190a9e02485c0843b0a9c1d983b6839b073402540b18306094a00ec24d0162007419983930dd502c610e824d01620bc4404857b1252142430b801d07be15e41c982a112aa1c822bcc3dd08970274478435b801a02741ee424d8f8e112c058821d049a0bc445d847885e31fbc364424d8f8e112c00e8333058a004416382f110d6093405883df054211a423c83dd07ea1ffc1ad80a1018610e42c1895512690d6e10e801d06661f1c22582c5016211e444387ff07ea012c12683dd07be0a84234809d121a24441ad85830af200323ffc01d06661f1c22582c5016211e41fa824d07ba004416382f110d61fbc050805d018610e4391870912b11fbe00e83330f8e112c058847907ea012c126890d0e451f7e32f800b11fd0d6e27d85770a620d6a375c489092a0b1a24dc17b097d045e3378226816302c4208840f093600741e68333054211a43ef844b058a00344a287d08163126c058801d0666087422586eb10f61f7c16282c707fa004c24a804511f205ac08b86c88fbf150c05846eb889600741e686eb0f822514391449b803a02c424d833309461f7a058c7c7016200741ef82a1122d02c6058801d079a0a843ba89450f8200343e3872b082220c23e3c393003902c600e821d01620ccc3e381ad879e2264331401d803a0a6c0d683d48fbf150c16347c1880a102400641ad803a0a6c0d681d1054211a422587d08e07154433846e98ffe1c1a161c22303320a3a15ac6830d321f7c37741ad803a0a6c15a81ad0946126c00882c3058e0d1e023887c856b06b400e829b03a221e415a87228587150c0d642b5881e191c00641ad803a0a6c0d683d4854f1b5c1dd86e8835b007414d81ad03a21b0a0d6c01d0536074443c829908d20b0c207800d089606b438182b70956070649684b0835b007414d83db01320744161840710f2103c0068299043a13f40d682a708cd06b622583ff054211a40d6834701da070415a85230e4107060258157038606242cc854c835b112c27e82b7057212bc02581c102ae06b409086ac8db708f42a6455f82ae088a1dbc3b70db5148e36f871710da1e0a193c157028a0622161c01d05361c8c0e8c87911ee2514006405191b6233a00ec051003a0f542258326803b02c429181d110b621e4028801d043a25b42af840f0016191c22589570aa221a42a18183058612a408846478afa1fe22afc1d10e45148e0e880b1043a148c45c855f12c9148e42d85f310f21c8c20785ef0a1a002a0e8c1d1016225bc2258051064f150c12641d1816208740e883d5064e19a20e8c21d0162201c02882a103a222ec4af85430fdd074610e80b1100e25ca028c5230c8e02c410e892b0896074402882a112de0c9c3e0897712be206a028c6470896074410e80b10a4624ac3e082a100a217cc40d4051843a02c4028892a83a302c4291897103a2241c193896e83a325c410e80b10a4624ac3e0844b0c8e007425782ef03a11f062d683d310690746150896f064e07444af87c083a325bc1e9822b02be059425b804b048202ec3e081d111d525c629180b1043a201c4958523016208744b8497792de0f4c41a822b02be012c05d80770c1d25d6028895892e323dc4b8897380a225a24b8c4ef0822257c25c892707a61e84317496f87b6087c25f495f8822027c07b88ea9257148c32380b1043a0a841ea83d70d260c9c187815f0896) (q (ReplayFast.packedGroup 6 0x1adc15686be87df01e40694219875a011c05b80bf0cd203dc3d0826f12ed042e1ff81f50f9e223a027c1b1054e000427784a702160fbc05e80bf00c212ec25c804f079a079410c88fd106e18e2085c4a7054e000408583ef008e02dc05f89790f4208621f7c2a712ba00021d6c2a712b90e764228635052e1dcc2e941b1800213bc0d8418d89d211540c6852085eb057c109874f0c1d084e0af85fe820b027c02c40ad8132207c301403d860e0c2416f403186fa0be2000c105006212b423487290e3a1c5439384c500021c2c056803d0d3a03cc37983bf0e9203b436487e10e46084c17a860f013e0e74337830b0c990e7604f85ff044a068c0af825d0cc6236a17ac311053e0b241cd845307fe1394121c63b12d9084e0b380eb023a1aca079c4c507c60ecc078838903b6159a01ec70b0e4e1c54394821313320f8c1d980f10d9203b41c4823d007902b6000870b00621c9c0828715098a1c7431486750e5212ac17084690daa02b434e894d04661d2407e89090fc2010c1ef83e307ce0fa40ef86f30b4a1d4403c85c907320ac41ce82950b5e0e6c22b8193080102b6000870b00621c9c08287150e5212b42348999077e03c407683e30712235403c822d03ca022610486b28077080c36a4001883a00c439381050e2a131438e8729095611a448487990fc2000434e80fd0d9202b40fe83850de60fc41e0839900f221dc0ef822d0485000608287150e3a00c4393879901da1ca4256800104260ebc39186c9047a07942a580790de60e241ef894b007610243ae86b304b611c201dc7650d2601140444001820a1c5438e80310e4e1e6420e84c50c5219d439484ab05c211a436a858f0a961bcc1d189070ee6080c01d82f507360eb430a80f300010eb62d087510b2e174427483670a3d0bd620e83ff075a05b43b880d105e900ee1f6803a875b16842da8402870b23142b187d8815b1a7431486750daa2534119804303be0c7c056838507dd0b0e2a58876811f059c07540318062023c25383ad0dc900c601886c8840f152c34e4031820a12bc1708685011e0ffc38a87290c5219d42348031040e1c2c16183830a961a7407d81fb1162133426784430fd607b419fc07b10210b0e04781050e2a1c7439484690de60f8c3f0872305861a740fd87ac858708f432782c30132027c0a089871312183a161c23d04871ea4359420780620414257808f080a10242c683770eba090c34287150e3a081c1b5869c84870724261872309e6211a103c40508121d7412d823d040e0b0a018c105095e0b84342808f07fe1c5438e87290c5219d428c84690daa1f8414b82430e160efc3e780d707ce0fa421487510ba200c419f866484871ca438a86850daa0804121859107820e642a580790faa1a722c8c40508121d74394851908d21bcc4218723126a16c42cc85908b631c543428729040218a433a869d0fca01041c287948b2324d40b282290f5e0f4c04c884084871014204875d079a0fd437588410e45023e04786c8840f081c359414384b21aca047c243011e1c8c3b289970c0e19bc30784d512fd023e121808f0de6198c391823f09ae057c4bd8738811f0f7c0a1869d0486041438a8729011e08fc375870b0f5a07ec34284a70b621b92047c3df0286090c08287150e3a11a42c8870b0fc21c8c3d686b304b21ea440380b7013e261c04747ad8e2a1ca41d9869d0f961b942538685116203ec2b081dc8e731eb41144143848608f44cd82430e461acc11e825902861ea44038337013e25ec307410b8216039c4ba4591932a1c8a121c1050e2a1c7443586c9045a1c8c394873912da135c0c1817f048625ec34e894d133a1ca4391896d09ae25ec02483f10b22077c0ee807901f61a1425387ad07ba0c3c1bc853b09ca13cc3d1875d00ee044c48180548f5b0f4404f89210c1d1ce611687230e521bcc3d6899f0986061c2b387c70e71267e3918607133b1d943078167131202743f7822a8f5b08b439183df017e05044bd899d0b320ca42d687ad0c1d267634e894d0b62077437280fb094e1a12435c6c910d6266e4cb87229333152c37949978eca181c3078167100e08a4064809902822622435c6d50e521c8c36483df0c5219d428c89950e1621ac19b84d7028225b405b86f30766010434e87af096a0f72435c99512f621ac4c489970c1e0c3c3d6486b813a21ac30f815f045121ae04e822902ce183c03b83dd017a21aa4cbc9890eba183c0b285fe932b0fd43758141132a057c27884f30eba0274114499582be25ec43185ff0c1d264e30180991323068c1124841828213cc42042918cde096c148498f84b2256249ac37512692626030898900152636076803c8eaf004c3ab498b8c6207d44c4c4f3124d261e188829f0f9206524c2c10102ba06224c1c3110c75260604d8061112925fe18585ac92fb18cc1f1862c92f70c4403085c106b525e60258599017a07924bbc06105d125d63d7830b097d1ebe3d7804a92e71704005492b86ea24aa4b8c09d1132187a4b7c1ed056125b6331869292cb1a24458867c92b319bc334495789aa0c2c1b982bd07ee0ce213fc06700d209fa4aac5bb0cc51cc600486548ccb0cec22945cf8676173a32ec7310cba0ecc33241cd8282073249ac4d5003a24aa191c5990cd1091e191843e8287091c12c81430446057c025492b89aa) (ReplayFast.packedGroup 6 0x10435c406f8a8e009e013800100de03542f18721036317040a0809901ed0356013800100de029e1ce86b080f70c3c03d88eb0e810216187824280f70504030406f804e1b1a027c4fd0ae5009e027870f000201bc2c28027080e17c402786ac804f01bc00080270e56013c23485850a321c5c336861d0dde1c1c374802505c6241c1c482ad094e1dcc341829700f60ffc21380a7084901ee2f886ac804f00040378585009e11a438b8027080e0f0c04286de804f013c38783830a3211a438383a901aa12bc170854b0e2e1a0c14b861d0cda1a6440c81fb01f622c403d8027099a1d4401b85dd0b960ac414a877309d6114a06ac00100de161402784690e2e129c36f874309ca01b4361406f800201bc06a8407060503560d884a705c20354234872b009e146419183ff049106c602782e301ab152c000804f08d208640d883ff080e1cac0e684a701a907ce005800d0bc1035633c865d0e1e1c5c34c861d0da61c1c377868301f6035401387730d1607ca1cec26b11f906c603781b1000223f4136826b04de154c174433f80161452171c70f0e2e1c1c37786df0a460b2c15682e3083e245a10cc0010646101c234804f039a129c1c182e106460ffc10c4323800201bc181c04f033a13ec29588fc839b00040d8806f009e073420784110d5a09fe135865a839b11a4000806f009e1c5c36f874309ca06720d8c04f0a320004234858303620ffc0e6854b0e56148c17084a704931c3c38b86d30e0e1bbc34186e9120e0e741c441cd800206c41ff8583009e14640e6872b0cba1a6430e86d30dde1ba402041cd800206c42b683ff0b06013c2348383039a0b8425382198cf21c3c38b86990cda1874383868310320a5c3f380fb075207b4266833e839b12bc0a486ac838f09fc32b41b1800201bc0278529033b23d435641458d821e0c35b410d89ca13f40ff800b001200343a185e8810b1f143a1406f8d86013e00084ef010a14b4027806f000205a42b8840f0606190a027c08509ae0004086804f080e1f1a027c001010a14b40868141013203dc27784c3009e14640a2872b0ae2103c208819d12be00340fa8873001625f4021419d8822103c1ef882f079a08943b4826d121e06c20a2c0850282043404c800109de135c261804f08d20fe44b6874107b60ffc208895f0622058c439800b028a178425387e70ca9058e13681b500ad051644781ff00160e9c2f4410d810a0004277852d0986013c2b883ff080e02b425380dd92ca1afa056c2190d6d02160428163000213bc042858502d2037405687410c86040e2c28302815b00042c2832309de05a44c483f107f207341d6836f007205a42f8857704c61914041408581ba00042778085020602b4253810d03a215c41ff8411080e257c4c4841c821b13bc1f8866307ee0eb40e5853a8207000402780dd010a040c0a28411080e103c19184ef038e129c3218989021a092c0e88057033a10a44ae419d849613bc0ce8572838f12bc1bc853b038e190a0a2c4ef0071040e00082c5010b037400e804f000213bc2c185310806092c08184af08e2103c208856d1312133c0e889110c86015c0a2804b010a05661e58398828b14cc12481590289133e208840f0cc60f344a1844288e30004027858308061af434486b503ee23f412a80d704f9110e004800d0bb110a604b8085124909260ac82488207013c20184a70205100e000858301ba13bc05684a708060ffc208898912aa257c0e8841d8bd218b41d385e4880713bc4b6851d02be12f448c830f04d61dd2056c0dd009e000433c80ad0cc61a4c4af81d10e8210444c589890bce17842ef82330fb50eb6162840f06f10c8e023804912b90b16277857084331af41d386c083a30c440e841b18012171c2f386330c6216dc020416380de0002081c8b70d12014c35a40dd809e1532060c0090bb102b600084ef0b75020e004862e809f152c000804f0a5a020c277816911d215cc2a9826305d1020e00081b109de013c296872b09aa135c0a0852f098602b4253821902c6100c11680830026040c16d88210ae615c42088153129d020e04185730ae218e420880dd01820f4c260408381061e6c18885d882c7135c29684ef0ae615c42a98411079a13040b186388433129c277809906461ebc07b816704de15c42a983ff121e042e00481ff0f0617a2056c469000206c4277804f0a5a135426b852f095e0b84056810b075a004c162803307920862201c9510acd0eb601983c9075a0c4426086390ae50eb6162821985f21d0416f410b89de0f7c34f83630ae615c42a9876b04e6042a056c4d509ae0504277824501320c8c3d780f702ce02b4137851907be15c42a983ff121e239c0fa800903fe223c21286330bc2177c3ef838906320e720b4c265082215da027c04f000213bc10c83ad008e01143ab84bb08061764041816900ee1762201c9890822247c1eb43ad800225740008219009e13bc4318061097224e418885d91302002420883d68433013c00084ef0432011c022824501320c8c3d780f70f4209bc25c816711b60c443174219800213bc4ae815f0f71013e0d8800109de013c1538585043212ec25c83cd0aee18e413289888433097c2bb83cf0e79013e0d88001009e1ae41d68047016e02fc33480f700c209bc42f800d001218ca027c1b107be00040278219107e))))) (q (q (q (ReplayFast.packedGroup 6 0x135627486b2885310a426a4515841e018a275c8cb05d113a610787a4849f151412744d58aa610f621e8400828b03dc005885f0289133e0a6804a8997138c1a08752880304f43d982e880cf08cc27480670086146c26584c9084a1d4420044cd913205aa257c23310a9129e04c822a887b10441378574849f150421e854f07de093c34e869901ee11c4439839d84de05120b1c39d028a07cc07bc163013e03da0a2c09d106a05121cec26d10be09bc006839c828b016c2088145090b0c441ad41638a0e05940b18311098111c620788cb061e141439f83dd054e0d0411084bc849f10f4127870b0de61b5438a872707c608cc46a424f887a1214238824f082e22441f1847f80861b4a238c4850a9e0fbc238861b0da611fc0fa44a18e2e11fc0ff4485887a153c1f786ef08fe1214127c741049e12761538340890b11c4201447f84da141c22d4471882211321dcc64f11320ee403b443d869610f437988fb0e15113602d809d07ae0f74194882f054e0ff411480bd0f16113418a801302d51136188816700a910f61a5854f07de191c2be8553089a104421e8402889b15f43238575090a217c13788ac87df1b1c1ec834a80370cec00d43d987b20fbc20386c88893162c10b81cf104a10640668812888f14f43fd8536887b186c0fa430184c60c02214c263009d100e004800d0805013e2be804e883b0024006800b0bd1100e005863286630cc41be43ef8d72254442886bc87cb160c162408181020f941c443d986421b1a00dc01b07dd043e04d83d880cb019408743cb819a0f2a189c4ff0afe15c4203840b0ae603340a98467037e068c260885706560c4a1f7c8450ba500c6014803087b3093c497406580ca184a0c6c46b031908662fe82188797016c3c243c9896a1812003c167000d0836006820c80f7103c03d43c788ee03c21d6c1f711c1058e283816285df103417743a992be1d921c0c6450c0d0dae066890e80d3061c21e401f9102007a033c06700d20a0214bc4e911c61152030c4d300c1052e21b887f07b1036614b857a817316241e2855d0b120ddc21c843101721bac06c805d00b6052c29f853d09ae145a190c6c906d60c84361436b8a8a1ae435a861b0d110c361e3855c86071a5c34786950c4a1a32179c7cb0dc9010636080410a8201042a1869f0d9201041798303061a0dac45d857f04aa15c41c084a90d8a19f435a88a30d110e06139827107021c3c282876b106e0e7600485e08703139423786b686d71afc36284c512a21ad4021868886c30dac3424341866e138a0e9c1d3052500c6016805900610c8e005889e83e700240f943218b0215d42b8826304ca1414321430d8b0217c2181c0410d86121436442f38a8a01020eac3f3060e0f520b4c1d502d1010602086c685cf0d4c18a429780ba22f2144c2710af50a1e02e8011061a02841ee424b86c20d042124247863e091a020c0410d8508761ab8353053e01620eac05d00b614420c4c5870be1010610e8041004e000414382e7088e11342a482890a0e190c12682ef03aa092c0c484b7119e0f5414b864503de1a7a177c58706410b9e282830f05c707ec37583d4850f0a24020846909420a1a14bc3dd124224da144c0010082111c127821d0a8e15ec25c885706160c4400086430f22247c12683d710c61a8c1ef805507de01da127c505104d0936375862307a90876361824d0082112401380010a0a0a24250821d08fe093c16f83c90ce5093e30382a7049d0a261268469050f13944a9424f8622181c4788756849b0004013817b0d3d0926493892f00ad090e1c082db104108762a380408433194c46641fb861e18ea0bdc8330af504ce18786408083000402085750ae206ac0998643029309cc34f41338a0a1b0a020c001004e12b4020856b02921a7a059c13b02f6093a020c001016601042bd869f0f2209c432140b3804e02cc099859304f211a436086bd0d7225441d985bf117e07ea106c009001622942f041fb89ca1afc2fe86c50ca61af435c8799098e03cc0e6c173119906c605588cc829b0c2c3b140b381661b0a0a3c2650af504ce0138041095a000423481330af50346131857a8167010401384ab095a00040d8858707e20f5418580d107e20f54303877d096612dc00e80b30c46026c2a58055049604040758147130903463be80d1019215ea068c3c107e202cc2a5824d05de0bcc2bd860109c610cc12a815303020614068814d03e209f435a41b18002009c25680410b2611a4099820d0d3d04ce2c9826304ca0a24143800d001204f400585e10052005444680f08083010436140b387e21df41e080b30731010601380010a0a0c3c0208641014f0cdc1ea4041861e000428284b8804f0004013849d00821c6c37180a707fe101c33d8782814f010400080a70d8e0106013849d0002010409983ff081e104420385470362148a085c00b001a042a0d8c49d09a606c44b9800d111e00240ff863305ce17a2099c027008200041ce81cd043207ec09985270fc615da10cc001004e01041ce81cd0aa607ee2968132839b13bc269851d12f612ec030816705d20516137886d00a901060008041080e009c24e83ff0e5e0512037c3ff0159010600088fd0002010403740d586520f72037c57109de1b0a020c001004e160c2c2806f093a087428c85490bda25442fe86530d6a) (ReplayFast.packedGroup 6 0x213434240d5813e03543b240bd800e02f424780df05ca004c31082bb00ba13dc02881e108be04ac1a482770b1614f4142830c860720bc1eb42f3808e20b2172c007017a123c15d84f70162117c1ee82d702090aee05e80df000e123c15d4253854e0ff40b580bf0bfd04761878252817b02f408e872284a714043b4411d800e1504411830f093a0f5206ac0d507f502f606f80bd023a097412d800a823b1c8c00382e50912125c05e80070a8a0474005891504a6008a172c0df000e0aee108825d023b151422640bd81be001c08e825d04b6084405e88e4823b0aec39180bd800e125424480df017a027404f8221023a181c24e874e817b001c24a83dd07ae0ca418883fd017a1e2c02a811c8577037c00382110a8a10f2108c0b902a619ac23041b5817a1e2a0a5c1ab0a25037e0a5886d000e123c06f84f708be0b5c02c81b50e45037e003848f01be08443108869001508462c5886d000e123c15d802b05b60a9c19680b9001a0b4c0e484f9088d037e003848f04221884005809d044a033c05f83d6819f037c067421190da001c24782bb00560b6c108829d06b60f7427c809908c20ff40cd8337065e14e2015c02b005a119216dc3d507ae027405c829d00590aee436812709da05040bc80990efd08461538007091e119422f84f9059a05ac04e8545105e089a0a5c007029608442a082da856b1544147429388f2087616b873a84231c8c0a58007042221b42748293093a049c011849504390a4e244812709b225620a5c211000e1d940a58293056a21741ea805f06a602c4183834f0f86125c33785db08cd08461088541000e0aec16dc723093a208a15dc00704220a4c39142b580be017417883d485271d942808607036a0162108c541000e1514436844d052612540a5849d105e049c11188e50422058417242938a82052c24e82930e45052e0a58722824f21b42748023001a002c0168126852721b400384e900460876006811c8423119422f81a90a25052e436800709d2181c08e8495024e00b4094c1b50a06002a093c75f0889047616c84450a061d72074c461025203a44b584628213119c22280e912d5036e369864b056902e623282cd08bd02c61a9834f08bd0146230835708c9001e06d80070afe101c45d832104da09bc02885530801014600380db080e0c8445d857f0ae2229c02883c50a560db41a9843911fe0f72028c0070a82151406d84070afe0c8445d88a7080e15c4272826f0a5614141a9834d082e052c20183df00860c0a003c54f06960f6426a86b301b602c420280070b1201441e284a306ee157433b82ba80a302c41ff805081631acc06d8541000e02e40588109023a0f7c179411d86e2017c2c483d5073e0d4c3ac40b9894602e2084c54101b60e443ae826710da20c4003858905ba07a447f8559087210d40f7837507a2049c163829f005502c606d8391000e16242a084a5017208441b880b1013e23fc21b878107e61bac08e82c70396087429e40b187ae0f7437581cb0bf1001e06d80070e46150420484050eba15140848165016215ac2a688d9052502c6111822b01320f3c1e9824f0abd001e39185410a8a036c0038251016214542a681ab0527138c0c3864107920bfa058c251106221b404c86690a3a093c05888c70c1d094602483f30d25001e06d8007078a15041a5839105b60a4c1b6894b061e0fcc3758641120219ac26182510e3a0d8438a425189520bdc150871d0e4e1c54235825085b7036c1c88545106202643c782db12960c3c1f986eb0cd2093c48642db8eba059422d8223059a129a003c6f3000e0ffc293410984ce196422d40078e46036c2a0854509be001c16d82dd0a2e181a003c591000e15ac28a854d058e05942718185030e18f443385ff0c5d001e436853f0a36001c40381b50a2e0b3408445918b2215ac28a854d058e05942718185030e18f42ff86108b2321b429f851b000e059c0da86eb0a2e0b342dc44df81b615042a28391000e0fd4375815f0a2e0a4c26f886d049e02c428e88ee8a2f0fcc28b458f913a093c111456b87e60c2c4b188d904ee068c260455f8be607444ad451584ee102404e88c90a2a09322a6c857120209dc37584090d2514fe20484e8894f21b402f851d00ae042643281090743129c05842b5856a1c3a179c6f307420bcc38a44038da21b2c23786ce83f31cc40f9840303f221ca29dc55f009514be375887c89a7134c2e0452982be078c25f45278e3a0e843c186e4842308443c0815303d1145e09984e50a2d137e3758213100e146a003c76507aa252c349851b0016001c26f8183118d147618886070dd601a4486451b8c1e0c4430383f3058e190431e821d05b9145e38e86e508de1c5228ac90102be01a411444e9890a0274436883500a9121602d805d09090e4604e805b04d20e42238c25f0ae910f602e844c865b017402d809d00aa0d6c0b58329022d0bfe4c8822885fb0bfc17e832d06f910a61ee85f707ad02ee05d808a8527099c134875c8223060c0884253830a0442127c18704a508560c384ca82d3060c26f40db849e036c2c5854f07de10a427440db849e153c1f7843d09d2160412f857502d215cc20782cd0a2214540cf86a30d4e036c1f1821481b7160412f828f0526090406d443d8a82093c2a783ef09d2160423880f7087913a6127854f07de)) (q (ReplayFast.packedGroup 6 0x1ab407288f504d614244b884008107103c20884070a8e020c27a819b08c616142b6854b01f2042411582230132093c17983790a71022e33183f7079e055c0e183790116089a041c411081e03a4075808281d303a412f840706fe104426e80b1024e014407c83390cde088a074c25f0359020e2a1840f082203a420385930336142c09380828163103c20880b083371fdc23140d98a1203620c1c4f50ea905fe13888ec8297226c17e4127881e1044006411d881e141404241118012003401440cf881e1e7a063c2610f2d02ee28183a4816f140409940b185b202e2028c0b1053a02e2015c5030981008e1ee83d5016e0a1a00ac01500461044137809d114e22ec1128303048a033a011c015000e014405d802b04d604740638011013e0444112840f0802079c07b820b0045047613587dc818f0054028802b04d6001c063811d081e10040f3855b0ce1031e028802b002a001c063840f01d71004285862a80a30054003858104be229c338840f080100ae00a800700a2103c0158495002603ac004826d0e05004e009800b05b2142c41c40eb802a0144003802b092e1224207812701ee151406d402b802a0144207800701d200ac004826d01d503a6005885f0a1603a2015c541002a014420780070056142c07b84610a8a048c06d402b801a00aa094c50b00ae0b4c22f40518176005400380e50222014408e800b0aa21e7a08ec007091202ec0888007002a039408e8127801a06fc27f85ee823b001c14980588223001c00a80e5001e027c3b2800907ba0c3c183825281cb09b430b40518a821514063800b000e014408f811d01b5031e00a8007005602f41088617001902f628482d708bd02ee00a88bb000e101c2bf879f0a55022e034853880470bcc417849e802b022c05d8409000e008c24780150892033404e805b0a1e1c8c276883511a502ee003808b0046123c05e80150b16106405e80bb0016049a05dc4f90392182440a842f0521008e0458023019a02740038015018e016c05d8497113215442ab81d2817715040458023081201741ff80bb01ca0b6414e887907be052a072c08b0046102405d884f002a143c066809d01ca20d4003805b08be1194097880f022201543d58077096e01e443c83df07110446188829f025221e205dc08b00460054066809d01ca20d439e811100aa01dc05d864e82971c2c393859b0dc904a619982c6822303941888023000e005443c809d05a60a7c199880b0d6503960458023019a027402d8015000e060c02d805d0a26004c07288a901d1008e391808b000e044409484890046052c08e800a8297001c04580150e460444094848900461d742448023092e259c1a88359104607ec09784c10c92132c12c820f043e0ad2094c0bd083104460038545080a044424b8489004607e2088c405042202e409484050296049a06fc3d30612045a00ac08b000e005424780bd01be004c310800b08120274066864f106a151441782f30f7d037e003808b002a123c05e854501be13b442c80e70f760264088840904a10446108814b08c5037e003808b002a0f2c2478545017a084406f802b001203ae07c87aa81bf123c05e8211001a106427c80f9021216242a0858f0a6d02f61aa835908bd00560458015017a027406688350e4502f6003808b017a151400a854101d6125424b801300162454011811105b2037a075c0eb00b6027406688350a2603a2075c211001624540b08023074203aa00ac0070a8a02f4045817f08d2125c244819f0336008c00a809d042601541888879093a12e400e84590c790056004800d0029066e0cd819f800e05fc244849708d202f40458723033e008e011850302ca13041e9821505fd067e20487c1001200560fa81bf0e620054272820d0f9905fe0bf80bd011610640cf817f000e1514045809d04a30334109802b062221e44178224842703341dc419f82fe066e045887b000e02f404588e5013a03340c1c4cd045505fe00380bd0116102405c8211024e1c8c0a5c50302ca13043d583110059049e20487c1001200aa084c19f0336118207cc1a1034a118205ec007017a047439140bd800e1514045835506b2212c22f8351080a017c02e80bd1046190424e833511b6087407c40bd880a017c02e84dd003a087407c88db054e20bc0b585fe811702f4003808b0e460c3c28082e2811702f4003808b091e042409380130c42002c04e8428824f02f4003808b091e042406a802b0a5e049c0bf835b053a052a0bfc48f00b6055c10882228297049c003808b091e02e404e87ef0449049e003808b091e02f408480d505b600ac297858902fe01a429b84f9001a02743f78830821313b43e380e782be135c25d40e58026003c02d825d0a26042206fc0e501ce037c23340eb81ca039c23080df8296088a045c08b0e4503160f786ac8117001c05e808b01be125407587c70aa215541bd80c5001624540c2802281d713a409440df8116059c05e80070f8e0d2c09382550422097404e8229045a060c075811f01bd049e2748127030a2452045c007050a122424b80bd04a21f1c2a2808b04260aec28181f884271d94109800900d2008a15dc17906221902045c7c7008a15140454285817a001c12887c70a8a0114142808b890a0154045878a850b084443681270056136c188800d0a06190206fc7270daa) (q (ReplayFast.packedGroup 6 0xf42858711034a15bc11583d30a16105c208840f059a1394250845305920a7c02b883b01da11040f786a8807b00f42078411017a002407c86c2817b104420780bd01bf049c04240bd807a1b0c2a1826d017a15ca06ec29d0ef1034618f8319084900f601e86c2810f09c40f4877b04350196256803305f500f6208840f0802152c068826d007a19bc031c9930a7500f613680630046012415e806507b60c2401e81c9045608b40b080570d321ccc0fe81de80cb09b4068804900ca008c15e84dd0822103c1e9809f010e0a7c4b08056810f0af419c804705da021c1cc40d18a86020e13685930ae5018e1368411081e008c2a185730b26020c06883150cde018a068c5930092019448a8057013e1eac17f81a105061ab2041c2b705a6119c14f81a101bd018e2f981c500ad008e2a1802300c61b1a037c50701a21d2a031c02300c6150c07b811d00a30e7432f402380de018c01183e50a8e01bc011806307e21d043be808300a20e74064857b09ca1b0435b846f0d7d020e2a5802307e2018c3a0808303f2150c028806f00460fc41ea877d010600d4031860709560c2c3a0857b02a60374124864281bb130c2718181030a053c06e40838046018c1f8874102ed008e2a58063004613bc03780830af502b630383d507ae0c2c04a8141123d020e031802309de01442a1802701ce151c056805d00de09940648273028e1cb404140ad80c6008c03d806300de008c07384ef00a215ec2b886010b0a190c12a827110ae1cb426186bd015a1ad4021842104f9051e1ee861f10ea135c0e5853881cf018c037806789de039c4b640238a96083c01180670d6e139423785470d7d019e028802309ca1b74382871909020d9428f84c50a8e1c32011c20f0046150c033806f041a05ec0a382e8804701bc03180510e820c3c01183f70485019e10786b70a860144037820d0b26018c0338505042607cc2728742842707fc3fa86aa80cf083c2a18593041a01bc028817b0aee1cb412a82750cf603241eb83df0bea1adc35581f30d4e1b1434486b50e860eb4033420f80c608341078505073a1002107c54300de1fc2106c20d00de018c28380d0841b150c031806f0a0e1d2a105c6670d5105de07b8400821712f40bb853880df150c203867b00a2018c085806e83f3141c321410b8822103c1ff80f7021507ce23984750dc1074e13581f280c71b0c3ff805100c6074a0f9c8f5113213f427d81e7813a10020e9c5470af6139438b86df08de1c3a086c58508e1022e36184fd04da15ea031c06300a2150c013810d120a1b0c203840f09fa09b404541c391d20ba2086c6c30a861c840318411081e0144086858504be1fe42b981ff083a1394165847508a504360e9885b0f3a17cc2a3854b01320a8403180510a86009c2038411081e04340f3837900960b0409381c30a72130c38b86670e1d079e15c82f3038a17ba0e9c547080e150c2a5806300a2009c20782dd08221ab413f84010ad207cc1bc81e7008a070c0e941f380920bcc0e441e7881e012c27080990a7214d41ed856d062a08ac0cc81268393103c20881c504da0bfc04f81c8821b13f408681f308da07fa0e9c4470a7215b412787468393089411183d311e605aa0e2c00b02c2217c11140638a8e1b0c2a184070cf60ffc03183df0e6e214c21240638a8601440e2806309ca1c44203841711f10716208840f06d609b442f88aa80c7150c02887110ae6018c0e0c2a10fa1018e208840f00c604be09388d6810b002c2f740638a86101c2c984dd00a20dfc20782dd010a04bc17f822b0516068403186ac825f0f4c04f833900ae19bc2864085853e0f4c184866f0449020e06e86870ac217ac0ee4051810a01441f884070efa1d04303880901920b640a9823a80a3151c04284ff0106014440485710702055c03d82d90476117c0a981a7092614b406482730976187c0ae812e82af055c0cdc4ff0ae220242a1866303f602c42c98265037d055e40484ff0e820f5c0ab80c9037d014604284ff0106150c2078411023e00e40cd8051033f13fc0cf831105b208ec0a981a1004214b425d419f80561c240d180208337103c2088013010a13fc01c811f0106150c0cd82d900220c441a382ba8337070405c41598af6036410841578a8602c628586170ae2098c2c940518162014422f879b05320562091c50b074902163618083810613fc07b811f010a202413781be823f103c20881be81d303b42204083810603a208ac21d0019020e20784110106100407cc26d0359020e208840f002603e427a8083037e1fe402b8585013e17cc17f83150a960bca041c0f9010613d41b581270f1214cc2968531022a0f4c14e89410455045600e829f07b60ce422e8099103a012a07cc547010603e426e801c81f3020c2a184b101f2039408a83f10efa0f543b2809d05e217bc009811f0a12234208ac54301f204543f8850901aa10a404e80130bdd045607c80e5043a0034084c26f10d103e62a3840f0106150c25880f9116a007408a892d024d03e6208840f0802020c2a184b1081e142c09180f905b2119a07cc543080e09b433880bd010612c4285837f125a0a741ed809909ba164c19c866f038a0c9c02540bd8cc60fdc1e78157022e164a041c0830a8e03e4072891b110602f41ad40f98106103c20880eb916602e2041c08301d3) (ReplayFast.packedGroup 6 0x2405880e50d86185c0d3805b00be00cc2eb819e803b167439a85cb003e20fc20f817107c10026208840f0012004e2008642801300240098031000a001c00e80210a0e04b42a88460803b001400385070822103c0d381a3042208ec26084950bf5004e004801d000a1cac1ff801301ee1af2018c00901ee1a7a00ec005001203dc35c4009800a002400e80070b020c5a00ec0050e560ffc008800b8e0e1ba40464009800a002427e800b000e0ec4027401387c60232005c721000a0ffc00485190e561bbc00582e103160e6c32e870707c601c421280d10b9d004600286ee80171b0c00883ff000a09b400580130e3618dc3714013800a0ffc008852280171bc437686d708ea0b2c0058456802300240088487000a103c20880b905921cac1ff839a8023002401880130022188409486c309fa09b404f87ab044a06642cc83730a7201a419585f280271b0c0bf86a9000a103c004826d0d461044009872b09fa00740758036803b0014207800904da1a8c3fc841100261cac27e852d003a00de1ff839b059200dc04f807700f20e2c15686de806f015c233829f03420f4c1154031800a002401886c304da23b406d40318926048a004c009000a008e00a86c28017044c0f786a280131b0c208840f04da020c16680c4800b008c0028009080e160c1e14009800a0024277800b006e00c40a4857a806300242a18023000a00440058031007a00dc277866307f205040208863088501061b7830f021500f6004800b000a13bc05680310e82190c004800b006f019c002403380b6017c10888088063002407b800b000a13bc014c2890d3d002e004840f0822002c002802909de070a014c0050b0a0c02005c54b0016104420786430052002e208840f02ee00262a586c30046002c15b8009000a00c449484fd09f60f541ee80d50cc602740e98912806300240ce402d8b0a15c2005c6c3001200142a3810d000a0024005866303a61ab2005c02d00120f541eb8765013a0bc401882e706a60124179800b067e05ac4494031804600142a18011001200b41eb8099013a1d941ea82e1070623d40f0857b067e0954300822106de0c1c1db834f0d42012c17d816d0066072c2dc85390226130c23f86b10d521a9c09c83e907ce1c5c3fe8667052a0ac42e581c7006d00b6004808b0009009e2bd826d0d85004624880268013152c2078411005a0044004402d8a96104420780df0023001427e8103002200a634f8543010d00461368411081e150c35683951245001601e8005080e0fc41ea830b0a86008c2a3877d0e820f040088097075201d404d8399112a0a8428380630af6130c13880290062082c35540118a9600f400284070efa008c2a383f10e82181c008854307820104150802d073a093402a85ab018605744048433086a1c441ae85870af61394499821b03d21abc44486a8805b04f4005802d0476206a020c005080e1df401183f1078221dc1cc401180b6141c0228064800b001401e8543002201041c9806f0e8224741eb4063821e24e430f40418022008c00282bd057e00f420784110012141c1cb89470c8100a60a98211110e119a008c023000a0af415b82bf054200f42a1801100521c440428393071e01bc49e839d00aa018c2d5804102ba15ec272814b126600ca042c11d00b9018e4a4861e8053008c15e82b7057e00f40cd880909fe1d042d58211110e1112008c023000a0adc15f82a1007a150c207841100220e4c1c78029010a141c02280e7095a00cc0a540318e4a1c4c3f4871a8053104420780f7028a058c2f1893b03fd0046208840f09fe111408f817905d61862002c03d000a00a40cd83f70cc6008c04a838d006200440648041014214141be8062814300f42a1874b0af607ec1328008806300a41c6803d000a066c1fb809500620104011805d06fa0bdc16485430a8e198c16f898309ca0282064c11d073a0022050c71108a61b0202ec05d061e1732018c03d004604740a2839d0061025601e854300dd019602d80f7014100a600283d7007a150c0378029013620aa014c023000a0f5c2a1803d00de151c1ea83250616181c3a080dd02ae010438882df05f60194014800b012a0324025857b02020574272893081bb00141eb8543007a01bc3a081e680c70b7c17b4005800a018c01e80850a0e00e2042c411081e190a002c0630822103c3218543004600f403180850a8e1044207850701ba003c00887790d3e09c4002806503de0cc4457400582420d8c002859281bb011431f80e707b612b4019832501ba0bea022c047008a19042718311127d039e31f83db06220c2c02b804b0202046c4a74085807a13fc08f806302fe1a7a031c411081e05dc01ec023007a0fc420383c10efa0f5403187f300ba0db4485843080c700f420383f100461df41e082c3073100f6361854b007900c60068030807b150c390803d0046150c042866307ee0e341c987f101f2039c356826b10da15d42c9866f00c6224c288815b05a1039e284837d01cd03e6137809d1131021601e854307aa0f5c3b2809d0fe20d4c042851105aa19442ba822d0b2619bc34c830903fa015c41d80ed03b90216072800d0109039e07282b30016044417c403d8a8e150c01e8720817b09c40f7403d8822103c097803d034a15bc05e87ab0d8502f62a1803d0a161c440e086c30a86)))) (q (q (ReplayFast.packedGroup 6 0x1de22782a100f900062458000806b13142ea40298daa1c9c0148715006a130c26488b90e5201dc0768052810b151c01240778e521c2c38081f70cea18a42a386f300fa014c43082a10546113c07780b10d0900d601487150daa1b2401a804f8d3a08cc2a38084806b00a438a87290e161c9c24082e100ee041c38080b10f7a06bc01a808902a900a6394870b07761c9c24086d5098a1c043de85bd0d9206e406c82a505560f1c02780290e45013e0dc84c50cea18a402180f507d21d32014c2e10daa1c2c33a862901ae00a406783df07d20ffc07f80e1009d03662628481087d03561f8809d08120f5a028c05104d2004a069c021121a198a067c70b0f621c9a05ec6c9017a1c02064c7a70d4900a601486e4806710ec41e846d00661c72062c0c505fe0f5c1ed83510025031604e87668187147c292816f0322168a045c5730ae209b402c402d8012022c01687fe8117022c03a407f80fe1b9a060c0050e2902fe2c681cf06ee0ed205ec543002902e6150880c80db161427a806c816f1094213831d0f6d02c62468000815b091c33f40a7868a06442cb40a380f201ba010c0050041028623b80f2813f001417a409b87c6159a04bc4ed032902560028842806f027c01b400f801e028a032c58706c60192046c61b0d9900b62bf808b04de09b4016408b8afe15d42b9850700b10096012870a810f001400186c880c70e8c1cd40038006078c04c800500c61024202801300a21aca031c063000a15240f184d90986021404c8005000e202c34e82330da902162b380250e6d020e41a875b0ed1018e00181e30132136c33183db046e12d4031822a8007078c04c8083008a136c001408383c602643bf804f036a00da03dc727000a1bf203bc6d50e161a1442486e480eb1bec002872280e709ac35240718a0a141c009406f80ee00da033c58100d901962f882ef0816004a031c0cd00150166205805880bb0d640054059881a004a02bc4f109e6004a02ac46b09ce199428f405184ce2372014c70b0daa1c9c1b28028809f181c3b28036808b059c114404184ba004a01bc05500b2015c00940338d660494249888a80630c6c3f6402d8026102c182402981ae0ef4215402784b207ba009c0130eb900961f186f2804701a405f83330536126c025402183a225a200fc661000a19d200ec6b3000a1a92008c63d0f92260a005c415000a1062000c0050001002636480050d75001e3598005801200140058015000e0c4c361400b8022002c00e80270d8d007600586c70016004407b8050801700440048407003e0c14008801f003a008c004840706c6002c2b884ef0041008e0048407058a1aba00ec011003e009400e869f06c6008a00ec0250012101c002801d0d3d0096004840701ee00b4012401f8022007c01380090b0e1ad4008801f00520044002801f004e1a2411985b280531524004840703aa14142c18132804f0c3c2828009080e1da43e383dd1306041200fc0090b0600440138029003e1b12010c00d0645007e0088027001200a42c386b50012101c00880270052001400ec03300621ae43608643003e1e44272820308e60e8c32985fd11821dcc00e84c90ac20082019c5070511007e1d184730ca609542bd84e50ee6007c22a4031901209c401840298012101c07b802c804f004434f802581ee0e7417440118e42004436140238012101c0c4800b03e900460088009080e1ab4135857480231b0c00887170012160c38f84730012101c356826b004a23d2008c0110a120024203819c802300442008009080e0422008c009080e1ab414481a90179002e20887f4801300442a08005002200540058009000e008c40484ff0ae216040c180291142009c24a846107ae0a9c24e822f097500a6018830f1046029c05b4027800a00440048007004613fc2b8801510120e0401382d90aa2117a013c005002a001c067858101b1008e00280230023001401483ef0012009c01480110a0a232c18781fb098218e4007805c8023001401480110d721af41f187d70a921a22008c029004e00140058009006600c40208261006e1b0435c827900221af2020c0090016009c0198029007a0e0441b8273018100f62bd88df0ae900464a8801101a500de2c2879280231afc23685bf0d8a02ac008403380521a7a018c80909fe09cc0df4029804e002c0048029005b09ac46584e9080100a601380090052141403d87f0805300a4137800b05d100a6004802709d2002c27540278e42009c3568029001217c42c282610eee1c5c004857b0226139438f847308a900a63618009004e00a43f885090012097c005844b106100a627a802c804f1b0c356800b001223d413585750b2613ec4348400804b1ed40f74021836609ea00fc193026d0076442878d0a42147c46181b28017001400580070012005402d850b0c2e15c413882630aa20562005c00500160fbc07b872080170024005801d09fa00a200ec00900de002c3614011920e1e6407981730431002e004826d001613f42bd400b81ee007c005871708e61c7a005c0050012007c07b801100421cac38b87370e3e03dc002866d0f1a10ec004818b0ee6009427280730e860074005402581ee009a010c72b082e1c443c68707004209e433680250dd21c7c38782af0ace110407980af0399008613685930ae9004607b8010803f) (ReplayFast.packedGroup 6 0x120c3d386910fae1b9c2a386f701f603c2018c6cd00621a4402482330d7609ac02981ef024a1a042a387db0ded012630d86e680631b3401686ff002e017c1ff86f50a96169c3e740258a96169a00bc0510706005c0248690802f00c402880250d9a01cc00b86a4806300c437e40518d4a01fc018805b005a1bfc37b86f90dfa11cc01286cd00b213140c6870100aa1aec47a84e508f61e8c071805080ff1a9402c870100bf1aec47a84ff0df50166380805900be01fc35d845b0df5017e040805f04e21a9202fc08100be033420d408180b21c0203fc70100b2141c37d407d835603341ac80128083096c020406581921c02029c053005a1bfc10186cd004b00943524053805a1bfc02982050d01014e032805300e7152437b405383e200b437f805308da1be40f586a480a700b437f82030dea00b403986e70dfe0ecc2d3806503ae1b3403e809b08820e1c0b9805280fb01940f884c50dfa073c35d8701047a097c2c2828e80e7152c032c02d0dfe07f434840538dea019430686e70b4e0abc1c480ab00a5019601683bf0dfd016e2a386e6808f00b41d786fe8063016c35d40258df601943804017805a1bfc2628477074601cc0128383008e00c41c384410552005a023c02d0dfe131423b83a30d02011c11682330d2208242b18389131a1102023c681005a1bfc35d83830ace1c04305869103ee011a039c3ed015e2352035c71d000a1be2031c0c10ded011e03f804680b71c0437d858309de016a024c02d0dfe0e1437340478ac6077a018c201037600c42b1827a806308040dd8063090600c43b68871009206dc44b804700fa1744035833d032601cc1b3407d840206ec241806300921f342b2828100621db40db803f112e0ebc1cd833b0122013c0c987d280c708d40544031899200c2024c19700c601242e2825680c71b9c1a2834300c501ce102813e80bb153c1d5405b81161c02016c70100b61c04039802d0dfa1bd402e86810d9a12bc1a5407380ea1c042be84ef0ae6019e039800880bb01742a186e680bb0d2c04682170d4a1c04004802d00ce229c268805c80b7031c352400b80be016c00540518232014203bc7290e2a1e8c38e4061806e0f6a00fc01f016d014e00f88cc802f007c00b4051803e10b2027c01f0b2d013600f85a88093007c0264047803e1d4201fc01f0b4100ce09d8167016500a622986f8804b0fac33f4021806611dc39340198d921c8c380802500a200a400c85ad0042013c37540298d921c8c01280510e02011c01480bd0e52021c38a81410e4e11dc01f8143100d00fe0b384c300d204ec4a582cd01d22192014c0bd0e021c8c04386c9007e1b6c3808723010e1b2401280510282014c01487c70f82059412d8222805301240144053806e08a40be84ca80a31c041fa8050809f08fc04f40478812097427440358622074448686ea804b00fc37987010e461b2413c80bd0e521c2c0008025076600d4023838705420e2403c80bd00021ca438080530e2a00cc00c85ad012e008438e83fd029a139402b8453013a0b2431e806e80330c2c337804b009e0064414809e80a7001c03084d300421d74185825d12b1011e39186c90e02011c0144035817a1ca41d986290cea130c04381410e2a02940198441070e026c1578173119a03d401a403f8e021c8c36480bd00a600fc000814107f2014604c8241018900fe364870101aa1c8c1f8894b0026096c0b2818b00ee014437280bd0e52014c043871508fa130c13c86290cea110421f83690542152c34e803f0e4e24ac0a08099022d00fe23e81fd102e00fc3a880c306be1cd203bc0bd0e521c0439186c900a6021c38a84c300ed014636487230e02014c26180bd0e52014434285470e2a01de458820680a7013c029830b061e19bc00c801280a716b406940518baa1c0439186c9017a014400089570051014638087230d9202f439483f101aa01444a5875d02ca096c029871d093202ea029c3c107e2199c15083990a9615e2028c4c3098a02fc39340218b5a008201ac3b3070e02042ca40078a820014394800707be00d400086c90e46134c030875d04d20274274883507fe0f340d680950de620141c48063054201e4164829f00dd00d600286c9000a001c39183f50dd614a40af83d1061e01441154019813a1d82000c00104f21ca4393870b0cea18a401a8477098a006437980250766026c22080ad02e60e2405081b080331c9c0008035098a1ca423b82790e1619d431480190dca0d942a5869d00a60f1c4588369018500662a58001006a1c2c3f58727098a1a74029872908ee110407d80190d09014e11c83e90acd0066314867508ee13141c182e1088203f409a8279087e014c2b381db03b2006418c84c701a2149405381910379006609a82e1070609e433a86290b4a030c2cf85c900320ac40f684230125014e1f385a50186172420f896e809f096c4a2830b12b100d638a80850e2a175437985490fae1a72014c98f0d65000636a800100521c54364869b009d00a639380010fd61b543948477005200d422080430ace03b434e822d046a152c379890705520e2403c81e50cea005c0448684806b1b5438586750c5200941f483e70a961a744a6823301ae200411840298e5211dc21f400180521c9c262871509861b9436a87290e1600d43798701000201dc07680531171)) (q (ReplayFast.packedGroup 5 0x6c1ea801d09ca015c03d8001006a1314008843f00d60a842818114803b260c267401b8012001400786c9001a00540318021062202641e781d1028200043e081650056130438e84e50023130c18880110096114c19a8744801b0034002801b001e0c441ed877f07fe1b2411281ad004602543b7829e801b001400d800f06220f6c1ef877f0d9201f406684c10072059404a86f3001a02e41c3401b800a1b2400d822902be011406286eb0e6e198c1ef800f0de60ecc013401b80360014364802d003a1664122830b00660534030401d800a1b2400d801f004a007200fc029045a028c00f402d800a0062014c005001e00a400c894c8053001400786c9047a00ea013c0a3071100963b48835061e0b3a00dc0050d92006c18784b7096608ac42b801304d2007200fc00503be1a7200dc3dd00120014364801b010601841ef86eb0cc61ca402e806f00f20e24379401b82be08a40c384be802310fc1508010802b027404c8311000614a44a2804b051a004a004c0150011005e03888d8802b150c00a800a801f02f4394400b80921be435d87010df6014c01686ff002e1bd400586cd0c1a003c00d84e509de01c437e859304de11cc2ba83ff0c9e017411685670c2a0a5c00f401b8036003e0078691002e009200dc03d07fe002c36680170dea00b43e786fe801f1c040188027002e006c2d380470df2003c3b9402780a6002c3668233004e00a4140827d031e013a014c0170dea002c06b86cc804f005c37a801b07ce0fa400586cd0466014c0ee860d007e035c3b8401b8052005c37a801b0db200f41ff83a7004d00f638080510d7500a600586cd0466014c01686ff002e1bd402381dd008605d438086fb0c1a139427f84ef0df21bf423984c9052e00a4125804f009a00fc2e1825711c1006e00586cd0466005c37a86270df6002c366802d002e1bd4029804700860b8411981dd02ea077c00d8700803f10941cd833b003d006e01e857307fe164c212839b0a320c7400d405191ea1a92013c0510e01003e01686ff08da21ba005c6fb00161be400786bb0e02097c404400f80161be400b80310825002e35d80650d22005c37a800b11f61b9a005c00b10061a92005c00b0226009c352400b805a1bfc37d800f00161e8c437400b8d4a114400b84e50e02096447a81ef001604c2028c0310df1003e3808067005a1bfc2a386f700921be4236800f0e0215ec27284ef08aa1bf4089879901da023c35d400f8d76201c41a80cb016a003a024c70100631a9400b80490b4e1aec018806d0dfa1e9c348826b0f0e1a0401686ff10de03ec1e34049805a1bfc35d826b00621e1c340806d0dfa) (q (ReplayFast.packedGroup 2 0x12fa000c009000a1b24006809d00ae01ec00880370006018c000800f1296004c41d80ed078d000e04e8099000e000c4bf88f70096004c0b4883a802b002404380050d92003404e805709ca004401b80690682201c0c28019002e023c089812b00ed004600480050d92003404e809906220054031800f0042) (ReplayFast.packedGroup 1 0x1d400580050d92003404e8011006e059c00084c102a200bc1e4830f00820b3c13b4001800a1b240068011006e059c00083d1002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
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
  intro h11 h12 h43 h58 h61 h62 h64 h122 h125 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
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
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3110 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3112 57) 61) 62)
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
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z1393,(R u43 Z2387 43),Z3913⟩,⟨Z440,(R (R Z1613 u64 64) u160 160),Z2664,(R Z4039 u45 45)⟩,⟨Z872,Z1851,Z2844,(R (R Z4139 u45 45) u63 63)⟩,⟨(R u70 Z1099 70),Z2063,Z3297,(R u70 Z1099 70)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1468,Z2439,Z3931⟩,⟨(R Z627 u69 69),Z1693,Z2689,(R Z4064 u27 27)⟩,⟨Z929,(R u6 Z1924 6),(R (R Z2881 u64 64) u184 184),(R Z4159 u53 53)⟩,⟨(R u71 Z1148 71),(R u43 Z2225 43),Z3372,(R u71 Z1148 71)⟩⟩,⟨⟨(R u70 Z275 70),Z1510,(R (R (R Z2563 u49 49) u58 58) u178 178),Z3966⟩,⟨Z682,Z1742,(R (R Z2752 u113 113) u125 125),(R Z4084 u29 29)⟩,⟨(R Z977 u148 148),(R u7 Z1976 7),(R u122 (R u121 Z2974 121) 122),(R Z977 u148 148)⟩,⟨Z1190,Z2260,Z3602,Z1190⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1567,(R (R Z2642 u113 113) u123 123),(R Z3997 u45 45)⟩,⟨Z792,Z1799,(R Z2804 u126 126),Z4109⟩,⟨Z1041,Z2019,(R u62 (R u61 Z3167 61) 62),Z1041⟩,⟨(R (R (R Z1293 u25 25) u58 58) u154 154),Z2340,Z3854,(R (R (R Z1293 u25 25) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1403,Z2412,Z3917⟩,⟨(R Z469 u76 76),Z1622,Z2675,(R Z4049 u29 29)⟩,⟨Z892,Z1883,Z2849,Z4144⟩,⟨Z1105,(R (R (R Z2140 u41 41) u58 58) u170 170),Z3307,Z1105⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1479 u89 89) u125 125),(R (R Z2460 u64 64) u176 176),(R Z3937 u63 63)⟩,⟨(R u6 Z648 6),Z1701,Z2693,(R Z4070 u27 27)⟩,⟨Z937,(R u70 Z1940 70),Z2890,(R Z4166 u63 63)⟩,⟨(R u71 Z1155 71),(R u43 Z2229 43),Z3380,(R u71 Z1155 71)⟩⟩,⟨⟨(R u70 Z279 70),Z1519,Z2579,Z3974⟩,⟨(R u71 Z726 71),Z1746,(R u62 Z2767 62),(R (R Z4089 u29 29) u63 63)⟩,⟨Z986,(R u71 Z1991 71),(R u122 (R u121 Z2981 121) 122),Z986⟩,⟨Z1198,(R (R Z2272 u76 76) u107 107),Z3635,Z1198⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1572,Z2647,Z4002⟩,⟨(R u65 Z830 65),(R Z1825 u164 164),Z2813,Z4115⟩,⟨(R Z1051 u69 69),Z2034,Z3245,(R Z1051 u69 69)⟩,⟨(R (R (R Z1371 u75 75) u89 89) u123 123),(R u62 Z2345 62),Z3898,(R (R (R Z1371 u75 75) u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1410,Z2424,Z3923⟩,⟨(R u12 (R u11 Z532 11) 12),Z1637,Z2679,(R Z4054 u45 45)⟩,⟨Z897,Z1895,Z2855,Z4149⟩,⟨(R u7 Z1120 7),(R u122 Z2159 122),(R Z3313 u126 126),(R u7 Z1120 7)⟩⟩,⟨⟨(R Z164 u3 3),Z1493,Z2482,Z3948⟩,⟨(R u70 Z661 70),Z1715,Z2699,(R Z4074 u27 27)⟩,⟨Z947,(R u70 Z1947 70),Z2902,Z947⟩,⟨Z1168,Z2234,Z3386,Z1168⟩⟩,⟨⟨(R u71 Z302 71),(R Z1532 u126 126),Z2594,(R Z3986 u27 27)⟩,⟨Z739,Z1773,(R Z2776 u53 53),Z4096⟩,⟨Z1001,(R u71 Z1999 71),(R u122 Z3089 122),Z1001⟩,⟨Z1210,Z2311,Z3690,Z1210⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1578,Z2651,Z4008⟩,⟨Z849,Z1839,Z2835,Z4120⟩,⟨(R u6 Z1073 6),Z2045,(R (R Z3258 u123 123) u125 125),(R u6 Z1073 6)⟩,⟨Z1375,Z2356,Z3905,Z1375⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z1426 u76 76),(R Z2433 u107 107),Z3927⟩,⟨Z616,(R u65 Z1670 65),Z2683,(R Z4058 u53 53)⟩,⟨(R (R Z919 u3 3) u27 27),(R u6 Z1918 6),Z2859,Z4154⟩,⟨(R u71 Z1139 71),(R Z2165 u105 105),Z3319,(R u71 Z1139 71)⟩⟩,⟨⟨(R u70 Z271 70),(R u62 Z1500 62),Z2486,Z3956⟩,⟨(R u70 Z674 70),Z1724,(R (R Z2747 u113 113) u125 125),(R Z4079 u29 29)⟩,⟨(R Z972 u148 148),Z1952,Z2908,(R Z972 u148 148)⟩,⟨Z1178,(R u12 Z2239 12),Z3501,Z1178⟩⟩,⟨⟨(R u71 Z310 71),Z1561,Z2626,Z3990⟩,⟨(R Z786 u76 76),(R Z1794 u107 107),Z2785,(R Z4104 u45 45)⟩,⟨Z1034,(R u71 Z2004 71),(R u122 Z3094 122),Z1034⟩,⟨Z1280,(R Z2326 u125 125),Z3756,Z1280⟩⟩,⟨⟨Z421,Z1587,Z2659,Z4032⟩,⟨Z858,Z1847,Z2839,(R Z4134 u45 45)⟩,⟨(R u70 Z1089 70),Z2059,(R Z3262 u123 123),(R u70 Z1089 70)⟩,⟨(R u12 Z1389 12),Z2362,(R Z3909 u27 27),(R u12 Z1389 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u12 Z1394 12),(R (R (R Z2406 u15 15) u45 45) u63 63),Z3914⟩,⟨Z453,Z1617,Z2665,(R Z4043 u53 53)⟩,⟨Z873,(R (R (R Z1876 u5 5) u45 45) u53 53),Z2845,Z4140⟩,⟨(R u70 Z1100 70),Z2117,Z3298,(R u70 Z1100 70)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z1476 u89 89) u125 125),Z2444,Z3932⟩,⟨(R Z628 u69 69),Z1695,Z2690,(R Z4066 u27 27)⟩,⟨Z931,(R u6 Z1925 6),(R (R Z2884 u64 64) u184 184),(R (R Z4161 u53 53) u63 63)⟩,⟨(R u71 Z1150 71),(R u43 Z2226 43),Z3373,(R u71 Z1150 71)⟩⟩,⟨⟨(R u70 Z276 70),Z1512,(R (R (R Z2565 u49 49) u58 58) u178 178),Z3968⟩,⟨(R u71 Z714 71),Z1743,Z2753,(R (R Z4085 u29 29) u53 53)⟩,⟨Z978,(R u7 Z1977 7),(R u122 (R u121 Z2975 121) 122),Z978⟩,⟨Z1193,Z2261,Z3610,Z1193⟩⟩,⟨⟨Z315,Z1569,(R Z2643 u113 113),(R Z3998 u45 45)⟩,⟨(R u1 Z795 1),(R Z1820 u164 164),(R Z2805 u126 126),Z4110⟩,⟨Z1043,Z2025,(R u62 (R u61 Z3168 61) 62),Z1043⟩,⟨(R (R Z1295 u58 58) u154 154),(R u62 Z2341 62),Z3866,(R (R Z1295 u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1405,Z2416,Z3918⟩,⟨(R Z473 u76 76),Z1626,Z2676,Z4050⟩,⟨Z894,Z1886,Z2850,(R Z4146 u63 63)⟩,⟨Z1110,(R (R (R Z2141 u41 41) u58 58) u170 170),Z3308,Z1110⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1480 u89 89) u125 125),(R (R Z2461 u64 64) u176 176),(R Z3938 u63 63)⟩,⟨(R u6 Z650 6),Z1705,Z2694,(R Z4071 u27 27)⟩,⟨Z939,(R u70 Z1941 70),Z2891,Z939⟩,⟨(R u71 Z1156 71),(R u43 (R u12 Z2230 12) 43),Z3382,(R u71 Z1156 71)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1529 u126 126),(R u122 Z2581 122),(R Z3978 u63 63)⟩,⟨(R u71 Z727 71),(R u43 Z1754 43),(R u62 Z2768 62),Z4090⟩,⟨Z994,(R u71 Z1993 71),(R u122 (R u121 Z2982 121) 122),Z994⟩,⟨Z1202,(R (R Z2274 u76 76) u107 107),Z3641,Z1202⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1573,Z2648,Z4004⟩,⟨(R (R Z840 u89 89) u113 113),Z1828,(R (R Z2830 u53 53) u63 63),Z4116⟩,⟨(R Z1053 u69 69),Z2035,Z3246,(R Z1053 u69 69)⟩,⟨(R (R (R Z1372 u75 75) u89 89) u123 123),(R u62 Z2346 62),Z3900,(R (R (R Z1372 u75 75) u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1412,(R Z2429 u107 107),Z3924⟩,⟨(R (R u12 Z553 12) u140 140),Z1638,Z2680,Z4055⟩,⟨Z898,(R Z1900 u69 69),Z2856,Z4150⟩,⟨(R u7 Z1127 7),(R u122 Z2160 122),(R Z3316 u126 126),(R u7 Z1127 7)⟩⟩,⟨⟨(R Z188 u76 76),(R u62 Z1494 62),Z2483,(R Z3950 u27 27)⟩,⟨(R u70 Z664 70),Z1716,Z2729,(R (R Z4076 u27 27) u63 63)⟩,⟨Z949,(R u70 Z1949 70),Z2903,Z949⟩,⟨Z1172,Z2235,Z3388,Z1172⟩⟩,⟨⟨(R u71 Z303 71),(R Z1533 u126 126),(R (R (R Z2615 u49 49) u59 59) u179 179),(R Z3987 u29 29)⟩,⟨(R u12 Z751 12),Z1775,Z2780,(R Z4097 u53 53)⟩,⟨Z1002,(R u71 Z2000 71),(R u122 Z3090 122),Z1002⟩,⟨Z1212,Z2317,Z3696,Z1212⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1579,Z2652,Z4010⟩,⟨Z852,Z1841,Z2836,(R Z4122 u63 63)⟩,⟨(R u6 Z1074 6),Z2049,(R (R Z3259 u123 123) u125 125),(R u6 Z1074 6)⟩,⟨Z1386,Z2357,Z3906,Z1386⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1427 u76 76),(R Z2434 u107 107),Z3928⟩,⟨Z619,(R u65 Z1673 65),Z2684,Z4059⟩,⟨Z925,(R u6 Z1920 6),Z2862,Z4155⟩,⟨(R u71 Z1142 71),(R (R (R u43 (R Z2191 u41 41) 43) u59 59) u171 171),Z3320,(R u71 Z1142 71)⟩⟩,⟨⟨(R u70 Z272 70),(R Z1502 u29 29),Z2541,Z3958⟩,⟨(R u70 Z676 70),Z1725,(R (R Z2748 u113 113) u125 125),(R (R Z4081 u29 29) u45 45)⟩,⟨(R Z973 u148 148),(R u7 Z1965 7),Z2909,(R Z973 u148 148)⟩,⟨Z1181,Z2240,Z3505,Z1181⟩⟩,⟨⟨(R u71 Z311 71),Z1562,Z2627,Z3992⟩,⟨(R Z787 u76 76),(R Z1796 u107 107),Z2786,Z4105⟩,⟨Z1035,Z2005,Z3096,Z1035⟩,⟨Z1286,(R (R Z2327 u105 105) u125 125),Z3817,Z1286⟩⟩,⟨⟨(R u12 Z433 12),(R (R Z1609 u64 64) u160 160),Z2660,(R Z4033 u27 27)⟩,⟨Z860,Z1848,Z2840,(R (R Z4135 u45 45) u53 53)⟩,⟨(R u70 Z1091 70),Z2060,(R (R Z3263 u123 123) u125 125),(R u70 Z1091 70)⟩,⟨Z1390,(R Z2380 u126 126),(R Z3910 u27 27),Z1390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u12 Z1395 12),Z2410,Z3915⟩,⟨Z454,Z1618,Z2667,(R Z4047 u63 63)⟩,⟨Z878,Z1879,Z2846,Z4141⟩,⟨(R u70 Z1102 70),Z2135,Z3299,(R u70 Z1102 70)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1477 u89 89) u125 125),(R (R Z2456 u64 64) u176 176),Z3933⟩,⟨Z633,Z1696,Z2691,(R (R Z4068 u27 27) u45 45)⟩,⟨Z933,(R u70 Z1935 70),(R (R Z2885 u64 64) u184 184),Z4162⟩,⟨(R u71 Z1152 71),(R u43 (R u12 Z2227 12) 43),Z3375,(R u71 Z1152 71)⟩⟩,⟨⟨(R u70 Z277 70),Z1513,(R (R Z2567 u58 58) u178 178),(R Z3970 u53 53)⟩,⟨(R u71 Z720 71),Z1744,(R u62 Z2764 62),(R Z4086 u29 29)⟩,⟨Z981,(R u7 Z1978 7),(R u122 (R u121 Z2976 121) 122),Z981⟩,⟨Z1194,Z2266,Z3611,Z1194⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1570,(R (R Z2644 u113 113) u123 123),Z3999⟩,⟨(R u65 Z821 65),(R Z1823 u164 164),Z2806,(R Z4112 u63 63)⟩,⟨Z1045,Z2028,(R u62 Z3178 62),Z1045⟩,⟨(R Z1316 u89 89),Z2342,Z3868,(R Z1316 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1406,Z2418,(R Z3921 u45 45)⟩,⟨(R u12 (R u11 Z528 11) 12),Z1634,Z2677,Z4051⟩,⟨Z895,Z1889,Z2853,Z4147⟩,⟨(R u7 Z1116 7),(R u122 Z2155 122),Z3310,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1481,Z2464,Z3941⟩,⟨(R u6 Z651 6),Z1707,Z2695,(R (R Z4072 u27 27) u53 53)⟩,⟨Z942,(R u70 Z1944 70),Z2896,Z942⟩,⟨Z1158,(R u43 Z2231 43),Z3384,Z1158⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R Z1530 u126 126),(R u122 Z2582 122),Z3982⟩,⟨(R u71 Z732 71),(R u43 Z1760 43),(R u62 Z2770 62),(R Z4093 u45 45)⟩,⟨Z998,(R u71 Z1994 71),(R (R u122 Z2998 122) u126 126),Z998⟩,⟨Z1204,Z2304,Z3663,Z1204⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1575,Z2649,(R Z4005 u53 53)⟩,⟨Z845,Z1830,Z2833,Z4117⟩,⟨Z1057,Z2042,Z3247,Z1057⟩,⟨(R (R Z1373 u75 75) u123 123),(R u62 Z2348 62),Z3901,(R (R Z1373 u75 75) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1414,(R Z2430 u107 107),Z3925⟩,⟨Z610,(R u1 Z1644 1),Z2681,Z4056⟩,⟨Z902,(R Z1901 u69 69),Z2857,(R Z4152 u63 63)⟩,⟨(R u7 Z1129 7),Z2161,Z3317,(R u7 Z1129 7)⟩⟩,⟨⟨(R Z189 u76 76),(R u62 Z1497 62),Z2484,(R Z3952 u29 29)⟩,⟨(R u70 Z667 70),Z1720,Z2736,(R Z4077 u29 29)⟩,⟨Z951,(R u70 Z1950 70),Z2906,Z951⟩,⟨Z1174,(R u12 Z2236 12),Z3390,Z1174⟩⟩,⟨⟨(R u71 Z308 71),Z1534,(R (R (R Z2616 u49 49) u59 59) u179 179),(R Z3988 u29 29)⟩,⟨Z755,Z1778,Z2782,(R Z4101 u63 63)⟩,⟨Z1003,(R u71 Z2002 71),(R u122 Z3092 122),Z1003⟩,⟨Z1214,(R (R Z2323 u105 105) u125 125),Z3746,Z1214⟩⟩,⟨⟨(R u65 Z399 65),Z1581,Z2655,(R Z4013 u63 63)⟩,⟨Z854,Z1842,Z2837,(R Z4132 u45 45)⟩,⟨(R u6 Z1076 6),Z2051,(R (R Z3260 u123 123) u125 125),(R u6 Z1076 6)⟩,⟨(R u12 Z1387 12),Z2359,Z3907,(R u12 Z1387 12)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1457,Z2435,(R Z3929 u53 53)⟩,⟨Z622,(R u65 Z1679 65),Z2685,(R Z4062 u63 63)⟩,⟨Z926,(R u6 Z1921 6),Z2863,(R Z4157 u63 63)⟩,⟨(R u71 Z1144 71),Z2223,Z3328,(R u71 Z1144 71)⟩⟩,⟨⟨(R u70 Z273 70),Z1508,Z2560,(R Z3962 u45 45)⟩,⟨(R u70 Z677 70),Z1730,(R Z2750 u125 125),(R Z4082 u29 29)⟩,⟨(R Z975 u148 148),(R u7 Z1967 7),Z2910,(R Z975 u148 148)⟩,⟨Z1184,(R u12 Z2241 12),Z3545,Z1184⟩⟩,⟨⟨(R u71 Z312 71),Z1563,Z2630,Z3993⟩,⟨(R Z790 u76 76),(R Z1797 u107 107),(R Z2800 u126 126),Z4107⟩,⟨Z1037,Z2011,(R Z3103 u123 123),Z1037⟩,⟨(R (R (R Z1291 u25 25) u58 58) u154 154),(R (R Z2328 u105 105) u125 125),Z3820,(R (R (R Z1291 u25 25) u58 58) u154 154)⟩⟩,⟨⟨(R u12 Z434 12),(R (R Z1610 u64 64) u160 160),Z2661,(R Z4034 u29 29)⟩,⟨Z863,Z1849,Z2841,(R Z4136 u45 45)⟩,⟨(R u70 Z1093 70),Z2061,Z3295,(R u70 Z1093 70)⟩,⟨(R u12 Z1391 12),(R Z2381 u126 126),(R Z3911 u29 29),(R u12 Z1391 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1402,Z2411,Z3916⟩,⟨(R Z468 u76 76),Z1620,Z2674,(R Z4048 u27 27)⟩,⟨Z886,Z1880,Z2847,(R Z4142 u53 53)⟩,⟨(R u70 Z1103 70),(R (R (R Z2138 u41 41) u58 58) u170 170),Z3300,(R u70 Z1103 70)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R Z1478 u125 125),(R (R Z2458 u64 64) u176 176),Z3934⟩,⟨(R u6 Z644 6),Z1698,Z2692,(R Z4069 u27 27)⟩,⟨Z935,(R u70 Z1938 70),Z2886,(R Z4164 u63 63)⟩,⟨(R u71 Z1153 71),(R u43 Z2228 43),Z3376,(R u71 Z1153 71)⟩⟩,⟨⟨(R u70 Z278 70),Z1518,(R u122 Z2578 122),Z3972⟩,⟨(R u71 Z721 71),Z1745,Z2765,(R Z4087 u29 29)⟩,⟨Z984,(R u71 Z1988 71),(R u122 (R u121 Z2980 121) 122),Z984⟩,⟨Z1196,(R (R Z2271 u76 76) u107 107),Z3613,Z1196⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1571,(R (R Z2646 u113 113) u123 123),Z4000⟩,⟨(R u65 Z824 65),(R Z1824 u164 164),Z2812,(R Z4114 u45 45)⟩,⟨Z1048,Z2033,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z1048⟩,⟨(R (R Z1370 u89 89) u123 123),(R u62 Z2343 62),Z3896,(R (R Z1370 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1408,Z2422,(R Z3922 u45 45)⟩,⟨(R u12 (R u11 Z529 11) 12),Z1635,Z2678,Z4052⟩,⟨Z896,Z1892,Z2854,(R Z4148 u53 53)⟩,⟨(R u7 Z1118 7),(R u122 Z2157 122),(R Z3312 u126 126),(R u7 Z1118 7)⟩⟩,⟨⟨(R u12 Z161 12),Z1492,Z2470,Z3946⟩,⟨(R u6 Z653 6),Z1710,Z2697,(R Z4073 u27 27)⟩,⟨Z945,(R u70 Z1946 70),Z2897,Z945⟩,⟨Z1163,(R u43 (R u12 Z2233 12) 43),Z3385,Z1163⟩⟩,⟨⟨(R u71 Z301 71),(R Z1531 u126 126),(R Z2590 u113 113),Z3984⟩,⟨(R Z735 u75 75),(R u43 Z1763 43),(R u62 Z2771 62),Z4095⟩,⟨Z1000,(R u71 Z1997 71),Z3052,Z1000⟩,⟨Z1207,Z2306,Z3689,Z1207⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1576,Z2650,(R Z4006 u53 53)⟩,⟨Z847,Z1837,Z2834,(R Z4118 u53 53)⟩,⟨(R u6 Z1069 6),Z2043,Z3257,(R u6 Z1069 6)⟩,⟨(R (R (R Z1374 u75 75) u89 89) u123 123),(R Z2351 u45 45),Z3902,(R (R (R Z1374 u75 75) u89 89) u123 123)⟩⟩⟩,⟨⟨⟨Z35,Z1419,(R Z2431 u107 107),Z3926⟩,⟨Z613,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2682,Z4057⟩,⟨Z905,(R u6 Z1915 6),Z2858,(R Z4153 u53 53)⟩,⟨(R u7 Z1130 7),(R u122 Z2163 122),Z3318,(R u7 Z1130 7)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u62 Z1499 62),Z2485,Z3954⟩,⟨(R u70 Z668 70),Z1721,Z2742,(R Z4078 u29 29)⟩,⟨Z963,(R u70 Z1951 70),Z2907,Z963⟩,⟨Z1176,Z2237,Z3491,Z1176⟩⟩,⟨⟨(R u71 Z309 71),(R (R (R (R Z1560 u15 15) u27 27) u29 29) u63 63),(R (R (R Z2618 u49 49) u59 59) u179 179),Z3989⟩,⟨(R u12 Z758 12),Z1784,Z2783,Z4102⟩,⟨Z1032,(R u71 Z2003 71),(R u122 Z3093 122),Z1032⟩,⟨Z1269,(R (R Z2325 u105 105) u125 125),Z3750,Z1269⟩⟩,⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),Z1585,Z2658,(R Z4014 u63 63)⟩,⟨Z856,Z1846,Z2838,(R Z4133 u45 45)⟩,⟨(R u70 Z1086 70),Z2054,(R Z3261 u125 125),(R u70 Z1086 70)⟩,⟨Z1388,Z2360,Z3908,Z1388⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1462,Z2437,(R Z3930 u53 53)⟩,⟨Z625,(R (R Z1687 u105 105) u113 113),Z2686,(R (R Z4063 u27 27) u29 29)⟩,⟨Z928,(R u6 Z1923 6),(R (R Z2880 u64 64) u184 184),(R Z4158 u53 53)⟩,⟨(R u71 Z1146 71),(R u43 Z2224 43),Z3353,(R u71 Z1146 71)⟩⟩,⟨⟨(R u70 Z274 70),Z1509,(R (R (R Z2562 u49 49) u58 58) u178 178),Z3964⟩,⟨(R u70 Z679 70),Z1733,(R (R Z2751 u113 113) u125 125),(R Z4083 u29 29)⟩,⟨(R Z976 u148 148),(R u7 Z1968 7),Z2911,(R Z976 u148 148)⟩,⟨Z1186,(R u12 Z2242 12),Z3546,Z1186⟩⟩,⟨⟨(R u71 Z313 71),Z1564,(R (R Z2641 u113 113) u123 123),Z3994⟩,⟨(R Z791 u76 76),(R Z1798 u107 107),(R Z2801 u126 126),(R Z4108 u53 53)⟩,⟨Z1039,Z2017,(R u62 (R u61 Z3166 61) 62),Z1039⟩,⟨(R (R (R Z1292 u25 25) u58 58) u154 154),Z2329,Z3823,(R (R (R Z1292 u25 25) u58 58) u154 154)⟩⟩,⟨⟨(R u12 Z437 12),(R (R Z1612 u64 64) u160 160),Z2662,Z4035⟩,⟨Z866,Z1850,Z2843,(R Z4137 u45 45)⟩,⟨(R u70 Z1097 70),Z2062,Z3296,(R u70 Z1097 70)⟩,⟨(R u12 Z1392 12),Z2382,(R Z3912 u29 29),(R u12 Z1392 12)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
