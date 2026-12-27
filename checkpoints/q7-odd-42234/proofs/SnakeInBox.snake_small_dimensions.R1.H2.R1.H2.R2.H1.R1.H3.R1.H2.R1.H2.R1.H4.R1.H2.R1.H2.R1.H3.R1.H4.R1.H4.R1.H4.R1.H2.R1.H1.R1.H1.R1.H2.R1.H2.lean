import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 16175145189) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 3244315) (lf 11208532131) (lf 11208532131)) (node (lf 833265998702641304) (lf 15704662122) (lf 833265998702641304) (lf 833265998702641304)) (lf 62128917192781)) (node (node (lf 1695889) (lf 69826572574823) (lf 1695889) (lf 1695889)) (node (lf 57727112224777) (lf 3227975) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823216705567) (lf 119859250413626) (lf 69823216705567) (lf 69823216705567)) (lf 6510288981)) (node (node (lf 100615582834835) (lf 9445818463007429755056) (lf 100615582834835) (lf 100615582834835)) (node (lf 8707709976289488486564) (lf 3408241) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5033730115) (lf 53332690034775)) (node (node (lf 14832345243) (lf 17114718431) (lf 14832345243) (lf 14832345243)) (node (lf 11363464596172608667668) (lf 16912449541) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 58829979639883) (lf 6913024067))) (node (node (node (lf 873787397950718084) (lf 13355929156955920744490) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 3309863) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723839311931) (lf 125354526933016) (lf 68723839311931) (lf 68723839311931)) (lf 5704933443)) (node (node (lf 1204243) (lf 132507192058063) (lf 1204243) (lf 1204243)) (node (lf 101716705222821) (lf 3539285) (lf 101716705222821) (lf 101716705222821)) (node (lf 140200551833775) (lf 138551351017536) (lf 140200551833775) (lf 140200551833775)) (lf 12765570287955625000986)) (node (node (lf 84628054252196339615170568) (lf 7986798647) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11745452199) (lf 3391869) (lf 11745452199) (lf 11745452199)) (lf 11953868503918561476612) (lf 105784551419033653416149022)) (node (node (lf 4228112407) (lf 1157564759124345024) (lf 4228112407) (lf 4228112407)) (node (lf 31339772698647) (lf 12483354682) (lf 31339772698647) (lf 31339772698647)) (lf 1053962173398212802) (lf 13134568226422339960868))) (node (node (node (lf 1630343) (lf 62129722662989) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 3424565) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115557187741) (lf 128654135607336) (lf 106115557187741) (lf 106115557187741)) (lf 12544200349672429731860)) (node (node (lf 29139004465171) (lf 9372022478413690945710) (lf 29139004465171) (lf 29139004465171)) (node (lf 10994736874783114616866) (lf 3342685) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 11806208975238779568176) (lf 16107044950) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 68725718605901)) (node (node (lf 7969822186296669536392) (lf 1925339) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106114751783085) (lf 139269) (lf 106114751783085) (lf 106114751783085)) (lf 56630687948871) (lf 53332690018385)) (node (node (lf 35736342749209) (lf 3383707) (lf 35736342749209) (lf 35736342749209)) (node (lf 104465886920854) (lf 15704580202) (lf 104465886920854) (lf 104465886920854)) (lf 15906480331) (lf 61029808365607))) (node (node (node (lf 1679493) (lf 132507057823949) (lf 1679493) (lf 1679493)) (node (lf 127005338427555) (lf 3277117) (lf 127005338427555) (lf 127005338427555)) (node (lf 9298010295745849426076) (lf 139650057355316) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 52232775720983)) (node (node (lf 117110136316053) (lf 132507192074417) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288703013) (lf 3424615) (lf 3288703013) (lf 3288703013)) (node (lf 106115557171361) (lf 126459138850916) (lf 106115557171361) (lf 106115557171361)) (lf 139103053766869)) (node (node (lf 981871590655615122) (lf 141304224653533) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3691405347) (lf 14227767301) (lf 3691405347) (lf 3691405347)) (lf 14564335813) (lf 141302345474265)) (node (node (lf 123705863938201) (lf 3227925) (lf 123705863938201) (lf 123705863938201)) (node (lf 3825639449) (lf 12483436602) (lf 3825639449) (lf 3825639449)) (lf 7449731143) (lf 7047274597)))) (node (node (node (node (lf 548883) (lf 1080992019110461608) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 3211553) (lf 1351717) (lf 1351717)) (node (lf 33539064487979) (lf 16912621692) (lf 33539064487979) (lf 33539064487979)) (lf 123709085573325)) (node (node (lf 1433759) (lf 69826438324327) (lf 1433759) (lf 1433759)) (node (lf 89464347826474012186542088) (lf 3244363) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 106115691405495) (lf 128655343566906) (lf 106115691405495) (lf 106115691405495)) (lf 12691792317210438565912)) (node (node (lf 819738705199775878) (lf 811091) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4228259887) (lf 3539313) (lf 4228259887) (lf 4228259887)) (lf 6644359235) (lf 53332690001999)) (node (node (lf 12684861589) (lf 1153061708313116862) (lf 12684861589) (lf 12684861589)) (node (lf 103915996881045) (lf 139271) (lf 103915996881045) (lf 103915996881045)) (lf 113813212455107) (lf 1876069))) (node (node (node (lf 565253) (lf 131407546245291) (lf 565253) (lf 565253)) (node (lf 125906229436579) (lf 3162411) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723570860077) (lf 138548666662936) (lf 68723570860077) (lf 68723570860077)) (lf 5839151123)) (node (node (lf 5570207763) (lf 140203773485287) (lf 5570207763) (lf 5570207763)) (node (lf 6789194545579406164104) (lf 3473751) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9371810785588751548574) (lf 123159530176596) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 14832853195)) (node (node (lf 101715094462613) (lf 7919698008) (lf 101715094462613) (lf 101715094462613)) (node (lf 16040452263) (lf 3506557) (lf 16040452263) (lf 16040452263)) (lf 14295802051) (lf 140202833862863)) (node (node (lf 10805829787) (lf 3195139) (lf 10805829787) (lf 10805829787)) (node (lf 93696104730989123407855638) (lf 14228185172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6241755211) (lf 130307497435301))) (node (node (node (lf 237585) (lf 68726792429613) (lf 237585) (lf 237585)) (node (lf 56628540137507) (lf 3359031) (lf 56628540137507) (lf 56628540137507)) (node (lf 139100906021045) (lf 100067638165556) (lf 139100906021045) (lf 139100906021045)) (lf 119311307415701)) (node (node (lf 46732801155093) (lf 62129856913457) (lf 46732801155093) (lf 46732801155093)) (node (lf 129205167055019) (lf 3408225) (lf 129205167055019) (lf 129205167055019)) (node (lf 11806208974138999439392) (lf 125358956118106) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 53332555767837)) (node (node (lf 50031738724379) (lf 2072701) (lf 50031738724379) (lf 50031738724379)) (node (lf 106114751766697) (lf 10200743941) (lf 106114751766697) (lf 106114751766697)) (lf 15503777987) (lf 12986944728738600517712)) (node (node (lf 53330676293661) (lf 3260685) (lf 53330676293661) (lf 53330676293661)) (node (lf 3825655861) (lf 16912539772) (lf 3825655861) (lf 3825655861)) (lf 14832738501) (lf 108203214755541699262988326))) (node (node (node (lf 918828892453732484) (lf 139104127590605) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8486285992611741450374) (lf 3375425) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738356244527) (lf 12214517814) (lf 35738356244527) (lf 35738356244527)) (lf 103367511432038939215151174)) (node (node (lf 7822230220957683957892) (lf 141303419347177) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7315234853) (lf 3211625) (lf 7315234853) (lf 7315234853)) (node (lf 141300197728417) (lf 139653278580836) (lf 141300197728417) (lf 141300197728417)) (lf 123709890928845)) (node (node (lf 2214830107) (lf 1720444884563640414) (lf 2214830107) (lf 2214830107)) (node (lf 1482805) (lf 14630469637) (lf 1482805) (lf 1482805)) (lf 15637979273) (lf 141302345474209)) (node (node (lf 8264866511433774596240) (lf 3162391) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 94298575369917379513745432) (lf 14228267092) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 14966989007) (lf 7047274537)))) (node (node (node (node (lf 1335429) (lf 59930565173323) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 3506467) (lf 55528894275619) (lf 55528894275619)) (node (lf 11584834534455804051498) (lf 98966247473176) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 132506252353743)) (node (node (lf 139273) (lf 69826438291535) (lf 139273) (lf 139273)) (node (lf 101716168335525) (lf 3211601) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115691372719) (lf 116561118134336) (lf 106115691372719) (lf 106115691372719)) (lf 15101272217)) (node (node (lf 18143619768341) (lf 1040503) (lf 18143619768341) (lf 18143619768341)) (node (lf 7449468971) (lf 3473779) (lf 7449468971) (lf 7449468971)) (lf 13624713411) (lf 69825498701855)) (node (node (lf 1302559) (lf 141304358904033) (lf 1302559) (lf 1302559)) (node (lf 103366241058964) (lf 10201653272) (lf 103366241058964) (lf 103366241058964)) (lf 129206375243971) (lf 59930162520101))) (node (node (node (lf 1613957) (lf 62129722712165) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 3309867) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723839311925) (lf 102265856147496) (lf 68723839311925) (lf 68723839311925)) (lf 48933972369477)) (node (node (lf 5570256915) (lf 140203773485231) (lf 5570256915) (lf 5570256915)) (node (lf 8560118009301034123400) (lf 3227993) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1581121) (lf 131955623329876) (lf 1581121) (lf 1581121)) (lf 1810525)) (node (node (lf 88520954912905) (lf 6980042808) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737416622121) (lf 3408255) (lf 35737416622121) (lf 35737416622121)) (lf 125908377182403) (lf 1144037465621479630)) (node (node (lf 10671579287) (lf 3293443) (lf 10671579287) (lf 10671579287)) (node (lf 105015777091751) (lf 14630838362) (lf 105015777091751) (lf 105015777091751)) (lf 7315529805) (lf 127558718357668))) (node (node (node (lf 630813) (lf 132507057873101) (lf 630813) (lf 630813)) (node (lf 88859811120685952352403462) (lf 3506487) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139101174472877) (lf 12080300084) (lf 139101174472877) (lf 139101174472877)) (lf 120960776315028)) (node (node (lf 86321931657363) (lf 13577312605488510795824) (lf 86321931657363) (lf 86321931657363)) (node (lf 1053944579064430763) (lf 3514795) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 141300197744829) (lf 138553095848026) (lf 141300197744829) (lf 141300197744829)) (lf 68725718556701)) (node (node (lf 10404368998033204142098) (lf 208915598639164) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 7084346957107568115856) (lf 12080021509) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14027382981) (lf 12986944727638820388896)) (node (node (lf 87046201075363972919820304) (lf 3211535) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 31339772715033) (lf 10201735192) (lf 31339772715033) (lf 31339772715033)) (lf 1695823) (lf 131407143297191))) (node (node (node (lf 253959) (lf 8855504637150434525356) (lf 253959) (lf 253959)) (node (lf 26940786663461) (lf 3547567) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356211743) (lf 126456051843126) (lf 35738356211743) (lf 35738356211743)) (lf 103367511432038389123694614)) (node (node (lf 47830836387863) (lf 132507057660081) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992683) (lf 3457387) (lf 12684992683) (lf 12684992683)) (node (lf 7121298999747529801888) (lf 139653412798566) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 139103322218653)) (node (node (lf 4093911069) (lf 14093884494345342271550) (lf 4093911069) (lf 4093911069)) (node (lf 33538661834789) (lf 15301640197) (lf 33538661834789) (lf 33538661834789)) (lf 972891882010476680) (lf 9445746397716005126304)) (node (node (lf 2617548835) (lf 3293463) (lf 2617548835) (lf 2617548835)) (node (lf 106115288719529) (lf 14630920282) (lf 106115288719529) (lf 106115288719529)) (lf 16040714443) (lf 7584161833)))) (node (node (node (node (lf 1597575) (lf 58830516477995) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 3309861) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819341499) (lf 116558433779736) (lf 12819341499) (lf 12819341499)) (lf 16175079633)) (node (node (lf 1187977) (lf 140203907735787) (lf 1187977) (lf 1187977)) (node (lf 97318121824393) (lf 3391829) (lf 97318121824393) (lf 97318121824393)) (node (lf 140200686117023) (lf 125357211287616) (lf 140200686117023) (lf 140200686117023)) (lf 52233044189211)) (node (node (lf 31338296188949) (lf 8523800679) (lf 31338296188949) (lf 31338296188949)) (node (lf 11879702699) (lf 3449251) (lf 11879702699) (lf 11879702699)) (lf 46734412128323) (lf 69825364451407)) (node (node (lf 6375612447) (lf 141304224686273) (lf 6375612447) (lf 6375612447)) (node (lf 31339772796967) (lf 12080701492) (lf 31339772796967) (lf 31339772796967)) (lf 981897982156300482) (lf 13134568226422340206660))) (node (node (node (lf 581639) (lf 59930565189677) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 3309873) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 68723570810909) (lf 119858042454056) (lf 68723570810909) (lf 68723570810909)) (lf 51133264076869)) (node (node (lf 10403111059) (lf 9372026984762366017710) (lf 10403111059) (lf 10403111059)) (node (lf 58827831877675) (lf 3391835) (lf 58827831877675) (lf 58827831877675)) (node (lf 35738356228129) (lf 15033172054) (lf 35738356228129) (lf 35738356228129)) (lf 53332555816989)) (node (node (lf 119309428007061) (lf 2072763) (lf 119309428007061) (lf 119309428007061)) (node (lf 62126769446953) (lf 3539327) (lf 62126769446953) (lf 62126769446953)) (lf 125908377247941) (lf 1144036915530023070)) (node (node (lf 14966579351) (lf 3449251) (lf 14966579351) (lf 14966579351)) (node (lf 104465954168998) (lf 15301927012) (lf 104465954168998) (lf 104465954168998)) (lf 100344827939109294114947140) (lf 57731273482311))) (node (node (node (lf 1417361) (lf 130307900350637) (lf 1417361) (lf 1417361)) (node (lf 100617059377319) (lf 3359035) (lf 100617059377319) (lf 100617059377319)) (node (lf 7084401006900703232156) (lf 126455917625396) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 52232775721043)) (node (node (lf 117108525670547) (lf 132507192107217) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288703019) (lf 3457381) (lf 3288703019) (lf 3288703019)) (node (lf 106115691323553) (lf 128657893703776) (lf 106115691323553) (lf 106115691323553)) (lf 123709890977997)) (node (node (lf 102814874558611) (lf 17249050861) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959857203) (lf 12482723845) (lf 3959857203) (lf 3959857203)) (lf 15638077639) (lf 141302345490649)) (node (node (lf 106113677910169) (lf 3326223) (lf 106113677910169) (lf 106113677910169)) (node (lf 35737953542169) (lf 12080783412) (lf 35737953542169) (lf 35737953542169)) (lf 7449747535) (lf 127558852591782))) (node (node (node (lf 647199) (lf 1957999) (lf 647199) (lf 647199)) (node (lf 57727649128487) (lf 3293509) (lf 57727649128487) (lf 57727649128487)) (node (lf 34638576148527) (lf 139650191573046) (lf 34638576148527) (lf 34638576148527)) (lf 48934106603545)) (node (node (lf 84022336846697872777953286) (lf 9445818464107210014896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15906250925) (lf 3285391) (lf 15906250925) (lf 15906250925)) (node (lf 9445602264933327044768) (lf 138554572243056) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9298167940976811278492)) (node (node (lf 6241624093) (lf 17249067199) (lf 6241624093) (lf 6241624093)) (node (lf 11363464596172608782372) (lf 15704342533) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1044953874766004360) (lf 7181475939)) (node (node (lf 3422871587) (lf 3424537) (lf 3422871587) (lf 3422871587)) (node (lf 106115288703129) (lf 15302008932) (lf 106115288703129) (lf 106115288703129)) (lf 8781650092566125297862) (lf 128108608659625))))) (node (node (node (node (node (lf 155655) (lf 132506789388457) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 3277083) (lf 11476967587) (lf 11476967587)) (node (lf 864792845495894168) (lf 16107044881) (lf 864792845495894168) (lf 864792845495894168)) (lf 12396644407632502292496)) (node (node (lf 1302663) (lf 62129856897071) (lf 1302663) (lf 1302663)) (node (lf 57727649128457) (lf 3342663) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823216672815) (lf 123157785346106) (lf 69823216672815) (lf 69823216672815)) (lf 53332287332377)) (node (node (lf 100615985504407) (lf 974947) (lf 100615985504407) (lf 100615985504407)) (node (lf 1433647) (lf 3441009) (lf 1433647) (lf 1433647)) (lf 6644342851) (lf 53332690034767)) (node (node (lf 10805813397) (lf 17114718399) (lf 10805813397) (lf 10805813397)) (node (lf 103916265447589) (lf 16912523388) (lf 103916265447589) (lf 103916265447589)) (lf 58829979607107) (lf 6913024035))) (node (node (node (lf 1089541) (lf 13355938164155175485482) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 3408169) (lf 125905424130211) (lf 125905424130211)) (node (lf 33539064504365) (lf 126454038577176) (lf 33539064504365) (lf 33539064504365)) (lf 5704933395)) (node (node (lf 1543675923) (lf 132507192058031) (lf 1543675923) (lf 1543675923)) (node (lf 97318121808009) (lf 3359063) (lf 97318121808009) (lf 97318121808009)) (node (lf 140200551833759) (lf 139650862661696) (lf 140200551833759) (lf 140200551833759)) (lf 12765561280206010400794)) (node (node (lf 84628054252200188107210760) (lf 7986667575) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819226795) (lf 3416479) (lf 12819226795) (lf 12819226795)) (lf 11953940561512599404548) (lf 123710025195727)) (node (node (lf 6375596055) (lf 1157564759124213952) (lf 6375596055) (lf 6375596055)) (node (lf 34638307680279) (lf 12885426183) (lf 34638307680279) (lf 34638307680279)) (lf 1679437) (lf 130307766132933))) (node (node (node (lf 1122313) (lf 68727060930637) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 3473717) (lf 30239724216359) (lf 30239724216359)) (node (lf 139101174472891) (lf 131952670539816) (lf 139101174472891) (lf 139101174472891)) (lf 12544182333624451366932)) (node (node (lf 46732801122323) (lf 1974385) (lf 46732801122323) (lf 46732801122323)) (node (lf 96218878664867) (lf 3318163) (lf 96218878664867) (lf 96218878664867)) (node (lf 11806208975238779568160) (lf 16912449622) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 68725718605853)) (node (node (lf 7969822190145161576584) (lf 1925307) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106114751783081) (lf 1187845) (lf 106114751783081) (lf 106114751783081)) (lf 12027664488512300269574) (lf 53332690018337)) (node (node (lf 53330676293663) (lf 3178765) (lf 53330676293663) (lf 53330676293663)) (node (lf 1515577) (lf 16107044871) (lf 1515577) (lf 1515577)) (lf 14027432133) (lf 61029808136231))) (node (node (node (lf 1417373) (lf 132507057823917) (lf 1417373) (lf 1417373)) (node (lf 127005875298467) (lf 3277119) (lf 127005875298467) (lf 127005875298467)) (node (lf 9298023808193998979228) (lf 102266795671606) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 48934106488855)) (node (node (lf 117110136348821) (lf 141303419363537) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094042157) (lf 3457383) (lf 4094042157) (lf 4094042157)) (node (lf 141300197728441) (lf 128658162139236) (lf 141300197728441) (lf 141300197728441)) (lf 121510733455517)) (node (node (lf 981886983818403986) (lf 1153060608667254972) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3691405331) (lf 14228168788) (lf 3691405331) (lf 3691405331)) (lf 15638077637) (lf 123709890961569)) (node (node (lf 123708011454621) (lf 3277077) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362543145) (lf 12885426193) (lf 4362543145) (lf 4362543145)) (lf 7449862223) (lf 57731273498665)))) (node (node (node (node (lf 548899) (lf 1925227) (lf 548899) (lf 548899)) (node (lf 24741763391523) (lf 3244321) (lf 24741763391523) (lf 24741763391523)) (node (lf 34638576115755) (lf 17046683665) (lf 34638576115755) (lf 34638576115755)) (lf 132505178595533)) (node (node (lf 1695903) (lf 61030076833839) (lf 1695903) (lf 1695903)) (node (lf 89464347826477860678582280) (lf 3342667) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115691405487) (lf 131953878499386) (lf 106115691405487) (lf 106115691405487)) (lf 15101272277)) (node (node (lf 819742003801809030) (lf 811059) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 7449485359) (lf 3359091) (lf 7449485359) (lf 7449485359)) (lf 5570650179) (lf 69825498701911)) (node (node (lf 14832345237) (lf 141304359002353) (lf 14832345237) (lf 14832345237)) (node (lf 103366442524836) (lf 1187847) (lf 103366442524836) (lf 103366442524836)) (lf 120410416455883) (lf 59930430972003))) (node (node (node (lf 1122437) (lf 131407411765419) (lf 1122437) (lf 1122437)) (node (lf 99517413531813) (lf 3195179) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570860061) (lf 139648178307096) (lf 68723570860061) (lf 68723570860061)) (lf 6107586627)) (node (node (lf 1812127763) (lf 131407411994831) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034123428) (lf 3490135) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9371810785588751483038) (lf 125358553464916) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 14967070923)) (node (node (lf 119307280507029) (lf 7919697976) (lf 119307280507029) (lf 119307280507029)) (node (lf 16040583343) (lf 3539325) (lf 16040583343) (lf 16040583343)) (lf 15369543875) (lf 140202833862815)) (node (node (lf 10805829783) (lf 3219847) (lf 10805829783) (lf 10805829783)) (node (lf 93696104703966975552176150) (lf 704519) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7315497035) (lf 129757943210180))) (node (node (node (lf 368657) (lf 110016382146554406048989228) (lf 368657) (lf 368657)) (node (lf 56628540203047) (lf 3408183) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557138605) (lf 102266661453876) (lf 106115557138605) (lf 106115557138605)) (lf 121510330671253)) (node (node (lf 46732801187861) (lf 62129722695729) (lf 46732801187861) (lf 46732801187861)) (node (lf 129205167022243) (lf 3440993) (lf 129205167022243) (lf 129205167022243)) (node (lf 106115691421881) (lf 126458467762266) (lf 106115691421881) (lf 106115691421881)) (lf 68725987057741)) (node (node (lf 50031738740763) (lf 68726792364093) (lf 50031738740763) (lf 50031738740763)) (node (lf 132503030833321) (lf 10201636888) (lf 132503030833321) (lf 132503030833321)) (lf 15503843527) (lf 12986944728738600517664)) (node (node (lf 53330676293657) (lf 3293453) (lf 53330676293657) (lf 53330676293657)) (node (lf 35737953558569) (lf 17046683655) (lf 35737953558569) (lf 35737953558569)) (lf 15906480325) (lf 108203214782563847118569510))) (node (node (node (lf 253969) (lf 139104127590573) (lf 253969) (lf 253969)) (node (lf 8486322021408760414342) (lf 3408193) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356244511) (lf 119858981978166) (lf 35738356244511) (lf 35738356244511)) (lf 103367511432038939215151126)) (node (node (lf 7822230220957885309060) (lf 132507057856689) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7315365933) (lf 3359083) (lf 7315365933) (lf 7315365933)) (node (lf 106115288670369) (lf 128658296356966) (lf 106115288670369) (lf 106115288670369)) (lf 139103322218709)) (node (node (lf 1946378261) (lf 1720444884563640382) (lf 1946378261) (lf 1946378261)) (node (lf 33538930286643) (lf 14630821978) (lf 33538930286643) (lf 33538930286643)) (lf 15638143185) (lf 9445746397716005191888)) (node (node (lf 8265006124671624773776) (lf 3211543) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115288719541) (lf 704529) (lf 106115288719541) (lf 106115288719541)) (lf 16040730831) (lf 7584161893)))) (node (node (node (node (lf 1597573) (lf 59930565173291) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 3178789) (lf 29140078370853) (lf 29140078370853)) (node (lf 11584834534455804051482) (lf 100065759117336) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 15101206733)) (node (node (lf 270353) (lf 69826438291503) (lf 270353) (lf 270353)) (node (lf 92919941079177) (lf 3244369) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691372703) (lf 12885606464) (lf 106115691372703) (lf 106115691372703)) (lf 123159866671256)) (node (node (lf 31337759301653) (lf 974951) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228243495) (lf 3506547) (lf 4228243495) (lf 4228243495)) (lf 13624729795) (lf 52232909938767)) (node (node (lf 2214846491) (lf 141304358904001) (lf 2214846491) (lf 2214846491)) (node (lf 846777897163456660) (lf 11274616839) (lf 846777897163456660) (lf 846777897163456660)) (lf 120410416439491) (lf 59930430971973))) (node (node (node (lf 73735) (lf 68727060930667) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 3178801) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723839311917) (lf 105564391079976) (lf 68723839311917) (lf 68723839311917)) (lf 48933972369429)) (node (node (lf 82814444134824463330082835) (lf 140203773452495) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8560118009301034107016) (lf 3277145) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 35738356260921) (lf 138552693194836) (lf 35738356260921) (lf 35738356260921)) (lf 53332555817045)) (node (node (lf 119307817394325) (lf 2089213) (lf 119307817394325) (lf 119307817394325)) (node (lf 62125695688745) (lf 3441023) (lf 62125695688745) (lf 62125695688745)) (lf 14295867589) (lf 1008928926708908190)) (node (node (lf 12819095707) (lf 3326211) (lf 12819095707) (lf 12819095707)) (node (lf 105015777091735) (lf 15033171975) (lf 105015777091735) (lf 105015777091735)) (lf 6241755205) (lf 129757741613220))) (node (node (node (lf 630829) (lf 132507057873069) (lf 630829) (lf 630829)) (node (lf 96218610196643) (lf 3522871) (lf 96218610196643) (lf 96218610196643)) (node (lf 139101174472861) (lf 119858847760436) (lf 139101174472861) (lf 139101174472861)) (lf 118761551593620)) (node (node (lf 99516071190675) (lf 13577312605488242360368) (lf 99516071190675) (lf 99516071190675)) (node (lf 1053944578930204834) (lf 3375461) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 106115691389105) (lf 139652607492186) (lf 106115691389105) (lf 106115691389105)) (lf 105180088500219139439820828)) (node (node (lf 87421711769747) (lf 1711436585126035516) (lf 87421711769747) (lf 87421711769747)) (node (lf 8855234388183685070992) (lf 12080685108) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14564253893) (lf 123710025212121)) (node (node (lf 88521357631641) (lf 3244303) (lf 88521357631641) (lf 88521357631641)) (node (lf 3825655849) (lf 11274616849) (lf 3825655849) (lf 3825655849)) (lf 5436465227) (lf 130857454854342))) (node (node (node (lf 385031) (lf 9298240007368015970476) (lf 385031) (lf 385031)) (node (lf 31338833174565) (lf 3178821) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823350956087) (lf 128655075131446) (lf 69823350956087) (lf 69823350956087)) (lf 1777753)) (node (node (lf 47832447000599) (lf 141303419314353) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906218155) (lf 3178861) (lf 15906218155) (lf 15906218155)) (node (lf 9445602264933595545776) (lf 131957099724906) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 139103053717709)) (node (node (lf 6241394717) (lf 14093884494345342271550) (lf 6241394717) (lf 6241394717)) (node (lf 33538661834773) (lf 15301910628) (lf 33538661834773) (lf 33538661834773)) (lf 1044949476048404616) (lf 9445746397715736690848)) (node (node (lf 2885984291) (lf 3326231) (lf 2885984291) (lf 2885984291)) (node (lf 106115288719513) (lf 15033171985) (lf 106115288719513) (lf 106115288719513)) (lf 14966972615) (lf 13282160193960349040680)))) (node (node (node (node (lf 1335443) (lf 13355938164705535475786) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 3162407) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 855787295844155546) (lf 10201251864) (lf 855787295844155546) (lf 855787295844155546)) (lf 8855446076609906966672)) (node (node (lf 1319057) (lf 132507192090831) (lf 1319057) (lf 1319057)) (node (lf 128104984289447) (lf 3424597) (lf 128104984289447) (lf 128104984289447)) (node (lf 105015911309487) (lf 126456722931776) (lf 105015911309487) (lf 105015911309487)) (lf 51133398278171)) (node (node (lf 48930482233365) (lf 8523800663) (lf 48930482233365) (lf 48930482233365)) (node (lf 11879702695) (lf 3187075) (lf 11879702695) (lf 11879702695)) (lf 55530505150531) (lf 69825364451359)) (node (node (lf 2080595991) (lf 141304224555201) (lf 2080595991) (lf 2080595991)) (node (lf 31339772796951) (lf 12214255623) (lf 31339772796951) (lf 31339772796951)) (lf 1053955576194228418) (lf 13134568226422340206628))) (node (node (node (lf 1122439) (lf 68726792478797) (lf 1122439) (lf 1122439)) (node (lf 8412526040113757855876) (lf 3326257) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 95507501207548606221221916) (lf 123156577386536) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 51133264076821)) (node (node (lf 84672462880915) (lf 8855513644349823500462) (lf 84672462880915) (lf 84672462880915)) (node (lf 58827831894059) (lf 3440987) (lf 58827831894059) (lf 58827831894059)) (node (lf 35738222010417) (lf 15301640278) (lf 35738222010417) (lf 35738222010417)) (lf 51133398294605)) (node (node (lf 6789122479188201341064) (lf 2089195) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 91880723694654925561987088) (lf 57349) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8412670172895966150788) (lf 1843297)) (node (node (lf 14966841503) (lf 3482023) (lf 14966841503) (lf 14966841503)) (node (lf 104465954168982) (lf 15435874311) (lf 104465954168982) (lf 104465954168982)) (lf 14027432139) (lf 57731273482279))) (node (node (node (lf 1679505) (lf 139104127639757) (lf 1679505) (lf 1679505)) (node (lf 127005338443943) (lf 3391803) (lf 127005338443943) (lf 127005338443943)) (node (lf 9298023808194401697964) (lf 128654940913716) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 48934106587207)) (node (node (lf 117110136283283) (lf 132507192107185) (lf 117110136283283) (lf 117110136283283)) (node (lf 3020251173) (lf 3539301) (lf 3020251173) (lf 3020251173)) (node (lf 141300197744817) (lf 131956428636256) (lf 141300197744817) (lf 141300197744817)) (lf 139103322218715)) (node (node (lf 120409073885339) (lf 16980484317) (lf 120409073885339) (lf 120409073885339)) (node (lf 3557187619) (lf 12483338298) (lf 3557187619) (lf 3557187619)) (lf 14027382921) (lf 123710025179297)) (node (node (lf 123705863954585) (lf 3490067) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362543157) (lf 12214255633) (lf 4362543157) (lf 4362543157)) (lf 5302214727) (lf 130857387475110))) (node (node (node (lf 9961593105864873607174) (lf 62129856929895) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 57727112241161) (lf 3342661) (lf 57727112241161) (lf 57727112241161)) (node (lf 34638576148511) (lf 105565599039546) (lf 34638576148511) (lf 34638576148511)) (lf 6510288983)) (node (node (lf 84023517438318590189256710) (lf 8892402629997261095088) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12684992677) (lf 3309935) (lf 12684992677) (lf 12684992677)) (node (lf 9445602263833815416992) (lf 139654083887216) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 9298154428528259072156)) (node (node (lf 10805813403) (lf 141304358887647) (lf 10805813403) (lf 10805813403)) (node (lf 11363464596172608782356) (lf 15704563818) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1663051) (lf 6778806339)) (node (node (lf 6644097059) (lf 3490073) (lf 6644097059) (lf 6644097059)) (node (lf 101716973658265) (lf 15435874321) (lf 101716973658265) (lf 101716973658265)) (lf 1712209) (lf 16175145191))))) (node (node (node (node (node (lf 286727) (lf 15638241449) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 3522847) (lf 11476983971) (lf 11476983971)) (node (lf 864792845361676440) (lf 16107315312) (lf 864792845361676440) (lf 864792845361676440)) (lf 12396716465226540220432)) (node (node (lf 1433735) (lf 69826572574799) (lf 1433735) (lf 1433735)) (node (lf 89462576903014139050622984) (lf 3162443) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 69823216672799) (lf 125356808634426) (lf 69823216672799) (lf 69823216672799)) (lf 5973385241)) (node (node (lf 100615985488019) (lf 974931) (lf 100615985488019) (lf 100615985488019)) (node (lf 3288719403) (lf 3457393) (lf 3288719403) (lf 3288719403)) (lf 5033746499) (lf 69825498701915)) (node (node (lf 12684894365) (lf 17114587327) (lf 12684894365) (lf 12684894365)) (node (lf 103916265447573) (lf 17046683653) (lf 103916265447573) (lf 103916265447573)) (lf 12175256455500821782594) (lf 7181459523))) (node (node (node (lf 172037) (lf 16040960235) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 3424553) (lf 99517413499043) (lf 99517413499043)) (node (lf 33539064504349) (lf 128653061865496) (lf 33539064504349) (lf 33539064504349)) (lf 6107619411)) (node (node (lf 1812111379) (lf 140203907735759) (lf 1812111379) (lf 1812111379)) (node (lf 128104984289445) (lf 3408215) (lf 128104984289445) (lf 128104984289445)) (node (lf 7084410014100092207262) (lf 14227783764) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 12765570287405265141786)) (node (node (lf 88520954929301) (lf 7986815065) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040452267) (lf 3441021) (lf 16040452267) (lf 16040452267)) (lf 11953940565910645915652) (lf 140202833862875)) (node (node (lf 6375858207) (lf 3162371) (lf 6375858207) (lf 6375858207)) (node (lf 30239992635415) (lf 12886007872) (lf 30239992635415) (lf 30239992635415)) (lf 5436448843) (lf 130307766132901))) (node (node (node (lf 11342651529) (lf 68727060930605) (lf 11342651529) (lf 11342651529)) (node (lf 56628003282983) (lf 3506485) (lf 56628003282983) (lf 56628003282983)) (node (lf 103916399665325) (lf 138549740404776) (lf 103916399665325) (lf 103916399665325)) (lf 12544200348022960848916)) (node (node (lf 29139004497941) (lf 62129856946281) (lf 29139004497941) (lf 29139004497941)) (node (lf 102815948431523) (lf 3342687) (lf 102815948431523) (lf 102815948431523)) (node (lf 11806208975238779502624) (lf 17046683734) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 53332555767885)) (node (node (lf 7969822190145161560200) (lf 1794235) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132503030849705) (lf 1089553) (lf 132503030849705) (lf 132503030849705)) (lf 12027736546106338197510) (lf 53332555800657)) (node (node (lf 35736342732825) (lf 3195149) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737953558581) (lf 16107233392) (lf 35737953558581) (lf 35737953558581)) (lf 14832771277) (lf 108203214782563847118798918))) (node (node (node (lf 1679517) (lf 139104396091597) (lf 1679517) (lf 1679517)) (node (lf 127005875364007) (lf 3309887) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564735) (lf 105565330604086) (lf 1564735) (lf 1564735)) (lf 52232641470535)) (node (node (lf 6641530511650192507012) (lf 141303419363505) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7315267629) (lf 3506535) (lf 7315267629) (lf 7315267629)) (node (lf 106115557105825) (lf 131956697071716) (lf 106115557105825) (lf 106115557105825)) (lf 139103053766861)) (node (node (lf 981886983952621714) (lf 2089087) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3959840803) (lf 704517) (lf 3959840803) (lf 3959840803)) (lf 14027366537) (lf 141302345474257)) (node (node (lf 123708011454617) (lf 3293461) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362543129) (lf 12886089792) (lf 4362543129) (lf 4362543129)) (lf 14027448523) (lf 7584161895)))) (node (node (node (node (lf 9518817198302440767492) (lf 61030211084387) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 3277089) (lf 29139809902627) (lf 29139809902627)) (node (lf 34638576115739) (lf 17046839422) (lf 34638576115739) (lf 34638576115739)) (lf 15101206735)) (node (node (lf 1695919) (lf 69826438324303) (lf 1695919) (lf 1695919)) (node (lf 89464347826477860678565896) (lf 3457357) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 106115691405471) (lf 138550948364346) (lf 106115691405471) (lf 106115691405471)) (lf 123709622493337)) (node (node (lf 819742003734659206) (lf 679987) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3154468903) (lf 3391859) (lf 3154468903) (lf 3154468903)) (lf 6644392003) (lf 53332690001951)) (node (node (lf 14832607389) (lf 141304359002337) (lf 14832607389) (lf 14832607389)) (node (lf 103366442524820) (lf 1187975) (lf 103366442524820) (lf 103366442524820)) (lf 129206509478091) (lf 57731139264549))) (node (node (node (lf 1220741) (lf 1071986469458493610) (lf 1220741) (lf 1220741)) (node (lf 125905692598437) (lf 3244331) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738221977645) (lf 98967321215016) (lf 35738221977645) (lf 35738221977645)) (lf 6107586579)) (node (node (lf 3422740499) (lf 131407411994799) (lf 3422740499) (lf 3422740499)) (node (lf 8560081976655523119240) (lf 3539287) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9371810785588483047582) (lf 126458065109076) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 14967070875)) (node (node (lf 101715631349911) (lf 7919566904) (lf 101715631349911) (lf 101715631349911)) (node (lf 8781505959783715651750) (lf 3359103) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 117111747289283) (lf 140202699612367)) (node (node (lf 12819112095) (lf 3227907) (lf 12819112095) (lf 12819112095)) (node (lf 93696104730989123407757334) (lf 1106006) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 5436448837) (lf 129757943210148))) (node (node (node (lf 630801) (lf 132507057873125) (lf 630801) (lf 630801)) (node (lf 88858040197222780681601030) (lf 3424567) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115557138589) (lf 105565196386356) (lf 106115557138589) (lf 106115557138589)) (lf 120960776315076)) (node (node (lf 83417800140907063963435012) (lf 13577312605488510992464) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 837765199746654370) (lf 3473761) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 106115691421873) (lf 128657491050586) (lf 106115691421873) (lf 106115691421873)) (lf 68725987057693)) (node (node (lf 50031738707987) (lf 208915598770268) (lf 50031738707987) (lf 50031738707987)) (node (lf 132504104607917) (lf 11274616837) (lf 132504104607917) (lf 132504104607917)) (lf 127007486173379) (lf 12986944728738600452128)) (node (node (lf 87045020344130017658339344) (lf 3326221) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35737953558553) (lf 17046757502) (lf 35737953558553) (lf 35737953558553)) (lf 15906611405) (lf 108203214782563297027211302))) (node (node (node (lf 385041) (lf 9298240007368016167116) (lf 385041) (lf 385041)) (node (lf 8486322024707295297670) (lf 3440961) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823350956091) (lf 123157516910646) (lf 69823350956091) (lf 69823350956091)) (lf 103367511405016791359471638)) (node (node (lf 1237015) (lf 141303419347153) (lf 1237015) (lf 1237015)) (node (lf 11879686315) (lf 3391851) (lf 11879686315) (lf 11879686315)) (node (lf 141300197695649) (lf 131956831289446) (lf 141300197695649) (lf 141300197695649)) (lf 123709890928797)) (node (node (lf 6241361947) (lf 1720444884563509310) (lf 6241361947) (lf 6241361947)) (node (lf 31339638579237) (lf 15033171973) (lf 31339638579237) (lf 31339638579237)) (lf 15638077577) (lf 8302034753247350751392)) (node (node (lf 8265006124671490523280) (lf 3227927) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 101717107974313) (lf 1187926) (lf 101717107974313) (lf 101717107974313)) (lf 13893198023) (lf 62129454227497)))) (node (node (node (node (lf 1204359) (lf 61030076801099) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 3195173) (lf 55528357437477) (lf 55528357437477)) (node (lf 11584825526706189451290) (lf 102264782405656) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 16174948557)) (node (node (lf 401425) (lf 110620845065368920025317422) (lf 401425) (lf 401425)) (node (lf 128104447402149) (lf 3342673) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200686117047) (lf 119859653066816) (lf 140200686117047) (lf 140200686117047)) (lf 1794139)) (node (node (lf 48929945346069) (lf 974935) (lf 48929945346069) (lf 48929945346069)) (node (lf 7449468967) (lf 3539315) (lf 7449468967) (lf 7449468967)) (lf 111063963566275) (lf 69825364451415)) (node (node (lf 2214846487) (lf 141304358772929) (lf 2214846487) (lf 2214846487)) (node (lf 1499191) (lf 11275395112) (lf 1499191) (lf 1499191)) (lf 129206509461699) (lf 59930430971941))) (node (node (node (lf 188423) (lf 68726792478821) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 3211569) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723839311901) (lf 116559507521576) (lf 68723839311901) (lf 68723839311901)) (lf 51132995625029)) (node (node (lf 10134659219) (lf 140203773452463) (lf 10134659219) (lf 10134659219)) (node (lf 1400875) (lf 3342681) (lf 1400875) (lf 1400875)) (node (lf 35738356260913) (lf 139652204838996) (lf 35738356260913) (lf 35738356260913)) (lf 53332555817037)) (node (node (lf 101715094446217) (lf 2072811) (lf 101715094446217) (lf 101715094446217)) (node (lf 62126769446959) (lf 3473791) (lf 62126769446959) (lf 62126769446959)) (lf 15369609413) (lf 1144037465621479582)) (node (node (lf 14966579355) (lf 3350935) (lf 14966579355) (lf 14966579355)) (node (lf 101717107859607) (lf 15033491552) (lf 101717107859607) (lf 101717107859607)) (lf 7315497029) (lf 1892455))) (node (node (node (lf 9887797121271134814212) (lf 139104127639781) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100616656707747) (lf 3178809) (lf 100616656707747) (lf 100616656707747)) (node (lf 139100905971885) (lf 123157382692916) (lf 139100905971885) (lf 139100905971885)) (lf 120960574849172)) (node (node (lf 117108257235091) (lf 13577312604388730732592) (lf 117108257235091) (lf 117108257235091)) (node (lf 1053944579064422562) (lf 3391845) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 106115691389089) (lf 125359358771296) (lf 106115691389089) (lf 106115691389089)) (lf 105181121531399715726917660)) (node (node (lf 102815008792731) (lf 1711436585126035516) (lf 102815008792731) (lf 102815008792731)) (node (lf 8855301943827497320592) (lf 12214255621) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15637995717) (lf 141302345490653)) (node (node (lf 106113677910173) (lf 3260687) (lf 106113677910173) (lf 106113677910173)) (node (lf 3825655833) (lf 11275477032) (lf 3825655833) (lf 3825655833)) (lf 5436465223) (lf 130857454854310))) (node (node (node (lf 647175) (lf 9298226494919463764140) (lf 647175) (lf 647175)) (node (lf 57727112241189) (lf 3195205) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823350956079) (lf 131953610063926) (lf 69823350956079) (lf 69823350956079)) (lf 53332287348821)) (node (node (lf 47832446984211) (lf 132506789224625) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879686309) (lf 3342701) (lf 11879686309) (lf 11879686309)) (node (lf 9445602264933595545760) (lf 138554169589866) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 139103053717661)) (node (node (lf 4093878293) (lf 17249067247) (lf 4093878293) (lf 4093878293)) (node (lf 33538930286629) (lf 15435874309) (lf 33538930286629) (lf 33538930286629)) (lf 1044953874094915720) (lf 9445746396616225063072)) (node (node (lf 6644080675) (lf 3375385) (lf 6644080675) (lf 6644080675)) (node (lf 101717107875993) (lf 15033573472) (lf 101717107875993) (lf 101717107875993)) (lf 16040714439) (lf 132506789404901)))) (node (node (node (node (lf 1597587) (lf 13355938164705535475754) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 3211559) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548349) (lf 119856968712216) (lf 1548349) (lf 1548349)) (lf 5839167571)) (node (node (lf 1450129) (lf 132507192090799) (lf 1450129) (lf 1450129)) (node (lf 101716168335497) (lf 3473749) (lf 101716168335497) (lf 101716168335497)) (node (lf 105015911309471) (lf 128655746220096) (lf 105015911309471) (lf 105015911309471)) (lf 52232909905947)) (node (node (lf 48930482233353) (lf 8523800631) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819243183) (lf 3219847) (lf 12819243183) (lf 12819243183)) (lf 55531042021443) (lf 69825364418639)) (node (node (lf 4228112411) (lf 141303419248833) (lf 4228112411) (lf 4228112411)) (node (lf 34638441930791) (lf 12214919222) (lf 34638441930791) (lf 34638441930791)) (lf 1053962173398221003) (lf 13134550210374361710628))) (node (node (node (lf 1237127) (lf 68726792478765) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 3375413) (lf 1368103) (lf 1368103)) (node (lf 106115557187765) (lf 125355600674856) (lf 106115557187765) (lf 106115557187765)) (lf 48933972254741)) (node (node (lf 1220629) (lf 9372026984762365821102) (lf 1220629) (lf 1220629)) (node (lf 58827831861283) (lf 3490139) (lf 58827831861283) (lf 58827831861283)) (node (lf 35738222010401) (lf 15435874390) (lf 35738222010401) (lf 35738222010401)) (lf 68725718605909)) (node (node (lf 7969714099905612644488) (lf 2089179) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 91882494582086001678942224) (lf 1089543) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1630279) (lf 53332690051161)) (node (node (lf 8191210140627843104918) (lf 3514795) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101167352037526) (lf 15436144742) (lf 101167352037526) (lf 101167352037526)) (lf 13758980293) (lf 61029942616135))) (node (node (node (lf 1286277) (lf 139104127639725) (lf 1286277) (lf 1286277)) (node (lf 127005875314855) (lf 3440955) (lf 127005875314855) (lf 127005875314855)) (node (lf 9298023808194401697948) (lf 131953475846196) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 48934106587159)) (node (node (lf 99516339658901) (lf 141303419363561) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094009387) (lf 3359079) (lf 4094009387) (lf 4094009387)) (node (lf 141300197744801) (lf 138553498501216) (lf 141300197744801) (lf 141300197744801)) (lf 123709890977949)) (node (node (lf 102815008776339) (lf 16980484285) (lf 102815008776339) (lf 102815008776339)) (node (lf 3557187603) (lf 12885426181) (lf 3557187603) (lf 3557187603)) (lf 15638143175) (lf 141302345490641)) (node (node (lf 123708011454623) (lf 3178773) (lf 123708011454623) (lf 123708011454623)) (node (lf 31339638497305) (lf 12215001142) (lf 31339638497305) (lf 31339638497305)) (lf 7449731147) (lf 1908841))) (node (node (node (lf 1302673) (lf 69826572574827) (lf 1302673) (lf 1302673)) (node (lf 31339370061861) (lf 3162439) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823216705591) (lf 116560715481146) (lf 69823216705591) (lf 69823216705591)) (lf 53332287348761)) (node (node (lf 84023517546408279781031942) (lf 9445818464107209818288) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15906218149) (lf 3342703) (lf 15906218149) (lf 15906218149)) (node (lf 1597507) (lf 139654889193596) (lf 1597507) (lf 1597507)) (lf 9298167940976408625308)) (node (node (lf 10537361557) (lf 141304358887615) (lf 10537361557) (lf 10537361557)) (node (lf 11363446580124630417428) (lf 16107044869) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 50033081294923) (lf 6778806307)) (node (node (lf 6644129827) (lf 3162395) (lf 6644129827) (lf 6644129827)) (node (lf 106115288604825) (lf 15436226662) (lf 106115288604825) (lf 106115288604825)) (lf 53331750412365) (lf 132506789404841))))) (node (node (node (node (node (lf 286739) (lf 16175145129) (lf 286739) (lf 286739)) (node (lf 93469629776035) (lf 3178785) (lf 93469629776035) (lf 93469629776035)) (node (lf 1531963) (lf 16912449553) (lf 1531963) (lf 1531963)) (lf 14027448525)) (node (node (lf 1695879) (lf 69826572574767) (lf 1695879) (lf 1695879)) (node (lf 89464347790445215167578120) (lf 3195211) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 96111964126363120197550110) (lf 126456320278586) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 6510288921)) (node (node (lf 711652314142883974) (lf 974899) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3288719399) (lf 3482023) (lf 3288719399) (lf 3288719399)) (lf 5570617411) (lf 53332690034719)) (node (node (lf 14832378013) (lf 140203773386943) (lf 14832378013) (lf 14832378013)) (node (lf 101716973625493) (lf 17046741118) (lf 101716973625493) (lf 101716973625493)) (lf 12175328513094859710530) (lf 7181459491))) (node (node (node (lf 303109) (lf 131407546245323) (lf 303109) (lf 303109)) (node (lf 125905692565667) (lf 3522857) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723570860085) (lf 131951596797976) (lf 68723570860085) (lf 68723570860085)) (lf 5839151171)) (node (node (lf 3422724115) (lf 140203907735727) (lf 3422724115) (lf 3422724115)) (node (lf 101716168319113) (lf 3424599) (lf 101716168319113) (lf 101716168319113)) (node (lf 9371810785588751548590) (lf 119860995244116) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 14967087323)) (node (node (lf 84122774184073) (lf 7047159865) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819226791) (lf 3473789) (lf 12819226791) (lf 12819226791)) (lf 13758931139) (lf 123710025195679)) (node (node (lf 86441664369572614550798358) (lf 3187075) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 93696104730989123407855654) (lf 14227767303) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5167996997) (lf 128108474179749))) (node (node (node (lf 6198790635083801870468) (lf 68726792429645) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628540153895) (lf 3522869) (lf 56628540153895) (lf 56628540153895)) (node (lf 103916399665309) (lf 139649252048936) (lf 103916399665309) (lf 103916399665309)) (lf 121510599237829)) (node (node (lf 46731190542357) (lf 62129856913489) (lf 46731190542357) (lf 46731190542357)) (node (lf 129204227498147) (lf 3375457) (lf 129204227498147) (lf 129204227498147)) (node (lf 11806208975238511067168) (lf 123159932829786) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 68725987057749)) (node (node (lf 1269787) (lf 1144052859522465978) (lf 1269787) (lf 1269787)) (node (lf 132504104607919) (lf 1187973) (lf 132504104607919) (lf 132504104607919)) (lf 13893165251) (lf 53332555800609)) (node (node (lf 53328528777241) (lf 3244301) (lf 53328528777241) (lf 53328528777241)) (node (lf 31339772813337) (lf 16912449543) (lf 31339772813337) (lf 31339772813337)) (lf 15906513101) (lf 108203214782563847118798886))) (node (node (node (lf 1679533) (lf 139104396091565) (lf 1679533) (lf 1679533)) (node (lf 6715398561535624495238) (lf 3350935) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738356244535) (lf 116560447045686) (lf 35738356244535) (lf 35738356244535)) (lf 47834326425623)) (node (node (lf 7822122132367603810436) (lf 132507191877809) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094009381) (lf 3178857) (lf 4094009381) (lf 4094009381)) (node (lf 141300197728433) (lf 138553766936676) (lf 141300197728433) (lf 141300197728433)) (lf 139103053766813)) (node (node (lf 1286173) (lf 69826438225983) (lf 1286173) (lf 1286173)) (node (lf 3959840787) (lf 1089622) (lf 3959840787) (lf 3959840787)) (lf 15638143173) (lf 123709890896033)) (node (node (lf 7084274890716363292816) (lf 3326229) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 3825541145) (lf 14227767313) (lf 3825541145) (lf 3825541145)) (lf 14027448519) (lf 62129454243881)))) (node (node (node (node (lf 1204357) (lf 61030211084331) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 3293473) (lf 55528088969251) (lf 55528088969251)) (node (lf 32439015923739) (lf 92369177608216) (lf 32439015923739) (lf 32439015923739)) (lf 16174948559)) (node (node (lf 927837191354318982) (lf 69826438324271) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318121824421) (lf 3178833) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200686117051) (lf 139650460008506) (lf 140200686117051) (lf 140200686117051)) (lf 14564368537)) (node (node (lf 1253401) (lf 1666396739890462770) (lf 1253401) (lf 1253401)) (node (lf 4228243499) (lf 3424627) (lf 4228243499) (lf 4228243499)) (lf 13356277955) (lf 69825498701903)) (node (node (lf 8117414157133615939732) (lf 141304359002305) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101167217803412) (lf 10200743943) (lf 101167217803412) (lf 101167217803412)) (lf 120410282221763) (lf 59930162520133))) (node (node (node (lf 1351813) (lf 1941613) (lf 1351813) (lf 1351813)) (node (lf 125906229469349) (lf 3260715) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738221977629) (lf 100066832859176) (lf 35738221977629) (lf 35738221977629)) (lf 1744981)) (node (node (lf 5570224147) (lf 140203773485263) (lf 5570224147) (lf 5570224147)) (node (lf 8560118005452542083208) (lf 3178841) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9371806279240076607646) (lf 128657088397396) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 999920078253801626)) (node (node (lf 119307817394327) (lf 64878166081592) (lf 119307817394327) (lf 119307817394327)) (node (lf 1450033) (lf 3383707) (lf 1450033) (lf 1450033)) (lf 125907840311491) (lf 140202699612319)) (node (node (lf 14966595743) (lf 3260675) (lf 14966595743) (lf 14966595743)) (node (lf 93696104730988573316399126) (lf 14630469639) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6241787981) (lf 1062977070777794724))) (node (node (node (lf 368669) (lf 139104396091627) (lf 368669) (lf 368669)) (node (lf 88859811084653856798556166) (lf 3473719) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139101174472885) (lf 116560312827956) (lf 139101174472885) (lf 139101174472885)) (lf 990910679573102740)) (node (node (lf 83418980732527781374738436) (lf 13577312605488510992432) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1053937981860438178) (lf 3490145) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 106115691421857) (lf 131956025983066) (lf 106115691421857) (lf 106115691421857)) (lf 68725718556749)) (node (node (lf 10404224882845128286226) (lf 208915598770236) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132504104607913) (lf 11275378728) (lf 132504104607913) (lf 132504104607913)) (lf 1035941177349128326) (lf 12986944728738332016672)) (node (node (lf 87046200935750735069642768) (lf 3162383) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4362543159) (lf 10200743953) (lf 4362543159) (lf 4362543159)) (lf 8707854109071898132676) (lf 131407277777063))) (node (node (node (lf 647185) (lf 9298240007368016167084) (lf 647185) (lf 647185)) (node (lf 1384489) (lf 3522881) (lf 1384489) (lf 1384489)) (node (lf 35738356211759) (lf 125356540198966) (lf 35738356211759) (lf 35738356211759)) (lf 103367511432038939215052822)) (node (node (lf 47830433718291) (lf 141303419347121) (lf 47830433718291) (lf 47830433718291)) (node (lf 11611234469) (lf 3441003) (lf 11611234469) (lf 11611234469)) (node (lf 141300197630113) (lf 138553901154406) (lf 141300197630113) (lf 141300197630113)) (lf 139103322218701)) (node (node (lf 2214830101) (lf 1720444884026638398) (lf 2214830101) (lf 2214830101)) (node (lf 31339638579221) (lf 15033475168) (lf 31339638579221) (lf 31339638579221)) (lf 1044953874766020804) (lf 9445746397716005191840)) (node (node (lf 1335331) (lf 3277079) (lf 1335331) (lf 1335331)) (node (lf 101717107974297) (lf 14630469649) (lf 101717107974297) (lf 101717107974297)) (lf 14966972619) (lf 7047258153)))) (node (node (node (node (lf 1335431) (lf 61030076801067) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 3227941) (lf 55528894308389) (lf 55528894308389)) (node (lf 11584834533905444192282) (lf 105563317338136) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 132506252353741)) (node (node (lf 663569) (lf 132507192090855) (lf 663569) (lf 663569)) (node (lf 101716705222823) (lf 3375445) (lf 101716705222823) (lf 101716705222823)) (node (lf 140200686117039) (lf 123158187999296) (lf 140200686117039) (lf 140200686117039)) (lf 52233044189259)) (node (node (lf 31338296188951) (lf 974903) (lf 31338296188951) (lf 31338296188951)) (node (lf 7449600047) (lf 3252619) (lf 7449600047) (lf 7449600047)) (lf 1613893) (lf 52232909938719)) (node (node (lf 4228128799) (lf 141304224686305) (lf 4228128799) (lf 4228128799)) (node (lf 34638441930803) (lf 12080021511) (lf 34638441930803) (lf 34638441930803)) (lf 129207314800843) (lf 57731139018789))) (node (node (node (lf 319495) (lf 59930565189709) (lf 319495) (lf 319495)) (node (lf 8412526037914533249156) (lf 3244337) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723570810925) (lf 11274993704) (lf 68723570810925) (lf 68723570810925)) (lf 51132995624981)) (node (node (lf 10403094675) (lf 9372026984762366017742) (lf 10403094675) (lf 10403094675)) (node (lf 58826892337187) (lf 3359067) (lf 58826892337187) (lf 58826892337187)) (node (lf 35738356228145) (lf 14630469718) (lf 35738356228145) (lf 35738356228145)) (lf 68725987057755)) (node (node (lf 119307280490633) (lf 2072795) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737416605737) (lf 3506559) (lf 35737416605737) (lf 35737416605737)) (lf 15369674949) (lf 1144037465621381278)) (node (node (lf 12819095703) (lf 3416479) (lf 12819095703) (lf 12819095703)) (node (lf 105015642742935) (lf 15301640199) (lf 105015642742935) (lf 105015642742935)) (lf 7315628109) (lf 61029942616163))) (node (node (node (lf 1286289) (lf 130307900350669) (lf 1286289) (lf 1286289)) (node (lf 127004935774371) (lf 3211577) (lf 127004935774371) (lf 127004935774371)) (node (lf 139100905971869) (lf 125356405981236) (lf 139100905971869) (lf 139100905971869)) (lf 990910679573102740)) (node (node (lf 99516339626131) (lf 141303419363565) (lf 99516339626131) (lf 99516339626131)) (node (lf 1417261) (lf 3424613) (lf 1417261) (lf 1417261)) (node (lf 141300197744825) (lf 126458870415456) (lf 141300197744825) (lf 141300197744825)) (lf 123709890978005)) (node (node (lf 120407194837147) (lf 1711436585126035516) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691421747) (lf 12214902838) (lf 3691421747) (lf 3691421747)) (lf 14564335815) (lf 123710025212065)) (node (node (lf 123705863954589) (lf 3293455) (lf 123705863954589) (lf 123705863954589)) (node (lf 35737953542185) (lf 12080021521) (lf 35737953542185) (lf 35737953542185)) (lf 6376005711) (lf 1071984270166769830))) (node (node (node (lf 385055) (lf 9298240007367613317292) (lf 385055) (lf 385055)) (node (lf 31339370061863) (lf 3227973) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823350956063) (lf 138550679928886) (lf 69823350956063) (lf 69823350956063)) (lf 5973401685)) (node (node (lf 47832447049751) (lf 9445818464107210014928) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685025453) (lf 3162479) (lf 12685025453) (lf 12685025453)) (node (lf 9445602264933595480224) (lf 139653681234026) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 8265136760400524181660)) (node (node (lf 6241361941) (lf 17249067231) (lf 6241361941) (lf 6241361941)) (node (lf 33538930286613) (lf 15436128358) (lf 33538930286613) (lf 33538930286613)) (lf 1044953874766020744) (lf 6913040483)) (node (node (lf 2886000675) (lf 3408153) (lf 2886000675) (lf 2886000675)) (node (lf 106115288703145) (lf 15301640209) (lf 106115288703145) (lf 106115288703145)) (lf 16040845519) (lf 15638257893)))) (node (node (node (node (lf 1597603) (lf 13355938164705535279146) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 3227943) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738222026805) (lf 123155503644696) (lf 35738222026805) (lf 35738222026805)) (lf 6107603027)) (node (node (lf 1712273) (lf 140203907735783) (lf 1712273) (lf 1712273)) (node (lf 128105521160359) (lf 3490133) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200551866551) (lf 131954281152576) (lf 140200551866551) (lf 140200551866551)) (lf 12765570287955625001034)) (node (node (lf 84628054252200188107210772) (lf 7986798679) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16040468655) (lf 3375485) (lf 16040468655) (lf 16040468655)) (lf 55531042086981) (lf 69825364418591)) (node (node (lf 6375596059) (lf 1157564759124345056) (lf 6375596059) (lf 6375596059)) (node (lf 34638441930775) (lf 12482723847) (lf 34638441930775) (lf 34638441930775)) (lf 1053962173263995074) (lf 13134568224772871192612))) (node (node (node (lf 1368199) (lf 68727060930661) (lf 1368199) (lf 1368199)) (node (lf 30239321546787) (lf 3391797) (lf 30239321546787) (lf 30239321546787)) (node (lf 106115557187757) (lf 126455112319016) (lf 106115557187757) (lf 106115557187757)) (lf 12544200349672429731908)) (node (node (lf 29138736029715) (lf 9372026984762097385646) (lf 29138736029715) (lf 29138736029715)) (node (lf 10994520702001000833058) (lf 3277149) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 35737953509409) (lf 15704342614) (lf 35737953509409) (lf 35737953509409)) (lf 51133398294557)) (node (node (lf 7969822190145161576596) (lf 2089147) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 91882494649641645356941328) (lf 1106053) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 56630687883331) (lf 53332690051153)) (node (node (lf 1318945) (lf 3547567) (lf 1318945) (lf 1318945)) (node (lf 855785096552431766) (lf 15704342535) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738507) (lf 61029942616103))) (node (node (node (lf 1417349) (lf 139104396091621) (lf 1417349) (lf 1417349)) (node (lf 100617059360931) (lf 3522875) (lf 100617059360931) (lf 100617059360931)) (node (lf 9298023808194401632412) (lf 138550545711156) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 52232775721031)) (node (node (lf 117108525703317) (lf 132507192074449) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315234859) (lf 3408231) (lf 7315234859) (lf 7315234859)) (node (lf 106115557171377) (lf 139653010145376) (lf 106115557171377) (lf 106115557171377)) (lf 121510733455565)) (node (node (lf 837756402579759250) (lf 16980353213) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3959873587) (lf 12885991488) (lf 3959873587) (lf 3959873587)) (lf 14564253833) (lf 123710025113761)) (node (node (lf 106113677893785) (lf 3195157) (lf 106113677893785) (lf 106113677893785)) (node (lf 3825639465) (lf 12482723857) (lf 3825639465) (lf 3825639465)) (lf 6375989319) (lf 62129454243941))) (node (node (node (lf 1433745) (lf 62129856929871) (lf 1433745) (lf 1433745)) (node (lf 57727649128485) (lf 3211591) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823216705583) (lf 12482953274) (lf 69823216705583) (lf 69823216705583)) (lf 5973401625)) (node (node (lf 87421443301523) (lf 9445818464106941382832) (lf 87421443301523) (lf 87421443301523)) (node (lf 15906349229) (lf 3375473) (lf 15906349229) (lf 15906349229)) (lf 4765294659) (lf 1826911)) (node (node (lf 12684861595) (lf 141304358756543) (lf 12684861595) (lf 12684861595)) (node (lf 11363464594523139899412) (lf 16107217008) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 58829979623499) (lf 7181492323)) (node (node (lf 87650737709102135901454371) (lf 3195163) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 864792845495992488) (lf 15704342545) (lf 864792845495992488) (lf 864792845495992488)) (lf 62128917192783) (lf 15638257833))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x353c03d4ef5813e027402d8059113e361443a88fa9de70d5c1d44ef1904620742d585849ddf22242398d689ddb027404d83db07923b245f24eeb818a0dea6ebc0c91bad3ba648989289b7b244c6de4ee787b60d6420f83789b0b027c04e898b1b093b963ff87d29387270c02a4ee38dfe1dc2770c3c91b753b7e04e809b07860f24278848917b93b766ca8bec9db70f0c6ca4ed9856209745ee4ed78c3a3b5606486409da71ffc1f38bd49da30f944964ecf8a7a3ae2766c2b3134f0f0c49649a5934e2692765ce2117d93b267618bdc9d8f0f0c20e84fb17c93b163f58c049d87125427c4ec18862254275fc0c906f53af63cc8ad713723aee592894c9d73145c2b94afb80f622544eb8ac315f53ade15c82bd0d421a7c0a4814d0b0615fc6a54a8596362a1222ec5110b7a14ea22dc45d00c6116a75ac201076a0e3a759c951163e27045968d3e9d63107427d4e1f8c2e387a757c3f11d5b09741584db188a636c2755c5c70b861eaa754c8a304c21f52753c3f107713a960f186f10edd3a8e2e680690de221d2750c5c90a753a7e45188fe9d3b016402d809f10ea240274dc7b116e53a661ab835918c624fc63c4e97835606dc27b46e58dce1b9274ac8a51d27183c47f4e9187fa07940a14e8f8d221dca746c44f07193a2e2a587d29d13245c4974e8787be24c2742c3e312613a0e1f1892a9ad7228c6b54e818ff61f5273fc34f09e539f61ed8d949cf70ac418f87d49cf319ec4964e778cee376a73ac917125139ce3ee89289ce320bc3d54e6f8ce624c2736c7dd125539ae48b892a9cd311f47064e6796f220d45b84e6592261f844954e638ce624b2730c7ef1255397e11e87d49cbb1fc44954e5b847a0ef272cc94d1caf367c58f4e55923a11cc4b64e539b1619a2728cb19154d393e6a886689c9b2cbc5514e4b9afa2b4a724cb751b2e2dc2531c07b090e275457c8a629c8f18646c64e4587c224b2721c911125139061178803109a1eb271fc9e91636281a6fcc5d71bf138f61fb8dde9b730fdc6dc4e3b887a0e2a71cc3f7069e13c2562c3d51b75276656289b580f626d44ec4e37884e104a54cca9916462b2271ac919112225a2719c86100d138c63f4892a944f26fc5134e2f8fc238b6488892a944b2c645124e2b9b3e2b4a714ce1b12a1365e01480271b2d389e42f8e258a6e1eaa711c8651201388648a89289c3f21844804df590ca37d270ec4951b8d386e6988a409c3334c454d4e17910238563bb87c49c271ddc3e44e1189120eea707c25d0fa93836385891b12d9382e6fb8a229c1324444964e0792d238166cf8ac69c070c9c04749bd953e25444de8b289c0314f43e24dff8e3222344b94dfd947e29aa6fdc70f0e9e37e62ec8968947f2c8c51f4df796462b526fac86700d127ee56889fa9be722243e64df18a6619326f7ca49165e29a26f6ca3313fb2c6c4fe4deb92da178c4b54de9923a24b26f3c07b02a227444ffcb1d13fd379629885890a29378e33485e112d1378644289689bbf0d3c27c4ddd87121eca6edc029004a375a6ecc53900d1375e30e86429bab10844a84dd3913e23e2296c52d0c99374643580689b9f080c1674dc1922637026e6cb23164126de4db8b2112a1372e4db8ade9b931c144b64dc787d60eea6e2c6190ee5370e4c984f89b831fa44974dbf845e0e2a6dec7e1125d36ee48b892c9b730d3c27d4db7937e291a6dac34f056136ce42f89009b6311440344daf87da0ef26d6c9bd153d2b6656c8b07153936ae1be8da9953e369e5688a449b4b2c8c54c4da39376290a6d0c6eb0c99367e5978b2c9b3b14ac0104d9b907e2dc26ccc6b712a1365e3bb879c9b2b24544964a1f962e287a6c9c41114b3270452c4d91922a24ba6c7c8011b1b14dc2bc4d8b954e2c645994a81962e2a026c4c91f0c4a1c4c2a086689b0f0fac6c04d85913e23fa6c1c61f16c1360622784fa945f2be45174d7f86b2109c1bc4d7d965e2b726bdc7770f3535e606d86509aef112c0344d75860a0afa6b9ca85163629ca6b8c7b10f5a172c43180689ac717d46b14d6f916a17d40474d6d8ef220c440e4d6b9142023a6b4c91112d5359e3bc88351035359658f8aeb965e2baa6b1c32b011d35863bc88229abf21ec66b4d5d9a5a335a527ca4f15c72c1c5714d5b817a19026acc0bd06f9355e28e8798937726ec56c4d5581e60ea26a8cd511545354e1ed892a9aa3270454b46e58dca01a26a7c9d1135701544d589c49a9b21ec3e349a5934a00326a5c00d00aa269458d89c29a932cbc5244d478fd61e6a6a0cd41139d35161e78d269a871fac4944d4196362a3a42ec6731251216e42e885b00d134fe48e847d12d534f641f8d3b8862253a69cc91f0f89164e2a385930a2934de006807b13522c744e84d3593a201ea699c3cf125534c64dc8b249a5f0fd40a14d2d8fca34ae489892a9a5309743ec4d278fd624aa692c5370f61348e48a892a9a4303843294d1f9a0224b268ec7e51251346e11787b09a3331643f28c5c9a17342c6844d1187b63192685cd0b1a2208bc68bcc651a2b0f8c6174d13995a1f946584d119a160f4c1e7822f1865343e3398d011a1b14dc3264d0b87860e2c684cd0718ca0f6c6244d0787920f3c6264d059a0a33843f28ce49a0b1f843f58cec9a0732ec33d8cd49a0333fc652867b195133fe34086771971) (ReplayFast.packedGroup 6 0x2f64565874b03962f944c78ec9089e24c427d87f107ee2f526d9cfa7181a262c339809f013a2fb448a8fab113e2ff47898bf9100236ca7d3c6470d623e9a7d5ce731eb13e9e4888bf50e0a2f443398bed0c4a3ea458c8acb16663e9a7d4c09f01322a9c334853d1ce615ca7d3c7050e96072c5f287491c1a11944888969013a026c7228fa717b22f7422783d509ee24c44cc88c718093e9e48d809d013638343a58e4508ca072c5ec8be5089e0fac2784e059c0a1d2a7d2c85f11f93e8e1f38f2317a92b3e5688ace9f4320cc4a64f8d97da19dc6dd4f89879e24b479bc67b17d935966b2881c9e6b1a0449649c1938230145f68f371e6a2f947c68f9d1f422f4448a809d01323e2449483d507ce1f743f28bdd1f1f3e3c5ea4fa19f1a3cd45f28f370136026407083f91f3f1a3c0a24f9d81360264339867f1f372f4407083f902893e6620e89509f1b3e345ec4f95884e25427c6cf3517ca2fb448a89c1180a3e3479b809d01323e241e183c907be3bb45ee8bd50eaa2fd433d89290fba1f947c7ceaf17f93e2648a809f01323654693892b0ce63e245fc4f3597da24544e08c051e6e3e3c5ec83db1e693e3e5f689151f1a3cdc7c7872517ea19ec7688d9517a21a3c7964f8f9f1e2fb448a89c1180a3cdc02d80570df21d4c7968f359a4e24ac5fc87dd1f313cb61e783e51e6a2f745e8810101c23cb27b2c3cf1b7527067c689771f1e3e345f68f370d6227045f2809d1f2a22647b28e9d1f33027c04c85370af219cc3478f979b2a0f945e84f95813e027447f8f658fba24547b24f919c9a2b1a4e0c09f013a026c7cb8bdd13823e4427c898711fe1f74491892b07a6201c5ea4f9187860fe47ca49c19f2e2f74604809f013a026c02c805717b23e444c3848f11fa2f84230882f084e13ec4e089549f233e5c5ee8c09013a026c27c84f7083a25444e0c3c3163e27047c88bf11b2a1c9433d8bf49f2f027404d849509f20f0c1f98f9597a23e4e33f8d949f23189448a8f911616243c1af893f17c13e467c8889f11322ff43bf8c009f23027c04e88ff0ff620045fe877717f13e3e79b808100fa1b8437587329f1b3cdc040807d0e6e1b5c39c4f75813e02747ba4f8b813e02644958f898fba36327c3cd7d163d3e165958f839b6e0de27c0c8cd1eff2cb47becb2f15fd3dee04f80990fba1fbc2bc853717f13de607081449eef395c4a84f75920223fc4178879129a3dce72b89689ee3027c04c8f2e9edf1d2c4a88f6d9b9a2b227b5c09d0136263c7614f6990f61dfc3e24f678a6e349c5fc4f61817a3d827b2c8071d062f52768c6871da13d8e1ff80e108053d8628b86529ebf1f747aec68112513d6e5ec822f05653d6604f809d11fe258447d4f5784e2233a7aac82f0f313d4e3408d1c9ea31a0c0e5874a9e9f03241be4dcb848e243c3e38dcb16193d365998f4b963229327a4cb331e8f2c645704f45966e36b431f463d921e2c2c4e08a3d15a60df431e879c9e870fcc0a14f41813a026c03f807d1b0e12bc27b4f3f8d0a24ba6c0c09d01360f0c1e78d8117c93cf63428ed09b0f027404d8d869e772aac5688a509e732a945918b0c9aa319a46a8863e9e6f020403e805b00ae1a9c37d89330e713cd604d809907860f940a18bd09e6723fc480889f10be2ff43f08bf89d93027404d83c307aa3b22727ce4f1dfd3cc628b853d0ae13cbe3ee85789e5b026c04c807d171a041c08683ef02893cae48a80f30cd53bd677a837a9e53245433c8ed09e4f21e447d4f258c3a18fa77ace4d14793b6e43e896895473b3c33449b993722f44551869117e92a8e5f689b917a21a3c5f4861d122a02f409c87890ce6027c04e8099171a01645a38e210fba1fac3f787e11e4230145ea8bfd05623bd4100825d181a08e45ee870b01a600842a485730a2e190c54b89c115462cb43358e0d073e24b24dcc67313723b6a77fc61d0c813b6e77f8edb18193c8e04e809907860f5476c4eff8f123c8c3ee87eb0fc23bfa791c09d013624a4498891707860f945ee8be5092a13c2783c7eb12613bf613187da9df3098c3ec4edb813a02644888f13125a24a45fe83e507aa0f9c3ee8be517ba3abc5ea4ecd92223b424dccc010ce626e441a8c091d9a0e241c28f211df93b364dc810f0f1219cc02c8057168e2f6407283e1003608e44988c01106230143ee87e11df22ff47668be493733b6c33989b917b20f8476e49b9883a30043bc8389070a3c843cd8ad713722c947838efd889e2f941f28efd125d3c8604e80990fba1fbc1598bd49d9b3bf47664f1f967229be26189bf937e29ba78ec8890f893c6e38589689e3338644aa4f1786be0ea2698cd3115ad3c4e4898f129db719cc76d4f138fc224a2766cecd125e0f0c1e783e31e262f72766c09d01321f743f78ecd17a93bf63c48911122630345fe8f1512621f743f58efc9e2b245c5ee891317fa0f0c1f18f1397aa027404c825d05513c4644487c69e1f0fac27d4edb84122fb404e8099122a3c345ea89290fba3b6c1594f0d8fde24a2785c62713493c26070838e9e0f30047808c089e0b0f9c4974f038ce624ba780c835129d3a261e98e88906f1de441b851f0f3129261f3893093eb292459789f49dff2ff477ecef518093bee1af890e9df3027c04e882f106a24044cc8c089def1de441887eb0f3126a658e89a89a9f)) (q (ReplayFast.packedGroup 6 0x25ac818c46d18c940be817891d12463312817cc69123631e2816c915122e31a2815ccf1123632f2814c2630781409e032806310e112a62a587d8894f12a404484a6a04b2c9456586cd12a205c43a55023890a408638f896c9f033e0469f4fdb92163f6c4b5501f893a358a80ec41b12860c94167501b8dea1bcc03450198dde1bc403447098e121d3c2ea8668a02f138c26883b8a02b06ec25550138cea3c92808c38f07160624073500f8926403608183baa01724f44a28c8ea013334c49f8c80a00f32242108c9ca00b00c43d8500386be119c1d34b0d961a243a800c2230f59380e01f8e029fff0d1445388fe9ffb00b401886529ff70bdc22c4ff986b20d5c6314f398eee1de46754efb92463bec79c8f2a939f2c6c4e74ff18a22166a7d4c7c51c961e627bac02d031237d27b8c90f1e7219a27acc02d00621952791c67712512a6e54d8c0d127a1d8254dcbfd154630245fc8bed122a1d843588f5917ea1b5c5f4861d0cee24a43ee87eb0fde30145ea8fd1129a2c9458c8a9b0c7e24b428b8f231f523dc27accaa317fa2fe45f6891500ae016c358873b0cf61c2c37e8f5912512bde58d8af69eb330244b2809d0136026403e8b8d0fba1fac3f78c0517aa3dd44d18eaf17ba24b41e183d517a21a3c7f84aa397f22fb448a8761013e026435886db0dc22fd46808be90c3a3fe43ee87eb180a24cc7ac8c0d10f21c2c4b48b3316322a6c5538aa30c7d3fe63b086db17ea2fb43708be91fef24547ae4ff38a7a3fca4f7c07b01f2275457c89ee9ed70d641bc4d81931e0f0c6c08f6b17b93fd631f8ad90f393fce076866c9fb3247c7ec4ff18286051405a810c9fdf0d5c6aa4fed906a25327f5c7df0f313fa64a68e190c7d3f9e58c8a9a9fcb2c6456b49f9963227e27edcfdb16693f8e2398fe186ae3b041e28fdc9fbf20fc70b8f8712993f765928f4b0751294e5388a529fb72b8c3e24d85892a36127e7c46509ed3d4e11782a89db32ff473ac9131ea5361673a8bdc9aa30ff427847619382027c04d805700b61d846a88be90dee1bec3b989971f86266c6028c0d17ca244476c4d519aa22fe47e786eb17ea361460287eb17da3efe48a867b125136165f68fcf0dd62fd448a867b1ce63f3c3758bf50cf62fc438089150c4a3efc3b0809f01323d646c28879181a25a45998b19154e19a429e85769fb319a43e28ae315513f5e04f8099171a02042bb85790a52153a7dfcbfd122635445fc87e11f7e3f3a7eacf4912d13f3e7e78bec9fa71ffc7574fcf9aa22fe43b0805700b61be44e0809f01361dcc7e78f2d180a1fac60486b117e220fc4a68b2516322a9c1e180990c4a2454494867f17a2050c0a280ed0c9603842b88bd90a7a0f6c3388be50e2a26546064f2d933a3cb45f24fcf9382027c3b0809b00ae016c37c87731aa22fe47e787eb1fa63014488899118193f4e7e787dd1382027c3b0809b00ae016c37c877317e230246a88bf901321ac47b88d270fc2192c6028bfd0aee264429e8c0d17da1c543128fd1129a2c9458c8aa70cd219c433f80ed027a2f427e8c09f013a20bc41a88fb112e30027e7cd2317d93f3612b87d49f830f0c4954f9d88ca0ee26a8cbed122a270404f87610136015c02d8d510df21dcc37d8f9d181a26545f28fa512563cb61ed8f2c9f3b1d846a8805b00ae1bec5f889c1013e026c37c877317da189438a8965013e026429b8d8d1f8215c43ee8805100225a429e8bd513422ccc58c8aa70cd224ac7ce83df17b13f066c687f710022ff44408c049f4b1f746c64d519aa23e9460288011eb13e967e48fa51f821bac4cd8be917ca3b665f6809d013219dc494892d0fba1f943f883c3079e2ff476c8bd49f833f34606876117e2015c02d8bf50dee36343ee87f71f822ff27e6cfa50ec2270404f809b00ae016c7e1898f17ea1bdc5f28d8d0fba20145ea83e317da19ec4984fc9922a2fb27d2cd510ec22fc44e0809f0136015c02d87730dee3e946028fc91b193f2e1178bd89b1b027c04c8d8c9f4b027c04e8fa49f931f747e487f717f93f2604f809b0ee62fd44998c0d1f832204489809f01321c144b48b3316322b8429b85710a7a1f143bf893518013ee65838b049aa33ee43b089c1013e026c04c807f00ae020402d8d5112c221543b988bb0dee14dc3fb85789f5f05145e84d518ec22fc404f80990d623f045fe8faf181a24447e38be90c3e3f1428b87f70aee14f45f686770e2a35427e3c7f71c493ebe7e08bfd1f5e3f163fb87aa9f5f1d8402d80570136027c4e08fc31f5d3cb67968bd89f833ee43b089c1013e026c03f80570102016c3da88bf1f821bdc7e1c98d0ee53f067dc8913180a1f947dfc6eb1f7b3eec5fa4f919f2219a27ddcf3712513ee63b089c1013e026c02b805b10be3ed437b8fb7900238927dac9970ee53ebe29b86f68ec31d845f64da7845e1fe43d84a9f953e369c1bd4fa788da25aa6d9c8311f611d866d9876100ae016c7d786fb1b0f361c7d34fb3900224027d8c7790f3536061e18eed1b022f624e9c9d300f53ebe3458db29f5b1fd43d54d879f520f941ea83e117ca2f746c38bd89f573b245f24fa98d222f427d3c6731b2936ce5f8805700b61bdc37c868f1b653cce04f809d0fba3cca6d9cfa7181a2f443238bf50ce6027404d86b11b6630145f686250e0224547d48e451632) (ReplayFast.packedGroup 6 0x41ae0228144a0a341743ee8be916c632b4835906f088210fc0348d130fc20d3c30a9051195541be835829b18ce32b4490905d0fba2fa45b18d130fc20d3c65584f309ee3e141fe8c1920de4332835d05d1a26267414d8c67195a24843f08b2d99563e1468f4aa79f2241743ee829b18ce2fa45b18945127e329c65a891d165a10f4220843f189e01a41ab83c920d61f543e98ca5047a14f4312871512d22ccc58c8a4d154e0eac33480ed20c541ae689834f21052cb649c8cb320ba1f74596829b18ce24fc65a891d17522fa486f834f068632c468990a50faa1f4c65482970a9641ac27a50df965a0a6c63384f307860ff460c90dd922e436e65290a98cfe24b2596d0a9165a0d3c658834920ba1f743f58cab128624e43ea828f0f621eb429a8872a1532cb41a78d1320b93e161e183c921512cb614d8c67122e41743ee8be916c62cb420e843d08861104274843f189e32cc719806906ae435c65887eb128632ac657853510661ec44a782091f0943661bc8a419632290286bc99d1a3d420e3ee8be916c632b468987e10c2a32ac43788fa965b24fc65a829b18ce245c7c8905d0fba2cb4841899d195225143e98ca70a7a1c146528d0112d2189472950d58d0e3912841d0d521053676034887302b21eac6ce87aca19b434c6545083965a417449f87dd17522fa427889390faa1f4c4cf825b0a9641ae0ee808e965b24fc65a829b18ce245c82e8d13133226746598ca921a232a482e8cad0fc232ac689829b18ce245c3ee8be916c613c40df8945210641ac6538b2d18321c1435b8b2f0d0e2b1c3a54aed96462bb27c8cf91069e4334658507f82f613d27c8d05d1f2221e43ee90d708822fa45b1843f00d242ac65888c5087a313c2218cb30536319c1ab841d07921fac6558535127e32d443e894f195e2c9442b8b190f5e290483f50d79f2213cc86ac3fd18320f0c7c98ca4a18321e43ee8cad1a2622243f088f9195e21346554f918536319c8668cb1069e264c4ce8cb5123a3e442748e331a3d2746862888d00f6274458e89c5218220f441d80549f230a6c63390cd1962264c65a891d133a32a44cc8cb3069e21e482e87dd128a250c6538caf0e0a1adc4448cad21aa1f4c278853d037e3294680874b0c4a3e4286ac91d21a30f0c86850d38d0e24b2868c3fd125a1a1c60c50cf8a6a1eba866c93f196a21f44a18caea197189465250c990a2214c03449cf939e01ea863c7291311431636690c388722542860c94f129a10e421b86cb00a942fe18b8315074d42f624290bb8e2225b2062c0c508720dea85cc17706f52bfe48b8b0315fe2c645978ae1165a24ac6b483c9073a313c81c904b1955272e02a8ac3139542de4a788cf05c60cea85ac7152167189433450b183161db2857c833129d42b635b8ca6a15723e42e388fea153412c62750a79b9a2a92823d047119942964a28943194e32bc38286b721473b6c850ce571f41427e0f184f6a13b1ddc655509b89fe426a4d4c9a90019426e46788cd067616b451c852114f32b0c53c505d8536319c82e89171f81426658b8a76a12b0c2418383a6a0bb0a6c6338ca51246417484a5097921a3caa833ca9114eb2c7453a505da0ba0a6c6338ca51246425c4945059808a41648335097808a2d8c680905920c5425660c867f07aa24ba849c67f125d416634881e5028a416427a5091840608e2847c045027542360df84f0a1173dfc46750658d6e2532830c0451831417614d8c6720ba32944919064a0bb41741a1834909ce2ea4652829b20c204340d8908b189e319c4919072a117106c4a18dcf1c75418600d80b90836250c167505da1160a6c6528c671246417414d8ca51272319c4918b631186267c83080450d2207940a284f120b302d482c508b8536319c6528923132a416a844c3c91cd5421e43c87d2a10b184c3b65083928a250c6538caf0e0a420644489689a8318146a0807aa0ff08241bc507d8a561eaa83cc41d09ce41e283dc23d056141e61bc8209055541de1e48d26a0eb313c839c3c9125541c6440877716662cd458c8b0715ae2b8458287991c2e23342d684ff0a4141be30c81e320a141b60d4817b03d141ae1a7804503be0acc437822d208541a60df874ea0cf01140f28691028541964949063994a19cc680867f1832011474850619832417e33f8928a0bb32c44ce905b9a0224a26cec2231b392b564948777110232943398d010cfe266c60c8cb3008a20fc56a8e170a7a197c4b48b33166a2c645838ad7160a1e64466904d8a2e2b762fd857095ab2b7c56e8b23165e2b5457f879b119e082419782a89efb3df456e429b87e20ee412a82591c222ea45f48b63209a19cc6528d010cfe30640808045201e07940108145011e151c3068577053613c482cc43d088203a282bc625194d41564ce90538c3223fa826c3f107720974656891304aa09647088ba917d22d8c77487dd1a261f84655904d189e391460c8101008a403c010808f0a8e14ac3078572a0a321bc480504f8a8e14ac2ba504d87e2412e21e8dbea093233c823c94f208b3734580504380d2410629a87aaa07f08f407683be9c670f0c1e48c4f087a13c2437c8631c6521b6436806710dd40f61ed83c9192212246334a7d963629f281dc79b0f421dec29050398eee246444087c6a06f09741dc503586be11f420950339a7e))) (q (q (ReplayFast.packedGroup 6 0x11e01d804683db026c0f64d6b85b235d20f4c09b03d1358e0208d62820f00f4083410b807a042a084c03d0211099e01f8266821b00f408640eb805a03aa1aac09d06a908ee017823a83d7026c0f5426b807e09aa136c03f04d909a601f82688a7700c429d4239805e08e211ac02f046908de0178236846700bc1194b2d813641b2590c5bd1fe12c16805900888bb00c422e4a77922e42a2526c67f1e5527160228142853732c46968cac852b181c2b8424b85362ea45f4848b091a023c14a824b138a0d3c6b587fd1d252716125829b0912319c2478cb5123a2ea45f4848b091a023c23289c507860ff41fb8c19189e0d5c52687ff1f0527166588a77195224e4125829505361224633848f196a24745d48be9091612340478465196627146b48b31166a2c8c5838b21160a2cb465587f920963e1462783571c652cb63f5883f1a4e24a44a688cd07aa19cc35885fb183207943ba49c58536123c65a824b0912319c48e8ba917d2122c246808f1f22092c14d848f196a32cc2448c6717522fa4245848d011e11942588407209627146554a7799622cb453b503d88ca25aa7c8cc4f079239b47c14b2d8e76092c14d848918ce123c65a891d17522fa4245848d011e11942588407138a2cb2125c24b195a0a5414d848918ce123c65a891d08ca3e44654903d20b20ff41fb8c19189e0d5c82e8a4d949a2c64599896a949b29341d480f3194941761a7891d218224aa82cd03d17522fa414d848b091a023c1a7848918ce123c65a891d20b224ac5f48b630fba1f84570886f195540f614d848918ce40f41ea8c4f183210f40f28db8a0b311040f184fa9f230a6c2448c67091e32d448e90d104960d3c656829505361224633848f196a24745d48be9091612340478b631f2232ac7c28803125a2b84343886f18321104828c1df09f53e4639d8ad495ff17dc2f488fe95c323e42f58900849732b46588295049632a457083c31a592b866898cad196229dc14d848f196a22042448c6715fe34b481e83d51f0a313c60c8cab087a079441f84fb065e233a125cd1304960f0c1fe8c1915af1a1c498424b995a32c4689824b14ef24e4659424b8536123c65a88810912319c23284b104de2f9c5b08d6915fe2ccc5988b1916462b5c5708b211a5a092c7c28caa852b0a6c53b82950ffa2fa45d4848d1ad6122c745808e94ef0a6c26b8295091e32d45d48be909161234047848918ce119453b87f920963e1462783571f0638ce2a58e329f07152c8434e33923a1f6411e8d9d874e3d344b54a7799620a6c14a848918ce123c65a8ba917d2122c246808f08ca12c42038cab14ee32a44cd8cb3138b20fc3f5891d04de2f9c5b0854b0ffe421c6b48b3316622cd458c8b23160e2b5c5268b21160a25344e285af119929de658829b0912319c2478cb50e761fac48e905a938b20fc4a6894f02f2233c1718055139227144e38af9163a2c5c5308a3514ee10ec85b903b06ae0dd484a429585361224633848f196a0a546558f851b3a267448e8d1e9b3b2474689892a852b32b414a899d15ab34047894aa7808a15da14accad0536123c65a8cb11102135c26d848918ce24742328aa71966266c65482951b3a2c645998ad49b3b1f8457090391a5a08f41ea906105612b564b8870b19490a56656829b091e32d43f0848918ce247483a8cad0fc20a6c26b848918ce123c65a891d1c760a5456a4aa78536123c65a8cb111021ddc3f084d70912319c48e8ba917d2122c246808f0ba211945f38b61129220fc4cf8d6915fe2334838873b16662cc453b8b1916462c5c56b8b2115261e644a685b30c05092e440891d0fbe40e43bb883f1af6385c1258799129e0b9c84d4a478fc232aa14dcd9d148e13941a1834f087a313c2218cb30536319c1ab843f17d22d8c2208069083a41445538f9120ba1f7482c8cab0a6a24fc48b83c9196a38cc2fa88bd1a3e215c30987af21be08247c14e338a6a1f6414c828f1c654166523834f19621fac82e4af1960e2bc2523cd9d087a313c14d8a4707fa306463383c921b938ce3d785c70ae5291e5238d9d087a313c14d8c670792245c27c8d1f1b3a10f4627829b18ce0f245b18a471c6536768288aa720ba1f746ce9059069e0d0c14b893f0952250c45e5059954e4144523893f0536319c6ce83c320b2250c866505997522fa46b58e9720c5367682e8a470536319c5b184f309ea0d3c65887eb19563e146ce8e33a0b207748414d9d948e13cc14d8c6720ba0d3c65887eb19563e1486b4a478536319c6ce84e909ce38cc52390d6a0f30a4c2b94a479b3a11045f48b63087e01a482e8f91154e414420e84e309ce110c659829b18ce245c2748e33214a32ac29a843d189e0d5c3ee89950c2632d486f8a71148e41e43e88e630add437e48b8b2b167225446dd89690d6219cc37f876ca1af34046dd50a58fd6435c6584d9d8536319c48b8d9d133a32a48688be9175241445538d6b069e0a6c633891709e2076460c83d51a3d36768288aa720ba1f7414d8c6717522fa45b18cb10fd632ac7c2894312ea24e44cf90cd214a0d0c1a488bd0c1a152c2548257053240742b985351b3943361fe90cd117a022c84150cd87fa022484150a592722a9c4ba899f0536319c82e8cb10fd632ac7c284f103ba0794841cc671752042c831c91720c624b2837cd0f1259) (ReplayFast.packedGroup 6 0x2eb47865143a1f6450c8a3914921ea30e28a5c48108fe353a8a4d14921ea311a8a4c3590c4a2aac598896910f243d433d8f1312523dc461f87dd0a7a1f4a8a3c77921ea451649a8c40a28730ec87ac3df21e945060a68d4aa27f24d467b513d812e024c3a7513b99aa32ec3808cc8a27319d487e4bf197e2006400a8017156d44de5678669226b449c3a45133986e43f46285131a1fa30e2897d0fd187d44b6291800d14f5449e28485d50c8218fc06185ad224d44ae1ac8aaa9d6f29c45758eb710394426884814ea2531ddc3be911aa24f148c5398a7d134a1e0c2a2512588fe27ba891c9ed13a54486836911f95562cc271fc195029205340e68e3f01f144764d98a0ca23700e42ed8545001a2a0a88cc6c50a3e18fa88bc933188944564998cc2a227314c3808c50a22332fc4548cbca21f28240e651078ef6441a886c61f0d661d243a58df9139228340e6816902de442e35086411fce2aea884c9ff1a69441e3be8d36a20b18943355103a2060f8c1ed8c2ca20730cc1ef8c4ca20344041e983df1891440661683c9185d43f61ef892ca1f743ec87e8cc721ff1c5465c50fd8e0a1c2c65b50fb99be33143808cd2a0eb0d7c1d35031a06241d287cc5e90be615da87bc4670842130287ac92d1256340c3f78c3b21e719ec61b50f19e2632f2877c5610ace23ea876c0e3089a0e32875d0eb185e0f9c60950eb87aa0f4c60750e998e620d463750e7a05e24a2872ccdf0d6e334a871cce90fde311a870c3250652081a130c2610fb5437e3fd87d2a1bb1fbc49850d7a05a24a2868c06100ba1be47ac50cd8372042a2d0c5ef0b4143062f9854e9e231dfc48c8f10a17b41d4818906d123231c285bc46d08fa3192818c96d20da40c2848d091215333dc41a8ce8a14b41b463a8edb18e5426e43d881aa12333dc8388ce8a10f3ce4841c8350f3141d663d8e5518c541c63bc87989be737cc679883519c940160179004a0db247423e896ca0c7321c638835f08fa1042830c0890e6d1cd6017802d071d1cc639a808b0e6141760dc8106a0b33cec1d5504b8a6615c2749c5290ae1385e0dc810c9abf357c66c4df3906620fc6714d2399aa1a1c6104bcd99aa1adc6644bc9983a03cc6354bc1977a32e433f8c1e968f2d1c5e0894c978b194c0c5864c9783253c2138c550d6e314a5dec67b0d0e306a5dcc0e1027d2ed6587867b16312e5600d8b9497633e544a6883f18ad2eb662a867b18a12ea6213883f1732386c4a74ba580ca057a5d0c041007e1f6a333c66707552dae1018b6a973b1fc46914b99842e35fa5cac0db17230e3c1c682fb04692d1e5a3894c971b119c1e584c096d70bbc1194b4799061adc6404b3f842a35ea597c7e512612c8e3ef8e16963b24646f9402196fe008258ccb6716312c5e5b18b16962b2d7c58a4b1396ae2c4a588cb8316212c3e5b78b0e961b2e1c5864b0b96f62c2a583cb53160d2be65a58af895a32ddc5684ac396e62b0a55ecb4f15792ae65ad8ab8956f2dac55b408f968e023a533cb4714cd00ee015803a963700bc74940478056011a047cb3f011d006600c808e802f005c0474015802a023a010cbc500412c665d68020962f2ea40104b15974a0082589cb9d00412c465e48020961f2ed40104b0d979a0082585cbc100412c1e5cc802095f32e440104ad1977a0082561cbb900412af65ca802095732e840104ab797620082533cb8d0041021604280208107020c01040418082008201fc03f004100ee01d8020810f021c010403d807a008202aca6700a90036533800c9477299c51d49f394ce27ca4f3ca6713cd01ee561807a93632b0c4d84a0f9586283a4f8cac313e1279656189e493932be44e449b395f226ca4d7caf9135d26b658b89ac95632c5c5584a17962e285a4f6cb1713d9278658b89e0950f2c745434a2b963a28aa50acb1d1429277e58e89de94532c6c5144a1b9636286a4f4cb1b13d1275e58c89d695572c8c5864a8d96462ae252dcb2314b5275659789d494e32cbc55b41a794e2069a52fca7114bd02ce56880b294232b4455e4a0595a22aaa2dccb070b71243e58a890e93b72c4c48749d7961e243a4eacb0b121d2736588890e8b732a342dc41ff942207fa0d3ca05034d02ce4ed80b280f7275c03d49c993aa01ea02ac9cd00a9271e4e380549367272402a400d936600324d8c9b1001926be4d7800c935b26b400650398fca1f743f48c43204708bc6924a7787aa29da80fc91b12513f7e3ef8fde9f531ddc7d44dfb922237ea7edc9071fb53cfe1f08f3ea01f247485e5009923a408a7f8c91b1e353d062278f409c2f246470b4e9d813a3a726f9c77f1be53e463ef90389f0b010480f4f838fee12a2799c3f3201d3bb64c58f329d4b266c7524ea187863bb26c8c6771b2139f633d8e7c9adf01046b740fb806a03ea19ec09506790cfe04a833e839b024c0e641d1812607420e7c093039d033e01280ce8677025419d421b804e086a10ec027043903f601a80fc81f300d407c424f806e093a126c0370499094601b82508a8700e42a1454580721512291c0290a45148601485208a4b00a42924603812e180a302c0970c09033601280cc9d270bbc8484e3387ee412a6bac0311d41153e020854e8c37027c30d40e5805a0392073c02d01cd03a601680e886a702741a94351813a0d420f3c09b03cd)) (q (ReplayFast.packedGroup 6 0x2e4c5e9847f090211944a4840713a22c9458f8b291ca2367c567892912d2176436586cd186e231e4638dfb0bc207343378669140e18a44f480f8918f11b423f8481139226d45068a95039a1d3c463860493a318845c98b4d17a60d642138f95218a253c36589d112d22ccc59b8a411ca22b3c61b916d13be26ac17491a4a2db27ac5048d35039a45b24e8cb93169a2f4c4e891f5928231028e3c9eb238e34d472885e1015f19bc33480af01f147ce879892ca34b0dfc8d280cea3e334c44a751a5814618a4335516d8e9e1c242ea862901f219ba887ca99237a0f7c0604e79869a24026a0c81305810306060892d0a4b19ec5f540c1884e0d6473c8b2514820dec7b5820d04122e648b68e2716522b3c58f8d9f14b22c9c578847f09021a544968e2d0cf614943f880510d9a03040b7816b082a2eac887874d1bf23502887ce2d0fba19ec387896700f6274c51889ad05821e144eb850b103620bc68f8cbb0b7314dc3d745258cf62eac2138b2514823dac1068b9906b20dec8b68e2716522b3c58f8d9f14b22c9c23f84810a4a1b2c39e91d91356270c4b484151a6a28a444682c08a4b1a1c236847f090214944d58a091a6a07343878df90e991496343846d08fe12041ac84270a4a25a42dc85fd111a1d348d2910e8b73272469a89e3234a033c05480a513ae205c20a45258d0e11fc2408359084e1c3c3a089c9136a34d44f18a7b234a033c41d80090152029429289d7082a20642dc506f97ce39848f78bf69cf339e483751ef925a19cc68651ed9ed645b48f5c20d1a9547a631480ab0cd541be7ca86b11cc241bc65d51e78a6219328ecc35922da0dec4d980a5140605428e3cb331596282469a8df9039a1d3a8ded1bd238e337a8deca9923b2479c8de4d93a2da0b7c6c98a3ca37b46f461d51e78d8e3e5458f8d9f23c625b28f2c0cb06fd478e76a8620a3c3030c0a846238c46030c32051d9a3b22a628efcae31399378e38e8de2a3bb178433451db8e3a394c71a51d988da11fc24084651292101c8de8c3b17a62e4c61986c70d023e5458f8b291b3e2b3c4968e45078618842ec51bd8c5e44ba2ecc74b12d21d240df85d909ea13e44e782f7140e11840b381cca3631c3c8de4a99953246c449b8c5ea3af1de462d51d598ba220462c51d398b621f462e51d18efa1dec4d451cf8e1646da8d8ca99236224dc66e51cd911233628e5c62f1a3d472610282cca24b120489251c79daa311a8e2c61d1989470e651846718f1470654f8efea37f26ec3cd46218e1630da146c091012a0a3228cc6210a3218fa3a1c4c30e8624b2891c3a9217e448c07d51bd9bf21d228ddc881193546e63bc8cbea36f187433551b586b210948d9c0cb06f546c654c91af926e450a8d6c1af09ed46ae00c8015007d46a61bd816b0825469e40e85ab104546964ff8a2b058210540528150a34721348d0c7f50f59467e33d8cc2a33b3984655519b908218044665199842e1e828cbca4106f624b405e86730ca1379e1888de6a32b1e1c4d48d3508fe223c6b45193912e1f4a8c8c87d1a7d463e66b888119b5463628b8642a3170f7c8b6c35922d93b561ef8f349b5703246d58ed4a313174c2c351878c42188c4d24ed58d063b528c2c7ef1d05460e31689ac81fb048c4e989ed01f9460649a8c9ca2ff4404495517d8fde45ba8bdcbfb1776353a7b0cdf7147e1e747b0837ca2ef1eb48bb8c96a2f31e143158aaaa2ef082477351759dce09fc26051738f621eac17e8232a2e3217c47b516f87be24aa8b6c42322d7084c1bc4251851a0a2c0f88250a27319cc739513794fa29ca899c2471e213c3654289c29c4f0094013837c95333c347138a991966337462f8cc322723112898c6750c3a2ccc59b8fe71ca244dc4eb4a999a022a6462390fd18c12a6668091331a0243ec73989351532313c6168c5518a6316c30e86b322622ccc5988b371ca22a34567866b1b2a1a843a583e707a60f8c71f513192da41b44b48edb08da312443c888918ba31348b58c58953343ec6808e73126a44c454c9169987644be1ef8d1e95330d643c48625226a2a648ad912ea26b18945998b371fce39444eb8acf0cd200e46ca83df186a2d3489a512f98820f7c6ca4a998c4a25b4836896908da21e48b48edb225e45b4359916f10be23dc3d585fb0a2e1d2454c863ea2df43f4621516d98ce3244658916b90be23e43ea87ad069a098c1195169a1fa310289ac6b32269459e321837d0a2e08243d851659b1625a28b1c6b30c8145864df8b38a2bf0ce41eb84c0a2bb11f41d4515b8efe22248accaab22af2cc44b4514990f223da713cf0d1c4e337462f9143998645246224e27a28631846168bad1c4e31748a6c7f11c85389e71391478fba390a8a1d14319be311c8a48cc4a287451c61b83df12561f743f88537228633028a3d0fb229a24248a38c3b0cf6455c5998e510cd23914494853d181e1f743dc8935187e1f4c3ec83291c4e22f42f585370d1e15ba8abc93518821dfc76d8c3f18861fd4713515581be195a8a9c173039945461ef914f8cf636528a6c359228e30ec61c867b0c4a3dc4555853d166224a44b487dd0f7a21e43e98c3ea29319ec87e514787be24b44958b9d0cf61f747138cdaa287217c3d54f0d9e1a315c87a8c3c9e1b3c3462f90f518893c367868c3721ea3142786d143185a) (ReplayFast.packedGroup 6 0xdea4b0c5d913d22ccc520896119ba30ec1ef892b0fba1fbc3f88cd519b6217c4cc917692c327a42ec896121ea311476a8cb2a1eb0d648978c351eba1a0449691031332310c3f5893723ea30e489a8c369a1f1fd442f87ac93cb1ae491d4961a28627a48d790d51a1e18bc2ec90f5187227944b091f893cb2ce44df8b3114b62ccc520835918862664619910308da107c7738413082213041bd82e102920534182833d019e279451c4961969e2f543ee87eb187a1a3c29b87b10f560bf44b0886922aa01a287ac9e916662ce44df8a410bb20f7c87e892b0cf61fc41ef9169243a107c8ba4d0f981e2f0487e49e993d2454466e910d21f6337461d90fd0dc2343c87a510d98760f7c88685d8a4770524350522b8d4216a435252278a8a19c28a8d227188a45446615227a44e25b423685d9245630cc4cc8c431db6451291cce31193548de0e6923593922832919c2650fb548ae1ef922712da1764915923187be3972917c25f077148b60be80b701c948ae8a7921ca44f1c2c661893721f5487623691699982266464950b986b242e24f4c9e922d144364b6846d192e266454c8cda968f1a1487e49e986b217644f491f512da25a4240847f08da2d1c6228bd3172630e461a8c330d661a044cc8c431db622149118a871c8a187c8868acb15923f9c4eb8a8d0c7e1a7c28185a70b0d47d63828c391daa329a85cc4252171471e2db89aa9dd70d642128eea93d317644f48c450c4225b42368c331332347e6218edb23e927a62ec89e9168f25b42368ed5196632441ef899919622a663f88e2c93d31c2c76a8ca48bb32a644f48c61238e347c6278c2d080e17645988dcd168d176662a8c530e0a1adc4a4840720da25b4624848108fe11b490e8b29159e489c626896d08ca2f5c5cb8c5518220fcc5d685d8a43b101c5a3d21d168d48a6214894f05be1042911c48108fe34d288ec74b0e9207342d8911ca43f212459f515d86be45728e3c9e91532318468f8c4f18aa30b48e38b311b9a487c3589223244e3042911cc2d24361fbc91151c793d22a646308c55185a471c913c3e721a548964b6847f090225444a68749236210a42d88d4ea38f347c6278bd7172e31546168949080e30448e38b29159e4864836896d18921194240847f08da31341f98bad125217643f786b12447315c910c68f1a19471e5eb8b9716a2315491086cb0d9a4864836896d12d2120423f846d175a31448e389ab0852253c41e894118b5488668f8c4f243f30b44a6921d905e483490dcbad125148363ee87ef1c4a315a883c7e91c59410e5928b1f14e21a8434f814d081a177488389d69a3f347c1e18c550d8e2f5c5a88c2d22060f8c34083e72086486c5998b31166e3f9c7288dcd159e25444a6842908563144385861d2419486e62a8e0d18a1410e34086c717ae2e5c4a4840708ca120423f9043163e2ca46cf8acf0bb248663858c50a087119460886c712a2253420e882f09ea13cc0ef868117b22d4c49487dd0fde1fc462b8c5d069a410a90bc4210396130a90acbd9002a006400b8b06a41b404c335874b0b6a26cc50681950399347e79a8c5493d32a644f48d1f188e0f7c623842721ca3e549068cb5164a29047b58b99041233a4907892aa42319ec662520d9daa337a68fc9e9080e2a644a48d1f241a30ec61c86b724063e54232848108fe11b458f8b291b3e2b3c6198c3b18721c145c98bd307860f8487985d8a41b0f7c68f50ad8d8e42b268fcd1f23e546f630f80c313ae1a7c0fa91bca3e747cc61d4d1f93d22a6490684071cc2335468f92111b6e2cac5a38e2d105e484e3ee8e24a423109c7308cd51a3e3dac1048e2d241f1f74692520d93d22a6468f8359084e481c35b8f95164a29041bd8b99241302f4904520b830e0512904c92d0cf619cc8f78cbaa40f24b433d8cb6a40b1f743d652038d6e1c147ca92019cae25b28feccad110232c28dec5dd0a1a34da4f4c9e9188e0f7c8de40ab833602ac0a851bda37a27a46238a991bcf32d41ac84271cc233a48fe8e6119d2379c65a49e9a37a2a644f48c3b22db0f7c8b651ff8da626cc55f516d99520d642138e6119aa45b48fecb2514820dec49680bd23f719cc8f7c5370ca545b66548e6119aa379e7ca86b123dd27a68de869506b22a6421389e922da2f4c5a68de70c4225b45998b311482373452d8f95218a253c20984110d960b7c8d4c9c713c2285c1f091a923f343cc49451f7802e2af28d4c2df23b2033c1bf81f32351476600380a506fe46a63ca821c9bcf2d345e98359084e41bc6f3896d16662cc45208dcd14b63dac1bd8f950826104416d81f3014a1b2c4e389cb1366285c5188a03043a054478080770581379e8378b9317a60d6421387110e1e46a45928b1f148229646cf837b082610444b580a51bcd45b61ef8d9320df0d64213916c9b271a541ac84271b262c9458f8a4114b2367c1bd841312da029438881511402278486a80ce9b271a541ac84271f2a253c35886cb1b2641bc8d4896d16662cc459b8a4114b62b3c7138f6b06f6104c20889ab138626cc10680a523b22a4451489e300ee01e40c980cf058220cc34386050e9d46a67ca91a58e7a24b28b6d0c5164a2c7c5208a592351443e5208b989b270d646c949e9a37a2a6488789e89bf72ca4567874a93d347cc1e183e121e611f4310846d1866)))) (q (q (q (ReplayFast.packedGroup 6 0x109c1ac8f95129e447493486cf0da220fc44289ab139625a44f58a19166630dc728861d23f2275c1bf8ab583ea08722e9cc43240a0f8423f848117262d345e9873b186a174c5928b1f1fca367c4b48edb110222146208c3f136a2ad493a8c3d0fd624a434492651a3e30e43129042a4cb310c61e883f17262f4c4b48885244629d45a68d1f187249943608219207549d65a78bd51a1a3f1c37686e910b201a22e9cc35188648141f084271f2a253c88e882f108620fc4198c3d188249d461b927912d22cd47dc8b31151a2ccc728846d08fe11f42408b93169a2f4c36189ab13d628d419d92650c4a49ec49388d30baa174c33886a5029a03e293dcd891f8e30fa93ccc3524ef482461c527597262d345e9888524ca49ce4a08c38a40b481461a9271986e19dc4965205884e0d649028d25964a29041bc8e2d1a4e08243ee8d25187948162138359129e20bc41f8c3d24e225a45998a4106f238b41049204a4e32314716526fa3fe1c648a5526d8f02275a52fc2f706a51a6638d8719084e0d647ca911d0d321b0436184131356297c69a8b39249949ae41f88cca46348c492ec67321f948c6507923124b947e630e80c30c7647e2934cf95223a499e36886cf2295499636086c32295498e58f8a710d3d498652f8b2aa4bf05340a480cea4bb330492e8cb10cee43f292ec3df1cc2339492e8db716563e543588d0ca4bb0f7c2138e6119ca0d641bd80bd23dd496e3ee8e2ca4b336b44ed5257866a130292ac77913ad49460f2876e9d7f0f6475f521d8c3a30d28a2d1451a6936ce36b865093b31fb46d9472193b21c828a2d1d113a936ce10b8db2941f176439d921d188a310c9288c33220611b4507896b10fa4512507c41f06b22ccc5988b391482296c4df8ee706f6349c49684110826130c0f982db02d6064c08d821d039e283c50c5251a43a31149288c37188a1c5449b8c38a4a3310c2ec9251186d494e77b8e2b1db549461ac9251186a187433b8d43187a24d46208edb22b62ccc61f8fe71ca21fdc8db86691b2a3914076853d078644046078ef903ca1a448b9813f0a2e02f432152518d161bac49b8935187231043128edb1666275c3bc8d0d18790a264dd89cc806700cc01b8bb7042e0a22927c097012a234a926c47f2497221c4b54dd190d23742924cc19248f07941f984f4a487060c3ba49c19382490a922c02d00622d8c37586569383026c04f89c10ee902ce30f83590186053405952438136027c3b95241807200d4336523f8efe2aaa90ec5d9246248728f2c6a50d3e05340a486bb1a9510961ac842523c948f64188798a43b33e46028b7f07be24ac87e87dd0fde19cc6729213184e487491accb10cee330290ec6eb0a6e389432b886910d6037c03452198d7618fa909c67f1981483634592098dae3432897c6cd0856254288ec429211b21144a74f579f2220fc7ab8d7a9bcf145c80945d9a25e25246f38c6118aa17644d1899f243242344b68b31166e3734567921b09622f5c5a88c55185a1fa462c920911ae228c450920d242a313c0c886c70d023cd44a8894d07ce10a4215911ca41330b43f48c590fba2eb4496910107ce30443ea90df04ca152c7999214a11b315490c908ca40f0ba44a7508da436119462a8c2d240e21e446b88e512d248345988b37189e373456786c70d023cd44a8874b07861074846520788fa312461687e918b21f742328b530faa437c5d6826304ca15242a58ba1242a04144d383baa3f303e4335512f9bce44bc62f42418f0609043e351f594ea26ac10a903aa25f379c6168c610bb244bc881899918ba1fc45d68e42a25f379c5d6892c9bcf03046238de7225d472e7b6874c9bf737ec7ca4de799be0f7c79a8de6a25f030462391cb225d47ce30f863ea3c71e144d651cb8182311c1ef8cfd23963984674885f242624aa8e5c0c1188e0f7c72e8cfa81f7028c07d51afa46a073a6a0c1fd1a8146a6520837aa2ef109c51e8db71b3e2cac4b48f95129e221436786d1108a452a8bacdcd149545b670d8f94a2d30f7475f515f9c360dea8aac6270cd14546012802706fd450e7ca8f6d0e9144d64238520a21b05040a1818303d543d630e86688a1314242a250f394e22b1a837c41f22bd3b56236896c9b2715e43d585750b8e27a62f3861a93a310741bd49618a6e2004463c84d0f5518864f080ce818325840608c3b07be18848e58ca88c4318bc8b640c18bb225844a4899f1186268c25880c107be0f845e98b930c4230d436386811f2a2c7c5948d9f159e478c4f4462181820f841ef8b9317a617644b08949133e230c4d184b10c42231c61c86b71f2a2c7c5948d9f1b25231e31783df169a2f4c1e483e1084e0d644638b33166229046e68a5b1f2a43144a786cb13a248a420991a908212746317848108fe43cc4e848c787be18841f08b9317a60f2446188c71f2a2ca46c9cacf21e627a64b6847f090246c43a4874b139e281c54781cd00a21812463c96d08fe12044b4862f17262f4c36586cd186e19ec4e88b251652394456788c7125103064b084271e6a27a45998b31148237346bf8e2d129e08243ca87dd105e030461a85b918790306897896113d22cc46e68f950d6e03024f4d1f3225e25844f487050183481c31780c120de18bc0608d9293d318bc2138e6106b225b406092070d6e3e545928a412412) (ReplayFast.packedGroup 6 0x45f464c899d232d347e8ca925f07be11b46928d1f125934961ef8425084e11fc23e848108ca02ac1ac85d9248a2c9458f8a4114e2367c8a88d7f06f63494104899d1382200430c87ad200a363c43781870dba13d43b986ff12d249941f98b9b17b646f46355265971e2f3c8de8c1ca48b1764055899d138218642138f95129e1ac4417877503ca011c922525fa086465692e9194a4b745f46105239912e1f528cac42508da02ac2ec919507be2d7c5f28c911cc2326440085371a1a1ac43768f9510de2c943d78a41041235fa8cac0ab0bb22674236847d08ca46548ce917d232d46762ec80ab084a0f748ce923924b61ac45928f94a4b70f745208b99125a491e33f8cbaa47318641ee899d084e1dac37f9239147a36dc6cf8b2b12d2253c43c882f24b623da91cc3dd084e0d641bd80bd0ca1465605585d9133a11f423291952472491a924c02d0062195a923d24918cd48e64008619133a270434c802b008e48e40f289010eea0d3437686e900d146562ec80ab133a27040878047232a1a645b151958bb202ac4ce89c1021e011c2128427232a36dc5958f95129e1ac44179245933a270430c88010aee1dd448088f70f5a17d40ee8347069a005c11951958bb202ac4ce89c1021e011c1ee8425084e0d646bf915106f6082410680bf232948e64ce89c110de1bb46c75195933a270424084650c32200434c8be7174e1eb4417884d10de363c91c894f195e1b740f186b1164a2c7c653877313ae29c46cf86ff0f0a1a7c4b485dd232948e65d38be7133a2704232882f109a21bc6c7894f195e1b740f18b1f194e1dcc6cf862b0dfe26a44b4888d2445109692e8424a24b14e47d64b478e3225a2212c0ab0bb21094236847d08ca101c5a39043224a31dc6508c29133a47860f283f309f20bdc230818d0c321dd2892c3df20863984236847d224a265c4e08c9916e6308422891e103ca40648fcc6170ee944964cb89c107be410c236847d080e217c89286ef031a478422c82fb234248e28f0cdb1005600b45ab8b4b23b307941f98144a24b0f7c2369125132e270449587dd200a36c430b8e1f09ca1dd28cbcc9918de491c6105125a1fa347e33b8c92968f11b423e84651a3e2d1c8ec4d8f933a363c4374d1fa2fa347a6c7c1e32249347e4cb89c107be43f449586770fba32ec236846510be40146c78c9292bb187c35045d3816a0392212c46d0156176421286ff0ba632cc5f48b631922265c7528df512ba257c6d886170ed525764cb846d19222d8c5f483df08ca347a2e9c6ff07be39844ae85d30e2a330a4aec9970dd618643b5442587be11b423e8465015617642128e6112ba32cc5f48b6318ce3244655899710be24d46c784511b62406430b87750ed6138427283b91c3e23f43e783290bee23026c7c9971a3f258c80c834d09ee1d9c736890092bb0f7c236847d08ca02ac1ac85d9080e363c4ae8c771942267468f8c2903ca0fcc27c82f708c21bb406f87750ede36cc09f861102061ce268fc3df1cc2339c604810f1a3d25764cb86eb248a27044ae91970ca22ccc0c4896910f224ac3ee88f911ee0bdc30b80689b1f0f7c730846d08fa11946c791d90dd647828eccc77194230a44ce92469b1f0f7c73090fd0cfe476268fc0470d312e0e1a688fc8d3318646c7442587be11b423e8465083a43f449587e90fde109468f867f1949109634c869523b219fc21286eb0dda1d845c18cef19ce21bc7e34425884a47864cb92451382258c42f8df50ca2037c61051d99986265c375896310be32ea34cc1fd0ba6265c4b189370d31449627b88f10ee9347e6598c1918ce32444cb9246941f079427a469990be33222e9ccd12412339a212cd0d19cd07f637586d719a102ae2ec8a0f2462310c2e981fd17262f4c213835901561a645928b1f148229646cf8411082649344b58deb033e21f469a89ff145621141bf84250186054438a8c368d332e4c5a68bd3084e0d647ca894f223a1a6436786d11366272c4d58a031432347c5208c370e3e19dc38e89291a6a49345988a5b082647640a84d2586f618ec4964d1f94ba2ccc209924d1bd6067c69a40ab83fa2d345e9842706b225b45998b311ca2373452d8f95223a104c35e86cf0da226cc50180ab186e234633b91b6908b07cc16d82c083fb2d345e9873b03fa25b44b5887d188230dc38a927283fb109c1ac8b33166229046e68a5b1f2a253c88e84110826210c41f816d1366272c8ff89e314321a6c4eb81fd043a0de41bf83e124bd174e2e98d1f12ce1bfc2368c3308fa11fc2408c4317262d345e9842706b21cec69283e1181e30dc38e8715136a30e454191f9186a19dc30e9269164a3f9c72889d712521f9442286231e4a449428185450cd921169348b1f14b22c9c7dc8b25148211fc24089b5152a488c4ff842706b21b3c36892670c06211446882e105b20dfc8f08414a3f3079462186d70eda17ec8fc894f164e3ee44669209240b1fac61e51f9988620fc9048c3c9a4b49c469250438d0a3912692c42706b230d46928c3517262d345e984270e763e544a7911d108620fc9378c3d0d8649da2e9c5d31a3f19cc49683e10d22303a2e9cc43240a0f842e98d1f164a2c7c7288d9f12d221e44408c3f208630f43f5892922ef19dc61b50438fee1f4c61b853d0cee43d268fcb9317a62d348bb847d0902)) (q (ReplayFast.packedGroup 6 0x8e5ad806116ae01740118b53170e04541e183d516961a4434c4115923a24b4339802d00260044007802f071e3ff41fc92af16c5008e5c3847d06be24745a28b3d0046109c1e48dbb022a0dec51e8a411b3e352452c8b251ad241b46f583a9217e104c9148f95129e068c4e785b702da270a08ac42708fa0d7c48e8b45167a1d4c7ca8eb3164a2c7c7a58d9f14b20ea48368deb0826028c08a819b0cc2448a3a9c6730026004400786b10c76492458b4699805a00ac34c406180ba2e1c5ad8b5708fa004c008800f16de01845838f591f2a2c7c6cf8e0d1631018602e8b8716ae247401680130022003c017838f07860fe48698af880bb01744c2806089970e3c265839089bf14042c2416387923cd2047c7eb1eb901865ab80130022003c0b1805d12664aa448b86ff00be00b4017893f127624f45ad82d3156e0d7c0308b53071e0e441fc84df15f24344394872b011e2d9c196862501e6293411e905880c32d5c954806112ea2dba030c93f12662d6c007801100262c442138b5706be017495486ff16ce385c0308b631dea4a7c5a54061806200b432a87531ff901760b18b5700260044007805d12662c4202ec011001e004c5308b0707924a545b789491d3626242478b5b0022003c0098a61160e0174030893d156e4ad45a581e525654ad61ab92b516c61a148a852b58d163ff28a8c61f22a14a56008800f0026298458383c912eb004c008800f122e25d494a4e9b8022003c00989930042245c9548e9b12554a8e07b866a94c300b4017838f07224a8c2658988887726cc530843aa54700b4017838f09c60e4274dc7dd006200bc3f58e9a82c72d5c499893d02c643465b790d112ea2d8a8a8c0c922a125d648b92a91e69058e49e805d001e24fc0b1898112ea24cc951849900c207740de810925674a9437d92b18d1a3ff2952c6910edd4a8e5ab92a325494abe3428af8a54f24841e98e5ca547004c0078011116a2b444588b7b114e0084194887900be00c4030802f126621cc3d992a316e54a9602f803100c200bc04788a5115e4a9449992a6a55b00b401792ab889e0e42954c3c307921cd639a8b52a54f21cc3d952a5811e22bc5bd80130022003c452802116e622cc5688b5704da21e4951d2a5127e2d6c1af92a2a54b004c008800f127a2adc3128b18a54720c43ef89210efe00ac01789d71b962c0c5a788cf1a5a0cbc1e182a89b9721ec3bf8dcaa5430c7c1a950bb890242ea94fc02d00560794348813ca53b131c0b884c0a5374a6c261817302de3bfa94dc17902ea3bfa94cc25909220efa94bc483217e35a27acc0130022003c35886c71eb22c5a94acb172527398c7fe5291922a2c62947c7dd12614a3623983a6a5171fbc497478f9b9a1e3c4a652898fde4a223c7cda515561e3c31f528987be085c3bc879b15a62b6c4ea8db706fa18cc497528783ca13e293fc02b005e49fa942c6190af14a0e6ca8b66a50319dc58c527f869e0aca93ec7d30fb2228c133527b8ef61df44d24b8d86722e3269cc77f1a713bd630e867901923bd479552799246355293bc145028206ac0f549e98aea27a42bc527593aa2c7a939c45512c60bf41c5527187ce365269cc87b1a713ec610c8fb0a4df216442b8068a4d3019403188749a6f14fc2a08d36a4cf115422b8068a4cb294c487525f8c3a19e4064925d953e190a92dc6190aed4916287854ea3eb08bc3d651e188620f5c10b919c9fbb11cc1ab8fdd1a7546f630191f5152146767f28a410f36465e4858378a32b06bc0f34fdf87de2f027c8c5a70a410a2614487989efb08bc42c885707160e3c0c480689eaf2fd400b8015161d28e621b8849129d1cfe3be835b155512d641f87770fbe24644408f5712d63df439f87c51f523f7c56f8f47005216cc6fb8dcd160635ec4a7924f119e05e417389cb096a28e419d827d1cc91cfe44089191eae25a43ef8777107e177c39f8b0316023f946e68799129a13fc7c88a7f0a86197c4944f918b6629d4290863912511cfe44089191eae25a42ef803912d63df40d287df0eee20fc92788cd139e26d45478a831f221e644dd8b27129a16bc39f86029f23177c27f85ad0a861c2c3014f5791021f7c3bb883f16662cc459a8fe51e8e37347dc8d7b0f32365c7c88f57129a253c92788cf05ce07c42d9830702f226ac4e58a3514320cec69d821a9efb22043ef883f06260c247c88f7d119d454621386bd22930dec6d48640a1b70ea418983aa817f02fc1ae837a9bb31944329818d1bb135de8768d76a00b20146a6c0450ae934963bf8d4c8f4b1e943d385ce884b49742124d1f802e006401e46578d221a2c60c4425a2fa195c05585d9080e10944a48d1f08b6267423e846518de34948f0925a9a4b195c20384251292347c22d90432339195e69284251a3e195c1ef80ab0bb2101c4a4845b133a18644009245163e367c4968677183607943ba8773031a1bfc230896910c6452232bc3df1a4a109468f847d08ca195a34cc1e50289195e05585d9080e252422d899d1382109c1ac8619248a2c945208d7f06f6082405e865718ce30641f981e509f21dd417b818d08c1195e40086990a6e00ac32b87af0dda21ba692d0431a49363e38c8e349a4b101c21289491a3e116c05585d9133a2704087804707ba1a6486d4d1fa4ba4654236847d08ca02ac2ec8d1f2086) (ReplayFast.packedGroup 6 0x1f6c76d8b19176a2b443f28b2f166639447a3835507423c4256bc16513362c3c08f802107860fdc1fc8abd15f21cd63f88ad682cb003c08f8021089e021404381650e6a0f0c1fb83f906a62be403182f905ea24d44b18933072222f40738ba10dd62b445878687165d1cd60b2811f089e1cd40078041010a00ec533838b071a0bd40c58353203601a4152822f1aea17142b94735801e059408f844f010a258c49a927312660d4c1c58b0d045e1cd45614165801e00fc01e8b4f077a003c0b28083010a2d6a5a7c00f02ca020c04283eb16b52cfe22784d5169d059608f8021089e13cc1e183f7157a1fc44998e2d1619047e007844f010602144cc8937167e059455b83f907d62be45bd806310ce24d44b18b5b161624e435884f705aa07a418087670dd608241188901162e2b0c3ee861f0d0a047c3bc8ff496f7003c59f83eb07ee05944cc844f010602145338b7b12c637d442f8933127208d4257839116ff060c27b4b7b801e2cfc1f583f914ce05944cc844f0106021480c8b5309ee2d6e4998939095d2d4e0c381e882cb2cfc1f58b1307f22be41e189371332113c1a684eb1272003c04180410076299c0b28b531bea217c43288eb11e2256c0c780e30a7615ca5a9c00f122e299c4b1901921a62c3a59fc00f14ce24dc55b8999089e020c01f803d010a2d4c1a7834d16b624cc4b18939161a406480d893515722cfc5878b1707160e341e08b0b0e0a187c11a818b162640bc034835f0b921eac3fa915b15a12d6e42f823507152d4e4cc844f12722cfc2794b4f83060e3259fc933077a12ba56ec3f71ea51cd60108b0b10fa244441787890ef21fac43687351c5a003c585887d1ad2119401f803d07860efc589847d12722ae239ac00f0fd6010401d8b33166a3f947dc87991252233428b867315b91a661e18e2c841f1c2c3a4411f801e010401d85170c3215c42b9811f100e2af208fcac3163224543488af90ce60f9c94540318c321fec2b9402d8cda177c33540239af62cfc011402b8cd600b408f4023841e352a009c3f1091240da008c21106b60df2007c02300260044007802b00622d4c34c83ef16b51a6639a8031805600c40098011001e0f6c1ef8b150d322d3a018c02b00260044007928100612dce08e84c88063003c008801300562c5c9638b110ce64924358803116e62dec4a68b251fca2e1c5a78b7f00424a446934b87842e1fbc3cd890312552dfe96486731d352dee007801300222c5c0158673258e2c445bd8b87122200c45b9883f16fe4b2495c9292a593004c008800f17694b1e33992490026004400792c6a2db45b46bf52c78dd62ed2962c9151d054b0e0d88106a5831c5476d52bf91b21dc295ec7fd1c1d10b6216821907014aee0788717236d4ae60188e6116e54ade38d896c96f700c45b980130022003c49d893316f620d458852b58e3a38d2959c1dd09f14a0e3129282a5630cbc47d52838e2a19aa8e7c61111ed2dde0df908e96971c544b6402b80564a0a1aac6250e0219aa02fc6c71e4900be48d91ce80570f0c0188b730046017c015802f1e262ddc9598b4b169e097415482af063a1f743fe8355256224a25a5d2b300622dcc01180130022003c3f783e312522c544888b4aa567008c0188b731e262ddc1e180130022003c81b8abd0fde4a4449452b18046244c4888b77170e4abe24a9036a55b187433652a98f021e0c4d6529f832e06644b65295863a0d52942c32704d134ae4a7890f9b9a29aa018c90f16ee00bc01887f70f612cf61f981e509e1243e0098011001e243c55e9285167a34aa942c3c307be1cd25b3c1dd0ed92d2e24a8b868d3319cc0098011001e2d9c5da867f0d322d2a771c3ed071d287650e824c96af0c4c5ab4b5f83f207c41bc4b57860e130254fc7510bae1812051c0a31a9500b60df8ee280472d5c48b802d00462d7c1e78b56805b00b40178a9f16a60e3c0098011001e24b44959285169e0fec5adcb5b15f14a4e74d8b4ea50b1fbc59e8b72a4ff1af44a851eb8c3e1af4320516b885a45aa5b7c42d06f20b842604a9f953e2dbc5b380231cfa2d7a8d9c6c71f2943463fe87d4a17f285c10e508d8bbe1f1254fc00f0026004454f8b18a0b309c47fec43109813d664918357078a11c407b83a89deb084c8f5442f885e46ca5b1c87d12d52a7e54f8b630cee2d5c0118b5f078a365274dc0310056201c9424a9f953e4ac45a54e7f8f1a24aa6f4c96d1bd61c8254fca9f001e004c0088b5b8cfe2c6254fc02316be3d945ab49f5819219e454f8ed6890b04844fa83aa80bb457c4a74023804600b4017805d16a610f41c841158fde38b202ecb5700ba2e1c0098011001e04542424b45911a273a59ec031005e2d12242cabd167a2dcc018802f090a2d163ee87b0967b1fbc242c3c91c59068e48e84850752068c4b64b07814a053a530c43721191a661fe8698822b01745c38b57006200ac008802f14c20d3c08a8b6f100e186415690550ae60ca43e8826c822b298458386871696201c08a4b07879237a2530c3c9123a004c008800f0042349c5b9890f806200bc40287b08f2f276c4878dad1b6e190c1be8797125d25d62a5857280c3266473f402396ae017401180130022003c58892ad160e0f240308b190ea719dc6ca411587fa49fa030c011001e004c9568b0707922c5c5c3891d2525))) (q (q (ReplayFast.packedGroup 6 0xee4990c20104694c7e5998e51236d4bee04e8099056608041584f8985660ac410082389ecf1c1472a4ed397ba24744e0c7611f122fd23b0c76117d21a2c4e092fa97b33b4c7d149c19f92027c3b08be90d16270404c899517ca2f647b38e6d0af13d9e4e0899517ca2f644c88c050ec22fa47e48f6697b31d845f4809b01320f0c1f283db17a22f643468f78a63b10c41ab837a93831d845f4868b13814c6e4b69319834219aa7d5c7f117a93b1e4888a971fce367c5928969125223144a64eb9923224a2722c6d112a11d863b0869125f62fb475c8e45132a2f944c88c050ec2245449487dd0fca1fc45fe8bd51eca4bd45ee4eb98cee2fb2722c7610d2227023b0cbed122a1d846068e4517a22fb433c8f3d1f5636523b0d31917da027c04d8e450ec21dc437f891b0c3a2f4433c8b331fce394433586690a7a18745e88679013e02646ca892902261f7475c86428ec31d846048bed123639145e88679013a026c35893191662373479e8d951d8e254298cce4517da4c64602891b17a219e404e809b1e7a36544948be507861f7427c905508ca21e46b4531997da246c5e8867912521f747944483910e120c6b440f181e21c7c335531787e240da7c7c09d01321f743f287f11f1d47762f191dc9bc739346cf8de29eb708a41c84f299b2a24a47d187e517f939165f6891517a219e404e80991e5226746028d4317f2365493889291c8a0f0c5ea87dd1eb53ca65e88bed1e522f9298acb3316623f9c6e6863f1ce3253428b8e70a62710844a745d78bae178c4664d8790fa3e9a3b0cd87131a1d826aac4731aa94c463fc8d289b0f2fb46c389c0a61f383c5ea4761981a4c3c5e88bed0d221d82987cbed13362f9448887611e7a1a2c5f4530d871e02d46b8530b8c3e458a984c0d302754c1e17284c0a60b0f84495429f87820a7c1dd4fa59f4a24a2981c8350f354c065f492ff8ea62fb256ec09d0136026403f83c3027604045ee826d07a60f3c1e48bd517ca2b745ec52fd845e201415952fb981a4be63b08beca4a724449294e859d0a2f5297bd27117a13af641f8ebc9fd320cc7f452f3921e130a978cdf7154938865558a4b1aa9385e27c848f08c12a6e312911f16951d8604f809b00fa02044b2876117fa388433b867f0cf62fa45e88bf513823f4c5fc8a9b25e21db43ee87eb124e3dec39c8c0517aa49244cb8be518123f4497992f51c2e02d46d952f5813a026412e83f505614bce04d809900fe01f40408143027a0fec1fa80bd242a2f741ab9209886201727e9c7f71b193ebe0a28143016a0432796c82f11f538863b08bfd122a38843ee8fd29c431d847108bfd122a027c04c805b0aee15e4287853b125a027404d809900fe01f404083c31f462f440a18145016a04340708a6704c6485415883df17a938863b08bfd122a027c04d80990fee36342bb857917d214f428b861d1c422a946d28643125a02f41e18fa31f5d388630e876117fa245404d80990cda03b449683c302863e8c5e8476192ca027c04d807d0102388433b867b17d22fd47968bf924121ce43b0876c9c4338843da809f013202043ee9244a5e324447e952ef81c219427e9c09d0136026403f807d010224ac49483c30cee19fc5f48bd1028a050c07080d5242a04341ed83df17ca3f4c5ea52458aee49142bc52ed94420932796c7e11222026c04c807f00fa02044958929078619ec5fa89c11e5a301425a867f18122f444cd814517ca03841ed92149b9f12241f5806325d605f40c1841b09e2250c18c8dcf07154bae1f5838ca5d30d3c47c52e79062206a333c923121a199a972cc63191e44cc64452e3937e1302970c3bd250a0eea96fc91912d54b7600e80e6a5ab0e3c1c5818925a94b6e1c592d9888a111c03452d7871e0e2c3d687b10312172c96ac2ff00d1178648a870b12d219a42f08544a5a71fac873524b8612492a968c94d12a2210c21589c29daf19e476b52cf865612bc04588bca59b17340c68068a30718ac8c152cb8d5e25140d4817b02bd4b26546869f12ba25b42ee819d014a05ac18b89c913a634d450189ad23a2053c1b28aaaa2131a9434f819d02da4422963c6190d161daa95cc7fd2527096c3ea52918a921f62945cbdd002e005400c8b12a5031f943f88c711b4e30ba939c999234b0d3c48047438e8646944a84743965626fc3a1526f92d637ac94f830b1a69499e070838ca49318644ce8774a35700a401387a0a2ab1f543e9854904c60102864c05515ea212a80dc791232d2be65e880170032005457c501986ae0f141d350118c021b1410741c983921b243a54eed90f6316a762ceed1d8913fe27f91549aef1074264400f801e35da7fac00f24cd347e0078d1e9ba3003c6e84f7d801e49ba7a9c00f1ef937660078dd89d47003c8d54085801e0212041c00f010500f6007803c810f003c043403f801e00fa020c00f00812e860078ba09d37003c80d486f801e21ba6fac00f203136c600790c89ae3003c8084b87801e3a8a5bdc00f1be92d3e0078db08dcb003c3724b2f801e35c2034c00f00d1216e007885a961f1c544b44ad78d1e04f255bc5bd0b310e8641f8d7a82cb1fc43f58abd045e2b0a08fc00f007e00f456b83bd02ca263c4cd811f07422c4a166c2ef05990e860078b0d12222c3c010803f008202140438937126a2adc58588bd0e0a) (ReplayFast.packedGroup 6 0x2746f389991201026e040807f00fa016490a83df00ae2fe440087f7180a2ff44898e5c80b714dc32a40599d423ef45ea805907c62f9202ccea11f7a2f541f38bd10786015c5fc876117ea016c1148f0900b22fa440087f71db2301202dc09b00ae2fe4533852b00b61f744e0405b80ae2fe402d87aa81373a847de8bd507ce2f441e98bdd0786026c04c81012611016e02c8bed122a3cdc02b8bf90f523e7c49440599d420f0c02b8bf900b2016c1c587ad089e379c5f088729f7b3a841e1805717f2027404c92fc9f570fac24a83b89f4b11f483a4f9f80ae2fe43d587b11bce08bc7d58c049f171b1c8094f5f803608a46b84f15900647d276fc70b1db52f8602b8bf9105e21545f04ecb893e0ee2764c01b01c9379e02b8bf9105e217c5f04dc39ae24c3400d92e097c31924604470f92221c3c6f0495792223cd2324c64917d21d845fa86c712ae2fb45f08c051d7624543b08bf50cea015c5fc8fe7202624a473a85170fe22ff46d38bd497c32fb448a876117ea19245f486750c3a3b2c4ab86c7013e026c04c8de7181a264c4a68b251fce394480986411b8624a428b80bd07863b243ee8be117a1379e3b08bf50c922fa45f686750d8e015c5fc809f013225349878b250a7a3f9c4008de70ae5370e3b08bf50d02027404d8f35126236ec4888bdd181a0fac7c784951b863012765c64917d24bfc4ab83c317ca015c5fc809d01320f8c5ea822f1e2a0acc3ee8fbc92af3a8476583c3010201fc03e92150c922fa43b08bf50d8e027c04d80990d020f845e88f5f12ae2c947f38e5117da187477f9013017a145c5f0c13b1fe615ca4abc3db17ca1d845fa864917d21b1c7ca895717c2107476f4f5f97d21d847af8bf49d8b015c5fc809d01323b12765c08100fe01f490a805717f2027404c83df07920f6c4898bd517ba2f945fe8ec58ff23aba750c64926012b76213805c8c933b2c5fe876117ea01fc03e80811226192490a8add21aa2f42739c70f1c692b767628ea100ae2fe47cf8ec51ce6088c5338ecb01aa2b745fe89130136026473181449ce7020403f807d0c9248547cf8ecb17fa244c762809d013239cc06a8a671f160acc15487dd04aa41cc5ee4f8b9226015c5fc83c302723e2a739cec51ce63a861fe8be5010201fc03e86491d424852739cecb17fa244c762809d013602640a2913905651926762805717f208bc32489a781c20fec1c7464980ae2fe47658bfd12261d845fa8bd10d0e3e943b08bf517a21a1c02b8bf91d8a08bc7658bfd122639cc32489a7071d39ce3b08bf517a21a1c02b8bf91d8a08bc7658bfd122639cc3d84f9f80ae2fe42988ecb17fa244c76288050f623f5c3478bd11f961d8486a8bf49f2f109c4a74f7b845e0fdc1c54ecb9d8a015c5fc876117ea01fc03e80811fa614dc3478da717da2f4490a891521a93b165ea89c11ef619cc34792f717d93a7623990189d0b19ec1aa4d85840608d25ecc91720ed270679b8eca93731a3c32840579f923ef402b8bd917a226e460687dd0fc21fac3f78bfd180a2f5497a899317ba2f9448b89c080af26e460680570fba1fac7628e9c80af2f645e889b9181a027404d8f9f00ae3cdc74283f91b0a13e2742cf3717ca3e5c7424f378ec23cdc5fa4fd181c20e427cbcbd91f2e2f4202bc07f00fa020490a805717ca3a863b08bf51cd739f45f64e17a3c22c9469d405793723034040807f00fa48547508bd917a2015c1f98e6a80af027404d805900ae385c27d4fbb84aa0ee2735ce6b17b93e8e00d80e89f3f26e44998c0c9f2f3e5c7654f1788ce3c5a7cdc3fb0d1e03848354f9787f61d845fa809b0ce61a0483580e117d13a7674e8c048613130c264830906792f665ec8bfd0ec22fd47a0c6871e253a764dc8c0d0f12027c04e88ff11323a72769c01b040235c25ecc9b9181a1d845fa86871e822f64769825d21ba2f527a0cbdd07aa245c3b090d317e93c861ab83aa9e0f12547534ed387860f9c1f28bd5255e2f925eccbd9137230347408c050ec22fd43438f069d03227c7404aa39222224c6b48313265126e6040807f00fa26e490a89110ec22fd486a8bd11f7626e47698be50f1201643ee87ef17aa0ff497d8f20937324447698be5013602644dc8be9154624a44968f130fba0f0c5fe8fa317a203847cf4aa38ec22fd404d80990ce61a1c7cd49b993723024488876117ea1a043638d43180a2a8c5988dcd12523c4c4a687dd1fa22ff2551c76117ea1a044888ed317ca027404d8f41087a2a8c3b08bf508ca38345f64f418ec22fd43408f4117ba3e5c43c8ff117d93e5e48889291e263e5c5fe4f418ec22fd45f08e6917d92a8e4d384f093733b4c5f289651e821d845fa89b917d21a047698be5089e1e24551891112c626649994c0187f2499a4dcced317ca113c3c48aa325f24cd460089350a2e26e432a53359da62f944b28f40a667350c6024f41927225647a04c018f122a8c3b08bf51da62f9403f807d0102258c49a8937133230045f88c050e0a494a998c01d01c94cbe7bb896aa65b1b1c4a6532b820e4b82987c91b0e1618743638669214e25327cbc7dd0fde4c3a769ced30ec22fd499587dd17da1fbc3f0867b17aa2ff497a8f96a5f74bec11c532b92223ef2994c7770f8d3ef63b08fbc805f19d40175327906a1de4780879b083a4c96104838aa647)) (q (ReplayFast.packedGroup 6 0x4e46204881ca71f34b465e538d808e15c29c5cd3318d14e2615a82069cff39fc4eb5387841208847738c50a70b38b46625383888210fc03453818fee02729bfc57f1a9d3d8e1c58f6307214df661b87ef19754dee24483b8a6f330dc1f18c9295f724446b48deb15f54dde62c8cad187e3e6c611530785d64c1a11fc3cb06c208fc6a04ee998b234645d68ee8a6eb0f0c1c79100a6e703544dc5371a6e230f43f48ce0a6e31f843f78c3ea59b339c3f78c4480af015c96652d580ae4b5296dc05725b54b5e02b92d69feb015c7fa4d1f80ae347a6e8c0571ba13df602b8f7c9ea7015c7a94dd980ae376200bc057002d005602b80148033015c00c4e9b80ae3a6a437c05710dd3e1602b8f849beb015c6fa4db180ae36c27bac0571ee92e1e02b8b8696f7015c5bd4b4f80ae2d3a372c0570dc935be02b8d6e965f015c597404780ae011a6b1c0571ac501a602b806890b7015c42d443b85d610ea718c9131c614dbe3fd88a126db152c3eb536b80ae016400a8019002e01043eb5369913e3a043e9854b00f94d9e3bb87e10f314d9602b86e30dbe01a29b1c18524cd4d8633f8930a6bf015c34883fb1f36038432981e1071e19442e4822b00d14d761ed8d2c825b0ee409683c0801f0fbc070800ea6b724cc49b8cd2a6071de4981535985f608e29abc2fd07214d562f985f71df94d4e02b8e9b10e54d4602b822f23ea1ec42e592d4a69f33ec2398c9ea5b3015c96c400f80ae499c1c7800f269b0bec0c6845ea6970bfc17e8392a693243c989534781ba0fe41c6534593be28229a1c6c71fd94afe46b92bea3ef015c00c91f69f1b015c1de87d91f1a1f52822d045119934764898d1ca6830ca4133533f803a006c29d806704714cf63458650a677015c37486ed00d14ce673a8c869573015c00b801500322ae299bc6c726294cd602b85371a1a1eac3d88bc50b9a0bf403445998bda144c2cc5333803a041a987c7e10d02390a7e9c1b11fa54c260c181e6a60320cc62d52ff8fea1f5297ec6bd12994bee3fb87d4a5f31f8462c52f7863a23ea97ad25318b54b9e4448c5a9e53201c79446318c621e7296fc3d518914b0e4ce92e8943719dc6284a139436284a699c9171a654aee3ff8e0ea57307943b95299989e4a363a98c50a50719cc6e24b07922a3142351c6a30d3e067c5835271900e240291bc0450ae148c624c84972429487e1a684faa3cb015c47c88f7069a185c6fa8b4f12c547867f38f24a3bf076c3b951c9966234fa8dec47d06be0eba8bdc0ff010545ae25a8c5ca2b70bb41a8515184b23a9a89cc61d18a144a67d38e572625449e12b82aea24b09943ea4f739ee63fb288dc5f300f9434e98990ad9cae3b52843cd9f14e225b44b4869f062e177457d50838ef2420a839cc4b06be31227f9c6750e021d227f7c61d1fd749d44a64fdd990a085c6184fd7991620fc6424fd38172057a7e5c057002a347a7e4c7771fd53bb662e8eed18b13ef68568ca90d7a331a7d8c5e50b76186a7cfd1df1ed127ee12c83b880570d5c30e80f3019219e41e39279149629446d289fb140a1904358802a9623015c00b8019002a2c427c8c54f1f1f15d42bb85c30a753e360db8d629e6f01141594f29808a0ac278ec32900b3015c02c4dcb9212449a212c36908491f9e3f38dca9d8b09bc76240ab92ca02aa060c36901813c2648c915a9aab0f346aa4e8b923a3a2a76fc80b210d379e3438de6981b0f1c60643a18fbe0e825f6c8391f6122e648c8bec916f22dc04688b89dbb025c8de4ed98c3e4792212c26f0849372e4908dca9d8b25949184ea3907e412269bc0391a6d02ae1b480aa818325940604de39236378a6aac91b1aa93a861ac91509d170f147ee4e6b812648da701cb7522f5379e1f289309b77246c76f4d8d922225a26c0c77925cd03c648d80f09a8324749464c0d92463fba0b1c91702c5302633c92ba980b0f5c8b54bfd90c244925fcc67f24e12fd6282911a8a1b14348944bed8efe3c725f4c7e3243d2f9644492de97c3228c95c4bdd8cee3bfa5a5c91b16952f5648d928291a324544684bd187e24a625c5c5011f212d0e16f8d4094cf0c848e442cd84060b324e0c5170add1d862ba85e70af1192602b8017002a0064568409f80ae005c00a8019162902767458098813702e4961409980ae005400c8017174102060dc83c080ff0fd448a8c3680fb015c7014059802e3a8a02bc76117ea015c040807f00fa0164735921480af015c5fc809b17aa201404c8be91b1a1a3c5f0867317da2f446f389151e52301204cc05717f2026c5ea880517ca020403f807d00b248543b08bf50d02026460489c1180a02741e48d8117ba30347c78e42813b2f9404d8bd50ec22fd402b8bf9100a026460489c1180a1a047c68bdd1f1e24c204cc649105e1d845fa86c70d02015c5fc8805010201fc03e8059242a2e2c04f809d01322d0c53383c307920ac45ee825d17fa244c73a8bed180a187448088fb132621e46068ff10e162ccc8988fe706de1902533c92d1b76244c5ee8ec517f9026e04d8a6718121d845fa8649105e2f845f48681010201fc03e8059242a0f7c76e4be180ae38945fc4a678136020403f807d00b248541ef8be500ae2fe44e08c050fe2299c7378d8c94cf020403f807d00b248541ef876117ea270460287f117d21a0449849c1813e) (q (ReplayFast.packedGroup 6 0x15ec28a4917802a006458642d186920b4243fc49300fa0fac2488fcb07791cbe87189308b3f22844518fca850723fc47b82f906a1049e50b89c6823b21bc47d40fd922a44542cf84a3122a244c65e85a5024e03f46498dc707d606e40d583b9023a112c14182b7913e264c4c44283922a306c61b83e719824ed43f884f9132a0ada08ec4f509e2264c9da82f5071503f648a859f0946244c65e85a5186e049c60d825101fa1bfc395872f178232e465b81cb0d6e1d2c5648dcd1baa0472128c915122632f443c889f222233043f8883306724124210811d927e31fa07ec127122a306c1f2859f0946244c65e85a5186e2eac5f58191122e262449f893d127631fc65b8cbf08422634234811d0fba24943f88cc11322455465c80a10396366435b8b2516522cac4fc8acf137e1d2c2648703050603f208ec91518fe306c1f2898d08d210845d58beb023a33044c882b6823b0f944898917215e20cc19c8b251656412451289bf10fe24c4264807b023a2884128498d98fe108490b8cb91322330485783390e6b4b8c59545a587da40da2cfc1271226245448385a51c3a2634232849f09421cd460d8b65197a2fac6498c7f1632431c1f28047186e24cc6618421279613045358dcd14b637549899229082616dc0b689b3157e152c459859f0fba1f4a2cfc72911661cec49886730d0a3294369860d1d26412c34a85f91276167a9e5c8b3065e0ce466089910c221fec47f53c590660ce48244de7802a010239ac913122a32f44c684a10b4a387409389151836324c65c83e5218e30dc39a8cc1113e379a58cc019002a005c58c50c787da4eb25b9c26500b222cc863498d8b4a0eec1f683c3078208f470e8127122a4f149e0826500b222cc394893f131224ec63f898d132232fc60d8c93186e330c660883308421fc419c9313164a2cac51289bf05162dcc49853c58b4a0f0470e81271226245465e826500b222cc60d8cb91926379e6f387dd01394f0e4528f1ca77f11340f453bd8fe230fa90bc421242e29ac9dccdcd1b3127ee1f689fa9f8701a429c864c9ae335c40738063046916964898915197a4f1c2d287dd0e5b1f54132809c8b4b049c48a8c1b1f86324c3968107016a244c65e93c727720ed41f28915122632f42d287daa7734e6c7e587291bce32e27e1c72d024e24544898cbd1836125498b83eb186e4e6c1f38fcb0e520ada68fc2f506a51cb60938107016a006c48a8913197a4f1c60d8d1f0e5a324c24a9317131230dc4ca83e7056d347e9e387dd224a347c2a58fca8e5b049c08380b5122a306c3968915122632f40938107016a006c68fd3c724661f6c9c083b504ba2e42396c915122632f49e383e50a963f2c13285a58faa15742aa8653194a15b63428930856f2f04498412787de4eec9de93c10ada040c9e3939b1a3e049c04382630417152c3ed41ff8d1a4cec32841278ada040c9de83ef27764f049cd8d1f278e24549dc8c7f021e13f42a693bf0fa61f6c05e80e10256049c3ee823d076e097461b81ff19260f8c9e28915186e0f8c2a687d30fba3f0c9e141ff922a329448284b103fe24cc4c4893d1276330c4ca8993197e3ef46808cc10c8238647d041ff922a32942e88bab17d62d94483890512061bfc394872d1972340465b86b30c822a5c6d28dad14e22b244ae89e50d3e1d243a5814b029a16940e68a0714122a144d289ab0b0e0adc10581fea79312841dc53bfa7824eec2b68103278e1f6c12e93bea78f22cc45a8fcaa77f0fbc9e0856d02061f6c13293be8f4b0e3c1c68b910f4a471a9dfc01f277d15b69e093bb07de0ef41dd93ad04ca098c251807d116615b49df53c58e524f0e68089308adb4eec1f783bb130a24549dd93c107de0ef49de8263007e0eec251807d0a9a387464993ad11661f4c2b68673122a30dc1f1928e8adb4eec9e083ef275a0ef411e82650776128c9de8263007e01f42a68915277231fc70e8c9301c215b406e88b3028607ac7e1d3810c1a17e422e85708adb245461b83e3116615343e987dd008604dc09885690ada437c9c08515198232ec2ca8339197e0a2c4188a231b9a4c4c4988cc31f8634029e0c913122a32f29dec913122a32f49de93baa77f4e045c853bd87de04041de83bb094601f42a580d302020fbc1de83bb094601f4459825d00361f4c3fb8b90a777244448a8cc4a773244448a893f1989284e6788c4718c2369c674430d913a0b6e1a288fa83e307c418682db14251d36703874ca76f187448d8f70a76b0c6c1a94b45911e2d129d9c3f31c214ec63fe9272a75f03741c653ad84ba0ef2259c67b0d8e4eb44a887530e1612cc25e8e051c194eb6363870b163e2ca46cf8acf0ea6383425c874aa7572444937cf231975471e226844b00d12d5e06f806884e310c45ab84c106f22dbc1388a13849e284c10e40a388e624743e0878101450b962188a6d164a2ccc7fe84c31a763b04172926f02e6471a6fec4c11bfa0de29d4c913122e31c29d3c3ed25a94e969d18c17079e304a9d1c3e507aa31928cac775232a1daa9d0c255007d028e21883c506ae25ac5998b31167229047a58dcd137e0e9c1d48ec11a762dbc1bd8b5f02ee16dc051539f84ba3c1a6d1c9d91b462e629cec2f105a14e6e250939984ca0ee29cbc1db0946040c0de539584461ec27eac8891faa3c429c9c2210715) (ReplayFast.packedGroup 6 0x4c4c6515443988e46146515441a05649be9378caa8e4b006c0af86af0fba165c39293eea6ab4d54a1fc1bb03661aba9aac01700fa0c8c10345978946128400b42d1928a165c49e85670ad2155429b85331282022c04684af05a212aa5abc0c1186245f464242d1811a022c00d87dd0ca238dc9aa942316ae1c8c168942696af1944a1182d1287e2022168c01b04aa0fc41de82d1043e2d5c083543f8fba201ca13943d933a4b1aa13d02b27a6176463f867b1905508ea1780e3044a01a29aacefd26aa17c43574e3782fa057a168c20705a20aa22f7c3591c6d165e4a2808d0116145c3ee94230f4e509c2c585970bca17bc2b387f7100a200449e84af095650bc49b8eb928771dac26e876ca8730e2c1c883ef26114f160219439125219dc61b8cc3197a32fc649887b278950e66218c9f198250de33b83e31b2950d63bf87c6a867187465c8c6902c63142a18ccb10c3a3302a14ccaf1faa32b2a13c9452846022c046893d095e1fdc25587a70a2e1f74a1394290e4625044028535285e24dc75cd02b1d721764a15542fa38e50b61f5838aa85731fc30e8c7ca8531fdc4a088b70aaa158c2fc54279002508aa12ccfd19ea3f546775403a80632aaa11c9450116117400d801f0a7601940af87dd282e1abaa07c79d1dbe316c10b8c40a057503c8158cc4a843135c26988fca83f48449e9541d9ad2506e671888919c150665e090d6a82f1c8c9fa541599fa330c3858cdca80b501465d541399ae1c2c65e541199f633043858cdaa05724648154f399e72338c3bf8ce0a7f350446624eb99a024fe467e8eb919dd4fe668093f9281e24a2a08ccdf1f1632d2a07c91f205550366738c5f188a502e021917ca423484466f540999f633cc6728cc112361de4a03c96d1c5738ac3cc54058e163352a01c6c719a950061c5839107f6039a9ffccf919fa33d49298ce6a7fb32ac65a8caf24a632c29fdd02f20b51a0e65d8cc11dee32fa33cc6830cf2306433e8ca88cf319d433c8c1e8d0732e4652868318354fe665c8ca5198232fc3638fe8a7ef19cc9e953f59a024f4a9f9c04327e3440c49553ef9a02435a9f6c0431892317462b8d071a4d0b8e17191fea7d7253446685af23fd4fa636b92c70d1618644ce8db326121db29f3c1b1017204328dec91d23794f9602187eb10621de414453e380ca019c23053e1933a4ae29efc67719894f761e1847b808624aa23cc47908f634d29edc22f07ee0e4a9ecc833008621ec3bf87e50f8a20745768ade9e6b010c79a4917802e245a8fcc99d23f14f5e2e185c90ee93e7e3bf8f9ea7a7010c49453c186864eee24884f8a7130d3c3fe82b09cc7010c731864ca70f3c9431f861f196d4a0629385730b761452904c069238e4eba8fdc221224d450633b8c689d1f1864747510f982619fc634506f8c321dc2816c80326a1368e31287010cf619a25d4c68b00fd26161b389d4930319ec6344977a502312248ac7d30fb61fe4133490fa20224c2482c22b07250ce63fc87d4851705248a04043808640b2128c32704cd03f622e857280ff1fdc99a4043922a03f462893bb127e31fc4998cc3084e24ec65f807f186e0f7c9e082511982010c9c487f5164a443c65d4043a776010c4c093c10faa1f4c13282630be60264395833884a34eec021891501fa314449f8c7f1266330c49d8cbf00fe30dc1ef93c10fe2368c65d89310fee26044bb89850faa0a2c3958b72808724549dd893b197e24fc63f8933198601fc61b80fd18a20f7c9e08907008622cc45a889f04a22c646608c930fe2368c4198f3319762b7460d80bd019232948fd89308087243c48a80fd18a24eec49f8c7f1266330c213893b197e01fc61b83df278226240219389164a29045cc87f71975010e9e093bb122a1f543e98263067226444ca8cc10086324a19cc91501fa31449dd893f18fe24cc6618427127a32dc03f8c3707be241465c86b71b3245b459282171fce32ec8b98517051618fc29b8ca4851719cc99a8d0080874f04131823d122a03f462893bb127e31fc4998cc3084e24ec65f807f186e0f7c3f88ba9215e0ce49048cbb164a2cac05e9173144a26fc287828b1262132401f80430ce6046c0df8c1b020204f2487c91501fa31449dd893f18fe24cc6618427127632fc03f8c3707be4f0423284a1092a128c4c1897919262c649c387d30bce0a0c66090af121e41ba9c3c42727122c945958a41137e2e648379386a7133c04857938799761fd4660511198761fc466d4d6f884e3e5c489d261082501fe489891500fe32f2583c4a109460062105c6550256193203fd3bb04ba01fc3ff87d91c1e35bc9e98549010501fe48a93bb04ba09bc03f8b070782128c58c88b304152c1e9dd8b07122a24cc661825d21a23304483911108ca127c24a83b318fe324c7c6841f0ff232ec69e8b25163e290452c938727121042888d3bb160e245498b8c931266330c12e90d11982244c48187ff1c1e21e488888331a762c94593893f14822bc463f881d270e4e2203fc01b011212849cd902900fe041a583c0fd160d4f561a182a8a413241c4199208a7a7128c08283c0a6db22cc9b653d182060efa868c89f21a14f3e21884c2a79b1fe43ec53cb98c23a1c62352e387e24eb288ac25d07e21ff44fccf8d262d244618e88fc81fb244448a80fd198926360c181e8924b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1abc71b84cb0fee50ec3ee880328cd4b9664392e518610b4697a8491280e0b443ee9485008624a468087230032005458c94998cee2c5aa43c8bd0131521697a893d280e1ab43d394850fee2004a1dc8050a2e1f7475c85670ac650ea8e9d1d318c15216a1783eb0b7a0e3c71b86aea5eb1ab429b92f4a8ab31fc0558c50a5eb1ab43ee92f5008624ac4029102a5eb24f416894070956129c35687a728aa0fbc1c780d325e95156a0384ab064e129c3d387dd27ba4c341de543f99ee20cc67d5409a85631fc5268c14a80f022c590943ea7ef0d6420f8412a5eb14ac042528599661d4c661485d87b61d4a3d0cc9d17ca326a356c945126e1ab4a2a82d108ca24f4a43940710ba12bca42902f0dfe518c28b87dd2812159c29480851af241dc9ff896d166237345998fe512561e84992837525ea315a42ed4550a2e124442e86ff27ee1c8c94253f78fba4fdc232851729313f767ee8c4aa9331f749e99497283e010c5e094950ffe4bbc2ec485d90ba159ca2a943d16421794a1d485d88ca145c3ee885d292f40ac79c941f28a62ccc7f2923d125237cc3cc8d0290bb515428b87dd283e010ca4a949710ba50f2a4bcb210a22021c3ff9489172a1762a4acc89190a31fc6418c8b0e16494aa44c3c307d61764a40543da87a1aba973d2e718b1501ea2a893d280e12bc1959489063a521c4ce856311f9524e67a8c7718be330c6778c29111230347a68972a92331e41e48c60a87b38dc3285407a912521c49e945505a2119428b87dd092250f437f8723122e006400a8b1100862b0c5858779106a501aa1ec6ad290e50f4a44548f87d62e42a44c93d0d5a1f749fb9488a91b0f84a45c043125952263fd902b0fba507c4948bc1100e4bbc5ab8baca90f1ab4a2a893d0956129c19382d100861f7449583c3290e21743285487877a02d42948084a8ab022ca2a5485811a2c8435786ad011238dca358650a90733d44448ceea90332146938c8aa8ff116c180547d846e0c02a26c01500414a1648b8019002a2c2c5619253004134f60218f229a23091c69246ad928a1ab2683cd071a212e967ae8cde8d5b34f42b1855508ba0b44a3e81b30d5a159c2b48ba50bf21ab449e81b3095612bc71b87dd250a22dc3e787ff28fe0ef405c92cb289951fe02183c3288a0faca0f85d918fa255c6414ba5803200545d2853aa50b24f425584af0ff6201c942947f0bf223743b5942707d61e92a3fcfcb118250841de547d9a7a117416886af127a06ec25584af0dfe158c23285170fba505c00c801500fa3f2c43f8b17077a159c021944528ba509e49e87dd0ff6201ca13547b933223f2a2ed45d28f33c8c6625077a0ee3182a22c4d7288938de05b8e36a8cb0d7c30e87e6a8af1f749fa544d8172041c71b8144a88b13543ba523d99ce33d491e8cf8a64b37cc4a7500b926e24f48058cfd194642a48488d31262534f62aa832706561f6c49e831d0ac6145c3ee93251012159c2b48d3d09225144a2282091f820aa2a22c465289a24a4a1d8d009a7b0c9c19587db10123ce449b893d063a11943ee84a70086515ca3c86ff288a34f4a329090a8f3010c4d0876b20b5515e3ee83ed05520824a269456a64b1f74021932528f21244403917e82c732d46308c7902c6337aa3cc7dd100e4fcaa3bccb31e46330a848d09119f94c9649e9325094e1554193832b0fb651ce3ee9451063a0cac2b1944b20b54c962aa832706561f6c49b893d063a022422e82d108ca145c3ee849128ee0194033946f28f21abca3983ed264a5132a3cc15f1fa602dc6d78235072151de49b893d08ba14ec00e85670ac6201c47e89a328e651d6965876ca8e71f7449e893728be010c37f944512da2cc46e6892b07864eac9aa94711e4632ca9d5d3ab195551c6021932726aa3c8c657546f80ca019c22f42d1928a0b4269ecdf31a7a25b45998b311fca37343cc894f28db32642188c569a7b33a46308cfb194642446988d3ca8a3514463c892119e11c96021946085a30b44a2a8017064601f439287a7040d51ae33994698fba4f4aa33c04322fd51560dd81b328aa1aba392c9410e4a022419383230ace081c00d82d1164251a42b49467127a145ca355077808633a467d907718f151ae3ee865104121bfc79c808908ca010c39b946b12da2ccc7f28f470f3a32146708ce3197622e4494867f0cb630844eb80e106b2315aa35c043011211946748cc512521e7433f892b288a30ac1e1849103ca3ebaa34c6af1c6e1942a33c32b0aaa0982a31cdf328c6339aa32cce719ea494c67c47a19be61e844a78c85084e315a392c9450e49518e67a883119f151869d2892a9a8b010c6748ca319f6351463c545f8086510c674545d92da516e5998fe51e461a0aa2ccc3d19c2338c6378be51e9244caa2bd02b0fba510449488071a0226843b554419e7240aca20879d12522b4c6cf8d7d288625b49aa8f230cbe32bc45c8caca6ab30dc8c28c928e4b0b4439287a726aa51564a08b20a8a725b44b594111102504aa27cc4718c20f7c6238e3119e11c961688555003e145c29d845d287e01949aa801b02be1abc4a08725002e0cac232944ea8a3246448e8c70a89f005c13082090fba513679c94492881512e4ce88fca893010c37f879d12522b4c6cf896d288f4f7c65a5445926e2b4c4dd8d9f164e25b48058cfd2152) (ReplayFast.packedGroup 6 0x34c602194ae85a7010c3539417283e0b4c977905a96af323423e8c7691bb0cb423e88dc84d733a467b8cfd212234c47f6400f801e24f43ee826b0b9235d432594b9100e507c16991c718020e345e083eb21cd0b4e02182d284d7003c49e82d104d62674479c5670ac61daa135c7dd28ae09ac0218567100e507c5ab921b25de527246ec8dd19090cb61968c6e91bb420c644432d98e643a4838426ba8ae1f74021941f0ace201c299865104d60b4e5ab921a84d7371ca1180db0079003e168800f29721f7499585670aaa158c3fd88070eda1dac46e88f326ea14ec22e80670d5e4b2c2fc81a90036005413582d3065950f6357876d035250f2995c0430fba159c2b188070eda4cac9bad37527e54fa6642846d19314dd632880db25de4b2ca5b93e8a6571f7429d845d00ca1abc7e98fc10775003e28b87dd2016010c00785670ff6201ca138b572436518499586b126ea35d2995d2ef27e9003e40380430fba145c805856716ae486ca6285c91aea003c99554c7991a11b465054c580864fd4977932aa98722247d354c1991211b464e54bf9cca33baa5ec6e11ae952ee1a388fc82bf00540af54b98dae35d29bac64b26e9509e6228c7707a6509a9bac0431e72401c5928fe526ea340c86b53759dbe1e74620820926ea3982a5bc08b164152d69d28e64a967119c64c5007a84225447f69006a96352c4440887d19d552c6676888919e552be875892aa95b3f943ce892b295731bc1e48c56a9531b6ca2b51b9a37232eaa53ccc318be31dc6068c2885a3251416854a5836e3f2a168c94105a1528e7f88c7ea8ff0f4c7185473988e31848b48c2aa89f176464743238dba01a2168c3230d4e0b429edcab91e4624a4a2a94468d0732cc30e8cc286471a0c29583228dfb32bc37e8cb4a6133e5462e8fa118b53d0e1c8838b07de039a75cc3f907151bf65f28cac89af022ca394323864614dc34144cb9f423222253d1c727b50c8e34187a705a21f742b385690aaa158c3fb8805100224f402194a50086172419184a72946062c37e84d70996471c1c544d789aa135c3b944cba80e513a191c5c90996062c37e8069064650bc07480eb016a07947a1432393421dcc0d6930909560c9c191831d0602116c06982070109132e45b80430b92145c75c86dd00d251fc248849309952ae663e8cb50156313a354c6850cee306a265c6a9099617e455c92150156245aa3fc9a10ee606b40f384ab293e0c8c18e947e9d731bf475c818d0721529636d905aa573265495c54a3808652869ba892a8fcf0d7c3f3549f87de0e3a341c9410d0552765e090e6a937010c5618021176a350aa44c42708423132a24cfc11729509e6778e31188950866428dd5193150768e3838c92230cac4884683a83a0b442e485550d0624f437093650c961b5c23285170fba507c02185292842525ca4a87ff0bb2509c8e39449095e4b3c0db81b3099602ec3ed8225007d5126a44838ca84f12ac253808b036e06cc45e8efd01762e82a10c6830ac615a449e82d10b92010c3ee86d7283e507432587fb100e2d5ca24921b238e509c257808b118250841c654278b92509a90dc0432435509ea1391c725d5512602184ab036e06b456b932aa83b0b4434186d70ac61554323893d26ca1b8435885170ad20c9c19580890fba526c253944900861f74a0e8b83284213747d7932aa937010c18e8327065612444d188fd28925072a39c08d095d5166021941ca8931f6c79c541da8c624a4681879913762c9c4a6919fa33e337291ed4632479505e021932b978224a2341c9370d0548061a6947a8d070b446ba85630a2e1f7449e868303764804a0b8018a4031bfc23287dd2402339c67a8cfd27fe1de402187fb100e33bc6228fd5125609cca245201863a0cac04681bb0dfe1ac423287dd0e6e010c3aa88fd28c64ff44a6920128f11a0e28b82d108ba15542b18d750ace15a4a0e893d0d621f7402194770086007c23287dd2656518c4a69441164a2c7c3ff8fe51b3e4244341896d12d61c2c43c85f90fb6006413381ad092626843b9941119b23bdc66a532b803e007423287dd0ff6201ca2c88c1011612ac2578043288242a44948e2d1a020f0c9f0932aa8b3007c2fc8019035a06dc0218465288242a4a398493284251640a1883521d632bca42c753197d51ce85484a70d324b82a20cf39129a2c9458f8fe51b3e42443cc941b12d550762aa893d06560c9c3ed902b0fba51dc168832b0aaa0c9c3ed8f390a2e24f435884650fba5104a31894d164a2c7c7f28d9f21221e64a0e544185a217241958555064e1f6c18e83230a2e158c49e84650fba201c47e9441092251caa20c6b1201651044d182090dba01a41808f99164a2c7c7f28d9f1c5a1e846b483e328363b7c620523d9bee37344a6923ca8cb4b641c842d192820b42a28d1a9166551166788d2d19f550ee63783d518410b464a282d09a2314d40344ad1a8a22c4c5868b0b00422af45688d1116bf3d245f246ad96be09c2168c9370d5a14dc1685407a876501c628543b9ff202ac644942b18c6321c61887e71915501e62e8c4b1892316c6278c2d28ca31626b7c3591add4bd66478cfd18c250fc7cb42d185a21ab497a87dd100a519a97ac6ad25ea24f4168943b280e12bc04687a70ace158c29a91c70e6e51141c5543ba80e12bc0468b210f4e)) (q (ReplayFast.packedGroup 6 0x1dd4a4b847b280e0f0c87581e100d20e3c02194970dfe40c45998f4725ca42dc23d90eb280e4fd439180d320fe2b441618d0b040e107411e93c52851526e6498f23192150e664580ab18b90b8e41990af1f4221f446788cd02f216bc1715301a602317212fc93d12ae003c3d382d10fba159c2b18537100a14d412f942f09c1097e4d093f50ed61dd439184e1287206148ca949f024a0fbc06983bf007e097c02c5497996a328c62393df07c624b24abc00f1002255a8e1d1c3191d521e6468c830d8e31f29f7cc8708da326a4abc93d001e14dc4ab41b1837206c28e2c47318f506c60d886ae96cf471465a495792ae1f742b38563290e2d9c9f74957900a521c3d385670ac614d45b38043285e2ae4a2785d9189630c464183df12ad525676d8c8aa90f26843ee94ae9e373c6c7d394a3190551d606f8650a8bb037c0ff545b99061c2c63f545998c20f6c65151bba376327aa24c3ed071550f617b846096cf1c9c5b3405f9922328464b805f1925507e2089419833a05426ebcca9197231546eb8c1ea81324a4354c6a9194a19fc60c42c1882a104c18782c0a7ff10c463d528b9132262283fc09f1a664a2a0bfc17f20fd4f961ed948aa743159c2b1876c96ff06245bf5375a27a2fca91ecc971eca31b28bfccb90d8e3292870cf4b14b9420e093821a801f24dc0075077a812318a830c0b500794176021947928ba3ea423e8c851912494c6454fc19dee33627d4cc6f18e6494c63a400f9282003a753c6c719ad2e861e483e118252bbe6428d3f18dd260610f82a889db330c6598c5f1bae30a2130c98118d9057e10f8206825b0f0c27c40e599163e5462e4099907e3e5a007c00f05a2145c3ee809904c2057c317893d28c6145c3ee869517421cec2b387ff0ca23ce4021812d01ca1bfc9ff84ed296225a45998b31166a3f946e6923d1f721e644a78b7117ee3214672817908524faa276c04328c633a46478cfb19ee33c466290e718f20d7c43d93e50cb63ea2072c7ff00863ce429985630ad2159ca3185170fba50f4479876d0af62c844d081e309da13a427781e5011a01a43d2907701ca52c400d826d05520824a568aef1666206c4b5908319111e96115838a825b158c2b3829f0f4a02d44d0803d0eea23cc12a812d20b92e860af893d0a2e159c3ff86510fba525ca0f949508fa11b435587a518e22d5c3edcc6f096a31d23d2c29f1d4e02d49d046ab99364fa46508387896a327a0afc93d0ffe010c29d80650a2e1f74a2b815f0dfe4ff4a3c94b120c1057e3ff8043116e3ce42b3855508ba158ca3185170fba23cc3b685f90d5e51d44d081dd09da13a40af8fd3016e07945e8838d20e60e1c6738cc3196618741444387a0ee4f4c3548cab196212d465642618d6252e43ff8f3928b1026600782d1127a02642b185550ace20243ee8261070e52e46d987a50fb61aaca1e804326ea0f041dc80b5025241723d2c8090fba1e943938723290e010c13293748f4b158c2b3943d11e61db459089a103c613b404681e501ca006c05a83bb04cd0e1ea648261813214cc2b1856710120e1ca5c8db301c6036c03482610f9e1aaca1e8723117a0c940428225040d1aae2f88b2084c3158c2aa85671742098411286ab11e61db44d084ed09d20e2a1c3c0990aaa159c40487dd1f821a9c32892ef01b650643d287cf0bee0f041dc88bd007a0e1c8704fc1813215542b388090fba010c8bf864b26ca51243e7945b1f822e42a2dc225040e0bc41c8544980865124021949b0f4a0894a50517f8fba194497780e301b650643d287cf07823f4c08394b70d5d1e9677e8ba081331f7404c84e180864f6a04cc09910f211746ba85170fba13843d286ff27fa010ca3c9061a8b625a23d2c5630ace23cc357876d28ea2684276801b016e1e92270c80901321f3c29d8d7509c217dc83088bc89c3019422e87dd0d5e3f4c68083c121ad026629d80651aea155440487dd0fb61384a6494cb0e4e1c8c04c804304ca45faa65c45d0ac6159c3ee88f30d5e1db44d08fd309da010c0f283bb15721aa486b54c98a2e1f74a0f80430bb25252270c53b00ce20242aa87db264211746ba85630ace145c3ee945709c2098405b80d30d5e1bfc9fe86a927a509865d0826128ea1c9c391801689c30e3c1c8946f09c613843ba54c598f611cc631400f9282003aa57d3f50e4e23ca991c1dd2491486e1ef8e2ca17b109c20a4f1b9946324c78d8c96a123119c63b50739ff241ca5cacce91cca33c2275c3bb077200f412f8fca85a70fe40a1400f926e24f416885170fba003c37f82d329721c9c2b385690ac61fec40384eb065b2e540219375125634c41e18faf03ca42f4a138b331fca0cb49d54b959e72010c6748c8f198a33f484890a919e2311c63c835f15a6091c1e982890ccf35f46a486670f9113aea5c87270e46010c2758533172a267492481e300d2486c5c14b95808624ac1e19103172a4bbc08383ba89d752e43938723008614ec03384eb264652760f29248a647019ca37892b0786440c1dc9321071513ae991899d249213ac47e921b9e3a486a275c4eb068e51867e583baa64724ac1e191032646370aa0bcf4912e54dd649593750d1a43aa9bac92b21d64bbc880532b853e3f2c12c921b9f820ee2169c93d001e1f742b3880705a5420e23e8c72865b0cb476f83d31881) (ReplayFast.packedGroup 6 0x9cc32f9303198519966fb8dcd264d141e2ef86650a0e150a90dc4e1187a102402187dd24de38b41f183e7193230848becc0129b245be8e385cb05a13f764ce892d83ca3a3a31ac99712c5079e0d4817b03cd102649b80430fba45bc27087dd081218d44964f9f94f614827cec6d7258d18d602186350c5e3ce4021869511123e747cf8adf166222e449489690cbe30dc8be8c509f3f37dc6e68aed281e4c0c6cb8fed1e02359c2d982e702f22e2c5398a7b150a015403784de9f3b30f490d8c568813010c2048ce318b645f4620492d9882486c62d44098086102431acc3f18b245f46704409a8ce3ce40218889128a102456f8b311e2224ac5f2823d07863e72204cdf71b9a2bb49378835281e4c0c7f68f01103a53c47ee84090c6a48fa3d1c21726051386402894109c233dc678880119f6010c49b93ab19fa50fc34a8b050f461f746238f9f241a53646158bc107ce24b27cfc87b0efe33145b394f91b9a2bb45559391215d138640287a3128a200427087dd00863e7c90693d912513e7e49b8945100213843ee80430f4651dc021892915a24f644a289411f3e4f12a85cced1e2233caa84c87f0775541e9d3946f289154161f183e5181d540e6438889191139b60218e6caa0331f47d38c90a9ff322c69f8c74a9fb2bc459a54fb87c63272a7cc87b15be50d458082d304ee2e72a7bc6d10d9e270aa6cc68f1a413d4e1178f530f655106080803c9f3f4834a4b94e7110224ac7cf94e316662cd44198f471f72233c13b8f109f3f4834a4b944129b23e7ca7b53d98ce634046908bc09f3f120423f89290d2a1cec90694e31066175c390865f0cb24f642058f9e8e432fac5d58720a9ef3304a088f23241a32c2a7ac0dd072553ce3c087c48baf175c2ef8b031e8e22e2a76cc4f0792319a270c0430fba53b42ec920d09c153b6a1c8c871862312c1ef8d2ca9d74f8461552e581c64b92a5bc42706b21042a54c3df07ce3042a51c6d711e540fe232903e8f471e8c1685441a96235a29d5d3ab18c1429e8538ec0a8133d2c80c53f1914a23f29d5c7dd12560f7c4028c469cb339644b552e5a6ca19528b7cc4522de317a2c9c593010d416e3b584e90ed915ae3b8856b0edd3c161fc920886471b6419148dd8dae1932355cc4507ce30a2353cf051855118e4448fd884d70f8c71841b185f6118a007c93d0362003c37094a8801f0b440d886b11282251400787f70a52010c28b87dd0ff6518c135947729c625345928fe520e24eaa2b3cf2319550b469f881b129524fc4a5b81b10ac611742aa86a70d620b4428b87dd127a25044a280430ace202445b946328ee4f1413589290bf22534a2086a9164a11b44958fe50d560f0ca5188dc8acf4fc402187dd20b61f749f886a70086201c97285670ac64f84a0450b7a16e470aa5bc9450a56003aa51d15128e33ccca3052e580864b94a4d54258ece13da848d09119194ff641a8c98a7e32514294800ea7433dcc62d46a78d4e06c2995c5f711794b2e63686c718cd4666a518cd8a0bb40aca6c500ba01641c462d500ba0e246646204fa9868e13da0d8d4b70fba06c4a75801d0a224b2c9d04e83808624ba196c34f07e213c20d8c937128a52dc16887dd065a53ac2958941127a1bfc288801d0a2e1f743918727003214a49fe8e830ffe13840d8804327fa51e47d4892b07a62b42741c7dd0a2e250449e804310124cac82e41b184ca0f040d883b8865b52dca7694b7128a24f44a0852b0dfe007416885170fba1c8c39380430032159c2b485630a521fec40394f320163a0c495825f27e20cb41e18b3316620ee47f28dcd047a51c4a1254f38e4e1c8c4ce8347249223f40f28f1d020e0f0469854b3a966321212fc25f12d153c66278217186953be0798f20a9db1f74a75c0430a52416aa74c96d29ba3b6c9a754e799623c8c66054e59932395463754e3995e3c8c65f4d179a2e53861e783d31865537e2f485f711f9537664e8e5518e5536e61f888918815366a588968a9af352479054bb914e264ca5d54d598e611cc64e54d3807a00fc1e183c9077e2c4aa68c04322dd533e76d887d21150b1616282069acb20cc6b290aea69f4d3c63a54cd993611cc6384ea79d4e32c2a65caed1039532621890aea97319dc68e54b7928a003aa57c43d180152b664c88351939528e3638cae811f010c0474e83987a3a0c64c4f5d80863d720d8c3ef0361528664e91851881525e4949495995a50a633b8cbca80f010c93753ff805e32f20d8c1b1020d4fee25a8c84a017250480553db9936119c63850e7821632b2753ccf90d8e336a085cea719dd003e0078801021542b68568dd48f4f375472b8fa6821724f4085800f0b921e9c3ee8537100a010c9ed92e52936471ca1790e71d721aa29e2cc7d1e4631fa972c92b07c62b42852c9512912312c7608c7aa0ff52249ff8c4a9a17040c7e54ad1986e3c8c61a410b926e003c400810a92af32841f18c4482530ee409483c091e71a34977425f92da530444493ee8217255c4a0893d001e097c08542d39066233a161d0a5292a3222085c7f7100a14dc479853500861e9c1619407238e0b4c75c810a85a714dc3fb88050fba4fec02188f3280e15a42b38ad103ca0b4a568c7dd0d52439a479ccfb19e2311c9538c7885871fdc29b88050a6a158c2b380430f4e1f744d093f511e6))) (q (q (ReplayFast.packedGroup 6 0x51de0219476a46f19cc91b86a8a9d732cc6618ed718bd539e45384971311538e3638caca92f0f7c5cc412d927a04b2a44ccb30cee330aa3cc01700322b0a3e4c04329c50e963e483a513a94fae8cc8cf4a7ab022c04688a5094a26229a1d007290e500c8cc8835262632449a18c96a60b078c3b852e587fa13e2849d489129d37b60a88ded0679417e03192e49e472b8c7dc888326520c1c4674f1f996a010ca3c4d53832a073a50ecf1f17c924ae62a8687182124a662583e1182918c6895915685530bec17b82a88bbf326c1ed8c58825b24dc09644e18d220fec06e81e120d50b4602192111a8504b6168863105a233f40968cfb09c233a4678880904de010c3ee8695125224ac2ef8c61079233147918adf107e1ddc5e58b851aa62c947f283a104220db44eb865b0c52189c70987c51352220c50e4f2398c233ec6748cfd107e1a546e68d539f2e2c122efc04305a21f7449485df158330ac33f8cc48bbf010c16887dd1252528ca2342d189c2010c3ee82d129d60b4409680432125159e66e868718510b8e25a8cda85a304b427080430fba1a5439d82d116e22fdc6728ce119ce220465d856705c636322b3c2d109c2010c6a987dd0ace315c2ef8ac085c72cc459a8dcd1f723c8c171894119c5177e34881e50dfe32ec3ee8f2319561b5c2ef456785a213840218cbb0fba159c82f8c208acf1f74a51856695834c1461042d18e76354c09680430fba1a541688bfb16ea33b4677883f158232f49ea8c591e4654546c68b31166a37347dc894d129e28e40bc93eaa7ab0b440218cbd0fba24a4a4b867f0dae2e946114ac18fba1bfc65e8929292e19cc33f86d72a2e308a168c12d00861f743bb94e719f22204560947705a23632560c12d29ce354c02187dd0dfe2b0436b868b125224ac9ea8c5f07c230a4a8bc1e50bbf1db42b185dea7ab528c614867f0ad52b06a7380430fba51da129c25327a91b5602a8ac10da9539e3bb812d09c2010ca7395172a2a25a4168cb331fca0b442ef5517896a1ddc3ee8929125654542b5865f0cb219fc3e28c2715be528c6e68aab18ba0dac4a09324aa2b2504a5854e7825a12d402187dd29cd54461e48ef29aa704b427080430fba354c84994eb9a0624a2849c7dd2126335c494867b1979424ea75909319b953ae25a8cdb21271f74494867b0ad5354e09689a109c2010c3ee90932a2a53ac3ee95111932354c62b55118fba5442a8ac68b0dae528c6d9864d01c6158c8ca5511aa22328462f951387b63992a88c4b5193e354c62e54eb98b2354c64d53dd87b63042849c12d09c2010c8498ced19c232b4a148d42a4df060c0c2838ca127138402187dd24de04b402187dd12521a9c33b856a8d4f32c425a8cb28ad7330425a8cc284e715ec2e7412d900e09cc2b58043188e4f7435387dd0e461c9c4ce8619198a245c1a3812d29d61a2c36b877503ca424aa75d447125d04b61f383d3185631e40f284910259424e8498c2aa7bb1384139945e8ad724dc2b54f9d9332258c27d81df16f515ae2b586a6974b1a3c97746a784e618c602187dd242224a22b5c56b2a2226747ce456b84e6010c3ee8cb5174a18c41399511100e26742b58cb48c6309cc65a8945191e33f42708ce919e21ddc02187dd0d4e318421383590c62201c62346a784e632d402187dd0d4e2e924c2d187130a2692353c8072a220c8c1a686d9238e26741398cb500861f74623861929d64f740f286a6a7bb4f7427d456b80861f74623856b0c32079435394eb8ce61a14a754f039e061daaa88c4e104e633a40218807288546b60dd91acaa1f0d644ea4631842e0f7c1bc8a43147a26ec4ea8631125d4e363ad81e52719543633986a903ca47e2a7cc61d18cd53c6433845112c53d5e00c8f56a9b34e0c24584f6a87f006c073540f8ce619329ecc41f07b613029e2cc7f06b231429d5cc8306b231529c8c09701261d429bacc4b1daa3132139c80704e54c9e22287a4a4372124214894ea3ef26746dc51a787fa079427d5185990e375464d517d830a1dc28b7c8910a821f12139c94104e53dce0498095098d3d5600a91f69e1b18542e74edf8ea632ea722c9cf0e9e365e54786049b0b010c8c248dda6ea2f9c3408bf288672124219894e848b09144499328904716dc3cc46658db2173a31ccdcd1bee211c9b385b31299102621c8e4484e7138402187dd081209cc67194e318821f74a50892b07860f9c61294d922de499a2efc68b11b90b463ee85171eaa0b42173c2ef1b0909ce20484e1008609cc61f8ce10fba46144958c9b07ce308c8be949684e7102427080430fba1a54444921b04e62d345e985df12d22ccc7a388b905ce24dc62242e792d22cc45768dcd16663f947b993031dbe3c046b385b305ce05e42ed8f0d09bd177e49b8c45125224ac1e1866515be22e432f8c3684e724ac49b83c31e7209cc2ef8c070cca2b7c45c89290cbe2faa139c3e7111225a47ea8b3304e63f94981879d1852145ca6c94768bbf0f4c1f188891e721a5431c8adf166222e44948be5264e2b4c4dd8aeb0bbd18e61f386951bee37346cb89290c7230a4a3b94a3282918e676f8be91fda3c042d9873d0c7205e48ff45df8bbe197c411830f1ac2469c28285430b0a2a1c53f48238bbe00e40d2807b13a6299454084870a0e150c4e685050816208a993cf111172) (ReplayFast.packedGroup 6 0x3bcaaf2cea9002d3dde7bb8968abc717cc2fb87d2abc33304a188668abbf0c7c18d87d4abbb0c8419287d4abb733146308c79181a30aaae5d5cb196155ee65a957b198957663e888faabaf571c03e8d630fa9575619588bcaba721f4418877929fb206ca7e896aaba3395c85755cf98ae0d5c63755cd8fb21f4c19488bcab9721f465755c9995632ec674940521e9571e3ec8f1d0fa557162f885ed0fa5570ead88c28ab831dfc40e55bf8a6a15ba88fc357223d56f6306876c8b27164c2958086ab77427c43755b992da395c4a753fda1d2535423993fcab6f0bf411c54d9990a321c6478c8b096a32321a0c34129b156d60c184faab6756b43d585c100d153e6a7c8c688ad715ac65e55b19846309c25a8c20870f0e1c64d55afa96225aaad6c7b105fa1eaa5d8cc790fb631c2072cbb101c945ae62c8c6118be45ac62b55ab81920dfaa9ad535195956a65bc8bbf17fe353aad3cb71176e2fdc6a755a58b9a21caad1c3452b4309641584f4d9e9a40c24dbc41d136d567e48088f7063e0d42acec83518b54fae4a8894f27d620d4a01559b868a0ac2acbd5972b3353344b65597a1025372acac5770aea170c30d51c5875245748e25593831603aa5afcb5f11715546aa88c5c9de70f14779449b8936127402c83bcab2300f401f83bca2bf457c4a8531fa63e4202727c61d1c9d1a9e3538cacab1f2184820558d80ca018c439558b80c608c45975589a5b24b6c1c6823101ba01a2007c7b3001e1eb2ac3c35b225911be2378335098d53ce48f853f29e5028e1ab83c50146554a0e3c1c70e95070e0e1874eaaa70d5c23983c52aa515ae2b58cba8fb71f6c63b46a78d4e32d21c3c387193144861af91209ce31b1c6d28dcd1ce23e2aac2c22f2ac2560e15982af063609b2ac0cb331ca200ba7cccda51b9a2aac7cc8d5a839719d4363861d1baa2c945948fe71ca2275c5678ddb1f163bfc92084ff06ce0d940e4874b134a072c4ee80ccaaff08bc986557d933a0d1c426889d11f1028e0518d409d7f328c75f8c2aaaf73b5c615557998563cac63c55778b8e186aaaec349045a3cda553c6910c322a9aa74c9c3138e269450b80c306f60dfc1eb821c9133264444c94938c3223da711c6151c454b2606586408fc7187c96440238fc6008a968d11d25a140ae4b2902a8e87010c3a1429f93f60a7a5cec3e31739476e48f91daa68f1cecabb5225889a4d1a122c919048937260218dc89b9f111c6e7513da27a4892964c0252591008e8d580229dbb46ac76e53a9a752524a2f0c67b0bc11e5e0218796a8a72594a74502ba056514a78dc9651e35028e01b80a28057248c0154e178fde385a6e5c0391b9540ee8d5903aaa1b2464aae429f87f60a7a82ec96520b9375e33c8dd69537246c54d528980864a22212c9650849476e2a091daa71b1d7c9c64883aa1a34023efc7df110513ae1f584ea9e471f7c7914ad180862b429aac04326a9510e0219442a89f010ca275577808603027eac9191fa92a8e3f08aa2a02319d48084ec586d23b12ab5c91b2ad545be48d916e848b1f8c1224ff38d663fca8f2c99d23c94da63fd936895bb0d6456e4d438086350a72ec0431cb93cfe0218f3e9da3010c768551180865442840c919210148064339200a17b0d6485e4da38086368a9cbc72b272d410e0219042a7830fc49e053538b9a4d4a8aec91d22b939860218e60a1ab010c86a50fd808643f279ec0431e79349e0218d26a16f101c85b555b8962556aa78c99929e1539e4c994e6a2a312448a84d0786d2341a55bc3eb1d19137e2d384de8a23144455b405785fe015aabac3590d8e49d47ca4f3787fa3cda364c0cb0d922f72ab9c093012a1322ab8c8550f5955be386956d83861d2aab5c70b210155a605282c0aacf49d48525525994a324460c952518cd5596ab0822f05660abc1a1826caac708bca244f0b8c523c2aab0c22925ad270629e89c0aabf17243d5555d911248fc598896aaab755541e68c10aab30bd44804b09944e2c22a92c35f079a5492aabc53d0bf615baaaac3c5078e305a171ccdd19aa335c1718cde8d4f1a9c655555393ae0b928d4d1a905c905f643c8ff0816f02dc0be80e69ab724346ad838caaa3315c4188c5aa4b3496431f554f9fca35eaaa6cb1f12a950e6a1c8cfa864f0c9c136554b99f2220467e54eba9d630a2aa4c5cd10ed2bbe5778ce8a89b005ca265547a0c22e42aa2c2f505ee0e42822d0451299550e9fd8c8ea8f30054a3c554186be3192a9fc209017a0e3a9fdd3fb191542866728ce319aa500c65d90a11b75497e1ee925eaa7b28144ed553b840200fa90ed21d186d13ae43f84eaaa734b9c6305537a83633a2a9accaf111232d2a99c2f505f613da7f7c0f307a20eaa751c6c71fdd244e1af84212626119c4894883866a220c75145218a42180446a553198b63b9c64e552f845e3b8aa96c043190a350c645552b993a0f3c639552999221d4c649552787ca3042a92c46724f1208e2d98822aa4731f4a90c75318fd547e1159448aa3b17d42f88515010d546e045808911754c260f0876c9f7f33747df8cc2905720ac1034f5387ee3d4a84dc77f2135132e98484cb01c93e1e7c39328a937010ca4d429fa8c2040c14f5519835a06dc0a15517a84225344a88fd7107e108464f541d87ee5072130cbad07920982a8ac34909e1)) (q (ReplayFast.packedGroup 6 0x201c30a972f0ae55ce6117868f02561a441fe804502023a34b9e88070c2a5cbcb9c573d9a0a5ceeb968d3d0d4d5ce6110822f0ae6172cb37834f11f60ac4194826cae6f3ef43598cd0ae6b5ccc15884f1076e09b2b99c08d01120d0c158807d09e15cc61fe804520d615dc2ba81df0b8624168e3890500d15cbe1fe80452e5e0ac479b820111063ccc08082591f96151cb95488384da02340448882ae5f0d3c1fe8e8d2c1a3414b968d3d0d4e30042728f9aae5b15ac662572b807a5ca608691f1844209541574f999a7a330273dd0ab2c292c362e589012cdd220e2a7801d0219208e1fe8045071e5074117822119d25ca441187ff1fda2c34b93888304b639ea441c9170c0e5caa411c3fd071e08bc674972900863a3467e822104120e3420e941d008a33c43bb91f1069e201c30a82b1047a220c5868527250215e429e86730d221a3c7098b6719be32d456f88231f31220e1fe8807008a0d3c15886152e5a09b419488ff11f613a402b8f9b11064f4ab96c0d30202371c267908ea3e333f467d883f23e20e82b95c54b0aee1a4434793f4ae531f743f087eb19e233ec0228be123f6587c7828fed161a034cb93891711420272b93c0ff03b2423a7f6c54925012fb681b825d1f19208e35886c7137232d21b8cdf7260608445f68dcd0ef23fb4780882306e210e45559725938e460c8ff57238bd617dc3b95721abbe23eab8fc7ab0ac2240282cc61f19a5350621884731d820b945958a411e9626fc1bc90591a815c767a582e4ae37265c96343a98fe23d720cbc3d51a4d06560cb819507515c66339807eae2f3474678571599e2484468e5713997a5c463a98cacae1f5bf4658570d8ff25832b85cc930cee3242b84d44729155c1e63c8ca3288e3d92715c779106238ac76d570585f20bfc27b570384621eb2a26c01928993d567e580591ea95c068fa8bd6adff054416056fd8ea633028d7c19302d246bab43ccb12d0e3302b7dc83b107a271ab7cc753271d2c2e00c8015002e2c2ab7bcc3307ce305ab7acd051a795bce68e8c70ade332bc33b8cbeaddf19dc78956ed8d0a4f4ab75c2290f595ba61f18e5cadcf397c1d356e58d52350ab71cd3d2d852b666568ad919795b86301833b14762a52b6fccb1193e3cf461356dd993e217462e538ba716324ab6dc7eb1a795b663bc8c98a5cb076497256d7857a1042b54cc91192e327463d8c990ef25aa2b6aca050cd95b4e43188faada332c46a18caaad9f1fd43e95531aa623222b66c25721a15b2e0a881f3082953de88e94f725a14a2e4c9928aad93081413356c79e6e080413656c59a863352b61cc6907923142b60cc7507923172b5fcc6d1dc23152ac8c15108292c1e2518b07002a5642b5eccd71e263352b5dd60d18695ae67898c98ad6f21746565695845e0fec1c54ad9ad2a326a41bd11915b220dab5ac25d06715aceb1993d2ac43040cb1052ad807200d49568baaad6307c42085687ad0e31d2b57cd3d175552cea598c6ead5b32c465587eb27e95aae9e9964ba40a592c67252058fe24812b54cca118ca0d7c64989231d455a9e6568c9118ce32ac3f08d32ad4b31f43408c82ad471fa49e956a199225a7e6998c66ad3b34746605585808a5612b4dcd011a395a661af878ead2f0f3c64c561dac3a1f8464c8f6518dd4a8e597822d00d11c3638692a29a2b0f3c68a5695ad0e31c207ecfb101f95a4e64c8d43193d5a463ee8d3c9ee31de47b8568f98ea350c637568d879e3cd2b45cd012cf93d5690a8daf1ea95a261ef8752ad0f0f3c3a9568587921d4ab41c03513dd5a0666b8d1d19b54ce699c8c8aacff3064a468c4eacfb32447b28c66acf74c4c63e567989e613e49c191c705fe061423056778fe24f4ab3acf13197559ce6568f13195559c6a058c36acdf3404b0a566d8ef2543aa3ec7ff28f959ae680948aacd30d3447c46678512199c569566796a613da56bc04515ad599630788faacc73c4c62b566184ba4db2b2fcbad29155976789948d184135363478d4cacb7096c02282acacb34dc423d565784ca3a02b2ac86f1f6d594e1fa80452b4559469b893f2ac9f341423d564d808a4912b25c7ef18854d5e02b9356ac93339c70a8ceea9df330c6148c5f18ee0f84a775395900a4e5296fcba125be3042b23c7f72b5959161fe89c4ac8708a43d9564199f231742138c8aac17582c643563f879231c26b9cb8b1ae6137ab1ed0eb291558ee28990c08b6716cc2d68748ac73522c6938d02ac6f33d43bc8ce6ac6b152428a563398ba1fac62b5631808e15cab17cc5b18ba42bc62f562d8ce6522ab15c7ff055558a618c82ccac4f33bcb12cd1d19f1588e7858aaaa833506420a562187de0eea928c68d24a1587e1a5822b0565587664d961b9eca31c2b0cc5fb1e4d585e11387acac2b34149e9561381c20e4ab08c34b05660bf447d560f99de3c4c673560d87f64d42b05cc59084e33bab04d1012915581e1e1948aac0b571459087ab2b1a56cab01d3a529155806881948aabff33e43f58ce686030d242788291060157f667c8d4319cd57ee6a180209aa307646a855f984b60ce2afbd40b188557d62a4856ea8fb096c3eb42d585aa51f2af9cfe5074157c60c386508fdb1fb475e55ef875237bc9e75293915a4a4aaf6cf8d206d35c66b88b90abd7171430d55e9916615343e955e79e96) (q (ReplayFast.packedGroup 6 0x1454069811e89df113ca00812b0d1e1a441fe834f100e24dc5bd8f9d24e6171437b4253825619cca34825289d357ec561425387fa094c05e80452e8204ac33984e90e6d117629380190a8e1172274c3fd04a602f41c68253017a13bc14780b907fa423ca008905008a5d040958673099e13a46e38733065239ea277c0b907fa423c1c984e51e6d094e095868f0d2219cc05c83fd008a094c29e855d0aae13bcba09615069e2c3470e89931ffe1cca586cb0d2cea32f2586c043161a59ca7a1cf1319592c369e996bd0c3a2c345528da50c82439c36387e119cd2c36ae490f51e261c2c67844ef8256094c2a9855d0ce60ff402280d3026613bc68d8b0d04420e2402085470032220c39bc7370561220e147888304d92c3633987371e6d094e12982a5900a5832129c12b161a04cc06994011e86094c04686910ce602e41fe8045054a1cdc15887331e6e080470e8389052a267c7874b0da8023d0c129808d02561a3c348867301720ff40229741120a423c15287370c0e1ccc2b98dc709ba2c32a00c0b907fa03740ef908e9e870ff47a1936d900a4d427a1c0b9008a0ff40ec813b011204ac33982a50e6e3cdc39983891107124c6a84737869e5852399c3fd008a5b1c1584253825619cc1fe804504a6034c00a9741120a0d0c15282b11e3a585430a88fb0b9615ca277c0b9008a0ff409d83432e660e2479b4253825619cc1298805054b201cb0a4253808a0ff4129812b0d1e19cc05c82952c2a08bcab28f3717a23d0c2669460852b0ff4022961f00d20ff4022834f0c2a3ca42b98527007d04ae05c83fd008a0504748812b01c20a5415284ef054a0a5405c964503b201141fe814101c21ffcb8696d100323e3a277c4ef248a15d4aca85c32c3e01a2277c805100e59ba152c0b9008a0ff40a080e11d22515c05c9645008a0ff40a080d31d2204ac070829503b2094c020854900322f4492295832aca08ac03486152cdd0a5614a812b008a1ffc2a585770c0e01a414fc22b06923cda14ac0b9008a0ff40a080d301c23a44a2b82952c1a59ba14ac3fd008a0d3c30782b11e6e15dc1008547007d094e1108253002d04be399893d0e6d04ae1fe80dd024b077c83540b987fa220c081936d01ba0494ad080b90c1a184c7e58491025502e602283fd017213bc441810128024db406e8125052a568440388050fba04bcb9d92b9092a1ca414f4295889e179c7a1906104560a9403484f10a4e21fc2a38294ab435004a2b84eea83b151c2b8536da80213bc3ee80b907fa4db4835540181725002441c0b9110650060708653174a1724a0e488389de1f7405c83fd008a220c7d7936d83ca4fd2441c4ef100a201c3ee812f01720ff402281b703b206e483580dd0256019c441855926da515c6fa92b92e754db60dc876d28ad220e0db812b0fba220c83085270ae2184c9fa4883836e04ac0dc88050fba007c44193f4a5233e44b9b86409f23187c30e8cb692fb5b1466d48838c2615c46ba876c8bcf0884227940089df04bc05c83fd008a13bc045810303b255947cd85e7003e3e422f3c4ef01720ff40ec906b008a04bc06e808b248a040cac1822b00d206dc1c486131c723e6cab2966e89df04bc05c83fd008a25f483597312e82077c4418fcb21f2151c2fa85e72e5615e400d81011d1a560c136822b056201a41a784ef09b214cc4c4973c910702e4b98812f07fa01141a18f370562088412c888292fb04bc05c83fd008a034c06e81252e5241844be85750a8e3f2c08690ef868656824bed0610a4e471c03483492e6904be05c83fd008a1ffcb68812f1f96152cb98857701a617ac707810c825f1ffc1fe804523f602e407f81b703b2020c835854901ba15dc2ba85c30257471ca8a806881730ff4022972f0ffe47ec05c808b25224db48e340b9808a0ff4b9787ff2da225f4095812f0d1e1a447e5854b0172471cb9c90ef07255ce68e387ff2da23f2c2a584a71d5e043400e8e8d0a7613ec2b9860f133d02e6b9787ff008a02e42cf56d184b60d0c158536d81fe3fb4041529182565cbc3ff83fd008a47ec09783932e663f2c07f81b7010613c42a490ef851e1f622cfc54b08bb181c2b940b982565cbc253897d0ffe0ff402291fb025e1a3c34885270b96172401e9727020202e4746838d08ba010c3ff8673083a10f494882b104b612bc27c899f0b3e43ba948c0ed069e0d0cb688fcb2bc61aba253d291094d25f6b9787ff0d1e04ac348867301da0ff449e804312fa0e4c79b841d089e471c1a796d1252314d46d3497dae5e1ffc02183fd008a47ec34786910ce608bc4be841d089e471c9b68343051e4a429b6c93d0ffe03b4158825b26da12640dc82b72da357f4b9c8b251ca25b446a18ccf19b60d5466056d1999233541aa8cbaa6db24f47e593c70a96181c2b985170b9623ecafe8fbd2e725b445928fe7270d25f6b9787ff07fa01148fd812f2e664a4414784fb09e225f424c809ca5234db47e580ff2522020ab97d72f008a0ff40959741025e19cca349615069e264c74a8f291c7a126403e57399f7a2542b97c04507fa04acba0868f2e5e5ce41c9844f2e795d06a9788052ac95ce61fe812b0d1e5cbc1178e8d2e795cbe09783fd008a0d3c4038f291e6e0804b9a91c7044208bc347812b2e7200f4ba085272e5e5cf2ba0c12b2e7f0ff4746572f808a) (ReplayFast.packedGroup 6 0xf141ab84ee8077037c0f0813c8033184c8254015802a010423d40178dd6194200ac673002e006400a803b1f960f0c324809f07b60f9490a8af902822c6407094988c93005c00c80150c922af43398019002e005401d8fcb16322ed433f8e9115f119261e18673002e006400a803b1f960f9c57c814303ca2ed2020c673002e006400a804100761f7458b86490fc21f945894b17802a005c00c80410ce61f7458c803b298a19dc2ba8021162e1fac29b947896275134a3c85750aee14dc30c8b170d023d5a275d48b02ca3d5404f4165a7a61f741e18019002e005401d805902ca192468e87e9289a36d455e41658fba0f0c00c8017002a00ec7e5805909d62af49c482af0042059490a83c9275a2c4a275c019002e005487e83d3242a13ac58954c5802e006400a804100762ed430c87fb0aed3d5600c8017002a522c7b283e307b63d54589546b8fee1f5aa30c68b0dd63432a2bc6270f0a2aaa6aac73b198630a433e8d549af306e46bc8106a803063437d45c38b8617243b850858dd2421207fc0d501fe04f29b5c7dd19361f84ac28c98a69332d43638cfc8fc71f8c4b45341a69243da2dad3410fb115762fa857686e70fdc99342eb97de24f460541759b9a369430f927f129a18fc17581750b6a270c4d9805513c629ec57a9401019a0dcc9b5855d1555500600480a70f1e148a9b5cda50c7e16d4311855713494cfe385870118f224f463552f59cf624f46f3527d80c61be2901c2bb0821470e9b78fca9aab30a46508d5518ed43968728cfca35332e466186b7196d35c65c880b51ae1425e9658c769aab33f4a0a8e5516663d2c72890971aa943a6287927ca1cf1de464e50a99e965b9a850ccb90c3a32a282bc70b1c1a362c87a4b6796ce24f468d4f91a9aa11ccb6c4d1b9a363e446525033a38642dca624fbd990a32347808c889d3f43a463b4e7ba15233f26f3ccc919a220d46664bc9979232da6b1cc6b08e6325268dcf9120ad2c3665086bd19212b0e85b907493df577c74f497d888e106a4b8c10303a6037409d491784b23c1a441ce5508e6579c5994823a06653144b54737a69e327c62e8ef318e91ae63d280688bcf08c4034459b90be3eda0e3c6b9038d15867de8cd119ba1acc659455da4f61e1442545578e7e0d6c42585138f0e2aaa277c43123510a56a9f864282c7144cae2859a826706e4097412b936a2a0c30e91b70cd227bc004854481fb5574688403f808a0ff4b6880fd0ce61a3c348803e81fb15dca8c85491bcd00fe099804507fa5b4405c812b058601640ec803f06923cdc17d84fa807f02e409582391e6e133402283fd2da20b0c02c848d036e076409d80bd036606ec24c813304ba010c232811f02c600fc0c585490fa603f42b995cd10f21abc28b90fb126a25f426e8da52522313c02184dd1b4a522c1e494ed29f2190a0b1c0bd036606ec232806901d2007427787d30a7a010c0b182952822350ca024295852a2ccc4b642959ca20a52277c04310f21f4407e85730b9635d44b186af12fa43ec26e8da5252254b46278ca71966480c65a42c385620abc1a48238825704ac24c95d682575574274804507fa5b44095936b091a0b0a095d55d09d2011408f83fd2da2575427785730a2e0b0c49a848d04962c447ab8b19289a245c3638f8b0e163b1a01fc059025600fa277c4e907fa01143e88d63056212341a482c289d3383c98884931ac50b0e02284a7023e0ff4b6880b9095e07640db81bb036604ec05e808301a201a414f85350ae614f416144dd966225c427442c38a6a010c7e295b31efa173435790fb09ba2cc416184e9a922522a26ed0fb008636946e692f52d7e0b0c9488b33194a329c7288da28267047c02283fd2da202e426d84dd1d5e0ac479b80592a3206dc24684990ce61a44347813b133e04cc11c829f025654ec253c549060314ac2b9429f80d237448204133817a41cc1048063045a03a499f85730a7a24dc87d829f02665aca14fd02f154a0a56af092d32b9104ce51f837d29560f246a18c74823f01141fe96d101720d3c9c48f3700b2076408f806305fa0bbc17d822d060213eca8c81b70d1e04ec074933f02661f442ab9610826715cc47190de823f011405c834f07fa4e2479b8257023e076475796d100d208e4095953b0a9214ac2b9813325ca13ec0db8189027504ce471891482570ff40689726823f01940338615047214d443795d90ae502e61fe80450172500409987ff2da247ec14f8069023e0d3c9c48f37025601640ec813b01a60a542a4953a825718542cf88a10b9623ea08fc133008a0ff43ff96d109d2034cb93809d09de10f420e804502661ffc1fe96d109d2034cb938015094e04ac348811f0d1e02e4863867310f222cc45588232bfa4c948508b1f1a86367ca7f44ef87fa13a4069838c89d3500414f806902660ff402287ff23f604ac33984ef0a6a149c27444ef82660ff402287ff23f604ac3398da709d2500414f8069008a04cc3ff8fec823f500414f806902660ff402287ff23f604ac277855d2e7e034c08f85490a4e15ca14fc1330ffe0a7a099c12b28d6094c277940102561a3c3488133069201a4b9f80d30bce047c2938d1b2cdd04ce12983fd1d1a500479b822b00d208841fe80450562094c227812b01a604cca9d9733110611722aec44f0d2215842ab8fb1071a))))) (q (q (q (ReplayFast.packedGroup 6 0x3324414cd43199d021604385cb0b9a43846d383f7010a095c110820722ea21b4414864d0ffe0abc2af87d6a2eb1ff41a782aaa1c3036c32a4ac3ac6a020a2ddc87f0b4902162dd8083810602122ddc0870b961704b1a408787ee43b48e386b8810b021c04284ea83af075ca9d8c7921c216ec56150e183ae54ec6f7cc7919460f3c561d211291516ee1ea9491017230aa14cc89700ce214447d85bb1bdd075e3fe889703ae0a6456188510c2e23ea561c1d7008654ec63c899d1946265c67e83cf0ffa48e411e90e1105e2b0c4a18c8e95872b0c8ba9312a1c3265c4ce8941247208f444b87d319fa328c63c8599128620b46479033056a0d7c2108ac321c21042a3ac6730cee19fc65a8c2b267651d2a49cf9318550a664ce8298a0a73e4c6624def9286560c4164299912e1ff43ea832f2a7631e465183cf008608f46f741d7aa7631e43fe889720a60d3c1a5834519460f3c14c806903ae13ac3088cc51f26524c0f08c2a83af225c3fe81d70fa9524ea4587530ce632d499d87748533214430b88f683af54ec829834f06961ff414b829918f2328c7b28897292619cc6d888f103ae1dcc3ba81b92676062c09d86a89bdf328c63c8935128633f464790f71bde2b0a829c7fd112e414aacbcd91196956569c1848d09ed560e5339238aa7f0794a9f55659b223312a9fc6912c8954ee12e87fd247154b645188a109d5538633f948ca87b0f6c693510999863e4c61450e793362d3c27a50a98a96437a0bfc4f509f205fca1e4f9199561fac6584f4d85da0d4a58acc7f06be31a2526c64d0ca214cc3ddc0e300d11be63458d0c81ff03fc64f86f91a4e34b43dd40ff81fe324a406d23f16611c26343948a81ff1be463280430e12325449e8945194631ec1af80ff2916197432c8f4d238903fe6328709192a251463d835f127a40cc4a08c9d194603fc37c80432a1a2034555470981fe1be463280430c4a1c24651893f127631ec64e835f155648fc406c7790f77326c64c870da91619cc03f970a8e13189407f8a8d18ca010c5f18ba316ba1c543848407128624e464e8ca10f762ccc5a59009161e565ca7f888d13a629345558f912a5a203440a8c9717521c32526c36106c626b42c191088f771be463280431ca229343a9847b2916305c64887dd0ce619ec64b9335193239843bc8c3315564d7c1ab8c4c8e131c544b286250df231940218c7b206244845998f4b0e122b0c3a9847b0f7632443ee8c9b21522ea444b90e7193103fe37c875319222cc4021847b29161f74339867f0cf6305c64b9335193239843f08c3319362f8455380450a92152c27581db01fe2c54b66825719461f5443c8823161e251464a536b8d22011457c4e5390be3c52133c20104cd1be637c8d09274a394c63294e1134e08ac93d4e53a6d63284729949aa6d724dc37c513381c23d5634680168df332547aa8ca318ca538468493a50df2328449c9033127231ec1af8935193a44cc54d8c928df3394c9e98c65274a3424a708949078619cc37c970aa66f187c7f546f9a6be1be49334e539eaa328c63294e11a124e941e180430fba4dac493960d19321fac64f8c931ca64cdc1af8397073631ec4a28c9526e72d2c6c58bd49ca7328c4848779193a25044a19193192a40cc29e87151ca62d2a99bcc9307860114b0f8ca318ca4cdc4a28c950c4a2a6c4ed839f140a2f5299bcc9317c2583464c89491946319463d9033153632544a08c9d106a49ec64896a90c3a1a445538619064644842a586ff09d6076c3b6527ba6ca2e927aacc6529c234249d283c3008624f4499893f127632546508c7b193a0d7c8998f550fba4dacb068c99106a1fac64f889f2d9a324c3e986250a923fac58a86b126e62c327aad3a51a123194a70893b193a44cc49f8c7b06be24cc65083c31ea944ce3bf877919365c3464c46f981c24bbc32985c9031a1be27aac93b193a24f464a8043192618944ea8ad3152e3d541c789a7017a3244b8591ea9eab082411793031931293e8998a4f1ea9454e651893d1929240e25084a32cc213aa386cca119222c3430f926325f91c2664b870919323944484890319261c2c33d93d3291619a433587dd078614f43dc80ed19361f4c3ec8879065225a43868c33220653843f883e718ca327c60b88a12b16563c1dd84eb00d206b406e813f071a1a3c7fa8c91266e3282386cc97192619ec9e98e5112121c2c48186690f72326c3ee853d0e1232643ec948b04ba580cb068d088e133944484890317462d743bb87790ef61df464d8c9d19261c2c33d93d3291619a433587dd0fd61fbc64f8c33112e383c63293a301ea1c341cf927b001a38345038a83166e151456785d50e12454c107552d8d6e24246e68a8d216f2534408c8110d3d42a663d8ca31216240c81890b718ca42a45994f21806a00dc7908b9aa9ff25a418b896ca9f30ff46ef54d58cf61d2aa62c8051c49118e38a8462a05f31e4634902f161d526625184eaa8f3172c326525b811a12b28b2c2e70715413641f90648f471fbc3d1504b907a10dc4a75045907625327abc5b30c7d3d5602183d3048e3e926dac68b24b52ed6108918315552c6602183db05c92c5e17682ac962739ac3a54af98c32201c2bb4165869e201c82a4015802a0594a4544eb802a13aa55ec91b17aa1c548b24649a08a413475e404188e6) (ReplayFast.packedGroup 6 0x269402a8d6b0e0e18b44f2555581c249da8e6ccd7239a337a99fd52d0fad35566aa8cdc87b355546098c4907b231926a0cc6d267e31a25a9c4fb09e606b45a94883923a220a1ebc35707ae24746a055c3870e3282458d5c3185522be45788b109d5556e05e952eaaab556caaa8c4ca6ff16049bf577f8dde2d3abbecf7509f52c1e2cb8b06a4cb119c93257719872187c61a55d180ce018c37b94f0ab1f3ce455554d388fa49e2917c08b011223028ebcc3106b230b288bcc9508da320205dc0bb010541668eb8c569d97126427b4105991e0d64630403d820a00f271fd0591969370e194831b11f11cd664c8c8527d2508421087349af307944ce84fa8eb72004ac747578b9a0bf46d8886f10e9164e24a83b90b265d6c4c482b7114a3c7413481dd040213e4a178dc311ce1ba43b84593892a38741a394e7277648bc279875f0eb606143ab94bb1af221bcb66930c85970d1c24b84f8840b574461683e107920f6c021977d1872081461885d9186e30ec021867b222e0b2631287010d6e37ec7ca8b25163e394453883551c7e1a82102d77d1872574461d910322020f0c0218489186e19ec3808625040a24e462286b705922a94bb842c99b9a2a344a886a1083a051c20d4205aba230ec880910309120f0c61683e1181e30dc33d85932efe08149cc8f33077213aca96826329a61534a3487d2840b0f0c8808c2d07c2303c88184892efe574461d8c370cf65df461c8c3f05925e0416582051d955e06881910109125df42c995d1185a0f8460783c32f02534a164c32105923b2e1df8ecb188203b4623888915795e0661f8c3b187230dc33d8269077e3b2c0768103188e1cc4275860f0a8e2af443c88890bf21654620577daba224f402185d9128a30c2bbdcf13187d5dce47d84e711ed4ece62088351879164eae88c3b078644048818c2d07c2303cbbd893d00865dcc2ec8c31186e19ec6218d1d187e4e6479993b3077213ac08082631a86164c61e577b987630e461b87010cf6010c61697732ef65df462289330bb224e4618577f82020eeabbecb2515961adc3a589511f2a06fc20e977518615dee33d80431ca25dc61aa80ed077557460218c2d22060f0c88083e12ee2266c622899d1886265462380ab18625dcc6078c3703ca5dd420e95d0aef31a443b655d1928a250c61c8c412ba24b02bbac4f12eea018c176841b128a3ccc9d9810102c15dc660781e5185a010cbb8977309f213d402197732eef0bdcbbad3b507715dce24a8489188e02ac6185771981e07949dd949d2ee21a3499d834d09f613e402b849309d61844a6f8772aee3303c0f2949d243e311435893bb008630d4bb984eb0c225dc40768c372eee019c031834d0df613ec27c893d083a015c2328c472eea2e0abbbc677243e31141918c392eee13d420e818d24fe11845928e5117aa24fc623577788ca12549b98c46a43f487c6fa5771981e0794a4e86b1185a3114bb884f509f6119424a8489069a311c61883231f2a30e458f8d9f169630dabb8cc45181e07949dd977309d61844a4e86b10086107402b977108ca12542668c4728965dd643c932eaee3063460781e52ee213e2bb9cf33181d5dc617b93b308c15276348949ca43f114490f53bb868e4eeabb7c1e513320fe422784fb244a0d345bd8df52ed15db60f286910ee95dae6218c311b0e310231ac6eb0c693e0643e8f808b6b16d43e954f587f653d2bb4c44f2dab266c4b1511398a2444c385893d18c10f4607983d11e563cec8ae5581ab0236ea905c0dd241556d652880f32da923ae2278b7b11d656d41c6576581ba5d92bb3c9971bea567c4b186171fe95d961f7838c81af035c041576390d65c0abadc7292eb55d862fb812eaebf179c1c5575d89ea13ec18e8352aeb71cac27557598be65d5e0dc84eaaeab5b544ed5053abda0fd461583c320a55d4e3128cc4abdb09743fe95ecaea309743fe962987da3e342d253d187ea4f426a8d3591aa1144647b88f90c221444b14882c913b226c44e84eaa2ab006c77c91550bea22f2ba7c1ad03560f02ba6d2631299496e045925a8a3726a428d89aaa4cb0d7c9329074a23f447c72a574b837613aaba4c3f11c215d1e045808d095557aeaf59244ae8b220458740d981b2020a70cd2fd1c3247aaba1d26f03d15d06449847f1ad15cfe35b926320c95cee636906d19054c164ce9304ae7325042cc882cae6f126424b84ea962f14dc9ca415f843e2c5c0af57358a9214a42b75213a426309a7e1d33b1f855cc60d5876cae5f5c64354572b8f5a1eac118853900d15ca607186ed0ca15c9e613868519615c3641f92fcadb3171c43856cd85fa08d2ae3d5e32b8d5b1e3fc9350ab43568466456c5a3562dc278cd1eb0d7a3c62b5fc1b91f5d5ace12b8206ad531234275485b8172216ab30c7d32a3a5732967c0690dee0d248d3485b889e0fdc4ac96611d1a0e2c06b80b510b62dec971893312721ffc96796a909e60d0c14787d5095222f2b54c1ad09ae575a967c4fb09ea0a3c96787d4acc3113c1fb838d12b2113c04280e7030624d4b308db90ff2409ab30c44f07ee24d41c6935101ce409c9378db8abfb30ac1ea8c78abf72b0ca4592d32bc331d4aecc3d5184d2b0e6918ac2ab431fac66750e1a5a62b0ea1d948a810b0fdc04385cb0b8217348708085089e0e2c1108ac2ab07)) (q (ReplayFast.packedGroup 6 0x77476557f9a7c252ecbad57f7869649c2846c8631f6d11d623a8d689c6b38d4448908cafeb3e341dc57f38ffe04b2bf8c7f90259068e1e4835703454a5e0219296963311cc58c57ef8e3611dc4b657ed8fc23642bf5c1e5133a53e2bf4c619133a0fc41a781651c3e240443c967908ca35a2bf3c43124fd11c629e8da2838311c40e084c6afcb06dc0834711840208ca0e1c7110385378638e8de0afc707941f984f8afc31a4430692b8afbf201c7ff57dd835a3ed2bedcd9f201d5f6612e83c08bc7178c18589cea0cf148c8338604a77f1fbc9e94e3d869e264c24a8e1d2fae38f40d593beafaf1254beac3f109e55f4e1a78619100e0594480884f10be219c5bd8b87260a078c2fb8015a35a13dc1958014afa319dc63f4d4f8c722a8c6a7502188ee4082be7d0d519055f363ee8f5caf971fe4be4c4e9262d5f1e3f78f5c82eb36940ba91ea9d0f30c43f78e86af8b0d74061837caf870f7c72e57c19442093a28dd1d10f361e64108851aaf7f31bc3f58c74ae573df4b955261a4c252dabdec52b2c69480e4ca976c88f30d7c4d689a913a611e490157bb8452020abdcc2310a6a3c12bdbc03d02a602eabdac3f117d95d16346865123ce0352b8ec3f517d9352e0128d4a81472484051571b878a5c7226ec04309b90e9649083a4a23f247488f52918c5e4a42af7c3572bdd4d0e4a49342a0af19d482b4041923a0102231c77f08c553be02194ee9b3b24746ce531f92324c7a8e2c91d23891cde0218736a1d3007c8745121923a4482a69c9192e894b061af94d2949f1fa45274b0f92364b020aec6eb2e35036e48d8b0e8107036c041415982b2020a0a9c153010503a60ae808281a3034404140d581aa020a069c0d3010502860508082803b00740744161803a058200dc01b02c1041e00d81068213006c084410d80360432bd9c4a300f95ec660c8c1d24fe30a2bd7cc390d7a30d2bd6cb0d19295e76bce8cecaf57397461f57a9982a31f4bd3c68529155e9668e8c5caf47346423d57a184462014155579f9a5a5e7623d87e9188555b6359956caf33037c3769798af37037c376868d2f3314dc3274d2f808a34babc2c71701ee2342bbcc01f0a9d254e83f8952a42f119c90b56618452081aafdc0bd1c9d57d627d979b09e94d269a48cdea5274a4c05a551d99ae422e86a8c2286674934199908aaa37558406b838ca89b1fc469e4e4587863e4a6f1c18709ed0c6e30e86771bc506863488cdb03423302164c52b2be9039e0f29778816b13ac455809c80435e1462e8e8d089e0e2c164893319f600844cd89352ed20c6c17e8c7501ce02d443885cb0d161932010ccdb004232c4340978518ba113c1c58f5d29161f747228231045e310c1f383d3184e31d4bb2829e9c8b1f744998ce51a0a1fbc62180b917da57ea010ccdb2f0a3174499844f07163a3460080db126a309c34393d329161f741f38c43044208bc04380211a0a14cc2a4966085935e1462e844f1c8a336c1648e9b18021e946138c430d0e409e1f3948a9c8b266ca2642c999625e1462e8e8d0d6202f466d86811c96522c54b8da51b3e29c45648f5d059224cc67d42c9af0a3174746844f071624e4645835f18ea062c35884b1120e243485d91b10592409c118822f0dca01a46218ccf0b460f9c38289e529fe3912813cce51a0a1fbc81b8c4285930b246604e4b921a1a0432040e7889e21a46e8822f03c6439c27d84911a3d02d61c582fd19e6409c43885c7016a5db407340b599ca20bc104801b016a5b349d68daf19da341411e8f111c9635eaa26c44f07161bac6fa8cb105ea08ac11884fb188633940f287ef184e0f9c6c88cc086370d7ca26428faf32471c22583b91c3a139418d93b52eb616947dd828f1312170c49d951b1e3a547405a838eaf330ee4279831b07160a3c68f579180c6374411688050f5955c62e684f509e6061c17c8068a8231cec3809791282139166018bc31cd63912254c67b008643d480994d50e9213fc0e685d5140e29f42a242c988ca3832080c1a10d1e32c433d8f5d29161f741e1979918ea040405c844f18865d941c587ef19ca08c414f410198ba19ec87e8c43008a1cec34781a11266504467d948b2f3231d41e18cb11eba1f74a1882c90206040425495712f0b0d64a26c939191512a612e96d109525132ab8c7dd19da34147848cf32ae2215411187ab0a56020a164ccfb1c22322c1ac93ad19da3c2449a8cf283431a3c658867b0e7612c4021810f19f2068449e8ccf2f0a1c0455291b7291603b41e1979918ea387470882c918b9068639d868f1d4e33e4a188cb10cf6010c0878c03178633eca08899f1eba522c1e1979918ea068454b8b1f158e19044a894d5017a0ddc20e81bf18ba3c3c1c984f501725e6e18e8d1e8343367c7268de31fe225b4a7f90f5005e06843de812aaf330f4c1e48c4301723172bcbc0e1156d5e563fc885b23e905c60b8817929a95e4e06f86e30ca15e4649e8cceaf1f0384a4f42c98592322ab8ed71d2031352e350869f02d614046a5578d966225b2bc5c6612b715e26330896caf0f115c1c6500980ee01e444a4b138e162a5c6d28fe71b3e378c5649025201253fc58957859962333c67c8cdb0d6e300c5e18b7d1b4a05d49484e299c520de286cc2e508624362bc1c1bb2bad5e066d48ed69ad729cc53d8a29139e) (ReplayFast.packedGroup 6 0x4c1c4d58a351412270c5998f6516622a347a58db5162237cc461895700ea407c33b867f0e3a3ad4c0381cf098e130c9e7833d12965674730823f2946338c7858de726fe1a7a039c80f02724ff4021867d1bd601cc035806d12ad01ce4078139295a252474f8f65101e04e49fe94ad008637ac33e807312ae408480f4073901e04e49fe8d69295a252474f8db51622010c7338073062a5c6cace901f0cee19fc5a58eb5300e528c6f34db5901e52b44a481391d3e3e3c7b2480f9f7a2c447c789491be636d4045880f02723a7ca4586ab07aa047cc034fbd9be6203c417899d1f7a0d3c30c89009f7b252440786ab291619ccb32901f0cee3ad2473c1dd133a239c30b95948e571cacc004f8f8cf6407a6dac139105e37cc40791cf203e25245888e9f0cf636d4a45959d0d560f5405c98069b6b252474f83c91b693916355847a901f37cc4a487fd0d5639b239acc89106a321233ec8471076338a22dc91b21690bb63fe825d0fad04e66f9813905ab228485441398272252480f8e450d56606cc03914f162225246f987fb203e391435586190d225cd4c0a413985da252409c98073032407a09ccdf30ff63be4722813901a60fbc5c841399be619f409c87fb1df2407c4a48e450d564ecc417959d101e0eec1e083f304ca116c2758f8f0c321a440ed856f0aee04d43a98e611d6a14cc05d81b502a61dcc3b6806913221ac416a8e7b065e1cd27c7d4ad1cfa2c42407d01f1c8a37cc3fd894908ca53ec407907f1622126c2518e7b123638342ec8b311b9a3ef224dd52d00fa1f5a09cc13909360eea09cc7fb1df24bdc1e0826509d603a405d8139026a03547c752f78762127499f42ed8cfa407c4a48e450d564ecc6f987fb105e51f4c0e86192f660fbc1f9959d101e40a41e080a104ca1f4427588f711f6264419783511cf60bb417b92f701d2106a97bc043281652b42188ce3176e2dc45fb8c8527d21cd441d82e506b23ff45208dfd14d642e4a2b8ef4901f37cc34886191c8a1fec41792f7093a203a97bd52d25ee13aa407c465295a5674218804312921aac9d981db0376128c3b68e7b0d62429423d932f163e1fbc52c8ce3190a203ca5b57b3929237ccc0e86910c3219f472286ab27661fec41783bb077a53ec3e8807d2f6623ecbc181db093a39ec197876d0d62398439a581da03e252472286ab1b69429e31286b7214e19a2a3ece45300e407c4a4947cb037407c4a498199c8a51f63558f928cfb407c4a48e450d5637cc3fd867d0a961524a3e8f93300d605e6ba876aa8fb040caf294409b6b453c588467d92923914355947d0206011cc03901f1be61fec33e8db5302b1d4c75a467d962219f4a45547d9be654b486f4e45a03e37cc41793f107ea3914c0353f184ba4dbc3fd9037275a06dc275952d063a568ca3e855b11f536be4c993f089a3354449e8b1107e22f4480f98070cfa23042f585f51be60d3c417812d30265234ace8dc71b5e13441c582930aee60540438692b02b15dc2b985330d2535465e88df3069e24f4417812d302623ec4ce8d511622601c34383f11be6183ca4695092b3935466f9882f069e2f4409688fb07e23cdc794860f04aa53ec27580b91aa1604e47c8ae111816046670883519d5603e3559658a34b1f748d29370b01b32644a48e9f17ee2dc45db93fd2e3559964178df3239e07744ce966512021dd4c05c34d2675599630c8df2a39f2674a9691cf2cc9600624c82b6accb54b4275834711f1144e1b08512a2eb08848ba4fbfaa5a23ea588d80b19a9255e4ab8ce3109256a24abc83d106a569a43fc70b30191aae58893b307a63a7c355887f28c6255cc008f3307864e64275952d215121fea3198010d562c449d983d31d3e255c7df8f332a5a20bc43f96652ff96036c059404accb255c58893b307a63a7c7df980110fe518c3558f332a5a20bc26d87fb2cc9602e41a8cd8b0032c4480f980130134dc49e9580187861aac4ab8b111f7e4ecc1e98e9f008619cc33b867b1d6a5e3c93380e1083a112c8e393210a660ee43278465092a1ac499d8e7b239a4cba98dc5330ca54a4638f931aa03f32fc41a8cba9f7f2c449d983df2b393ad6657883519552c466228b1107be317a588cc4516220f4c74f4b1192ae518c588899d259a3efa588d46307861aac4ab92cd1d6a39ec9488cc32a12040c58893bb03ca407aa7dc491092613aa948ceb50d56255c966929128c66004a7d52919d6a1aac4ab92cd01da4a42c00c5f7125a3efaa7dccc328c6183c73d83c319ea20bcbfe88f711fa33bc0968de70e2a3f5411e83bf099a499ca3b52919986518c3078e7b0786010c41794fb2ffa23dc47e9291290604b411e8de707721c5423284cd12e6499c5998cb31ca22342a7dccc30bee24b480fd19f203d4a46a31860f19ea20bcbfe88f7025a33bc6f387151fa93ad6a3183c30d56255c021882f127a125470e8de71e660ee40768cc329f6600404688a504d2600c75a8cdd233e02f4070835519662a946d29290b0033c745888989059652ec3af8132a9f74e6cc0084ea92af255c9d994fb07c63262a7dd3b3106a53eaaced59d18ad1aae35593b307ce601e6128835184160164ce91c709ea13cc0f1834d00d1600ebad8988b003518c44f8993105e5ff2bffc3d321b95ff63fd860f11ed5fee97f8dc304cd3b0e4ca8ec29d97))) (q (q (ReplayFast.packedGroup 6 0x333435e8caea5ef184c97ac5350af14bce80986750a2e1d24aab90f4a0232cdc5678b331ca23f9c80986751bb6404427f86232b0e44c293cd04d2be62c92938c35100ce5ce2113c22700d137660708dd8a4cb3e5463052618c2e1ba48ca5207811a022439c51a592061692490d0f5154a369479241cb9242072a8adca971c9a2f528a9c0ed08ca4dca861cccf10fa333214acdf71b4a0a543ce4f3b9e7649e285acc950d6e328280fd54b19dd3ef63d5844d1ef93e6e25893d31e263d94a2187eb19e231e48298cfa9b0321f46c04f8f886e481c8cb42a9a9f613aca8a825905513ab63ff8eac9e1712541f981e52fc65ddc27a4ef3889e3ad6afa838a97730fe45dc4e9fafde273c5a28b469bb30e3c1188dd90719399e380870b22a538de06780072ad11c4e389871713a53886aee915b11f51ad674d84551d3608c435a83909be714c43d946b59d3608c437a8dd10c961eca088c68700861c041aa811129a917f638186b50bfa1d226dacdd112c535469b08c50960f30b46088c4d1e7a313c6c28c572c062ea44954a6f84ae057a50ec6c3138d282619594a491c7189447149b7907e4c4a4a5c1dd09d5238e4918e2090ff1af46ea473598b2332c6568ea118450d4e892980284a7077427a84f908960d4a0e5c24724c905d69308f9480eb01cc4a48075301d05c635e817480eb1cd45888f8f039601d40b894ad1292070473d893d1bce1cd458886b727ca567443f980707f601146f9880704a6594c24f8b07200e183c59285771ca214f46d1901e84a705c4a56894904a5072e03a8171295a252439a8b1127ca567443f98071be6072c129cf651d3d072e1fd8045100e594c8f8962109d60eec30794410a8e15da03ac735162221fcc038171295a25240e08e7b0e6a2c449f2804300e63ce43478eb5203e094c0e5807490ff05c476894ac8e6b37cc4038949038239ec0b894ad105e18644c88fff2fee5d6c4ab8eb510fe1a4439a487f9292070473d8df3100e264430c8fff2eb620bc47b88a509d65fdc4ab8eb502e252b43b981db0e6b3cf4c03467d87f655520e0c1c11d6a19f433b901e8cfb05c4a5681c11d6a3cf4c0380731be625249e9948b1eca1f749b883c307b63a7cace85f1162212cc80f45f1808a47c430c8691154e15e428780d3288205020e0c171295a01cc6f987350fba4dc40e0948b07860f941ed98072b3a1a3c2f841c18e6a07043f08d03124e19cc0e087e100e64dc43ee867d300e19fc80f467d9be6186439d8ce30c5e05c402285790a5214cc43f946d0cfa0fd447180df01aa01a412a834b1e5119f60b8946d2b3a338c41e807328362fdc5db94ad0086070479c8e670cfa252474f93fd301a554c997807904925c92471cdf3154e011430c896502e252b40e0807320d606fc0f08a1d00d24ff4b089653112717d4460487f81c20fecb0f81fe8e6b05c4a568df3129238b49e983c30d560f941ed8673100e601cace85f19f36011407093632c3e49dc99d88f289a3224c23a443587de499a196d2f312a1094e385870125e9083e06a814082e3407c21a8b110cf64f4c21a8949136e39ec43f8b110cf607040398e670cfa37cc46193710fc20d3c6718bf7107a42048a78b3707862b3c129832d083a252c0b8820f29aa26ac0df8a9109e218142e894fa865b2524039843526e207043f089b71cf62c448a7887f19c642041298b311b9a37cc1a787dd105e25449f586b10d6e379c19688fb245e5d848a888c10be21abc4a28e371372026c268432d9cce07043f08ce3107a19f45fb8435162226dc4a48e7b10fe42045988dcd12a21b344d589c30d6e379c0399371229e2ccc1298b37159e296c72883c3176e1f7433d80431be620bc2fd860f0c2a1d3c0df8a0911c63544a7d832d01da4e0c335866f0e6a2434785854124465b5a129cac304a652aa504c34f25d2604c19584f8936f10d458880731be620bc4a4893d1326379c35b901f0cf61c049e9948b26e246941e1834f0bf6183c3a49737159226dc2794331933a0cc221ac073129210d4c074957a6764b1a407c3eb300910d66f9899d105e0cc61a783158c3249c211fc6c321850706039981083334cec92841958c2236ba09cc3f7069e12548a88ec330060ee40ee93c280e7252409c8e9f101e52b40398e7b127e1cd4233880f295a37cc6da894900e639ec44f893f0e6a04e474f835f079e010c0ca8a6d1e9634cc3ee96e6832b52b458883cf1cda37cc4c8882f11f20cbc87b8075927e1cd2039cdb51622203ca56894902723a7c1e780431be620bc9fe80731eca34cc3ee861900ea601c80f86771d6a01e443c88fb065e4a745368a691e96367c72a8b4b0cc2379c77994a32b3901e621a80431ad24cbc59c817314dd01d640794ad0272252474f83cf032901ce407813927fa52b44a48e9f079e01cc59c89bf1a661f7403a8079032b3e4c80f407980ee36d45888df30c32399c40794ad129204e474f83cf1ee619f498389ab141220bcc0381cf098e4f3c19783312b3a23ec9d983fb154e1f4479440759be601d40c8952d00f201c440794ad02724ff44a48e9f079e01cc59c89bf1ee62ccc69987dd16622a347a58db51622010c417861911f60cbc0e084c721ee13040cc91af032a1cd44a5890d0d4225146f340759cce203ca56813927fa252474f83cf00e62ce44df8f730cfa) (ReplayFast.packedGroup 6 0x254441785b703ea170c405883d00ea010c9458e271afe0dec85c96fb00aa2bd495985572aae2ebc93f8ba6aaaf0d6480d8ca70c6e030c8f1d1e31555155e41e85b7000a155c80d8637194d4ace5178dcd1f2e20bc0fa85c3101601d405f928b93220da41e183df040a0d3c401819511f2229c2758499256502fe6e68f970c5e010c41e84271e02254435885b70e761dec51f83591c4e35fc1bd90b923fe02f4b7d91790ca2285c339868d203600145c780bf0439406e2db877b14b6109c1ac94012ad22aaa7c7c2cb2eb507d6aab928b1b9a109c4a88f970b6e28bc4c888c30ef6296c51f835900860f6c7738aab1c4e0dec85c8f8f203607d44e390c9101648fc3c2881300ea104420a846508ce02944d68bbb1736227c3fa8352aaaf4a2c6e6842712a23e5c2db893d0ef60d645ae8ba3192a010c555940112763272a00c787107a555a945c93d251632543128c92a517373421389511f2e16dc517873b0ef6296c51f835925160f6c7738e2706f642e4174863723fe271c5d39568a51718bc517873b1b9a109c4a88f970b6e1dec52d8a3f06b20f6c7738e2721720ba48ff89c70c4a2eacab44b7989e64f8cb3c48df8eee32ea2e1ca2f127a1dec52d8a3f1b9a109c1ac85c3127601d46668bbf16f2338c46f8043292e25546bf8c410d821b0c10c89c72ad2563c3fe8b0b8e56473a2e1ca2f147e109c2e182091ed624ec46fc99111be0f840f28c2491bf0da41ef83c907c208146398c25092a53e22e1ca2f1322170c24c849709d618444528647900223da2e1ca2f13222524ab694e7251626244528b0b0f661eb44c881dd0b8624f447088df1d961dc43b98647280155b6517975b0c3252eaaa5c80325d151c640185b8979b0fcc24a94e713122294a384a2f927a373421389512a962f344a485611f2e20bc1b48a2f07be53141024a2f9b9a3e5c4178a2eaaaf296c8bc88132aad55a634d918303e642f2aabc28b0829552e3c48dcd1f2e45a649d8074976b010c51f842706b20f6c773901b1769049e174812715693baeaf19782971301dc0a84b41843a2ad441f8bc30086588c660477b947e109c1ac877b017a0134024806d00de012c0358eeb2b4e0dfc108804317122d0452d8dcd1f2e254478080750f222aac4a08bef0d36460c51682c08ef728fc026804900da01bc025806b1dd6569ca4b8bd30ef62f9c6e684272a962fbc6cc8bf322d20f0c1ed83e117c62f3c0f2868d20d545a66e6954b17de28fc026804900da01bc025806b1dd6569c02183591afe555c8b48aaaaaaf1e447cb55558ffa4ba2aa5ceeb295b37347cb920f928201d28c6c0bd06fe082400751698c4a2faa775cdcd1f2e1dec5f3882f145e0f7ca628bd2945f28fc6bf82091cda1eb23bdcdcd1f2a1dec30e8bea8ef728bc5e98359084e1af46e68f97105e010c5f78a3f1b4a2aac3bd80c306fe08243c88bf72fe22fac3d7867723191dee0218359155637347cb806d00d6012452d877b140228b40a88b4321791dee021835915562f4c5c48b41009628fc2138a17156a3dac77383c917c62f6c3bd89ad0f061cfc5cc477b8ef61e045cccbf72f962fea55ac791156928be6e686bd05d63e5c021806d00d6012452d8a3f084e0d641ef842506f652dc2f780c30c6e05445558a03145e2d0a1eec5370d16194a05fc3dd084e0d646bf820922d202fc5cc8eeb23da2e9c5db920f1d0544de49e8bae8b4f0d1c4ce81e51af213e402b89108a1b019c03186fa8a07140c34f90f50b4e14342ed85238a4644dc2a254a5988e513e3f48d90a7fb34f465a53f9845a16e2872ce5d188d03ae075801d28820eea75dc3df188d2ee63fa812c950f1ff409647038bfe1c0c3a448738d1e2ee2168ccfb05a2170667d8ce90b8220bc4398fc72e2921ce6748cfd19f63e6c66f8cb5269221cc5928f5d1e6a39d43ee87f1078633c46239351150e004ca48487399be4fe443945c199d23e6c67d8cdf1d76170465a88739eba3cd473a87dd0fe233c46238da72f9252422e0d21119be33ec67e887319a641945928b29159e394467485c11d76522c68e93d319e21fc47e3964714264ff403483e121ca2f129feccd30086337c2e38cc521f648446d183550e96522c9e9853d022e1f742b790e58d1e30aa439cce91d7633ec66f90e510e61b7c32686730d1e33146158bf91a3a435450950e5a8363892439cebb128221cca0d95ac8b8333a475d8cfb0d6243949a4941b27fa25042e0947ca7fb193433993fc8b8317046748ebb26921ac4872864d0ce633ecb8b8ce928361ec44a2864d0d1e19543da9635294a09bcbdd944ea94b30ac3268673291a284aa3ec7ab2b5a21ca75dcebb0a6e4d2275dccfd1d764fe628b85371fce4fe27cdccfb19be328c9088f9b19d251f429b8cb51e6a4f4c73a8f6507860f8c3ee8cf118f22fb4623547da91634741ed83e314253e6e9088f9b1945506e3fb812ca7fb3f1cb8b4ddd8a6e1ad432a80e31ba237744b147078e0e55b29f5c77d27870d944ea53b39366271c50189ad0a021a8a9b1d3991a160eea932cc3918a63b1464051d181aa194a543d265191d1fb6a7d8b3c8c8b0bec0c480688afb1dec0a6828b23a215f469a4587907e253458f8d9f164a3f9c4b4896d29fe22140ce8d35150e19142d3851d0b0d19163f68645014a474268fc0891a3d4bf672b92fca67f)) (q (ReplayFast.packedGroup 6 0x25447cb85b7024e2aac17489cb14621cec52d8a3f06f618dc8ff85c30d3600145d380bf058106860548dcd1f2e0ba421389510b6e010c0138a2d0ef6296c51f8359292e10941ef85ef06f642e486481a10c6e1cfa2e1c0a91b9a3e5c174842712a216dc013877b0b8628725bccb790152009c516877b1b9a109c0218f9712a216dc1748b89176a2e3c60e85570d8643244e382170b852ed63ee83e11c592e265dc920e96f318444ce80a9041237342138f9712a220bc3588ae111ee0d3444d85f700ea4c1468887ae96870094367863723c6271a4fec691027d26e60f281471af11cfe34d91fe85bf0d3ca7d8b790661051e3088ae111fe2bfc02b92be815328fc1ac842706fe00947b58a2d0ef6296c6e68f9712a216dc0bb873f0f1202a40a389b32192280c4f1804307c22aac4098411082a067405289b902a106866e68f9714b60d645558425102652da0a3ca3f06b2109c1bf8dcd12a205dc52d8f9705be10540529229033a051c35e815113fe18ecad586c70c5e119441e80a903423dac235877b12920da41ef8ee7040a14444fe8c2512825ec24fec465080e27f457a8ca329822e8ca9d92231926476c9f749fd8d8e18bc4a48cdf19b22ecca9d92230216476c8bf451186d20f7c10283c91685051e51f8359084e0dfc52d8dcd1f2e0b7c20a80a5028e48a40ce8465107a1cfc4a88177105e068405e8f6b12920da41ef8ee707920f8410280cf13ba27f40a886951b3214445a1cc6d18ca5fac5d045118a223064648856115eb0d3c51cc99d2fc5144640184070f5a1eac11185310176510401e8c1f184a305c44e899d0a21278601e84ea815328fc1ac842706fe37344a881771f2e3dac3bd8a5b0c6e02a451c82df245210540ce869b02a228044f08af4947302a431b81770b6e00944d989e315e91cfe51f8359084e0dfc6e6895102ee00947b580430e7e18dc0548a3915eb0f840674a399b9a109c4a88f970b6e11ac3bd8a5b06b227744f189fd136628e416f922919d21054240869b02a11cfe51f84271ed60f841ac8aab1b9a3e5c03a880b147e109c1bf895102ee16dc0d080251ed628b4235877b14b60da439f8bb719d243241ef94ab05be48a4102953b082a338405287830f0226bc4d88a0313c628c45a189b9a4fe033a39fcdcd084e25440bb8f970b6e00943bd8a5b06b228e439f89b31396280c4f18a311c6e0b0435e8b88834328b42138a3f1ed60f846138ee7193e0d641bf8dcd08d625244a886b1080e010c1b49439017a0f0c4dc8ea703ca06848354a2d8ef6296c51f8dcd084e0d647cb8951215e29842db8bb50c5e28b43618e271ed60dfc01289b31396278c5188af49c4f010c5168a5b1b9a109c23588c3215e29844a88f970b6e1dec3618027139628c499f869b14320d645558ab504de3b1475d8e5c945b2ed43178dcd084e11ac4a88f970b6e29843bd8a3f06d2010c7138027145a09bc1ef85d9217242fe39d91fe945b389c6e68f97107e109c4a8804314c242bc52d8a2c976b2ed46e6846b11863e5c41f8a61084e42bc4a88a5b0086389c9598cb51d8a28b6954816d217a4cfc0f990bf14594aa60138dcd1f2e20fc21389510b6e2984857877b14b60d644d989cb024e280c50c8a311556087499f80b125514ace7138027008637347cb883f084e25442db8a61215e1dec52d8a3f06b21024a7b89cb13fa28a450c933f17120dec1ef821d000e4aa60f9941e97133734204842712a23e5c52d83590c6e030c5558151033a2e22713c0431b9a109c23589511f2e16dc53090af0ef6296c51f835906d23dac1bf83c307be0f840128177040a26cc4e589c71406278c5188e370c6e030c5558b8908ca2d0c5e59491206e4aa46784b4388fe12045a19590971352dc2f78b8916852ed66e6842708d6230c4a88f970b6e2984857877b14b628fc1ac927f0d8632d45b08ba71366272c4e3804313c628c476285c31ed60dfc57ac3e11c6d170e6e6842712a21b0c7cb85b70ef6296c1ac95690b8511ae3bd8a5b147e3734213894906b224f40fa817f1f2e25442db80432566389c6bf837b21720ba44d989cb140628645188af52f5a2ed4857933f014a11ac9cb815088d701dc23594c5908a52da5dacccf24fe32c257aca3f06b2373449e8a2f03ea05fc9598e27084e254485c877b1f2e16dc6bf82e900aa2bd44e380430e7618bc8ff94c51786327c2ab8bb5109553166e6842703ea05fc4a88a3f127a28bc95990b90ef60d647138f970b6e35fc174873b0c5e47fc4e58a311432010c52d90af267e4e5e34d8aab1cba2ad299fc42706b2104c85e830f10894ace21389511f2e20bc4a4836907b6440c64f97ad107e531464c45c3824e2aaa0bfca3f084e0d646e68a2f03ea05fc2e1837b1c4e24f43bd8a5b127633cc6668f9712a2298493f85b7217226cc4e589e3146238dc7c98cbea517347466745c3932a0da41e183df07c208144a885c32eb6125c1a184f903ca24ec61245c387c2265449e893b0d624cfc9288c2482ff28bc4ca81f51b9a109c4a48369080e42bc2e183c307be0f241f08c4318ea309c24a81e52fc605fc27a93c106924e5c230975b09d6600c80dc18d0bd61dc22e1c93d03ea109c6e690af199e2f0c5be8043147e35fc2abc77b1b9a109c7cb89510d86406cb7d41f5945e24f43bd8a3f1b9a109c1ac88c31f2e) (q (ReplayFast.packedGroup 6 0x569c11d93be8e7f08eca34960725ad170e07186b51b6908ee11d83c308d60e3a11dc23b08d710545f5423b812a11ec3ee87f10fde300c5fb972f25ae1eb43ad83f907de20bc42f946517c62f6c603934117bd08de11b823b0b861cfc9e9867308d62fac20a867f179e0fe4933877ba38e1ba4299864e8e7f2fcc366c52527a5170e11d85c3046e1fc43f78c0317ee21343ad97031e0a2fac2decbf9179d08ee5f183e304762fdc72e8c03109a3edc31b423b9b0a2f8a11bc2370d9a300a11bc23717ae01bc036806b009a012402591a32b4e045449d8c0a822b0f7c08a423797ae170c1378b6b0b7a08dc11d820100ce0bf4be18c03112e5ce43eb46d3909a166446345bd84de2dac5eb85c30b7a1b344638c028d9b5f0c5eb45bd8b861ea42cc97c31805166644b8941105a16f42cc91928c6f2f9c2f7c75317d5170e49a8c070b86012c026806b00da01bc02487f72b4e0f9c1e983df179e2f6c5eb85ef107e18da2f7c7dd012a025c2f78b271f72235431bc7fb180517be3ee894f083a10d45f38d3d17d5170e025804d00d601b403780490fee155e73095a688d72fac33b8be6882b19fc33b8be701c22f3a1eed4d117ad0836925833a82ef3314b6d8ce882db2a7c3a5412787f235e2062ccdf0d0232d205fc3f71c7502a61a4806880ef19fc9e9407180d24cec6f8400f9a4e33ea003c86f10c65172002c42706b20da451f846b018a010c0028c471d761764a4b837b19d202f400391b500ed001e0038a3f084e0d6423580c5000a3aec1bd80bd188e525c67480a9041a462c1b480430bb228b467d8bcb004e1dec5468dcd001e01c44e39183155602fc4aa86bd00ed02fea0090c880e31a544ce8ebb06f602f41b486c112aa16ac1ee8cb51c7e51cc34f86ff1259003e51f842706b211ac06280051d760dec05e8c47292e33a41b480430bb228b467d80a9041237346698071001e2554367807787ba32d2007c83b001e33da038c46b018a28fc0028c47292e33a45168cfb19a62ee421380a9041237340388955105e1eb2038c0a9004e28fc23580c5000a311c8c5877b19a60da402185d90e76109c1ac8ebb06f608345e591ff01862d0c4a08cf6800f0da423580c5008600142ec873b147e109c1ac8ebb06f602a4623820d2316525c5e58027145a1dec6e68ca31f2e25442db81771366432455f855700e21b4c3c294e8800b11ac062836904de05b4002841528b202fa002c16d04de11ac06280430152009c3bd8a5b1b9a109c1ac8cdf1b323e5c4a882e90b6e26cc0938a03155601dc002800703e6506220ac46b145a031467d834f06d2267420a83c307c252446158af529f6201c4dc441588d628b40628cfb0152082451f8dcd1bee109c1ac837b017a0d3c198880702ca20bc79b895518561ac40648cb507ba1a2c674864f2646145ca96936719e10b7e28b864e843b0cc402b819d8d1649220b6c46b145a031467d8a5b147e3734213835906d22544897816d2172337c20983e128b252442328af5185503166e6821d04de067420480c4843b010c6e684270006254451f8369268e440c06081a10c6d06760218dcd084e000c4a88f97105e02a452d8a3f06b2101c13780c50d9a05b485c86c3082642f41f083db192a07cc60b8c911746325c3468c930e7e1e449f440c5808637340018f97084e25442db80a905d2009c3bd8a5b06b226cc0938a03155601dc240846d1746170c00280072d9501de6e6842712a202a452d94b70bde07cc34d800480e302a40138dcd1f2e109c4a885b705d21dec4e1846b06b20da42ab8aab0bb2461c85f4003818a12c4054820914b628fc6e6842706b20da44a882df00061b34361816d21720684209820508ca0d3c2888a39198e2a1c79b40039b9a3e5c21389510b6e02a41748043004e1dec52d83591366271c4e58a03142e28c450e80c104de049c55580030b86001400381f3082210542408150800b02a46e68f9705d2109c4a885b70ef6009c4e58a31138e285c4d98a0314b60d6410e8f01058202c40a88077033a5312001c00300e200145d9821d1b323c04b7f4a1d8152009c6e68f97084e25442db82e90ef626cc50189c305be010c0628a5b06b20da439d899d03ca068409380bf15560814a7c8465296e17bc0f980b10d3647fc0a88071230d0b7e6e68f97084e25442db8043018a02a40138a2d0ef60d645e18ec50b860b7c50e862f0812049ca188aaa943b28b466d8ccf1786010c6e68f97084e25442db80a905d220bc013877b14b628fc1ac8cb123fe1a340b690bd198207cc39f8ce50f2346346d9473f85d2009c52d8dcd1e021e441608aab146218a431389b085bf28b40218ec51786170c4a4840708d60da4a1c8dcd1f2e109c4a885b701520ba4013877b06b21cec8628ea7138e270c50b82df04222d0216fcccf105e082467297f10b71031651682df00862f0c6138ec50b86410c06242df9b9a109c16f8043018209bc39f8a1d1b322ecc2e14a1d983a4354663473f85be010c0608dcd084e25447cb882f0152082434a94ad143a51c439f4a1d8d8e410c60f473f983203166e68f97084e25442db80a905d2009c3bd8a3f06b20f8406290d523fd003e426800e85bf2de439d8a3f1b9a109c4a4840712a2068416f8637a17202fa16fc99d06d20f0c5d082df040902fe02183590ef602a40138dcd084e) (ReplayFast.packedGroup 6 0xfc434888052a7e0114835955d02064bdc034818903165ccc275860d21f2039a105cbeb041602445e986730a4a19fc33b8bf3179e2f9cbcc88052aba3f0a2dec85f0661082e025804d00d601b403780492b4e08dc5f9874f0b7a082c3668c02841702445e98af5041516f6025804d00d601b403780492b4e000c24a8c0b0b7a38bc70145bd892a302c001809117a6445460185bd1c591d3e025804d00d601b403780492b4e000c0488bd31d0636f42de8bfb222a300a11bc003046d1b360018d26812f025c243c00329150bae1f6936c812f025c105cbcf015f19fc5f5409781222f4c5f5867b0cee2fcc9af8be68007082c5f9852500062f8c1ed8bd7079e2f6c0488bd3015e300c04b8c0b05d62fec2d287fd1205025e0018be307b62f5c1e78bdb04162fcc021806f00da01ac02680930092025c0258beb0e161d3c5638d9f090e380c175d3d30fba0baa243c09117a61694232896c85d7000c5f183db17ae0f0c0488bd31e264d445fb40af97d60bac0018be307b62f5c1e78bdb04162fcc1e1809117a6024c04b870b0e9e2b3405787eb26da2fda175c00317c60f3c5ed83db17ae082c5f9804301222f4c037806d00d601340498049012e012c1758beb0e021d3c5658e5106aa03b48638d1d1c05105611782868007000c601820b17e610545eb83c917b616f436640af9f7202ba20ac09117a6000c601820b17e614946a18bf7045e0f0c9e987dd25ad02be3bd924e8007082c5f9841517ae0f845e783c917b6000c60389990a4a02445e9834f078601bc036806b009a012402593d30fba0114b298ead1c063c4c5fb893510be2404c098615169e5f5a001c41517ae0f245ed83e1179e082c5f988a3181626cc1058bf3082a2f5c1f08bcf07922f6c4518c0b0a4a024c04b874f04162fcc1e48bdb07c212c4021809117a601bc036806b009a01240258acb15922b1c72880031b3e2f7c4b689690026121c7018beb14ca19ec4f893d30f7a02ba4d9c70b17d5228e0488bd3069e024c04b896513262f34beb82eb0dfe107435b91cb12a110560488bd3082a2f3c1ea8bdb11462fec4d3c25d26de16ea451c09117a60f0c1058415179e0f545ed88a3180e2fcc292806f00da01ac02680490096269c35b8bef150e4d447a095a6934f082c5f983c301222f4c9c88ac91b9a3c4c4a88bf7131b10746df48a3869e2adc227899900c213ec249898c8417082c5ed83c907aa0f3c5eb8bcf082a2f8a3c8c617133a0b2c24c975b09d61dc42e68dae882b024405c8bd28417082c20a8bcf07c20f945eb8be311461e424c0c8692ed1228e0488bd300de01b4035804d0092012c1a7899d11464f4c3ee89171c061f845fb822f1c3e50ba48bc8a10b7523764018e1e914702440b28bd2901f37d40f18b7b2ed1155e4ca8495122e600a20ac20b078610545eb83db17c6155c3c8cc030b7a4f4a3bdc87901222f4c44092bb17f516f60488bd30fd61f945cc45578786082c20a8bd707b62f8c0488bd3069e2674bf594fb28d226e220ad3d301222f4c3ee85f118061f94154cbed17f5082e0488bd304162f8c1f283db179e2f5c5f58677082a2f9c4d3822b03fd082e5f58673078602445e9867f0cee2f3c5f380b9008a0794a9f8bd7028a0f2406f8bdb0206155c2de820b26760aa4306941c841702445e980452a7e07940a280df0aae082a2dec55720c209542c98069210a184c00c85790ffe43022c9c3491301155e299852900d24184133c34904aa2602048c26707be0f4c1f183e717ae2f6c5f18bcf17d6024433986770cf610545f38bf308d71dec21a43dd8fd2390a146d21f24910246035806d009601bc024804d01225a8c7014287889e50b2142c3eb0b262f34bad81e52775099e035806d009601bc024804d012238c4701423b8fe24fca11bd14f17d50686294864c8123012c026806b00da01bc02481a12b4e1fbc1ee8091180e0684025804d00d601b403780492b4e1fbc23d83d307c62f6c5f18ab708d64f4a048c04b009a01ac036806f00920684ad387ef008608ec10482372b520254048930315a62b6c6cf8a27051a0a1c1e183d307c608f45ed8be307721e44232849518162d8c9b78c0283432fac2de855704de08ec4d987f70fb2437c43c88a3113e302c1338beb047a22843ad81a0846754cc11941a191ba1cec5f380430412272c38a8bef126e301c4a28bdf034235a47d38465084a2f8c4078bd68343082404a809116662cc451281a1050a2fe45eb83e3179e08c47828be2939719dc0218095012225a45998a251ca20a1446890fd07860f8c0768bd72a122f8a46ec04317e61c2c70388dc9367082460187f70fe2025404887d90fa608f443c82871612493a2abcbeb0aae300c4d9944d17cd26ce7e3882f0aae300c2a5823b0412025404b87f10f22289458188d48f230254048828d050e0f0c1e983e3047a2f6c5f194fb077118de5e0948a8aaf155c5f585bd80fe1a3c2de45578a9208ec5f58be70aae5a245eb45578eb608c4114806901ae1d4c1e183e3071a11345f1423b809601bc026806d009201ac11b95a904762f5c2ab8c070f2218dc5fb479187be085c3f787a31c160a3231bc23b17ae0f7c72e8c030fea1ec429b86368aaf08ec5eb97c318060f7c025806f009a01b4024806b1a1e155a39fcd2b2ae508ee025804d00d601b403780490e7e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x26344a843ad91322f1c27387e1176e1fa45c987e517861d3c5e58487175e0eb448f88e71c4a2e9a473c677255a1af45528da51b9a3c9428b87af045e2e5c7608ed7000a2e8c5c78b9f25d20d3c247877b114a4b9478e48998e9e24cc5e548098b7208b474d474f89ce121c5d78625075a247c01b803500721c543388aa5155236946e68ae3163a2efc3f287e90fc22f0c5c98bb7109a47d47db8b97174e1d3c49a8bc68e9f19dc35e8d9523d61cfe1bb89508bdf125cb8244e7890e2ebc31283ad123e00d401c96af174e4f4c339867b0cfe2ecc5c784e715be2b946fb8a050ce21c545e585ef176e1ddc39f93670a2e36845e38dcd08f60f0c4a78aab083a0dac9338b968e7f1cfc4998bc68e7f20bc5db883f00ea22645e145ef8ce60eb499a44e78ce60eb448f80370072384c99a8bb6890f121c5d9867b127a2f2c01c891f006a1c2c337803709cd121e49e8bcb075a247c24386730bde1f943f487e1126e2f0c5c98bb70d161a445d38b8f255a365472883d507ca2ccc5cd97e9174517be24396af0d162e9a243c4870a0b24dc5e34487927a2f2c48f80370072121c5d38677255a139e5548ae3163a139a243c93d1796121c44484e792822efa243c6d7090e2f0c49e8bcb123e00e49068619176e1f8470a8e6515c62cd49e989690cfe1bfc5c793e111e62e8c1ed8b96890f24f45e587e5096a5abc5db920d174d0eb63ee891f0f6a00dc01a8039025a2ebc3128487172e51a433986770cf619fc5d38bb3171e0eb45db8e1315ca281433886ff0e2a2f2c2738619100e4f849f944e78f6a2f0c404935d174607944ca83fd140606641a48ec2875b121c1d68b96890f51a43da812d175e18943ee891f006e00d401c86730cee19ec33f8ba717662e3c2438bb71c262b9450286710dfe4d7c4048b930c324f846c28ba2890f19dc5d3867f171e19cc29b8d20875b20143ee94d117250e8e5d586770cf62e9c5d48bb28553522474142378ff627ba0fac1f514d611ec9ec87dd065e23fa057d14118cd025e0018e4d11a203d46cf8923063625b4a7f83a32289025612e9628812722245af850529f902468898c5480df1f743d58d0480db201c974406b8c4603d48ad404d83b245ecb22404b89ce0ac4159825726b101261e295ee800708dc025804d00d601b403780490126569c50787eb18061f845fd87dd0552000c0488bd3012a2f8c0b287d1154e02ba04ac73f180e012c026806b00da01bc02480932b4e283c3f58c030c321f7404b8bdb000602542f783ad1816264449f88f717be20bc9a043ad855208f404b8bdb0006010c243847314da29a47a58d9f075a522c72a866117d51cfe49c804b009a01ac036806f0092024cad38a0f0fd6300c4cb809117a627c45f182a9047a025c5ed800300862f7c499900318163d2c53684868bdf012c026806b00da01bc02480932b4e283c3f58c030fc22fec43c889f143a302a049c0032916024c5fd867317d619dc512409381261d3c6014093812e2f6c001809117a602542f78be711ce2f8c049882f10be21844378c070e7e4d042188bdf17ae08bc07194648127239c5f1823701222f4c40182a9047a025c5ed8003008602540498a771816299423284c714da3d2c801893f17bd29de4738be301222f4c4018a772e0129964c88dc33006227c532826c91cf02445e98237133a239c4518c0a91cf08dc2f78be701222f4c40188e710c621bc566d33b157f078c0ce4a9f91b22a1eb16877491cf26740488bd3069e0aa411e809717b6000c9748ae1120221e478e88e717be0d7c23e8d9c8bdf000c2f74a77855208f404b8bdb0086121c239940914d9299610087ac945b185c9d84a278c2213aa366c6e923f1121e04b8bdb000602540498473098d0aa611b82a917f6121c60186cd17ee2fac001948b0ea619cc512c07f17cd121e0488bd305522fec3ff84872a5a1f52243c09117a60aa45fd87ff1d02302c243899d17c6287443c87d4890f02445e982a917f63a046058003090e21e450e8be30ef602be5e780af2915287604b8bdb0006010c2398f7322c225aa243c09117a60aa45fd86190ffe48e404b8bdb25f623fc47b82f917d62e1c53b8487179e19cc4d9c1db0ee9228e40386191ffe5d6c0b28331069e229427581dd1d96015c3b842a9855208dc0488bd31146201c5f1809717b6000c30c89b3180e287460584731ee629a46cf8eef126a2ffa50ecbe3114602445e988070c3226cc4998c069367000c0488bd3136629b45358a691e9637346cf948b08f619cc50e8c0b13223ffc49f975b17be1dac3588dd4943b1f845fb809717b6010c0488bd308e63bbc6b48bff0f7e213480c97009367025c5ed8003012a024c26390f708e62f7c49f8c0a9147300c3f289b28553000c154809117a61dec5e78003291611ec33988a30d0a1f845f98be717ee0cc44318a17a67634323bdc34f0ef526ce4d98be2941f000c23d4a03808a0ff40f2953f1f5e06e40db819906924b924f8c3312fa621945a749cb90f205924d9c0971a662f6a451c09117a60d3c3438bcf0ef70ff4794474f800634b2154cd2d1805082e1fe8a0e812f000ca45809117a62fac33f8bcf07ea000c23d87dd05521f740488bd317d619fc5e780450cee2f9c339823704162f8c04b8bd70fc24d745fb8e47180508de11b8bf28417082c243452583ca) (ReplayFast.packedGroup 6 0x2c9490e89d6806f1a3c01ac0e118024c6c8e3403380922e8c01b821d00662e6c1e983d5113100ce243821d03ea00dc1e1804917460eb45dd8033171e0f9c5c980852f964fc45288bb68067087424381f500662f1c0248ba3008600d401c868f01c25e3c21a8bab083a0bec8e3927b0a662ebc32786250dd219b45d98289a7722a9210ec037078601245d183ad17762e5c1ef83c917262e6c3ff825d13f107d601b83c300922e8c1d68bbb0ce62eac33d867f17662e3c0f281f5172e0f7c1e48b9317361ffc835825d1f1a04a20facbab0cfe2e3c33d8bb30ce600dc0248ba3090e038405c8b9307a611ac5cd4037875a2eec23d8037172607d45d9821d17861fac1d1948a843b121c345804917460eb45dd834f133a18640b2952d03ba08740b9d1ad0ee500de23d87dd090e1fbc3f88bb7178638945d5908d10de26340248ba3159a121a019c487075a2eec0198fc705122ecc01980491746121c02183ad1776217c42a8bc3177e00dc4c78bcb00fe2eac33981731b1636ea01bc289176600cc42f8bc300922e8c42a8bbf090e010c1d68bbb006e00d449b8939175e2e7c4998bcb0e0a3b6c5998f4b237a2e6cbe593471bba2e5a144c9a70067121c0248ba300860eb45dd8bb70a0a2ecc49b89350dd62ebc5df8939173e00cc5c988e7172e0d64511893317960a245e1883110fa247c4918b9b166240f498b428980922e8c243850517661bac4cd8a230512258c5a7803317260eb45168bba944700cc5c98049174614145d9899b176e1fac4f88bc2851314145d984870dd6239c5cb8a23051219342434289976e24d45df8937175e239c5cb8939173e0d6441787790086145c55482889447121c339868d1d060f845c749238ef2010c556491f890e010c01b803507920eac5258df720e23a0c28b940e91cf00cc5c984870a0a2ecc375804917460eb45dd80852ed100ce5db87ef00662e3c1f389331c5a2f2a019cbb70fde14145d9848712722e7c49a8bbf0ef21a344738b9707be0d6410b80331ec2288a473c4870a0a2ecc375868d00922e8c4cd81e50eea24d4bb480e12ede0fe49a596d88a0b01245d184870a0a239c5c983e707be0f4c5c78b972f2e2e6a473c04917460eb45dd891f11ce2e3c4918b9707925ed45cd4a519a862f0a491c923090e01245d183ad177600d449994af012a24dc5e58bab173e2e6c5d7847d26e5239e1d68bbb07aa0f845cd8095172d14165db80430a0a2e5c4738f2114a22814021892302e62eaa019cbb70fde00ca473c8e7124719ec5d548e791ce43745c948e780922e8c1d68bbb123e5ed2282c92300922e8c2278c01090d012602488e717360eb45dd8f651b0a0e8e1d18bb680932e4c02488e717360f3c5c78f93175501264738b9b079e121c0248b9703ea4d7c5d941f5a29e2eaa024c1f51796239c5cd847300860f3c7908f4b166635245d58e7d169601242828bae83eb29dc5e1804311ce2e6c1e78f2114a228141d68bbb007224f45d7889f15ca096c5d58da3176624cc49f8991300618645e38b9f08ca07d2572c3ad21a22eea556caab155318945d54a7791ce2e6c1e78487075a2eec693948b2e322eda529c9030771239e4738baa92471c245c748e791ce2e4c1f18923131b453c5d9492391ce2e4c1f1898d1246269e243868b090e0eb403f8bba931b239c5c983e3075a2eec243867300fe39845db48e7875a2eec12e87ff11ce152c4c68b8f07ea3e349b1498d97560f947c948e7875a2eec3ff8d28890f2e9c4738bcb090e2e3c342898d1d9a2e8a4c6c98d17260eb45dd89a7176e1fe452949a7934e2f0c5d38487171e1a146a149a7974e121c5c78685131a2e4c1d68bbb2086522c5cb83d5134e2e6a529cba7090e2e3c342898d1726410ca458b9707864d42243c98d17262e9c1d68bbb090e2f0c5d596af14ee1d4c3f58aad176e294c5728ba32f962aa45cd4ae587860f6c9b68b96955326345c988e7179600dc01a91bd07922e7c7198b96890f0eb45dd898d17261ff45d3804517561d4c5548ba301720d3c5cb8eaf090d2aa61d68bbb0ffa0f6c1e78b9717360974863965326de342a50ec34d1be926364c687dd0fde2edc3f88bc3143a2e9c3a98baa94ef010c5d58677255929967998a25aa5a1cb250ec3e707be0f8c5c78b971746283e3ad958b1e092636b578ba6924743745db491f875a1ffc5dd48e797562e9c48f8b9b11ce1d4a48fcba70ea62e9c33b83ad1776247c5d183e307b62e4c5cb93d30b4a1f74481491f892a0f0c1d68bbb262e0eec1dc8b9304c60f9c5c79363288251a4af4466f932a0a147854173806a00e433783550e16247a024c00308e62eac4918a3d14d22c7c01b803516763a744418ec11a760d5c1e284310092294438a8173260e16dc1bd8a0523fe18ec956491fa26e2f2a473c3c9079e0f4c1ea8b97174622665c980b9171d0eb61d68baa8e9f0fdc6df84e7900608bc8e38861219d121e1e48b9a875b1d3c5e584e7090e2ebc312891f006a00e43f287e90fc22f0c5c98bb711322f1c47383ad10c6263492086711b4619dc37f8bb312ae2e9a4c6c4e70fc22edc3f28bc3123e121c5d7874f17961fa45c98899178e239c1d68861154a26345cb8005127e2e7a4c6c22f25aa0f0c1fd8f93171d239e01c899113262ecc5d18da30cf61c0435b90a7154a36545cb8dcd0786)) (q (ReplayFast.packedGroup 6 0x2d94661804118a12f2e3bb8a9a978f505c9944097a70613ca019c033012d000e00190c8978700cc00193b28afb00cc001857c963300cc0018b188e2700cc0018712977f00cc80841718066000c0b84bbb8066000c6f44bb98066000c74f4bb78066000c6b544798066000c23c4bb5800600cc9bf451b800600cc28d45e3800600cc2f14a638066000c5314bb3800600cc6a74baf8066000c6a54bab8066000cb8d4ba7800600cc86c4b1380662c4a5d1c00300663bd23f1c03300061f8a095c033000604aa020c03300060102277c033000613ba1b8c00300660dc25cfc033000646ba5cdc00321052e6600194f6972f000cb414b93806644b25c7c0030066554a051c0330006028a4c2c03313091b5600186d495f7000c0198afa851700cc001828a85cb000c01982e4968b00cc0018b448877000c21d4b898066000c8434b798066000c75b4b438066460a5a0c00325a1008e001803300452cee01980031db12c260018d369607000c01991ec95cb00cc0019222959b000c019914a955b000c8ff4aa9806639aa53bc033227929460198003224526c601989b0801b00cc00649af806626ba4d4c033135126b601989ac934b00cc4d24a2d8066000c69a49d38066000c4e949cf800600cc4e749b58066000c4da49c98066000c4e4407b8066000c03d4055800601524e3c003138d26ae00189aa9387000c4e14a23806644c2509c87912dd27e661f8c3d096a310a4d3cc971cce324a4c6c5f70e710f5e001803316ca314461b8c9319860f5c634492d905a16fcb9c4923a51e23fa48fc3e321b9239e348963091330ef4bf283b88f774cec3dd933c90e74cec3458a4c87a31c541e845978b2e0ee2428d0eb08e119963ff92928b5f4b7483045a78fd233b2165c9930595161e0da841a87474ebc034404980de11ea01cc039009200dc1d1966a890f034c1c6431986323d321d1c03701720fe41d1828888e33a0c9028c4321ba339210ec5af0c0501260248039006e59aa024c039017201244ce8471051104de61b87f11981012602485870c2600e405c976d0dd20a2402485870c265db42e686e9090e00e41fc8137043a251c3ad85a701725dcc44b9658826f0fe409b80490b0e184c0f286910ee65db42e686e9007210f427a848d09d617dc47b85a78fba4e146c88e2d1969161e34891c71802121c0f2803901720a24924850d1e091416b868cba89af349c674448789ae3f7424344d787f21c8c39384eb026e121ea51803901720a26144846b986e397466042898ea611ec61a87f1196104de34881e50c32169c92440498d22012201cc0390d1e11aa01cc039180211aa01cc03907a604dc636841d238e113c2258c7708d60384299927b051231a46a0864f18d606fc3588d991eda5352235c03907a604dc6368c670d023d749df87dd0fe231bc5078c74851300e41e9844f18ee112c20e813718da010c439927b18d203b4635867b05120d5209bc03907a604dc4ce8c750fe211c414643ad800600cc35e861f107e5d344a68b1f1b3e29c476d85870d4104de001803300720f4c348804918ee04dc63c83f903ca2d540878043075a1bfc2388c6708d631d430c9249015e121c27d84f5069a1194191896d18d605c459844878d62010c20e80571eee21e4a34977288e30384600844b03fd11ae01c87f107a60a321d6c69103ca02e41fc8773125a184c8e38eb4826f00e41e986910092079405c83f9127a26541d18c750fe20eb495c876f0c26471c6008136875b26541fc81e52eb6125c63484f5238e184c90186e91a7a319a1d1c99503ca3e3c496428d815e4f4a10ec69103ca267492493e10b4e13d4bad84d703eb06ec39c41378a1a5d7201cc0b9006e30d48bb80388093079405c83f913360a347794039817230bc01c8049043a07d462293d300660fe41c58225017248940348e8d017a30f401b8c35169a1fac6218c37243a2194bb78937126604dc61d90fb188e2a5cbed809683eb087405c8049187a00e4617803708d60e8c5528b3127a61fac62181f508e230e20fac0b9186a30f43f58c4303ea0eb2238c0b9186e3ae41008e81188e2f541cf8b4a875b02e461e87eb188624f462383ad129a2c7c0198c35169a010c61b921d2522025c37f870b1fba30ea1d6cc3d186a010c3c9878b128a4874618835f24b10e8e05c8c3d186a30bc0878043075a0e8c4a2921d2d3230c21d1c10f187a0eb449e8c350d621b1c61d81e50d2249241d1446b81725dec61e43ad800600cc61a8b4d008630e46a18170843b00e41fc821d07190e8e9698c42843b034c05c8049043a30fc2a493d30fba16d209bd771187230d409b91eb0c8230ec62286b12ed108767898c3c826f30d461c977122c5012605c803907f20e2c1c682290462034c782875b18864f4c68e87dd187e3aac2538137059100e605c8c2f006e10f4618835f0072471c29a87890172113c622843d1862113420e8c2f07f20da40248b25163e39446cf93d30fba558410e80570b8e21bc7be8c4318821f9461f8c372322284c49e9203187216d42388c3a843b4f4c3ee9040809314d461a894f12a220bc35886c72f5e3f1461d941b03ca184c34886650eda58ec2b740398172113c62291c7083a00e4620804927a507d635886c7293a30ea024cc3d0fba1fac9b88c43112e18544289772807330f40218f010ef2) (ReplayFast.packedGroup 6 0x6a66808bc104de14845e08d0101c219cc32980350cf62f0401c826f1a2e340429b8e6119a900d65e08d010ce600d40d48bad25de00e407086530a6e32ec9aa846b808a0fec133d20b0cf906a663483c904ce06a42c98cba835311ac0d480bd0de906a663483c904ce32ec0d48e65197906a632886b10a5214cc63483c904ce32ec02181a900d23a6c0c38cc320d62b5c1fe80ed1a4e324c7f18cc1198a29bc86841a98ffe01142948c690792099c65d83690086374c73383fd192638ec660834b055a082417e82ef043e4d6471f8879113e54b4662917b08e604f44b581ad03522ccc20d8a411dce31fa71fc8fb0aa21f5a71dcbd918d1374e29483c904ce32ec46f8a6f84b6095c3ff80451d4e13ac8bd813d035202ea37acc690792099c65d86f511bf349c66046f598d238ec65e83570792237c02285290a661bd40348dd30ca229bc06a4dd38a6631a41ab83c90dea01a41a58e3b197a32e413388df0a5238fc43394bd196e3a746498eaf06f628f46cf8f67198a262e4c58dd29d5f107c49c8c7e9d4f152c30785769d3b047c30792729c7f1ac41ab8cc31a56457c213894518fd1bd606f86510d621bd40c38cc320d6457c21883fd192538ee1e482671cca32ea46fc3c9100e1ffc9c78cc088d731a41e482671976164c022864d178a11ac6a685790b8a01a484487e1197a152453791d08b27398461b446b8fba42246344267a66a2014400846a806b34045e0867304ce14845d680350b26200499a4593986e502c65d40359982099c61b80352dd2324a290c67325de3f7c6ec80e124ce527c5c88653031a08942998068806b34045e086730a4200d45d645218a4232ec13396708a432f041f98cc104ce30dc68086731bb25f0c5d642678b26340433986530b2638fc4028cbb1972201c66087ff11be32f43ee8e3b196e09bc6808b65178233fc339804301c22eb475384b104ce330c8d4883f209a49e46938ebd164a2c9c10c821106da275c7dc8f23168618ac3168a37134a0cec539852084cf01141fa864d1d363a7413391d09d3b330465b8b6509fa3a7449c93c5126a32fc7578df715da48fc7e48d7b213618b41088b8b001a29ea757c87b15be2c047b488cd0a7a17ec7494ea799824d746494e9d998220c449a8cbe8b2738fc4038cc1100a32ec74e8bc1008a0fd468086730a6614a40348e9f01c203545d682550b2650f46494e9f87ea050493b8267288138fe74e8d01178219cc71f8e6a9d3b2f04680867301be57c47174e6b808a0fd410784eb04b2399c03485330af217143264e3f978201141fa8d010ce6546408197d90286050465e933503b2038465d8c932a262eb271dcbc1008a0fd468086732f265fcc71f820f1c7613ac723c1031a5d083e02283f51c8e01a43b085291cce0954a20820e9ccf0abc17a82b09c8f14cc30385789c7f0964158831d077138eebf986731a022f04bc9804507ea38ec27590ef03d538ee3398bc107ea011449e8cc51a025e4c5b28043128a040c0ec8c7f0282324c33e893708da02f45d693c519860f6c2774e378fc232ea717c3f520d517c640385f085071fec44f82370505389e6538e0b9a7a32da703d62118d50cce44383329c0722145164be79fce39445f34bab923a2eaa6f8c08d011204ba50fc9d3143e09326f4c1db22f604f26ddc7f50da536d67a98539010d36ce76486549b2b2a3455241c793ca43cc0e34d91969e5b525dac2bb05722ed26b5c1ab09e1353e37f86af21f5090e1218be29a972a044e94d378376446a69ac8311931202640286f51ba22022695c06724f92fae0418650951750446604a7d8de621942998f0c94772dec4b18e9b069a2d4a3d7c44f10b6258c3798086871f03841fd822f071d1d1629c87ae8e830ed405d471390061a5e1f693508bcf179ca1745d7894252622c2c9ad0e2512ee02b8654873b30a416ec68727a5087640085b883ef4dd4630417981be063a049ca49187900063f280010efe220448c85d712d22ccc5988f4715da1f142ed909a80031f94440891901261d1476d800115e22bb45938b0127a625344668741043900063f28beb097606944e98a1f136a2a2c5168881213657040008b25164e3d1c7dc8f111c5a233c1ce81f704ee0932000c94f129a05e416e85a90d2e26ac00085848e8b1f945988b351b9a2bb47dc93d3129a426c46685a90e8a180a049c4bb0fca2fac4408919151e2a5404989cf147625a423d8fd5299e11dc59882771b9a2bb419d894f05ba570225dc7e517d61dfc440891912d639645af8d2d29fa2ccc5988b350b52176c7a38dcd15da3ee478893d3129e570446788cd0e8a0b7425d82772dc1024e3bf891914fa273c0d2871f16be024c2a14beb8efe220448c8d2b166a2d8c925830f17d60b4a695c8811f722b8c46783071e2134a643c96b529611ebe43087ae9a43087c1a482aa9a23088405f4d0bac06301ca5a8c0b984619fc65e4c07a48e3082601c17915592b0e7898ac297ff4b7ca454bfb98b60f2463943ff80ea253214ec13f027a0a741ff4bf78d1e193a5e3c919077a0eec11e8bc697e7264c24a898897df20f441d89c297d7532c5804be7959e4bca2aec5eb0ab92f8e4d689d297bf0e241c282b297b731443128c5297af427465648df91be32f25e3c465178d2f4e1e282e51e96028a5e7c9a51385131e0df84c68083))) (q (q (ReplayFast.packedGroup 6 0x60122e2c685204d0306a5888791cc63a744ad94b1133221e403694b11d3a3a7c43c895b0dca010c2e28eaf25ce030449c95029d5f0fe44c58c012ba11716a588965239a3a7443c895b13321bcc2e295352f9a23da74fc95b296221e44b2844f169e110c97385c50dde540ca3d91cd069e4d1a74eceaf11123a7474f4eafa96253c44cc89651d5e536c75a8b4f00d2258c42f95372816489462c4eb5a96226644b2886512c6113c22192e72a064d1c8e681e50d2247e2757d4b1133221e47574e9fa962266443c8e9f29b63abe1a783fd1f3a2d3c432806c9d3f52c44b28043133209bc74f886512c6113c22192e70182540a74fd4f113322d3c034896310be54dca05922518b53a76a5888791cc707943488e3f8c32492471dd2011be938161a791a691df13c447784f48dcb266409696690dc935de30c89970d221dd40df81e116f623f44b1832f1aed376e4ce8803069e56ec9744477987e4204620414f9d822c7c538896d08ee53fc2188a6f13a627fc5a186a11a9a457c1ae814e8d971b2c8224d8b9b16116a6e9c4731755372e6b895089b8726b45444dbfa5fa2d2a6cbc1db0206050a4f1c149019a26bc4f14d5f94e2257233ac67521ea376c6e58ff29ab3187c5928b1f16523f9c5388acf0c821a847a881c9014a03326a6c0a502d6053a0a8c15113fe28b269ccdbf1b4e14d48e34d2b88562b3267fc7051c0a41b25f3ca97147a459a5ecc9a915ca25ca5e2cdb71ab2005a3f1c91b154a39446d28b331e4a190428e87e296232ccc5f38b3695172cc45468b331fce1afc320816b0d4129bebf794ff1459297e6fc89cf1b2d28d6301805515290c8619096c884d308041344a2b94be13d248ac01f0a9a24524f4cd170511263e430955e931701a48e3818b071925ae5158a2c8deb2a2c66d46e18186032c5e7469da626244c592869d13ad19f64d897c08ccf12649724649993e0f3c63a456387f2584a290c5391cc5049606f8124826306a405e8131006a24cc37580430c6a24dc4b189351272266c2c994812266003c2908cc1193e33cc62e8ccf19ca11b43bc8359153514866938c571976338c6648c9906b22c3c20f945082632564098400f801e33a2098c1a9006a24cc3758673126e24d432685210262158c30685512b9a593a098c593006a19cc3ba876b035e481c27581311cda43e22c9cc071a4e484a290c61924862dea133d1d501b506a6a308035806a19ec133815f04de44440d494d117590bbe485835b06ba1e740068f9e84cf3404177867304ce14dc288cbc510dd0bbe6808fb704cf057c0d48bad006a19ec13342c78fde4b12133d40b19a904961fe812482bf00d433d86731a0230ec133864d178234040af853300d2037c01a867b0ce630ec133865082bf19cc68080350cf630ec1338d0d178201140d48bad19fe0bbc8cf86510c9a145c29480d5043e057c4a0894312760b1c641921121f6081c002825516625cea0afc2d719aa30ec66c80750ef214840af97f30a22331a290c043047a095c12a8cd718da1f849b383570792199a288ccd90ef230ec5b680430fba201c3ff8cdb19ae357c1b88adf160234e4a1a82d326ba14f4183833b0c9228d436086c313550bbe49b82671a0200d433d86731a1a33540d48cc705de325c49a89331272336490893ab19061de42368a9a85df00d433d8cc70c4a099c6808063035219cc02194f108a2336c49a8cd905de263c9088b0f166624e468693ab24aa3352177c0350cf6340449a8cd90ce6258c4998dd10c9a484487d8cd50a2e494a133c0350cf634045e0826707fa0fd463682ef0a221b846638625101233540d48bad192e0f0c2908d331a4e1f743f08cdb19ae0d2c433898b242243ec88f45218ef224d466c4511806a19ec64b86b103522eb4021919f1a5624f47609211163e11cc7f18d9f2f110bbe0d48bad006a19ec5e0826707ea31b41ab83fd192e0f0c3588d010ce6010c9b28e9b198e467c31284311d8211ec7148b250fba275c3c6933519a9099e3588bc1008a06a45d680350cf63404339804304ce0bbc9b28e9b00d2331c8cf85330b8a18942bc87dd100a201c3ff8cd519b6335c3bb8d27107e25347f58b2506da553a177c5210ce634045e0826703522eb401a867b0692144466d82ef19ae164c40297f319aa34ac33e8bd918d919f622880350cf6331c312877719b60d240d48bad008619f490890fb110218c449c8c828cfb263cbeb4593808a57ac046820f0e650bbe66d834900ce011402187ff00fe3ab4b688f371cce27a466a8c6d05de087c17e823d0a2e14a43258357079201340a084eb01da152c1d58577149617942f58df7105a3f02288c5211782011433988070a223a9c08f4511806a19ec2908bc1100e557466a80450b260bf4104877b040208f41a484b10ce6340413381a9175a010c66b87770fc219f48cf8d2b0dea145c294864b0f3a3a7c0a08ad318da0c9c28880ed29ad1bd666b8cd51a9a14f47098adf1bee35ec4a08b108cfb24cc49a89991b86604a290c6731a022f04133804503522eb401a867b192e0f6c93b864b0a4219f440385931a9a08b410f8cd523a215247328cd68cfb019c73689e88b27201c1a582b28a4306a45d680350cf6325c1ed867300d21714797847a84cf037c0c3906a835300d433d8bc11a0219cc0d48c3b008a0fec05c82671749) (ReplayFast.packedGroup 6 0x213442a85371b4e4cd4347867317521ec44178491133e0a822e9c7f71c4a0a9c42685372c6a209c38842a180862c5c06c805b030e12ec15085c1928640ca248c93b054d101615381090fee389441296b4854f042458b85371b4e1fdc99a868f0ce6591c712840526a6016c2e99061054e19121d8c49108350a9e3fb93350a6e04246d38405076224fc3478673054e5754b5a8bfe854f1fdc99a83b10ba624fc02187891752101429b9647021238949a9805b162e036414f85c12b661a3c6d3922d1a9e11944b68b331e96267c03487b1105e022c2a5859f03d24c4415382a3294e496c75895b88ba71fdc29b8109080a1ec42a485e505264f321d8c1090fee389429b9647080a4d4c02d8b170762174c3fb8eeb266a1a3c29b81091b4e3894b23840526a6016c91686732b660a7c357894712062ffa388c1090fee14dc3d885490bca0a4c3eb45d382121fdc71285372c8e10149a9805b162e174c1d8c0652b1a036449b83b12c69174e3fb93350d1e14dc0848da71c4a591c202935300b619cc2e98645afb22ffa150c4f5054213da25dc6b10dc643ec75c894d164a2c7c7a58d9f12da576a202c7f71c4a04244378163266a14dc6d3885f17fa2c5c34786732c8e20bc2488be1076a101425d854901b2054cbdb805b0176010c83986b10dc603b486681b7128e227c97f85dd056e08f468483ab149637344a98eb8897704243fb85370f623894b6793cd11b241e2202c945076258d406c8159017606dc20d43b5aa5a4e021d8d5c50b39058e0c4805700b504263fb93350d1e2ea429b87b11c4a0ed443783b1008610141148203040204242008e8126de12ec4a281632bca1cc40aa841b030a06f225dc5d9160d10161d887f7076a2ff499a868f0ce614dc75b917287631fdc71283b510de14dc77a83b1080a227cb2b91732d9e42a427580e30a925eda1d8c7f71c4a0ed4426886f10be14dcb238ef5080a45cc071905f0caa251c0c0849112fa0ec424e952d25fd1246aee82ce880b1fdc71283b510de4cd434785370f6208a41318ea9080a4bfc9b784eb29f6075446b88db16fe12ec27b43b58fee4cd434780470a6e591c3d88e250bca0ed443488551ba23a6c32a80e301b219140c189330e223bd48aa840512b2577c24884f68e231fdc99a8e25076a374429b96471d36195433980e32c110ed63fb93350d1e011c2f28ba90a6e591c3d88e250e2208a46aa893b2e5620944cf80e30caa015c0c38181071a02ec3ea83b504a24ed427b84028bcb2ea429b87f71c4a129cb1a85e52aed35563fb85370f6208a4b238e2526a6563432a95b32c6a020a388c7f7266a1a3c29b96470f62389438891731aaa4d4cac68db29aab1fdc71288250fa92c1e62597cf182913768cf948a82c73e0c3fb95d7035a06cc97d832b08ca21e43ec85490a6e1ec4712882f17524cd441289830ce61a3c2af88bd10be2ff443788d711b6058c1588eef1e0619546a7864509ba13ec6e680ff1aaa34ec5834f03831a2d4cb014eefaac2020c7774ef58fee5fd429b96470fee1ec4712825d04c61c4499a868f008e3bbc07180831fda01a2777c4bb07193b661db8f8c9daf0fdc9a84ecd84461fe48934ecb96963142764c89711f53b160dc97309c371934328853301b201a2156c045055a596c12b84eb01aa37a24bbc34f0532021a483c34f09e636e497481ad2a591776339868f0d16177463a8c131a8631bc29b90d7291a25da2eecc6d18d2304c7688c651326435c5fc948d0fba30bc624834f14ee021c44f90aa829f3b0470d84311c5245b41c0890d120e0d6c350869f1eee05ac2ee814e94ef31c468e8ac30e9e31d221dcacb164a2ccc8128749129a254453b85b108753ae663b8ac518513adea459603010e43aa6d7c85f1a1e1fd411897669b071fd48d0889f2ff535fe1178dd11fea53d25d0c3c326a22bfea8296f694fb360c5a1409b8136106a491caff09d51b4e36988971c411e8e0f283ef087a122427a899d2ee91d5e01a948a8e8f51a49a8473d879e11cc39a8e550e7a522a39acb39137e522c3a384c289ab26441a388db30050a164c888a326e104e609c828489a72644021849709321254269975b09d631c40f284d9114a184461188ff07aa1f7478184d303c6125c24c84eb0c2213646d78b7b19de21bc67088a51b62125463881e518460f5426a84cf0eae2e1c1c58c590f46059461f44d3891e321c24a8c7106be125c24c84eb0c22229449e8ccb2eb611944c887710ee61cd4269933b0dda1a345c1886f1b62308c65e8f3907aa238a39ac497093213ac26680571b5d134e24b849909d6229430889912eb61dc471d8cef0ee619cc2478c87092a24f42698c3f1b720d3c8d38c5917421cd2269c93d092e1264275861113225d6c3b888a51c761dcc24a8c71091e35fc2e683d30ce6321c67786fb14fa062c62c838d09a6248a6bfc49518e20f4c24b849909d618444c8975b0ee619cc452928f11ed29f633983690d221cd22d0c6190d16265c375877502ba24d4a78865103c64cc403485a114f91e8e10b885319d61e8c49f8adb190e36dc6bf41958c321a2ca5d975b12ae1dcc1a681dd032a13aa116c8010a6e1a2c30c8eb50af208b402346539ba2037c3294eb58d16285a757c20f2ca613aa74fc0dd165d3a762bf86bb0d3d398e1fe90508dcb0fac30b861129f6)) (q (ReplayFast.packedGroup 6 0x22b63a78c388f23151c6f245e587d653ec278974303565422273c3c302fa139c2f28ca7141e32543c88c3907ce0f4c60e8c6b01c21a346ec978f25d60bec99091c72676405c309976c8f2305f427385e5194e22b463583d50f2122b6705817d09ce17946538a0f192a0f0c04386e90a5a34441108255071622b46da97a12cc20d0c9ce48ad82fa139c2f28ca726be307470395a1115a4f4a705c4e70bca1a2c6534e0782fa139c2f28ca7141e32541e18ded183a0f541f38c6b18721a2c083c0870dd21b946f6899d23f21dac0ee8e07099e14b412a8107077d14b62968bea9c0f021c1a784f329f651e4a6f4ded83ca1a3436691c71801283e1f183e518721e469af8c1c8c8b1e448e345e582fa179463583cf07aa191464a45e582fa17942488ded1992283c1f38c392f96332c3a7928a941f30740be84e70bca12446f68cc90c5e14945078e26973349344e78b989bdb1794273817d1bda0f9c61c8d43199e26741a786e527a61f743f088ff122e332a6f6cded277e30e26f6cc1d0bca02e40be45e589ce05f41e18c9507c60f9461c8c1d196e19dc3a38cc90bca17c466744e789ce37b461c8cc90fde369a6f6c4e718720f8c64a83e7183a331c0be83c3141e3d745bf8ca6941f283c61c4dc596de32da273c17d09ce381c63544e782fa37b46648cc71b8a329c34084e7192a0f9460e94692c19139e1179449198e5f2c2738ccb1cea333a6f6c17d078637b43ee87e11996381c63585a51db2431a703c3cf07aa325405c8c1c9bdb331c6e28f5d194d37160be8cc7078612ec60e868707ca0f5464a8c6b05d633246e28ccf1bda3c4c6654ded810a4fc26e2c17d097630741ea8c6b05d6331c34388c32b0512ee05c846b8d1e11ac5d2417d98a60f6c1ef83c907c230e460e817d097631ac64a89491b671f746d3c03527a525263478125129239aa6aac68f100e3aba4a4c1d91c8d12ee1ed8c95079231ac1e183df18720f8460e817d129200146408489206e332cbf58ccf0fca37346fb868d0a4a12ec664883f1a9f1e6c1ba894e929307945988d4f1292481c4ca93c09a9f1a340f28d4f199614947ee8125210a33246678069096a0d247618cd29a9f097457ac68d03ca01143ff8125210a399c034494980861bfcbad8cd312d225b423297eb199e220498b8cca82fb329c1e48c6b07be30e41ed8c95196e19dc57a8cc71292332c0098c81000a2cc49e987dd273e383c0be8cd295eb32dc33b83e1183a0f2463583df18720f6c64a83c315ea333c9e98d1d2b425f2c6654af595ea0d3c4ce94fb2d2226e268dc34f1af1252668d8cb7194e0f2463583df18720f6c64a8949198e15846a78ccd0efe2ffc5928b331f422544ab58ccf083a334c1a789932fad353e6638cb70cee353c7f38f8b1e264f4c68e851719921f744638cce9a9f2c947ca894319012ffe0218fe713ae0dbc5ee4b6f98722fe460e8b6f07860f8c1ef8c9518a62dfc6538d3d141f1f743f88a0f199d2dfe3478dd8960f32dc5838c3907c62dbe3a9847b194e1fa40848cca960f32dc4008b070ea6285c8468ca6960f0f6c1e783e518a631ac60e822f1d3e54ba50bccb729161d4c3398035142e329a4acccb71002240447b831f0bee13ac0dd89592eb6227c663803519964f4c3f48c39069e325473e8ed11eca314c7038c1c92b3200448088f7063e17dc27581af03761bfc43c804319a63ddc20e8959192a10c46298f15135f562cacf495989ea0f0c3a98fb7194d235e1fd88052b0922b633f8cb68f631a043438ca71802307225dc77719920dee4029334833f17dc12e88ad2eae0f020b5c16b07b6349c9ae948b1992332c08484ba82d7010c46b8cd3080e12c488b816f1f4e107c1ed8ed51bd60544260830b09864a7ca45847b0f6225645dd940b0fd21d4c6648ccb0212329a0a8c41f06b229b45358a4114b60dec20893f70622067c052816b02a1256602188d719a6101c258911702de37ac76a8fa7083e0f6c94f87b112b229ac26085e30616281c5198bbb067a19fc02781ce92b3107c1ac8a3f14b60dec20893f702360c445cf416f883e0d641ed8b3316622ce45208a5b137e3b9c1bd847b08224fdc2618b6f098209fc0b78305032602946f648d7999e0f6c4ac87b1198e2644bad8cb708f61f7446b8619068a08dc61c87e9199525666678959037e0f6ca4586730f62331c4c88dc492b3107c1ed847b0fba24cc668800514d6132419788d7196d254e4998cd091af0f6c73e948b198e19cc33f8991183a186474a88ff114e5d6c8ef84ea904f1d4c6534825994e410c60e47d7935e28323d8ce7d196d1cc63f08cc88e231a14322c039183917963f58e0a8ba724f42a9d3d308f60f6c1f28c53183a4d7c25dcca7092319dc65b44059a7a329a1ecccc9127a33a2153c109196a30ac3428bfe85430ff4068813a82c7260c0b1429d8d52522a148d3e51921058e3fb8163045e0a9496b972f2c0d058eafc9381093206b40db87f70fa6152419c825702123bac49e81631a1224cc14885350aa2154c14e80d10df61db4b35429186721fdcafc9381036e06b424c810902c6342402287b1052258b40a1416389321aa41ec948a82131fdc7128537105e2ea499a86730d1e04246d38b17054e21547be84050ba6036402d816308ca24ec02184ba82c7174c20287f71c4a04241538f7d02c6) (q (ReplayFast.packedGroup 6 0x267423d948b0ce6185c3ba97230ee6015c00a461789ca01fc0f181dd10de54b472344e5933a01fc0cb8c53066230e41ef86470fd2332ca9681dd09ca4a0ca4544e589ca33441988c390c8e1fbc66486170d6218644ce89588c8f065c629833118720f7c30c899d1c5a3a0c6698673032a5fe465386851839185e0cb8c53066230e41ef8619133a5db460e86171c5a3a0c6698685032a329a30bc619133a5db460e83311872065c6298e250b43410c65344e5832e314c1988c3907be18644ce84e529e2258cbb68453183a168465386851d0643743ee829f199113960cb8c53066230e41ef8619133a1bac6fa8ca7069a24043ee84911d050ce61a788dc852f0d5c94b417f8c32191a03fc17f00fe333c19c82971bb6371214bccc900fe333c0b28c3906720a5c66884e700fe333c4ce817f032e314c86e811519a6600c65b83470cfe123c27b433980fe333c30c841d052e3344273807f199e267419c882f00ae1394664886f03c62a1a272c07f199e13940b28c3889cb0a5c66884e7032e314c3f78217233a2c944a7448f83ca307219cc07f199e0a5c66884e7133a05fc47b88fd0fba0d1cc018eee852f01fc66782971992217c40091e4852f05fc03f8ccf052e267424784e506721d7c47884f689cb123c03f8ccf133a05fc71d896316f6078c27a84f70eea0f0c1a7867321ba30e2247c07f199e26740cb8c53169e1bbc30b88652ee623f43ee834f09ca30e43ba83df1cdd0a5e4ce8297169e1bbc30b88650ee2139447e4297933a0a5c19c8b7b11e2427a19cc617133a47946c888f528490a5e4ce8e3b12c64c145bd407f80fe334449c829700fe33444cd848f032e314c1ef83e118723074228976c852f2dbc03f8cd10ac63a6c1f88c6b04de36d403f8cd11336230c0cb8c530d3238c43f295a1169e3adc665829706713a6e137819718a636d403f8cd1133605fc0548e9b1c6231ac73596b51de93a6e03f856319a138c66408359199a230c861847d232236746968eb116662cc420e8a4114b60de469396b09b6b01fc435c93519a101fe03f817f10d6334a247c48f19a236d4669807f89ce01fa6dac48f19a205fc435c9953006136e27388c31a5a36d472e8ccb04b630e2247c933032e314c26d8c6b079205fc6698e311d52266c24784f703c61d9c034896310d639aa718c8c309b63a6c0cb8c5318d60f244cd817f1d52123c71880a9052e0ce477acd2d19953a6e0cb80431272499226dc19718a6136c60e83e11d3630e43f889331ddf38b46694e9b82fe0fc430980a993362d3c87384f303c602a226dc17f07e6079430990e682ff065c629817f02fa0f241ef83e119a231ac61c8c1d133653ec228860d2ed911464cd86eb0de237d43778451259d05fe26d8e9b02fe334c03fc8c300fd136e77a817f19a6136c7774ef582fe334c4ce8eef999e01fe6968ccb199e38b472e948b0fba568461c8673142e01fcaae86a889b7136c73688fe9d6f230c4cd8d2d199638b472e948b2b4230e433991a700fe1aa2758c0650dde258c6e88e6a9d53184c5a74e9b8c32333a247c6ef0b8e258a245c48b2d5105fe26d8465032e314c24a848f0932125cbad8ff9190213ac4998c6b132a065c629804319a205fc5259511074e08f43068db511fe1f74741867327c22f226dacccf1cba34b423d8c3919960ce4ad044db863a136c6da84990c1a13aa6daccd309b618646678e9b032e314c6968ccb1b6a5ad46358109196e5a146534e9b89b61864718d5a11c59136e26d8ccf1c6239ae6938cc89c63136c6da8349142d36d66678b6f9cba30e23e7c0052f19136e26d831d2eb632dc669834f1872065c6298b6f022a332226dc34f1872136426d819718a61dcc33990fc8e234d8460e4197832e139c7358c390e2238c466547118f9e333c4ce871119a6227c3958db5068e4da4c014db58f9e333c3888cd3113e065c6da87309cd71f3c667899d0e22228c669473189ce11ea388c19709ce1c446358e2d0f9e333c37283eb133a1f743988c390fd21fbc6658cc90eb627bc1da891789266012398c7cf199e0d3c6da891719961d3c39847118f9e333c0cb84e7072a522c71686730e22329c7128c392e520cc443780851c8f33243f08cca9c4b1fa43f78ccb02123322705c34f07ee13ca703c84713553796b97948a9b6b1f743e79055199d34e62738e2c9533230c54c95a08f9f065c3e78cc909ce34b4665847b15331fc461c880f87ee34e23e7c1970b87139c693419799a2065c2b1c93319a5065e66885c31992203c3e7828712ca4b4c4078cd10f9e0a1c63585c31992113c3888ca70ac6065c60e480f99a21f3c1438c6b0b8633242278ccf2ede3074955838b07aa0fdc61c97ff02621aa23e7ccd10b8633244cd844f101e258c0fe8df5194e0bd411582250922350c667976f153231ac1f586e51ae2480448083bd0f9e4b82407c5c3199224d44ad82fd101e333c4388d430b9619cc248864d194d203e17e85c32ede203c54c96cd264231ac1f588989533082449a8ccd0b8633243bc844f2ede24e49ad8c1d19020f544078c39153235249608cb695331fbc56990dd0f3620bc31a86a8901f113c8fb822b101d170e4cd844f26b6170c118822f1bea260461c976903c6217cafa8ccf07862a622e1c44f25560e2c2e183f707f2329c61c85c5183926060348df51301) (ReplayFast.packedGroup 6 0x32040b5962918a507f608495a11a723342040d35b0b86334203fcca70212332400a8c9518d60f3c03f87fb010101fe00a8c9518d60f3c65381091992020465380730c32057466881fd00fe334c4c8889f11ee255c17c88fe83fb00546538c9518d60f3c0e0c1091992398461c41978c32264414140819a4e333a03fc01518d6358c03f8015192a0f3c65b804316d2522c7c98661183a4d7c62995e7163101fe00a8c95021233241e78cb700862da472a8e2d166237347c98c1d26be314c1ab8ba70f2a34ea039c015192a010c37f8081196e065c03f8cd3240e01cc27381fd19961fec5838cc90ea63e4c6c28ca7183a30e49af8aa718a65d640b584312fb232046b18943038256e20fec19700e6005403f81fd19a50c960d08bea83fb139c64a8e2d0fc21142039c015192a065c1928c6b00e607d61e183e307b60f9461c8c530be23072039c1f519a2005464a807f19a6065c65b80730dfe010c33b867f194e307449c81fd19023b540b58b3918a626fc5078d76864b334400a8c9500fe334c0cb8cb700e61bfc0218395079e0c9433b867f194e307449c81fd206245846bb4325802a32541e781f580fe3824669407faeb6065c4c88619046e332cbef8c390fd2005464a807f2eb632dc0408015192a24cc49f8cd11902139c0b58c5313f630e441384e71c4a11ea0cbc19719a65d6c667807303ea136c66841f58ac6065e0fa8ccb196e333c3f28197080a005464a86ff008607f434586f90c9a332428b8e2b199a250c640816b08f60ad65078c5283eb005464a8081056a065c66881f5199d0ad61e783e307b631ac61c85a518a507d665b87531a4e329ca308cc8832f333c65b84e70ea638b46968ca72b422ea4665417d91f21d7447d4081837602040468739002a32540be8ccf010201cc2508c6b079e065c61c8e6b002a3254afc8ccb0fca174a0cbc015192a5ba4667417d810205f44bf84a118d61864bef8237187251fc665417d810202340fa4081837601cc00a8c952eb62fc480a84ad196e17cc0408ccf02fa33240cb82b505db361461c42b5802a154c64a41978fde1f8461c82ed1995020603988c301023bbc3f895a10fca30e4b5a8cca8103005464a83c309ce0f8c1ed8cd11872314c224838b141e08bc65386772b0501ce2fb819700e6334cbad88a7116a0204665419f8e623342040cccf0fca005464a8cb7173a154c61c407f9a6631aa039c0731872005464a83e308f61fc43f7848e80e7005464a807310f21bfc0218081190225a488b8b39137e01fc66884e71c5a108489484c1105e0cbc4658315199d01fe00a8c95010232040b58c5312ca067c49a8e5300fd067e43c80430dfe005464a808112d22ccc7a38f4b190205ac6298cc9033e31ac2d283ed19961f84994823d0771067e6648015192a05ac6298395079e4574a458d3301da19ccad087e1199654b45e481af07f62712040c015010231ac6b18325033e21ac3ee86ff10f2005464a896f167226fc5998a41079e522c2868ccb112e185cad0419f80e6020463586ff10f2005464a8d6312de2ccc19287dd167226fc5988aed1b9a29041e785f7199a067c49c8cd12916185c6648de72b423c043bc881d2a5a107415a85868c2f1ed41e78b690f121684629960d2e5d16862188bab06ae1ab2192c0151a6632520cfc015192a0f3c4b28ccb116e230418f83251a66005464a887900861f846648939062a3344417886f1cb234ec3588c53153e05ec4be408192ca24e466884e708f6067c03f8081245e2632040c25d010254b20cfc50d033e332a286c4e7002a325469687e1091f333c228cb07199110ce7328cca80ff481c995407392f6334c43c86ff002a325439d804316d225a45988dcd15da01fc4cb8cd109ce38b40be8cc90fc210cc665889700e633341ff894f196e359c2d48753180505f600a8b07192901fe4bd87550eb217dc00a8c95196e481c4c688bf00fe11ec3a995a11a1a329a03fc3cf07c60f94247401580fe05f430b8014832f0cacba54015802a333c228807f02fa17dc0cb8c53196e481c4c688bf0a1a349c72e948b0ea6332461c867306f6329a286c3c907be0f84247cc6b18721d7c60e445182fa0054667807f2eb632dc45a8ccb0fca1144388807f02fa5d6c45a8ccb002a333c18f8987132a0794bf184f918d60ff49538c3888a301fc0be975b063e261c4ca819718a60f0c1f0848f09f105f60cb845119a614340be89528a1b00546678ef508a2334c4ca8015199e01fc0cb8c53116622d445484eb26b62c1466681dd19a20d64213883309ce0174a4580bd1a4e19cc664876f23de143450b452187e64d8a228c4510d323342228c6ef002a333c0cb8c5308a2079460e83e10b4236448218ca70a4239aa2d0c19718a611440f28c1d0dd61682228c015199e23645b7819718a6237437584511049237646c899b2c5a1dba46cc99b0dde259400a807f032e314c1e483df07c231ac61c8c1d278211446c887710c1213aca7d88bf0ebf09749e846ef832e314c34c8cd113361bbc1ef83e1187230740f2845125491bbe34c8cd1002a38b4a4595a10ce63a946e84699802a333c2738d390fca56846658109104e32da272c6a91c11005603f84e50c8e0054668464791b2236c4ce886516f62d3c37881e309ee1dc430bc32b037617dc275401589ce01fc27288d911b6))))) (q (q (q (ReplayFast.packedGroup 6 0x5ee62d896b0bbe24f40bd85ed28b1069e6288c4d12d60f9460885df2206342400a8bdb0646318449f8c4b20fe069c56f8dcd212649fcb17882f00ea3edc62741a787ca30441918c61127e312c1378395034e061e40396531322061a0d3cc5b0efe010c68c8c5d2c5e4c0482387c5286a41246b28b251656175418384b7097e0af44eb8a1f27a6103c38b8663034d0c8e62d80db166639447a380450d220c8c29e8af90bdb3174980800086471c5402190b3124e22e20bdcc4d12d60f9460885df220634241e1893d28b225bc628812d008a2a9c30c8691248a15e46cb87230bda17d4b0883230d5e1db40bd8eaf00d2313c29a86772cc525be6288bad18aa12cc62789530a233edc29b868f0a2125ae62f83db19411f1e3f287c6904f31dc965894c8ac3580c561948b14ee0f5461144bd9a0225945b3893d0ac2005446185b3097a583a2d9cb7116ea2d84b778b64897b3404b3996bd0086209c9f28ed102e22b243a58749291612f44a88b25163e35647f38a7113ba4e1c34f8a850b6614048c4495998be1adc62a4953a9163c4c1ed8c5691eb441431280ad23d2276c50886a091bb00d4c0448d99a2e5962465cdcd127a005483f8d99190628bc62a48bf9e26308a45bd31320ca320a456cf6518de228e7898c7090d7315c7898c5890533c4c66b4827a2761c04878482585da32623d8c8072c991e0640380450d2249123bec99111451d7e4d68a368ebb1fa479f4759abfe11ea3a3d64b08f512ae4da8afc893f0f9461543b79e2633ba0e9c8a709d5061e022880707ea24f430c86912eb6365c3b9876b0af2061c2e48d550df5027e44f92bc80bf1f743f48c332ca6011423286910d1e19cc04f81d318f6127c651860f192e269c6498c910fba0edc29e87bd0ae625bc28b8b331fce24e402f43b799460a46021905683a70a9462687dd2ca61a4464b868f192219cc20384ab05223cd20a0cc930d1e324430e8691192e269c3ee83f517da326c1528c4d0086022c0a084650bae12746518c7b20ae1ef43dc863082830fd41dd40eb808a1d0cb2982a5076e1d6412a8747221a050c0a081d301d51d1e08187468eb3011415783bf27a2088c3a3c09f209e51021dbd653008a546404f910d0c1e1d841db85770a1e0abc11194408e871a3c99a429187b60f0c68391030e86177c49e8c971266328485a82908e871f7412e8a52852324f400a83db192e440c0228c93134e0a4449f907e852318941e1804312a23dbc59281bf1ca2368c1aa87b901da2ffc0a1868f05211cd63f0828318ad1cc6a4587312a4e3132398c3db291a305a388ca2b09f11bbe5a989628afb1df42be46b98e0a246485646b5927a0052356c0dd2f0d1a6640e8bb510350afe4b582be8c2f4c04a9c8c550ba71c142a991568b8732443598c96864314f42a142518642094420d45b98b9a51e22c3c0411925158e312953d0cd5154e6e6906483632dac0d8841a8a87362c5a544e999ae4ffc65641f5804a009c1c041c18b0615fc5e7416b94522a1415f84df103d01ce1de8ed325c1005600a8c81127207d200ac073192a05ac62981c119a213a41e183cf07c60f946358c39183a150c2a98ee3002a00d49e987dd2c1a005401a8cc92b423c4c7ba93f11995154e0398c95002a05ac629850d00ca00d41178cc927a63c4cad08ccb16f64fc22a1c01500e600d464a816b18a65a5466493d31e261f7404a8cca8a1b3fd4bb286b889d307046688073192a0054663816b18a6522c3408687194e307425d8ba518721ad46c28cc889cf0fbc7fa97652ebd07060398c95038211b400a8cc70086139c26dc4210e8625b439a90ac856b510497042838d1e47ba0e0c28319a5067e1ae89ac80e70704665819f18a60ad426d807307be30e412e93d30fba4c5c27494fb26de568226dc2b5033e314c7708c6a89231f1c3e587810a8507060e08cd112721242256c0351a3912462488cc9033e314c00a84ad006a36f41e483df07c231ac61c8c1d1292201c41444ad892233243f08e2689230a0c2488ca7038233440cf8c810f6a005466380430bb2201449a8f5d0fca333c4cc885f069e574403698131c460cac5a780691bc6258a248c1c119a20ad468e859b199d114621e8391071a0fdc11a419f833e005401a81f508a231ac01c8ac5183911462288a99199e266422787dd002a0fac04a8c391c4a1fbcae88cc910be123e3ad898b12c5067e00a8cc7033e113c3d893d288a3332c22887e5199d114666587e10fd222b4664443387d60ee2202c0431b7a1f841e18e5b28690bb601a8f12856b005401a4283926607d666881c189ce01ce3ab801580e632dc33b81c11186560c0fa8c5300e632dc33b8015192a0a0c1e183e30e8e30e20fac073196e005442e8c9483830a0c00a8ccf038231ac0fa8c948507522c2488072838301cc24880151eca325203fc68d07de3762039c07f1996329c0398ccf0fca07040cf41a18342386a0e0c015192a24e4640816b056a34b2040c80527f101ce653868b0c32020466488010a6e15e40398e2518723434022933b045a218c2dc407380e605740cf408180e6329c0ae8cd109ce10cc03fcca700e632dc03f808102ba334427381c11f2630740fec3f52bd907060408073194e057466884e70381020603f8ca70212332400a8c95199e02040fe82ed002a32543ff825d1272) (ReplayFast.packedGroup 6 0x1a544a346f78d2a1bea36fc6950ded006e34a801a82c31a540b0459d8d2a167200ac6df00291b8e37180148dcf1b9c00a415782ae00520adc15b0029163e2c780148e4f1c9c00a47238e46005236ec6dd00291b6e36d80148db31b6400a46d78dae00522c5c58b002924de49b8014928b251400a49419282005233ac6b30ce928be0128bc285b30b645db47e38c4a1f8a501c1f5160523ae2398bd291d323a447543a59afa0e9214bc3c9052d1b4e42686d2878f0f1cbd3490787ee241a271c68f1405012e271804a84a702241294919923238d2515c91b2521146e8d5851a94530fccbba403f8ffe00fa50bcd032b91284602194528d731adc35c4a0f8c3e2a2a4bbc80712ed27ee2148d2a879b0f3490b410787ee041a107c68f041d26e64ce89b881cb101c07249f18ff629924f5c06524c1118e31284629047010c411491d923a2e3a4e2c043206101c63458070931b200c95145ad8b5a419a4c3c61f1d39245648d8de091cf023448a46e1804a1b822b7c8e70add25fe4ca8f0a8be30fbc2f8497d923640824bdc1391c7925be0138ba2927b266c90f40fd900a03f208fc7ff023d24163ff965a9207009c5cd48cb80522e4a286c3ef0a19058e2f681628a4353ec29041258d1e049245cc7fb1d4d22be3ff91a4909f1ffcbda483d93262f32412c91d1f490f161e2931c8273264409c47cf87d6542238bc8a12ff91abe1f691f08cc7015cab842c98fee0b2230bc99b13e117b63ff89028abb1a2c84244c5900a557225fc3f71209129e3fb84a680331a2c00c403b8d1a00ea25bc8072ca50d060338340863b227c97f42e985d22ad20ebc93b03ad09662959004825b34248818c4d07c2305c64f8c9304b2011418085df0fca0f0c9e4945923760ee4232831d1fb60ac40968805002a2f2c64c43bf9a7a3242181c3010bbe32743bf83030fca313488180431a120e541e18c93096e3da456f8ae3166a34741df945916be420495a81a50cb244ac53144b78602177c3f28d1d1a12440c6268c93193a0c0c18085df16ba09bc1ca83c3077e516432f8fd50a7e196c32f8f0906ba0d6c207c9b125d90efe12c93c8860331341f08c1700b2440c68483c301d701143488d9701d5069ea9692bc81d70974022855c80b3440c68483c3034e0f6c1f08c1700b2326c0758141808a1ffc20740eb9a12440c0d383db00b2326c12e83e1182e010c95e889f2a5a324c4d3945927a212dc1df896a80bf1abc00a4059806a51a48818d09034e0f6c1f08c170602096412a805902063f2ca208547006a011425f860f0ae614acb5c4059834e0f6c01a84bf00b2069c8818d0907b60f8460b83c30116011488680351e264f4c64c805f0775016618091031a12096402c81a707b600d425f91031a12069c1ed83e1182e0f0c01a8f1327a632640a080ea877f119424e86168603069c1ed91031a120f8460b89a71926010c1e184c52ca60c041df84650bda175c2759459096e12744b586178f9e31ea2f6c3c31a12440c0d383db07c2305c18083bf098a011401a808b221a17b402f93d28bdb069c1ed882486031314b298045055e00d40818fcb0c1e5ae402282232882151c18044c5806a12fe68e8c9e834f440c68483c3189a31541f28c11006a314426284bf008a15740d385de8abb1ffc9d6840f2b46470a262d1031a1209742ef8c4d07ca304401a81a7834e5e9225fc4bf0bbe19ec1ed8f1318ae177c1ed83e51822440c40281a70e86317473a8c4e897f34241ed83e51822040c88183c3275912de8818d0907860f6c25b95ed193512de68483db07c2305c01a91030786070c3478c912d72040c69e81410385072629580d1211d070e40381c3006a03acb5c41c3900e594c0228d970c322a9c4cb84b709d5069e6849103100e594c02285df0786069c0e181c91b2e18645538997242a12de2fa85f311ee45c4b08876b109e2e1a0e4cd092206069c2ef81c31266516449c8c5118aa444c5d68c4d008a201c0218c4b03ee11b45998b371ca22b3c7898c570a22313c82b91b70a7a03b42bb8d2f0bf641a20e1c1c3126631820e1cc510d1e313c30e8c4d0d223154048867316a2043c46180431a120e5449a8c5b21024c7c78491db16662cdc0568fe71ca22b3c87a8f13039214fc49c8c4b06ca26a44d289eb13ba03e4066956f0386190c3629066834f069c0bd893b28b2313425f8c4b096e11b47658014834f05ec49d9459189a25ac6849103100e594c2ef826f034e31540af895318a221347db84b3189d12fe4a1817a896f25040bd440f84ba3ab47339295206d0c8e49d817a834f0c8c6849103189a0f94608817b07862cc459c8dcd137e01143488d97242a24ec3068c4d07ca30443489103008a05ec4b59459034e43e44a18c4d189641fc852846d21261ac4417876b0eda26840df88fb065e1312191cd09220631341f28c1107860c8c0228691034e365c2ae9214864705ec62683e5182234241e188af094640320d3c807100a45aa0bdc1a702f600544b585df081e31445d68322881f05ec00a8c4d12d60f9460885df0086103ca2c896f0c2d103e00a895918b624fc4658aa5214a2c7c5388c4b18aa00543bf8b51008631445ed80911b46559c5bc86a10a7e0d9441d883d05150c8e62a9539127e232c55293d30f7a368a0d3c17b189a0f9460891031a12069ca9c81871dd9)) (q (ReplayFast.packedGroup 6 0xcbc9a0423b8b62315c11d817b01ee0424627928d0ff20f0c5f68d08847730b407b823a8b63349c0bd80f70786342488185ed206d151607b873b064701643ab40f98baa18942a28a8313e603e48f486a0845b010c742417b845a24d40bd422d8646186a0bdc22d02f616c2332cd2718b905ee07b893302f5186e11685b198ae399462c422d98b203dc2d8893b127e186c499817b0cca313c10ec21d2f36595210ec22d1d6a218c10e466581ee317c83f8c4d1276316c3bf86b500860c0423d90730fd230b479e81871821186e07b8c5500b2522c79a892b0a22313a2d8c0f718ba24cc2d8893b18b516c662c880b02f634b21dacd3d18a10c8e07b8322860f34f462740f7860e2eb41838c550b6231741da80430d6a522c68e93d307864b7c8808c590fba58cc0228ecd021231440488c4f0d66186c07b8665115207648bd87d3211e14f4afd40f7860e0ed42d88c5518ba347462c93d32c66522c4b2810916ce313c0488c5118920f5425886b518b603dc49f8c4a8c37239c25385f39d56186a254c59f09d502963c387851b4a2a3477f8f25130e257405288ca81ef1acc02180f70f0a1e1c254814d01ea1a846ca835489531acc5a889a51352277453f84a91b4a2a3477f89e5019912a65528ac91b461c0c28440f786be1acc0218aab13aa158c4eb8aa515922a5c07b8abb13ca12a22d8c3072cbe16c44c983b507864b7c880834f008a201c74a8f371f1248c417d84f28b6320041da83070b622eb4a4592df220217cc1a788a70e6517ce4008993076a0f0c880834f2a963a54855885f246259e22d8c80113260c1c44f810905aa314462792310ea617cc4c443b5860e294c62e803527a6522c3ee85f307860c1c5298c5d0b62264c24a883d29ce52a427583bb185a06ac6ef4307876a12544828c5d060e4c5c4bf8c2d0fe252a423d4307876a241468c8306920b26541da8495129616c424c8c2d1e6652a460889051aa1252e4828995076a12542d88499185a13ac62883472fc63044a549360920b26541da84950b62126461687e918b23a043958b7289330fc41a79151129613e21dac499076a1df461643b5876a126426c847b132a1fa462c8619046e5d6c15b44d9a5be5fac8804499950a317435a89650fba3464b1987f1127624cc6168c5b18be0424b028c4f18a22d9cbde86bd0cee1d4c7f4890525be0d0c28b97e12a7e4e5424bd17b09d50ed624b8499246229dc96f847b076a3464b1988b327010ed63ee84972eb648c424c89951276229430888ff11ee13641a7834d0ee230b45c387e9076a316253bc4972eb629da542ca8508f631441a1975b22024b7c4ca875f1a7a0d240cc8c4e950b11ec1a1975b25be29debf092308bdf17bcbad4343a202265424b83430ebd0c1e62893d30cfe3044183897e94a700d446193d329161f743f88d190786248e5f68c2c920b5d6c24b899506861d7c48283fd10f52416bad8497132a13e40f2887b9f2630423afc3c3250e4b7a2f9c0591be20f0c4c985f325be44041a78667124517ce24a85b102660eea2d8c4951326023445285b1300617a42f9803527a6522c3ee88ff069e1f4c10287e918b116c64528bf286770da41f08929000a30a2181c93b06d2010c56f847b27a64d7409683df07c208141818f07060e08f46928c24860711ec1e4893318ee259474c893b06d211ec5fd83c9127e318c1ef820526ba04b456f842706050c1e33991511e6613ac01a81e5132a5c8c2ab43038d6a010c41990af0efe21ec6929049164a359411e830713ae0ae415e8f070c5618b419d8b550ebd0c0630f927524fd0ab63fd97f48473098cbfa421f919e16c4469410d992619ccb8580350cfe042430c8c1726d601144a385790a66070c99d806903c200ec06f8e2f0eda06e4bac810d068a08e448241c3a6d6152c02286192e6a0d2c15682fd043e23ec06a8de92a5904b664980591a12440c1808c9b189a0f8460b812d0606010c1e18807008a4dac34886190af249142fa85472182070cb088517030e328c53b8a53150a083c99d9308950b5c2c6488b0d1241294e348804514a615e253bcc170c321a4402288070af21c54529c6752e1625ac03493d30a6a1f8464c496b83c21b743b646758d22083c36b9308860714f49b5412d989a0f8460b91031a120c0402c83c3060604b46498691008a365c2758c9b193e1f944b58a530cea14dc1df4a6596463d24a694a539936327c3f2862529361ad429b8ca3126e570a4b5c60d1936327c3f28579100a19d4312949b0dae193233acc9b19321ddc64f80430cea328c49f893318f63284a87883f0fc72c7c7cb4675993632643bb8c9f0086570c5918adf225624e463d43039a12016462683e1182e1a441e19103008a365c1808c9b193e14f464987e314a625ac2b890050c1a13ac181893b0ce9294e32d8d1c92d70c0464d87e30a6e32643bb8517189a327c021896b1f922b4c4dd8b272a1e31ec49c8ca113aa0dac4a7496b993e20fc418918112d528de7898c9a8fc70c0464d8c9f0fca526a33acca31b42570a2bec7010ce90b6618282d8867f1c543f1420d841a0cfa1e5c14b0af9072e1e581ca851f0fac14746d38fea1b4a483c7fd120d28a62448a28942f018ca3a49718086285a1d9c3b31db10006419800091cf22cc4734947a6be12ea39cc3ef12e11a5634a87388df7) (ReplayFast.packedGroup 6 0x4404146851118920f0c684834310be20bc4138b251ca221bc0ef94ed006a010c0c4908f01da50ccb618d410cd50d0e28884c50562201c3bd8045069e0acc100803518da552c47d89990bf6183c30a8c77212e047c034832703be13c42208c631a82450a146cd0922024b7c15883c3009a201c022834f006a52ac1468f8885631dec403834f06521ccc450811e851b011440396110c1e047c451418b900e0d3c046860f1f7e1cca03ed2df2202011468483c303160d3c403877b1326199c74a82b31e3a42ac03e820125d259e442f95b683174b7c026803525be34240c581df03b25b0488080450786350ca5584c5100a03f403493d30fca31c4136d6d10951062e49986b5009a0514b60910103161774a558223806a350a0c5cc6d0d6a31dc35b80bd2d823124a76861f0d0219047f38b251f2a3e84631894317f505160268c6d189244041e1906b211e19cc34780ed29da5b0c6a086b3045a125c5528c771b4a373439f8efe809b44040228d0907860794348818b028a2e7430980a9009a31e44ca875f09ea0d240c4938308c101364b2826d09b2440468483c3173a062c30980a90d2201140f281451d2201341468bb1100a0964157822320c10a363ff87d8809b44040228691078634240f28faf2d861364b60818b0c2605142ac8e67055e01a406f94ed1a7a5efc3f2822318e21524026426da20234241e1818b0c1a1a440f282b1051a1724bbc826c851b44040228d090d22062c30683c303ca136415884eb051a1ffc12b8575009a14a429580af2d1d0a368808d090d22062c1e181e509b22e7430980a905625b04638826d17621f9458b828c856301143ed418ba5be13645ce9101008a342434881e507860d0ca4882b103161f6e0448fae831701143488e9103ca5afc348804503ca05145cd80e70ee6062c4cd85c904da2ec458b8fa28b931a440f2804504ae15240268fae85631a4402281e5028a3a441588c710ffe5b4473385770af23ebc5d197591d8a2bd40c585c90dee2ad21a1d2df1a120d0cbad92b885631a4402281e5028a0ac41a48ba30fb6201497b8577055e15e403482230a1e03425d1c99b1bea1dd2158c2b109f220144cd87da973b1a441e19101008a34240f28e91036e3eba5cdc691008a039c2bb85710316192c402801d1ae9136696f91011a1213647ee936b1a6e1dea24bd46925be440468483c3092e17ac1a7877b0c1e185479b811f169e08041938060892f2e6c28b92df008653b48808d0907862e74b6080450ae614f487a8e4f1ca202f456594d527a639d40df97bf18e2423c2a596d11d9a129c24b4b9d93320d3c939886516f62d3c7314b9ba5be010ca7691011a120f0c69e8f2512421f7454b8da50a7a393456491b729aa1d2407681bf0bf601148478573173626641a7977d24e52e6e96f9101008a34241e196c12f7e1f942f98ecd18e117aea7696c10cf639d49e987eb295617acb1f8c588bd75b0439d85fb22024b7c022805907863b345cd85f30bd52e6e33d873b008603b45cd83c91a8246dc7288acb1fe61d2449b9096973703b411d911318c246dcac08e5117f62b2c7f989408be7011429582a101f917ae0228ecd100a1cec7d884c52c6a0a847558068813b0114b68851721ea14f42b985f3011617ac04e45f38e7617ca5c9d64b2f7e0f241ea9633097630849698c268bc3189433d804301b653fc51585e123ba352a5bfc10907860f9c5bf8c22971f1b5c37c4b79960e2dbc5bc868b1cda4cd25bcc63716df0da41ef820496072f045814b699a3224c2583c805160e4cd25a9cdcd0676253462f4b0ba7a63464581d48d1606308a583cb0702121d0c339868b29164f4c68c8b032a392c1e4029022960b0f8460d4b0387c234746134743900a1d0a2eec8050bba4cd2549c3e11a59239e4d68a9282931afc0a488e70c7d26be78a8619100226ba0d9c61911fa23dc17b880706a1055e37d872700be055c7e981b307812bf61f7958895f31fd4aac91a095c74f0c4c24ac380ce018c37b491b92361c547bb4ab58db21b740344aa78aee17d49224a9f83ba54b250ec99d0c3220043ad8901143a364254cc6110bee23da19cc99d06712a2e4ce872703ba41ba543c6110e461dc2542c6191f6529fe401899d069e077470f959494ef1864acf4a538a2e3eb24f9c7f5161527763ad958b241109de13b88d2935314ac14f82a183be0a824c1c34b2da50c3e8e3951b0bcd080e8d087f52c2e080caf2806902aa106a123c2471fdd0afe18782be92ff14c43d549799a12235c68a494b9be6020a482c61525e9239e6af8a9691532664aaa45d580ea17544998ce6914f14fc28e892090c72a34555895d06ca0a2a2eac0751b4e1f844998cee8b63327c69a8c9c894324cc49d823b094216942ea808b011a22cc9c085b08bab08ec49d8933094216942ea85b08e2f2644c0145d5905e08ec38b88b509d61fdc7e2852b0a6a1eb411485d48e2f08ec250871724661f4c27587dd2c425cbc9e947178e2e13ac3fb91248e2f20bc3fb8fc525f6152429a87ad04c61756118806901ae5eda250c5d70946260c4bc84a1126624ec2ea461b806a5aaa2f6cc1f045a306a2ead381105e1c5ca3145b180ea4b34722454585aa4d8a11dc17b0a8a315411d8c5d127e312c4c8889f01ee31340cb87fb0c3224cc04f88f711fe317c6848c49105e))) (q (q (ReplayFast.packedGroup 6 0x440496f826f1a124f4c0af899b09c5073601f83c929da073416c8c5f06225b8c136d2df2202011401f83c9047631840548d0907861f744938d192c660c142628ecd04da077c6288fc50a5617cc06880ed27ce2af4373818e862308ec49a91d2860b00fc1e492df22023424b1984c5053d0b6601f83c905b231540e682e1a5be34240f29101007e0f24a7683c30d22314469e8d1904b258ca16cd101007e0f240e696c129da010c96f8d0907861cec34086c71a862544a558b251fce39449e987dd1a323144048809d1f150736a769101007e0f2411d8c61008602a496f810f1a1212c41e1834f05b235e462a868105c2317c3638951163e2ca46cf8acf27a646c43ee81cd18960c1427881bf0ea217ec15888fa860b440468480a925be122c246818a839b254458f8d9f201e2ca45678a5908fa0d7c7599035082221e418888fb139e17ec503875102d20732170c34f1af2315411d8c6113323e7427d86b1037e24e449b8cff18950b66a76803f0792342426c8c550d020b6462f8b4f28d234244cc9101069e388a16cd4ed007e0f2426c8c550d02440411d8c611a120d3c02180a90d8e254458f8b291b3e2b3c9e987dd0122056e4b496190e9102a696f91011a120f0c054815b069e0a82159c6bd150d074e1a78b7b1332074a150c045100e3e2417e82b281fb079407e886c83e7370c26f41c98eee22048ac416b9bee37346a7415b815252ac01f8d0922020f0c1e496c10476056c8b5816b006a4b4a0b5c04503ca1a44a9f8faf2a3206e40b580572a2a55220b5c7ff0ede1db402586132a2a21da0adc0a9007e0f24b19910104765b04684893517f6474c82c815b18aa079434880fd933603f443885c71745056e01f83c9047631845a88043015252ac417873b02b6101c0b580911db505ae5998b31166a3f945468aed1f723bdc6a38f5d1b0235b446788cd233614041708b8b060a07cc2ff8a7305b205aa0adcb51008641cc625847d23223e04ae98b3316622cd42ff86011fca275c5468aed1f723bdc7ae850b1ada233c6b98b8b057a0b62054d101007e0f2411d8c6102b6072442691d51a124b7c7be80a907860d0c3fc80450d225b44766957709d6129c8bd82a08687440468492df03be0f0c12cc04520d6591476690610a9209620e4c15b220200fc1e4823b18c24b7c0548d0923a6047c973415ba5be44040ad874329d9056e01f83c904763184417815b10aa317c62886770686314411d8c611b7e25020adc03f07922d44880823b18c24b7c021882f1a120f0c5fd848302b60724b60890b121a0e6c1b0836307322d8ca7e8b331ca23d1c3e38bf518a219dc336444190de077c22088ee89075b0c33b803f079208ec630834388fa312c1cf8abd12890726880803f079208ec5fd8c6125be010c0548d090786056cb608b6316663f9c7a58e51008a20140e489090efe3164b688ecd18a213ac45e867703b20d0c076917b075e152411e946a86873144402953f211e315404880bd013a190a0e4c04313ae1874b61415b84763184021882f069e217c62f8d691cb22cc43638dcd18aa253c20e8d78828b122c27940a9807e051405440fd86920bfc8d340a981fa059c0ad96c1007e0f541e492df015252442e8882f1a1212c4880812529da1a040e4885518be1b1c9968b1f1652367c5678483201e2aa4889874a839302a496f8d0901fa440409294ed0d02201402281df02b65b0401f83c929220f0c5fd8d1d18b2152c7668c512b0217ac07681c90ae503f60ad96c1007e0f2496f9491220234246e88f7d18be2fec0008c590ff2011426280fd0b3e01a2054c15b22022c1c1e18d09220200fc1e48c5525be07940548bfb1efa0c9e02288050c1a1a4483590f9216102a6a76803f07920f0c684910118aa02a462f92df2922056cb60804310165634193834300d2569430480e686874b7c88084c51a1102a643480a884031c5410043278dfe1c8c100c6bd214502a6046808b16b602a20e9c4531cc5056e417803f2202200c42f886f10c205140ad91011a120d3c01f83c325be0f244dc8c5482b74404684834f007e4b7c1e48c5f1a12077ca48808d011600fc1e18c5103a62cc46e6894d129e4cb4358841d29da05e427884af0aa6056a0e9ce0d1cd21194625938309e105161e4823a80fb264c1a792e915c2074a026c1432d7e1dba01fc32725be0134880814518e23504b6180350ffe00fc20e82012d8231b403e949118920f840218d0909621e24262810929da09b463b90971d8e3ddc7b78bbf0d92221c442929f155109b6229829e828b08040a296c0807f342496f803f03be0764880804507860c9c262880501fa01a41368342807f0804b6092df009a00fc2568c7086870804b608c71028b4b7c02684ac807f0514100807d25be01346369101008a34241e187ff2d860c9c26280fd1d9a0424034859f053e17ac4cf803f09e90c9e96f804d006a0804b60807d0519051610096c125be0134636807d2202342409294ed0d020514146d2d32955051696f804d18da3424880812529da1a0410096c12de64b7c6849101024a53b410096c1009a31b403e9491008a0f0c76696c30bd6129c06882a1028a03b4ac0894117f5080696f804d220201146248d0907860d3c403877b05660804146834310de1ea40ef849711de398c19388ed12ea047a24bd2df009a) (ReplayFast.packedGroup 6 0x1bac0f681a90d1a04c44cb893902ba18643ba81e103b62dec31a81cd08b23fec17882fb0a523d54a6f88fd01aa3c741034131826251846a24131a8c224d4098413d81da076c09e413183521a3402181ed007e1bac9f6893920e624dc2f58b331482522c32880bd13a204c20d4c6eb0d1606a44cb81838c3246543ba81830ca106a634581ed08e22c1c99a87dd0352243a238d6030e4a301c3f5921283d700fca45413b87760ef4251932103d60a4c09d41ed88e23fd437984d903d918de10a903a8c5b592c4578d0488170d9c2058d610b0616045f1462b99f611b4645450baa1633ea257cc1b169630aa22acce5191633cc6138c7519820d7c3bc88e283db07b431b847108ae1154038421b8f361e6410d8a1914f22e2c34f862d0c5626c2238c1ed08e20384285875688e311c428584ae8c03036c4b48705197115763f08ce88a171bac99e447188e212be5e0855c88e307b4375868b064a51840988601095e142c238460183da04c4b0145ff8b2624c22fec7010e0a33122f9c70504bd17ae2f58c9d19262c3c64f45eb8bd632fc6608d8718fd17ae38a8b4b1daa53045878c8a8bbb11cc5b145c99b922d2c65c45b1a06637248e688228abb07b4a45455999d214e67898cf08a170884a2444f18a5a01a2257c63510ce12a643287ba83db0f0c24684f115fe12bc25483b305d601940f683690c5e142a1d9d037275a1ffc1d9450b97822bfc137853907ca142a29ccbc118423c4c9bb450b946e3262278c4a90de6136607084d889bf328c1f18c4689b314cc5fb44af8952019c0328070895312341e18ff5086a0e341c580e300d208ac57f44a784aa226224bc58f010512369d289471a2d120e4d383cf1a8111e64d88a20887f079434686cc881b5274c0597e2875f010c7f289d70f360db423d43999cf634ec67e437b834a4c621b1c26311310d860338070862324cc67b430586ae0df2170cc990b621e6216cc90d081a1a8215ec5292c69006e21e841b00362512155c80705550ac69c98082855f296c8bc86c10c5a1a6c4e389ad057a105a148c6bd266d0a36937886e84c3001423e978c83bf00148e4404b8d1e04943ff804503ca012a0e6c68f0c9906de4cd81df2efe3aa4bb6415f8d1a4f5c32640a9968649b44d6409d910e380a01fc03f0792057c6259101039a06dc20e80a925be34241e180450ffe062c628809d18aa0794348953f04b20b647d793e72c66106c58d82af04ae17248bd85750a5234f4a76409d9a12440496f80a9039a062cb60803f0792314411d867b013a53b4084828c813b00fc1e492df22020734628867b22263424054818b2d821ffc11d8c6104c2317c5a88043021e12c41e1861d0d8e350c589843b29563c94728809c82bf440401f83c9047631841308c5f039a010c96f810f1a1212c423e815f29da0ac402287ff18a2187433b82e118aa1b1c2f5829116263b3c80942e18562057c17042d9808a1a44a8c8fae84b307943488258856344040e680a925be34240c5c11f0116062a0afd101039a4b7c6848483007e0f2411d8c6108fa057c6b491d318a209b65a5894082bf2ccc7a592df007e0f240af8c550d1a34240f2835f220208ec630847d039a010c1e180452a7e3ebc07681b9075e08f457a415fa20200fc1e481cd04de1cec084963302be4f4a130cd0922024b7c05481cd007e0f241308c5d056222a2130c03f079208ec4618261126a474c13682d884c3230c01f83c91a12440496f80a9036e10740ef8c5529da3d74188826c83bf266c8d38963069237d20e6c03f0792073468c81df2dc653b20efc03f079208ec0e681df22d6346416c41df807e0f240e696c118b2077ca768e7505c231520efc03f079231640e696c122023474339837a839b00fc1e48c59036e107405492df220234241e1834f06c21f743f094ab008a0ac426287332e6623ec0ef861500d106de0db83631b4d06de1cc8261060a21e40e69101007e0f2411d8c6101524b7c68483c303ca1a3496191d5008a0494025d53f1f5e06e40db855d00d2138c0259514873344044038305007e0f24880823b18c21ffc8ea4261860a440401f83c90476318413088030ff24752130c1cd060a00fc1e4823b18c2098408491d484c302a48808363060a21e4684834f11f2267413093d286c70c1443c81cd220200fc1e480a925be1f741b1897f2002035439a810918b10d8e3ee803f079202a496f91011a1252acb1987e1069e23ec62c860f023d0c160e6803f0792010c05492df220234241e183990fba10fc18284d92c650c1634681e512fe400418280d518be0d8c328443f87321f740e69101007e0f2405492df18aa10fc62f84791b9a2544358848d12fe400406a805a891b249c01f83c925be440468494ab2c663c4c62c8483808a1a3c45c811e88f300fc1e4823b18c2010c598809112d110fe1cc803f079208ec630843f16622cdc5678a5b124e00fc1e48b51047631840218937126a24e45fd9073189645e423e90350822052c0a682b9057a0a2c2fe8478887f34fc49c8c4a8733440413793d302be0d84b6081cd05b2440401f83c918be4f4c339804325be34241e181e506c60114a9f8d0d295620fc8238faf0bf63b121b1c23b18c24cec1a486b126763acc9978c4b08ca10fc2784361a7a613641304343856201b2182c6eb0d1a193429c8d9085b3)) (q (ReplayFast.packedGroup 6 0x3ac133449b8c3e010c3a98c5123724f1463f841f2256410c4eb8a6b166229749ec84c31f4e37ac9fb830b173d050e0078142852b05dc07f8937001e5d4424d8c9d1932324cb858c33052a119486e83c30a8a2bfa14acc9902ee03fcba88c330fde1c543bc800f1922187c021899721ba0f0c57f86ad16f6150c14a8aa5166219a44b9853d10f2437a2a1c5170c321fec15688f70fa215ba24dd751001e0b1c24d8cbb286e30f224dc00f12725d44163849b08da31fc6188677123d126e00789372ea20b1c39086770ea64dcc2a193d307862bfc076853d0fba0eec30c82d50d22126c77597dc858f32ac65282c7186913467308753186d0e9e1e1826722064eb408181a68287313c0d48cab1b0a522c0a18c34874b4f6419783148493367c6a487c7104637acbf784d1238a0e9c4e982490f861f043df8a7d07491f1e6cf8d492fde4a5c57d47bbaec65d9a3c6c7790f1a54c2370d36b182d131e97c8c5681ff24d407f431f8c3205fc0228691154d03fe0bb80ff098e003c18f9708898f00fc7298d16863f1b840bb80ff127240cc42f8997001e1864400817f120221e4917832f063e208c2758b390bee26fca4586732e16131c7da46e182ee03fc00787f50e7e1d7ca4546bb8d761b823b7ce531b5d1d7e42f89970ce61aa430c817f15f254b46fa89b28e7f0f0c01f93511a2d0c8666297ed19e103fe0079707001e03fc01f83210e7e5a9a190c00f01fe00fc49c903320e60c8449b87210ea62a6c3a8ccaf0ef232aa390d35519750c860bb80ff007e003ca4581438ff618644cb86730d52050c022936b2a5a15e42a488f710ca14ea0a1c7fb0c3219cc354804526d6076c2bc85491aea1dd207fc177028623640bb89392066050c79c80ff126e010c00787211ad22cccb53861f0e7e275c9d283cf162a4dac05783208e7f11ec3a98e3708dd1c864038619132e21e4a9b88f716f613843548f132c35050e30c89970ff60b544f784eb0e420f0c9d28d170d2201140ed936b02865d647da472185aa18644cb87fb13de13ac0078721291619cc35481db0eea37d44af895b12020bd4aa2838b026a15e48748d748e430b5430c89970ff627bc275948b0ce61aa402283fb03b6587c026cdf500991b361e78c788d93321c0558c588cbb327c6218ced07c65e7a32bcd1708f5176e23d948b1a261a14b938d2d18450cd669697aa82ef05dc19a85db0ca7003c14f85fb053e003c1758aff09ce21a429a806f077f4de41df83e30ebd0a7e1e187f717da440c57f976309ce019414f45fb835231446278d191a7917ae0a0828885375be414d45db866a003c2ed96fd0512522c39096f88bb7003c658829b08f61fc461a872129150cd60bb8335007e4e941528d16866b24d4007952902ee1cec00789392e1240cc021800f066a5bf469685eb0bb6208a2f5c78916662cc459c8a411e96296c4df948b05121d4c3548b1505e20a9462845db801e40cc02183352dfa21f4a424335995e32c4ae58c7d18ce2d8c6968d3316660cd43f88f4b186a0a94a92446f8ea632f219acb61195e32946278c6706ae11cc6998d9d1ad21fc45998b3116723d2ca2b89bf181a5444a4580f50cba144c33e89ad14160cd2217c7190bb61a7a19ac33508de4a746a9424d885e36a494d421f843e194a0fcc1f9049905de49a81768aab155465d450dae4e522a0bbc00f0bd6003c0bb804312721cfc682800f0d9a501c682800f0f92003c68294b10dce3ce4418847b07c60f94286865716662cd47f28f471f723bdc69e93d3119a145c61b8cbd0bf6380491b4657a96256bc7d393ef297231fa286c83129623414007950118fa32b43648c350cae3064599846d008a14347f28b5f0c263cc47e4473f801e1cfc3a88f912c961fac64c8cbb0ea63cf41e78c2102825efa3a8c47b0d9a34cc1f183e50ea22b423afcd3d18691d463a88d3d18d2050460d47518d92050460c473f801e32c46608d3d2c961d4c64f83c30c920f940758c268e6b06a473247338ef2351a390c1410d5117ae2f58cc1197631443f585dc8bd71c842f58cab0aab155462b45eb8fd634f42f54721adba32c2379c1a929151b9e7cc8cb082ef32d40bb8cfa8d9b327c64c970b1a851b267c8969e8d37592c69e467b80860f3c801466d8e4e13aa329ca3511a5147e30f851f243112ae25588948bd7313c2eec1a908f506960d287208aab06a43a945299932338c6748ce50bba31ba234c03f1d051166236841f06b20de46fe8a3d065e367c50988fa8647326c6968c9e85e3010c63f8c69083e3b9c2339075171a5ac2170c5370d1e194a0cfc35b033d07b6acc8cf0836711a492b4183991659b4679415d82ba324a007c00f03da0c8a0aece5518d1003e499800f030624dc34689970dd6057430c877503c2076c5bd86950c6a02342fb81b28307003c4cb86eb0d16060a0fbc04318a21c540fb4267825a0f949ee414187ea0502098c7dd2c960fd411c412984ce349c00bcc072915003e49a86eb0d1619342948017008604c4a3081ed1272145c007845901aa24dc2f58b331fca0bc40948d051e7211ec1ed82e08253098c09497472baa3bf42aa87d488b31bac326851703da24dc49a85eb16663f9417881a90b26522a178cc5718b65544b19907084cf317461392132919003ea2c800e839b31841338c5083530f6c09641319266) (q (ReplayFast.packedGroup 6 0x576422a44b9801e266c25c85019bba07aa268cf3b1e5512e60f5800f1336113c3d78c0110a1126e86e8c4688ab33ec63a8c8b08fa115222bcd5d19b5112630f8da50c8218fc3118a8d0892146451744498c3e369454686230c8226b40e08a010d45104e35987030c7e010c3808da309fe03fc29143db8a7a15ba088c1110cee237c65d41119956349c65840f98d6618fc32080430e02368c1168ff3022213fc07c439f87da5b1a007c933001d0a7e31693d283670d7c0d98b8d0826053433e429583260f3c14a425f99aa1f8466b419398ce1a04636400f926a003a07fc6c51ead003e07f800f1a020e7c0c980ff04be4f4ca4587dd00b21a5c26f425f92720e7c49b804304be064c46180ff001e0f6c30f84490e0a1acc9e9948b00b2115c64e829f0be6326c5998f090fd23f9c725955b1865115e3ee80430f120f8c22b86971881115e359870508ad112607f8193073e325c9e9948b0fba01641f1869718750f6e6548c9127a61f74a458ed100b20f8cb5d8c18873f03fc0078d01126e097c0c9885f01fe003c49c83db19460e7c65a43dba0661e24461967d089216c45988b37151a2b3ca45952b0c3e48f438286b307b60ee2224cfad0a2e48f41dcc61f1b921acc7a24397992232b4633849b149e0e5a1d2caff29150e7e66f968d18f10e5e1528c348327097c07f800f0326328c65a8cdf19d21a04a21968d1e2631e48298cf0857714fc58489ad0576222c5448ef0842b1de441c82148327010c12f88c301fe003c1d2893707722d746488c97193a32642e1861f261e1a047ae8779277e326ca458c33078601641cb8dc916662cc459b8a0f1fce275c5468aed159e18fc28f8d5b12ba1a7c3a4874b0f2611242c08605032631ec5478b450d310e5ea45804308ca1694632839f072e158c64943b9926e0e94021825f118603fc00783b919aa32ac67186b30d023cd422bc61f08ae2ccc5988b371fce2a34567863f07b71a7c3a485010b0216b21dcc04304be03fc00786e107723364a50930f1e6a33ac1e195ed2a550ee607f800f04be0e9449b86e11e7a187c02188c30ef20ee435986811e6a0f6c22b8b3316622cdc5078fe713ae2a3456786410a3e1a7c3a480a70b02181406689e71529115e359861f12d225b4bf78ed5111a12e4537874b13fe2b2c5648fe7151a19046a6895c877303fc007825f126e1b8479e8d8508ae30ec60f84d118da340412e83f5077a0ee48a98cb88dc3361465486e1186a3b442688c1903fa319a370ccab0ca72b546564215842a1e6a268c3cf2cd5115e66a8ad519ad0e9649b870501fe43fa1a2d68d18dd0c7e64b83e309064af461d430b9cee2d9212fc0ff001e097c18a830b1922327c73a8c9a8617003c07f825f062a0c2c18f83451a261f943f8968d1e6a31c461f82eb00b10d1600780ff27e90c7e00780ff062a3b446588ced184e3cd4135897900b20bac621431599b65a6c66b430b84be03fc007966e852b32443408c9684bf03fc007825f052a324464b8c9f0d023d74a4587dd0fe201645d082a518650a5614a825f01fe003c01a93d329161f743f88059079e2e8418591f50ca627a2185cdd110d2115cbb28d7f185d0a560078cb104be33043a986530c91097e07f800f006a5a4cb56803527a6522c79e964b079e5efc0a08c210fd6309a0bbc7e1184103fe49a80fe82874fbc6438c5915f635a4096c30b27b103fe007812d196a4f7c007812d196a05dc4cb814310be24dc30f8939191e33dc651804304be51640828c61083e03fc678877f1b8227546238a3d10060c7c75f40ff825a05dc0a18939191e328c12f8c61083e0414a2c800f196a265c42f89370c3e03fc68787f51f5a082428b8ee724ba29140648dad185618fcb8e86b112c60bec53b425f825a05dc0a18e5309a2137c9474143825a003c65a93df025a33a40a18cf1194603fc0bb825f1b7a137c1f285f11855097ea2c8dbc828704b40078cb501fe05dc82990e309be5592096c00f04be5c2c12f8177028624e44cb885f01fe0a5464d86e1025a3704619831506960d1430c817f1bea23044b185f722fa3fea12fc177132e050c42f893701fe0a5449c8043074a1cd430f875f0cee097c9e28cbd101a32fa3afd3d3291658043ee831f04cd1cd60bb81430dc3217c4cb89ae89a3394c42f87ba874b05dc07f8143052a24e442f8043132e003c63e8cad2a6a11b4a808b39137e09ac61a8e53074a313a14ac00f0ebe1dbc1d38e08828703fc0a1893712720a5463d800f2e16326c64e8c9916ba3ce464984638fc22224021871508c6150429f8dbd07862f1c0768bd50ac639441b2836716662f6214ac939126e050c00786e1052a134479c861f0086097c59989d71a7a4f12370c14301fe05dc00786e11e7a1cd49b885f10d5222fc6104735a7a634f439085f10d51097e12f8715197e31fca618cbc8dc332ac65687e11b0a11ec61a83e50be23062268c4d10d7f19dc356ccbb0fc232f22efccbb2a6e036a2a2c61f0d7e4b222a1cc512a72036a268d48b12a6177a24dc04318fa313ca9a846d02de540214accab195a1cd4627414382ee03fc49b89390086003c14a81431922327464c8c4d18f604b4649970b0c3e1de41ac871521ba1e5c7b88c33019214f43704143926e24e439d81430a86440c24d84d127d1150e39d8543093611b4a9045438786) (ReplayFast.packedGroup 6 0x134007809301fa00840f58ab7050e139c114886901a614bc6d987aa83d703f40108039001d04c600783f9089e499a010c021126d01268d887490e96297c0288aa8804303f4049804d0086003c02482c319b6317465887050d021acc09881eb07e6008417090fd18850b865be87891a5225a45118cc083d71a040f54131809a0b0c66d804919621a0462e80fd0126215487e948b188604c401f42c38092013402182c30bb224e4b528542858701240498789009a003c16184551a520b843828d8d16662cdc7f38e51159e5f2c6808d1d195a187c2098cbc85c35f2c18a42c381fa024c42a84550263003c2628805008a40043d589a90a565102024c04d0092317417e8b6f0ead012602682fd0092081401a914c809303f4049810905c214dc02440fd926e0ea46138093001e0b0c098841518860f9c143822907d6013407e8cdb1e6a32c449a810925c252c40768abd198104c60268131075324dc161800f076611a455b8093017a10540268679008624d427187050752390c4b487f1166630d47f3930a875321f4ae583a91881138e60f8ca90b8a30ea234c04d076619e427184688a87453461844e381260b0c02683b30cf2003cbe584e31c8634748458d1889c7307c62a8a9319ad11a625c948a87670b0c049804d001e0ecc2278415156e0a1c1f590ed0452179c041810925c21e449998d1f0bc90ece049804d05fa12e41d942fd960e024a161c2c321d60bf21d9c03502122de45b442c38126003c1538454815700d40f54093809a003c055809319b60b0c1d9844f086a32c434080b92d550ece0498ce518ba57dc00780ab0586013401a961507e60eca161c093009a03f4b5580ab0586013404980fd0a865852161c04d012604c66138cdb21aa3172049c0ab009a003c098844f012610d42348cd519560b0cb258f5c81270134271964b08d2348c0498c2089c702ac098804d08d2348c27185438ffe0252271cd1d19c112b6a7d9362858702e4007413181560134021800f09c611a42a18c850bb204c42568ce082630fcc12e8da70fba011409882c28a8700d468e8ce100265aaa291c3e11849140660c83e1189d138e02684691a463084a468c5688d3013411140ab801e02ac01c8455807e0bf60268756806718746cf900f006506de9e990e1036e522a055c04d015619e417e8c75158a309a17ec04d015619e487041b7abb25efa0afd45b20ed02ae0268035015503f6613868719b502ae026948b17264f4a026c0ab009a03f4a30944681fb01340559447009a33a467d80ab0ce644fc49c80fd188e057c17e8c61020a3aec0db415f809a03f4623800f133624e4647913f19d233ec055867318f20d7c1e9815f03ca11a463081b793b2085c5e28ada82bf013456080aa81fb013449a80ab0ce603f4560404d82be518402684e3009a02ac0af9461001e1494354404d82be5184007804d08aa06da234c469001d115601c803f05110136055815f036e003c1fe81e50ce6266cbc88045009906de0af80ab28c21aa20afc93508aa057c0db84e38156003c4cd80430d5207941f98ef312722ae433b9454836f06dc055415f88aa02ac339800f13361bac49b815f09c607941f992510eea17a4a7d869501121c42271d64b05fa11ec25cd4a90409057e05584550ce603f40af800f05fa24dc3758c072426302c2c984b916663f94271864d0a663642271c82f26ce145c32644b98a86534c582415f909e003a07ec6eb001e266c0f280fd02be364217ec6eb001e0a1c1f5976921da0bf4038446987f23bca22ac9350156003c4cd8469036e11543758673001e113c1fb87a5149911a6b2580ab001e11a4354803928cd11a6b25800f28ce11ec2278c0121d506de339800f036e1aa222ac03f09c604a2055c00f0972115449a8939126e02ac2918cb519f633dc6478cf10c3e1f94234850118c23a0c5b783e10b63149461544698fca31e43f38c4706f611a2291c455015624e402185230a0216c42e18d1d0d91170e6768c5d18862dbc6e045b18a02003c2b8d48b0a4a2c2a280c57106f7003c153c44f1ef502ae0078455015633ec15397cb188e15c43f893ca854f02ac007845519f60dec01f8e830fe2311c153825987fa09621bdc455015631e467d837b188e1fc4744437baf2a003a055c00f08aa24dc49c89350972010c28c85010a465f2c2b885b106f64f4c05585458fe230c21bdcb6f072a1ed40218b7d198233cc6458c430e2a0d6420b8aa51662116c5ea8e830a7a1f74ae687d31df21744ae288792f7a25cc050837b08fe2e5c4e980c915022f9c284950e882f0d6438a80431b4a28fc52d8a8d2256515c2a2918b130e1e1c59d89ab0516160440c8ae5082d16c662e9677185915c6007899b089e0a1c1f582312bea078c4c04523801e11549e9948b0fba0f0c01f976326a23a344c080dd21d514066588ca52b962af407693d329161fc41e18c35275a203c01f41b781fa06da22ad6150a021154a4583c30ae2350c2918c568ae30f0c62e852387662dba28fd139189d146630f90ca8a0307ac22ac4b9001e266c2278455156e0a1c1f5884f2bea078c0f2943f25ba011cb668d712ed21f3c3b187671aea152c2b84455801e24d401c85010db624e487084548a03003c01c976910b6214225cd4612c2a12e4007884f2d5512e6007899b0a0212e4b0a445598ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x794a4e869102925dfc3788df51c762dec1a697231182244427b41818d0a03243cb402b81de060462b8ce3195600ac49c8c84805702ac23e8a4f19c200ac0a4c691029100ae00780ab1336308430c802b1975060607787ef072a0184a334149801e07944cd949d0c321fec71f8df50c8e39e2077c0ab00c2003c07781e50292060461741498156003c07781e5029206046374149927202ac00780ef03ca05240c08c72829302ac00780ef03ca074c1e1814883a702ac00781e521ba074c10b818118cd085e10a86772789074e00781e5189206061f98149927a5272077c061097203bc61e8c41185a30d460787790c3e1a1406487971272475a077c061097203bc6718caf03a63092077c93900c212e40778c191822308460a8359042903be055893900c212e4023818116e2315c6558c850c3e1a140648359046232ec38a8417154a116c882853d01de00c428b864302922a5c5508a712a1e36dc4c3878512de0df20e9c7ef0ad9060603084b9018b1aa486e40ab926a02ac062800f030237744cc8020830324dc062800f0156113c0e98061004224cc49c82a718020f0c0c08ce919be31e46238c2b0d0e5ffa0c0c181042e0bf63848c0e842f522c7308d22830333546368cd91906307c3bc835f08fa238c65c40c5926602ac0108939001e24d449b81d300c20604062885f042e30ec6238c41185e30d461887050c3e0d7c23e8f090772294c61f4217801e00844cc80ab089e031442f89630d62074c0c0893700c2085c66f8c79196a0f4c6e08cf11a1e1fd47d682290a2e16d429e85fd1242331210bc0c5001e074c0558181001e00844cc844f10be258c72187dd2b16263cb03898a818b003c0e980ab030224e449a893700c2031461e8c3b188e31046178c3518621c143bc861f2241031606283d321ba0b0a0c0c0390cf103166368c6f2f8e319a055c0210156166c680893900c20604499821705fa0084055893510be24e40e99073126e00fc03080c51a1e3eb41048517170a311c65a8cf7191e1acc30f92590c7e1e143c38a97154229c46db918b236a5f140e085fd16750bf601080ab126a003c4cc885f1272074c8398937007e018461d8c6d18aa32a466c8c831b82335c3fa8d831f5a337c28b82fd14962a94412823d0fb214f422d8cb885fb187c6d28a3f0a2645e4321863f23161aea161ce0919d100ce65f8c730e1600ca118d371125d085e0e98314842b187c10b87ef0ef218f474141d38042074c00783eb050e113c4cc821510be08c424742158042003c0e9893707d60a9c49c8933156e02f449a806105860852170c00f07d60a1c227899900c210cc279834d26410b0e00783eb00c21fec4f882d50472372a10ac519006a3ce49b882c30bfa390c6748cc5170a33dc6238c8f196a33c4359883717ba229c54b8a9d14e24fac4c289bb13ca08544e142c39e7200d466a8b6d1972320c66c8cd708c6337a153c00f089e266460090ed1475074e49c806103a6060611d818083a70084055859b00c22dbc01080ab03a6003c49c89370a320a9c687820912660b0c0828cb50d6636ac4f88c2a85872dbc9a39522854f074c49c8061126603120e9c035001e217c49c8061187631549d583df1b82335c2cd8d0f1f5a32a4104851713e2375c60f8aa11b6e3d3a062cb6f03a6311c67880c51b81074e9a38c312d4a0f7464341818bb2312a055c939126600d403085d9190a3a1c62540618086003c01080610b7a02ac007802100c2217c4019001133224d41a78ae12a9624dc1708e2303a62d3c2ce893312c60a9c40486df2b2654b4bde81811d2e02ea055c00f0042018442f880324e626641a78ae107e253ec2798eab169d0186010800f0c2e018401080ab05c20b0c4998cc4858724cc16141d3801e26640e942c3806a02ac0108061126e24d4312800f133233a466f8c7919ee31842fe83570ef2276c502957903a7074c1a140ab80c224cc66280610042003c1a7893319d20bf467887e1126e337c2fe9211133224d479c80ab089e3c3c7058b3f29f62dec4038ae08157008416182fd001e0d3c4cc810518c2158c0768e8317a20f844038c2b03a6604a030c021001e185c010806101560b860078999089e0fdc6dc8e0b167e2dec1704315807e3822170c00f069e26644038e2306862d3c37740c1806a3822030c00f0042185c01082fd126a030400783f112ca0d3c4cc8035126e0b846708cd7195a32f4a0986b3067e13a44038e2301da2d3c5e88061302611940e98dc90d262c4217ed115001d0b8601a8937228e1ed449a80210586003c1f88965069e2664170844f1e1e49bc5bd915130250b863da82e08587003c1f8844309120182060c00f0042185c0078021126a445479c893707e224e416182e118b232f464394130c4a18c4060951c85c300d4b3a8f3912ca0b84789953685c31c5431282e118ae18c464242e18fc2390a161c00f069e26642278c01010e219437742a7801e0d3c40389991c462d3c036981312c648bc195966683d7148c62d413183ba124c27c40fd9c1232d2049cf3519a901363458578804324cc026802119f604c406280932cee311a049c093001e0a9c07e4131812603f4026802119f604c49088c2b06f6311c3f88a4881fb03f40108cfb18c22dbc87240fd804233ec007804d19be024c22a97cb19e22c1c73a8cb48043) (ReplayFast.packedGroup 6 0x23c682801d27e9023e010801d2d5a00740478cd518ae1a049f28c990622024a047c021003a023c04f831100b1027e010801d1a4e3cd466d4091819205c2047cc55011e317200ec00f0086008400e8c4f195632cc658943d107e32440488bd70d4e502c35a8c35049631f41ac8f97164a14644eb4091803a32ac6278021196250f464883111a4d007600e8555004200740488d05013e177411d409f801e34142ee916a8123008400e809103521774b2587eb193e027c0a09686813f1fac2864091803a02441e1803f04ce03ac881401d801e010c010818b0d6a0074673809f127608c479c94630521027e11d83151dbd0076007818b0d6a187c4ca823b008600841908215078600fc5b783e1127624fc24a8f3928c6007435e809f03ca5f8c9e084f506925d6cc0184610657406c45d401d801e085401f818b04762dbc1e184951f7626541f08c2903ca54fc02294410d2213d48ec818900390c860c5823b042a0c561e1803f255e2dba10ac18b127e24ec35a861f0476010c01082a10d7a349c2658183163d062e00780212e7a062c18882151dbd0c4601f884f16dd0a860078758842b522c0108d272469062e0108c5d18ae286c6a140918042199203ec84f042a062a010c0210542016401f807d189e32ac5b7884f0ca501f600782a1007e008402c809119ce500c66a8c5705662dbc1f08807069e213c6108ce1042a0c4467489930cce01f2188ccbb19aa1a045b88043280a3fdc161ca2312d21ef43db93b6812300841508059007e0f0c0488b6f07c2201c1a7884f1a020b0c4c984952fae3eec9ac8f37117d0b0e01082a100b200fc0488b6f109e0a9c161853885c3597461142c3854200840488059007e2dbc1f0884f10520acc0218f130d8e0d3c4038c23197a504c10a861d0f1e2b24598815a85671b1c1b7836b137a392a153c00f076d024662a868110d608ec630800f18aa1a0462f86c716a20164258803f00860244628843b1ca24efc0178c2d01da4b8a150c0212cd50a1e1988215869e0ff415040cb88721b44065915e830310e436880cb229100860c08cab004232b43f0847b034f313c10a85008303003c021802103021ad449d8f39034e339c03a8291046308ec1ac81d3927e32120d3c021030208ec0d393710fc21df464d942927c9069e0c081d3034d027e04f8c1483a708ec0e986a8834f08ec79f93e5034e085474141a7982e1df425c8e82830300840c081a719c232ec33b8231042a522a118ccbb0cee597210bc00f28ed074e10a847a834f06040d382150042074c3f0846e842b06a45b78fdd26d61dec69b97ea83a738b419041a78302008435493d30fc2308ca708cbc8303008426383b482931ac4159411f8c3a4edc4e09258813f109ca87954c8043008404f80fd9322227c49d87fb0d22186411b88ff11ee5d6c17c8b870ed5027e00780fd013e313c6598cb519562d8401087fb023e225c0a4953b02ca319cb858e5f1ba5052662781151869047e0078ca50ce632cc6558b6100861d4403a940b186a03140228c671172047cb85843108e6247432c95b881fb027c0a48c4e813f003c0c08677013e03f40d388970086522465d8cc516ca045461b953b02ca02bcb85858706ae10c458c863b0c6639fc71441a78042027c0c0800f0cee19cc021873b2de2522465d8cc5237220d4a058c37008a22e408f970b1a762c9458f8f4b1b3e0314057835703460a5c23982911775060604f8149a91603f60d4803f00562dba062c3f500c1027e50d802118ae522c9df83c3185a00fc030c84f01d5008601086a92cfe1ad430f889f127e24ec11d806127ca031404f803f20e603f40b28c1681fb187c7508c8519121de40c040c58c3e018403a84b9018a30846128c15181e0d6494440c59d423cfc64287ef186101860078ce72c6e30a464683e101920d643cb4021804200fc35482c30042018401f86a9018a075c24d40c5804200fc2724061807e1aa403080fd007e1aa418a8ce919ee2d9c6158c790ef20d5c0c04061807e1aa47048c608043008403040ab801e326467380751a7501863548730805726741a783f10262069a010c6a9109e12e4397884f09721392007c043004200ac055800f10be2872015c0ab005624dc0078061004224e4499976f029203146558ce9190a308410b8c6f03a6085210bc685187a187c1e88cba842b003cbb494f12ede018414383eb2d9a4c8444c4149801e113c375863529e212a2062c02b01560084007976f127224dc49a844f00c21aa410a80c5078643ac1f3838b03a630940a48c151692306cbb4877908c65b34474823918450856055802b126e146400780212ede1aa449a8939126601846238c41169a30c46078c370ef21c5477d8c2f05c2118ca7d82d5187d0316055802b001e0084bb780c483a71bc4007976f00c20b8455b83eb0dca53eca1f92dd2a8e38ec45092e0805700ac010800f01561bac0e9800f0dd653c44cd896308a601c20e9cabf16f500ae015802081df5e047a7402b926a24dc030802b03a603bc4998c4683a700ac4998ce881df00ac07781d306220d5c0308b6f042a085a0e9c06101de2dbc10b81d30621085e4998cb483a71fbc7418685029224e40e94149926630aa077c23b18c100ae00780ab133601844b280ef072a00fc0158c3d188230b461a877906ae187c30c8181181e)) (q (ReplayFast.packedGroup 6 0x45a46608625127604b649f8c8b03061f8a08ac00f003a000c23d87dd022a227c49d8991291619cc3be861901fa023c4f588ff069621d208ac757000611ecb25889f132218640cb82370e564da438b407d801e000c67c807d09b9035644f89932aa901f6007804b291619fc07e8c288097003c6614017801e398462240038006135c0019639002e250403e80031186027c693804b1662373409280aa8097000c03e8d270006230c0218129024a050429440178eae000c03e80d51a4e005c64c8b710006230c04f87b519761c54094814118de539458c8473167229044df85a0802f000c693807d0ffe012c00b40d5801e000c6938ce680fb000c008d20508f5000e3ab801d002233ec6628003067e524a001c00f003a000c36b801119d233ec67e809f188e027465180d51c2d004608a80030022327c04f87b5198201f44058945001e33e40218c8b0c5600140b78fa71bd629ac4be812d095501f60078cc119f2027c0088c9f086201f4992948b164a2c7c9098f4b1b3e050450886610e6d045603e8011000604543ab8945003a010c83f87fd067e1a2c30c81352066053c37f87270e4656e4275882f061a01d20a7c6d70eda079c02f89412b8a2c8432641358dae003c12e936f0d1654ec95d864d2a5a2c840ab41158022027c08a800f19ba328473e8cc2822b01f400e800f067e442203ec00f0022000c04f807d19ce30f464c81151a762c945958a41137e11ec4a28c99190a4fa49ec827f1dcd045600780d519cd01f63a3801100061d5c04f8043003a0df406a847b0fde30cc61b807d086230bca4584732f163a2a03ec6d700fa250428b89450086580483f894f164a2c7c7f28a411b3e402c08a93550f1a30cc618950f0cb23b5206ac94100e901f63fd868b0c325cd4026864f008e04d411c80d480230044001875700fa049623d81290fba012a03ec01d0dae0672008c75700061d1c00e86d70139000e04f8003002233a403e8757001e339ca368c99008632ec312871508f6522c603800f19ce2dc413787b50fe62ba40628a1518de573c239891d2b720ba45d3407d800600446728cbb00fa013e7c98c208023003c001809f0086004467d81d720a633dc63c877906ae1d5c0278ca307322c94ba989d6809f027c8298c7906ae075c67b8779008633140078cfd03ae01d400e8625033a1ac47f54011a91600d4092948b08f6013c001809f0022327c21880431982484c312871502824d3c63a95b90f16447a008c73b024a522c339847b0fba013c001826f013e00743178619021a10c40b48d3b164a2c7c7f28a411b3e0b7c00881c32a76053a0e1ccbf0e2a19fca6e80c5184900460218d3b163e367cbf78431164a29040fa8b2b137e29c45938af10ef20ed45038a33038a0c24028857f039e359c410811b111e223456e8011067a0afc7fe4169809e027c23d87dd024a000ca45810d08620074317882f00ea20d442488470f2a54ec764832f029e2c7c5348a3d047e13240fa83790702271c1ae811b0c41053e3da80431b3e3524bf785c116962bec14b8c68824b522c0278003006a11ec3ee814f0252012e00e83fd024a54fc022804b2da2040c10784ea829f0074067814f163e367c4ce834f02ca0cc40ce88792a5a015c6b481dd1f9d053e4a686b10339033e3fe882f00ea225c961404f801e000c04f801d19f2013c650948b233e003c33987fd19861c5433f8c29018a01140e18c77009a220c29980ed007601a2027c00f19f2000ca45807d185219fc6614003801e027c00e837b19ce33a461e8003076651b4a458035001e339c64c8d3b164a010c58f8d9f2fde2cac4df8a7114821ed4317873b1976189438a8bf9009e053c360974d0afe2e22027c04f04260cdc602838109920d740e79345019d053e007847b1932339c5b886250e2a2d2c9f483b70d86053c350827f02d213221dbcb7113860ed44a18ce28767339423d87dd0eae003c673809d0d624cec4a6834d163e41546cf887901b632ea001c00f19ca339c5b887b5008600744178075101611ec3ee8cbb0c4a1c543ab83430c323264a3683b3000616dc2d592631d810ece64c8c3d042611641d4c9431909000e38a86250006212c11f86c315e62c7c48d8af720122e221bdc37b1cc2311a1bdc09f00860074317837b075211ec3ee964b0fde2d343ab873b0d160ecc61984311a76522c5928b1f16563f945208d9f14e226fcbf783b7140e28cc16f8309038a01440e794e10e410b7e16b8219085a4cec8cb80bd05be1e7a1dbcc3300860ed4a508c370e2a434c4a18c30838b28cc55789c306121b0c0e281690d12189438a86a0876b010cbf78bb9168a11d21d9c09d0d624cec4a6834d163e41546cf887901b630da1d4c00f28190dee04f801d105e0dec1be807508f61f74b2587ef0f16225c6198b4d186e189448e8c2f0faa464c131854929163e4c3398035181e062c06a8599125a193a1bec00f259a11ea1bdc01d08f620bcb258757068726743fd809d0c3239e499d404d8ff61864026409f98ae349c04f801d18ba597c628887b067f1a2c30c87fd008a070c2bc853328ba01a2190c465213d06760ce8a9f02c9027e04f8c56842b21ec628418b8c321fec710409f9cc230b204ec7fb0d16527499180472a5a22e482a8093868e13aa047c6190ff623da010ca2d013a37e4935401d8042) (ReplayFast.packedGroup 6 0x32d2113c6cf107625520a8c11d007605440b7c1092531054608e87570076230c2c0822703e2012c04e82e9083e05bc76a8fa712fa0d646f5815127b2130c2f18a07049a3e4c0f3424d80961cec0878007039e075c1c0824c844f1d5c08e8581007641fc2c980df9bca00ea003cbfd0dae1a34003865123425d1406f82268b27043c3fa873b0c3204244a08587aa4600145358b3129165c2cb78846d27b2130c7d3888f1bd60cbc5cf88791e5a35ba2c0c03b133a1fd430c82d513de13ac0ee87270ee21b7455a886f1cf115b63fa8dbb109a55f416691a0848f0d5c123411d8ace5c242b3875700760474b898581291615ac339856d0d511606648948b04d619cc3548c350adb1864400834126d6011439185f525ee25ac4c180688ad738b43a987e9186d0d0630c8780855302ac3f482a8823b1d5c08e83410ace13921a0c99d1fba0794a4e87230e4e2ad41a084ea8753441c61a411d8ace0474b8442b9933a200c1a78131012504762b387570076186440082b909924a6483f803b2a4600145358b31291619cc354970b08da3b547d384c10dfe21e4197896b02390ae639d803b0ada09fc0f681c503ae110c04e838106b215ac1bc824f0efe543c4e68a97147a2bc48da8e830fd202ac198882f10de207440d86dd057252741d485a90da915ae4ce88010c3221340498a8503ba1c9c1a6856a8adb00ec2b692990aff0014a91456d933a1864598948b0d523f74a4e86ff0dba2ad44b4886f10f22e0a2b5cab50ee1159e3ab8563843a00ea14bc99d150e53ec27c4093909a024a0d1c29703462d145a389ce8aaf36ec5b591a28aab32441358c348a87075c0028c7c8a7333c4651852f84d6311a294cc7b190e09ac6184523838a0dec840824e8a1b264424a8499114a155a277c619100e01143d8820f21f24c22276c82f2b71139e8df89cc89c7367c7268915244d003e0078ac289bb003c5a94187801e061a26bc00f0df5132e00786f68993003c942433b801e0cea263c00f2c4d131600794d8897b003c25e44ab801e2562254c00f2121126e0078566891f003c2c341b1801e06c223ec00f1d7101060078040873b003c1ce43d7801e0f5a168c00f05a10aa600782a888eb003ca3e446f801e1aaa234c00f26991186007901e88bf003c9a44459801e22c222ac00f2c49114e00795c2889f003c5864443801e1a0a21fc00f2e5910e6007919e885b003cb054415801e5902209c00f2cf11036007963687bb003cb2443d3801e53ba1e8c00f0ad50ee60079604876f003caff43b5801e2ec21d9c00f22d50ea600794ea8733003c35342e3801e0b8a1c0c00f29110df6007950686f7003ca0a4379801e520a19fc00f290d0cf60079462866f003ca13430d801e2d5a085c00f02150c2600793a885ff003c27642e9801e531a16fc00f28dd0afe00793e2850f003c9664285801e49a213fc00f1701097600789a0849f003c67a4231801e267a109c00f134507d60078c7683e3003c65041ed801e317a0f3c00f1851075e0078cb283a7003c67c41c5801e33ba0e1c00f19b9067e0078cfc833b003c2304195801e117a0c1c00f10e905ce0078ce68183003c43640ab801e311204ec00f1919013e4248e068077000c04e8ce1007634b4672403b801e000c04e8c5719ce010c01d86b5127608c479c8075009e326469d8b2513ae189465d404f801e0274673803b127601d40018f3904621ad4021801d197618944eb8b25009e0a1400786b519ce24ec03a8043197618944eb8b25009e264c7418c07032a079421f8fdd0bde21d2027c00f19ce419466a403b801e000c04e8c5719ce010c674804f193200eca9b8075015644a458f8c851b3e177c4a2403b813a32ec02780c119d2000c021801d02e62a945989651291619cc603861926d601143d8853d0116250438a862529ca19c46aa80ed007505ce007809d19ce315c00283a8823713bc08d93ce809f030404e8003197605cc9b88287009d030604e80c119d105ce7168ce8813b02743ab4169801e349c67c4129801e0d6449f8c8c813b0074001809d1cca593c4c89659291619cc23d87dd0c325f7cbad89570ee60d2c74a84eb03b6302a04ec003013a593a092c53f033d02767328129024a0274001801d18b233c40b48a6b08f6522c3ee81730dae18643398c9b18161ec439186750eda53340df93ce82e7000c094812502d211ec3ee80431662522c04e801d0c3219cc6788cbd18161c5402287b103da083c87c86ed261105a60018c59193610c46e680051e02321c0abc94319d504d66e6921b0fc21ddc48c863900862ecc56692b68253399404e800329160a1c6054125801e000ca5f4093933a227447b88f90c22024a08acfdd293a103499d94fb10a60d34a6f409d8006596203ec7fd113e1cac1a788ff17c2289a008c68b0ff6186404e834326760bfc17c88ff2a5a07740b940038eae000c49d800f00fa339c001823b0d6a010c00e823100ea338c08a8ce5002204d4525847b29161f743398cbb02520494312804502823264a3680ab2f7e3d6402e8b25164e02f452089d715e20de43c381571f9a3b943ea85490a96096c6f484ea82af09bc35a87b510f222cc45a84eb03b62b5c07683ab21b607c4127881f1442160403d4135801e339c00281d2822b522c07e8c0680fb349c3ab807d000608ec35a8043022a))) (q (q (ReplayFast.packedGroup 6 0x7ec8b08270801b00ac12d800d18c232d463c806b078e30aa035c00d18c2001c12d8519005631e465a8cc50186101c01d80930fea1ed43ab811d0aae33dc03586ff1fb901ae0cf83570cee060435e8b8500d62a9488290b301ea14f430c856f0a2e3c9492c8a970f0e29c45fa869e80d71af41ab8a8d15562044035400d84b60a74061802b000e096c0498757007604742ab800c80d71af46e68513089210dc4aa400d8a3200ec3fa87b50f12032c13f81ed00960e040eb81f5049e1c541ab86190d225274358811f00d61e143c380a5001a2a94541845b0a1214f4217856f1576145c8f040cba91607944ce85190ce602bcb7892491fba1ac437f81b10cee2d94628835701a2032c5258b3112d2068c5f7974d102a0a420d8c519189e32941ab80d11662036c43c808f105e5d3440a8fea81a3373454690b71555030e015825b000e0a7408780d120665c2426490730362382438a871b0e325c2c0578b6518fe3144652848f05ca077c0618f4b14a1034601d8757012615b40159073000e096c28c87f501a207740cf8c61198a32d46238c8f19ee109c33b86bd000a47040c08aa5018618647ee86ff216614f42b785171e4a496454b8aa10f0a29c46db89871405077630c8fdd0d22527437f86b120e614640d8827f03da0274025838103ae02ac18681f5049e105c035811f14962a9459887850f0e2094bc28dff048506c670480af036219dc63f826118a106c6627826118f903463ab809304b200ea015c25b053a0774015809300761d5c3fa81f70c320b5434882c9144a040c24e902907824d8c074874101a206c459741f79c1e4c441fa8f85206d077612d829d021e096c01597090126001c3ab803b0c32031436981dd04b600ec04987f5000e1d5c39d81f7099241fc2c341dd966237340aa81dd070258020eec6bd214905562a18c4e805700ec3ab8093133a0c840ee802b05fe155c249808b0fea1d6caca9383069a01a40aa83b104c6080c46d92fa85ff1d5c01d80930612096c354800709ca067c2c08c6083831aa428c827f03da027402581d7049e02ac0f382ff06b2497c54b89d5084629c43c2878703822cea190c7f514490c264ce81e507e64eec184808b0a410c263fa952d09d61f54b67861104c6153447b944110de03444fe425b807604240494215a05e036c69f8c7e81474bf44b440938126001c3ab803b043a4a6410e80a31946331442e8cb481470874264821d2a52028c0c8d6b71979028e10e9529014605d62b585548147087428c81752fce4f9459286a90cee3d2c08d8b65014631a20bac21d0a322d844758c67053a046e40086190d220d049b5804507ea17d497b961100d2078419340fb8fd2303a054cc9116c22c6463340938152001c3ab803b01f633c46308cc5012629fc62387e9043a565a049ccf1198a18940cf899d100208740498cb519ee1af43bf811b185655ec79f8a970fd22754623835706720d3c63c938309125f5208dc21d196a331408e94a48123369404891ea81f71d5c05480070076087407d81c50702046c42683310285046e01d804b0e2a08741c081c50236050e6e080aa8237267419c8331023a0d3c9c1886f03c613ec27b83f108ca0c2207dc757007602a4003821d2e26087407d86bd0ad6267419c8331069e05949c1882f10de21e41908e5881f7092c1d440a98eae00ec054821d2e1102a60548757007602ce10e84c88153085408d80070eae41fc0548c4d08da00ec30c8801043a313c35e927f0f4e2cac43c92e7137e213495884c08153085408d80fb0322001c3ab80051662382483f873b0076230c10e80b3028602a438a8ed52e15050e0028b3114d60d6483f8cad19364fbc0a186bd06023e9c40b8174815300145988e0906b25d046c789c915661a2435e927f22be2c9459480250151085610a8756823703ec00387570076046c0cf8c61191e0414213819f19e2022c30c821d196a331435e867713ea3a0c61587e90d221ec4623411b8eae046c2b19298823703ec3ab80070076085410e825b03ae071430c8801009611dc358811b109a0cc42124477a93a164a212d44f0155096e7048673084e0d640ee899d0c324c8c3b986b10d521bfc0dc915f04c202f405783f3027d08562b1952281f71d5c01d821d01f6132208dc09d06b2067c02587150702075c0e28593049e1a443bf811e81f71d5c01d821d25321d5c01d821d2e121d5c01d821d1002186410a86b1000e1cec07d948b2a4602cc2bf40fb843a20044ce80930b263f74a4586ff0d2a5bc454c85f7105e05944a68b1f1b3e42044b68477084a321a054c00516625d0405489d28167043c342811a81532ac44f6842706b203ec34480b306021e0c05442158eae00ec10e9299042a1d5c01d821d000e5c2414e8691021e00ec10e88010c321cec2bf825b013915fe01d948b0afe548c83f970b14d6161c2368ffd109a227495842158eae00ec10e8007293a08542c9c6a909ca067c2c0cc8f18563a8465a441f982a3e4c63f411b800a29ac1ac8c9116c23064236811a84b70d6410e88010c3207140f882e903ae107c30f825b27b2130c19781bf0eda1bfc784824f109a22740be425b94da29a44eb8d9f08f61edc7d34007928a001a126c25b2b3505469b5854b17c213aa08ec99d06724e0c7024007823a1d5c01d8151198a3e4c3a98c2b000e) (ReplayFast.packedGroup 6 0x1bb4277405b8102314462c802b000e016c10287e9015a087418340ad805626740408c5118c2007405686ff0e2a1b5c92840ad8102315c00e8007005631840f68043007e527405686b12a724e82056c99d022902060158043000e0f845b781a900b6308c615800716de06a402d899d069e00fc1e1808105720ce40f5809106762cc404bcbe508ca104c19840918912025a040c00707c22dbc0d4805b1836267400e8c210c5e1f8404880810dfe1c5436b92c681230f845a481e70e760cec1b889431849020659889cb12d1016e4ce834f000e00fcbf58e0503ca53ec0a386111006007434697230eea015ca25402b800e010c0158c59012231841768c57097201644018c1118a2315488981ed16a200d40658537118e07aca9c956b16662cdc7288acf00b602041aa89448103001c62a811729aa12ac4a2405b800e12e44018537118e07acab58b3115da2ccc7a38929015a189402d86e3002a21bc040806880b71dfc00383c3007e0d3c02488031a1a016c068853d0abe41ec3e640d18a6e3edc417886f1036249406c40adaad62cdc5678b3115da2ccc728877f23b63c24335866901e202b41b2811705761adca6a40cb98a2315488981ed16a2016425880350a3e1a4c28086c727a610ec5888e511fe21ef4334409198c20bb462b8c55000e016425880350a22314488981ed16a2001c1e188c30a3e313c8ed86c727a610ec3f48fe71ca230b47c58bdd0cd619a427f85ad017a03b43de8b770e9900ae01a800700b2010c1f080cb0122306c60f8c2b18461c2c00383e11692079c01581eb2ad62ccc5988e511b9a0cec862904b0d96271c06886251289034678481250cd100ae385800707c22d240f387890962230c4268fb70a020acc3638a2329fe250c01589288123001c02c80cb0a2200d402180d10122067c6788cdf196a117c5b38cf705661dfc4eb89d5164a2a5c4a883770c8102460038059019603445b7877b047a14443c48035008602441bd804b038607140eb852306f2093c2218b33166e1dfc7848fe71e8e2b3c3e6835b06de0d7407f853f1196190a048c00716de00fc02c877b0196034411e851110060d3c01a80430786230c07a8489049611044a2809115922cc407791cd0c0103d60658789000e0f8402c84b1006a010c46180f516ea335c65e8cad2826321c08582b3144653fc01540f5800e0f8402c84b1006a230c07a8adf166204745b68cb9190633648508ca923b6109c3bf8be52a1e2c7c204904b044e2b3208ec0351ce60474ba090bb13a62a0408f870b2ad64664015411f997e32943bf8b1d2102141caba411d98fe55ac64440f582aa0014641945b191250ac1598f0881a3144401a804301a233c466f8cb516ce250c662819f191e2504002957527a617f455287b921e903464268b6f100614443c48035008603441bd804b03860714221894303ae09fc1a7809d12820d643598e431446036c0ad87b722562b22068c84d10162dbc28888030f120d3c1ef80350086230c0688b7519ae32f4656941305661b1c7fb8a230fe63fc40ad94ff15ce2b1c57b831b112903464a180d081233694185809081a321345b78803069e00d49e980d106b200145648b311282180407785c90f6e1ef465c8ca912ce4eda077c5fd0d6e056a068c84d16de200c3c4803516b231fc641945b18fa0cfc1598a231ce22b240ad40cb800e2dbc1f0803500b200fc00e82e10193201c4a440b388561b0c4a8404984aa5e82015c00516622b246fd929f0091001e021802b0eae02cc003803b0187227c4c881970c32058c11b980281671d5c01d80b30ace0a74003893f0eae1a4430c80c90ace001c4c8802b047624ec35a80c30f621ca49ea40c98ace1d5c0158007047624ec35a803b127e046c061d07f2a5214a41ac948b2de252543bf826b060230d2054c49b2915029635b8ca880fb09ac055402b8056001c11d86b500761d5c03e804b03ea189405281c5113e0c74b67823d0a7a030c0f383d30cfe56d2052c6b50c4a04a449d824f247e292c3be80a90156091c0f3407d8eae00ac00389930076029444f807d13e61cac43781e301861004165938081871cac9b480c2814b1d5c0158007047624ec35a8567014a02a435480cb197a32b46388c23187e1af41ab80c901e63cfc077827505021212065c6a90a32032c3bf80d101ea0d5c6e0809313b630d40648dad0d7a2f7207acc6718261d7461740d19b8230da065ccaf184a1d7462040c383ca264c30c8691293a5fe402b84d509ed02a60f289930c321a44a4e8fdd2ff2015c394975b2e6e3ea2052c7570efa001a015c567000e125449d893f132608ec35a803b0056227c3fa831d056e5ed4b6783532bc6098c37f812f026645cc79981af036a0eec28b85510a1e5ea4119874111ee028459780bd105e059c56e81c08057001c2b38495127e264c11d803b005607141c08dc101560d3c1f884f3008313e415f8185131900ae35a893f0eae143401586a90082024c7508cad1b8230d2049cc231b82303a020cc8718fa30543ae8c30805720f41f981e505965d6a006c21d0ead001e021825b00560034b83800d0056096c04980070eae132414e87b500761e2403586bd291619ccb8580af0cee11cc0208c5107ae3f8405e8151008a04f2035c519189e32946488b6118ce02a41ab87151ba624742398a411caa)) (q (ReplayFast.packedGroup 6 0x1c06880c9005602b401f8c590016010c003801d1a0a338400280090c5e32f462c8b750e76001c065837102ad00261ca84b11282101c41f862f197a2dd439d8ceb29620dc45808b31119e245404b95af24961c7c531400580160324670883f005602b462c83e11846007434680071a0a00fc5b78cbd03ca0f7c39d80430962321c2168359000a02645808b31164a2c7c48a924d01223f945208a59139e01ec4e98a2d2a7e38bc5198a8f14622a0407680bd06fe0864108820d11aa233c301887d00a20b04422851b016252dc004896709c5032600580c902f631840008c5b128600ac064817b000e0ecc0058c6123aa2d443f280ad0086312c62880d9185a12e407880ef039a1c543128b3316623d1c6e68a8d29e6090407a86b10df103d65a086a1029a2692077c17b000e03bc1d940f198a21f9418340ef8dae488206ccc510fca00fc0038525160e34f428040c9801602b401f802b16de0f8406480d901de24fc662862501e216c467440f18fca010c3bb883f075e2c944a7836b06ea139a077c0ad007e2dbc005802b01de14940038d1d160e1aa2077c00b0fca02b45b783e10192036425a8881007e1224015873b0086001c00e95b107a22dc406d87150c4a2ccc5988b351ca237347dc953f008a298411f80ed0ce214f42a08019043e4e0c1978b3c81b302b41f08b6f00161f9401f802b01b203bc07883030b6103c65b7803f021600aa077c00b015a036406487e50086001c07780f10c4a0c0c647810519d21ddc41f89d50fc503c63f28303087d03be0038005190a3f5c3bb816a81b303240568b6f001600fc01580d901de2cc4a6980f081df042c5b740d992ca0f7c01f8395000e03ba064c9450d6a02b41f083df16de002c3f2803f072a010c06c8c8f020a2e140028adf27a6331469e8cb501920f643bb883f1f2e2c945938fe513ae3c8c1d0865b0c4e18a4108840f1c25036635a80ad07be2dbc00587e5007e0e540158043000e220407780f501fe1c7c38e93d30cbe045456f8b310f961f146b4831301b104565b7803f0217149419d40ff9102010c0038d1d12d219dc5988b0702a903d65b7803f01e3149458240ef91021f940219543087e001456f8b3127a63634ba08091122a197c3e587c501b307ec50f40d180da15c2064c7431855009e0128027060a2d52056c00b066a002c696803b000e32f43a98b07195901b62928c0a8017001c6768c5d00da001c62e802b015a00fc1f08c270a4a001c0059614815b002ca454081aeb60662005c00718ba33b4036800718ba00ac0218081007e0f84613852519ca330400586b51276189419e812c8017001c0158081007e31741f08c270a4a33046768ce50eee2df40218cfb0016189405693fb01962aac1b580c881971c5459880968193001c6e68943264902b631287150eee0d643188a9b13ae22445728b251f2e08fc027400b800e00ac62e808107c2309c0f2803f0ce614946608e2f017a249c1e489450015025e4a1905c8017001c67d8ced19ca1ddc00e862f18ba010c262841506b2001456f8b3122de2a8c04889d32132025c005821106fe290c4dd879b226a1e7204bc26f143e250428540918e3e12044b64081800e00ec02c87432469016658397268057001c0158059038a126c22a405980b203dc015800716061d5a02cc02b000e016462c892b2f490166040802b2a3a12e402c4081800e0b44015808107c2309cad88c231a3a2c1c33c4081810200ac696951c810300ac0038cdb21aa309a036cb6f2f3d0166003979e805f001cbce402b8056001c3ab8b6f1dd100ae015803f000e115c017802b00d900be02c80f70d6a259401740598056001c01f845700560164036c03f291600ec0038681160e092a02cc007007e02040368058810300fc00397a280db001c168806d231e320c0ef8c6c80db001c168803f1c12001c168803f00761a0458381932d4a47f40ef402b8056259435a80f7127e00be01a8007098e00d400396152d021adc3c48043000e1d0c5b393d31a264ce40028f952aea2a945648b251fce15f466087e5197900ae0038ee9000e00d4b408081005e01b4015800705a20e5401a84070f12001c02184b10e86092c36382b327a602445ba8ced197a504c5118ec720561c3ca7f8bdd14c60ddc94f8f6e81231b1c01a8007008634745be86f505863302040c007006a131a017c06d000e0b441ca810f006a1d0cb40803500864f4c68993390d8e00148d98aa515922cc459291b1217640ac7f3847f0c462e5c274802f2d3901b6003805b9a0a369a015c02b007501660e280419a5a074a015c805129259aa003c007008200fc1d3802a8083001c015803f109e27c425c402b800e00ac11d81a9008200ac11d8007007e14345b74041800e016402d8007005608ec5b78007007e0f0c4c98495127e0d3c02097d680b7001c02c8007007e00ac49d893f04762dbc4c9834f2fae0afc1e1849509f20614209801d07c203240368c1f18463094610833b03d221e45de8adf03561012015c02b000e00fc1e1808118c2316402d84b904ce0d3c4ce80ad05720ce40f58097000e0f0c01f826709720d3c4ce8339012207b4598821d0662069c417886f082613740f1814929f502b602d808118a2304433f886a80b700ac003803f00b6440c08d800700b6440c015803f003a1a341a08807041e) (q (ReplayFast.packedGroup 6 0x32441af861f28fe54346198e411939039e001806d00d640cc02880e7022a2584716948b0fba03dc3398b1f2626375441786b112fe5bac5f5411580060144085838f083d039e001806d00d60144632947f18660e3c60b8f93192501ae036805100d6037c10e971280d700ac03680510086039c08a811b00d638b4a45826b0fba0474a6d8c350d7a1e9a08ec003045e54bc74f86a880d7000c028811518fa042c117952f10063a7c0358e088237000c6488e2d0fd230cc15297a7182d0456001802b00a21c4c08a810b0d7209ac10e8c3a822b000c028871300da441c61940e7800601b40288e4101ce05d2085c06d0a51039e4b080508057039c0159444820f32b43428c228057039c0368051020e33b406f8b8f0055041e00180e7020b01b40288d2d0cba38b481c82a50bb503be00187dd0fd21f9434b8c4281cf039cb8480e72e26000c03680ef01ce230c02889411c5a1fa4a4586a92de203fc152856b072d03fe0018c7b18fa30c479e88d7182903de6cf8d4910462f943d087bf2a0619ec63940ef81ce5c4c71687e90eae039c07780f1986e1d4c61a40ef800617c427240e780a22e3c3ab40e58e2614ba06fc043190e326c9f784db19ad032e21c893080db000c02880cb00da522c23d8039181640e4354406d8eae032c02880df291611ec144806d0fca48d206fc00307d643b406cc3610bcd032e00180510eae032c06480650ead03461858b6080cb000c37283eb0e9e200404f804701a20194226951b300a14aca7d85470ae50346001874f013e011c40086e5133a21bc2f3817f150a14d41a38573118e224a065c21d00a1032601c829c8163000c4ce83eb00ca078c36e9805150e53ea056c5cf092e195203dc801013e1a4c02389050006027c023880107d6471c2f3951b0a5615e43b0807b0f55027e00183eb1002277204cc00307d643b4b2a40978b4e310a048c00307d6018c226926f2ac65d7203dc8f10bc901e60018c870fd21f94618874f191501ae3428c1480a32e540018051197638b49b8948b0ea6301c681935f195501467328cbd1c5a4dc4b88800300a232f202ec0030d160c9202ac68b020d01464a38f93184500fe00186e5133a0fac098882f00ea227447e403ba8065082017ccd729c64612013c0030456088499d84f0804b15746784021838a39940b940099936326464b8f41182d001e1b480038012001c0018021007e440c0a0826680430084004816f013d008600181a9004201ec2644021800606a403d80212e1224fc00181a900aa10c4003807b004200bc04897090d6a009c5258a6b291602bc1ab8009007624ecb78883300ba00948578b1f14b2010c5b38b2513ae1e143c3805114821e243da82f10cee31f2028c0090f6a119c0d9867a804f1ad46e694c92fce24ec657402180f6024402a800303520084028802714d62cc4a4580af08e635a44648ffc804f014403d80210122015400181a900761e2400487b51b9a28fc7608d3b14c2210c4628079004e1af4035407980061bca013c027086202bc23983c50e7a01e431d8aac812301ec00181a90012001c2f5829c80f7000c0d4803b02120022010c0030352008202ac003035200ec386800880a3000c2ee402badf232b2005c77724ea26da004c0090056002c0bd8191000e002c0bd935d005f48d49f240098016000c004817a8057000c005817b0352001c191400b8016001c00185fb0016001c14d8021800e5c3a005c0070006002c1d98021160e440a010c0072f46002e00180098352002419a8003035200ba004c003035200ec0038b06800b119472c4003800a002407b831500050026002800903da0c440014009800a000c004831118c10026001803f000e002462e8c51005608143f88307000a042462b800b09720794102800718ba2d44002803f078600846258e1126f6148451482632706510429985892c690086002800b078600fc02887150c4a20fc31787f100860ccc02a8b01166224540488b4b004229d403d8b25163e3f94538805301030204361923a80a7014c31b408193561b0491582d91fd60f2c34f407b800e03944a786c113f50156002800b078600fc028883f0c5e1fc439d80071bee373490d80e50d861b044d58055095a2a4453d85d10c0640ec566827d16963dfc46a40518dae12b4391860d01cd00ae427800480130024001401d89024ada001c02b000a000c003801c805700ac06f80048057001400182590015007608482888017001c0058c5d0eae00fc1e18035000a4f4c3ee87f11245002e3ab800986220016003800503a607140f680091526079a004c007000a074c0f6800916de0cd2004c007000a074c0e2800900161494015400b800a001c0e981ed0076012c028893f08c2067c0058173038a1f9413f80431e26007456f8b3107ba197c4b4401d8eee00743178df715560db43cd8841128a0bbc29f8a6480a3001c00281d3038a00ac04e80510a4a0022028c00500960ff401581e5003a00ec01f8051132a3b0c9e08349010101460e281730eee07b41ac800703a61f940218461033e002c0e493d32256197c56f8b22801705cc0e28f130cb619645918f491b19002601f8d2c800b00ac00380ad078600fc0648c5916de0f8461181e5000a33c44ca893b092a3b0c49f820b27820d24bad980306560672002c0c9005602b401f8c5916de) (ReplayFast.packedGroup 6 0x6d40bc814f883a56e4a2f414980060384aa281fe828f000c30c87fb0d161b5cb94805d11e6193403882250806053c2998f6325aa1c9c17b8fbe827b000c30c87fb027a3b2443982f705ea3d8a09ec0030d165ca46d8410d800600843ab86190ff61a2cb9a8109022a048c819935f025a01d4097810d095e04f443c8143267608ac1a588fb05e64d5cb59808282871fec7e6805c827b01d48198043104640bc5778c8f198a328c67b835f0ef219fc312869d09a1043608a80210ff62cc46e6948b00a24c4c0864133aa5a0b6c275412f800618643fd868b26be1b5c0a7972900ba1c9c013807104ae54b4103834b05e605f2096c0030c321fec3459735112e3f3402e8083267655149ab8ec8824704543ab8021018a048c14e4129889e1af416341238006008408a81210eae18643fd80430d220fbc51282390112076cb10810308ca405409f876d01a61ac42a482c923261f4c03a887901ff11ec72c90e2818b048434580c501fe011c45c84d70245049634586190ff6017413195e52e9e3b143b68eeb2051048e34586190ff61b5c0a7805d0e4e5792090d751000503fe00186190ff61a2cb9a9239144a098c02e80832f6e4cec6d895451d91031600181090ff6031407f4115800600843ab811500722674008829c823f1feca9691cf20aa0a141a3834d00d213ac2e5859e823b000c0b28a9f23ed00460018011010a0cc208ac757022a008208dc00307d60c843ad8916822b2674427801113e20a72085c8b720ca325a083c003113e0fac70e8bf3273606e4bac95c6820b000c08484bb01ff03841f78239172103de00189f10d261fec1f58239012a011c45c8dca812b025400140f180061fec1f5823923260b54512854901b300f43e740799856307c6098e69183500b600189f10ff60fac11c8109012a50b416a823505ea1792010c079053a000c010802d00f20a9414440cb800626541f584951f563874048828f261a179c7618131045e09a429a9333011a0ca42a7938d1311031e0018039017219ba03cc02d00422c1c19a802d00422c1cbce406d80060fb4253406b8006265404880d8805b0084b27402b800603841414021805a0714063806d00560084055821d01e100ae016806d015600ac063899100d6071449d824f0efe1ad406581f1013a087403c81d703ea187c0e540cb805a071403680ab018e01ac0f8802b1276093c3bf809d0d6a032c0fa81cb0c4a012a065c17301be0e046de406d805a01ac0f881c5005624ec127877f013a01b406580e503ea12a41af81e70d6a238c02540cb82e61f8406540f380060fec4c88619100e1a449b580452fbe15e4287961f2eb6255cc0b40c7805a07140e180f301561fa41ce80f3005a0cdc01080f3005a01ac06384c881e700b40e1806b00da079c76881f080db000c1528021805a0082035c02d038a00ac035877d00d903c63548dc080db02ac3f4806d0197079c9b0804a80db000c0368ded055101ae0168003038a01ac24d80cb0e9e050a04cc09900f5032e0e2806b093636f40b9406b800602e405587e9019500b6016875700d6087414e402d800600ac035802d08f61d5c07382a5043a2b643f480f081cf264403c40e590061a5c00140c780060fbcbc7843501c208a423492e10caa14c4a204093a05a000a03cc0030d22186440083ef135e1d6cac5828d25aa0e8c2348774805b000c035802b12761ad402184b10e9e11ec3ee807900fa039439d8139043a186428c86a90126039c61f84d318e232b465e835f0d7a03cc07b89f714962a9486d83ab181200b44e4827b141a048409180c703a103de00186b5043a14644c98da50c7e145c3ad958b0f56471c03484d5213d039e28c87dd00861fa46208c2f186a30dc3bf835f0d7a4964079851707b65d52072c06b08f601f407287e918461c2466b40e5800601ac3a7807d05fa30ea03ec003013e00e2035c003005624ec03a806b00fa264423d87dd26e218647ff975b01ca1f846438c9b26261084595948b137e19cc3b981bf09864f6c2f88c0a81cb000c30c8991127601d46428c9926261084595948b137e19cc3b981bf098652cc2f88c0681bf000c070978f086a0bec0ff407d800611ec9b8807d0fc2335ca4586810d0e32b42358c2280fb000c66a948b0d02348c2358caa80db000c1a783f703ca5fac3228d1a80d700ac23d93710082522a028cc150cfe31fa020c77d006900ae01581c50082000c015806d03e2014403581d700fa0cdc79e82a503cd01f60f881c500fa200c072406b800600ac0cf806d03e20274028806b03ea0cdc720838f06f2079c4118b331e964b04025406b80060714389807c805700aca228003005601440358ced29160cd41528b07020d01ae00181050057000c015806d00a2010c0358cf1191e328c21080df18f20d7ca3f8c471c8233dc3bf8301196a0e3c61583cd043a337a06fc0df1945039608e948a81bf0394001406b918600ac0368051008601ac81980e7190e326c63880df08420d7c10e8cad0d7a49fc18087a7163e29643e3881720c5039e036806b206600ac028804301ce045407f8421021638b407b8b1f14d249fc9898dd516c2319c65786fd260e1b0c1af8b31055e5432085c003022a10844618043101639041358c2f186a0d7c93f8249163d03fe028806d00d6039c085826f01fd04560018c7b18ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8c02f4135869e0a5c08c899d083a133c4a78b1f1b3e25a437f805f093104b601083c302d10466001834f03ca346c14b86d9238d02de62383e7185502c663383d51831017e00180b1069e0a5c08c858b00be02dc7e992eb099e371a08cc003238e547c03441138226046400180c5004104660018113006a1d3c01c814c822f30541ea8c628227044c04c88dc8227000c01a874f0ab2000c003816f0e9e058c01a84b10042010c0bc85fd0d6e04b42d9843b02ea146408c816d1fce39447a381c717aa045c08994d523d62b245638cab195a367c09a4179806a5af2096c003010e00841e190ed02de1d3c0b18035008617f435b93d302ea1f743128615025a3ce403a83ff1fd6174c2a98b1f2a062cc453882d90b9104b600186b7069e010c6d8812d29f623ec43c86011eee2cdc20e8acf1c7206fca6a416f82de026446e816f800600d43a796bd00061d3c01a855900061d3c0b18021078605a43498035100e05d44a0870b008605bc5928b1f16523f9c7288d9f159e3fc4a9a86c725e505d665e8cbb1e82306a0b7c07507fe4cb47a1940282db321c6428f41182905a60018087002a0d3c40385330caa19340b4838917be0aac2af82550106163c28a41698006021c00a85330caa0ac42c791510a2a151c3e794fb1ad613aa0b1c0b9000505362b08002828f31b41ea8c1e827b200483e412f98760f9c60f412d8c1e226c47d4119984630ac610930f183103f6486836706ca392c88c863f02321474473816c818b00e487540a9a73e0532044c80f00050086044812d011205cc0b48089004202a4a45804b087219fc07e81e68153022401080c501120a8404480a9025b0084062c109099102a604484c9025e02240cf80a905d202740108163018a07d41af804b15361034096813c825f02242648089015200840b180c5025e051a0b1c4392915036621c93d2815302242648003011205cc01080a9010a005a008c99d0021030e00187fb07d627c40168363008e471c51282d51fda0362054c003011200840b180c3015203c426b416386620d0a061c003018602a601c80a88187000c3fd83eb13e2030c0168363008e523c8e38fed010505460a8894c82ab000c33997290069053600189950299054e00187f51dad05361f584951f56094c5b941298006021406a4123936e32aa064cd9b2d8902962c8882c811f1af405240898042022404781090512000c010808f054a3792047c0890222000c044808f0192048c23841118222522a091c9470e8d03260448021021a1d1a050d213107e301a047c003011e008404481090245023e0018089011e028401c829d01121d1c0018757018321cc03380868143000c316847a811f023c04480210142032400180c10247203c14440c98006028404780c910b2215c782829c822b151464540c98006028406480890042213c3a340a18006023c0448021021202143a3408f811e028414e410d8ffe0252050c0a109ae000c0108109011e02243ab868b0dae5ca402e8071021a592c2ff410d80060fdc3ff82571a41030e00185bb010e162c2998607002a173a050c08f053a022401081090e8e00843ab80030d161ffc1fb808721da1ba429986130a5a009c2e7825710563f32047c021011e000c3fb8fc52f721eb2047c003011202e43a34089800600843fd87570c320454044893b113e26440cb80c3046e023c47f88af2eb61c5c17c84a5035a2e1c8374089821a0a74044882f02aa043408a812320661d5c30c869102520284a45851900421ed4021970b015e5bc40b5931306be4d044898b25163e27540a68fe71e961e143c380d120ea425423d82790cf902863ab8619022a048c086815501121a4441780a110de25ac37f948b00865c2c0b590d3142e3312050c04329165c2c057816b01424c4c5928f4b1e2e19843904129905e40cc4268153025205d44a641539b622134417896b0dfe522c050c0432e1605ac869945e8113043414e80210eae04540aa8157021a048c81986190ff61a44044814b02f202820a5d58b00050286819804300ea522cb8580af02c605ac358847b2682438c1978f271cb1022600187570d220084087811502aa055c08681232066186439d87fb008605bc3ad91a1059201a41148167014205ec28c80890d62522cb8580af2de205ac0a9842126260d7c489832d164a3fac0a58fe70f0a1e1c0e780d10fad054e021970b015e5bc40b5842106be37545928b1f13ae296440984108113000c0f080d30eda02241a888fb2a5a45ec0a9813f0706063a044c08d01121a520bdc96b0e4e1c8ca96972109d505be819816f02f304a4803817588f62c7c8718d9f16961c820b7c075156a522c0b1c0212e1602bc0b1876d03b654b447d832f268205aebe88c7c82c71c9ca9688fb065e4d04a9141578c321fec44b8ec92326062caef927082ab04343ab80210ff605540ab829d02b7000c30c8691054a0fec022961f0af2172c0c141578006055408687571b62138414e4155821a1d5c01081330539054622786bd2cf504ce00186190ff61a441fd804526d647ec45c85490266034c6f4414f80064cec26c8068821b00843ab81150246043409e84d7028d03fe30c87fb0212010c0a488fb10f254b40ed8151029e1ac407f414f80061a2c02e876d044a1bfc0a78fd082a3000c0ed868b267613643b680690dfe) (ReplayFast.packedGroup 6 0x1ff414c91c702a64e24126961f1172299c275806903aa36e405685492e7214ec4768578815b15d42bb88ed0b310056001803d069e054c3fe808512ee01d404380030c2a14cc47d88790ba60054056408b9142182c47d407b83ea0f540f3403d8006095c8ba4031800a00841e1803102422bfc01e807b00061fd4ab086190d22289416481db0206034c09f407b804200c40028121007a2bfc02a84df0086000c1e187fb0c321a4416a8a2504724d8c0ed81030376119409f876d01a61ac42a487d3232621e42378e58807b001401080310242137c109803d00060f0c3fa92d70296015457f9379008604143ad82ad05aa289401d83a304ca4d8c08181ad07c610741c4835108ca04fc4d384ed2e3d00f60018035004200c41e18005024201549bc84df15fe00f40708b9104c60ab201ec03b07c64efc64c4031800a01ec08d800500420f0c03d9115024e0d8c023800301e2047c04584930f9e601401e85270a9200c203dc005222a030c03d80c301ee0012093c9f10009030e00291150185002605583e703cd00160018021000a002468b93a5024e235c01080af115a326c64c87e1293502be05783cf2e15049e2468002822707c41e781f480af1b346514009800a0084004805715fe137c06f80b900aa000c01080d915fe0f0c021980927a61f743f495612b161864348875b186630c403483a301ba07840c689fd0eda510437f813d105e434a06ccc3f07c6326a05cd3790cee5c2c049c3e31869015e0018009000a008402b81f107ca17c40f34057800a00841e180570172017c05187e10126027205cc0030be2002202bc00300120014010935f0e26017c02b87e1013b30841f28c9880af000c010800500124d7c02f93d3000600841e1871326be010c3398c0702aa015c01388070c3201c4358838b06fa0d2c20e82ab11f6254411e88791f0d019624f8ca280bf308c1f28c9a807f000c34583252e520954110803f00e1015e001867302aa0c94038802704aa00fe1a582aa801300140108009007e01560f883e3015500fe01080050012137c9bc80231b4e00ec1f187e9193500ee6198c3b096630d2011c02115fe00ac46e4009800600140108009038a07c41f281e7004634049e987e1054a05ca011c00308d6079a004c00500420f0c01a800927a6024c0114009800600d400280210e264f4c25d800907ca05dc611402380462c9458f8e511b3e00940218f1b005e335c6568cbd0966326a017c7e10f7a25c2011c02f0fc200ea007c46b000500160018005038a008400781e707ce02ac3a781730eee1f841ea81f5069e067c04e827f0786010c011899d02620cc40b2882f10f22274127805503ae1a14025844308c61ddc02b871d0e3e00fc56f8e15265208f4155820909ce35ec1b3836515a62bac15d403f9bee355c01f40578eee3f642a0853f007e2a9456f8b310cd64ca481f8972807f37dc5768aab0f32206c1b3836503e5008e0018005038a008400781e707ce02ac3a781730fc2126c9e9400f800a027401083c30006043c0cf81c504fe010c01c80b9013e0e5405581730eee003c6f681e51fba527409381d700960e0422186ff0d62229c0118aa515be362447a8bd5048a03b45cb89fd033602f48854023800e010c6d28a8d15562f744ae836706ca278a007c00301724dc406c40058006008400280c500420014007804702260f0c032816f003f000c372868b003e4cec374844b300a50bc97594fb044a192ca0e8082803f000c4ce92c700ba007c8608019238e508c975400f800605a40898ded0a320794002899d00420f0c0218e8f00fa527437f93710d6200fc6788b85191e311c6628ce9196a1ddc33b88a7001e015c2d1805f085610a443189c3154a2b8c47a8ad30045017e33b87770086255478c8b25163e3f947288a7127d62fa49b388f5175d015e00181e5238e132c06e89fd072603b4104910525e21e6a007c00300420f0c02b86771bda527400786b103ca267474786ff0d2201f43728043105e11bc424884700be218c9eb85bf154a234487a80ed0a7a15bc470882d14ce0ef202bd49d03ca267474793bb026235e4275805729bd00fe0018ded293a003c358807d26e207944ce8e8f0dfe00841e18519008600fc0bc93d3129a5d340b58b25163e15ec6cf8a7112da119416c84f50cc6275c0ba8f3882f3000c6f6800f0d6226741e181e5105e11bc02f85bf02ea13d4249889d22ca20b20bac003083a13347bb8879105a299c219405f800637b4007898a807f28e46bc803f08ca107402f41698006001401080c5004200141e18113024e01940b4816f8d5260220b6cc3d07ce30820b4c0030dae1a2c02e864d0ca214cca11412780061b944ce81e5277604643b886d9156a471c1a6812682331c8c33640a38d524f4a002c003000a1d3c0898021014604643548135825a3c4ca1d412d98460f54638411980061a2c19885b9010d028e00180050071017e02195b8800b000c3a78113000a058c02f8cf1198a33a43f0805527f9017e001874f069e00fc02180550d524f4c3ee905510f2028c7898cab00be32ea051ccad197a017e38a80a280ab015400140058006044c002802107861d3c6628119185619fc2ac4005800600841e1874f069e00fc021812d133a0594198887900be1ac4002866280bf000c0b288790232267409a8e0b29f6)) (q (ReplayFast.packedGroup 6 0x3e002826f0042003c6828023025a01ec03c95e128761ddc1118041221e4f4a020c007107e000435a802100860f541af8c1b0c4a27542738feb163e1ac436186c1223a01740f789028047003c0028057006a341486b400f800a0004010804102c604d2002c003000200841e18e1d02c60014abf800302c600143548001273e25ecb0a400580060bac001800102c600841e190ed00064e7c4bd808700ce01c402d4001815a024c0108001001e02440118065000a018c02a84df00861fdc05c93790c3a4f4c3f88c3308da10840598b31262a373435e90af12823102059c26d2ed502b60078001004231ec1f18c3081270084000800f1a2e0244011800500c602241df409180420014000800f2c96008c1df406581263242031cc9f07c6310a011c0210002003c57f802b00060084000800f15fe03841e18b9100060084000800f1a2e2bfc21a978f05f606540c2846901c2001412e83c30d1e3de432785650ad21dd411c8022801f000c0108001001e4e9417580210002003c9d28005021a019422983e508b1003e00182a5002a0084000800f000a02bc027d3d300631924bdf87eb2d2d00564a38002801f0004002814100060a94007800507325bd421f400f800600049af800e8003000c00280210786010c00a8031009e000405b800921d6014c7af8063011a0244b9793d30fba04dc3f880ad0e2a1af41008ec71dfe3c9462080bd0a2e3ef497540ad800625043fb83b92f7a02b404094fb0f9e4e644f040ad861e000a048c021000a00540008053012202963f293bc8123000401880a2811b30d41f38c1880c7000c0108005002a00048758047009e00c411886790122179c34993d30fba14d46c9401da7a634749de4001800600e4002800103a6005405587f10062085a000c04f00c6005401083c3000212b400e80818c121fdc2a585350add007601083c3000212b40468f33009e00c400a800500860b4400e8da70fba04dc88887f1016a1c2c61a8c410d8e428a00ec03500c6336c660810127a61f74755854b2b7d00060278031000a00046788cc5015a32d2000c04f002a0014059808927a6000c0028015009e02cc0448063010200c430985350e76168c03380210786010c0b5949500025bc44a088570f66590c06180c50cee30dc5b2801d1662373493f841d0fda121c18c92a10149007644080432e82363c00e8b9913a626d45928b2715022a547a38fb90922180c13b40c58a3222042d18b61186a329406d871516662cc47a38dcd151a53cc120911d051603d435286b104e5030e046858d059a20b42fa8515056902ce0278031000a33b46588cc1015b03bc69e40638006179c0318f048103013c0188015000a00d404093d3011303bc9de408199da32c466d80ef1eb9013e0188015000a592c02780a280a7309c1f38c42809f000c01c8015000a592c0188f1f002a0014b258031042e001400a964b27a6001c0568021078612b42e88089072a00540f2810f000a592c01884b1008648d40b5860d0a96013c5928b27163e3f947dc8af11b3e29c4064924d0166146400e89cf145a295453983e900a619dc65d883f075a4fac37f80812de246e45b1887d08160a42040c003095a22ac77e85f90b2a16348e3848680a7146492680c91956329441f80530e2a02045a540b38c1a48d433985d1011a1cec02181190eda1ac44a080b32de219dc85181a516c502ceb258c35195620fc65795cb05a609f4399404f815a00841e184ad011200c4306816b000a48d433985d1011a079439d80152c96010c88e80c50166033c5b0804f16662cd47f28fb90185033e33b85048187032461a8cab107e253436089c71dba426446a827d2075013e059924d003a2e645168cab009e030a062c1190eda1ac44a083fe815b00c400a8005087e1a6c1cc4089800a005430d40318006005401083c30062011c87590ed0112179c056801980061ba434581090c26006402e91e7218208a482d942c815b000c0108005002a022401a810927a640e45bf8c3e8113000c00a8021006243ac02380b7000a0f0c01b861b06c6523c041800321da1a2c02e80710dd2112ca1785491d261d943b395f4806f0024ad883e713f100c601b8002802b001401880ad002a058c3548089036d030e90d894d01661b044d540ad821a00c6019803080f3045c0104057a6be000a018c0051a0a058c22c80152dda0e6200ac003004200541e190ed06c2021a00ac003002a203c00180350062001401c81b68063043400ac0050042058c00a80310067000c4028ed680630ed41ea8458802b000c1758163000a341417182dd08b100160108015006200140198d17274a00f600187fd09c204cc6d8815a80670084018801500ae000c0108d1702264e949d188c3008612ec1528035090627145998b311fce37340689343128205c4b3e4015800600c401080c500620014010801502c657f403d800302a6033c08e833102ca10748e385cd10f254b44a78a8b1cae085200ac003000a054c01880210786010c01c95fd00f6051c00a86930066225c01e4033804200c40a3807b01621b1ca1d95fd006a230c021807507fe2c9458f8b291fce39446cf8acf01a2057c01980790ef20f5407e8ea318d100f63fe80ad007a15248c9403d80060d3c3fe8299238e00f486f92390ab60a4c47d839301ae36c2056c003069e) (ReplayFast.packedGroup 6 0x86512849d2c41007601d8c368017000c00e80030016070c01081728017000c005801da6be00740148f1e803b000c01e85f1000a0074b0e4029a7a6000c2f8935f000a02bc716400b800e00140148def000a230c08780431b4e002c30f802f0fc200d401c8705006601d4a4585532e7e54ac5528b310b0617840ae403996da325c65c8c6d02e21c545988e548067250c000402f99320d1466a40298006001c002846b1186043c02183951a0207f4b3985b327a605c43568aa51662009428c80430b92180438a8a2b23ba0c5c017812a8043001423581d70042044c79a40218006070c002846b03ae1a040fe82a6803b000c01e935f00371afc007400b80060014235968a800f25140004005800224fc0018001087a0014b4a800b0006001c03e8005800224fc001816300020014005c7a3007100160018005000f058c00082310072000c1fc843d0912373c51484f303b20c6420d801b128a0e340b080d2800b000c0008163007227c43d188dc8003000c01083c3000a002c57f93a5000208bca979563073e0df40c4805f032a0bdc02480070d52039468e96de800f252c001400180420014005809d003a0004b7296de8003000c0038005003a00840058001053e4e92003c003000e00844938673000a002c9d28aff078618bc019801d013a000413786b5008622bc02f84a71b4e055402880a124261ddc192802700e21ac477182d72a2e3af40418b25164e2c7c01484fd1fca3c8c538804507ca306c3128feb27d60d9c2c2821a808b002c0028c170cfe324a019c00b000a00840f883e503cd00760018001000a002c00e86a9004200cc04e401d80420014005809d00060074010800b000a0004019d3a515fe22bc789805e803b000c3398021000a002c9d28aff000200d40aa89910c3227ac0138071274e5fda005c0070006001400086b500420f0c005801d1a2e015401980650d7a02e40298063008a1f7408a80890fe21284619815108422c9478c8fe7017a0e3416f893b23e6145c23a405380060084002801d006601940058d1700aa000435a83c310021d6cab0958b07461074022927f164a394402d80e700a5016e16a85d726c5014e0108005003a00cc1e180011a2e02e49bc86b50086036497087e901da0d5461d4045803a008400283bf006700ac005401d80060a94005c003000a0004010800b1a2e007401980b9053d00ce001800b003a592c01080051a2e00041e180e12f1e10d45c88225264211a40ca93c90b2e49bc6d3868d2eb656f200ec021000a002c00e80650002345c1e193791a7a1f749b88a2505aa128c9b1401d800600840058001127611bc0028d1700aa1ad41e1804301c25e3c06f8b91044a4c8408583bd0b2e2c949bc803501da2294728862527a60d54335831f26e1002e010800500160074018803300ae02bc9e940338006008400284bb00470a549e9401d80060084002800b0226000435a8043127603cc03a84bb02160a540478b25163e2ca47f38e5114e22b3c00e87b50906146406886a1004627543a891b90c7e47a4281402380021ad428c8021000a044c04784830d420a540218b15220a0e6c0cd8c6d01f2319a00ec00500021ad4010811300ea0a5402196a71e7222b4148954118f5002e001801d26be000445781871a0a085c0018001003a061c4578d0527a6000c000801d030e22bc682935f000a1ad4b85923502d6008c5928b27163e3f947a38af11c92002c65d86771955002e001935f02d60014b858421000222bca4a8187246a1ad428c839504de010c9f5800b107e1f7c1b3893b2de2349484d81f90b0611e2011c87f024500760018001006a0a7c00184bb000222bc00e8173038a1f8410b401d8006011401083c3100e587c3578001115e24ec25b80350976001435a934327a62c947f3800f23d602f4011801d04bd008e001819500d20e4c09d810308ba510200ec003000e000401a86b509761464047893b000a4d0c5928fe7115e17549e9800f0c7e145c0218f391fd647ac0538b29159e3d1c7288045100e1abc25b839504de043c01081670e72033427589df0ba2183c52b857307d214f42a384bd0e0e368ca208a2d197632f44458404801f291c6564005800600040108005001e43ac011801d027202a403580ca803b007400380210002001400790eb0046026435a8009025e1adc04686790a3200cc5528da51b9a18fc83293d30a2e20bc250806e803b0084007800521d6008c04c8053021200d400e403380060084002800f025e00048758e1d01da1ad411685ed07ce30da011c00300020014010800f21d612541e18023132a04e4147964b09f213cc0c2844b27a601c4354402380420014007816d000243ac004812f00061ad435b8e1d01da24ec1ff8035164a394411693bf186d003e00180390006003c0008f331c3a00841e1802327364f1c9c040238046003c0028033008303bc0448cec8067000c00280010cde369a011c09f001f000406380030072001401a96ab000200d40079469020d003e01a9809000b00cc010800502c6003ca1d80232dca5782011c0010efa000c0108163000a50ec00086b500f6003c05886bd0cf2350caf0893b13260d3c1ff93d3164a1f743f08fe7025a47ac06a889f017a0a1485584be801f000c007874f160d003e001800500020084007812902c65784a1d80c10445))) (q (q (ReplayFast.packedGroup 6 0x3c3548029291500360078017001a2c1c00e400d8032003c0028001003e2bfc0064019801e005c002800100fa007410e8099002b43ac3ab400f801e00bca4580150036005a007c001127e005c9b88d050002016c00c8015001e00cc03a86ad007600dc4ce80db08ca00940008dbf1289009601280168077000402d8005011e122406d807b133a07a40d59748806f005c00a9371000a19e40a64019802e05cc3f081c4802b00640028d0b003200bc00b93711a0a000401e80ad002a1d5a017c017000a02743f0805e8033005c9b88d05000a000405a8045006602240388035029a000406480b500b60014244807b22a22cb4167841a802f005c002847b0786006401780cb21d6008c57f402f803211ec00b800500522bfc9d280c3002d00ae1f28c2680530f0c00280930002016c03e806721d6023c96e906100e5006623d8017000a00a423d83c3002e0014000807d0112011c87580c727a6006401a402995fe030c9d240238002016c0028079011e031404985af1c21007e028880301c21d14437806f014d005e00280a3000a005c00f8d31000a000402d80790176122470882e70135007e0178017803e005c0028023005211c2011c005000200f4050809f00da127499980830152019c02e93d30ce6009c01a401f803e0014011802a806301a4162806f00e1008e00f8017000a0484392401f800a028c00b80111b4d002e000805b000a1ff40648087016a0d3c042808b019a122c4ce800b0761005e0118017003e11ec0028037016d007e9e9803127a6005c002802b002e00d423d8005008e0f0c00f90ea80630014354402f800a00ae57f847a802f005c00280a2802f008c01480050056005c22c8077087d00ae0028724802f000401e80ad002d00a60008045011202d40388da6804302d406840179b4e005699d803e80172cb403d40058016005c0e98005076e00843f8802f0155001600b80050056036400b8217002e0054014402b80aa11ea00bc0050016013c3ee802b002e01940188017809e1f74020801700160014000803b00ae018406b80c10162000c2e387a90ade1cb40408f8526c5019605789e8806300ac0278005001600c2030c04f0fba010400b800b000a000402b904101b9015e01d80eb2c9500ae02780170016015c015964a809f00140308065009e34f4b50406580c2038a027c04f00c3010404b800500c2000c0328d3d01710196002807e80c3025c052800501be34f4655806100ca349a030c03b0082018400b40df8076010400b800501d6037a071c017000a015c32b40df800a1c82027c00527150106010804f0082037c0278021000a34f403fd37908f501060278021002e0014020807f0cad010602780970081013e000893f01b2005c02b80210016013a010c00b0042341206fc0050173019423d40a580161b9a04bc0df002d013e21f8d3d0731008606c801d814a025a00bc005003a00840278035002e522c3ee873e806300c4088402f805e032a027c021003a0014005804e80830014020404f806a013c08840218056007400280210083345c0058746803b001400580010172010449f8f9b003a369c88887f1026e327c2598cb0816312740584041808200140058140817300ac00080410172002c30d40b98172106404f4041800a002c073804113d203640714041806a002c000893f01d2036402093d281d3002c0028f9b01ce0e64171843f09660e1a073c02b01c700d4005961480070e7c00140e19e2a000a06ecafd000501ce039800281b7382c00140d9854a000a06bd2d7000503564bb800281a70c9400140d188a2000a067cba100050336483800281975b1c001407f80fe000a064cd110005031e2f38002818b4bac00140c385d6000a060d589000502fe05f8002817750b400140b9886a000a041c083000502160428002810f021c00140b586e6000a059cd71000502c6b108002815f583400140ada64e000a054cee30005029ea3280028143431c001409f8b4a000a049cf5f0005024696c8002811f373c001408da5b6000a044d0ed000501f6719800280f738e4001407987d6000a037c0e3000501ae1c2800280d30e440014067871a000a031c44500050176223800280b710f40014053844a000a028c22f000501261108002808b0fdc001403d87da000a01dc3ef000500be1fd80028017002c011c93f0001008625d8002802f008c23d400b8006002c0028001054a00bc3488619007a14e40018001001600bc3488619007a005c01582a50076008201ec003002e2004152814b05921d6c96c806901ba3d6c0ac825126de00f497d8a09017500f600192d9203a4bea01dc0051a2e00e43a9856b197900e661a87e9195900be0018001000a002c1528017005d0086001800b000200141528657002f000c3ad8afc801700140058021002d00a6002801782e6015400b40218016008401480051a2e11ec01c948a8053002c00280211a2e596400180e1001600140108d170052186434880010ff60524b9a803b26761ba49ab946502ae23ec480822500ea54b43b4875501fe03a48bd8465037900ee4798002804300a40058001004200ec9b8800527a602e4b2c403b80065e3c21a82fb088e053a01cc0390cee4df201ccc350fde32aa010c021000500a6002800b005200be68b875680431fec0104029800600046d387dd26e2) (ReplayFast.packedGroup 4 0x3c3458619009a5cd42998091011a019c037808300a601c2008c003000a001c57f803300ea005cb258047001a0004021800f0d16013445c85170a66049404886b10c962534a458069164a301c1048fe529421de43cf400f800600140038aff0ead001e00180172c960014006800100b6004401680148007000449f800d000a0004003972f00fa000cb014007800e001400786a90032522c00b8005013a1fac0158c9e8033001c0078005001a1aa40008013036d003e0038005001e11c400b800d0fba0252007c017001a1f74000805b016a032402280bf010e02240108071010608c42a482bd250216241518144800f0004003807d001a0014001972f2c05001e0038005001a003c35481212c05001e0008045001e092c02d80050d52001c01980751c3202f4033400f8016003400b87dd000a000409093a5291619cc01a86192e6a003c00c86ed2676009c034808304ae0b1200cc00f001a0004069804904ae00c2007c00b001a0014000809100c6017429989eb0dd2009c32781a1028601ac12b88e52c55002e00680d500150036007800d0032006c00e80170fba001400fc0cf2915007600b801d001e0014a4a87e500b1006e00c800d000a006c57f948b002e00e400294950d0a03ea00dc00f01ca006400680050d52580a00cc005001a)) (q (ReplayFast.packedGroup 2 0x67a003c001001a000c00b8005050e004c00586a908f9000e0028003001e43ac0068de5000d003e003800d001e0014b97800300460e92007c00d0212001e0018005000e1aa41d28003000e0014354963d0002003400b87dd000a01e470882390165001e00180172c960014023800d0fba000400380110806) (q (ReplayFast.packedGroup 1 0x5c3ee800d0006001c0e983b70fe25cbc055807d003d001e0018007000a079c0f883e51f26012a003c007001a000c000807d000a0024b97893f1c12) (ReplayFast.packedGroup 0 0x1000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438095 : (runProg 6 (evenMask 217) (s2438095,get4 s2438095 0) p2438095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h64 h100 h107 h125 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u100 Z2685 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z821 65),Z3445,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1425 u124 124),Z4006,(R Z1425 u124 124),(R Z1425 u124 124)⟩,Z2025⟩,⟨⟨(R u71 Z303 71),Z2811,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z967,Z3645,Z967,Z967⟩,⟨Z1550,Z4081,Z1550,Z1550⟩,(R u60 Z2235 60)⟩,⟨⟨Z503,Z2911,Z503,Z503⟩,⟨Z1105,Z3827,Z1105,Z1105⟩,(R u1 Z1647 1),Z2383⟩,⟨⟨(R u70 Z668 70),(R u125 Z3251 125),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1295 u58 58),Z3935,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1866,(R u57 Z2502 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2725 u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z3505,Z873,Z873⟩,⟨Z1485,Z4025,Z1485,Z1485⟩,(R u57 Z2072 57)⟩,⟨⟨Z368,Z2838,Z368,Z368⟩,⟨Z988,Z3715,Z988,Z988⟩,⟨Z1578,Z4100,Z1578,Z1578⟩,(R Z2299 u61 61)⟩,⟨⟨Z551,(R u57 Z3014 57),Z551,Z551⟩,⟨(R u71 Z1148 71),Z3874,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1715 u36 36),Z2404⟩,⟨⟨(R u7 Z703 7),(R Z3312 u124 124),(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1330,Z3952,Z1330,Z1330⟩,(R Z1904 u69 69),(R Z2567 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2765,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,Z3566,Z902,Z902⟩,⟨Z1510,Z4043,Z1510,Z1510⟩,(R Z2140 u58 58)⟩,⟨⟨Z427,Z2858,Z427,Z427⟩,⟨(R Z1027 u5 5),Z3749,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R Z1609 u64 64),(R Z4128 u107 107),(R Z1609 u64 64),(R Z1609 u64 64)⟩,Z2337⟩,⟨⟨Z577,(R u125 (R u121 Z3148 121) 125),Z577,Z577⟩,⟨Z1191,Z3899,Z1191,Z1191⟩,Z1763,Z2440⟩,⟨⟨Z745,Z3341,Z745,Z745⟩,⟨(R (R Z1374 u89 89) u123 123),Z3970,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1941 70),Z2607⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2791,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z937,Z3602,Z937,Z937⟩,⟨Z1532,Z4062,Z1532,Z1532⟩,Z2177⟩,⟨⟨Z463,Z2892,Z463,Z463⟩,⟨(R u6 Z1069 6),Z3787,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1625,Z4147,Z1625,Z1625⟩,Z2361⟩,⟨⟨(R Z628 u69 69),Z3198,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u57 Z1231 57),Z3917,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u100 Z1836 100),Z2473⟩,⟨⟨Z778,Z3415,Z778,Z778⟩,⟨(R u60 Z1391 60),Z3988,(R u60 Z1391 60),(R u60 Z1391 60)⟩,(R u7 Z1977 7),(R u60 Z2649 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2695 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3470,Z845,Z845⟩,⟨Z1433,Z4012,Z1433,Z1433⟩,Z2039⟩,⟨⟨(R u71 Z311 71),Z2817,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z975,Z3665,Z975,Z975⟩,⟨Z1561,Z4085,Z1561,Z1561⟩,(R Z2245 u36 36)⟩,⟨⟨(R Z524 u107 107),(R u57 Z2926 57),(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u7 Z1118 7),Z3832,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1656 1),Z2387⟩,⟨⟨(R u70 Z676 70),(R Z3262 u123 123),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1312,Z3939,Z1312,Z1312⟩,Z1879,Z2541⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2730,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z880,Z3517,Z880,Z880⟩,⟨Z1490,Z4030,Z1490,Z1490⟩,(R u57 Z2080 57)⟩,⟨⟨(R u1 Z377 1),Z2843,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z998,Z3721,Z998,Z998⟩,⟨Z1583,Z4115,Z1583,Z1583⟩,(R u125 Z2310 125)⟩,⟨⟨Z556,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188),Z556,Z556⟩,⟨(R u71 Z1155 71),Z3878,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1721 100),Z2416⟩,⟨⟨(R u71 Z714 71),Z3319,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1345,Z3958,Z1345,Z1345⟩,(R u6 Z1914 6),Z2586⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2771,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z913,Z3572,Z913,Z913⟩,⟨Z1514,Z4048,Z1514,Z1514⟩,Z2158⟩,⟨⟨Z437,Z2866,Z437,Z437⟩,⟨Z1045,Z3759,Z1045,Z1045⟩,⟨(R Z1613 u64 64),Z4133,(R Z1613 u64 64),(R Z1613 u64 64)⟩,Z2342⟩,⟨⟨Z590,Z3158,Z590,Z590⟩,⟨Z1200,Z3903,Z1200,Z1200⟩,(R u100 Z1775 100),(R Z2456 u64 64)⟩,⟨⟨Z755,Z3376,Z755,Z755⟩,⟨(R u60 Z1379 60),Z3976,(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R u70 Z1949 70),Z2618⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2796,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z947,Z3614,Z947,Z947⟩,⟨Z1536,(R Z4067 u107 107),Z1536,Z1536⟩,Z2191⟩,⟨⟨Z472,Z2896,Z472,Z472⟩,⟨(R u6 Z1076 6),Z3794,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1629,Z4152,Z1629,Z1629⟩,Z2366⟩,⟨⟨(R u6 Z635 6),(R (R Z3232 u61 61) u64 64),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1269,Z3921,Z1269,Z1269⟩,(R u100 Z1841 100),Z2477⟩,⟨⟨Z787,Z3422,Z787,Z787⟩,⟨Z1396,Z3994,Z1396,Z1396⟩,(R u71 Z1993 71),(R u60 Z2656 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2706,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z3485,Z854,Z854⟩,⟨(R Z1450 u61 61),Z4016,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2045⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2823,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z979,Z3690,Z979,Z979⟩,⟨Z1565,Z4091,Z1565,Z1565⟩,(R u100 Z2267 100)⟩,⟨⟨Z528,(R u60 (R u57 Z3000 57) 60),Z528,Z528⟩,⟨(R u7 Z1126 7),Z3839,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1673 65),Z2392⟩,⟨⟨Z686,Z3298,Z686,Z686⟩,⟨(R (R Z1320 u89 89) u122 122),Z3944,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1884,Z2548⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2754,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z889,Z3524,Z889,Z889⟩,⟨Z1494,Z4034,Z1494,Z1494⟩,Z2119⟩,⟨⟨(R u1 Z386 1),Z2847,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1002,Z3727,Z1002,Z1002⟩,⟨Z1587,Z4119,Z1587,Z1587⟩,Z2329⟩,⟨⟨Z564,(R (R (R u60 (R Z3078 u58 58) 60) u64 64) u188 188),Z564,Z564⟩,⟨Z1168,Z3882,Z1168,Z1168⟩,Z1727,(R Z2429 u107 107)⟩,⟨⟨(R u71 Z723 71),Z3325,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1353,Z3962,Z1353,Z1353⟩,(R u6 Z1921 6),(R (R Z2591 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2782,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z924,Z3578,Z924,Z924⟩,⟨Z1522,(R Z4053 u107 107),Z1522,Z1522⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨Z448,(R Z2883 u64 64),Z448,Z448⟩,⟨(R Z1054 u69 69),Z3763,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1617,Z4138,Z1617,Z1617⟩,Z2348⟩,⟨⟨(R Z602 u5 5),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1210,Z3907,Z1210,Z1210⟩,(R u100 Z1826 100),(R Z2461 u64 64)⟩,⟨⟨Z763,Z3384,Z763,Z763⟩,⟨Z1383,Z3980,Z1383,Z1383⟩,Z1958,Z2639⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2802,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z952,Z3620,Z952,Z952⟩,⟨Z1540,Z4071,Z1540,Z1540⟩,Z2196⟩,⟨⟨Z481,Z2901,Z481,Z481⟩,⟨(R u70 Z1091 70),Z3806,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1634,Z4157,Z1634,Z1634⟩,Z2371⟩,⟨⟨(R u6 Z647 6),(R Z3236 u64 64),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1274,Z3925,Z1274,Z1274⟩,(R u100 Z1847 100),Z2485⟩,⟨⟨(R u1 Z795 1),Z3428,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1406,Z3998,Z1406,Z1406⟩,(R u71 Z2000 71),(R u60 Z2665 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z3495,Z863,Z863⟩,⟨(R u125 Z1458 125),Z4021,(R u125 Z1458 125),(R u125 Z1458 125)⟩,(R u100 Z2054 100)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2834,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z983,Z3708,Z983,Z983⟩,⟨Z1570,Z4095,Z1570,Z1570⟩,Z2280⟩,⟨⟨Z539,(R u57 Z3010 57),Z539,Z539⟩,⟨(R u71 Z1139 71),Z3861,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1698,Z2396⟩,⟨⟨(R u7 Z695 7),Z3305,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1324,Z3948,Z1324,Z1324⟩,(R Z1900 u69 69),(R Z2562 u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2760,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z896,Z3550,Z896,Z896⟩,⟨Z1500,Z4039,Z1500,Z1500⟩,Z2128⟩,⟨⟨(R u65 Z405 65),Z2854,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1013,Z3735,Z1013,Z1013⟩,⟨Z1593,(R Z4124 u107 107),Z1593,Z1593⟩,Z2333⟩,⟨⟨Z569,(R u125 (R u121 Z3138 121) 125),Z569,Z569⟩,⟨Z1181,Z3886,Z1181,Z1181⟩,Z1736,(R Z2434 u107 107)⟩,⟨⟨(R u71 Z730 71),Z3333,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1370 u89 89) u123 123),Z3966,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1926,Z2597⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2786,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z929,Z3589,Z929,Z929⟩,⟨Z1528,Z4057,Z1528,Z1528⟩,Z2171⟩,⟨⟨Z454,Z2888,Z454,Z454⟩,⟨(R u6 Z1060 6),Z3780,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1621,Z4142,Z1621,Z1621⟩,Z2357⟩,⟨⟨Z612,(R u125 Z3186 125),Z612,Z612⟩,⟨(R u57 Z1223 57),Z3911,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1831 100),Z2467⟩,⟨⟨Z771,Z3390,Z771,Z771⟩,⟨Z1387,Z3984,Z1387,Z1387⟩,(R u7 Z1968 7),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2806,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z958,Z3639,Z958,Z958⟩,⟨Z1545,Z4076,Z1545,Z1545⟩,Z2227⟩,⟨⟨Z495,Z2907,Z495,Z495⟩,⟨(R u70 Z1099 70),Z3823,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1638,Z4163,Z1638,Z1638⟩,Z2379⟩,⟨⟨(R u6 Z653 6),(R u125 Z3241 125),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1291 u58 58),Z3929,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u100 Z1851 100),(R u57 Z2493 57)⟩,⟨⟨(R u1 Z806 1),Z3434,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1413,Z4002,Z1413,Z1413⟩,Z2005,Z2677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2686,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z824 65),Z3446,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1426 u124 124),Z4007,(R Z1426 u124 124),(R Z1426 u124 124)⟩,(R Z2033 u36 36)⟩,⟨⟨(R u71 Z308 71),Z2813,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z970,Z3651,Z970,Z970⟩,⟨Z1552,Z4082,Z1552,Z1552⟩,Z2236⟩,⟨⟨Z506,(R u57 Z2920 57),Z506,Z506⟩,⟨Z1110,Z3828,Z1110,Z1110⟩,(R u1 Z1650 1),Z2384⟩,⟨⟨(R u70 Z670 70),(R u125 Z3252 125),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1306,Z3936,Z1306,Z1306⟩,Z1869,(R u57 Z2503 57)⟩⟩,⟨⟨⟨Z35,(R Z2726 u61 61),Z35,Z35⟩,⟨Z875,Z3509,Z875,Z875⟩,⟨Z1486,Z4026,Z1486,Z1486⟩,(R u57 Z2074 57)⟩,⟨⟨(R u1 Z370 1),Z2839,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z989,Z3716,Z989,Z989⟩,⟨Z1579,Z4101,Z1579,Z1579⟩,(R Z2301 u61 61)⟩,⟨⟨Z552,(R u57 Z3015 57),Z552,Z552⟩,⟨(R u71 Z1150 71),Z3875,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1716 u36 36),Z2410⟩,⟨⟨(R u7 Z704 7),(R Z3313 u124 124),(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1334,Z3953,Z1334,Z1334⟩,Z1905,Z2579⟩⟩,⟨⟨⟨Z141,Z2767,Z141,Z141⟩,⟨Z903,Z3568,Z903,Z903⟩,⟨Z1511,Z4044,Z1511,Z1511⟩,(R Z2141 u58 58)⟩,⟨⟨Z431,Z2859,Z431,Z431⟩,⟨Z1031,Z3756,Z1031,Z1031⟩,⟨(R Z1610 u64 64),(R Z4130 u107 107),(R Z1610 u64 64),(R Z1610 u64 64)⟩,Z2339⟩,⟨⟨Z578,(R u125 (R u121 Z3149 121) 125),Z578,Z578⟩,⟨Z1194,Z3900,Z1194,Z1194⟩,(R Z1768 u36 36),Z2442⟩,⟨⟨Z749,Z3372,Z749,Z749⟩,⟨Z1375,Z3971,Z1375,Z1375⟩,(R u70 Z1944 70),Z2613⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2792,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z939,Z3610,Z939,Z939⟩,⟨Z1533,Z4063,Z1533,Z1533⟩,Z2179⟩,⟨⟨Z466,Z2893,Z466,Z466⟩,⟨(R u6 Z1071 6),Z3789,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1626,Z4148,Z1626,Z1626⟩,Z2362⟩,⟨⟨(R Z631 u69 69),(R Z3210 u122 122),(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u57 Z1232 57),Z3918,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u100 Z1837 100),Z2474⟩,⟨⟨Z781,Z3417,Z781,Z781⟩,⟨(R u60 Z1393 60),Z3989,(R u60 Z1393 60),(R u60 Z1393 60)⟩,(R u7 Z1978 7),Z2651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2700,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z846,Z3471,Z846,Z846⟩,⟨Z1439,Z4013,Z1439,Z1439⟩,Z2040⟩,⟨⟨(R u71 Z312 71),Z2819,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z976,Z3670,Z976,Z976⟩,⟨Z1562,Z4086,Z1562,Z1562⟩,(R u100 Z2260 100)⟩,⟨⟨(R Z525 u107 107),(R u57 Z2927 57),(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u7 Z1120 7),Z3833,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1658 1),Z2388⟩,⟨⟨(R u70 Z677 70),Z3292,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1317 u89 89) u122 122),Z3940,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1880,Z2542⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2742,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z882,Z3519,Z882,Z882⟩,⟨Z1491,Z4031,Z1491,Z1491⟩,(R u57 Z2081 57)⟩,⟨⟨(R u1 Z379 1),Z2844,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z999,Z3722,Z999,Z999⟩,⟨Z1584,Z4116,Z1584,Z1584⟩,(R u125 Z2316 125)⟩,⟨⟨Z557,(R (R (R u60 (R Z3074 u58 58) 60) u64 64) u188 188),Z557,Z557⟩,⟨(R u71 Z1156 71),Z3879,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1722 100),Z2418⟩,⟨⟨(R u71 Z717 71),Z3320,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1346,(R Z3959 u107 107),Z1346,Z1346⟩,(R u6 Z1915 6),(R (R Z2588 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2776,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z916,Z3574,Z916,Z916⟩,⟨Z1518,Z4049,Z1518,Z1518⟩,Z2161⟩,⟨⟨Z440,Z2872,Z440,Z440⟩,⟨Z1048,Z3760,Z1048,Z1048⟩,⟨Z1614,Z4134,Z1614,Z1614⟩,Z2343⟩,⟨⟨Z596,Z3178,Z596,Z596⟩,⟨Z1202,Z3904,Z1202,Z1202⟩,(R u100 Z1778 100),(R Z2458 u64 64)⟩,⟨⟨Z758,Z3378,Z758,Z758⟩,⟨Z1380,Z3977,Z1380,Z1380⟩,(R u70 Z1950 70),Z2619⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2797,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z948,Z3615,Z948,Z948⟩,⟨Z1537,Z4068,Z1537,Z1537⟩,Z2193⟩,⟨⟨Z473,Z2898,Z473,Z473⟩,⟨(R u6 Z1077 6),Z3801,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1630,Z4153,Z1630,Z1630⟩,Z2367⟩,⟨⟨(R u6 Z638 6),(R (R Z3233 u61 61) u64 64),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1270,Z3922,Z1270,Z1270⟩,(R u100 Z1842 100),Z2482⟩,⟨⟨Z789,Z3424,Z789,Z789⟩,⟨Z1402,(R Z3995 u107 107),Z1402,Z1402⟩,(R u71 Z1994 71),(R u60 Z2658 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,Z3488,Z856,Z856⟩,⟨(R Z1451 u61 61),Z4017,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u100 Z2048 100)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2824,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z980,Z3691,Z980,Z980⟩,⟨Z1566,(R Z4092 u107 107),Z1566,Z1566⟩,(R (R Z2272 u107 107) u124 124)⟩,⟨⟨Z530,(R u60 (R u57 Z3001 57) 60),Z530,Z530⟩,⟨(R u7 Z1127 7),Z3840,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1679 65),Z2393⟩,⟨⟨(R u7 Z688 7),Z3299,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1321 u122 122),Z3945,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1889,Z2553⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2755,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,Z3545,Z892,Z892⟩,⟨Z1496,Z4035,Z1496,Z1496⟩,Z2121⟩,⟨⟨Z391,Z2849,Z391,Z391⟩,⟨Z1003,Z3729,Z1003,Z1003⟩,⟨Z1588,Z4121,Z1588,Z1588⟩,Z2330⟩,⟨⟨Z566,(R u125 (R u121 Z3132 121) 125),Z566,Z566⟩,⟨Z1170,Z3883,Z1170,Z1170⟩,(R u100 Z1730 100),(R Z2430 u107 107)⟩,⟨⟨(R u71 Z726 71),Z3327,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1354,Z3963,Z1354,Z1354⟩,(R u6 Z1923 6),(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2783,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z925,Z3579,Z925,Z925⟩,⟨Z1523,Z4054,Z1523,Z1523⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z450,(R Z2884 u64 64),Z450,Z450⟩,⟨(R Z1055 u69 69),Z3775,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨Z1618,Z4139,Z1618,Z1618⟩,Z2351⟩,⟨⟨Z607,(R (R Z3182 u61 61) u64 64),Z607,Z607⟩,⟨Z1212,Z3908,Z1212,Z1212⟩,(R u100 Z1827 100),Z2462⟩,⟨⟨Z766,Z3385,Z766,Z766⟩,⟨(R u60 Z1384 60),Z3981,(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u7 Z1962 7),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z2803,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z953,Z3632,Z953,Z953⟩,⟨Z1541,Z4072,Z1541,Z1541⟩,Z2223⟩,⟨⟨Z484,Z2903,Z484,Z484⟩,⟨(R u70 Z1093 70),Z3810,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1635,Z4158,Z1635,Z1635⟩,Z2372⟩,⟨⟨(R u6 Z648 6),(R Z3237 u61 61),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1275,Z3926,Z1275,Z1275⟩,(R u100 Z1848 100),Z2486⟩,⟨⟨(R u1 Z798 1),Z3430,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1407,Z3999,Z1407,Z1407⟩,(R u71 Z2002 71),(R Z2670 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2721 u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,Z3498,Z866,Z866⟩,⟨(R Z1475 u89 89),(R Z4022 u107 107),(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2061⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2835,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z984,Z3710,Z984,Z984⟩,⟨Z1571,Z4096,Z1571,Z1571⟩,Z2283⟩,⟨⟨Z540,(R u57 Z3011 57),Z540,Z540⟩,⟨(R u71 Z1142 71),Z3866,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1699,Z2398⟩,⟨⟨(R u7 Z697 7),Z3306,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1325,Z3949,Z1325,Z1325⟩,(R Z1901 u69 69),(R Z2563 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2761,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z3551,Z897,Z897⟩,⟨Z1502,Z4040,Z1502,Z1502⟩,Z2130⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z2855,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1019,Z3737,Z1019,Z1019⟩,⟨Z1598,(R Z4125 u107 107),Z1598,Z1598⟩,Z2334⟩,⟨⟨Z574,(R u125 (R u121 Z3142 121) 125),Z574,Z574⟩,⟨Z1184,Z3895,Z1184,Z1184⟩,Z1744,Z2435⟩,⟨⟨(R u71 Z732 71),Z3335,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1371 u89 89) u123 123),Z3967,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1935 70),Z2598⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2787,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z931,Z3591,Z931,Z931⟩,⟨Z1529,Z4058,Z1529,Z1529⟩,Z2172⟩,⟨⟨Z457,Z2889,Z457,Z457⟩,⟨(R u6 Z1063 6),Z3783,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1622,Z4143,Z1622,Z1622⟩,Z2358⟩,⟨⟨Z616,(R u125 Z3192 125),Z616,Z616⟩,⟨(R u57 Z1225 57),Z3912,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1832 100),Z2468⟩,⟨⟨Z772,Z3408,Z772,Z772⟩,⟨(R u60 Z1388 60),Z3985,(R u60 Z1388 60),(R u60 Z1388 60)⟩,(R u7 Z1971 7),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2807,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z961,Z3641,Z961,Z961⟩,⟨Z1546,Z4077,Z1546,Z1546⟩,(R u60 Z2229 60)⟩,⟨⟨Z496,Z2908,Z496,Z496⟩,⟨(R u70 Z1100 70),Z3824,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1639,Z4164,Z1639,Z1639⟩,Z2380⟩,⟨⟨(R u70 Z661 70),Z3245,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1292 u58 58),Z3930,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1852,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z808 1),Z3437,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1415,Z4003,Z1415,Z1415⟩,Z2011,(R u100 Z2679 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u100 Z2689 100),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z830 65),Z3467,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1427 u124 124),Z4008,(R Z1427 u124 124),(R Z1427 u124 124)⟩,(R Z2034 u36 36)⟩,⟨⟨(R u71 Z309 71),Z2814,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z972,Z3661,Z972,Z972⟩,⟨Z1553,Z4083,Z1553,Z1553⟩,(R u60 Z2239 60)⟩,⟨⟨Z512,(R u57 Z2921 57),Z512,Z512⟩,⟨(R u7 Z1113 7),Z3829,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1653 1),Z2385⟩,⟨⟨(R u70 Z673 70),(R u125 Z3253 125),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1307,Z3937,Z1307,Z1307⟩,(R Z1874 u5 5),(R u57 Z2505 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u125 Z2728 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z876,Z3510,Z876,Z876⟩,⟨Z1487,Z4027,Z1487,Z1487⟩,(R u57 Z2076 57)⟩,⟨⟨(R u1 Z373 1),Z2840,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z990,Z3718,Z990,Z990⟩,⟨Z1581,(R Z4113 u107 107),Z1581,Z1581⟩,(R Z2302 u61 61)⟩,⟨⟨Z554,(R u60 Z3060 60),Z554,Z554⟩,⟨(R u71 Z1152 71),Z3876,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1717 u36 36),Z2411⟩,⟨⟨(R u7 Z706 7),Z3317,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1336,Z3954,Z1336,Z1336⟩,(R u6 Z1909 6),Z2580⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2768,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z905,Z3569,Z905,Z905⟩,⟨Z1512,Z4046,Z1512,Z1512⟩,(R Z2142 u58 58)⟩,⟨⟨Z433,Z2860,Z433,Z433⟩,⟨Z1035,Z3757,Z1035,Z1035⟩,⟨(R Z1611 u64 64),(R Z4131 u107 107),(R Z1611 u64 64),(R Z1611 u64 64)⟩,Z2340⟩,⟨⟨Z579,(R u125 (R u121 Z3150 121) 125),Z579,Z579⟩,⟨Z1196,Z3901,Z1196,Z1196⟩,(R Z1769 u36 36),Z2446⟩,⟨⟨Z751,Z3373,Z751,Z751⟩,⟨Z1376,Z3972,Z1376,Z1376⟩,(R u70 Z1946 70),Z2615⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2793,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z942,Z3611,Z942,Z942⟩,⟨Z1534,Z4064,Z1534,Z1534⟩,Z2181⟩,⟨⟨Z468,Z2894,Z468,Z468⟩,⟨(R u6 Z1073 6),Z3791,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1627,Z4149,Z1627,Z1627⟩,Z2363⟩,⟨⟨(R Z632 u69 69),Z3211,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u57 Z1234 57),(R Z3919 u107 107),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z1838 100),Z2475⟩,⟨⟨Z784,Z3418,Z784,Z784⟩,⟨(R u60 Z1394 60),Z3990,(R u60 Z1394 60),(R u60 Z1394 60)⟩,(R u71 Z1988 71),(R u60 Z2652 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2701,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3472,Z847,Z847⟩,⟨Z1440,Z4014,Z1440,Z1440⟩,(R u100 Z2042 100)⟩,⟨⟨(R u71 Z313 71),Z2820,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z977,Z3675,Z977,Z977⟩,⟨Z1563,Z4088,Z1563,Z1563⟩,Z2262⟩,⟨⟨(R Z526 u107 107),(R u57 Z2928 57),(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u7 Z1122 7),Z3835,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1659 1),Z2389⟩,⟨⟨(R u70 Z679 70),Z3293,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1318 u89 89) u122 122),Z3942,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1881,Z2545⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2749 u113 113),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z884,Z3521,Z884,Z884⟩,⟨Z1492,Z4032,Z1492,Z1492⟩,(R u57 Z2083 57)⟩,⟨⟨(R u1 Z382 1),Z2845,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1000,Z3724,Z1000,Z1000⟩,⟨Z1585,Z4117,Z1585,Z1585⟩,(R u125 Z2318 125)⟩,⟨⟨Z559,(R (R (R u60 (R Z3075 u58 58) 60) u64 64) u188 188),Z559,Z559⟩,⟨Z1158,Z3880,Z1158,Z1158⟩,Z1724,Z2422⟩,⟨⟨(R u71 Z720 71),Z3321,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1347,(R Z3960 u107 107),Z1347,Z1347⟩,(R u6 Z1918 6),(R (R Z2589 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2780,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z919,Z3575,Z919,Z919⟩,⟨Z1519,Z4050,Z1519,Z1519⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨Z442,(R Z2880 u64 64),Z442,Z442⟩,⟨(R Z1051 u69 69),Z3761,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1615,Z4135,Z1615,Z1615⟩,Z2345⟩,⟨⟨Z599,(R (R (R Z3179 u58 58) u61 61) u64 64),Z599,Z599⟩,⟨Z1204,Z3905,Z1204,Z1204⟩,Z1784,(R Z2459 u64 64)⟩,⟨⟨Z760,Z3380,Z760,Z760⟩,⟨Z1381,Z3978,Z1381,Z1381⟩,(R u70 Z1951 70),Z2620⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2800,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z950,Z3616,Z950,Z950⟩,⟨Z1538,Z4069,Z1538,Z1538⟩,Z2194⟩,⟨⟨Z474,Z2899,Z474,Z474⟩,⟨(R u70 Z1086 70),Z3803,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1632,Z4154,Z1632,Z1632⟩,Z2368⟩,⟨⟨(R u6 Z642 6),(R (R Z3234 u61 61) u64 64),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1271,Z3923,Z1271,Z1271⟩,(R u100 Z1844 100),Z2483⟩,⟨⟨Z791,Z3425,Z791,Z791⟩,⟨Z1403,(R Z3996 u107 107),Z1403,Z1403⟩,(R u71 Z1997 71),Z2660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z858,Z3489,Z858,Z858⟩,⟨(R Z1453 u61 61),Z4018,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u100 Z2049 100)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2829,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z981,Z3696,Z981,Z981⟩,⟨Z1567,Z4093,Z1567,Z1567⟩,Z2276⟩,⟨⟨Z531,(R u60 (R u57 Z3002 57) 60),Z531,Z531⟩,⟨(R u7 Z1129 7),Z3841,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1687 u105 105) u113 113),Z2394⟩,⟨⟨(R u7 Z691 7),Z3300,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1322,Z3946,Z1322,Z1322⟩,Z1890,Z2554⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2758,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,Z3546,Z894,Z894⟩,⟨Z1497,Z4037,Z1497,Z1497⟩,Z2122⟩,⟨⟨(R u65 Z396 65),Z2850,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1004,Z3732,Z1004,Z1004⟩,⟨Z1589,Z4122,Z1589,Z1589⟩,Z2331⟩,⟨⟨Z567,(R u125 (R u121 Z3136 121) 125),Z567,Z567⟩,⟨Z1172,Z3884,Z1172,Z1172⟩,(R u100 Z1731 100),(R Z2431 u107 107)⟩,⟨⟨(R u71 Z727 71),Z3328,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1356,Z3964,Z1356,Z1356⟩,(R u6 Z1924 6),Z2594⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2784,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z926,Z3581,Z926,Z926⟩,⟨Z1525,Z4055,Z1525,Z1525⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z451,(R Z2885 u64 64),Z451,Z451⟩,⟨(R Z1056 u69 69),Z3776,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1619,Z4140,Z1619,Z1619⟩,Z2353⟩,⟨⟨Z609,(R (R Z3183 u58 58) u61 61),Z609,Z609⟩,⟨Z1213,Z3909,Z1213,Z1213⟩,(R u100 Z1828 100),Z2464⟩,⟨⟨Z768,Z3386,Z768,Z768⟩,⟨(R u60 Z1385 60),Z3982,(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u7 Z1965 7),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z2804,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z955,Z3633,Z955,Z955⟩,⟨Z1543,Z4073,Z1543,Z1543⟩,Z2224⟩,⟨⟨Z490,Z2904,Z490,Z490⟩,⟨(R u70 Z1095 70),Z3817,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1636,Z4160,Z1636,Z1636⟩,Z2374⟩,⟨⟨(R u6 Z650 6),(R u125 Z3239 125),(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1280,Z3927,Z1280,Z1280⟩,(R u100 Z1849 100),Z2487⟩,⟨⟨(R u1 Z802 1),Z3432,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1409,Z4000,Z1409,Z1409⟩,(R u71 Z2003 71),Z2674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2722 u61 61),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z3500,Z868,Z868⟩,⟨Z1481,Z4023,Z1481,Z1481⟩,(R u57 Z2067 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2836,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z985,Z3712,Z985,Z985⟩,⟨Z1572,Z4097,Z1572,Z1572⟩,Z2289⟩,⟨⟨Z545,(R u57 Z3012 57),Z545,Z545⟩,⟨(R u71 Z1144 71),Z3868,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1701,Z2399⟩,⟨⟨(R u7 Z700 7),Z3310,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1327,Z3950,Z1327,Z1327⟩,(R Z1902 u69 69),(R Z2565 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2762,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3563,Z898,Z898⟩,⟨Z1508,Z4041,Z1508,Z1508⟩,Z2132⟩,⟨⟨Z421,Z2856,Z421,Z421⟩,⟨Z1022,Z3739,Z1022,Z1022⟩,⟨Z1599,(R Z4126 u107 107),Z1599,Z1599⟩,Z2335⟩,⟨⟨Z575,(R u125 (R u121 Z3143 121) 125),Z575,Z575⟩,⟨Z1186,Z3897,Z1186,Z1186⟩,Z1746,Z2436⟩,⟨⟨Z735,Z3337,Z735,Z735⟩,⟨(R (R Z1372 u89 89) u123 123),Z3968,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1938 70),Z2600⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2788,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z933,Z3593,Z933,Z933⟩,⟨Z1530,Z4059,Z1530,Z1530⟩,Z2174⟩,⟨⟨Z459,Z2890,Z459,Z459⟩,⟨(R u6 Z1065 6),Z3784,(R u6 Z1065 6),(R u6 Z1065 6)⟩,⟨Z1623,Z4145,Z1623,Z1623⟩,Z2359⟩,⟨⟨Z618,(R u125 Z3193 125),Z618,Z618⟩,⟨(R u57 Z1226 57),Z3913,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1833 100),Z2469⟩,⟨⟨Z775,Z3412,Z775,Z775⟩,⟨Z1389,Z3986,Z1389,Z1389⟩,(R u7 Z1974 7),Z2647⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2808,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z962,Z3642,Z962,Z962⟩,⟨Z1547,Z4079,Z1547,Z1547⟩,Z2230⟩,⟨⟨Z500,Z2909,Z500,Z500⟩,⟨(R u70 Z1102 70),Z3825,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1640,Z4167,Z1640,Z1640⟩,Z2381⟩,⟨⟨(R u70 Z664 70),Z3246,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1293 u58 58),Z3931,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1854,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z811 1),Z3441,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1418,Z4004,Z1418,Z1418⟩,Z2013,Z2680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u100 Z2692 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3469,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1428,Z4011,Z1428,Z1428⟩,(R u100 Z2038 100)⟩,⟨⟨(R u71 Z310 71),Z2815,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z974,Z3663,Z974,Z974⟩,⟨Z1555,Z4084,Z1555,Z1555⟩,(R u60 Z2242 60)⟩,⟨⟨(R Z522 u107 107),(R u57 Z2922 57),(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u7 Z1116 7),Z3830,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1655 1),Z2386⟩,⟨⟨(R u70 Z674 70),Z3257,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1309,Z3938,Z1309,Z1309⟩,(R Z1875 u5 5),(R u57 Z2506 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2729,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z878,Z3515,Z878,Z878⟩,⟨Z1488,Z4028,Z1488,Z1488⟩,(R u57 Z2078 57)⟩,⟨⟨(R u1 Z376 1),Z2841,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z991,Z3719,Z991,Z991⟩,⟨Z1582,Z4114,Z1582,Z1582⟩,(R u125 Z2305 125)⟩,⟨⟨Z555,(R u60 Z3072 60),Z555,Z555⟩,⟨(R u71 Z1153 71),Z3877,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1720 100),Z2412⟩,⟨⟨Z709,Z3318,Z709,Z709⟩,⟨Z1344,Z3957,Z1344,Z1344⟩,(R u6 Z1912 6),Z2583⟩⟩,⟨⟨⟨Z188,Z2770,Z188,Z188⟩,⟨Z907,Z3570,Z907,Z907⟩,⟨Z1513,Z4047,Z1513,Z1513⟩,Z2154⟩,⟨⟨Z434,Z2865,Z434,Z434⟩,⟨Z1037,Z3758,Z1037,Z1037⟩,⟨(R Z1612 u64 64),Z4132,(R Z1612 u64 64),(R Z1612 u64 64)⟩,Z2341⟩,⟨⟨Z580,(R u125 Z3155 125),Z580,Z580⟩,⟨Z1198,Z3902,Z1198,Z1198⟩,(R u100 Z1773 100),Z2448⟩,⟨⟨Z752,Z3375,Z752,Z752⟩,⟨Z1378,Z3975,Z1378,Z1378⟩,(R u70 Z1947 70),Z2616⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2794,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z945,Z3613,Z945,Z945⟩,⟨Z1535,Z4066,Z1535,Z1535⟩,Z2185⟩,⟨⟨Z469,Z2895,Z469,Z469⟩,⟨(R u6 Z1074 6),Z3793,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1628,Z4151,Z1628,Z1628⟩,Z2365⟩,⟨⟨Z633,Z3231,Z633,Z633⟩,⟨(R u57 Z1235 57),(R Z3920 u107 107),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z1839 100),Z2476⟩,⟨⟨Z786,Z3420,Z786,Z786⟩,⟨(R u60 Z1395 60),Z3993,(R u60 Z1395 60),(R u60 Z1395 60)⟩,(R u71 Z1991 71),Z2654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2704,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3473,Z849,Z849⟩,⟨Z1445,Z4015,Z1445,Z1445⟩,(R u100 Z2043 100)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2821,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z978,Z3689,Z978,Z978⟩,⟨Z1564,Z4089,Z1564,Z1564⟩,(R u100 Z2264 100)⟩,⟨⟨Z527,(R (R (R u57 Z2929 57) u58 58) u61 61),Z527,Z527⟩,⟨(R u7 Z1124 7),Z3837,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1670 65),Z2390⟩,⟨⟨Z682,Z3294,Z682,Z682⟩,⟨(R (R Z1319 u89 89) u122 122),Z3943,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1883,Z2547⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2753,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z886,Z3522,Z886,Z886⟩,⟨Z1493,Z4033,Z1493,Z1493⟩,Z2117⟩,⟨⟨(R u1 Z383 1),Z2846,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1001,Z3725,Z1001,Z1001⟩,⟨Z1586,Z4118,Z1586,Z1586⟩,(R Z2324 u105 105)⟩,⟨⟨Z560,(R (R u60 (R Z3076 u58 58) 60) u188 188),Z560,Z560⟩,⟨Z1163,Z3881,Z1163,Z1163⟩,Z1725,Z2424⟩,⟨⟨(R u71 Z721 71),Z3323,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1348,Z3961,Z1348,Z1348⟩,(R u6 Z1920 6),(R Z2590 u113 113)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2781,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z921,Z3577,Z921,Z921⟩,⟨Z1520,Z4052,Z1520,Z1520⟩,(R Z2165 u105 105)⟩,⟨⟨Z443,(R Z2881 u64 64),Z443,Z443⟩,⟨(R Z1053 u69 69),Z3762,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1616,Z4136,Z1616,Z1616⟩,Z2346⟩,⟨⟨(R Z601 u5 5),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1207,Z3906,Z1207,Z1207⟩,(R Z1798 u107 107),(R Z2460 u64 64)⟩,⟨⟨Z761,Z3382,Z761,Z761⟩,⟨(R u60 Z1382 60),Z3979,(R u60 Z1382 60),(R u60 Z1382 60)⟩,Z1952,Z2627⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2801,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z951,Z3619,Z951,Z951⟩,⟨Z1539,Z4070,Z1539,Z1539⟩,Z2195⟩,⟨⟨Z478,Z2900,Z478,Z478⟩,⟨(R u70 Z1089 70),Z3805,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1633,Z4156,Z1633,Z1633⟩,Z2369⟩,⟨⟨(R u6 Z644 6),(R (R Z3235 u61 61) u64 64),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1272,Z3924,Z1272,Z1272⟩,(R u100 Z1846 100),Z2484⟩,⟨⟨Z792,Z3427,Z792,Z792⟩,⟨Z1404,Z3997,Z1404,Z1404⟩,(R u71 Z1999 71),(R u60 Z2662 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2713,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z3491,Z860,Z860⟩,⟨(R Z1454 u61 61),Z4019,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2051⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2833,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z982,Z3707,Z982,Z982⟩,⟨Z1569,Z4094,Z1569,Z1569⟩,Z2278⟩,⟨⟨Z533,(R u60 (R u57 Z3003 57) 60),Z533,Z533⟩,⟨(R u7 Z1130 7),Z3854,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1693,Z2395⟩,⟨⟨(R u7 Z694 7),Z3304,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1323,Z3947,Z1323,Z1323⟩,Z1892,Z2557⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2759,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,Z3547,Z895,Z895⟩,⟨Z1499,(R Z4038 u107 107),Z1499,Z1499⟩,Z2124⟩,⟨⟨(R u65 Z399 65),Z2853,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1011,Z3733,Z1011,Z1011⟩,⟨Z1592,(R Z4123 u107 107),Z1592,Z1592⟩,Z2332⟩,⟨⟨Z568,(R u125 (R u121 Z3137 121) 125),Z568,Z568⟩,⟨Z1174,Z3885,Z1174,Z1174⟩,(R u100 Z1733 100),(R Z2433 u107 107)⟩,⟨⟨(R u71 Z729 71),Z3331,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1365,Z3965,Z1365,Z1365⟩,(R u6 Z1925 6),Z2595⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2785,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z928,Z3582,Z928,Z928⟩,⟨Z1526,Z4056,Z1526,Z1526⟩,(R Z2169 u122 122)⟩,⟨⟨Z453,Z2887,Z453,Z453⟩,⟨Z1057,Z3778,Z1057,Z1057⟩,⟨Z1620,Z4141,Z1620,Z1620⟩,Z2356⟩,⟨⟨Z610,(R (R Z3184 u58 58) u64 64),Z610,Z610⟩,⟨(R u57 Z1220 57),Z3910,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u100 Z1830 100),Z2465⟩,⟨⟨Z769,Z3388,Z769,Z769⟩,⟨Z1386,Z3983,Z1386,Z1386⟩,(R u7 Z1967 7),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2805,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z956,Z3635,Z956,Z956⟩,⟨Z1544,Z4075,Z1544,Z1544⟩,(R u60 Z2226 60)⟩,⟨⟨Z493,Z2906,Z493,Z493⟩,⟨(R u70 Z1097 70),Z3818,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1637,Z4161,Z1637,Z1637⟩,Z2377⟩,⟨⟨(R u6 Z651 6),(R u125 Z3240 125),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1281,Z3928,Z1281,Z1281⟩,(R u100 Z1850 100),(R u57 Z2490 57)⟩,⟨⟨(R u1 Z804 1),Z3433,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1412,Z4001,Z1412,Z1412⟩,(R u71 Z2004 71),(R u100 Z2676 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2724 u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z3501,Z872,Z872⟩,⟨Z1482,Z4024,Z1482,Z1482⟩,(R u57 Z2070 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2837,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z986,Z3713,Z986,Z986⟩,⟨Z1573,Z4098,Z1573,Z1573⟩,(R Z2297 u61 61)⟩,⟨⟨Z550,(R u57 Z3013 57),Z550,Z550⟩,⟨(R u71 Z1146 71),Z3873,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1710,Z2401⟩,⟨⟨(R u7 Z701 7),(R Z3311 u124 124),(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1328,Z3951,Z1328,Z1328⟩,(R Z1903 u69 69),(R Z2566 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2764,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z900,Z3564,Z900,Z900⟩,⟨Z1509,Z4042,Z1509,Z1509⟩,(R Z2138 u58 58)⟩,⟨⟨Z424,Z2857,Z424,Z424⟩,⟨(R Z1025 u5 5),Z3746,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1604,(R Z4127 u107 107),Z1604,Z1604⟩,Z2336⟩,⟨⟨Z576,(R u125 (R u121 Z3144 121) 125),Z576,Z576⟩,⟨Z1189,Z3898,Z1189,Z1189⟩,Z1760,Z2437⟩,⟨⟨Z739,Z3339,Z739,Z739⟩,⟨(R Z1373 u123 123),Z3969,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1940 70),Z2601⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2790,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z935,Z3596,Z935,Z935⟩,⟨Z1531,Z4061,Z1531,Z1531⟩,Z2175⟩,⟨⟨Z460,Z2891,Z460,Z460⟩,⟨(R u6 Z1067 6),Z3786,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1624,Z4146,Z1624,Z1624⟩,Z2360⟩,⟨⟨(R Z627 u69 69),(R u125 Z3194 125),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 Z1229 57),Z3914,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1834 100),Z2470⟩,⟨⟨Z777,Z3413,Z777,Z777⟩,⟨(R u60 Z1390 60),Z3987,(R u60 Z1390 60),(R u60 Z1390 60)⟩,(R u7 Z1976 7),Z2648⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2809,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z964,Z3644,Z964,Z964⟩,⟨Z1549,(R Z4080 u107 107),Z1549,Z1549⟩,(R u60 Z2233 60)⟩,⟨⟨Z501,Z2910,Z501,Z501⟩,⟨(R u70 Z1103 70),Z3826,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1644 1),Z2382⟩,⟨⟨(R u70 Z667 70),Z3247,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1294 u58 58),Z3932,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1860,(R u57 Z2499 57)⟩,⟨⟨Z814,Z3443,Z814,Z814⟩,⟨(R Z1423 u124 124),Z4005,(R Z1423 u124 124),(R Z1423 u124 124)⟩,Z2019,(R u100 Z2683 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
