import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140203773485263) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 12885426193) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 96114251522628260181950494) (lf 6510288969)) (node (node (lf 1187977) (lf 1153060608667254972) (lf 1187977) (lf 1187977)) (node (lf 129204227498147) (lf 131953610063926) (lf 129204227498147) (lf 129204227498147)) (lf 111063963566275) (lf 53332690001951)) (node (node (lf 84122774184073) (lf 3227925) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607919) (lf 15705358438) (lf 132504104607919) (lf 132504104607919)) (lf 8560262138234951729288) (lf 6913024035)) (node (node (lf 4228112407) (lf 3219847) (lf 4228112407) (lf 4228112407)) (lf 9150449853405299277976) (lf 62127843418185) (lf 132506789388457))) (node (node (node (lf 303109) (lf 508967238281003056) (lf 303109) (lf 303109)) (node (lf 100617059377319) (lf 109961363914776) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833759) (lf 1117015867454570648)) (node (node (lf 84672462880915) (lf 140754603065534) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315267629) (lf 117660629778496) (lf 7315267629) (lf 7315267629)) (lf 1026930679425286276) (lf 123710025195679)) (node (node (lf 32437539397651) (lf 3227941) (lf 32437539397651) (lf 32437539397651)) (lf 12685058197) (lf 981897982156300482) (lf 57731273252903)) (node (node (lf 53328528793625) (lf 14362001413) (lf 53328528793625) (lf 53328528793625)) (lf 104466222637210) (lf 8855446076609906966672) (lf 129758144315562))) (node (node (node (lf 79790579942186610048679940) (lf 9445818464107210014928) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 117659019165736) (lf 31338833158153) (lf 31338833158153)) (lf 141300197744825) (lf 122060556427466)) (node (node (lf 30238650343447) (lf 141303419248833) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719399) (lf 16913072200) (lf 3288719399) (lf 3288719399)) (lf 127007083520195) (lf 9371954918371161129118)) (node (node (lf 837756402579759250) (lf 3277119) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015777091735) (lf 14027432133) (lf 130857387475110)) (node (node (lf 8264866511433774596240) (lf 10201653272) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399665309) (lf 48384015106068) (lf 132507057823949))) (node (node (node (lf 918828892453732484) (lf 2072757) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 15302295652) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933595480224) (lf 123709890977949)) (node (node (lf 100615985488019) (lf 3227913) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040583343) (lf 136354072559706) (lf 16040583343) (lf 16040583343)) (lf 119310502125765) (lf 123710025113761)) (node (node (lf 12684861595) (lf 3178845) (lf 12684861595) (lf 12684861595)) (lf 66524816023577) (lf 7449862223) (lf 66527500738601)) (node (node (lf 1351717) (lf 15436144742) (lf 1351717) (lf 1351717)) (lf 35738356244527) (lf 999917878962077846) (lf 69826438291503)))) (node (node (node (node (lf 1204357) (lf 9372026984762366017742) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 15301640209) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117051) (lf 5973286937)) (node (node (lf 1204243) (lf 69827243532351) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 105565599039546) (lf 129205167055019) (lf 129205167055019)) (lf 5167947843) (lf 69825364451415)) (node (node (lf 101715094462601) (lf 3227927) (lf 101715094462601) (lf 101715094462601)) (node (lf 132504104607913) (lf 139653412798566) (lf 132504104607913) (lf 132504104607913)) (lf 1486230763086635074) (lf 59930162274341)) (node (node (lf 10805829783) (lf 10201636888) (lf 10805829783) (lf 10805829783)) (lf 34638576115739) (lf 101553901283135817486237712) (lf 136904835670185))) (node (node (node (lf 1351813) (lf 141303419363561) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 125354526933016) (lf 127005338427555) (lf 127005338427555)) (lf 9371806279240076607646) (lf 67626341212251)) (node (node (lf 1946361877) (lf 140203706269886) (lf 1946361877) (lf 1946361877)) (node (lf 11879686315) (lf 15705047104) (lf 11879686315) (lf 11879686315)) (lf 47833655337027) (lf 140202833862863)) (node (node (lf 50031738707987) (lf 3309863) (lf 50031738707987) (lf 50031738707987)) (lf 34638441930791) (lf 5167996997) (lf 61029808136231)) (node (node (lf 53330676293661) (lf 15301910628) (lf 53330676293661) (lf 53330676293661)) (lf 1548349) (lf 680003) (lf 62129722662957))) (node (node (node (lf 6198790635083801870468) (lf 9445818464106941382832) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3837174995301750325256) (lf 126455112319016) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115557171377) (lf 122060489179290)) (node (node (lf 47830836371475) (lf 9482770504547611443392) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228243495) (lf 125358687682646) (lf 4228243495) (lf 4228243495)) (lf 118211393151171) (lf 53332690051105)) (node (node (lf 1946378261) (lf 3195205) (lf 1946378261) (lf 1946378261)) (lf 104465954168982) (lf 15906480325) (lf 57731273498697)) (node (node (lf 2617548835) (lf 12214255623) (lf 2617548835) (lf 2617548835)) (lf 106115557138605) (lf 52232641470535) (lf 9298240007368016167116))) (node (node (node (lf 9961593105864873607174) (lf 8523833435) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289417) (lf 16644472952) (lf 128104984289417) (lf 128104984289417)) (lf 4765294659) (lf 139103322218653)) (node (node (lf 6715326495144419672198) (lf 3244301) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62126769446959) (lf 126458870415456) (lf 62126769446959) (lf 62126769446959)) (lf 128107132035271) (lf 123709890961569)) (node (node (lf 14832378013) (lf 3277151) (lf 14832378013) (lf 14832378013)) (lf 101717107974297) (lf 16040730831) (lf 62129453998121)) (node (node (lf 10773096719422698307588) (lf 16644104312) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 35738356211743) (lf 122060220711062) (lf 132507192090855)))) (node (node (node (node (lf 1335431) (lf 9372022478413690945710) (lf 1335431) (lf 1335431)) (node (lf 56628540137507) (lf 2064401) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117039) (lf 66526963769369)) (node (node (lf 1812127763) (lf 69827176415294) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064430763) (lf 125356808634426) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530505183301) (lf 69825364418639)) (node (node (lf 119309428007061) (lf 3195163) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959873587) (lf 17047568510) (lf 3959873587) (lf 3959873587)) (lf 129206509478091) (lf 486445941139210276)) (node (node (lf 12819095707) (lf 12214255621) (lf 12819095707) (lf 12819095707)) (lf 4501284810151336165402) (lf 132505178595529) (lf 9150666052578913616040))) (node (node (node (lf 319495) (lf 141303419347177) (lf 319495) (lf 319495)) (node (lf 8486285992611741450374) (lf 136349643374616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 292768064666533936) (lf 3468402267056396386330)) (node (node (lf 99516339626131) (lf 141304359002305) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686309) (lf 139650862661696) (lf 11879686309) (lf 11879686309)) (lf 56630687899719) (lf 122610245099679)) (node (node (lf 120407194837147) (lf 3211569) (lf 120407194837147) (lf 120407194837147)) (lf 30239992635415) (lf 7315529805) (lf 495453140528185382)) (node (node (lf 106113677910169) (lf 16107217008) (lf 106113677910169) (lf 106113677910169)) (lf 1423172670715281436) (lf 5839151123) (lf 132507057873101))) (node (node (node (lf 368669) (lf 1007667) (lf 368669) (lf 368669)) (node (lf 128104447402149) (lf 139649252048936) (lf 128104447402149) (lf 128104447402149)) (lf 141300197728433) (lf 53332555816989)) (node (node (lf 84023517438318590189256710) (lf 3195139) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702695) (lf 136353804124246) (lf 11879702695) (lf 11879702695)) (lf 7896134315035445444742) (lf 436900847076180000)) (node (node (lf 4093911069) (lf 3227975) (lf 4093911069) (lf 4093911069)) (lf 1515577) (lf 5436465227) (lf 62129454243881)) (node (node (lf 3422871587) (lf 12885426183) (lf 3422871587) (lf 3422871587)) (lf 139101174472861) (lf 423386749323591750) (lf 9298240007367613317292))) (node (node (node (lf 1433759) (lf 17249050861) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 105565330604086) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033746499) (lf 1135030266232406172)) (node (node (lf 1253401) (lf 3162383) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 16913268832) (lf 62126769446953) (lf 62126769446953)) (lf 128106595147913) (lf 9445746397716005191840)) (node (node (lf 8117414157133615939732) (lf 3195245) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703145) (lf 14966972615) (lf 128108608659625)) (node (node (lf 125905424130211) (lf 17046757502) (lf 125905424130211) (lf 125905424130211)) (lf 34638576148527) (lf 8120901719) (lf 140203907735783)))) (node (node (node (node (lf 1597603) (lf 62129856913457) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 12080840728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551866551) (lf 119311441666201)) (node (node (lf 3025491222364862709779) (lf 141304358887615) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 4094009387) (lf 136351925076026) (lf 4094009387) (lf 4094009387)) (lf 112713432342723) (lf 105785658228184424395685918)) (node (node (lf 7969822186296669536392) (lf 3244321) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840787) (lf 16913465464) (lf 3959840787) (lf 3959840787)) (lf 120410416439491) (lf 15369543845)) (node (node (lf 14966841503) (lf 12885426181) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 132506252353741) (lf 131407411765419))) (node (node (node (lf 1368199) (lf 141303419347121) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 100066832859176) (lf 26940786663461) (lf 26940786663461)) (lf 292766964886405152) (lf 122610379350219)) (node (node (lf 810733705035423876) (lf 141304358772929) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 15906218149) (lf 126457259802696) (lf 15906218149) (lf 15906218149)) (lf 98531217785703672605851654) (lf 140202699579551)) (node (node (lf 102815008776339) (lf 3227955) (lf 102815008776339) (lf 102815008776339)) (lf 252231819058266134) (lf 14027432139) (lf 130857454854310)) (node (node (lf 123705863938201) (lf 2064517) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187757) (lf 5570600981) (lf 130307900350637))) (node (node (node (lf 1417361) (lf 67076786634802) (lf 1417361) (lf 1417361)) (node (lf 128105521160359) (lf 13423247432) (lf 128105521160359) (lf 128105521160359)) (lf 141300197630113) (lf 6510321693)) (node (node (lf 118207768879251) (lf 3293443) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226795) (lf 125358956118106) (lf 12819226795) (lf 12819226795)) (lf 3837319128084159971396) (lf 123710025212113)) (node (node (lf 6241624093) (lf 3342667) (lf 6241624093) (lf 6241624093)) (lf 66524279136297) (lf 5302214727) (lf 66528037642341)) (node (node (lf 11208532131) (lf 14362402902) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401632412) (lf 122610110881943) (lf 62129856897071))) (node (node (node (lf 139273) (lf 141304224522429) (lf 139273) (lf 139273)) (node (lf 1342097980676988962) (lf 123157516910646) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 3615931174303144902723) (lf 69825498701915)) (node (node (lf 3246879176145877778452) (lf 3293455) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 97318524526761) (lf 131956697071716) (lf 97318524526761) (lf 97318524526761)) (lf 128107668971721) (lf 6913040483)) (node (node (lf 6375612447) (lf 3342703) (lf 6375612447) (lf 6375612447)) (lf 9150449853405433594024) (lf 1712209) (lf 136904835915945)) (node (node (lf 125906229469349) (lf 1474705) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705567) (lf 53332287348761) (lf 140203907735727))))) (node (node (node (node (node (lf 548883) (lf 140203773485231) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 13422362641) (lf 1368103) (lf 1368103)) (lf 106115691405495) (lf 8120967257)) (node (node (lf 1319057) (lf 2089087) (lf 1319057) (lf 1319057)) (node (lf 129205167038635) (lf 136351656640566) (lf 129205167038635) (lf 129205167038635)) (lf 1613893) (lf 69825498701903)) (node (node (lf 119307280507029) (lf 3277077) (lf 119307280507029) (lf 119307280507029)) (node (lf 106114751766697) (lf 131956831289446) (lf 106114751766697) (lf 106114751766697)) (lf 8560262142083443769480) (lf 1876069)) (node (node (lf 6375596055) (lf 3277179) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 62128917192781) (lf 128108474212521))) (node (node (node (lf 565253) (lf 508967238280806448) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 117657945423896) (lf 127005338443943) (lf 127005338443943)) (lf 7084410014100092207262) (lf 1117012018962432152)) (node (node (lf 1220629) (lf 140754602934462) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 123158187999296) (lf 4094009381) (lf 4094009381)) (lf 1026932878448541828) (lf 123710025162959)) (node (node (lf 50029725442067) (lf 3309861) (lf 50029725442067) (lf 50029725442067)) (lf 12148056213) (lf 1053955576194228418) (lf 61029808365639)) (node (node (lf 53330676293663) (lf 14362386518) (lf 53330676293663) (lf 53330676293663)) (lf 855787295844155546) (lf 8855446076609906933904) (lf 130857655943338))) (node (node (node (lf 79791760533807327459983364) (lf 9445818464107210014896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128457) (lf 119858042454056) (lf 57727649128457) (lf 57727649128457)) (lf 106115691323553) (lf 999920078253801626)) (node (node (lf 47830836387863) (lf 9482770506747171700960) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228259887) (lf 139651399532616) (lf 4228259887) (lf 4228259887)) (lf 118211393167559) (lf 9371954918370892693662)) (node (node (lf 981871590655615122) (lf 3309887) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107859607) (lf 14832771277) (lf 1908841)) (node (node (lf 8265006124671624773776) (lf 11275395112) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100906021045) (lf 50583038361620) (lf 132507057823917))) (node (node (node (lf 385055) (lf 1876149) (lf 385055) (lf 385055)) (node (lf 128105521160357) (lf 15436513382) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933327044768) (lf 139103053766861)) (node (node (lf 118208171532435) (lf 3293449) (lf 118208171532435) (lf 118208171532435)) (node (lf 8781505959783715651750) (lf 16913219674) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147973) (lf 141302345490593)) (node (node (lf 14832345243) (lf 3195229) (lf 14832345243) (lf 14832345243)) (lf 66524279021593) (lf 14027448523) (lf 57731139051561)) (node (node (lf 55528088969251) (lf 1917063) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244511) (lf 122060287959190) (lf 13503521126143398363182)))) (node (node (node (node (lf 1335429) (lf 9372026984762366017710) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 15435874321) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372719) (lf 8120901657)) (node (node (lf 1543675923) (lf 69826438225983) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 109963645616186) (lf 129205167022243) (lf 129205167022243)) (lf 55530505150531) (lf 52232909938719)) (node (node (lf 88520954912905) (lf 3277079) (lf 88520954912905) (lf 88520954912905)) (node (lf 7084346957107568115856) (lf 16108044400) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1486237360290627659) (lf 486445941139456068)) (node (node (lf 12819112095) (lf 11275378728) (lf 12819112095) (lf 12819112095)) (lf 2287666513556575436826) (lf 101553901350691461298487312) (lf 9150666052579048063176))) (node (node (node (lf 1613957) (lf 132507192074449) (lf 1613957) (lf 1613957)) (node (lf 127005875298467) (lf 126454038577176) (lf 127005875298467) (lf 127005875298467)) (lf 1581121) (lf 52233044189211)) (node (node (lf 10182728842672787832836) (lf 141304359002361) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11611234469) (lf 131954281152576) (lf 11611234469) (lf 11611234469)) (lf 56629748359235) (lf 140202833862815)) (node (node (lf 10404224882845128286226) (lf 3195179) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638441930775) (lf 7315497035) (lf 495453140528414790)) (node (node (lf 53330676293657) (lf 15435874309) (lf 53330676293657) (lf 53330676293657)) (lf 35738222026797) (lf 679955) (lf 1639371844329504812))) (node (node (node (lf 7379382255801213173892) (lf 9445818463007429755056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3837174995301750308872) (lf 131952670539816) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115557171361) (lf 1810525)) (node (node (lf 47832446984211) (lf 9482761497348356702400) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449468967) (lf 126458199326806) (lf 7449468967) (lf 7449468967)) (lf 127007486173379) (lf 53332689952801)) (node (node (lf 4093878299) (lf 3342661) (lf 4093878299) (lf 4093878299)) (lf 101167352037526) (lf 15906611405) (lf 57731273498665)) (node (node (lf 2885984291) (lf 12214919222) (lf 2885984291) (lf 2885984291)) (lf 106115557138589) (lf 52232641470487) (lf 9298240007368016167084))) (node (node (node (lf 1302663) (lf 8523833403) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 2064564) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033730115) (lf 1135030266232520908)) (node (node (lf 7895918115861830975622) (lf 3260685) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416605737) (lf 15705309280) (lf 35737416605737) (lf 35737416605737)) (lf 114912455614601) (lf 123709890896033)) (node (node (lf 12684861589) (lf 3318163) (lf 12684861589) (lf 12684861589)) (lf 106115288719529) (lf 13893198023) (lf 66527500509225)) (node (node (lf 10773348923200854310916) (lf 2064391) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 69823350956087) (lf 1777753) (lf 140203907735787)))) (node (node (node (node (lf 1597575) (lf 1974385) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 2064529) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117023) (lf 66526426767385)) (node (node (lf 3422740499) (lf 69826371108926) (lf 3422740499) (lf 3422740499)) (node (lf 1417261) (lf 126456320278586) (lf 1417261) (lf 1417261)) (lf 6778593349) (lf 69825364418591)) (node (node (lf 6789122479188201341064) (lf 3244315) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691405347) (lf 136355548954736) (lf 3691405347) (lf 3691405347)) (lf 120410282221763) (lf 15906709733)) (node (node (lf 14966579355) (lf 12214902838) (lf 14966579355) (lf 14966579355)) (lf 4501275802401721630746) (lf 132506252353743) (lf 131407546245323))) (node (node (node (lf 581639) (lf 132507057856721) (lf 581639) (lf 581639)) (node (lf 8486322021408760414342) (lf 16912678936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 292768064666533920) (lf 4501428942933745877018)) (node (node (lf 99516339658901) (lf 141304358969569) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685025453) (lf 117661166649416) (lf 12685025453) (lf 12685025453)) (lf 56630687883331) (lf 140202699612367)) (node (node (lf 102814874558611) (lf 3260721) (lf 102814874558611) (lf 102814874558611)) (lf 34638307581975) (lf 6241755205) (lf 131407277777095)) (node (node (lf 123705863954585) (lf 16643981317) (lf 123705863954585) (lf 123705863954585)) (lf 1423171021246398492) (lf 6107586627) (lf 132507057873069))) (node (node (node (lf 630813) (lf 811091) (lf 630813) (lf 630813)) (node (lf 101716705222823) (lf 12215287862) (lf 101716705222823) (lf 101716705222823)) (lf 141300197728417) (lf 6241869901)) (node (node (lf 84023517546408279781031942) (lf 3219847) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819243183) (lf 16913186902) (lf 12819243183) (lf 12819243183)) (lf 8486430125394151096454) (lf 436900847076114464)) (node (node (lf 6241394717) (lf 3342663) (lf 6241394717) (lf 6241394717)) (lf 35737953558569) (lf 5436465223) (lf 66527500755017)) (node (node (lf 6644097059) (lf 12886007872) (lf 6644097059) (lf 6644097059)) (lf 7084401006900703232156) (lf 423386749323591702) (lf 1957999))) (node (node (node (lf 1695903) (lf 17249050845) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 109963377180726) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570617411) (lf 1826911)) (node (node (lf 18143619768341) (lf 3211535) (lf 18143619768341) (lf 18143619768341)) (node (lf 91880723694654925561987088) (lf 139653010145376) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128107132035269) (lf 9445746397716005126304)) (node (node (lf 1302559) (lf 3342701) (lf 1302559) (lf 1302559)) (lf 106115288703129) (lf 16040714439) (lf 132506789404873)) (node (node (lf 99517413499043) (lf 10200743953) (lf 99517413499043) (lf 99517413499043)) (lf 34638576148511) (lf 5973401625) (lf 132507192058063)))) (node (node (node (node (lf 873787397950718084) (lf 62129856716849) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96218610196643) (lf 100065759117336) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866543) (lf 123709622395033)) (node (node (lf 10134659219) (lf 141304358756543) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 16912957498) (lf 7315234859) (lf 7315234859)) (lf 125907840311491) (lf 123710025195735)) (node (node (lf 7969822190145161576584) (lf 3277089) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11289668611578869858322) (lf 139654620758136) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 129206509461699) (lf 1062977070777794724)) (node (node (lf 8191210140627843104918) (lf 12885991488) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399583387) (lf 132506252353737) (lf 130857723322570))) (node (node (node (lf 1630343) (lf 132507057660081) (lf 1630343) (lf 1630343)) (node (lf 22542605918217) (lf 102265856147496) (lf 22542605918217) (lf 22542605918217)) (lf 106115691421881) (lf 122610379350171)) (node (node (lf 1237015) (lf 141304224686305) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 15705112648) (lf 15906349229) (lf 15906349229)) (lf 98531217821735768159698950) (lf 9371954918371161194702)) (node (node (lf 120407194820755) (lf 3178813) (lf 120407194820755) (lf 120407194820755)) (lf 279253966913847318) (lf 13758980293) (lf 1071984270166769830)) (node (node (lf 123708011454621) (lf 17046683653) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187741) (lf 6241689621) (lf 139104127639757))) (node (node (node (lf 1417373) (lf 2072825) (lf 1417373) (lf 1417373)) (node (lf 128104447402121) (lf 14362771542) (lf 128104447402121) (lf 128104447402121)) (lf 7121298999747529801888) (lf 12839366271999406604316)) (node (node (lf 100615985504407) (lf 3326211) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452267) (lf 126458467762266) (lf 16040452267) (lf 16040452267)) (lf 3837319124235667931144) (lf 123710025212065)) (node (node (lf 3394471143134332141588) (lf 3178833) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 66524279136281) (lf 7449731147) (lf 62129454227529)) (node (node (lf 11476967587) (lf 15033171975) (lf 11476967587) (lf 11476967587)) (lf 9298023808193998979228) (lf 119311441649815) (lf 69826572574799))) (node (node (node (lf 270353) (lf 16980484317) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 125356540198966) (lf 102816082665643) (lf 102816082665643)) (lf 13356277955) (lf 53332690034719)) (node (node (lf 3246879176145877778440) (lf 3326223) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 106114751783085) (lf 136354743648356) (lf 106114751783085) (lf 106114751783085)) (lf 8560262142083443769540) (lf 6778806339)) (node (node (lf 2080595991) (lf 3252619) (lf 2080595991) (lf 2080595991)) (lf 9150449853405433594008) (lf 53331750412361) (lf 128108608430249)) (node (node (lf 125906229502117) (lf 12214255633) (lf 125906229502117) (lf 125906229502117)) (lf 69823216672815) (lf 66526426882121) (lf 140203773485287))))) (node (node (node (node (node (lf 548899) (lf 140203773452495) (lf 548899) (lf 548899)) (node (lf 30239321546787) (lf 15033171985) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405487) (lf 6510288921)) (node (node (lf 1450129) (lf 69827243663455) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 16912924726) (lf 102816082649251) (lf 102816082649251)) (lf 4899512387) (lf 69825498701855)) (node (node (lf 88520954929289) (lf 3326229) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030833321) (lf 136354877866086) (lf 132503030833321) (lf 132503030833321)) (lf 8560262142083443753096) (lf 57731139264581)) (node (node (lf 6375858207) (lf 3309947) (lf 6375858207) (lf 6375858207)) (lf 34638710399027) (lf 62128917192777) (lf 136905372803273))) (node (node (node (lf 1122437) (lf 508967238012370992) (lf 1122437) (lf 1122437)) (node (lf 127005875314855) (lf 119856968712216) (lf 127005875314855) (lf 127005875314855)) (lf 9371810785588751483038) (lf 1117015867454455960)) (node (node (lf 1677893651) (lf 1153061708313116862) (lf 1677893651) (lf 1677893651)) (node (lf 7315234853) (lf 125357211287616) (lf 7315234853) (lf 7315234853)) (lf 1026932878649892996) (lf 140202833862871)) (node (node (lf 50031738724379) (lf 3211559) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163456660) (lf 1679437) (lf 61029808365607)) (node (node (lf 35736342732825) (lf 15033475168) (lf 35736342732825) (lf 35736342732825)) (lf 103366643761306) (lf 712787) (lf 1941613))) (node (node (node (lf 79791760605864921497911300) (lf 8892402629997261095088) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3837174995301750325284) (lf 123156577386536) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 141300197744817) (lf 122060556427418)) (node (node (lf 47832447000599) (lf 9482770506747171700928) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449485359) (lf 119861129461846) (lf 7449485359) (lf 7449485359)) (lf 127007486189767) (lf 1843297)) (node (node (lf 981886983952629915) (lf 3350935) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015642742935) (lf 15906513101) (lf 62129454243941)) (node (node (lf 8265006124671624741008) (lf 1474567) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139100906021037) (lf 50583441014804) (lf 139104396091597))) (node (node (node (lf 647199) (lf 138555109966004) (lf 647199) (lf 647199)) (node (lf 128104447385737) (lf 1917108) (lf 128104447385737) (lf 128104447385737)) (lf 9445602263833815416992) (lf 139103053766813)) (node (node (lf 118209782145171) (lf 3178765) (lf 118209782145171) (lf 118209782145171)) (node (lf 1450033) (lf 139652607492186) (lf 1450033) (lf 1450033)) (lf 110514274869385) (lf 123709890961617)) (node (node (lf 10805813397) (lf 3277149) (lf 10805813397) (lf 10805813397)) (lf 106115288719541) (lf 14027448519) (lf 66528037642313)) (node (node (lf 55528357404707) (lf 16107233392) (lf 55528357404707) (lf 55528357404707)) (lf 69823350956091) (lf 118761685827734) (lf 13503584177088541343790)))) (node (node (node (node (lf 1597573) (lf 8855513644349823500462) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 16107044881) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372703) (lf 66526963769417)) (node (node (lf 1812111379) (lf 69827176546398) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 117660227125306) (lf 837765199746654370) (lf 837765199746654370)) (lf 6778560579) (lf 69825364451407)) (node (node (lf 119307817394325) (lf 3326231) (lf 119307817394325) (lf 119307817394325)) (node (lf 8855234388183685070992) (lf 16644915320) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 113813212455107) (lf 486445941139456036)) (node (node (lf 14966595743) (lf 1474565) (lf 14966595743) (lf 14966595743)) (lf 4501284810151336230954) (lf 114912858317001) (lf 9150666052579048063144))) (node (node (node (lf 73735) (lf 132507192074417) (lf 73735) (lf 73735)) (node (lf 127005875364007) (lf 15704719384) (lf 127005875364007) (lf 127005875364007)) (lf 35738356228145) (lf 52232909905947)) (node (node (lf 86321931657363) (lf 141304359002353) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992683) (lf 136352327729216) (lf 12684992683) (lf 12684992683)) (lf 47834058006599) (lf 122610245099727)) (node (node (lf 10404368998033204142098) (lf 3309867) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638307680295) (lf 5436448837) (lf 495453140528414758)) (node (node (lf 87045020344130017658339344) (lf 15436128358) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738222026781) (lf 6107619411) (lf 132507057873125))) (node (node (node (lf 7379454313395251101828) (lf 1007715) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824421) (lf 136350717116456) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728441) (lf 6510321755)) (node (node (lf 47832447049751) (lf 3162371) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449600047) (lf 15705227350) (lf 7449600047) (lf 7449600047)) (lf 127008023044291) (lf 53332555735073)) (node (node (lf 6241361947) (lf 3162439) (lf 6241361947) (lf 6241361947)) (lf 855785096552431766) (lf 8707854109071898132676) (lf 66528037642343)) (node (node (lf 3422855203) (lf 12482723847) (lf 3422855203) (lf 3422855203)) (lf 139101174472885) (lf 47834326425623) (lf 8855504637150434525356))) (node (node (node (lf 1433735) (lf 8255135803) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 17047126142) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570601027) (lf 1135030266232520860)) (node (node (lf 7896026205551489900678) (lf 3293453) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62125695672361) (lf 131956428636256) (lf 62125695672361) (lf 62125695672361)) (lf 128107668906183) (lf 9445746397716005191888)) (node (node (lf 14832345237) (lf 3342687) (lf 14832345237) (lf 14832345237)) (lf 106115288719513) (lf 14966972619) (lf 136904835916005)) (node (node (lf 95119098552483) (lf 2064519) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956079) (lf 6510288983) (lf 132507192090831)))) (node (node (node (node (lf 1335443) (lf 62129856946257) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 17046683665) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309487) (lf 123709622509769)) (node (node (lf 5570224147) (lf 572024230268092478) (lf 5570224147) (lf 5570224147)) (node (lf 3288703019) (lf 15704997946) (lf 3288703019) (lf 3288703019)) (lf 6778626117) (lf 105784551419033653416149022)) (node (node (lf 7969714099905612644488) (lf 3277083) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691405331) (lf 16913399920) (lf 3691405331) (lf 3691405331)) (lf 129206375243971) (lf 15638241477)) (node (node (lf 12819095703) (lf 12482723845) (lf 12819095703) (lf 12819095703)) (lf 4501284809600976371738) (lf 123709085556937) (lf 131407546245291))) (node (node (node (lf 1122439) (lf 132507057856689) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 139648178307096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 292768064666468384) (lf 4501419935184131276826)) (node (node (lf 702645114753925252) (lf 141304358904033) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 15906250925) (lf 123158724870216) (lf 15906250925) (lf 15906250925)) (lf 56630687948871) (lf 140202699612319)) (node (node (lf 120407060603027) (lf 3309873) (lf 120407060603027) (lf 120407060603027)) (lf 279253966913945638) (lf 7315497029) (lf 131407143297191)) (node (node (lf 123708011454623) (lf 16644087928) (lf 123708011454623) (lf 123708011454623)) (lf 1423172670715166748) (lf 6107586579) (lf 139104127639781))) (node (node (node (lf 630829) (lf 811059) (lf 630829) (lf 630829)) (node (lf 97318121824393) (lf 12483723322) (lf 97318121824393) (lf 97318121824393)) (lf 141300197695665) (lf 6241869853)) (node (node (lf 87421443301523) (lf 3227907) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040468655) (lf 139652339056726) (lf 16040468655) (lf 16040468655)) (lf 8486466157489704943750) (lf 436900846807679008)) (node (node (lf 4093878293) (lf 3195211) (lf 4093878293) (lf 4093878293)) (lf 35737953558553) (lf 6376005711) (lf 66527500754985)) (node (node (lf 3422904355) (lf 13422878792) (lf 3422904355) (lf 3422904355)) (lf 9298023808194401697964) (lf 396364601467912214) (lf 69826572574823))) (node (node (node (lf 1695919) (lf 17249050813) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 117659958689846) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644359235) (lf 53332690034775)) (node (node (lf 18143619768329) (lf 3244303) (lf 18143619768329) (lf 18143619768329)) (node (lf 91882494582086001678942224) (lf 126459138850916) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128107668906181) (lf 9445746397715736690848)) (node (node (lf 2214846487) (lf 3285391) (lf 2214846487) (lf 2214846487)) (lf 101716973658265) (lf 16040845519) (lf 132506789404841)) (node (node (lf 125906229436579) (lf 10201735192) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705591) (lf 53332287348809) (lf 132507192058031)))) (node (node (node (node (lf 73733) (lf 62129722499121) (lf 73733) (lf 73733)) (node (lf 100616656707747) (lf 102264782405656) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866527) (lf 136903761928345)) (node (node (lf 10403094675) (lf 140203773386943) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 139650460008506) (lf 3288703013) (lf 3288703013)) (lf 918844288368394372) (lf 123710025195727)) (node (node (lf 7969822190145161560200) (lf 3178789) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685090997) (lf 17047715966) (lf 12685090997) (lf 12685090997)) (lf 129207314800843) (lf 1892455)) (node (node (lf 1318945) (lf 13422362629) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 8265082710607389065360) (lf 130857723322538))) (node (node (node (lf 1122313) (lf 141303419314385) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 105564391079976) (lf 26940786663433) (lf 26940786663433)) (lf 106115691421857) (lf 121510733373595)) (node (node (lf 30238247673875) (lf 141304224686273) (lf 30238247673875) (lf 30238247673875)) (node (lf 8707709976289488486564) (lf 131954818023496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 113812943986883) (lf 8265145767599913156766)) (node (node (lf 120409073901723) (lf 3277117) (lf 120409073901723) (lf 120409073901723)) (lf 279253416822489110) (lf 14832738507) (lf 127558852591782)) (node (node (lf 123708011454617) (lf 17046741118) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472891) (lf 50583441129540) (lf 139104127639725))) (node (node (node (lf 1679517) (lf 2039989) (lf 1679517) (lf 1679517)) (node (lf 101716705222821) (lf 14631207002) (lf 101716705222821) (lf 101716705222821)) (lf 9445602264933595545776) (lf 123709890977997)) (node (node (lf 118208171548823) (lf 3350935) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 15705260122) (lf 12819226791) (lf 12819226791)) (lf 3837319128084159971336) (lf 141302345490649)) (node (node (lf 10805813403) (lf 3211601) (lf 10805813403) (lf 10805813403)) (lf 35737953443865) (lf 6375989319) (lf 62129454227497)) (node (node (lf 11476983971) (lf 15033491552) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 122609976533143) (lf 69826572574767))) (node (node (node (lf 401425) (lf 16980484285) (lf 401425) (lf 401425)) (node (lf 129204361732267) (lf 126456051843126) (lf 129204361732267) (lf 129204361732267)) (lf 13624713411) (lf 53332690001999)) (node (node (lf 3246879176145877762056) (lf 3178773) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 106114751783081) (lf 16913301604) (lf 106114751783081) (lf 106114751783081)) (lf 7969930299079227113608) (lf 6778806307)) (node (node (lf 4228112411) (lf 3187075) (lf 4228112411) (lf 4228112411)) (lf 9150418326558640242840) (lf 62128917192783) (lf 136905372803301)) (node (node (lf 8412490009117514285188) (lf 12215001142) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216672799) (lf 48934106505241) (lf 131407411994831))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140203773452463) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613411) (lf 15033573472) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405471) (lf 8120901705)) (node (node (lf 1712273) (lf 69827243663423) (lf 1712273) (lf 1712273)) (node (lf 129204361715875) (lf 139650191573046) (lf 129204361715875) (lf 129204361715875)) (lf 55530236715075) (lf 52232909938767)) (node (node (lf 119307817394327) (lf 3162391) (lf 119307817394327) (lf 119307817394327)) (node (lf 132504104607917) (lf 16913317990) (lf 132504104607917) (lf 132504104607917)) (lf 1663051) (lf 59930162520133)) (node (node (lf 10805829787) (lf 1089553) (lf 10805829787) (lf 10805829787)) (lf 33539064487963) (lf 101553310987325458780586000) (lf 132506789159081))) (node (node (node (lf 1220741) (lf 508966138500743216) (lf 1220741) (lf 1220741)) (node (lf 100617059360931) (lf 123155503644696) (lf 100617059360931) (lf 100617059360931)) (lf 9371810785588483047582) (lf 1794139)) (node (node (lf 1946329107) (lf 1153061708313116862) (lf 1946329107) (lf 1946329107)) (node (lf 7315365933) (lf 126456722931776) (lf 7315365933) (lf 7315365933)) (lf 1630279) (lf 123710025162911)) (node (node (lf 50031738740763) (lf 3227943) (lf 50031738740763) (lf 50031738740763)) (lf 1499191) (lf 5436448843) (lf 56631493189671)) (node (node (lf 53328528777241) (lf 15301640197) (lf 53328528777241) (lf 53328528777241)) (lf 104466155389082) (lf 745555) (lf 62129722662989))) (node (node (node (lf 110512261243017) (lf 9445818464107209818288) (lf 110512261243017) (lf 110512261243017)) (node (lf 3837174991453258285064) (lf 125355600674856) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 141300197744801) (lf 120960977551514)) (node (node (lf 30238650327059) (lf 9482770506747171569856) (lf 30238650327059) (lf 30238650327059)) (node (lf 7449468971) (lf 123159664394326) (lf 7449468971) (lf 7449468971)) (lf 127008023060679) (lf 53332690051153)) (node (node (lf 1286173) (lf 3178821) (lf 1286173) (lf 1286173)) (lf 104465954168998) (lf 14832738501) (lf 66527500755045)) (node (node (lf 1335331) (lf 1474695) (lf 1335331) (lf 1335331)) (lf 139100906021021) (lf 1761367) (lf 139104396091565))) (node (node (node (lf 647215) (lf 2039929) (lf 647215) (lf 647215)) (node (lf 128105521225897) (lf 16107602032) (lf 128105521225897) (lf 128105521225897)) (lf 1597507) (lf 139103322218701)) (node (node (lf 118209782210711) (lf 3195149) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737416622121) (lf 125359358771296) (lf 35737416622121) (lf 35737416622121)) (lf 119311039013063) (lf 141302345474265)) (node (node (lf 12684894365) (lf 3342685) (lf 12684894365) (lf 12684894365)) (lf 101717107974313) (lf 14966989007) (lf 66528037642281)) (node (node (lf 55528357437477) (lf 16643981319) (lf 55528357437477) (lf 55528357437477)) (lf 35738356211759) (lf 999917878962077846) (lf 13503584176538181550126)))) (node (node (node (node (lf 1204359) (lf 9372026984762097385646) (lf 1204359) (lf 1204359)) (node (lf 56628003266595) (lf 16643981329) (lf 56628003266595) (lf 56628003266595)) (lf 140200686117047) (lf 53332287234073)) (node (node (lf 3422724115) (lf 69827176546366) (lf 3422724115) (lf 3422724115)) (node (lf 1053937981860438178) (lf 123157785346106) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5167980613) (lf 69825364451359)) (node (node (lf 119307280490633) (lf 3162395) (lf 119307280490633) (lf 119307280490633)) (node (lf 8855301943827497320592) (lf 2064618) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 120410416455883) (lf 468429893160960036)) (node (node (lf 10671579287) (lf 1474693) (lf 10671579287) (lf 10671579287)) (lf 4501284810151336230938) (lf 123709085573321) (lf 9150634525732254580904))) (node (node (node (lf 188423) (lf 132507191877809) (lf 188423) (lf 188423)) (node (lf 6715398561535624495238) (lf 131951596797976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356162593) (lf 4501428942933745877066)) (node (node (lf 99516071190675) (lf 141304359002337) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218155) (lf 16913006656) (lf 15906218155) (lf 15906218155)) (lf 56630151028807) (lf 140202699612375)) (node (node (lf 102815008792731) (lf 3178801) (lf 102815008792731) (lf 102815008792731)) (lf 34638307680279) (lf 6241787981) (lf 468430992672604198)) (node (node (lf 87046200935750735069642768) (lf 1917061) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1423172670715281452) (lf 5839151171) (lf 139104396091627))) (node (node (node (lf 368645) (lf 1007699) (lf 368645) (lf 368645)) (node (lf 92919941079177) (lf 16912810024) (lf 92919941079177) (lf 92919941079177)) (lf 106115557105825) (lf 53332555817037)) (node (node (lf 84022336846697872777953286) (lf 3187075) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702699) (lf 131955757547606) (lf 11879702699) (lf 11879702699)) (lf 127008023109831) (lf 436900847076180048)) (node (node (lf 2214830101) (lf 3211591) (lf 2214830101) (lf 2214830101)) (lf 104465886920854) (lf 1695823) (lf 62129454243913)) (node (node (lf 2886000675) (lf 12483354682) (lf 2886000675) (lf 2886000675)) (lf 139101174472877) (lf 52232641372183) (lf 9298226494919463764140))) (node (node (node (lf 1695879) (lf 1702429936633724986) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 102266795671606) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644342851) (lf 1135028616763637916)) (node (node (lf 7896026205551422750854) (lf 3326221) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62126769446957) (lf 136354475212896) (lf 62126769446957) (lf 62126769446957)) (lf 119310502125705) (lf 8302034753247350751392)) (node (node (lf 14832607389) (lf 3178861) (lf 14832607389) (lf 14832607389)) (lf 101717107875993) (lf 16040714443) (lf 128108608659657)) (node (node (lf 99517145063587) (lf 17046683655) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956063) (lf 5973401673) (lf 132507192090799)))) (node (node (node (node (lf 1597587) (lf 62129856946225) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 92369177608216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105015911309471) (lf 123709622509721)) (node (node (lf 3422773267) (lf 141304358887647) (lf 3422773267) (lf 3422773267)) (node (lf 3020251173) (lf 131953878499386) (lf 3020251173) (lf 3020251173)) (lf 97926681079912863791333380) (lf 105785658228184424664121374)) (node (node (lf 7969822190145161576596) (lf 3178785) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959840803) (lf 139654083887216) (lf 3959840803) (lf 3959840803)) (lf 129207314784459) (lf 128108474179749)) (node (node (lf 14966579351) (lf 12483338298) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 132505178579145) (lf 130307900137643))) (node (node (node (lf 1237127) (lf 141303419347153) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 12080971816) (lf 1384489) (lf 1384489)) (lf 292768064398032928) (lf 4501428942383386017818)) (node (node (lf 810733704834072708) (lf 141304358904001) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12684992677) (lf 125357748158536) (lf 12684992677) (lf 12684992677)) (lf 98530627489893313900199942) (lf 140202699579599)) (node (node (lf 120409073885339) (lf 3195187) (lf 120409073885339) (lf 120409073885339)) (lf 279253966913945622) (lf 7315628109) (lf 130857454854342)) (node (node (lf 106113677893785) (lf 2064389) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187765) (lf 6241804357) (lf 130307900350669))) (node (node (node (lf 9887797121271134814212) (lf 679987) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289447) (lf 12886376512) (lf 128104984289447) (lf 128104984289447)) (lf 141300197695649) (lf 6510321741)) (node (node (lf 100615582834835) (lf 3260675) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745452199) (lf 123159932829786) (lf 11745452199) (lf 11745452199)) (lf 1646665) (lf 436899747296051232)) (node (node (lf 6241361941) (lf 3244363) (lf 6241361941) (lf 6241361941)) (lf 66524816023607) (lf 7449747535) (lf 57731273269289)) (node (node (lf 6644129827) (lf 14362001415) (lf 6644129827) (lf 6644129827)) (lf 9298023808194401697948) (lf 423386749323493398) (lf 62129856897103))) (node (node (node (lf 927837191354318982) (lf 141304224653533) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 119858981978166) (lf 1400875) (lf 1400875)) (lf 6644392003) (lf 53332690034767)) (node (node (lf 18143619751945) (lf 3260687) (lf 18143619751945) (lf 18143619751945)) (node (lf 91882494649641645356941328) (lf 15705342052) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 128106595131529) (lf 9445746396616225063072)) (node (node (lf 4228128799) (lf 3309935) (lf 4228128799) (lf 4228128799)) (lf 106115288604825) (lf 8781650092566125297862) (lf 136904835915977)) (node (node (lf 99517413531813) (lf 1474577) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 66526963769431) (lf 140203907735759)))) (node (node (node (node (lf 172037) (lf 508967238281003088) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 105563317338136) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833775) (lf 1117015867454570696)) (node (node (lf 10403111059) (lf 140754603065566) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 109964048269376) (lf 4094042157) (lf 4094042157)) (lf 8412634141899923931268) (lf 140202833862875)) (node (node (lf 1269787) (lf 3195173) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 129207314768067) (lf 61029942616103)) (node (node (lf 35736342749209) (lf 13422862408) (lf 35736342749209) (lf 35736342749209)) (lf 104466222637226) (lf 8855378520966094717072) (lf 1071986469458493610))) (node (node (node (lf 40134926082057) (lf 141303419314353) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786647049) (lf 109962437656616) (lf 26940786647049) (lf 26940786647049)) (lf 141300197744829) (lf 122610245001371)) (node (node (lf 47830433718291) (lf 141304224555201) (lf 47830433718291) (lf 47830433718291)) (node (lf 1433647) (lf 136352864600136) (lf 1433647) (lf 1433647)) (lf 118210990497987) (lf 9371954918371161194654)) (node (node (lf 120409073868947) (lf 3309885) (lf 120409073868947) (lf 120409073868947)) (lf 105015777091751) (lf 15906480331) (lf 1071984270166769830)) (node (node (lf 7084274890716363292816) (lf 1105937) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103916399665325) (lf 50583441129492) (lf 139104396091621))) (node (node (node (lf 1679533) (lf 2072805) (lf 1679533) (lf 1679533)) (node (lf 97318121808009) (lf 15033860192) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933595545760) (lf 139103322218715)) (node (node (lf 118209782161559) (lf 3178761) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452263) (lf 131956025983066) (lf 16040452263) (lf 16040452263)) (lf 3837319128084159954952) (lf 141302345490641)) (node (node (lf 10537361557) (lf 3342673) (lf 10537361557) (lf 10537361557)) (lf 66524816023593) (lf 7449731143) (lf 66527500738633)) (node (node (lf 93469629776035) (lf 15301927012) (lf 93469629776035) (lf 93469629776035)) (lf 35738356244535) (lf 122060287959238) (lf 69826438291535))) (node (node (node (lf 663569) (lf 16980353213) (lf 663569) (lf 663569)) (node (lf 102815948431523) (lf 15704965174) (lf 102815948431523) (lf 102815948431523)) (lf 13624729795) (lf 69825498701911)) (node (node (lf 88520954929301) (lf 3195157) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849705) (lf 139653278580836) (lf 132503030849705) (lf 132503030849705)) (lf 8560226109437932765320) (lf 6913024067)) (node (node (lf 6375596059) (lf 3195259) (lf 6375596059) (lf 6375596059)) (lf 9150449853405433495704) (lf 53331750395977) (lf 132506789388489)) (node (node (lf 8412526037914533249156) (lf 12482723857) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 96111964126363120197550110) (lf 66526426882073) (lf 131407411994799))))))
set_option maxRecDepth 524288 in
private def p2438096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32da69ac67d0daa11362a985d0887f113421f83469a67017402f83d29a6317b46544d2f8e8e1cba696c40d01b60d22695c5450b3931fe37c8c7e9a530c44693c3df066934962d38858980700e46014d238ff2106c4504d218c02169c6554d1f88421ae44514d1d93d201da68dc1950bd1346637c8b0091e325f44784d1788fa148a68ac6750ba1344e1ab83369a2322a444f84091195343e03480cf11ee25d44854d0d8f520bbc4134d0b88320d3a684c2030e5d341e17888269a0b1d143854d0385e210da680c4a719ff02ec2f44cfd87ba118267dc49309b133e600b84cd01d217a265ec7fb113d284e65e8a1299ef1f4c3ce4cf586ee116a679c33710a2223a678c09f074133be25385de985b22b46164ced90d2223260cc7451831331e2fa8cc699d7087c39c4ce98962339e2c284d899cb120c2de4ce387ca223a670c3330e61337e19b8b89066923d647a806899bb12c42ea4cdb88e2142266cc8b118c9328600b813f1941335e2d68cb099ab213c2e94cd388322282668c80f0f35333e2c2860d0d9d329e2538ca6996f184465b4ccd8f4a1c2a5d1cba300d1332e3028cb699931804663c5850d9d331606f811a9987053c3684cc1894e174265fc5a5190532f643089f899770bc41244cb9894e13f265bc1ab0da132d62f88cb38b4a174a658c0c50ba532be05d85d2995b0bc44104cab892616f2654c5a50b79329e3e9872a994b16942df4ca384561d02650c5230c912ed62498bb4993f0c4419b4c9d8b0a209a64dc36508c93266248870a992f0f7c19b4c95863221625b3c20d0e5d23464c088d091a7234c2468b6691e723cc0344c93894e1752648c2a3053a10e2647c585103d3236101872c99171dec39b48e591ca015a644c40f190f089463b4c858ebe31fa467c3dd073d233646788cc990712c42e84c81881e118a63fc4930e1531f603487e311f225ac4bb43d788fa14ec25143d587ae016c1ea4c7b86d631e6112827297770f445dd4c7786d60d1a63ac1bb0cd21bc2624c4cf189131ce2a580610cd21f3a638c547093931be2a384a298db192432085e9013e19940a04c6b8bc6139c2f44c69831206542304b658cca2d92633c56f0ac62122453c4110ff2229a632c40f1145318e1bb81bd0235318630d86f498bf131439b4c5d8ee61ce262dc30908b931664d08c57988a2e6a62ac8691865314e10d827098a3130c2f24c4f843a0d2a626c6a31897130c2f34c498fe61cda623c2030e8131162f88bda988719d43684c41894e1d0261fc203066930f61fa8be898770b1421b4c3984060d2a61bc67f186530d63ea888c98670fac4484c3185e2092a4a0c06907fe23dc4ba8940985f12c43954c2d8fe2227a5fec55517f92efe1b88bbe9857263443089b691f725b446ec06911ba23ea614c43710361b52613c5850da9309609f86488f831f040304c238fbe2232610c6831125307e26385e48f8b1f144254bf78f8a2fda60ec40f1785306e37c885898331f5460bc6f90e5530562588c138df21cba608c4030691303e1128738981b10641d04c0b8d6e3026402889e980f131c39b4c058fc2223a5dcc2251771300e16e80769803129c3954bff8d061b545fec55711192fee30a85e297f31a6c2f14bf78f8e01825fac6a511452fce26385e697e30c4419a4bef8332109c16c83a4921f25f44874bed8332109a5f5c8910ac2223a488c98112212fa633f889097cf0d2422683a097cb0f744484be38ba2157c4464be18fb622325efc30908c52f761e183a097b7008c00f85a50b812f663568bd78a3a19225eac3bd07412f4e1128bd186d60d325e7c67311192f363f888a0979708941a74bc9844a0d2a5e3c409168d2f1633c889097870d941a44bc18d6217a25dfc30908c92ef628f864897770f3c0304bb986ce0d2a5dbc9a7175e26aa5dac58509bd2ece3ea888e975f1be45d74bb190a617025d7c02300421c3a5d6c6af0bd12eae257872a924f25ec4934ba98cee15f432686ce97372e6c4d94ba7896a17442b0872a974b131c39e4ba391ea25464bd8950974316b434384b50ba12e7e011801f0b4e17025cec8b90c2a1a9437a4b9b90ba26325ccc4930e1d2e5e37c870c972315cc5c84b9585161e8a5c9c7e90f452e461708076971f08343964b8d8fee2e2e456889e971303340658b3c970f028c2df4b85883a1ae44544b8382c60e825c0c3a116ff06643224b7d827e19125bdc40707412de6246870a96ef031419b4b75841a0cd25b9c54b0f352dc62f585df163d2dbe5988af096db22741d04b6b915a2da63f588a096cf23440034b658cc601825b1c41b074d2d861e38b4c96bf1e743d182bb0a7e01825aec6190bc92d6e16e81de96b307840ef48f391e62d5e02b88e791a6239a466c8cd000d2d5628f87a096a7001c02b88cd12fa23925a8c7590e192d3e478897d12b52d363de87bb00c12d2e28e8b498d6619025a3c3b707412d161fa888e9687131c2ef4b41897a14642404b3f90e6228a59ec21104262cee003806911a226044794b3991e601a259bc47d0f352cd61b7811a9667037c2f24b3190c2297a597ca630e9a299a596cb2d158e18345594b2d8bee17ec55a4b2b94a62ca61ab8a56964f2c9457d8b050e8a2c4a592cb2515ea1d3457c4b258e8e1d645814b23959217dc5734b1f963e2c8630185f1158d2c7e56885ed15dd) (ReplayFast.packedGroup 6 0x15f44794dc79b8e28e41b18a1a9b8f0d6c1ac8a169aeb11f43234d4d86c600fc1254d43831a070269fc2db05be077a114c2290e812f561458d9d0f3927c66ce879a93db01d42b687a3134a0a324f4c7730e6d27962b8856d0901278e01d80370bc903b60cb80ec93bf15c426a49d593be27524f0c3e507ea29c24efc89113a6350a4eec9d314fd27660c9814093ab2a246198a6e93a70fd444849cf95fe29445848a870df22d9a35fc0710d851aee35f80730d75272e41488310f35271e4e389cb0c1a184c51349cb956a184451049c795de28c43078abe81031d743b38afa809b02040264059802a0b5c1468059001d270e072834893830c2c15a89bf85521e724deca5f14b617dc53449b980ba05024dac03b00721d024d8c6f9041a173642c872f0b9a0ce24d7c79b134a1f424d6c3df06a610c24d4c51f090126963cd82af0f45268e0d5835d0871267e18883df06a62dd24cdc1e7172d265e2f78cbe93271d1c5d7401b9362006a4c5c9a3139526264cd89c6930f264c4e14985937227024c1c9a5137d26064da898492ff26f44c1497d935e26024bdc99f12fd25d64c7897c92e326244bd496b935a25d24b1c9a912e125164c5896a8b47265c4b1408588062f5201ac987128900960128034805300a42d14077859e0212026c02500990126012804880970094025404380f2010a020c0790081011603c8044808700b40214041805a0102022c02d0089004e00980768023004403b400f801e01da00dc9e50035272e4ec801a938f274c00d49c39396006a4e0c9ed003526fe4ee801a930b27a400d498393e2006a4c0c9e3003525fe4ea801a92fb271c00d497b9382006a4bac9e1003525c64ef801a92d7270c00d4963939e006a4a2c9bf003501b6036801a80d701ac00d403b8076006a01cc039003500d601a801a80df01bc00d4037806e006a02bc94500ad001e4a28006921b25144864905928a2412034c96b00d123664b588d891c725ac47148eb92ea23aa46dc97511b5235e4ba88d6926725d449948ef92f623ba46ac97b11a924864bd8920921325ec484490192f62402470c97b11c123e64c088f88637260418d4955930225c249cc98112c524de4c0895492572604495491f9302247a47fc98111fd241e4be890690df260c43748f992fe21ba47bc98510dd0c6e49b831a91df24e418d406991f201a2475c8f700d1015e477805691d323a402b48db91d6015a003c8db000d236646c800691af235c00348d591aa001a69cc5fb1a7d31fe3a48c7e971300bc5c44b3d80622cf267cc01319f134be37c8d2e987b21ac61e4be788322f9a696c7451a9934ae01d8d3898eb0db469648a7916e229a638c8bf18e9034601780d085eb01f417a42f780fa0bda0d6c07b035906be03d81ae98df21ac5a242f380fa0bca0f5c02103d507a601081e881a700bc06940cf805e033a10bc031042d08560188214843300c410c44b7806612da25dc033097512e601984b8892f008c24b458780fe161a021c01d0085010600e80408b1701fc2c5458980fe1622022c01d008902ae00f80aa8b470aac6ba4085810a371a043c0871a5500ae0158c708b4300ac637459f810e168a26ac03b09a9134601d84d089a700ec26944a180561282026c03500991676043859c861b021c2d040b5810e167a013c027016902de01380b68617021418641bf810a0c2a041c083037d071604181c4809300d4024404b806a012a0e0c08303812e4601d8b9081d300dc07440eb806e03aa076c03701d908be01c822e81df00dc077449d8056127205cc02701710c3e042830e8387020c0e14233807208ca11ac039046908c601c8230894700ac251449f8056127a252c02b09490806014820083fb00a40fe41ff805207fa6adc0831ab5345e29d8d1687af00ac1eb4c9399261cfa6e5c5ff1961372642a831303d21c326e3c2a9061d37160b786711b87017c1ed4dc1808e046a6dfc58d09f936f626787409b771bcc37681bd0c4536e60db84649b6f15d42b388489b6b210c2b4884a9b6730fc39c4db18a3a19026d7c51d0ffa1e6a6d6c0470a0536ae30a85de9b53011c08e4da7827a0e826d2c15d08bd368e0c383a09b43064c1d04d9f8b321bca6cec7b10f6601826cdc283073d23c647880689b331a7c4514d51896235426cbc6a91149365639483349b270b3416583349b230ff46c7c685112123b602b896b11d936363448d8b8b5a17426c4c8530e15361e4218545109136160c684629b071a6c2ef4d81898e322a468c8d1000d35fe05d8d7d894e179a473c2f300ae239c4984d7b8df21cac42c8473096d35e6144839e9aef215c6584949930225226bac1db040135ce02381129ae307741cf4d6f8ce635b63fd88a89ad71f4c4544d6984060ce26b3c2110e021cb25a7c589169e01a26b2c67919d9358e145839e9ac3151427e4d5f8ce6177a6aec6af1151356e0c3815d038135466a8872a9ab320840f082e504d5355e26485de9aab1eb43d788649aa7146c2404d5190a617526a7c8c10b36212266accd511191f2e1d3839f02c22d7a3e0c7c30f811f263e4805f0f9525364be894c9a9b1be43ea872c9a9708941a34d498eba32b26a3c31107ea0e3a6a2cb45111e350e1f28a709a8308ac1a74d3f8962175a69ec3fd1a771a4c4484d39882e2e42334c6670cd2018269bc64d0cf2)) (q (ReplayFast.packedGroup 6 0x90442d8a689cbf1ebc53245b794ce1f545314551815203f2120c86b14d627dc4e2898d14be28dc30185b70aa21d84447889117d21584339868514b6090452b8dd9076a078c0f385b905ce0b2c21b8bf10d96294c38288d383562862382ce7901be29642f48493094e13622dcc60311e22ce47178e710b7e16f424a848d11ca029c46843b593ee27144c68e57167201a44bb8e5f076a28640d58433075a0eac72780a50b72234a1dace7914b109064358a370b6e1d845f48a5b112219cc30183b503c6079c38283631bae090450c80df0bd2178c253861914b2124c26d470590d61d845f48a5b11221a1444785610fa627dc4e2898d0e0a286436987e10fba0b141658a6314ce092401f8a59124b1dcc603470590d62fa452d888f13f2263c38282bf0fc20b2c5318bf114a60db406f8c751cc60d2a382c86b17d2296c44886850ce6223c2b0860313ee27144c68b391c5e39e452c84931ce216f21dac42b10d628dc2db876117d2296c44886730c0627e44c7862705360d441b18dd71432037c4928c750bd2178c1a5840b0c32398452c8a630df22e6214dc86b0ec22fa452d88910d0a19cc44785610fa6180c4fb89c5131a395c59c8069076a25dc72f8a591cf2286414d8311066a08341018e7514c50a6e3b08e570d0a1584301886b1cb60a6c2df86590e0939e630c85e30176037c64f8a52876b16e44788b3900d224ec46989290632022c04680a7066e0ed41c745b78c0629ac43589f7138a26341ee83f907ea0fdc1f28a5314ae217c5308925143239e41b185b71cf7078c0f386d29cf327e44c7868317fa223436787d30fb6192c5338a650f5e1e6c28b8bbb11011b4e30188f1167238bc3698e710b7d1b4e05480a50913239424488d08b6f29ac1f28a5710be29843b083f514a60fdc1fc83dd0c0621ac4fb89c5131a189c3698925143239e46bd888d0fa616dc2df85c10cb2124c52c870518461f6c2af8a6314ce17443b98c0714b51c1659c80691c9e234c494897706321c122dbc86b10a61694387829b0b6e392a6bdc3f707ea0fe4301886b13ee27144c686730d0619fc4458b3911ba296c4a9829b0b7e170446986c909260c6407c8a591af602ec5318393898e17a214dc8f512122ce4488885310ae16ac38680d301f2069c727812d05360e4a73cc7610c0621ac4fb89c5131a02942dc88d316721a0c5ff8bfd1846223407980f714c61f4c2af85d3048e137452d8e778406296473ac4c70e81234e73988590e1e0c5c4694e738dfa1bec468492586da39cc1a446d38ec20f9452b83f514a60fdc1fc83dd0c0621ac53589f7138a26341d483851cea286472d888d124a39dc2df88590c96196437c888114ca1ebc53387db00d21b4c49489770e0939de429870d0e1e0a9c2db86d10d9e05445fe8e4e924b02a405285b910b21bf437d88d1119a249449d83b59cee0ed272dc7610c061a0c33f88f1167201a447a893b1252242473b83b51c5e05440aa8e5b0b7d39de14f82a7048a1c345cb86fd043139d61b6845d05ca0914101834d1ce702ec06f8e6514b539c62d485ab11a139be4788b3911ea23544728e2f091139b60ee828c9ca721ac19a8891111e364410286831ca539ae02182469cd3169456a4ab195620f7c5434e6781be307a732c67f1965398e730822b0bd21ab47094c1f8c32307a730c22b099e384a72fc76309262e6472c87110df238bc3d487e29cbb124c2e047058b82216437e86f90e0a08643f182ed0489396e2d580d301f1396624987630b7a214c5cc4e57858a0b2c1224e5588de2162729c8d711aa245447a812d058e0e52728c8810c8a39361d48e4c9c9f23c459c88e51c5e12542e244898b5212242de4e4d823e0e3a6f9c3371b2637cc0684e4b97fa1b3a724c4930e21391e3ea8aa69c8b0a043ce4e43834610ca720c18d08c1384e009800f00711b4e59c806916ae25dc3f187a70b061c44413853305ca384c3694e3f807e092271ec03f09bd37d63d38583103d049e6fa8a6d14be26344e289f714d6297442d8a69024e154642f8a60824f180c32685a70cf218cc448812707ee0e242a84e3b8926296271cc7d3179d38de3808b3a9c6b131c3b98e338fd21cda718c2e5104938be32c865716ad16e642985b90e1d38b63ea8c6e9c57129c60c4e298b5216ac4664e158cae3852713c763173138962c2860f0d9d388e2da88d49c430f944484e1f8f56015c4b94e1d81be178a70dc5b310b1386610582071675385e3278e158afe1b3a709c19d08c138463df88409c1f0bc42184e0d86da382e06f83489c13092c12481c90431381e4a689469c0b0bc44d14e0387ea0cda700ccb1150137fe1fc83f711e5149e29385089bfb04a45a94dfb80660fdc446855f174612e24a5c07f00f61b52003c497000e252a6fcc7fb14c937866f0812a9bef1be437e8dec9beb21ac4368ae49be7242447a4df1835a37be46d891a9bdb00cc2ac84b9000e254a6f5c6571bd312542de4de794ba379633a8a5a9bbf1bec6ef4de38df614226f0c9111671154632688590b7e18cc31786fb0dfa1b3c04685511675377e37e8b3a9bbb24dc2844ddb8b4e174a6ecca5706be28da6ebca3706b2294a6eac86b13a92b5e6ea8dd715ae1a245634dd78cf219fc5624dd595e62b5433a8ae49ba71adc35c80129ba3159c2b885029b9f0a2c3e54dcd8b06) (q (ReplayFast.packedGroup 6 0x263e45e8c5a801b26144308974801703342e94009931e0034005800910c226127adc13d1eb619227aec6b50c813d6e3cc83a69eb311441354f57877a0e7a7aac3b7073d3d4e16a830a9ea321ac1fc8d8e98431f6c6104f4f8be232927a6c43702a210c27a5c8af113d3d26296852f19513d1e7a2843302a6053c6524f4582b205546524f438c32178a7a0c7db0d06223279fc2e91b2620825f0c69117c13b8e0de86f10de6186c7714f3d8442102c1a64f3b87f6364c4474f3985121e7279bc3eb0669338e4358ce29e6b216438385bc9e6706640c983a29e631aa45c64f2f833a044a796ce291e5724740f44f298df61bf44664f2785e20912792c6fb0dfa2d4a4d6c2f113593c8e2d28f218be632c278fc68918a93c763d7879a9e3712542468b529e33064421147b98f721edc0304f17841a1bfc19c80cb11a93c5602e805b0f9d3c4e25984b516753c4623d84d49e1f058c1d24f0d87420ab41d34f0b830e1bba784c2f10ece2092783c18d0105281e20c839e9307281c008800f13053c16322864902de14f40304f03831e03a2780c55d1dff061459c45af866e0b2419c44a98b5e12a42ea4efd8f06011c2804efb8022004c01b4ef98d1a308a77bc7e90e71184e30985fd15a1280e03f807909be280a77ac5990ded3bce2d386329de30c1c4234eef837a117a769c69b1da53bb625c85d49dd71d645234ee985660c2a773c5f11d6d3b9617484309dc7158c05a4ed789c611ec24f48fb9dae2ce234ac8fb0d293b8623f856b09a13b7e35386a31c253b7605185c09db701fc03e88249db321ac1fb8704891f123c26c4ed79ce6216276ac521135d3b4e638865f1d3219140da8141013e2fe2767c033005e175275cc8df00853a6632f869b0de13a462c38e8d80ae257a741c6370c5e04a4092865316a539ee4758b3912d21a542d38b571cf3123c72dc6530b79394e30b8e1c812b17ec04a4e0d8c2a2d0a6fdca571af70f9475e4d4d8bea12c43f1c72b10a61742382c7dd111d0ed616282cb0491090e4bc87e281a729ac42d80d283af0d74093c1ab086d034e5358a6d10d627dc4e2898d14be28dc0938a690c06034c3b581d714ae37641f28e2117d6223c5f4868514b6090c50c8705076a294a11dc23b09b51c163018dfa876b19cc06f85e9094e217c5308493076a1c1426d86cb047e10da121c3e503563a3421b83ad07560b9c59c8e2f16ae15fc36b41d794d2297c51b886b13ee27144c6842b117a299c0eb86730cf21a14341867f14ba296c1218a191a9a223c70687d51bae298c06f8d7b099e17a2706ca650fa6286452d860310d627dc4e2898d1d6a14746bd8a531bf70c4419b8df30b56022c0488e990b7d35ee1b68e0b081a3a426a6c3dd07ea3834529424394be1614534876b09ae180c078803f0c4a33bc26e41d78b0a1dac301886b1c2a3324448888d0cb23ae43ed8dff05da3534152882681a729a452f8a6b0c0628dc536812714b2034c1a88dd91bae0d641b188bd1432299c6bd8a1910d627dc4e28891111a0f741fc83f70faa1f6c47a8e0b1212296c6598095019e000c6fd40d394b229a452f8a6b0c0628dc536812701a628640eb83f507ca294c52b88bd14ce1d9c1218d7b8ce619fc52d829b8c323872121c3e514ae28641fa8a5306da0fdc1fc83dd10d627dc4e2898d146e22343ea87db10be3a4c47a8a611c1624244938a5b1d06169404a8e2f0b7a11a46fd41d790d622445f486731cf2296a069ca6914be180c536886b13ee27144c68a37024e0a6c4648a5710260f9469b81ab1d1a22445f5888f17d210dc1d683ab0d0a0b9c3698b3911ba23d40008005062e24444a98979121204b472984b7072a034c0eb81cf01f61f8c121872e853729ac4358a37085622f453387671d9e217c530829b18de37d44478d7b05da1ea44104d7b8d0627dc4e28e9307ee19e4342898d0da62d5c0f180a91cb635ea14dc6790d061a144fb89c5131a222c3ee8e7b05353b4638082070e593b3e51b87670c0621ac4fb89c5131a274c448888d07f20fdc3ea87db167223d4493885f14c23a0c3698e2f03c61bf436788150e193a0e17687a903ce0914741870c9d9b11f429d849e9d7321ac448888d0daa0fe41fb87db02a63ae2746c3e51d193b2e2d3862e9d9323844744ec78b0614d440f4ec589523aea761c08b01a13b0616182489d4b3a940d74ebf8b4a330275ec86b11213aee2d785d09b9b01fc6e64eb992963a9c36a4eb78b4a174223ac4750971121624284ba9d6b1e6c43b86409d6702341ca4eb18ad6148a754cea90c813abe2c186ce9d5b19447564def8da21b3c0ba81ad0b0637ba663c5f50b0a331c0a986d49d5b04943194eab807e136a754c1930c8d3a9e0d68ea591d6246a751c22d0e813a8611383469d3f1cdc57a4e9d841a2fc274dc76f180d3a661ca838f05320b1c7178b389d2f09dc3ce4e9590e61912749c3f907ee2ce2701c3111c053a4620589f89d1f14e42ce4e8d835610ca4fcc9f9001e004c00889749d1705ec048812c928b00444a24e898022260214bc1cb052e09e22ebc907019d02562eb85d1012a033a743c08b0b62174a2bdc57b0da93a162d880910ba53a0e0e982189d0324540964e7f835a34d273ec2031a592f8e3488be29cc7157c2e84e4b8d22308a244c6831c95090647884891671049e0938a6d14d6) (ReplayFast.packedGroup 6 0xc470c49dd90d6277224dc50d09353a9e03d8ea69bab0e0c6ea4d4590d63512756c5f31fa538564368eac9bef180470a499b8e96266a6f6c4711bd911de23b8df693db15d44f64eff8fea409a03fc07f1dfd3be64348ef89e0300cc78049d390d6274a6a3c86b1a8d42be3fd87409e7b0dac79e4e6d85ae39b2834c56b20d13fee0ed8ffa9e07027c781496b94260044007801312d526265098011001e004c4c44c5f98be42b27eec09f1fb933c620c83a1069e063c67850ad9426003c00980111369300e5098c029c27004470950ab963a399456950a986220ce2853c365081e0d1a852c3f517e1428e20c8346a143037c1b4834aa13f005c0a0509d8d06308a14fc2a3053e091211fce49047e137a84dc5f71f6942660ed81fc98b7316c1d94c01980213f284bc1e1212b17140518324a1270a2c3ce5091844a037c1a5508f843a0d1a64fc3df193d423671785bca11718fc1d050898fd622dc843c4091141421642785be9b1336242de50838032128a833c6fd20cd40c681887e6a103103c63b4c5d8fe2317283fc8cd0cb2239283ec0bb179141ee1ee888ea0f307843d2870c81d703ac81b507785420a9c21c50758a6e14c436b42f5853e0bd22bdc6830af541ce37c872c9ccb17b4732507183b207f2837c7a911c941b637c874b171d41ae13a827303b2080262ac67918a941a623f84d2a0cf072438650658b5a1a246414cf199e203aa831c89120c306042e9505f86ae0cea782c2e91e0925b662085d48d2f23744b686969cc71584731505d90c61e32618c769007e0d746184e399c72211a82dc5550ac2207a82cc3eb16ed415e28f8640a0ab21844fc50538ebe2e62828c2a51c3d413e150843084b30d3c12c8348a09b04fc1d24e8d829e3a342c4504b92ba1622824c13f0c8d35c66b8822ea08f17c47d74f699ed21f6c427888ca08b047408d809b01dd3c462818f110a091ede03489290429126e3db849b0f3615cc24050438806410c0af8b46a087218c02d840306ca0c941a3839f074207740ae81fd049a116a820c3091085404e3b89012a07f0f445a643c387860e7a735c8510672032c06283350302213439684b11b263c4c47881e311be39aa81ec84d16cd40ee42790398c0e32aa81bc34b1f2a0d2281ac28b0f4140ce1df83c100c140c646e8978a05f19fc44685d10abe12e25adc79305722d6c3e5502d85120e7c170879c85870b0c3824e238a9605bc03045b38b66388a815c15d028540a63f986a30aed378618b885882fb21a433c86031aca16f424a84931de6224424486cf02fa0b345a7414d8c6e18bc0be814d1bc1409e3ba902584461ce2811c4c10e79408620988a2a03f22c480ec8072037104445049fd93fa00440078013130d406645e83091095405e3648432a02b2abc54d8d271509404e3ba87d09763181c5d850118b36230437b500f80460084388500d9f1e0c4c46a49f587ea31bc19a87d3188d25c64fa80110026003c4b8500b8b06195c7f9500983521964368500790da2162782c2ef11e53aee2348eba801300247824edf80123b7a77dc0091df51ee600487b89cc300247304e138012384a5eac00917a9373e0048dce80db002403649f1801227c2035c00900d500de004803680df00240374039801200e24f1c00913c500ee004803a936b00244da47c180121f02334c0090cd11f2e00487ca9b3b00246ce4c73801231ca5fbc00917ed2eee0048bba96cb00245b24061801201825afc00916bd2d360048b4c96c300245b0500590d21a2444650038a761482800c2b3061d3ffe172826e9ffb05840a04ffb85560a327fcc16903813bfe2aa8efe9fef073c10b4ff58d260fbc4494ff38cfe1b3a7f7c50b08f13fb637c8feb1fd23fb47f74ff18baa15742e94fe9972e266c7f44fef9c322ce412282a116ad3fb61058e570e593fae0f38fe983c62d4a7f3c36b0806352a79cc7ff1e713f961018fd09fc71fec4504fe1915a22827c6c03f1c7a3e3426d4fdf8fd21e6a7eec18f01d53f6e3ba8c0e9fb316b468a4fd789a617a27eac0bb069d3f4e061868b19653dae34f8f6a9fa30bac0f382448a5714ac2854fcf89263aaa255c03f09553f360d280a902b53f2e073834e9eeb3dd41184fc9828219127e3c28d0f393dd616f8f749f8b117c22d883f11853f062d68fc0890f121c37d870e9f8715e427f4fc18d12174a7dfcbfd0b1512ae25584da9f7b02ec07c4fbb87de23ca7dcc8690d1222427dbc8ad11453ed62d686750ba53ece28e87ed0f353ec62d288589f5f16942ea4fad8c823eae2ba879a9f53200435988a89f4f05dc0bc88909f4b1cd42f44fa38e823e861a285e89f3f0b4c1874f9d915220a44514f9b86da037c6084f9981be185c5fc4f97883222a27cac2dd04613e4e45b840f11413e4616482c108613e3e18a85ab10b13e362a9858a9f171b5c2aa85889763124c5d88c849f1302ec101833a9f0f170c30580aa9f0b12342de4f838b0a20927c0c29d08611cfe111873e9eff06a42194f7d8fd6232a7bdc7750e713de614483a69d933b240204f778aba1caa7bac2d70f393dce30b85e29ee3249c10b4f6f85c2109a5b1c28916c53db63548f6b916a227a7b4c691095a17427b3c89117d61a527b2c3fd066e060c4484f63811a04aa7b0c3fd01820cda7afc67910d2224431983dd023e0e8262dc8db1279)))) (q (q (ReplayFast.packedGroup 6 0x2954188886d14d642f6531885f1e6b306c5304e5194c616b488489f7131a27142e985d114d6032c06684b310be1ebc59e8cdf14c2299c593907306261f647894df994d637940cc89f905b2227453287a30f3a14fc3d2913d14a6106c52a8311221229a436d8b2918060f744fb898d138a217c530911b1ca237e43a08a630df22164385886d091a2974357869f14b626f45d38cde9bf319cc253847f0a421abc34f8a5b137a17426f2cdf90db629946fc913d14a629ac8848a6914ae2ca46f2889f1e6a22b45334de5a21229a46f28a6314d6217c53087471bf244f452986f907ba27dc4c689c50fa60b8439589f9094e065420e91410bd2295452d83110b4a2e9c85e4df994d643dc44f887114ca1e6c2b58a1300ea01cc6fc9143064e108c5358b8d21ee227c4578a5f21f621cc43a887110be29843cd879d169643741eb85110a360e74141828b14ba01844ba864d0b4e16f42df8493014629640b880a1038a041408384fca28744245348de514c629ac5c68a6721ee227c4578a5f00ea43ec43988711bf2295c2a7885f14c21be43a389f7131a2714529841914aa29943cd8b4b0a0e297432685a710da18bc2de88590c6a19ec24a848d062e0c6409288cd11a2239459c87a905de1f6441051418bd617c42ef8a5a9bf329ac45890f7113d37965358de514ae22c42098411113e20144fc4de59bf2379289ec421083e27e26f2ca6b185a299c6f28f3514c944e64368d249e6b44245348a6b113e22bc52f860310e621c442f8a610eb20f744fb898d138a1e6c3ce850704ee0b644fc817303221074210864514aa294c52e831110da0d5c32685a710b23cd41c6862f0dfa3cfc1d5905b0b713796535885f14c201d4402889f10e222bc52f90fb14ca1e6c3ce8daf0ad6297439b87410c9a169c0ee85bd092629643bd822f083229543cd8daf0a0e15ac52e87410c9a169c43683450c5e17a46f25137841a08440f444918b02124426c512991ca23a447889211b923cfa892c1bd0de943ee52f910914d217ac30889bd0c1a178c50c85df14b2037426189f89ec7133c7d14edd8c6a18bc0bf8f629cbf1fdc44f4e51a21229a43a187472222298a44ac78710951ba63cd8a648db7104c20889f8887710ec37486db1cbe220236dca130cd21b6c41dc30708c91ba621d883b11021ba432f886914b920ee5098bf710f606ec379883b08c91ba6509843b1102197c3348a5d060e119489b845d0dd21bac1ee913b0fa62e442ef8a5b0d12225221dca1310be29848848a691dba298c3a383bd10fe21f45dd8a550b3210ec0da843d089e112c42387d321f639448928a529ca321ac42f8a610df20c441fa88591ca244aa87dc7d310d619cc2ba9059068e294c1fa88948877284c1de8a5510d62eec2cc887d10fe217c530910914d23b7453187470de61bdc33985eb21f6211c3e98575227210ec8398895227a080c894513988c644dc17089f8a1f7284c5dd859910fe1bdc37983bd14aa21f442f8a612212298c37c83010612112489f8a5b0b4a43ec89089f90aea15b489a854d09ea1e3a87dd12f14a53b7687d8edca26f284c0da846508c621fc5dd81991b3d44a61a791289dbb397c8848a69226e1dcc52c860710be2984249913922761dd4026884711020c0422784490de61bdc89e913f14b6188c2d28edd022544fe35186a713f144f633980bb0bb232cc52d513b942621ec7788668a273284c419859917762204896c64b0cbe44b289bce5f226b284c4218841060e16643348bbb110144ce071806aa263065405043f787ee3012897c31110b13a3e2b18e8ea25b16f4895c5a714b944a61fa8a52867b0fd4188833ca24f03540355125a1a20d1a891c0d314a944860cb81990691447e15481be8dc3284c37081bb1b3a211a88ec22118ed446e2d285a714b61abc52e4c7f8f4a31fa88cccc914b1445e10f8270a22b038c09d80a0a22708b439c511183321ce439b910f8ae2300a886c64114b9442e509813f026e04f428e85170a3e27e40308975050e2d6c3ce82e11a7e0adc1cf41d583aa09e2884c85d10b629aa5adca130a3e145c09b813f00c22d6c03651078f4a4402882c69d13f1440e42e8a64a2031e7453250ff8bde320a87ec891111a18bc166855b18f943ee3f48a64a1f312c43a48c16a1ef200453250f594aa0c4452950f38a7a148a878c5ed0cea1b3a877c6490c82058c0a050ed80b619c2875c09f028143a650988a3216a227a873cab919cf1d6c249860119cd43963a487451579438e509800f1df5341637c8d0489cb1394275854ca1c34374324864102c6437e2a18670a1bb158c29c830ca1b717b43a284b10926339a86cc3d70c9219040b185470ce1435e1108346a1ab070c0e28165008e0462869ca1305121f2a868c20320e5433e20f90c8a19b1adc865c801113d432640188a0a18f17b465f50c585c22032861c6b72183130c2ef50bf90022c3a85ec4b319bd42ee50980110026003c4c250b989aa42de28085030a82128a85ac195172142ce0238274a163011c139505985be384a813c0e70bc5384e5098e129d07284c35c8dd30022003c4fe8039006e0d3a4fac86d1d0526c63a589b090170c444fa480986aa4162336c80900ea202a335c66b00ba19b2741c5a71d0537be4a58deea01b21548064feb80423faa7e9c755171d3c4e0198f129c33) (q (ReplayFast.packedGroup 6 0x4c2d1510187be337e1ab8cdea1f70b6414650eb90d6100c4308a9aa05315ac23f85209f7f19843224ddf8032146c1474c6d9426145c030866102621912090cb5711a2029c0908098974b1dec5d24b7f81ca0d3a594c807115105f66b2864d0b4e1f540be46e9831e43aa093d10914d227dc4c689c507ba1c4c53681270a9e29ac42f8a610dd215b42b7856b1652296c2f485df0bd6299428e8a5d10d2169c44788910cf21a3c52f86150c2e296450c84930b7a19545bf874114c61be43f08c8520a60a9473d4b7f81760f74101834514a60d6c19d4b29824e1ba43898a6d07ba3ee452e851d14c91ba60938b2916fe15cc3744b7f965231b452d8ddf1f7e2974535871314da0f744498b7f0cfe197c52f4c6d9f7e29745948a6b024e01cc3568c6d0c920e743d08a649f7f2ca43898a6d07ba21a44478ddf8fa61ba2620c4cf0b2640a2594ca6b10be2984093854f221229a43898a6d07ba27dc4c689c50f4a21ec5948b7f0fa6310452e88691f72224452d86730cf21a3c2ef857714be185430b859314b228645338bb1190a02943ee8dde9883284c535887b0e2629b41ee86410c8e19cc448886b14aa299409b8b4c96ff1c4c53683dd111e224c434867322192ca6535887b0f4a217c53081270e2629b41ee910914d215c43208a5d1f72296c26784c314c62964363c6f91909049e5358a130d8e1e9459490fb14b64424534812714b2181c3898a6d07ba217c530849316fe40ec2de85c5111e22442d380a30fa619cc52e8c4113f206540c88df9222a17a4324853d16ca11fc2918e4512e931063898a6d221229a41ee885f14c2049c52c8b7f2076223c3e986c70f4a3efa5bfc6c70f4a2ca4325864d22022972363cb29221229a40938a590c0e1c4c53683dd14d6217c530875f092632146c4884d0df2192c326888f1122298c52e87d30d8e37e467d8c0318812ca65358a13220a2dfc52e8a5f024e29648848a6910be197c5308df90ebe392464289f91806078437c82e105b2077c5328a6316521e743d18741169a11fc09a8974a20b2dfc52e8a5f0f4a29ac32f91019bf227e41708fbf85b244025bfca5f024e29643898a6d07ba21a47dc888f1122296c3398b7f13f206540c585e9094e3efc535910914d2181c42f8a61092633ec8968579102a1bcc45d8a669f7f4424534871314da0f7443488910ce63ee452d8b7f13f206542f484a714be441430b8a190d1e223c5f585a7024e296430389f7138a441c4ae8b390fba29ac42f8a61092633ec2de852f1f7d33ee303875f19f5441e8848a69024e29644c689c514d6217c5308bb1190a02947394b7f8e2629b48848a6907ba21a4448868f111e1f4c5f585a71f72049c52c860713ee26344e282bf05b22ce447a88e112a229ac42f8a610ebe124c2de85c10caa39ec8838e49190a079c37d86f91ce612ec052804109b5049e5bf812714b6444487d8a5f0e2629b41ee8fb914ba44248948b29032227e416c911b10ca440443891410c7e1e8c532514194261bc40ae8b4d14c92ca65948644a2531c4c53683dd1f72297432f8a6a96531c4c53683dd0ce62ca444882d910d629ac52a8a65074a21f43ce4b7f824e296c5bf9111a1f6297c3898a6d07ba3ee452e82e113f22ca453581910cbe19125bfca6b024e296c87d8a5f0e2629b41ee8fb914ba197c5bf8a650f3a0b644fc8b291bc92dfe5328a1310e221f43898a6d07ba049c52d8fb914ba43ec52f865f0f5e2d34533911110d629545bf910aa2231c4c53683dd024e296c7dc8a5d21f6297c32f888f11221f543398a630c8a06440ae8c030de6139c3a0510b826e0e9287dc71314da0f747dc8a5d0cfe2fa4449886b0fa629ac52a8a6521f62dfc3ce87a310fa442c1d24b7f85b20e745bf89f8a1f7284c43d8b65217b0a0c3ce4127a1f6185452f90bd0c32049c50c50bd94264424534871314da0f744c689c5057e0b8416e82d91cea298c532879d0f4a446c53088650e8e2e5c3d78b4d14ce051c3ea88931042207c342829d1b99049e87d8615221229a43898a6d07ba27e40cc81950bd231ac25384c709da298c09387d3111e2134535872b10be1d1c5304127a21229a485e8a5f22361c4c53683dd14ca442453088651832299c3d78841108a22f4172812714ad43ee88889f9033243ea888c2e105ba0b6473a8a6314ca1e74888911b90be29aa888c71314da0f74532910914c221943d78a670faa306444984a71abd44164fc913f21f706542f14387870e18ca628c0df18a1431e35190c0a1631e1c85850bd86c20d6c52b840d14a539461ad8a529bf306646f2c1910c892ca60cc91048e2729948848a691bca37e435b8a5b0d66297435489bd14be15b42b8854f00ea227433983dd13ee26344e287a30f3626943d28e5122221d043a18713040607747368a6108321024529822f14ae2ca411b87750ef60cec5338a59019a32746638e1705de44a2728ca131bca37e42b6889d0f361e944d287a30d6e296c3598a5d0b5a442453486a9137a297c03a867313ee27145318e5114a610642078a551ff639b452b886d14d6217c3d78b4d217a29845938077028e215418c864d218e16f43868cb714b212542468feb143228dc1b7804704d543de657834a9ca337946fc856d113a1e6c35b8a5b0d6629742d6910914d21aa44de854f0ce60f747288b290812) (ReplayFast.packedGroup 6 0x4409e81990c86345c28b828b093a1e743b7877f101d49be16e828503bd49b620d841d00212d66928923b0032120c1eb84a109c619040cc91c5002208a40cc8011050a300c5ac52498732191a5acd03516b24922928c71524a149ae4358a9aa4d32244447923f0faa4902933c2e105b21e72928c01909460f5c02e9250a4cb230442352498e864922928d25124c706640c88642a4a3005492852618842107c008525f82be050292ec0d31535496e5968abf15a217d4577523b8e2a48ea92cc5f11599495e2d28acea32f103c8cb525581a62a52929c5a5151948ee91d807307ae005400c84a300ba49460a08646a49f2244588524d857a492e0f092499a321c3c57b52478e1e2bf2922c1bf118e211a921cb1d15a619fc578523da47a2b22920cae90cfe2b2a91fcb17159e19fc5764d199a322bda91dc71524752c8e5918afaa4770f5c91d523d8cfe2b9a91dd03524732c3c4308126a46f48dc2f685f3144d48de5638605144548d61eb8640a4671c542515231878e0182917cb3d066948b6030922b8a2e27c2914c79d0f623674913d033221548960ca818f074d488e0c7809f01dd48864609124a43f1d1c839521d87e20fcc59c41f983f20dc4192497f802225fa77ac8c11de9486e17e92198816118a735c3090eea09ca5d1c20d20e6157c4288e6b06720cd46c984b703022e8a90bc7ed0fde438a90ac49909fe484e29c8480a22f07bc88b4c618b363182908c5ad0cea17dc2e84ded825237b2071c0e30bd1483e3fd8c06a41b1d941788c9ca4172184542520983ee0c92903c5df0bc6133c06e90e29d9306a40d58ec8a40b2184529440192861002901c2d7240321c43ce51ff8f221ce26fec1251bf9383e1af8e0ea3fb0b7411751fb8bd6177a8fcc3d709fd476e35c91daa3eb02bc05051db8d6e384a8d7c0d70701374e21086ab11512dfe5bf86b71ba6226c44b8e8322a708b41a791d50bba08a26e9cb7f0d6e1ae46e980e5001e107c8a94dd396fe1adc35c8dd31142107c8564dd396fe1ae440387fb1ba646bc4be4b7f96fe476c8fa4b7f802a47045bf841f084246c25bfd1c111521cd45bf51dba3f222a48ed8d4123ba17a28fcc41f084222648d791b1215a01bc8f391f7868a1d028facc0b227a228a8f9c13d12d53f863fc8fe0a103088484051f1883e108400951ef84420d328f6c6a91e9547ae17e826aa3af470435c91d6a3d3193456d51e7802613248ca51e5884203841a7515b900a456a8f1c2251749478621080db06993dee3f88f7aa3bf147c3cd51dd899a00ea8edc0e723314766009897ca3af470435b800ea3ab3f2c1a78b7f2332474401b51d38c16181c5104fcb88423f2a695c4cf1a56105420b90aca37b133c206840b237947462668740a39f0dac5e451cd88060e828e4c22506d61dd48e451cb977622028e4d0b5190d471e169884692ff003c009897ea38b15d40cc82e10021470e7c082eb049515460d28550a38303942f451bf881a300c1b2840b21c60d2a8dec011236146ee3ff87fd21c546e63f987f521c546de49088e89f4b1ae40738fa4a36b147c88251b386ce352a8d8c4cd099e003c01d51af845600444028dbca35b047c32151ab8c9a32da8d4c013001e00444c54d97845a384c4028d96a34f08b473085e8a34b0eb46e6450d8a1a15dc2a08480a347119c284430f84e609c4158830ea3432004454519f86ce435a8cec739045a317a8cdc2b106154666402880721c5465e465889ea32b374c2f44c6d8d4231b28c9c7ef05fe21128c8c2d10615123e7a4848ea31f0db4608518d882622828c5c61b2142037c7058c75189a300a8c4c83f10620af28c3c3cb079201828c2c6450c8204dc28b8060a30726947364d9b878a366a8c0c8af17e9287e8c08a1f06ae286a8c0c36106b629c2783c6f71e0e1bb2878c64d21e145fe56787d5159545f617881d6a2f71f6c346888ca2f30a1c00851778e821ce43b784d0a2eb201c4505173907a1bc28b8c3bb077201828b7c3c7078a01828b6c403068d45ae4478beb18f9413e153904e9f030a8c7c0516986a60c4c1028f36a2cf0e7487d51658fda1fbc0074a499492291c3aa8af494931d1c3b08a48a07f2bf43b08a4e9427284c81f4e239426388a004ca1300113b7e5098ede9df7284c77d47b994261ee2730ca131cc12f565098bd49b9f284c6e749f1942627c2008ca130021003e509800e8027284c0094dd39426374a3e0ca130f8134ae5098d2a8cd3284c33447cb94261f2a6ceca131b3931ce5098c7297ef284c5fb4bbb94262eea5b2ca1316c9012650980488097284c0254b9194262e42030ca1300c12d7e5098b5e969b284c5a64b6194262d828b1cafd10b62bea8b0c5a90b562cf28afca13073e0e84141813700c145763b987f322b7131439d51598df21d1c3854cc586de33128abc5ad0cea320a66ec5fb19b945561b78e0a9d13284c0098e889a3b284c35986b51a39454e4509059069d454637886f50a8602d2819ca132065453e0b783d8a29b0aec15c8324a297284c5a6879ca293177c2f4861901d125165098013128942d6509834b0e7a42d439c51478ade45163248bad0c82450e0b186e89b4306646d0500d90a240328a0c5f5190544b61f58892a253213c33f8cb0a2232c74886c86915c5441e4268b50a20b1e843cd82db0519168e5098011001e))) (q (ReplayFast.packedGroup 6 0x32c45155297904a0a8440f45f3a52e2b442f98a30a58b003c09a92c4a5a71fac4524da582c23692968c25708b50de61bc8112a59f29cc6418a7ca59b016c09a806d0519252e4a58a04a58f117423083771ab54b0e387870b0f5246de8db81e8a4fb17040ab85bc8e2f1c5c5234f0b996228b24dad0ad045226d26eac0cb1e2527664ec8ad11e162a0a4ecc9d91baa2b545438a350b4a372a4ecd27d14dd12764ec849c8137026c01b49d98b420f5c4ec864093bb277454a4f0b9e4628c224ec49d093f2184532449da586168424e86a1093e191427a84f31e15127658792c3093a1a7485d83d71ebb1e6c16d87a0893b127458792c3258e1684075849f1eba190432284f509e6231428e85170dde057422b80610dd2278c1a4827d0f3a1f4c965cb1d24d648e444752c9952231bc53d52c78b421a7c5a5849f0c82191427a84f30a2e1bbc0c3815d13c64b1695c8060a5872c3c4ec90d8a5834b043ea8a8113a62a5a960ca9313a629f295fc27d257e01b24ecc5a109460f5c02e805f13b14afe10d81dea57b07b40ef52bb80e2203c91a52b990064ade13e879ca56704ec03552af84fa39b2950cd3f0451495646286f3030e020a836ca8907d629ba766d1790f3912762d0849d1d9a1e043c3805d00be14ec24f89d98c8e276400a91049d9b12740758ecd0ee641b41eb8ea894a33aa428b8071246a19140cb86a1014229449225235826204ec5288060a0db34cc3e987ef22ca1fb482c9217002225144b58963069e41b44fe51af869e0d1c8d78036a43b083490f4fdf8c824a843234ecd9d9a3f7c3c74d3387ae1e6a528ce4500d528565698b0719062b024f7c3df150912861a48347006e089c871449d893a427c07584830e862c3c2d09235094213d427987730f0e346425183d700ba191c4ec86e90326022450a88bb0dee2204699886108960d2421d89ee942b2c3c250849d0f0e218492a49ef942a26ec4f78aff153a2c6c5848a51150e0c44106835910b21c3c2d489cf20e60cd40f188d10abe4872950c19324bd4a5643080d2a0ff2c4484f907ea51b288c2fd8a20a4a308b41a7524d801e3bec709834ea48f2bbc3028a30a0ff41fc448523995360fd4542507f94fe0fd454a4f5d89ea13cc3764d1795220f94552449f9d9a127c4dcc5470c81138e54d83e5155d1276075849d0b423e747f083d70d6a1acc4dc449d894213cc271878701d6127445b8f9d1a2e1fe418088469a2f1acc35a927093c7003c0a0449d893a25f654d8b19149e2a14557835907be4a52271c0eb1f3a1ad435984e31fc225f2271c0eb093a1d0c250878709ea138c9588d190906168425183d71eba1904323805d0a4a1a7c0a086e901120d3c1018afd136e27ac5088af1160e2c645278ad3248e34bc94381e703c612cc83f449d8ee61282075d239255e1274881871501d519b616c82d3057903ae91c92af01d6127623e87a124ce2cdc1ce864903324a32075c49d0a8e129427a925101d64abc23d847d2472192c2418d17161e4934950866d13c649ec959840500261ab42bb52b396ca0f1421382d90bbe18ec1d249e3882a278c93d52a1a56249ea926d24d24f72b349438b0ca49b4a842ef439988361acc00940eba55e11f491c849d07322d94075924b85061e82075c399247212745b283c50cca197c2a384a50f0e1dcc27b84f524a24abc23d847d0032120c68b80eb080a4a4400988610aea07fc324839d257503ae1e292b70e86492c95984270032005c20b81c310c202dc93d838101d5492e16c82d324990e6624e8547094a1dcc91c92af08fa11ec92884830e864ae486c86490cc204f41ce839900c22d5492592bba3120af48e3882d0aee004a95cd2af03322c3c9338b370fda004a95bc41b083a004c35987f70aed1e063c08787093d345e0cc8d16a56b3c0c2f352b393c6109c0ca81990bcd278e20b85df0d5a00444f152b18d5e177a957c49d255b1c542d052aba4ce0a0c3ce87a10a3a203a954c19521c548e638a9238a54f18e43cd8575101d227631c889d0f354a961ac8b74a517005c28f928aa547198403052a183321ab4601801305c21d0294fc5a515a54a3e039928ea53b0b8444f529b963e034c92985bca533077c03652978c1617c4511512591724492946c575002548e691c849d251a18e494281990b4200644f68012a52b2a6c5428b071d3a293a8e3c2e1238d4a4e575867f15994a3e03a8428a4e3004c4bec01112f9345e03981911a2e192291cc49d09060f5c2d0801724722c3c324928f24e14a461839272a51f197c32586af10b62c7c6548acca51b12742d083d7002e4a2e91c8648a5132b4c58c92878b4a17c42de523982c606440a0449d8e2a127491c83d70f420e74323449d8e2a1272931cdb1001d127691c849d07ae498c942928713da1902943c3d713714a16170879aa507003c2b69048a5032a4c3ea8a96a4ff1ba4321527da4a62a346e58a1ca4f704541a0811ca4f301d42115277918e211c3c552758962305a4f1c6ad0026003c4f15249a492220200dc00f003526e63238013001e26e4251497d801e25f2939c8bd108d49c684f867307ba493a84fcb1110d62a52699c88110c234cc0b0909f094549be0f0826aa4bf027492f525189e61504252523b89c611ec2504b5983e60af238bc2f11549127691d801924a22d6438b926d24de) (q (ReplayFast.packedGroup 6 0xd449a98dc694732a0451c8e0f14e14d6654b8c6f1501178630a85e08943270c25053578c92058c3dc535581ae00da9a9c0b306494d4637f872aa5bf4b7c9a7c5e909da178a96fc0e501ce00dc96f851d1f5643ba9a6c1630c913546179882499c317ec2588ce11aa14d2e09a864499ef0e34447827719ed4d260c193489e2f23d43808f169d83082c760534982f203ea9a3c79707494d1658a8b07150a2abc3ea912ca4ab0ee4157839e918b2314376861b24a94d0e9418b7ca6831fe418082e2a67f106c20e89f8a67b1acc72f533b958212c4569533990be4c8299bc417082a004299ad26703323a22999c51f09021e6c2b992faa66312fc240532f837a1bba289c6450c8204dc2898060a65b04fc5be8f0d07421924951816f0a7a19c2994cf0d26514cae9519326a65300241d053278de613e43784b41968201ba992d29f14294c8e0b783a49d13003c744532190c629aa98fc5a519b94c760088013001e46a42fd897aa6371f4c722531985064c4e9519184a613134c2ef52a38cba4a8a97bc61724414ab67d990ed1fae04f432490690bbe17a406e8624a1db499c87651039f66440c1ee9267111e3f5c3e981950f3649ee83485e8a20743b47eb813d1eb63efc786922ca1db1fbc8694fd78026438c7eb4ed7880a4c4a67cc51900252cfe02f90ec9167180c984476d87420e9416c828e89e73bc4030449d856e0f6a075c86314c902de2798547022a1db405b84f301d61274451887322051c566b68b0e89ef004c09e8648893b045427991030a8e1c54252877b0cbe22cc24e847b0cca02dc23e86490dd2005c0a08bc109ed22ce279910316ca02dc2a3864b09061c5476b83d7094a492c27a85df24f51df62ef861719f1045608a885b0ef9045627980b70efa03ac59f871507ae13cc2a384a3016e1df43248665002e129427a8ed70c96120c45985df028201cc08a92fb24f5045638a84f30a8e02dc3be88b30cbe3b5c25284f50bbe192c2528787022922ce38a83d709e61df45b2924b093d1df638a80b701d6440c3be88b321b11df695684f30a8e1c54881877d0946005c1eb80b721b21924330814100e64bec58752ad89e6151c38a83d7016e4364330806124962c3a881c4f30a8e1c5405b84a509ea3b5c32584830bbe4a224f0c9e115610de6026837893df27bc54d49d98fd62cda3bbc03b006e179a3b6c76d0eee12923c2c2ad0f4102de05b84f30c721e144ec86af0d5a4ab43bb92fb22054ab627985470e2a129294dd1710745276605b885b13b203ac05b88b309e6192c24192f693b302dc42d8785016e13cc2a3871513b21afc2528777254e440a4ecc71509e618e42d093171eba2c3a3c2c0b709e6151c3bec77d0f0a129205bc0b7093e2c3c05bd2ad0032005c27986390ce6151c0758b3716aa3eac7ae93172632004c35a8197031a4c6c882805b055a0aa433880b725f61c54252877b09ef192c08ac48310c24a6a05bd10500b6272c3f4885f10c2118425280b709ea13dc3c3811504620d3c4ec531b850601840b78da0a55b4ab427953198d5a1ac400953178d3a1a840095315873e0b3c22e531386021182968c36b25a231da8b9d1730ddd4be616b82db0e8136be05d8cb489e713cc23e92f910c236ba988d03310c94c3e11082e2a613181c55a530185520e7a97cc4f308fa1e04587523384f60e7a845c5670aea211a6d7ca650f033aa47d68f5d002513ce3c0910309e51e063c0849d25f24c523c0c4f3093a03ac42d878126321902528c72f10a645023c0c0eb093a358c845931689e74c2424e80eb261e13cc98a853b22de4c4a279cdaf09e603ac24e9309261e4c447d6878120924bec3cd8897110226123c0c0eb093a422c98744f3893a4c2491984f30f0214ec98a44f3a46603ac24e9309261e4c4438a8daf26021e3c2798a50a62340d431f930294a34c5429d916f14a24c444ba4a51a62a18fc1d3828305121e6403083bb02d625d45289282a4674c2424e80eb1ac64c2424e80eb26362204919853b13954c6e98b93198a76457a989d3150c7e4c0c1d38283051201840b5898526264a0a98bd04913094c56323839b0f414c4e0cb80a0a6231ad409f8b6325054c3632086450a7604dc0304daf893a03ac9848daf1e724c341458011027a0e9a986c715093a4c049868974a61f190429d9232a61b0f5c824530b8ae215d43a05309a6022992983c27f03bd36ee4608dbaa60b2a9c1f58a7ca6070a2c1d35301a55a127497c886120922c3c97fd03513094bf63f5922ca5f71e6c7ae880ea5f31c541eb46bf80ea1afa93fc22d068d33467ae8fad19a1366693f85e2893b366442d849c9b33366424e52f790ba297c6988ad29b33217453548b39166366224ec71509394bd63ea8ce299d32c1c5698b1515e233a456052f381b6438a723c86b1af6391c44652f199c6295a946c1811671184e94686130bfe2aca977ca8b07ca2a7a976ce1321c60d32975c09f006d4ba60698a8e95632ac454e52e795260f9455352e3832e4b8a972c3eb15114b8e0c78642a5834b044464fad8a3a3eb2970c27d05f60af296fd17925314b7601b803917a13eae28e8faaa5b72a3c33f8a8c9c8f391c555497f9312168c6bd897ea57701cc95d86b10c894b6696b86a12576191296bc51d0d3a190294cc79d20b24a6440752d580960dec1354a2b9596) (ReplayFast.packedGroup 6 0x388644883dd18461be43d788131c42180c7de864b1ff3218452b88bd23953ef636886cf1f4e23c44ad8589092a14c43854e2195462eec430915f25d116e644883dd18461ebc26b8e2107de2cc42dc8b41169f145c2cb854c9683218452a8987a2be366c91845b98c0623c446f835f0c962d943688cb7052610bc02185b903c6092a1ffc7af0e86197c45d859b10c2020c44082a70d421a745dd82a10fa61fbc8b29059112641cc98b8011128a0f7410691af130d0a86423879d059e0acc0df4079a6722bf4527823d00f2485c15080790df24ce49bc878f0e860ffc9358b6f155e180c08a8b4f06b22a145358403076e358c1d0839f027e04f41448b4121752d3e4f589b710a2213c26b8a6b076e2d3c02f87b10a2e165c2a690350c9607f42df85bd014612341928365150a2e8c81e4b4f9f7a4e2c1ee8b75150917664ad858887ff0a8403c86f9047a4ce49bc878f0e8622343e987df0fc22ebc018889107fe2abc5a78fc511220f7437c811515a61ab435890bb0bb249748b88d788bb31ac435690bb06020f748c38fbd24720d942508e0b1786117402485d9107a13f25a7c23d111a1f4c9bc8b4f1f8b01749154b4f8e8608f403c82a1155e1be45d78031111a1f843ef889107fe4de45698a6b07ba461c7de923906ca3f147058bc30312356c7fc8644854301e437c823d26724de43c78743022a485c9be86f900622ebc1af842b09ae204c150884f16de29ac30190091bd6390c1f7888726be1cac3d885170b2e153432586cf0aa62d3a90bc94b0c062812721cd7b11264dd43ef8e42854310ac463888d242e1f4c02f87b10a2e165c9228847059e1e7a03cc6f9047a4ce49bc878f0b360a9c03c835106be0d641b192e70d361a8434e937705424cac50042a185424cae460859b111a22443e983dd09e619840dd901108c6186c18089708543274455089890be216945f182bf19662164448818111ea024c48480ce80f34de499c878f0b360a9c11e874300f21a6c350869d14220a849bb932a89e736742794fbda30e3ef45a35377a4d62abc85d88c122e24d9e3f78301080a1b84230532ba6fa1be40188baf111a308c44887d307ba0ffc55091a911820c043708461230e296a150c42b242e214493590bb14d60a24819935f073e2dd420a8a8480f34ce49bc878f047a01e415092e78df2166c1538aaf265629aa7dec39f026e4e2203cc59b054e01e44fb42a18856166c15382a11f7a4dd2150c7431af610ac9be86f900622ebc2cd82a7242e2144535935f11262dd43ef8a8505422b4c9448cb50be23d1c62d8b57086605d459c5217885622447ded35f14d508f699c93790f1e3ef411e51f38f5e4dfc14183c51f6640b48f983a4999b0f7466692e69f7b19cc041867310c2049c0698a55199b366c9bf49f38356184483a86d70a5a4562442c86113ed17266cd8b64847b08f458342a78f6202dc9c3423d847a293a150c59b0c2a2fe4073921713e61ecc4189366847b08f49c1867326721e3c150835906c6490c542829b14650a863a1937d0df200c45d784d7054e28449218aaf15e2171c34186850c06221459c88f111ea014402a899b03ce0a8446f89510e1e092c12285c9091a010c101820d1ce23fb45428a6b014a0d942df834b0d923ef2250c365098612fc8df84a093e7177c2f184c3097e03947668776910b4df437c8031175e19fc341868526e6333447a42a78e864df437c8031175e135c5088af10d064ddc153888526ea3b449b9423da6721e3c2cd93830df219cc9bc8743022a29ac9c389f326fa4cac557935f06be08f2995c7431182461c99587d3105a1fb43f78b8f21762a140da8c9aa6fb082c3f09072a6bf0f742718d7fa066457a11ec6f900622ebc339937526be185411e8d7f15094d7e569869126bd08f633986150bbe08f425388850e554d7e56992890d2617c47a388f2a51312549448f998a6e1c2a11ecbeb00621b1433986270b8e18547cc85df0d2a28cc2538fa70c161cbc11e843693e7166c03c835f06c628049be89f280f301f403c8743049208344fd9385140223041b29187265620b43f6935ea70b01f403d9385086d4cae2cd88c126561ecc778532b80c206ec995538ba30e100c821839f27130a0c03053878f62145c32e854ca70b01f403d83dd07ca10e44ff83a9073e358c1d08283027e4a8c82b8034806300cc018872ea70719cc99c93790f1e2bf40419381252a2a429c0c7af26fe0a0c1e28b55209a258c6b18fb321da0e940c88010a6ff2d948c240838f5e197c45d859b11024c9c37681670c36191432081870a2e2eec041537d8c3648829bdc5170a9908f611e9348999b25442e441158e86120c66681149c872d5c62d8e431671250e155909887ff32d42f88fb10b4a060404985d1065e01a47898943062e0ffa9bcca6510c22c3a9bbc35f0d0a1a0c33f82a7111e1f8447a89510b9216e49bad04f13350a9e1af86850d06222c1f68ed126e623d44cd81e705420a9c470824b1346010a6bfc20d0e5e35fc19d53738d0a16e22e4c005040e12dc39744738aba172423984b6a6e32304630c1bd18c14dbe1de8880a6db061c9b5c15d01054da62cd86150dd94d9e95186eca6cb100c1cf536381762f0a9b0c4bf00754d7e8df845ca6bb46fc1a4535b8b3201829a9c6071515285e1af8361142d4bc69788a549b8f))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c3d785c50ce615fc920865f11760a9c8818881109a21541d48bbb23e6333467b8a92a4eb49f4828457f8ce61be488187430f0e15fa55acab30cfe2ad22bfc57f270a49d48b9c86114b5440e3d787870cbe22ec15388811f6648ac322816100c20ab45af882b0fde1bcc0c389e2a11b17ac309925b0cbe22ec15391730dda06e40d9882b0b26018498e827d2295171611e86732612204c37c8baf24561714427886b151627fc24990532076321493e8a038a6e41422e2c6730df24c240188baf0b8e189c88193850afe223c3959073030a0b242ae85c50926414c6428a0303920a9459c8e71211915fe43093850df200c45d788130ac21f8452f86850926414c6428a03054a23ac46e8b391c5e15fa4b9cbaf0df2414c64282a51c5e03da2e2ca050d2915fe481897301ef1be42498c850b7a17143d585ab00a615fc83a84df01ee02aa9c5c8dd12a611ca9c3ca7317760dac4c7538590c229629c1c70f0a6a1eaa915c7af105a4dfc1e28305050648aa881c7af0cbe22ec96b888120ae191426981610bd2440c37453098bd622cc32f92d720ae4c22133c267161d4df655687b3111a22444e987d307ba2a0c722836b1386260428f89f0a6ef0f741a644f3911a22446bd89d30fa60f7455684f3150537ee6fd8a548d8f1e1c545888d1122274c3e983dd25de13cc539426784ce2c62279c36b06121e1c15388c108c611740dd81b5037a0184279804b056e164c13582211c25099e99c886504ce4ce403c878710264ddc93589eb14222c1c57e8ac10d8e2a6c37c8c2320a60a9444883dd09c63a4c9be895515e237dc3d5537d854e0c241b888c1230e1172153c599054d4dde99c80790f0e204c4db8a11160e2bf456086c70df2181c2499053054a4ddc427903b24fa14dc70f537780f22d64133888d11221f4c1ee925d1afd099e1338b18a6eb41cc164888e96b31ecc5ac528385064134970898084cf099c58751cb96fa017c1df81f7057a09fc13d86450c8204f467c8e8180de148a133d33915fa472c3d887b304ce49ac99c80790f0e08dc3a184a51d01472e8e59277a6722bf28e5d277016e099c93580790f0e08dc3a18e8195822c1c37c90530c0e1b1c1528493153628444f589b71026189c8e58af10d061a147408deb24fa387a740c8570b563cb40e481cb20e6222c3f08395071a23ac0a58e80a3972b0458386f920a60a9450889b71026189c36291cb2506018429b81471c3d4d7e7d9931ba6360042995c0d90c4a177a8dac01923694c6e3f78ecca55b23045df5277a6722bf402d82670ce601e43c39277167e490c32286410dd249ea93bc2670ce601e49568a6b1536415c93b8aaf2656338c98d8984a5c307b414082bca4ef07dc182805b00be0dc4460918724ee4bfc970832524c6009a995c64525ae04ec0079165256d4ab632592aca647010426f52ff86ee06f423252e98a3e2692956c6270e8601e411b878704ce49ac14986c5250726dc4f58a11160e2b0454d86f90c0e124c82992870b7a215c79681c9039641cc44585610fc20e540bf8694a4ef23040da8bbea4df04ec7d989e284cf4ce403c878704ce1e94922cafd0d8f2c1c3638ac084cf4ce41338afca3bf145c81a48c78a2e05b403042678ce601e43c391df04ce4ab492042678e8601e433991df248a099c8c28673105a231c145828924de19c428b8649027e25d2937c16d026e192428e897522634cb4898800e918f231c9418670918f04dc99142678e8601e433991df248a20b41339184905b147c7d990ed09ed099e3a1807923be19cc92288c7105a09841338c2524bb01749164c2580c240cc0b68324918f1be43a180790f0e19cc8ef9245118e0dc41db925d05160a2493b8517184a25ec012803924de414a93bcd7f080e3ecc85d525da44e413428b92fe918f1d0c03c91df0ce6491495e828923be231c3a180790f0e19cc92292770a2e150c32488470fda497293bc06124ee4b9e09b8648a4ef4ce428e87990b3a49da95ed2272507145c3d0525d827a42ea913d22700c1491659f8b5920ae2df4531828312ea391495e87d321a1477e339933900f2477c43252318406487a915c2bd209a07840f6905312f5477e5ac9312a39716649c34b59877e0c1414181f7057901e603c8b59235f2184534503d815203e27fccdcf23be26027dec13f265a2f641d386b10512003a746c7df096a1caa5acc07916312d061b2834694130a045ac45b98a3e4cc21ffd17122bd0cb6196885880fb01ec03e843680f301e4150cb07047b21845314079847a4ce49bc878f09ae204c3a180790f5e02dc7de83ff134e28241508ae70b722134427886b15222d04710d16f0f5e2204414915f1f66272c81693811bf23b3428f928312c52d06301864b0b7a1b3c2968e8d1c4116e644883dd0b722eec430915f01a62a422dcc3dd130e345a150c7af016e3ef432f88bb0b36020c44086a10d3a2eec15087ef22ca4c5c008896287ff0ffc4308a3687ff0ffc3d780b71f7a135c3a185b916de213c37c87af1026180c5d78deb242e2d047fc864b1c421b3c746c7df1c87154c3954e218c962d942df86d10d9e0a4c7464b41a6fa1be40188603109e37ac5d7886b06be402472183dd168116e67de84d70b72485c37c888d0fc200c471045b98df222343f08baf0062485c2dc4fbd8f5e145c2cb86630a99) (q (ReplayFast.packedGroup 6 0x2bf2369c0691b9a24d46a84513a67201643c6851316323eec3698b15160e2bc49218ad30faa34b42fb8cd520a2224a65ccaf10c2228ca369d33900b21e343c58b190a263eec53586d3162a2c1c37c87d5022a22344498b0f24d60f742dc83b71f7a358c4c246d399722c5458383710b8e135c11b87430faa26dc4f58a1115e228cc34186851bea3064696820321d61b4c54250eb868e0f74875888e8da71be46b382130da623d402889512586123425b4cb9808e2c1c37c86190ce62c5408a8c1921c232e27ddd3391f762bf2846c52522bd3eee583851300b24ce458c878b0f1a3eec58a87d5183234b444984a71ff22b4c65a905187ba080c05d833317a22a127fcc69b1b55086e10d91ea9f77016458a86f90a264ce43c5878d0e86045460c8d2d1f7629aa4b3c05712ce196a7ddc2030aba129c3398b150faa28444db86f9163236ac56985a50d26173c2598fbb14663fe48284fbb8c363eea828c371040628444f58237150a1edc8b6926a8f6f223c42c82c903a21eda7fccb3d06b63f167c7888919e53eee1b881bd008e047427e80b30af21654412806105ca01e2720c02904d538861018df78516077a289d33900b21e343c58b190a2621945838e210ce62bf458a8aaf0faa34b444982031bed388657e87430df22c545578af10faa045460c8d2d1416080c71090ab248602ec9a2889306ce4dda710c203162a1f546fa8603142227ac4db84d70b8e37dc449888f18421a144278b0f0b7238843258b7d230a26140fb828303bd38862df85bd091a12dc4a78953129a2374174820f104223443d480a711c937de1ee83eb150a0d9c1a34c95856e40b2289c05926721e3428986730d361a743508b0714d62c6457e8ad3268a32d41b380bb192a2c549358d2d2176080c20a834c992b22343ea8b148a2729ac583851300b2282e58a8aaf25ea2a6a462c4e90bbd144e99c8afd00b24ce458c878b0f1a144c5058ad3192a2df43208645026e04f446285950b1e01846fb87c92396148c17c8cf89bef415c95f90ba992b192c32e92a31e9e40cc051832506ce2c3c8198d7f05060e9409e863d1ede26ba505c6150bbe129c60c8b148a2707dc0f792a30a262df44c24a03877a10144f1d2c70741016602c8a6d10c2016458e49ab8b5602aa4c0c5571c8525fe45e888108ca06dc5fb49739c5232544664955894e304a416c7b123bd1b860fe81db257909fe4308a6c84cf09fc0f991888107020c13346c7833239022e2d10b026e15fe16c83a089e70c043f786e0854f1f1c1e7888084cf0a9c3d780611102058432240838f8e22041e2805b0c8a1ba4156905701063ecc3ce84d310561fbc2f486f30dda278c0d9862281ef004c4c1407986e207dc135405984ce127c13380790f0e15fc07b8b05157e01642e28a99105a171454c886b0f5e35ec4e9889109e62ab454183dd117a0c241b591211102422c23186c31c160f446a145c58f5e02dc36385c50a2e4dec824883d105649247fc45c58f5e45bc8af8fb32669016603c878701ee2afc582857f04ce171454c882d20ae2a6443587af1af6274c4468891155a2a0c3e983dd117a0c241b5908f08c60d1c7d9879d0c8a26040c38058905b2d94332899715a221ac6bd937c8b8b20b49bf40f78afe099c03c8787267203dc2e28af5156e2554548886b0c0e35ec4e98891197e2a9453d83dd15920dac35686b1223a4bb24aac7af016e1b1c710805d00be4dec415922c8d8f2d9431c924a8b8b1e1c2e286c715722554549886b0f5e48aa4aac9ab1416204c3a1908d15d2440c4268df720a11b1e37c8787102647cc363884f10d626544ff93531516124c829927d0b7a280c64246c78f0e47cc3a186c7111a1f4c7e287af10c23eac459888d0fc21f4c4a58c2311221be401888131f7616740b98b3911fe255452f897325de0c2493946c78f0e47cc2e287af11760a9c34d869d0d4222045dd889112fe275436383dd04423f52363c6c71a722a346bd8aa0a3e7171484688b3129642348818b6f109e1d0c5d786f9102637ac9c29051a07632145cc865920a1440e44688910fa60f744c38d9b24b942363d788bb054e33368b788808b8b1ebc3258b650c72492c846888d0fa6269207bc57f04ce1ebc03c8787267203dc9c08a9110d635ec4468aa50fa622f418485c5110249cc881864081ef1ebc3c3874301ee33348f98a9310d648ae6bd888d154e1f4c45e8309110249cc3cd91038a722eea666c7430f0e204c37c910311662ebc4a5922b109e21ac5b78ccd1516124c64290531bee49d2666c787199948ae07b888d0fa6333482b87af0c8a190428b851d10c248d47ddc59d116622441ee888d0fc21f4c611894b0df200c45d788131f7635ec4e98e9311fe255452f8973270e2a7a7ddc8b31516168c642905305fe0a949398fba999b1be491540f78f5e192c5b2865f116603dc55c8ae920761b3c44688910af21f4c9488ccc81ef192c37c8baf006248ac07b908d90d640ec54540f78cbe22cc4a58b650526192c409888d1122308c3e987e10b8a4bbc7dd8d7b1d262a8c47f895501ed3eee4a58a8f151237dc8048fba8aff15fc8d782668b8b197c5b286630f5e1712416c3050f5e20b41e292828aff4ce413380790afe33da4e1c36b211e270c96e4cf790c229822e2d2911f6616722bfc6730f0e1d0c2e2908d0e86) (ReplayFast.packedGroup 6 0xc60ba81ae8013002499c8cf70a2500260b58fbd14c63ef4532933900b21e343c585131f7a00243d28237169a051c37c874314ce16dc4fb898d0062297c38688211bea34b414e82bc806326344fb84d70e861b1437c870d22b2208440f8c19092a0a742a98e90801300247de8a6480133ef453180b7267201643c585c507a61d0c99c80590f161e3411b85131f7a02dc2e280090dba1be426b8bbb11024ccc45f8031118a299c3ea8c191a5a3b6c36948c59f5a2eec8af840716691b7636e83d38a2e0f4c9bd46dd8dba232446288808dbb1b74462d16f11891b769998fad09aa1b74462ca670faa4bc236ed33325b23eb4440915f205a4aac008934326fe009436e86df09f900262e280091f7a144c99c80590f161e3446289310a2e3342498c0b7131616e495d8bbb1f5a2cd45338baf0ce61f544984baf9f5a19149a78d5b1e06438c93392d0966b2eec440915f205a110460192ab00224d0c0128c6c931722fc6a88615110245bc76948c5a67201643c580b70b72144c2e280091f7a2314464888114ce33443ea8517257645bc4c586731261262e322934f013e3ff2462c0b70b72354434d861525b219149b588c48b8b1be47de8513267201643c584d70f1a08dc3a1866316ca197c018898b1776299c3ea8d2d18323b6c2e286d38da624c22e2c28316aa17124c5c6f90cbe00c48818a670faa34b460c8edb0da637ea498c88d0f6f21ac52a46d38aba297c52a868510d63b64637938b0f6d171618192e105f225d227aca5f0c22286217cc28320990ade16b81dd046900260b58fbd14c613d459a87d50df24ce402c878d0f16144c00482b70e860be45d78edb1a5a30641018aeb159a19fc7328e8d0966224c05d8b8907ba2f4453f42f9856e011c30c8aeb0faa10ac11b87430c0617143d48baf1db634b460c82f9094e15e42ef88250ce60b0417986cf1c5e24c227acb35267201643c6878b0a26002415b8377008e3ef43a18c010bd613e427a86191a5a080c4c587a50da62eec331937a8da71f543a18d2d04062ebc6d586d293171f546ac8b968da74dec9998fad11021d0c696820318321be401887d51db62ebc1bb842b046e297c4c58061028e06dc6368def005245e4135817302620b943228825104219cc2be87a911260b243694def83be1e74130880f05c2116a636c20104d60bf4222880f130e3f1a4c5c7d506ee10ac078829306064b8413580290f3a262c40784b518da19fc73282bf1c5e4a344494dab86ee10ac078864b16ca0a4c3de830325c209ac0148b55131631b452f498b93164134546886b18de49a453a83dd01ae0d32636c67f1cca3d3c368814f1bdd300659a933900b21e343c5804718021e942e24c0198022cd499c80590f1a1e2c2898009056e011c05b8cd121ba38ac27e4c01966a4ce402c878d0f16144c00482b706ee011c7de866316ca1ef41818d2d05f2080c86e830d04d615a4014879e87a7163497d42b786ee011c32f88bf037a186c63193271d321a7435090452436438a004cfbd14ca00240b5426385120e920b5cfbd14d10026289826310fa01646008b3504c6414499c878b0f1a011c7de85131f5a334486e851722de298c6368e7d056e0f4c0b3816102d600246d48d73032e186436142b7856e0acc1354c6d8faa011c1b782f91a8a18645448a8f14de2a3433f912c9803098c289887d267201643c5861b166a098c828878d008e3ef428980b71aa245bc53187d518da0f4c0dc816b18020472636c7d505660adc696820304d630061b790ea966b3ef402c8a6684c741447de851300b2098c46488810f4a2d340a38a6714c64ce402c878d046e1d0c37c87d50e1a00848ac8edb1042207c696829d0a5a0af683391b684c741447de8513267201643c5878d14ce098c15e87a514c64ce402c878b0c361e3402385c58faa1d0c40f857905f31d0c37c87d5022a300215ec2bd0372017430d80470e8602dc440933325ae4b6417c85c506a20dbc53186f90faa1cac6a284a7151229bc27e83eb225a1b7c6798dab0b9e2a322e2c11b023a438c056809b050e4a6217cc05d0b8a457c8718b35084d0af65a680b726664b5c668851700c24b6417c82bd04fa27e2131d33900b21e342898fbd20a21e2c30d80470e860784014825104c6442c02d820118da1e945cb8a6298db06e408e815f00b61e743d08fbf0ade203c636869b238a3a84822510b969a3eb48a587d3101e40b4933834721d7351452a50519f7a144c99c80590f161e343a18b650cbe0a4c875910b078a0acc533912106de26342db9050a243011c1358a670b6e39f45538ce31525442e87580590a26197c5b287bd0526199499c878b0f1a011c7de87432206299c2db82f925c20af4885826b06de2634828cedb1a8a27345498a8f151229bc83983eb1ace44b41099050a2170164289910316ca1ef405b93330cbe4ce43c5878d0e86080c01c82d7046a4a9c96f80d704b20f74839924111250be63de807705f2452c3d0856f101d440e5b287bd0cc64aac4c350eb80b2144c32f8b650f7a0a4c3328fbd26721e343a1802904a2098c15b914b0f421f4c2b7863d101e0e9415f9267068e26349ac8d451db627345498a8f151229bc1f58d67225a414661093729f7b21842894fbb8c360dd405981b91b5135462ca937a8a27144c58e48c5918a1bba289d3390a26))) (q (ReplayFast.packedGroup 6 0x1be48398df502e61cac08a820318ee2a145b983111ace084c59a8ad30b4a12d42598b3917122f5e0908bd18f521c345d7c29d10412dce25389a90c962dcc56984b509663d3c051820302e628444db8c77150a2cf404480a514d601ac519837103de2cb40238f5896e716e48a280e30a2e01ac5a7c67102da05bc5968a6a966b19140c7934e965b0dc40f7832493bf020c465889d13be0022582c51716e507b60f681df04ae4b824efc8a91317104420990ba93130c0c22d498383120d2244ecb0f01060024400851d113a26bc4b8c54b0c81227628e800910021e6a041c08312e22c14004889d0efe1abc34f925b15a219cc65f8abe92eb1074996806a92e3020c42f8009113a020c3bf869f0d5e2cb43399324913b002444e8f9c928b060c34b48c58a7a192244ec0090106218c38946dd8a3a1e049a68b4a84cf0efc13340838106002436e88c5113a3f8468e48c58106002436e88c51a3a2c34498c7af24cd2316004889d961a20d645683d48f0336747d946dd81062c622e6c359041a0c442e646398be22b4a2e2c0110026258a2d1c72f06622162041c5a30106127a2d1c083161d0e6620f88a084cb108485d41ff8d5e06540c88649269e49ea0b5c1bb0de5059620d8dcf00d9020e04187af04c902de9668140810707fc0b2878700121fac05b816b01064cf444f88a10d6a4d7c1cc88810f3a0ab487d439996ca198c182859d108d020e004869f0cbe020a0b5c0090fd602dc37081650f0e05ac4598ad315820f54339839887ab1fac44f416b80121fac05b816a873332fc583437f8a3e1e0205bc009016e22b443241ff82ca1e1c004826516d622b43f5841b083a07fc9af88b3073107fe3f5816b8d3e227a0b2c0b700121e3c0b581ff0fd622dc2e2935f06fe46d499e88a1082205921bfc7eb116e17149af8ef10b222284208801302c907fe844800882d702dc00487eb02d607fc1328b6516d61e746fc935f21f5099605b886483ff02dc0b5800925fa04dc00481ff0d6a1acc3f5879d051227e20ffc0091f3a2f5c99f416b80121fac02d816b115a4cf444f88a10d6a07fc31c8881055a2d7a0ffd28513f105ae00482650fd639140ff83d502d64cf444f88a10d6a19b400982bd801e26120b5c00902d62cfc13283d50fd639140ff918904fa0af435986b513f10af682b8f9d130a3794931426580121fac85e4165801e25d205bc0090fd60af405b8831106a36743d987b10dc22c7c13285c50796168c3c38371177e11740b28411064a07bc44f933d0ce6003c009837e8b471b743f585c50b4641c40fe90990f461474008883388224d022d1c3cb0b8a3e4c450933d1b8e0f74208800f128a168c4b58e9d13f91b762048d7e84cb218405b87a504ca1e1c9224399883a1b8444f933d0ce60e64007837fa35225ac65f897a84cb002443082bd0fd602dc41887b10f663674419878f04ca0dfc36e897d11424cf493046dd8dc21b740248621113a128c27e8b4b09a91b7636e889d8a3e1e8c87d88a086ff1fac1bf90990f4618e444f46e18d5e227a36ec0b3130a04d4050864501760364289c67307a732d4569437f90c21fac325816d02de0c944be8369219e228444f933d146647c4210867307a509963d88d9d10c204dc6bf8b63083a4cf485d40b7857a00243f5826506fe22dc2e2935f016e1e1c18488470a2601745a5859c8a27422428945c588261ad445240b780120af41bf80b704ca1e3c5a791870dc21b74024908900b646d43f585c50f391b7602d8373016606dc36e437f84ca0af400488610fd60dfc44e805d00b646d43ce88c50f0e22cc498898501624b344c28645014219cc35780bb19662b4a462c0090fd61e741bf889d00b646d402e8265016e0af4462893100921e3c02d85c5a1f61712462c89d00b600243f5879d06fe46d402e826510c22314498d35f0d6a48d432248c58166016c14692cd00da028406b897c8b8b00247ce88a11aba277c41e85c4913b0dfc13280090a274bf443087eb1c8a144a370c0090fd602dc132878f169e0184722837f10c2144e7d9879b2572147c4c2926f001e1ad4322437f84ca002443087eb06fe017402d81371afe489c5b1841d0f360a2c9a1851f13090dfe00487eb25fa0a0c9144265857a002443087eb04ca2cfc45b837f0f3a1e6c31c88a50a2643ea36ec8b7177e0c9422f81fd0a27104c9af437f8812229431d8b4684cb0af459f864b00120dfc3c782650c4a144c8da8fb309a64ac456992870c3f2b042498afc8a272cfc289805d02c605bc8af922716c6303420e828b1f6622747eb801312e225ac00789fd2352031498f897a87a7262465b898284cb2cfc1ba83d3236a144c0b6816f02d20c940f78265023a044c30f86d381b200da1e9c375167e144c02e816302da05bc0b4915f184a2d8c20e8265023a044c7d9889d0c3e176c9958efa86ff0af459f80090fd61e1c1e986dd0da605b40b78fb30f3a1e6c84c8639064a0dfc7ce926121f51b763c38b3f00121b84369805d02c605bc6128c0d06fd1b4e59f92fd0011171631084fc87a71e1c15e8b3f00121fac1e9879d25fa42640b6816f064a0da44be4513967e4bf21e9c2bd167e00243f590ed1f661e743cd92fd051618e428f863d02da44c44c242c19136459c32442bd801205ae3f58f6a80b31f6483982c1104100260048fbd14d9) (q (ReplayFast.packedGroup 6 0x106c594528d89961cda786c0711e194a2e55783eb15094a262b885750e6d3c3678683a6a50b0b5c16d8738a5070a0c3d9879c918b04fc4628b7c9b8701746e14ca18a3a1ff45ca4b918ade15ac65148c5918a3282585d27918062e4439c4abb95762baa57bc013002248da55dcb0b1576339c57b527b95922bfc91e8eb6a4f31cf482c8736a4eb15bc2b58736a4df159437a5269837e0aa4159839ea4c70a0c3dc87a0a1932b348648b00a4bb169453a5257a2a604f4996930300d5454e038807322a5492620488a2a48b017402d87d0a46f00ec01b85e8a46b0bfc917c22104e51d265838afd0df21d222bfc57f07490b56425884105aa06fa915c0e721c51d263a48b98a4530bfc13952278a0614042a0830ca4370cdc70192e4a1e719248798644a1af105486b51f386a628da187c415061d313e06f8c4ea0931524252487990f245bc28b9048a3d702ec73251cb8a3a191a416c28b239648a43f68011027a0e944169032a3971fbc1449228a32f2c140304f83a066018409b876c8e9f1d3c7c1518b9d7612e28c4ce1321c6342c4fe42c185821e8a786cf0d051d45b62599350a2cf1ad420e88a2885f10bc36a515783461b52217c893085e20924bac41d12e905960b2813f16c525d609e930300e21ad44ba91538a3e13da0b2c8030512059428f87a2a28f1acc7d4851d10022d243248b3f1c560e743cf5145967e38aa8a1c41b1006434a89dc891111a0f743e98dcea26b14749738780a263346442c512988ca0b4c22f4dd5819a3752890c86b1639442e13a827105a208d2881d10914d2218458c51019d16351a87ec8fd015543ae1b791ee926324c47f050c9932e2aea043c849010e210a862c411219125ee0078013002225ea85fc7ad24cd42f630d81b30de1208e2b08555104536b630d859b1b591f162cb87c497471d2c5d14fe98e963fa2670c75319c13b264419268887722fc21d407b80f63b22805c41f2015410e1e090428dc31fec3708fe31816227c35c8c030e8242b416c87a324ce14fc81450b3866e0334065922e9fdb1d2c7f6502f90d243f2090ce7102413fa68078fe8940717dc81745cd8eaa17322f7c2fd1405123e2f7848e8877218421d4f698d223da26e4d00f1b9101663a280589e5b0084796477d899a1df284cc40526293b2600e8ec8a017201c8a94b5b8f2e2d6a741c8c122751d5e35b8e828dc717b480544ab8eae12aa107c701041d13ce37184f28dbb1acc36e4c77881a31da5e2c869178941c61b4918a89231d6c24850518d5e4512815c8c12269400e2fc912882cb200c0b24cbf8d5632fa03cc30300f13f5e94590568beb17d48ab4c518c323142730c22d1cc127861c189e0854f22f41534f4b8d3e3d2a309c8670c25377e03a8dde9f93061c8154fc788fa400a711c2bb1c453f0e5ab88e51672083c4664fbf86ee42ca7dec6cb086d3e7614e82a519221b2c4134f9983461b42107c7d9041e1cb27c8c7d91f221cb27b5c7d71671142e23c85d10cfa142a7acc7ad1f653bee2538fc29c0348dc92b8acf145e48fc7004a2b945629f25a2c7d516893bc60f688a89da7345c4474ea1894e15e427d471387be0c441aa8b76813b003c00990ef0e26017429e8fc8804f02740af80269d3b152c2a1884a9d33298451b8d4914ad3a4644f880104c939f658a87d51639391657c87d515fd38ae2a587d099d32bc456985ed1582124c67445c5801e171205bd109016d37be0ec80389b8f371c2f14de5802e03a26e3c5df20d235626d5c65d0a1e19026bfc599230d356632091430c9121d645888a2816f21d443080b714d1354658289ae90eb02dc58c47138ade148a08acf4b0cbe22bc320856f218a228a05bc0b7093e04520f6c07324f104ee20f88a8816f045404180b710be1e3205bc009016e200c400811510c21c4c32290570c82145c3c9879913f237e409d8875114504ee098813b00c207b40354713822a218400488730e253476458889e816f0454004889f115221cc4388eb50c8a415c5a58df90f3a145c9628ecd016d344e2998f9899a3298437c8a6296e72a445498b7315191c4e38988a2997f22e48104c6d8ae6451a08ad3210229300659f851f20ae4d5c8da4bd790c6049c4544b358a3a26920ffd19711510456041800911061d0c313878b022a2cd436289b713d628445838afd0df2227c3e981ff0c722b4c2d28ba720e61cac85f84b304ca2a141098b89161e32d440190bb02e61a5a5b9c5a518352cd608a80830f1600243a18b15136e27ac5088b0715fa2a6c57886f9113e1f4c6fa90730e5642fc1328a850622359c10981ff15a6169425a84b3171232d43408bd7167107fe0ff88a284cb228c1708264913b14744d741ff85c207fc9a78b91228e438a08acb0715fa1be4004811511722abc54d8083113a1e343c58743166a2b4c31c92890b4a2e9c58386f911722abc54d8a1113d626dc58a823716e61f4c44c872b0e5a12cc1018c2518022a12612c311220130061a3836714d52dce37c8a1113d626dc45483dd16e62a14188835719be3d1c002848d25852dce6e9841f21752cd658387430c2a4ac42f184a701761cac3e988a907ba07fc85d841f150a0c4468943d996be0ab41ec49df8316065408d4115961e020c465889d0f161e34004874313be1f4c4018899162a26dc4f58a11160e2bf454d8af12176) (ReplayFast.packedGroup 6 0x1d42e3880705ba45dc2d2841f07ba407c15f8627048202241c58a8114de27244c889fb14f62ce46f58a3910c22caa51ccf4719490e2e33e86810b4a0d5c5ed8ecf1e8e01f44758b3911e224540968a3906220a543898cb111c90a561d58431052a0e2a658c8eb1206195c05585be994b01f47828b57075610c251cca9715221d646f58e7316ae3e743d4870c848301d42e3880705ba45dc2d2841f07ba1c7415f807100da1d0458581c7254e129c3a184d7204a411c0178c2b048229bc4fd8a7b14722ce46f58f45148b0eac5ab4241805e16941ab80cb018a3d1c03e8069167223d449488e1008629145f88217238638bc1204a4580fa2a4451d8deb23862d5a359c0170d661d0235ac5c701062c7c2d28b2905ba201c66087408d5f16942e380831652107c16c82dd07ba201c44f8c2d25222c7c5778a79151e2bb41888357066e033435784a70ba21ad457589db8f3a208e8a5887726951ad6041929116520b743578a0513b60b64403871d057e01c403a888316161d0c35984d1204a2bac522879d05e21e94411903110411ace23f90ee8d5f42bc57540838d6a1acc0418cc32175001e2f685a50e9a333c2de8ebb264e329465a8eb719623a1c36880cd096a053c75386af041e001a661c0830d661ad482a46af819612d425980cd167a1d342f685a50df237ac7e1863f8fb241ca113c02f1a1d020e88493790d5e089c4988ad30ce64de411389312206020c65a80bb183a29aa041d3790d5e089c4988ad326f20594357863f2206089c498842b163e200c15f86730b4a375466188b70602020c42485791d6e32d476792de998710ac15f88ff962a284458389b713d62a6c542874d062235344da84d7109a3adc65a92df0b06330c75b84b30b4a1d345d38cb51f8623fa6ead379044e24c457849b58b4a21643808eb71baa32d231fd379044e24c458c822726f224c43578ad326f21abc58f88030ce618fc75f8ea28c7f4de411389310d5e2c7c40186b50d6619cc75b84a7215e0b5c3d1851f0c7e26d465a80bb0b4a2a146588a3323ea29aa498c8b12189089e4988aaf0d5e24c456986730d5e4de40b28b1f2166440c49891ef1d322c1c40989490066129c2598cb5044e1d1c93b42278176089c90b8bdb0b4a107c9be8af1201202ec535919f10c6293c1a78afd06be080c6f58fd11c3e3fa28f7cb1f1196433c74ccb07129200cc56984b509662abc5ed9217153630945424931a6f224c474c50eb896a12cc6128a529d331abc8598b1f10c24ddc52b937926b2218433986af22064dec52d84a70066107c90b8bdb196a02ec1138a5f14c612d49be90eb1d32299a875c35123de376274cd009064e0afc74c8b391a1e32dc0d586571c5e3c141d584389d3302ec0d183e301861b5421b8a19103a206c42f90eb1d314df62d280891d0e01b42e0848313514dee75b8a5aa6ef4de4430816514a94d669ac937390c2295a9acd3590d5e45cc0198627110619cc35782bf26f205948819217139a2f6c11e84b509663094902536b80662ba453c84b5096630929acc67326b127369298995139a2a4c5468a6f0ba2174c25a80cb019a3c4c59c8701062623e47d852038c42012485b50b38d5e2c7c901937926d6129c49886af21654dae40186b50d661abc71989e91395480e9bc86af163e19cc90188cb1fc60b7485784a71291480e9bc86af163e19cc90182dd215e129c9acceb726b1480e9bc86af163e3f8c9019172a6b31abc8b95203a6f2200c3398eb7094e480c85752e186ae2fc296fc5a5160e2bc454284b50d9e1b5465880cd0cb23a9a661c659198632928e0d2df15721d7c57a50b38ce6252675b8ad291ff32c406680cb167223fc4a480ab0b824c9c24b45b18b62215c1ab92e121653f0e25980cd01963f0c78987a903ca1c32256c585095a32748e086d48e7f1dec39f52e7a5ce2ae43b28b02a6af01c403a8b0b1ad94d4e45b889ea6a308948ad532da65a19229a6c41d11514d16023826ea6831dcc0414227883e089c1a7530f86de011c91a42ff85fe4c3a99fc76114954cf657e8c17160d4cd6039851d21dd4b3696688a886f70dec1365333965629a2728ce511431356e6ad845aa65b15ac23f90f29b830ddc6e05233883648ca995c2a908b506860d08dcca64f14cc29686cea04b1dec81253258982120298fca670eb2298298ec78d262b012427f53098822200c45252fd92ea3a2260acac115a6305457e52fb95162a4487c8a8ca5eb357444f841311954bbe82b864509a6063c5d64d4d93d62bc45608ad3162a35342588d39198e16143eb84dd0daa05d407a8ea6a5db0da41a452e78e9a1d4c55e52e595ea2adc5648753185d4b861f48b3c860b0c140fb8274a5bf1d1c3a98ab6a383068c7824ef1860a09d415c884499f31abc03a84cf1de2470467c49cb8ff6272c28f84d1215e300c16b8fe310621e724e5d2ab13960b647f152dd8eca2ada96cc75b15f54b5e58a875915f932b658a8a4f195a2aba968c80716524b3644f841111954b1652f8a67193a296267ac1b119e9148e6ac852321e601743744ef1900a3bc267cd0ef19f22e4474052c39fba0d3a012c00f0026009295fc6b318114aee3ff9024a57342d46a552b18a3e43ba790ca8d24a629bc7908a1ca5571ffc3d14f0d827a107478652a780320044268880704514a6620d9174a523)))) (q (q (ReplayFast.packedGroup 6 0x1ea45d78b9685831f644cc407d916e4b4a017cb1f15a62c1c1608aaf153600bc1ab8a84805f16945ed8a85005e19f4005831107be349c03e8f47066e084c1088b39019624444e48e6e858329e45738747058103de00d803526f201b40418d6d0ff642b444f83dd08263f5c46580f70e722abc1018a9b0db74b84542438ba1ea2cac80a40f78ff61dcc3ba883109a21e74857802583ba08ba00dd37900362004041851d1d6a227a00dd17310be0e2c00d88612279006e9bc8083106a01b41c586b5164e00d400d80b7114603dc01284d50db633dc3e9883521f241cc101834f01b618846ac90dd07ae13ec9c246db80da493207bc08300da1ad411e402590e6415a00dc08300da1ad405b883511523f5c00d926108421354007896b21de217c07b800f004a258c2d890db12f51ad66b687fb084242b21c5c85f01060e2c43a88610db50e2e9bc8083106a1ad43fd8b27163e00d434087d31106189c1c592048b5f415c4d4864b19c90e2e5ed85a50582002c2d78311071628045558aa7154a19f46b3916d20e6084c5c486f91bd62ce45e8812087172f6c16085af0b4a002c1ab83df00fa0e2c11e45af8b4a002c4ff8a9315122a4433e916d20e616bc59e831519bd0b061608ae88d6b1ad40418d1d00da00d421186dd913e1abe4398df88c87218452a438b86ae19f45ed85af17e21abc109872907163ada2d7c3df07ce2ce447a8069126e23da160ca8f154625244a2831106ae084c19a412d86220cdc06588d70b5e24540968294806b4de40368083006a190c16092fc8c871714744841d1eb64d32160c8010a3a2d243248b3f026e465a01ac03526f2020c16088010dba3442160c2c1083a00d403690ba85f32c1433842c1806a020c9bc925700da3ea485d4035a6f201b404182c10b8a00d48d4841d05f117164008877113d0be67d488a91eb646a2160c32708323ea46cd898723122d9428b813d0c8500d642f937913b620043e98083106a01b41608383163e220c3138b270d020be420e803512d50be6041806d05820e0c4418627114621e417c8035a2da2f6c2d280f713fa003c00980110b8a19f400580350df241cc1098b3d167223e47c7487992d60be68a9813d260601ac9bf887905f1276e041934d26f2227c43b806d20a921de28e8b4926fe21dc141879e858335b43fd841d113e42b428e8ca1166a0b024ebcfbf03b208d2498c311152916be47488e511aa24c406585ae93a31fc49a949cd85560a3a33ec4b50cf9272e76d8bdb1042207c7a48f049333084c839401b884249848f8801a8067036c976402f806600bc7d789d6926323c446680cb1fe119f633e8eb68d0300cc017904713ad139e93691d881030204589933f15f102060408eeb149909061208b1315f21d7c55e42418d024b6455f406da21201b458c806d0106090456884e7100626646ae44e780da2c321e1c017126101b64e589cd100609040368ad31aba42fc04183c300da272c40189cd04822b4c6ae889f13a22c1c54d88031aba227c4e880b71fae0b4c16e83dd114e04ec03a8a8515fa2abc4be83110df21d1c1ab833701762eb42f184d309de139c1379079232527469ab883124cd273604189cb100601b496649cb961e01b604183c3093e200c44f806d00e201d4411c8711d9901b603688031152227c16c882324cd01b603892b100d9266644f82d92401252e52c8ce714c125265478a7907be2a8a291c523175a129c263885f15751a063ac92dc87870f0c3404931897e4522120d1030b8e24c41208b1f0106189c4a589990ff2229c09d8b070b4a171c15f8a11136e27ac5788a9b150a2abc188835707be1c4c693833700163d1c10880cb1e26252433e88f111d632c448a88e513933a2c14a4999810609044cc8b0e93671be4897499990064b324a5c2410d03059458743318baa0cc4397400b8d02002a498c2410b8e020c9688b0f16520b74038807526ae31744e5424181061acc120894b12624dca285c6810df216942e780cb0e5e142c59e494b81062aa420888748483217c12085c70786440c2d28b1f057e020c4418627164e2f6c767849f100604ec4a2894b141a2c0c54b8a8106ae0c44693838b05da17424a5c62711060afc2e38b1f04820f0c8818083093e200c09d886112950e2e33e83df184a000c1c548f797b616942e38a9114de23dc37c8deb16e63e3c189900d1e26142e246850a928b16947678bdb15d228145478ae726d61be42e89047174e25124a5cbdb14c6297c4a589f70cfa1a042158b2b21ea16947678bdb0b8e01a459c89b314c2266452949b391ee2dca4a5c5a51d9e171c4a585d121d627324ccc3df13910f0e20d816513320b6c1e18a649333106c35ac08311511ace3fc8b8a8d5f45b461245b1a1ba47e2176c4b3096a16c45c485d28483171c58f82bf00e201d404188830e3a2ca49488807185a407c16e82d90b4a1acc8bb8241154a2a8c50089d113322ab455587591bd61abc25384d10ba21a0433e8069167225dc3f38aa926ae1e748a5877b0f4a051c51e882105da2d5a357d0af155109062e3880701062ca416e807125221acc16c889f185a2c7c35786b504822a6458989b313b62c324d9c67d0d020afc4f38a0f167201d42e3880705ba45dc57d841f15060f74038806d254e4094526835313ce26cc4e4c5a51bd628e2120c67d0d02) (q (ReplayFast.packedGroup 6 0x1d344f58a110d3e1cb439581f10406129c10591e50b5e293c4c28a6b06ce423a104c6f924ed07c600d8dd30fa610840b985a50d8a220c3138ba70e5a1a5c1018fd5196904ee401813a828335b420f86b4822b006c45788b500da045458a801b115e2a1400d88b9115e2abc00d88b9115e0274313814102ca02ec0e1c357193e2a6a0b2c01b0d3e2fe45d686150dce415c26941418d8a220c096ca85160e2b4c31c8aaf142226dc4f58a9b0e9a16941ef835706223d1c80a83370426084406680cb1e263adc34b8e6320b645b409685350a6e4a1a08ac01b116a22bc58a806d003622bc04e811500361a7c7068d6d07ba22bc45c8a85155e2a6c56083570622405464b8203017642bc5fc86170dce28cc32280bd023e3c6414a92670f4a05044268c8524ed05062538607153627ac4db8a11155e0e3c53583ad10c62bf464284911e490456036801b117222bc04e869f1ada3f5c1ee86c50ff62a145698639155e28444f58a9b06ae16941888713202a325c7a38203019a42bc39c84a709a217443bd8a4f0242398c2aa8f08813b05944ba90ba80df416c226881e80db01b458781c300de006c34f809d022a3cc4938409d8386006c7a5806f0d3e4afc0a0809c8387006c34f88a30317197c6fc414180361a7c95f88a30cbe01bc8b3934309cd048617882091d4a10da075c01b0d3e3d2c17088a281074a745fa406f80de2c3a03ec807113d01be00d869f1e961acc403811480db006c4578b0e806b1fe41cc402f88fe134200dd10900362c6400d91ae80573e947e5401b803601b4041803500fa01bc6368d5d01d607fc207802f024202dc0a0802b175a41448eb80df068a143c2b185191d02142c0c581df05220aa43e1884483171c640f893148057020c6368d5d081e00bc09080b700e601b4261856b0992159487786410c92356459f802b026a1f04422871b037e0974126834a828301bc041801b006a31b46ae80eb081e01f40ff802f024202dc039806d21b2062c5d6905123ae037c1a0850f0ac6142c27f80490282191459f914f0ce21f3c0b681c28283012492f8ffd02823c540e1c84504be0c94535418b98da357420781ff005e048403984c30ad6142c87786410c92356400a8b3f229e497c09a8865038642841b483250226093c7ca412180e6133c67c850f20a103ae0418035003601bc636807d01d62f645a59335026a0be2075c0eb0106006c01a806f18da227c09088b700fa062c28e8b4b167e38ac3cd406f80fa00d4041806f047620047ac8d10847703ac037c07d006a006c0c588010a3a2f647d49147172a04dc09f839d00de36745aa418b961e01f642f807c824331b40f68d5c80fb00d400d8083171a127c28e85c520a2218425384c314be252c5334035803601b404182bd024200d44ba818b016e01f421080e7114603dc60e8bad0bc6219411d850b09c20d241a7836b08ae08c40cd81d902621ee438d423b92ea037433e8bad25de3004269407d80fa00d499040e38c16180c513407d8036048401a808321b201b415e8975031608ec209807d09de142c2dc8d5d0fa62c9c870933d094e038c8288bc1263a48dc28b818f169e1912285c6251b8d13be4ba80dd0cfa2eb497784d3167e38ac8da43798fa61fac593933c847700d400d808300da0af409089751536006c041806d057a048401a80f7032a178c4ba8fd703162eb4269867d143e06443228a330c92145c338816d07ba13bc05b8af104762abc4be8379071707bc53543798db606ac1018fff086d08ee7eb9115246d062e090808300da006c15e803512ea35b43fd86b507ba104c0ca818b03224bd44928bad0bc619243228625094e145c325867102da0de488a91dd0716218c560903f04762a6a1c5c21f1ef508ee459804d02260d441c58a71147a2a9411d8bf087171b6c57e8a4f0477124c11d8e5886f30e2c1bc82031ef500d642f8083003601b415e8121006a142c0ca8bad094e20d459386af0fa6148a357c01b010601b415e86dd006b217c00d8d5d0fa6020c090850b106a01b415e8b27006a039c5d684a710c20d3c101873114c51a0658190e715e900d60908083003621d40368035057a1a045e080bb01ba218450f90f514aa294c64b8a568d03142c0908083106a2c9c00d8d5d0fa6129c291c8610a4519f606e8f428a47298c668872a8a17020c036801b02420af46b686af0dc10486041801b00da0af42858121161d142e0ca8191265a2eb2090c06d003635740418fb7101a0484291806d003635740418fb7101a228c15e84cd1782063c74a42bd801e2bda01ad37f0f7a0a0c1e2904d16aa00d46b192368243006c0368083118a2bdc09e8f0d003243ca01ac41d24da004c91b401b8036440a017c51d10024cd4324813513e1006e0419379006a006c4008fa90a3a2cd43d190fb002a4cd200dc01b2642006c01a937900da020c01786b50242103c03e88a90fa62b4c58380b70b4a2c7c59390bb15fa4cf46749073094e080c2d78c7718ea480a090c08300da4de4017801b006a03dc7eb926108420af207bc8a91efa228a017c01b006a220c31380f7005e262c00d8ad301ee006c04193790c4e220c01a802f00fa10ac58f803500362c9c58385a515e22a6c33e8bdb0d02020c3138a11162a2a1457e800b1bd60b0447f88dd167225642859047096635ac1888d670242) (ReplayFast.packedGroup 6 0x9cc7df81d9007207dc25e921500c1040e07780470ef61314281858d00c203560fb83031f7d02de884886100d6011c1bb81190146318c14a409b90c201ac02383770232028c631809b1ba215c42b3877b0f12002427e848304762c6204dc06b1b8206c40238377023202bc631807900224d84023806b1b8206c4631809a802307bc10d80108137179403cc6bd00361b0a035c86101362c3c05b80dd01b201ac06a87890012040c077814301be0ddc023810704ba0bf416e826b00f207bc030803709321454998425da1c610a426183b7074a0a0c1458061006e12646df41078822430c87140ef86ee02cc0db8da8813702dc06e80d902060ddc023809b01de12fc27e921302060ddc0838da9036e093a083c377016603fc08340ef806e07bc10d90e3098613f42b390c0813702dc06e80df01b201ac06a878900121e1c0818377008e026c07f81b701de438c1278499006e07bc10d40ef80ea03bc00c8499046a01e403040ef806e2cb41db90c321822c7488886732581026e05b80d50f0648ec241878900d60374004810306ee011c6d480a30166041c24c809b03de086c8718b1901de08ee57886030b82082e2d38ae281df1a8c07740b780d603543c4800906ee02dc06d825d014602cc07f8861057a0be411d848316322b4c2f8820a85f3163c2ca90e30816041a11dc047020603544308789017613f4253823a857b0974051806b01aa1e24004829484bb01ac06a87890012040c05d837704ba36a205bc06b01aa1e24004810301760ddc02380b7208a09760de8861163e0d02004c01b001102de06a8789244601ac08180bb06ee011c0398071032a06c40cb8da9014602cc083805f04ba129c27484d508fe0af405b8669047502de05b84f717ba19aa05bcb1f0c9602dc0e185be857b065c37782bc84bb065408380a30f12097404d849909fa16542a18539057b4b8c4308295963e0a4212ec195020e065c3c487830f0e006443080ef163e097427e90dd0a864b8c148caf103860a542df425d8032120c1eb85a125c62c7c105c5c10387169c2d28ac481df165427e85a10ddd03560358103008e035403980dd10c603bc00c90b881df040c1bb80d5036236a403580db008e035e191910a81ab01ac08180bb06ee011c06a8da904ba06f407790e30986374425e85730416005406b8861046a09cc22c8443114a0af2077c10304ba01ac1bb804705fa3efc13981ef0442070c06c84bf0bba48da06ac06b02060ddc02380af016603fc130809b01aa140425e84bf21c603bc17e922e84c300640f7886318a6004410584c3216d035604d8499230e0184181829080d7040c1bb80470ef613bc03590e3098a097428180af0ad2303c60380ee80d71dec1bb8047222e040c06a8195036201ac6d484c10166140c2808541020f461c4c4806082070ddc02382610ef6445c081807308ae13b48c34103808e0ddc130877b09de0be408181070c32186c30e90e3098a0e748c384f9089a0c9227cd1870ef613bc87184c510c631ec077801710c2128c23284ff0b22230a1cec2610ef6011c1ce83d489df088c17e827289db035403584c12429115e08182610ef60ddc0239117020e0c9412f90e301aa0654035845b09821136126873c87ab13141e6c58d09fd0e7613088630ef60ddc02391170c32186c24c8547006e027c43083d70bd602ec323834085f31864081861b0bd602ec1bb801b05f20e7419242f984c21dec1bb8047222e0f541e6844d05fa093417c444d8ef609cc111844d0826065c38a444da332317a1eac2610ef60ddc0239117020e097c17c824d08ca116c44c841318bd0be68ad90e301aa408c035426185f20ddc30e861b02061864083804707aa113445883250036115c22d826109cf2c645698af115c6138632681158cea045222bc01b089a22c4335832503ee2cb444d88990822104c207844521c6488c148817109f213b403085770a222c3a226c32503ee2cb400d846508be0bf42048413081e438c91188610cd605c4030858d161e27b4400851121d215da1eac2f90036186430d85eb01760e761e6834195a62bc47da8ae285f3186430d80bb10c20af68558af0852b1934571429184be09cc22d83450469097e03a807105fa09cc601845a84bb0ddc0238da90a0614040db8541049f461c9048060838708d403a8071038508ee58c904715a5082e01b80ef041307bc10e827083e30f5c2a49105161d070e26a801701dd062e4308b1c82cb03540d88d728283352c11290b4825b0b9c1f081d6822b17c469892110d9e120c77d40eb8ad215d437a40838b4e2b92036c5e301ba0af200dd10900da020c075801b10023d2c58c40eb810603ac00d869f00da227c45188031d12050458c40eb8106006c4578b18810701b400d869f022a432c041409d8f6626fc421408380361a7c036811501d6020c1ea8b14810701b408a801b0d3e020c0758aaf1316228a041c0eb013a10ac00d869f197a1b1444186271d222a1409681c317ea020c05d8f1917f22eb4324861520d1027604e80eb80361a7c43080eb114627e40a0c18b003504560368115003622bc5358863003622bc34f8dab100222d444e4115803622bc45a8b1500da04540f8801b0d3e04ec0a0816501ce0af20f8c06d022a006c34f88af027605045838ad30c7242ec104801b1ba61f4c21088af0b4a))) (q (ReplayFast.packedGroup 6 0x23fe11287751ded23e63fa87f30a4523de76f85e8918b08346974899917e2eec22f48798fe622dc65e90890ada4c2c8c18b9290ef13144f448758eea08ba41ac8b920390dee9a2837a901b0aa418547cf96062a0490e8a4a8f87006402f854922091f062ff8cd68f132a341888a748f0b0da4705478393a6172c70145a18c36011c2d0403b897e00ea3bbc8d11ce211a42e0471b883e10849a885228e3339b43d14715808e387406f8cc5031a4352373c88d059a224236ec37717bd1b6e2fb86d08d87148c35490ca8d7f169c34490fe8d7b108429146b583da22842ba88a28d6701d421346af9126224443487d515bd1a7e872872c8d2f1614878461d9ba2489a2fcc1ab0c1e1b5a2e6c6791af5171699385bc8b772f0c06943f386b208345f883f107e60c445d08f170b9916e610683590eaa1cb442a8339066a060437f87311da2338406280cb1e26233475c8ec08b6316b4344814d19b617422d7c3951a8e0a6413c45a18b361e1c28145238a4627e206ccba10e9a16b464184b119ba1a2c06c452390c242ea28cc3090f0e353a285c8690d1230d227cc67313a513de2cd84fc89db142431844e780b60a0c8a544d587d633cc4478893017621343398d7d0e550b5636282d515a5098630a8bf281b3032c5c487310e5e1f6471b4077805201dc135403b8c32011c1ba80dd01b2098401d44bda02a2a6c1888a8488fb17740cb927888af177c9449279032e1792229c0a90b7d113e33c8cc8889b16143ae8e3c8887307c49280dd23710f56711816f0a8e11f43c28060879b19fc33a8a87003629da1ceca7d150e1f546b24341875a291218fcb1d0cf22b8a17cd15d21c50b565198aaf05aa2a1216fc56d00d50b5658e9243200630ca15ecd7710110a562d28ac6852339a400d81c284bf0e941cf81911edd097655889e120d9093630f85c08477166416a4239952e2a4460c8a9284373514836888e83e32a3c5458e25152d059606285f91f6904364d48ca725d1041e3d3906e81df11a425b40d7972e2084833829d047246da06acad90c9a2b9a05bcae30c9a2bc204dce1d06960d2435386a3180501ae0cb8078802323744a985a51966174468780030971003e1bb804700d6086c008877b09de445c06a8061001e0c247358fbf0136384c0d88113015e02dc2608dee8137165c1ea87f30a922112007c04700221dec1bb84ef013602bc0b2800f098a218439b87fd161d026e430821b01aa01840088377008e1dec88b80d7013613044c240d78932261204dc86100220ddc023877b222e261404d804700221dec30d88630b624c9206ac0110ef60352008c8610136187430c821b0c3617ac0358377008e0044051824f1ae6017c0ce81b101ae041c07784e7161e459491640ef8022028c1bb806b013617ac30e861b0c32011c4318d73033a041c07781e1164e2c1c57e8af109ce1be400d870f248616ec36840d780d60ddc00880a31ae6067404d861d0c32186c2f580d7020f0024578810395a62b8c3268c4281af01ac1bb8011014635cc0d8821b049e011c07781ef01ae09cc17e89850932040c00940d780d60ddc00880a31ae606c410d824f008e00e424c80d71806040e25e83cc81af00e404d861d0c3601ac1bb8011014635cc0d880ef049a040c083821b049e011c30c8bc308ba035c46182df0d7e02dc2cb884508fe152c32084e6820f026c30c861b00d6307406b807505be0b7403c88a88207004405180ef049a01ac1bb8d730362026c30c861b076e10f42298bc301ae01d416f8079114a2b4c5788a85153630f458e40ef80d60ddc6b98325089e3efa008c09b0c32186c2f58011094e0a4400d8ad324863ada008c863013607c408680af0436041c00880750c32186c30e85eb00d60ddc02380ef020609cc06b8fbf03b2307418f80b71186326a0f8c21b020e004403a809b0c32186c30e85eb00d60ddc0238863049e03bc081805f0b1a09cc06b8fbf09fe463c0ec81f0843701ac1bb80b3036e35ca083c86300d6011c1bb81b1022601c404d86190c3618742f580ef02063efc06b831f081a33d2081c0ef05ca0c241488b2700362b4c2d28b070b82120c27f8b150af239f441240d786ee011c4eb82728023026c30c861b0c3a17ac1bb8047002202bc0078863049e0bf406b80ef80120a4206bc00f00f209cc82c82d701ae165c422854909fd035e14885b1161e25c43cf40118136187400880d7001242ec035804706ee044c17e825f063e3efa06bc09b0c32186c2f58290816f0ddc0238305016e0182008c04706ee004404d86190c3617ac0868863049e0a4430d861900f218740238009016e16c44c284990c82150c27f40b786ee011c1848597216213fc24c8038813701ac1bb80470232318c0778dc1014602bc0d88861013602dc008810301ae08ec10d91090012041a11dc0d7016e01ac6e081b1008e0ddc3bd886309de004c85b421b8436041e7888501244e1504182806081af01ac0238377023202bc04d8dc1036202dc008810310c2028c0778c630076130423f810701ae086e3c4829481af01ac6e0804706ee046405780b70362004401d84c100263cf406b4107a212002432090df1e21040e2f384bf0eed02de04d806b1896040c04d804701de02dc8848009020e0c0c030858d0a1e26e42824107820601ac02383770232442400480af01de) (q (ReplayFast.packedGroup 6 0x32d2674cae315e219d45694ce5911a391c940415d82ce05742fe4ce1a5162c725e0cbc114a5336e14482e299072bc455781ab146528ae51592cf0ba6320c0628a208d87433c21086c28ea31d446834cd78faa2e3a5fac46517ea117a662cc35160d330e58e8e7d111d313695d8c4c996344245344135826a0032653d1211535326e2f185e90c2a134a64bc57f0a4531de98191c5172931b643187b58f6a29aa631c5a50be22f8a629c1bd0c361bba626c5230ffa317a625c6151899310e42b85c98c0616fa04fc4031eae02141de909908ba117c6d2880d05520184608908f013e00341478fc90f7617241bf4c2d868e0b4453b4adf8b8e1b1433a8adf247d0a364d2828c984b0fec6c98892835b17dc75b8d310db61b3c75d81ad0aa6245c605c94d0971301e4308a669803028c7974bf585a6466a0a8c15102b21b6a04dc0df01352b7e00d8ade96a718cc317814908d62d4a5f9c0bb1f812f7e204845e97b746f4206873d07960d148d34bd183521b5216ac2d515e12f0652b83eb14d90f3653c83cd14e9277694989dc975f133439b407d9146302403e8bad883a148a5d2c6a5113d2df63ee929696e71adc72f4b659002200c2914b55843e2e924f6c2d91d4600bc95546b59fc61fec65e819900f21ad44f6857119452c3679886bd16192d3e3338bba96970c049394adb8b4e2b6a521c5a714852d2668c8add10b12cae7988b0d006a1af2594cfb914b50286050800c961b3f845078fb681c322840cc889e806f038401b4add952a21b456e4b0585e2204c52c876925892bee45184130a452bde0de88c108c92b9601a8a76958b0c0420884628c27152c7118612957b28944504abb88b64c04558d191068d20ee33483cf10752ab6180921894ef319465f8a76955306f430d86f6954f0f841f183ab2349068636881a10d9d2a6645f888094ef1aa42914a4da19a433c68f852294971b845324a4594b6379c33f8a3d803629b251cc19900f128c60df8844944f0f748be40b181620032507c6a9141d28962ba8078943f117c23282d30615283e3558522941b15c40cb8522940b08943ba92b8905720ac41486f7031a1bb2500c7ed0fde148a4ffc7450fae390c40f49fd8df21bf410b46b380e61aca245c8d109162d5a4fdc79d0ade1e824efc7fd1b79275e3ce87a30a7e14824e3c89f1142348c4dfc1990a4526e61b58c108ebb10547bc424585e21d74122499980e601d4212497b83a21d1437c86530caa035c78d91b70e1d035e3a287a901ad25d61ee8d4a90bb0e941cf8191084d1ee660587b90fa3107420d85228f73302c45191750ef31ae4291473594ce286452f8a5714b217e62c285f88e6729644cb8a5a8c270e8492a816300c1182682b8b7d001917f614583a489a329e44e98a8e82d723040b5447d8dfe386a22bc4cd055f177c35185e508fa177a134c61315a228c42fe8abe8313062437740e981c617cc13485eb0bca177c33981970d361a8c35282af0a4603a475187d30ffe2c343058a3519da2892071c0e3248d0abe12d84570ef617cc2f582690bca03942ef819709a20abc04f80150ce6182438c92f90afe41fc8dd879c8e33148c117930a8c13177c2f2819710c218248198b0f23761e6c79c85110a4518260cb86730c1246ec4f6879d0e824abc291460993ba2c7222bc5eb04d2115c2f944d18ee60f2a157c5f30bd609a42f285df032e096c157804907961dbc26885491ac1134600b81970946218427e87c90ace46ec76a43cba51249e2157c01510c20abc43187c8855f17cc2f582690bca177c0cb91bb0e6e1d043bd82231dbe271a146c7fb0e3242ba134c5f3098e096e8e98a310c122afa105d1dd099e148c1db840702720e820fcc53f205225d2087d00f134d00e643081f90f72003c1b889bf014602bc01c810f001a217410f81ef03be0abc3cb828b0f2a1ce43e88e2b1fbe151412d84cf22f209a42f5820b049909a606e81b10bc6046c0cc82691371096e268857113fa17ac997925a821f26fc191810e84af065c822410f8072132c23f84cd137e21840fc87b906e2095c3e987fb0ffe1ccc39a852304e209b40d8810f06061f4471585451d52096c33986ef15ad096e88883ca84af0dc401c84cb12f611fc2668019137e028c43081f90f72003c12d8739135e1e8c4d2854b13ae26e417e82690a460a340d88ea90742070c12b425b8072132c1118523036225ec23f84cd003226fc051886103f21ee40078371135e1e8c4d2854b13ae39b4754845b0742070c12a8257a446046c2f5824c807326fc057800f10c207e43dc904904ae1ff43a0821f1aa600e212bc9bf015e028c007886103f21ee4824837113f61cdc3a087790446087c12b825b0072266429189df135206c420985eb08ca230c30b89fd838609324fdc9bf001e21840fc87b920921e4c3ca80af06461204006821f03bd279e203839e93c31ff44edc7ff0a4526fe43081f90f721e944df42518e6e09443a049bf86e20c940f0800f10ba26fa4ebd0fb05b227262038522937f2c645608afd25ae39221e5c88d163907e602e805b079602cc0fc87d09373116c085826a9333088c12b8cf50a45262e2f485e3098e18924c3c1991a3526163ba830904d925ee8df91b292eb1e4c39b497184fe2c724b5c7e90f6221144b1c5390f3525263d88599108125168b8840708c1) (ReplayFast.packedGroup 6 0x7aa1efc89f1142106c3bc42eb8fa628dc5318a57133e295417588af1eb50bae5348a57146e297c3268cb70ce62e2c4548a2714cd07ae3aa8a53041a286452b89f7131a27142dc8a5b171e1cc46b388550dfe1c9c19a80bd07ba0f9c46891811e0246ac52f40fd80fa298c8848a6914a6295c8f98a37003629b452b8bc10eaa294c1068a19254a214442a8c330e5e0cec33984a7017603142f48a5a80fb01f453540c1824e35b203ec0c1221229a450c8a5714a603f452d871314aa01f45368bc11f7101f60f58a5f115e01f2124ca0f175907ae52d80c5148a32d207ec0c10c4e44245348a1914a6295c8f98a3713ee26344e280fd14ce0bc43b381eb0492297c27a81ab22fa0fa41f383df13460bac254857b02aa194489585be8af7316c6e690751a0d12a62638767053e080c8578a6485d7286452b8a5f0356299c4fb898d160a1cd483a86510eb509264578a4a83d7295c8848a6901fa299c51b87670182286452991f313ee27145368bc11efa21a48b481d70fa61f743ed8a5f112239e433980691246092452c803f1862470c65d81eb04061c0c8ff4249898e09847c4874081fb03048848a691432294c52b91f3146e03f45368f7d03ae182c3e98a5714da21a45e088130b8e1c744fb89c517d6224473c892514b200fc3b591c304920b2c8b54249807e295c4fb898d138a092417385511cf5075e62a8a5681fb22b452540c1a212294c52b91f3146e29740608a531432031453485ff003629b47be87d314ae2f044fb898d138a20248b4833b10a2215442b831504060b2c5f18d3d0baa2ce447884a711a21cec23484a90e8629649a0876f14ce2984178870b1e9a041a060d10914d228dc5298a5723e6297400d8a6d1efa1f4c5e08a1913ee26344e28a5b024e45a463e80fd14be13d48be81d714ce0bac49280c114b103f634d8bf901763c0c19b932921e9030601f81ab03ae03ec07e84330af60b9c05e80c102aa39ba63eca37221229a452b8a5d003629b40938a5b14a647cc7be87d317821c7450c89f7138a17ac5328f9514b200fc3b591c31f32299c6aa81ab03ae03ec2bd82e7018231f26aaca5d14b61f4c00d8a6d14a627dc4e28a5f0d3635543ce931921ea37ec6c98f610ac21a527ccca5714ba006c53689f7131a2714178917d0fb61f747078f4d1b561a5447883a911ca42346fd4f95924a1854533917d14bd3df64418bc1111e220c5e0886910d629945358a5d14aa224c339937f09ce0a0c1e2825e9ef31a942ef926f22a13dae3ec8f6a9eef0b849544f5b9142227c20d8a0e8733227c1cc8a0e879306d422f846307920c2a03ec07d2532283a7acd10910c92eb65d688a29e970b944234d8f87de363a7a1c0470412166c30d8dad0a0a11ec057935502313cc635390269e5f0c445a44f278e5e0b2c39547798d6e1de244ac8c10612166c44a4f25916a348c78cca0f113d20be0da88c1105e16644a24da7880e369a78bc8450b22148a78ac3dd26c63f02788c6a30d4e148a47bcca3175e039447b4f0d8eea089439d4efb807e382247bc73b045a23da775c7f310ed3b7e35886ad0a4520464218db5102126160f789848b3b0dbc84843cb8bca177c06e83ca8a87150c2ce4edb8c36404276ac69320c53b3e205840d0a453b068df87849d7f23048c3845f08ba06ec75cc30700c13ad650788a48fe322dc3f890869823410c1b2840318222d1c754cea9031e0052754d2eb031e005a640c8b919013a9626785de9d3303942f14c2398461f7c7bb4e95a16a0d1a748c77b0011026e30b809a9d131fa477b809d1cd93a063ba8309208221144608e8e9cf31a3c1f788908f7f21f43df46dd837a230436e409b86da026a734c4a72421397e0c088909c8f0894643836b2169390e3708fe3081e1ad271bc56d147136ae1f4819f086d1da63b48d068eb70d7417881ab134641dc62d46018d0a455a256c75b0b0a180433f8f691d6e10bc36a84ad0fba068c47881069b07131c6c1472790aa1c9c19c4b6b837a0db42314add9b562b72070cb2b0fd61ebc5b5926701c2108a712c84f109a37a66898de88c8721ac32144d58faa135270dc00b109e3642037ce6300dd384e2c28c8f104e416c16288f09bf31d6c3d481e71c911f1e8508e5304423b7a3dfc3090b361e1c28c884b0f5e1efc3e38bf718e605ac0dd85750d8e118417085229bdf1a9c06e82609bcf028c05046438c8649aa6dfc7e11b7d37568d982250eea42d269dc3ef1a75371e3ee8dbf87da223a6dec6851f4e1b426d5c01b213d1c561b786190e2936a64578d7d8d86433c6bbca0f114535ae3218a9a9ac324a410b4d1b91722aa21a9caf10b0a2c52090c35302412d4e00f8b52936b17c44da40d780aa035a06cc5fb01b128ae2e38a2a93ff1be44ff469f8df21a7a5bfc32716fd317e3038d1a851b1fec14643f790d60fda613c60d184d1d163fd8c5e85831fa44f841438e8a0b02099c7fb0f350036099800c827304e400640e581ca0032056c0ad001902be057800c827f04fc00640898112003200bc0170285005600a81429abb0d747934d59898618642f34d4d833a1bba6a2c58f098613ea693ce7d0fa635ac45086a51195347e35285de9a3b19347cc4d1b8b4e39e2688c5a70ca614b42de4d0f80ea01c403c813a94ef22e453b43f390da0fca53bd0cf14ed33e63458ced819a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11b447888dd1672251c4a984971ce61be40658eec905b22144e2886315a6219c58f8c631a7a16940518157064a250c4168f3b1f6223c446e88f511fa254c49380ab00063a1c065923d0baa0ce44fe89b1097120b64e2888502ae0c5418880ab153623f46d3839f11e20f74202882d0dcd06b62158863035a11bc42b83110b7e35ac0518da7064a250c1cf83dd080a2244416c88f0a4619cc3e98b35230912264338b1f0c962cfc43181ad08de215c18885bf1ad6028c1928d31128620b48a292bc835b22144e2884f16de16f42df9243149e2b4c4db8afd1d761b447738e1b1746053c0d6446f95e22b4c44289c51e763d9424488f1128e3ec47f985a5188a32a433f846f1e9223ec24b418b92a612e2081c7832416062c078842b10c227144338b1f03862b5c88880b711221b9c1fe8ae315a62bc47798be30b92040c0a48ea69d17385400583f303591e0e43087832416218c58e8ad32222070c57189c5188a34f434488fb15f91e0e30d81bd1f4a3b6c43086c52416323c7458ca70f062c7469e87891ec93a2e0de8fa50c363a2c0078c8f24161b1476d918710c23ebc291858f0dde192c1b988631ffa400e0518fff9e9e2b4a7fec325022e250c91183a49f5f461c0b98da70f07329c54d8885138a189c1b98311163a380c79d83f50f064292745cfa510c2482c6478373037a186c76d91871dba1b146538b1d110a27141b991871dba0afc3138a9b0622380c85283f51eca1e0e05d8beb1ece045c47580690f0602cc48a892d10b201840e9829304f2052e1c6839502963a2a718c3dd111638c422d4fa5a41619cc34e86a10a464de44308b1d13a62a6c1db8fae9dbb10141cf82cf08b517262d3864d0b913b6e2ca865d0ddd323e647835924153a6e5f2845e98c322e40de8edd18c10ad623282b5143d37762948a1e95a306f41b986f115a22aa435185950a46461c8944d158b3648847038f10991f003c4308a4e989f06f476d4b71914e148a592c765191d2bbe63a8ae591f246724f5c4c71d361dbc402873d1f4a49e24e2c9eb13890f2e3bd84c70c320f2a2dcc8b915ca16e2574c8a1113e499c3bc4ae18d46394a56cc36f189d2b4635390bc93d721844f543d996be0a2c1ec49ed88d637724ccc5f114e923ee4428cb50196318c44886e7065e23ea455c999084a0b844f64873826a028234bcd6b10da2b8a274c5f10c0e2aca06ac41d073e0a0c1d0812f00c23fc46d088a30d2e21cc06a44e5909a1cb206ac41d1ac604e40978b4d0f36228c45788ab0fd61f4c0c78d6d003601c4039885f10c22c94568854d0902167c63584a709ca13a4531872b0df22b645648ae701aa0452568c01b090611ec24c919516e2070c2de8ad123d22ba2568c733157f291452f4697883a0e841cf8ff11ac604e40978b4d0f36368445188af11561fac1418061031e006c038807316262b8457788731a2a11ec24c9195157e1a5c5684d158b4e2bbc2a684810b3e31ac2538ad1163e34527f8c28b050604e4097851500c123ce038807313ee217242dc85b235d21263c39040810f021c2b28848879b31bc1e6888c805b1de4903401d910a007401688f29fd319346904fe18b2636dc3764fdf8b26148a7bcc8b91ef133fe67f83369b2b224444988511b293bbe05d8260849322d47928d230fee09223dfc7bf11293a26006806096f70ddc7774a1186ce08948d9877b216922164428a1090871fa43d7879d0f36210c420809d059e158c29c81bf0a462eec030888102c62dec7444fd781ce46ea7e5c74123760d2a768c2c305e5081e76882071826157c25b4f8b9f161b427e4c1b50dd628049324fc386e62bda7dfc6e917853ebe1448405073d3ea628f837f24964a8a7ccc4a7135202827cac30300c13e2637d88589eb722e48628f5a9e031a9445c93091e013df645c87fb1cf53d6e45c8e7b197e20042914f019172433465f85229dbb2b145074ea18df22b2273dc8a1113e10445074e6f916a32fc50090c51e3139563ba904088db11b472a4e07860223040de8af708c6388c8e3452980be016c337447788de18bc75b852908ee156424b8e070971355676e85c29a630c9468ec86303f9340e79c85229a0315f433b86ce8013186427e8505098e002263ec51707fd30c633d8d1c97f31bf46f04b6b81be0d3c1168b6b0a452e0693f92f306912dae30b8f309677340c52045ed9a6217b424186cf1d423ada0f5c1eb0f392c16168845a86bb06ac1ae80fa84bf27dc12f4945836a25120c8c19100292ac65af85fc94971e743d0856f0a41203e69f880e944f0e7c12f885d05ba1ce24fbc39f082e105429140c3818602fc59d49db80ea01c403c92908e371c6c8d9499f815e02823adce7d160d1d5606f8e0b206e0a2c99b8d59238a15b43d1473b9d9e49fc291473581620282343c6870afe1914323856d0a451a1e09e8b808c231dec63c45b9881e0db40de8b6b08be0acc558429d903e209c14e82c511cd15ee343868b11e913d63bd8c0e89534c0c6e78ca1027a276a175c86922f507ae942911f1089075e30886751f6a03cc36d40fd8f522d4203eca5314ae47cc51b910914d201f4531820d0eaa29ac07e8a5d03d629b45e08f7d03ae16dc5328fb9254a297c3d78a5b10aa43d4876872f067644fc68041eb81fa29745358a37221229a403e8a631432294c52b91f305d6) (q (ReplayFast.packedGroup 6 0x129c26384bf098608cc14281b700c2178c07f86d303e60c92142c8670b8e0dcc078886303f6178c06e8523080a117c22d8301118508ce1b986c10bba06c40cc811708be116c0598eb91185051630c837304661adc3bc86b908220a140db806105f6117445b830d020a12fc2ee9233028a1224085850510c6128a244c32503e60282082c6190bca041430e42858ef2104435b8619001e0dcc22f845b116e0bec18680610166045c19285dd09f607f6431908303f908ce30c800f06e6177c33e83c30bc6130c2918863114e1044251830d0a0a041422d82fb1ea622a2041c009020618649058c8f001e219c14281b70362018404182330bbe12242618b70846706dc030800f06e6219c35b877905f6104422e88b7112e0c3411982fb06e606dc30c82670bca0aac15c81f30176041475482e30da613f45a38203166e24c419c40838362002443081030c32003c1b988672222020c4b888c3091219cc360889109860f7413382b108b9122623b8233898e4172041c8610362002408185c72416323c007837301e21dcc3bf83070106117411986c10a4611dc202827b894e07ea119c619098611dc13382b92115020e183877f0ee6323c0818861001244440d886192416003c1b980f11062111c414823308ee19cc360856d04ce0aac3cf8d1901060e7c54a40838622274c041885884cf1224192423390521dfc3b985c7094e130c0fd852304ce09ec11982e2850b2184081861906e6219c14284bf098613c424b811b023a0374059852300c20bec0f9845b08ca19b4208883111850a1600488610206186400785df06e6219c33982850ef2104422f845b056a225c17d91910e824172142d111050a0ad41ee889116390ad622f883f08b50a16433897111863a6a004c861020618644338285230e0fcc0049341056a177a004c37300120a148c381030c3221841f9858909d6125c29985231dba003c2ef8673056a0c0422d83dd05c215842c8c061016634c22b0c01b194e4ba492745338c321ab42ef44eb82061864430801b00120a148c383f30b12171c9058c8f06e603c400c81c710c6128c27d84eb09f21584299458981ba1ac42f345618b2215a444e4533861a148c9af8301106e119227ccca7152a024458844eb9b4e3b7476f85230b2243821f9c01b0206171c9058c8f001e03c425384c710c607ec6d383f283f7329c0fd428580122184433801b020618642e3920b191e003c1b980f100be0a1446182b5143e0edc65385df094e131c2754497815e1b4c08b428580be040c30c837310ce4d042cb8285076e369c76e83f31dbe13ec2a3930c850b040c221801b194e165c43393410036040c30c85c72416323c007837301e20a1408b849709f6129c275c86303f5125e02e86e90a76151c32342858b2e219c9a0801b0c32171c078886303f6129c28181010bc907ee44289c51492273c0e1831118de274c1fa80911eca15840008df283872a4c54888c51475024644289c5062231bc4e983f51c063cec7b285611be601a4048892d0b5d002643088670036040c30c920b001e070c9a08285092e129c263800901fe218c52489cf0bc613e46b540098362040c2618523060212fc26384a710ce4d0414281b700361864905800f06e600248c38061064a45340f981fb1ad61b4c524811909d621143e98c6f139d002608184c7094e219c9a08285036e1864905800f0b2e14cc33985e3020a002429d85471b3114ce00d88631ad629244e989ce892f4d041428619092e165c2818501820a179224bc1b70c320dcc8c3867100c2125c19281f30bca041437486d31aea140224bc619091303fc2f2428583620fcc1428edf08ed0a161db800f06e610142bf839f04f60a241428f831a6204fc085921487e70edc25f84c30a4610142bf839f050a04fa0e1c1b10206006c430837310ce230c15a847709860fcc0e1852288ef18642ef43f38206218400d84c70eb64b2a15ac1031dbe19cc00d886110ce230c90583730386006c4b889d31535070e1db90988207218490581030036003c1b980f10856135c15a81c307e611be45b801b06e60edc5e3840908de369422e81b1060e005c00a80af1a61070e4338b1f003602dc21581c308ee2a6c1db8409073e0b3c22d819d0da22dba167c2cf101911de00d8ce887e72a6c0e1cce9110a271405b8867163e070c5718a4f15a626dc7458af0856b22144e2801b0386003c1b984d7037a186c45c8c6108de0ad434b91870b2a2a6c8928d1b062219cc325885915c6293c56989b70c720fcc3199287025211da15ac01b143e2fd415a845f0a5219b450786f088df0edc5ef41ad8be22b3a081c1030f06482c647800f06e603c44b88861161e219c58f84d7035a0ea48c383b70a2e49ac244846f06222a6a244d26b0c962a6c18883f513a60e3c33991ac835b271444284d7085612244338b1f035a2b4c2d28c450a6621344288b6f24d6490c52790ab0cae196470d8c25019620b405585c11d7624644788ea7128e256c47286d5092e079c07e85889233369c2a78d350a46067476e482d938a221447e890111e2246473f453389ae219c58f842b091206b45698c631a7a31142d28863105a17042998ad706222a6c6d38b35057e1b9c29186731b612cd644289c5062a0c4c47a8b39201a1ddc246927a95af22144e28c631a7a31142d28f3b1f62) (ReplayFast.packedGroup 6 0x251693285930b32251429146058fb60bea226c60509261132553c04111c20b8a382c3fb0e092a664508e370f3529a64268c2e9487450c5074a1f80ea01c403c49f585c6249c10a433190ae0cc24e7cbbb1531272e4a882e2938b066488749b581ca40da4a3c9470a1125ee03a87f7146125ce1ba920892cf2b7c5674947926e0bea1a1c343014125066c9883e9263045c58746bd883e1af248cc2f1146d23ee3b28c2711e2327247acdfb14d9219e374843710ce10e2478c1a30dd10326064830a91db40cc2bf48eb96362bfc90f8b0891d304fc32348e79bae29a2472cd670a52305a46ec5a30ba9236e18682e291b3296c2d68a5c91af3a8456548d589262e6438582a51051234615a81fa8e431c8489b870e919f271447d4885910a37c22bdc9c5110a15ea061c9c5110a030a14ec885053923364e288851ecd23164e288851ed5229e4e288851c2512b644289c5095922764e288851281225e4e2888516a5035e44280d68eef27143bb4341910a0d02433c9c5154d214e4e2888512f5041e4428106891722144e2848a834327140d040d9910a271406c483f910a271481845b1910a27142d84011938a22140084833938a221478d4007910a2714003482d910a26d2414c885236d0bb644282ec901b27146524121910a271409047cf938a272a113c885044d1e0e44288e68eff221470f46e9938a221478246df938a25ca36cc88512cd1b0e4e2888519bd1b064e28f2c8d2b22144e286948d7322144e2916a8cdb27144428ba28c3b27144428dfc8bbb271479445b3910a45822d7c9c5110a40ba2c8c88518b505f644289c502f905364e28885029916364e285b28b1327148064567938a22147f54561910a27147f6407f938a01fa299c9c5110a27d2294c8851e2514064e28e7089f7271471444f9910a38ba278c9c51ce513ae44289c51c9d128e4e288851d25125e44289c51bfd12264e28ea688ef27146e64451938a22146f943f3938a2362191c9c511ad0c864e288d0861b271446a430b938a233217dc9c5110a2ce2171c9c5110a23d215ac885138a23c2155c9c5110a2372142c9c5110a23aa034c9c5110a01a213dc88511b5099e44288ec80af221402b4233910a23a20fec88516ad07ee44288e483eb221470c41f3910a2e220ecc8851679070e50089f0822f1fac86786c31d69042e3c384fa820b1e8c2b689d6820721ac96040838ef63132004c1030c32002404184c71a3e03fe081808310c2482c64780ff076e131c58e880b153503fe08180090c32020c6c18861222237bc07f86730d46148c58e808302060dcc0078009037a131c44687d30e8208a48fe8b0481ff131c23b40838206002443081bd0c32020c34d8edb230e0fcc7fc408386e6040c00480ff10c206f430c800f10ce020c1db811711724444082852910c61e3458e8e2b161e40b4185845b07ba101c44785230fa634cc6a2410580122184081837301fe020c1db8117117244440de86190216165437781051639042e004886102060dcc07f8083076e045c45c9111037a003c4318b1d020a314c2bc810b03861d6c44741c3949238c444587cf15f1042e1db8373161e224489d83dd0b224cac1cf41058ce61a9c3518b0f1122148c14488ce81ff06f430c8d152021020e081800910c218642e3920b191e003c0788105230e020c0858863022e22e407f411790c206f430c800f06e63774568410b8c321b6436f8ad08107482c081800910c21a5c0de8082820b00244308697020606f4905859501072e7458a8a9b160e2d1458e400981060edc0818861001218649058c8f06e6218c19081f31ad60c4408584c70bca177c05d81050a461b0480e92f9100e10442288d6905c5042e5838ae315fa169c4368c1a820b35ac86190c10ce6274c58e40ff84f6177a041c00910c2040c30c85c72416323c007837301e2020c07f8325020a129c26384bf098602bc43181c3021604042f1811703b2368435c81fa83b3148c36088b71589045e524805f10ce287c46186b9022d070e52484a7022e06c406e811a822f017400a85230afe34fc6b58b07062207f45a491790f4614fc766410586e603fc192808300be040c4308619001e219c13385df0bca03740808105092e218c85b811709fa152429d81c3056a47143cd8b0e8387287c3c688c3112e08a43bc41178b1a165c29192a10f19041624c921309f903fe041805f001e34740f081f503b607640e18323010601740048861020618642e3920b191e003c1b980f103e6005407f83a50ef210444198d6b0622045c2ee810523321d02082c8670c3229243c681050c3a116c01e82e50496293a08bc4110c32045c60f85e51492129c58381fd1692200c862845905c507f64298b67148507ce0d880dd022d070e0ed81f5010601740048861020618642e3920b191e003c07885df0cfa43045a184a7002a148c1d281fb094e10440e188a910a6290c56d87d31fa5070e20888a90386200c7974145916e2dcc5b840ff838e00541d286c10ada15d43d184f88107002408186190106051407f81f303fa06c436085011ba107f607f81030c3217940f980ff0206002404181450c32003c1b980dd0d8237442b3810109f60c940fe8373064a002402d82b105563aa422d83a5251d07ce07f8477020503fe08180090106051443086192416323c007837310ce))) (q (ReplayFast.packedGroup 6 0x17f4578887307a6148c3598aaf17b24d549218513996e28ca0e1c01b194e070c1458ab083870434325884f038614745ec864915a619cc71b8caf0141070e00d8ca70a460a245af857e821b006c653851f0f0204dc09e81c32212006c6538781093618ec289851f0c96213c4268b1925ae243c95185bd0906187c0869325160d243e00d8ad3109e490c2e884a721b226a23c0c51315a6147c00d8ca7109e2ef4339878103320e841ea8cc109011e065de80190036329c48792e925461e0403c490f944a4a8c98b8fa905060aec17083a28a27147c00c801b194e144c1ff8bbd0d623b7c144875d1eba1e8c711890f0745144e28f801b194e04dc09e849b0386144a24dc13d026e147c63692631eba018424d85228a27442458a801b0a3e329c58e884d16322bf496b85130a8f26a424185470e1601843d2924a8a27129c2668c19160d0ffe00d8ca71c560f4c8e58647139231f21e9d1090176006c6538b1907a6272428e8bd90a2619221e9d1090036329c05d8b19074e0ffc144853d0c9219cc76f83d29c5738c471580a30c964212715c0a10036329c718878113922ef471583a705123b7a715ce3115a6006c653884f01422ef43c089c907420f547154781977a006c3c0869d1f5631b48a24e37a212400c58c4e318036329c32385170d0e38be8198a6a9c5719cc7cc85d08f032c745879111194e01d4715851d0c921a745788ad323d644248888b0f23961e040b680750a3a19243258ca71c562b4c58c80a113ca120c9434e2b9dbe44d217fc289082a0bfa498c8690c6d19be8848b1914662abc00d8a5d0cde2bc467491aa8cdf22d44984169808e1e1c00d859b0c36283c37a86ed0a0a05a42a3866e966f182c2de85bf015220ca403cb3708c500ae403802a9c53006c52e48f1835223c270fc5dd020d113e326844e939b3d3421b8beb1cf22d0a35ac6e10d69076e0ed89cc9c370a2479c81f92555122e24582fa96a719345514ae3804a47f41d145698aea15a4377490f96ca3dba1edc16f07b5183e48781fa86bb183c1ae485d9df22d4a2b7d02d0f421e7442e856f13ed29765718a5c9a830ea48b784390a4a06a40fd4d2b9cae20fa1a1c1fd2095044606f8e1d0bd213346958e0b069e35040888343027239825fac33b11fa241c05581551efd241e0478bf48677241c15a8ec305960cea709c8571c25386630185bf1886384e2d584509bff2fac1888091000211426fec6fb097535663c286bd01be1adc6ac47678ece092a6fdc2331066240468e4df38986148a393c7270ba903566b183a1073e03546d28b650f3537c62048d6c9b6f0c243ba8db69bdf11dc44286d498133fdc0a54afb9162407c6048afa93bf08944ef8ecf190d30fe61f89de8e6322f41de84090e623eda5b6c3bd116210249248731914228940c98b6c8dff1cb439886ff096d25a614289689bbf4a5c1794c8d859222721e1c3c30da51abe3ea86af19aa22341ee80bb109a32341a647f981160c820a2c8b7028a1de43fc901a828b22dc81081449bbb281c7cb82890ef12f364568bcc9b5f36bc1a44dd78e1a32147c08b3e9ba30b8c18c830c94d3139c334486f830221ba380c7d514d21c02617c0e70bd11c063ea8be1096230bc398870113e9090e155824294974e245254dcd85c206646dcc5750a45367e4608d9f139d36c67018f61017a07626d3cda50f35229646088a526ce3ad26d2c28905063fc429185111bbe3a224b1c54512c5226645f8bbb113211740dd8f949b3322fc44086f303762d324e4c405139120d6184837108b9201645c8835197e39ec402852295c721845714d8386223cea628cc511d8135d67888e529ad30b243984af786122bda6b3c0cb0a5135861f482fa9aa7283c4654d45a0ce0c4c19a4d35a0ce085a26ac74d09a934ce83880089a4707244fa4d2189f21b5a5c6cfb7171a1af268fc0cd066e21be0c28cb489db13b44374d1d8b8249f40554189832e062268dc2890a45100603484009a2b1be46098f2713e93196012879c957b2af46324cdf84260f9c19a4cc9886205dc21c4ca5841a417a647c3631c7d2aee0de8369076e100c22f88c1157531861ab83eb202e30ca36dc8030ef1104e33a86da882310442098523116a1fdc73d4c5b80d224d2629c3771b7131361b285990b263b3c75f4c4586124bfa102d0a5040a0242612c747209e3e045cb4bfd9cf23be415a402fa4ea00ba5fac08b066d08ee02f823a97bf1e7488f8846975b06cc06d811a9747148c2c986a325ed240e092832381560c8c4814b9d91c208ca5cccd2316e61de45d64807a0161de2015c02b173222a2015c805100e00ac2914b999ec61af2046c08d029204aa5c4c2ef1b912dc63268caa96cf04e41d04b57892a194c6544b539cf21b9c17d4b49843a37da5a2caf1016e348218fc31f16292d0e5a181ae8bb32ff415a85d896870a1448d4b3f8b0e015c4af4b3d8116089a18fcaf1016e0c7c664473980361fec39c8737098a13044eb802585ae009259cc4191b9d0d7601f835c966f3ba422f496792ce2bb259ac3f31ac1021e1848775010e1cda58dccfb102a3212582caab06ae2a02264c4c91aa52b7e2db90048b2f1e1c2cb850495b70dbc9aa834a95af3b0c158c90905c5061e0c3818f023509c613882b104e52b466e8806b00f2063408d4ac58f0e3d0a0b0c1610eb9) (q (ReplayFast.packedGroup 6 0x1e14e81910026444434b80070f3a0a243bc8a0f0f3615b403c8515264244249888da0800f06443cd91090026444434b8191053a0f4c52e8b630ef22b4c58c8a0f16422dbc339932115fa02e44db884f0ada3f1c290807900d6258c20e8da107b24844253831d160e0e8c50a85f509662a146e58a3307fe293c02384ff0f0e02dc58a82ff0856001a1ffc3590cd90c768848b1914ba48442538b630e6e42bc1ff8a8517ce0d2418e8dc287ff2974193822f0ef60f6e5a28ac087b3228488843d38026064405c86970773369c3ce43a3a2120d241a7823113720964129884511950dfe1ab83b9155d0a76009829d1152444214ed109002606443cd86970f3a0a24888841d0a46144428d8a4b1f2e2a1458c8409155e0d5c2b583dd01723694428829d15a60cdc5bb80bb038628ca14ec85119fd070e05680a0832331b40098697222206440e18419053a434c17f429d80261a5c6088a6a8387004c0c887a50d2e444454281c3053a0e8c291837f14d62f1c0c988a887732f1c535437f8746004c1bf43a380261a5c8a19110853b1e940c88013150a070c8888075053a1de4454429da2121e940c88b1925ae2bf4426870b22121e940c88b19162a2bf44268b5100ea1e940c88013150a070c88883a3053a22e475a429da21210ac0098a5d15a601d40398a8516324b5c58a80b9136e1a5c8888b6f19d22c840b29211264e28cc25383b9160e37c439b8719046e1dec5608353198e0a721dcd10916324cec0048a6a8747004c03a837f8f4a064454281c322220bfe88488a11aa622a2166d1091fc6354c6b641c3a212004c58c92d7162a2bf434b9111221a214442683dd083610742048523155e153c1ab8b51020a07243858f3f066e02ec1668ad3019a070c034883f1252352410b42cda2121a5c88883df1196312c30f41c3a212214458c884d0e1626dc24686c283231ecc3d88d9d0026297405c86972222064419384191f2e3e4c79288a116de20c40e1815f05fe1d5c337836f069202ec15c415f94d640cc6068a071bba057c1448d3104620da467841c38026444434b8f97064e444c9448a6b231240cc6d04191a2121ecc3d8801316321a5c8888a85032209243f88b6f155e0d5c0e18a4f1ef6404c77f8e33094e4424101801314ba2c648888851066a48441ee8ad323b635b20e1d1090026444457e87a51632213411b87610e16187c3b98738832344240098a8510262bf458c910d10a22c1c0c881c306b20834697921f0abe0b343f289770672060403441c3a212004c58c8d9d10261a5c888910d149e070c55783e707d20dfc697921f0abe1f94155897886ff004c34b911107ba09245b78a5d04060ccc1bf82b9a2122c645698b211f690646884801316322c1c3a38a851b3a051c3d280b9136e1a5c8888851109a4a94527819103862abc1ab810504260844386870b066e3e0405d82b908361074291854f07462b4c06680cb09150e8e0a389b723ce022441942b980261a5c888824905720dfe5cc88a91072336c3bc42b9a2122c645698ce916423aec8848b19136e213c4268ad316422e9c0f941c3916e10241dd8309114a278a082c851020906468848013150a2c6434b911110a2080c8448aaf020b0d5c19a40b980261a5c5ca90930a7e02e471785fc8173004c34b911116722a146e78b9500320a2c4eb8105212631b488485630026444434b84090322058c0ae8b19155e0d5c1ee87a510a2213457e92450172070c41881f9160e1d1c386833503c238820e1d1090a9e004c58c89b7222221445b98cbd19d22c845698b0722b23aec36140b9916a1bca009c01b194e02e409e8013027e0a2c0e187a30f96424c5ad851d13924cdc21341c38172006c6538013027e04f409b82b906fe31b40e1437f81720ae400d8ca7027a280458a810d002604fc09b884d15fa070c3d287930c8247142ba84a9101e07845a841c3a3be3eb40308523192a34fa086d1091631004e00d8b1d2212006c65380b909362bf428f8019027a04dc4268b19057218241bf87a51b3a2c5496b870b090612044f284a70026306414492ab160d02e608691090036329c05c83a30afe0e841d285fd05061a1c95183b90a462f6458f81c2877306640ca8649118e02821d1c01b074602e4653884f14d60efc81983c10a2e0f64474864b07a619240e185bf032e379a1d1c0b90036329c1dc91710a2e2e5447483d307fd02e600d8ca70746145c28e87990f260e9c1d2926713923ddc6e690330a46105c322864b02de37141ed849d0a8e028405c8f731c6d151e00d8ca7260e4424101933310a22c745578f3715090e8e32491090036329c1d1884f0aea31dc474864b254637341d382891dbe2c64590806b170e02821d1c283074a0aec3d0410d8036329c28f8bbd0c8e04341e983a325d10f4e8848b192546180c57843a38aea0a0c92582bb07463ccc17080128573006c65381370c7a0ae409f849b07a627c46a843d38036329c15c813f0c7a04f41e9801305c23d742a58e2322bd0f4e884801b194e0ae409f849b163204f450092d715fa18f409b884d0ae6151a15cc63d0036329c09e8137163a0a2c5ca87a11402152c7118c6d162a01848af8afd05724c1c1018c03194234b458341c3821a006c65381c3027e18f45ca41c3a212006c653810d0c962c640e1805d02de19840b6857f22be) (ReplayFast.packedGroup 6 0xcbe54d85a703350c767ac80df149a006c3c290a1113639b43d190290bd10a768848d9d028e077c07081170856062400d8a5d10262bc414e89b716322bf45838c83146632e41b08c25016e2d1465b86d713e619dc1a1429d82be077c54d91090fd60f744548779057e19cc0c480e103be045c3d28d9d028e10ac00d8a5d07c626dc58c8afd160e320c5198cb90e8e1be41b08cb7172e193c36a8c9103f6260415a4161a21202c4432415f82be2e6441887eb1b3a05845c282d9028e1ec43d281df022e062400d8afd150a0a7415c8b06853b0d5c4db80070036297437c87470e1a45645359033053a22a41ee8d451f020c7418a8832863b216423e8b750b6a0c2c795415f85b203845908d9d028e1e940ef81170312001c00d8a5d063a057c4db8af115fa2b4c6748a85160e45642d683570df21d1c46e8b9710b212cc0e6831506163ed4993832f184a07ea0afc31d05b203840ef87eb003629747cb867306f6077c08b842b01c21e9416c87eb1f2e2ce4687837f19a620dc41887b30f6236740c48afd160e456499d848302be13fc023866e86ff1064506834f069208c41b7866e86f72c846c58ad2863b1fac00d80e113b60c7439b84a705b2077c52e837995e24844569431d8fd61dd44188cd3113e271c45081990ada2e5438c42d9a212077c58c42b99c363124291429d8ef2226c6bc41619f2e37740b08778822f045c0efc7af115a03843f58b8b15d22a6208bcaaf21122abc54d8145003629740ef81170fd63e4c0c4819b800e2c1c54289b315f9045e0a288b701c21fac4e88879231a01e2070c7eb116a038408b88a081c339bc45a824901c1045e124819b0fd622d4737811703da2c1c132c01b197a06645078c0305b242bc955847f13ad066e45a8e6f03361f440708a9b0fd622d4737819b0fa203845d28ad30312045c45a8e6f03361f44070801b14ba16b45428311000e306c57e42358b5a306a0efc5ad15a5066e3f58f6c832343d479a4189831222d43f58191217e3c620c8c189116a2da20c7c2b915e106260c487eb17ad06263f587ad0f36141c339885f0273001c00d8a5d016e3b2a091cb8521260a2429187790a3615ac36985e8822f22d408b4109a2122c6400d8a5d0ce61de45908ddb15a502e657e829d160d02663f89269108900a68848b1e8027006c52e8007016e3bca003cb0f24ee004c88880070ff62c1c34b8b65083a00a43ca9225074e0a74542809903be04e204cc0130d2e44440038b65083a00a43ca839f244a1fac3819245057601843c98109100646540c8402980261a5c888800716ca10740148d6316ce00a40099111000e042434b8b65083a0e7c141879906f100a6009810900521a5c04c823500264444003818f0d2e2d9491287991c5e44240cd80132222001c5b2819704ca042434b841d031203da04cc1090052004c34b82352212063c13280132222001c3f587fb0e061e2c26b810914ba2c1c58c8b150e9a1a5c5b2841d02e61f4c4db884d243e1cac18e80f714d61b14819852501321784569409984260844428884f0172359c25a82ab056a257c2c3881f020e048c0538098863b004c88880070ff62c1c36d8ad309660e8a0c7d1090026444400387eb0ff61c0c3c6869716ca107418e8a8504b2063c1bf431da2120c7458c4109a212004c88880070ff62c1c58c87eb162a1d3438187d3094e4cf2014c01322221a5c0038b65083a00a40848d6316cd042688480290336004c34b9111000e1fec5838b65083a2c64084829d150a0c761ab8aaf046b0edc53541098052004c34b9111000e2d94132810902720e6c0efd1090026444400387fb160e1f4c58c884d1fa6487c52782030716077a084c19b00261a5c888800716ca1074981808902121b6c2f44109a212004c88880070ff62c1c58c87eb162a1d345b281730fa626dc084419ba212004c34b9111000e1fec5838b190fd62c543a68b65083a05cc3e989b7244a063c14583a106fe0224899826502132b4c05cc14311c900a6884870300264444003869716ca107405c87a124960de41cd837f04ca066c0cb802901ee2f1c4324029a212004c58c884d2222001c3fd8b070fa61fac34b8b6501723f4c527880300320c9c11a8703197e40040c4903300520dec136826f02124b520c4d1090026444400387fb160e2c643e9921f042221347e98481221214940099111000e1fec5838b190fd62c543a68b65136e213c426848307aa150424c8189158217ac93e88d48337119c00991110d2e001c5b2841d100646541d1819b02ce0c721d1d10900262b4c88880070ff62c1c58c8b650fa626dc42786730d562c842e8921f096a07cc2e942658026444400387fb160e1a5c5b2841d150a0a7488480132222297454283a9000e1fec5838b190fd62c543a68b6502e620043e989b710da4434427884d032e036c073826514662b4c2ff921f040610fc5d38aaf1f220ad40348401125210cc7078215034a041c833437fa212004c88880070ff62c1c58c87eb162a1d3434b87d306a20dfc54290d121450dfe884837f16310de60099111000e1a5c5b2841d10060e840c7812f232a0c760c88060853b44243e98b1924620d3a0c8c0132222001c3fd8b0703224cec24c84808323442400987032222001c3fd83788173004c88880070d2e2d9420e8799073e14540098e2f0d2d)))) (q (q (ReplayFast.packedGroup 6 0x1dec1384035806a1de208bc117161d036e3208a5c803737641bd835114ae0d8450c83ff1642296c55f83d501b60f6c52c8047003629b417c8a630552299c59785b7186a3354357886b01760d0c52a830f06990be63bd8bc904e248d417c401b87fe006c46c837b14b60f5455f8b2106a243da1edc3ff14b60f541ed43ff9bb20dec52b83611432049c8aa43db94be18341bd83510b8e2afc1ed8a630b8e37641bd835107fe41f42e943ff9bb20dec1a8884f11b2006c536897511210f6e2e38d3901760d348a083dd109e23645f48a3c87ab297c2e38abf1bb20dec101822514c60f5452c8753096229421eacdd906f60894531820314ae0d8450c85c7157e0aa45338b2f07aa29b42db84e518690f562e3801b14ba376452b83611432011c52f8b2106a23ed405d864d1e9e300420940db86f60d8450c80db06a247841a6837b082e23d2158c64914b902563a984b10fc602543ef87e105610aa61bd8dd90f0e4c3c0238a6306a229ac1ea82a9175a166c6d688bb13f215cc2b888411c223bc437687af18e50aa61a8837b1bb229ac53183d507b629b4023878714be1c541548a4514b62b4442f8a6114ca05f475b85ed14ba129c3259057216d0f6e3c3930f008e2c3438a8ad117190f566ec80470f0e186c30c8a5f14b60f54536801b09c229721eaca650c32296c30d8a5f157e17ac1bd8dd90f0e4c3c1a883d510be29840be8a5d196602ec3d78fb30a460f6620b834887ab220c30c861b157e23d21e9d31314b909c6112861104e23e7c6a5439b9ca63c44110839a82d31e1c98788b502d10e8e2f4856518d6134a1cdc0df06de0d2a1c5c74d0e590e060038cc516290dfe3698b5c83871b4c0e1437d868e0d941b580d286f744249994379a212239a040d10901010d7688488ea86874424748432fa212262a18ed1091a4d0906884824084d3442413440e9a21203a212dd10904b5038e88480e281ef442407b41ffa21207fa16cd1091b750b5e8848b22857344242f942a9a21226f214ed1090701095688488c884a744241be41dfa2122a0a0e3d1091625071688488c2831b44244654189a212188a0bdd1090c49057e884878a827344243c84115a2121e3a070d109164d02de241915881633cf420585ba8133062407081df022e0264058817b021a006c05b842b14ba2bc45698b0702be04e43c38047022905ee0869109163e006c52e8a49176e2bc457e8ad319d22c1c0098a4f18623f645d08b5720123a141af84b30ac1059e3e888a882bf4cec1bc4139803629742d68ce90cde28cc6e58a848213142431a40b18fd6057c09c81df01c2042405889d9099104265c287d10a4622a45b18673023e004a058c7eb01c2045c215815f0272059c0848b590036077c33586b711522e14849879d0f360ee41cb8511024601840e280b102e1059e0ef8a6a827303840c481df022e026408482d9102604e400d832f14b904e6215801b14ba02dc00389b715362bc457e8b070df2169c3018cab0b7a2164560848d092a0c6418b87150616320c4ad8f8a82571be469241098fd6042409590d303be0384578910902561fac0ef8117013222a4339813902ce29ac3c285131631059e07081df003602da09cd109085625f2095c10902be499a084d109013206243f58779115204240958523032a04e49a7878e82731fac084815f022e10ac00d81392052017c29c8a3082731fac0af879a8257442404c815f022e10ac0c487eb098615ac2b2878f0f3e2114154897a82131fac3bc88a9021204ac3e8815f022e10ac3f5879b2506059a095c7eb0ef222a408b842b02561fac454809903be038408b81890036204c35e854f0bd202dc09c41678ac625ea09cc3dd0176037c08691fb02ce28cc6b58a4908562edc1d583ad15e22bf45838a4f190627cc1ae83430dad042688487eb0ef222a41ee889f0132057c0ef80e1022e10ac0c4801b14ba20f43c78109038e424c3ce879b050204e435e8511016e01840a3934f01be038c6b5810d02ce26dc57e8a330756169c2de85bf014a20ca0b3c42b142e320c21941398ef222a4095c98708450426884878f0ef222a41ee934f130e02ec29185770a3603940868b07149e3294542409982be1fac00d813921263ce404c8b850ef246c415c8f9710ea42ba04cc1df021a1fac09c815f0266026477090af1e72424c0178775045e3e5c10187430706141c0ef80e1022e001c0c4801b14ba2c844db8af115fa2b4c6748ac1149e16b41af862f0c6e3f440848e170ca205ec742860f02550266884815f02723ce43f590930266045c21581df01c2006c43b8c5d0ee627a43a284c10fa23f1c8148b67115225ac6e18539013228340c6825504a6165c31080af1ae500be01787368273057c09985070fd61e740ef80e10036059c73682d703ba017c8148e330eea08bc0fc8ce9027107e63bc8fa11151059e0ef80e10312317400d8a5d07b62bf20afc1170856038400d87b302be059c35a883103f23bdc7368b9282cf057c0ef81170856062400d8a5d053a0c743379109003629740c480e103be1e940af829d1b3a2c6418e8b21028e001c54d8af115fa2b4c6748b0722b216b43a386f9172e21640f083191f6a3aec50a932714d602ec2b383690166293c6b9816706490c7654d8ad30b5a066a14ec15f0f661ec40ef81890fd60a7400d8a5d063a) (q (ReplayFast.packedGroup 6 0x32c43628a570e3a38a432485a70b9219342de81550d9e07944f58a5b24223a1c75d85530155079671480d500d6295c0608a590ede19340aa8ccb1432064c39c8a64832732c41e58047032505560608a5901aa1b143b78cb100d6006c06b8673148a131c4f5873d14a6080c19c80bb0725030653280d502aa19cc0604155813232c45338e290c9a333a06bca6b01ae215c0358cb114ae035438e8e2914ca1fec42f8a6102aa29642e486030c9a16f4246808f01561b8490784c70ef642bc5bf8025240102ae3268cb10c0617243628a5b157e3b9c0eb9009097202ac482895282ab217c5308fe91c51035e31e80d72236298206bc57d1c5219dc42b885510a201ac6588a570eb2035c5a888271a0e207c0e682ef0ab618bc689821081af38a433b885710a203543d28a650266141c326862e81ab197c0f2885710a2193c52f8a650132299c88d8a61196201ac52b84d914c61d1c668898d1c52035c06a8b5100b21c2c413852d04ce10dc21c8c91070a164432881551885099e29681a30d9a1b2c17d89ed0c5d035606b81e50c9e297c532809914ce446c5308cb100d6295c26c8a630e8e33444c68e290f4e1ea406a81a903fa099c49f81a30352215c42882fb118a3e4441283b30d9a1b2c1c340d594ca1e940f2806b14ae1364535843708720f741c283a901aa295206bc1e50c9e297c532809914ce446c5308cb100d6295c531874719a2263471482ef05d20bc417687a7102e2074478921f182e074419982e313ea248418a81d908d2035a199c64f14be32c4714867b0c061b52176c2f105d20bbc52f8cb116a21c2c0e681e9123a0ad40d1867b0c064c9c36882118ca212a20f2c64f14be446c5308e291fd2197427680bb04221f4c0f242119c5221b452a864f14be446c5308cb100d6295c5318747131a487c60b82030cc219d42fb82ed1a16294a0f2ce2910da2954427864f14be299404c8a672236298465884d914c61d1c4c687d70fb20794339867b0cea18a47cb82e30cc2294c60983330422172430185bd091a11de483830c83cb38a43278a5f14ca0264533911b14c232c40358a5714c626343319211096617dc3ec85c921e230c48048e87102a11dc462832103ca441a331ca650132299c53187d90fae193c52f8cb100d6295c71485c90c0619346188ccb15ad13b6714865d10da213c3278a5f14ca0264533911b14c232c40358a5714c61d1c66888832136198460b8f270fa61f5c2e4864d0cc6180c2de848d092a30c433988c5050a244449b808d09d9198e71484d90cba21b452a88a91f2e0f7419b8a528cc338a432f884f0c9e297c532809914ce446c5308a6300d6295c658898d0e8e1724301864d0b7a123461884b7041e254c4a680a70556041c02c465f8c9e297c532809914ce32c471486031751197688d8cd10cba2162107c4b7129e254c190820f0555193e532911b14d633447148da90c9e295487a90070cbb169c714464f94d622bc53281271486228a26cca6b14ca01ac658837b1b52006a01ac8ad006a2e32257c64d207101ee2c2860d1e12207c41282e900f612bc327867b05c6238426c88f103563b1c99144d98dae41d432886e880f7161441282e9252e3c2430684dd09b23b1c03d8c270dae19ec33b86510039193e2c286d51c2e23c20c9c4e114b501ae0c9806a8c93297c3018cb080d7299c0358a6a8c8f394436e83788c83185c7bc463d94ce064e04c8a6480d7217c035864114aa102445888a3114218f453286db16d901ae458806b024e43d47ab83bd0742228445182db032636e2035c855116232c42078cd911421f4c2ba8a65149a29dc7f1806b14c60d3c322c20307151906714886d024e29944588e291fc63344692463d9eb6299231dc7731d2918e61158e948aab15547a48d110d2918d641085311049189e211852285bb428416e87848c4b06e42b986ee8c471a4c72f8d3880031cbc79389f50002089a03bc61b008e13f477e85950b1e01dc8b789f685ef3b4417b404f80a2013a002c74b000918860038cc28c230d94616433190aa0cc21e6c86b079909362d3824c8773424c1dc4249828a092200ac6270029005e31380168a43189c290460f8c4e1aea304c64714b917d63228a5c8be74acc52e413f827e297209ac13514b917b63328a5c8bc318f452e41318262297209bc13714b904f609e8a5c8ba3198c52e45bb8d6229722dac6a114b916c634e8a5c8b2f1a6c52e45738cc229722b8c65f14b9159632e8a5c8a3b147452e45618d5a2972287c50f14b9147e28f8a5c8a2f145c52e420790d216c206bc6f90e41013e02780d6800b0014103431f8c4e0c7a1e4c07107910b5e16b927a8abf21a442e454b8c4e2d122a3c86917f915062078abc82070e0c081453b9ffe0432292c77315dd05be0b78b828a274b948b145118ed6323a27fc747172d13964f388f2818730ac06144d390d239e2264c36915890d561aa8daa896b22fc41d4023804620ca254c0211051102e205911c84930924398449d8ef61c6a24dc77b1c8d122e1b2935c84130d9c104446795b21f1a21fc8bf0f7d109e29d87c2849f0dc412744238c2a431a200c28b1b49071e58281c683bf26640ef43ff915a2caa1edc09912e10f5698f8cb0869b4b5c08643438c720432187d03f02190be64c98b9a8553011c30d8bad044a011c17c4271808e) (ReplayFast.packedGroup 6 0x8dc1bd842b0c063d046c882e300d223844a88935008211a453185b7111e197419486fe88d31d0c1bc87710ef629845da8a58871b299c0648a6d03260dec426884f10d621a452a83bd079e297c32785b714a6193c53186030e860de40648a6d0c5203c411b837b08560e3461088930d0a0e2c395821305c601a44808951126a197425b800308d2347232ec5851bbe1d3a327c6030e860de44c6862901e208dc3b8877b14c229642498deb190a161426f927d0f522e74020438d94a626341bc80c914da18a4078823706f60d44194838b14c61dc43bd8a6102ee2962195ca5314d60324536828703260dec52d838d10d621a452a83bd079e297c55f8e650017002c1958892879f22fc2b88880871b29ac143862906f20dec1a8864f037a22fc1c683cf06061192327ca5b019229b452f8abf001622321c6ca5314d60324536819306f622fc33489cf110201741de90f514aa0fd4637838d14ca1f4c13b914a8c93318c69e82fa850f0de41bd8351050e191e535863d824e263a143ca53019229b41bd863d14be29ac5dd83bd14aa0fd443588910ce619e42e882871a8d18f61bd81270c8d064e1bc837b0c52064c2b48a6a8c631c2c38886fd054612a22b4c30917ee22f42b446299ca232c22e9c6a31d49159e77180da84af06f445f8b4d1426314c43d8c7105fa3c4412b42bb837a0aec3e44193832632c22a2c1b70bda02b20c9ca6b0326299215dc8bf05761f342a284ec8327159c1bc85d314c20dec1a88b4d0f76284c0db85f714be064c31485ed015a2952314c379019229b45298c6f187a16dc1e58a5a83270324536817d14c61dec0c940ad826e17f40b880ad0a3e18222b3c5d314c21e9452c8567109a32122b3c35106f60de411b8a53131a174c07880c914da29843148a5f14ce296453587a514ca284c0bb860d0b0a0f546c88891114e237c02085668c5329ac1bc837b06a229943dd85f7824e22620f2c1e50a45175e06e86191b810aee18182bb25fd174e3da8a648b57147406d456987a2314a2b1c50f01b50bde19f82e58a3a16c406d419d8dde02d42b185690f3d05de1ee85850c1a1d7c21582c3199e309c0ce815302ee116c1728827104a1ea43d387dd1bdd0b0e34286831112222c41292970586316c17b45838a2e036a2b5c8c117760f441de8bf7169e166494791c7137e367a2b3c49309bd095e08d82570de1156e3ea874d0e56216461a85a90b4a16ac2ae8685041d149e28e879a89db22fc33486f6801739441bc86c5003610ac0788a670bee122452c8a650b4a1f5473187dd09b205cc005808314f9139609b860889b33adc65985a500220b8c065890112a2462c68e44898dc619fc2fb87650b0a331c6138c571ed232cc0ba888516fa122223fc5ad10d217dc80286e71daa280c73189ca884727241d0441f8ae2036a1a4d27f06910f0e2f4834f045a3c421a4d22b06910e6609f85f48567228c1cc87f70d7906fe2cd884710820acc3c381be8767148c47c8ea2870f378436f43858ec63aaa1a3c4cd09010cfe2b2857300c10ce60da88f8866704f42da85f485db164c2d886f285bf22fc1de88810cd20c1c815884b1b6a20bc3758ed70a450ab68c3859925ed0a4623f8eb0850f047c2fa42679c9a17d2132c5ed002d091670e85e30cfa0f0a00bc5d100c1005600b8015015d076e6c78beb05f501c603881db09c9084645e83090bde20420ffc11101be49440ad41f9853a0d1a0f2c13d0741068e45e936e82b716ec2b0852282ab196422941518352068c46840d587520e4205cc4b31d6d00d60458035019202e4430841f233e01c403a87a5161e200c526813b1d9a1a940c68f75214d02e606488610ef2022c01a8e29000e2c3c57e810d162a2c1c05c86f90f521e9c4008f9703fe2a6c2d38ae11466108c3058ac10c3e2164829927d17f20c6425484ab0acd00d604c8035161d02e63bc86bd0a4622a407380b8811703244308b0f0f4a03243fd879d011608b409d841f219e3a8c14391d50ce6287c45784a701572b4c773810c81171e9409987fb0132022c06a8cd308320ee45ee80aa81ab1fec09980991c862184055c18d03fe30743bc82de81171e943fd879d026602647148883100a022c6e98a0f000e0b342918f970ad6146c5c890fb1ff61d040448293055a0cfc0fc8291064a028c05788631ad603a457e853b0b822fe432a802280d7035403580ab14bd035e95d82cc819329940358a5f01aa022c53540c18b5a247449082b50af6174c75d80c881572994045c7fb115e47b41328fe280d7035438e806b14ae32c44c68e290d8a006c06b80c114b202ac53081550e861dcc3bd8a67146e0bc4535821103ca296c59085ad1f6a48442538a650ff642bc1018fd1048a078c04580030df63aec42c870b10da1e9452a83b918ca0c9c20c83a10752350466489a30bad022e90885ad01162f446838f09020e398c605408ba4223ed42be85830972253c19081fd01163a140d4865102a2056a0f2c0d5018229640aa806b19621b1400d877b01ae131c5bf8a5300fa079460f421181aa030452c815500d632c4362801b0ef6035c3398a45098e2dfc529807d0c32179c0f2c0bb01ba0ce48cc8c4682ab299406a80c114b232c471487fb241e1cdc7348a5a819f154c2d684b9129e254c49b890d019e3a142938630815703540608a5900d6))) (q (ReplayFast.packedGroup 6 0x247c81c8c851c92196c37e8f810b0219ae68381e8891f1a647dc917282431abc55940ad89d21f6c36280ad04c60bcc09089a715222adc5648a7b062235ec1ab848f2435098e335835704c519ae53a8a6f10d634ea131c6b1151a1e244358f64824313a43ee87db05e60b8c493826315162acc539886b06221c4c1ab8d291f623d1c09089fc84c7098c1ab8a7514de264415ec86b0cd5098e2498939056a1abc9438c571f721a847a3865b14de389433540ad89d21f4c1318ac914f63ee427385710d16005c33983c7057a02b451442638fa61a6c269817309ce1a2c00b85b1078e04dc13185228d631a4c676469b89d21f743ed87d30d8a0bcc15a86b1133a2acc5398fb906ae139c7a3868b0ce622444268e250d351ac635886b390c2064a358c2b50d5e1a8490246af892624e415a89a10d5a169c62f927d0dd207f408384311bf218c2356c493119a213c81d8e250d5749f432d46a198ae16947a38e5d020e241c34ec4f119091a6e08381fd1f022d4200bcb4d002d1a66273868b0b6a16c42918289082a1f2a34bc33510b236cc4fe8237027106e62cb868a815b06e4056468b8ae2107c28b851f22de01841cc81370bf91a1e0b984d30b2e15c433185f50b56145c09b8523169a4adc030467d9a3e364c12145cf90aa0c4c68988d4891f3d1c2e7848f101919be5f58dc7119a0bec2d38c5f24fa2032336c4f110b119ae2498beb1b8e1d942d28d3b24fa170403482fb056a041c4968e49190a0a5c333c8551d6613c20bac68b02ea32d224bc5a70d1a125c332c65508a5198e2cb841e8cc3161c784465d8b120b8a328c3e11dc901ee37c860d00f61f642c2865d0b92054436b86d50ca207f4281465f92d21a6232ec7a71931104e0d486510825053600184710299193e4698a56869f0d3c112829c8a2b14543cd46478a2e017c304464594b61a2447a436f94ae0d8450c427186de09c231eca6d15be296a314cbc1165118160e684a887130e2449840bf817e081a2fbcb1707ca2a5a2b5c4310866067c2b545d7943a059454642d3a00a223433c8ac684fb28044f8914b0a3609f429142b7978a3ee4563426f82be0adc137421d83de0872135ca2106c22a7a10ec21d211e0d2c135819505a610922e4c6f90fae2eaa2b6c18520c115ae0d286e88a0719ec17d437f87ce3582114c4c70c2a1fd43b9859b175e1cfc114850306fe01221ddc27b12c905762c98bd5172a0a2c0ae83bb0ada3c3c379405d80322f545ca805d0a41043608685c915e1158e2b2833f230e0c1c3d98fc908c9150e135826d0f0e012a293c5170f4107961db81e489db3a043cd433d83b20b8c19e890901a1137628f879a87f70fec6024485880e33d2234c56b0db910f645e843d251e10a44408543238d11660d885d6888f27ec1d743d5856e39021d8c8bf06562d3c554859517750ebe141924b1392178494d4329877a07961948f390ffa27240f2437b917235da0c9c193196101b630b806c80ff1c14446807f111d0de610f8df686533ce4849879b0a3a147c28b89c90a4645c45b342f38fba1812139c7051b2218144464193801629aa033c7fd0a4d00f633980da802f09cc3cd400b87aa0de452980c914da0dec3148193002e0ea41958a5f0652180c01e83cb14b62afc0058cb2807b294c1bd83790c52064c00b83a90656297c30183d514ce032453683290e3a03c411b842b14b21d942c2848900ce1f4c179886b08d200f21c6c4a712950bce1bc8a53019229b41ea8a6706f610ac11b862901e2005c194871d03260ea41958a5f0c061d942c2848900ce1f6c3ee8a6514aa3ce41798285127a0ebc02883b085e70de452980c907aa0dec21582370c5203c4536801706521c740c983a90656297c53386030eca1614244806714ca1f4c3cd81731b22148c1c6927480cf31bc94b8825075e24ec49f893d129a238c499804105e6137c26e806709090f561bc837b002e0ea41a8863c865722fc97f8881060619a2194c01714a60324536819306f6298c1958a670b6e446c5308a6b075210ac6968c19028638b4194804f075e223c449893b10d2157415a83cf0d0a297a195c379002e0ea41a8864706f50a1e3cd928304e7145c030406d9e2201b202fc13d14020ee200bca6b050e299c1bc80c914da18a402f84ed14be005c3e985b706560f2c01ec737094e217c4a54017802e294c535837b06f203245368c6f14aa0ef42768a5f0c520d441958d6504e600f42f680ad14c900f601e806084e70ef42e881270742116c09e82fd0a46056c2b1403d86f6294c1bc80c914da31bc52a83bd06a2049c4c4401794d60a1c00b885f07a9005e1bd835106f218a40c98a53050e29ac2768a5f0c0603245368a6718de29541de801708b2017c195844710be2984139906b14b200f45da444786f60d441bc86290326297c1de8017088e366c5324273808e0f2c1398a6319a2191200bc0c914da2204093845f08ba35940db8303002d13b65298a6b019229b40c9862906f60d440de88bf09da31bc3278a5510d20ef41e744ed86f629ac45f8629037a0de41a887d314ca17dc33389630656185c37b405f94a629ac1bc80c914da0a1c314837b06a20cac2e3838d08d2297c0de88bf0c2e193c3e98a650bee017c4b184ec8c9f223c63783dd14aa0ef422f446994a6299c1bc80c914da1c143a1862901e2) (q (ReplayFast.packedGroup 6 0x864229860b1bfe273453a82f109ea29021d3ca8d07ca098c7d384f51675071e38e87d30c86003426d83a701021d640e384f5152e17dc5408d830d710e9e00683a710c20dbc0c982711bb1165615a895b020e1ab424a85550b2a1c421d3cc070b4a17c426d87dd0fb60ad41798c570c86218452a83e517f20e9c7a381068b2b1c2c37e866a8a6b19cc2d543bb8c6a0eea174c2fb056a07f408384951a0907461f682e91f223d3431a859080ef216c9b9886100ee298205fc5350a6e32a203bc861017e301c24f8a5b0eb2003426b86c50be2169462b90051fea02b40e8884d1c4a16541a8836f14c6064c6ec872b1d1a34b4253841f040649f424180768b2b02b42b8875918ae16942f8800d09ae1b145318e8d083e051c7a3927d169a0f742418d9b00c216542a6c5170a9907467fa85a50be21d64631888f1b8e0fac03482b51252256c21a805324fa161c40f8f090e0e21640c58d2d14c5062e0e88214817f301c1c1849f001a135c3ea87db0fba218405f8ac915ea169405688690d123b9c2698fb9029b0aac0a6818a817f16dc3ee87db0faa0e0c26b80ad09a60bcc49b8a5b09a617c47dc868907d62d5c65a80bf00211a662d885228d0f3c44706466b904e341c17781e88c632aac6718a9688af123446d43a7923e17c47a3880d00aa12547a4866b0e210aa610d8ce304e228720e3caab06a2071c1b082a9145d0b6e26386151c1a2d543bd86a71e22115c2f2873f25d6039416d8f6f074d0f164ad86b485c315c433181b90b2e17d42d5851f078a0a0c09e8523027e0e7c1708ecc801b003442d40ad8ae202b22e4c5810a6e209a247c3571a5109ae37c90f909622c6a006c00d04fd02b6056826a869f3d342c8426b89ce09ac00b85b50b620f1c09b8c96801b00349b940218c0e16947628cb31cba2fe43fc401f8b4a233a006c85f003e0f94603849f004235ac00683eb07ba0d3c12d860714e61e1452c434f87ba0fbc1f6886114b2366c43082410d0e298214ec7ff0ffa0d242918b6b053a039c5e54021803e0f946b5849f180e007c1ee83ef07d600343e987d50fb60bcc4458887069e00849c2434f9b9e29ec57a8121099a133c43080e506922dac1a740218c0e24dc48883ed07de0ad41f283dd0926366c0dc85a7173e1abc72e927d011a041c31b8de31909003612083eb07da0f941f784e9001a00845488a8d132a123c5454021a70a13a40108cf6815b1ffc3fe825f0159008636284930c620084446867304d62edc24786950b922b2a247c4930b4a123a346c75d0a451a1e36284930c6200845e7868a8c6321a42d38b9f0d5e223493e868d0bb70ad4289c6e9020e2082247cf6924fa0ad421ac1070f9d097e2da8522801b13a43e987d50fb6221c44582f3056a244449b8435001a2a4454689951516494c12f400d87ba1a640068ab715661abc00880bf196500362d38dcf18be00343cd85071dc218dc090808d1cb900365a68b610742047c00691a30c6d10d62748a7b14ea29cc4c8925d04bf124c72e927d1d0e041c34e401f90be127c00f843519c6223c4498a91109a21a4339857104d6097c2894435893e301c00f8241086a338c447889310d235ac339857104bf198c2fa85ab0a2e147c2008137027e45bc5a6825f212510d636284e9111e21a40109384883f1f3c37487a907772cfc41240219c4a213c426849320763214829927d0cb61ea401083ba84d715c405684e70d1502b63ff87fd014f148c09e85f4803f301c24f80a719ee171c3ea87d304821b1400f817309a61a1c2cb85710cc617d42d58517016a148c3218fa704d6394c9b686ef083e02b4430836e815b10dc61580ac883f2ae475185db10c2049c92840ad8fb61f54056426b8fa61a1c32189d503061acc1358a8b1c0629ca135c6431f4e171c3ed87d50d8a30ac21b80ad84d6253c4a680ac84d7206c40b8cfb1bfa3212056c8df09a602b421b8f4d1f4e041c427869a815b124c303881b102e0bc426f8c851762010405284f0803f1f743ed828512360ad417985c70faa1f4c12086c5083e10d4056835f06c2086400f826b073628fa10cc6c50d2a123a056c32705c6249c47082b50b8e1b14056899d151621ac46685a717f20864229825b0c160e6c0218cbb147d114e2d386af068220342198655029e16fa21ac28512360ad4362845306be0d8434c8869112219cc00f8ab9022209aa00fc5a70c0e124c62f8e5d24fa007c08381af0dd218c421a44538556257c15a85c70d8a02b44ce8ab90d3221a42d388910ce6044412d8a210d5e15ac35a815908a51ad608386ac8d5f169c24a8e5a8d5b161c3748826883f1acc3ed87dd056a0bcc2e382410d8a4e14056c9390c0e124c35685a7173e317c93e81fd020e3e0472440a7893e301c3ea87d3048202b40538ac91f721a645488d7b0ce60484770841e82432bd474f8741044a04e2053c49f180e090405687d3014e04848b984db8d26123e6bd8d6a8243134c34c40a7815a13a43ee87db0faa1f4c36282f305c624e44708951091e04841af836100821abc24984df09b620542c0810f190a2ec46c486fb09e2029c32d8fb909751abe55c8a3f14b21a868d98bb9032a22aa333c4932072137c93e85810cb50486274812112560ad42748c570b4a3ee47a381070d362a2c4358bf9101a015424a82790b82199c385469b9272) (ReplayFast.packedGroup 6 0x3be46df82fb126e03d40e38a6119a2296c3578859022b3f047dc8093040d03d6157886910c2217c11e8dbf09a63be417189510f5e43b445d80f507ba366c334888122de16640df8a4904762f7c08a87d3140220ac26b90050dfe186c10181f8837f21a46df84d31df20b8c49385a7046e0f741938a6119a221640c5921f0fa6222c84981bf1292145439980e504b10536005812b093e21843d788bb0e3a1fa40a688ff0f3a210c13b87731ad6295c321800b093e21843d7812b1176204c1f28d7b19c62fac33980d509a6090c16282cb0c8a28dc52c8e530a22286206ac5710bea220408f80d4836722048b783c70b323c1c37b86ed03663c4450081bf09d1053e2468023061a187432a857b1de5045608a823a828305042b88bf710fa04dc2bf86990be904ae430885f14da218452b800b04c2053c17a8869093e21840c9881306de097487a835d14f604ac53e435d90d20d7410d921b066a1ca4392871f0b4e168a1b7c86114a60bd4434886103260fac07ac7af1176223c3e992830cd203d20a7c00b093e21843d787e9029a1e7412e827714da190c6b590f50e3a064c4098395043627545f5817f029d0d76269826685eb22ec2b885970cc617d49b4906905c217a430b8f0284cf3cec35c4261893e21841308a6d0016218487a825d0c86224433986450f5e22ec2b8888104ce35aa130c86114da002c24f82af10d20982157c7af117615c43238ccc84c321845e0826084c729cc35f8a7484c3002c24f88611122223c33987d3250618a4345424ba1ea064c10d8beb04962a8433e8a70849743d40c98263029f090c79d8a52829b1fa43d788bb1e724a0c334888122de16644a4877517bd05062b8833281eb22041d4916f086216647a5400b90be002a05fc7d90be22e843a682f1029e050415a891712b602fc02a83ab0d5a10e415281af0496357407a8729208d02fe0fd8031017e1d42018cf49167d00362d388690d1230d47738c631a7622446e3814c8017216c0068031001621840e3c36f07363762005c00d10c2002a0a4c60b092d043e1c181b910d20bac447888d030a3232006d373001a127c01882a3180e185426b86c5021e071c57f826105522c240a4835d182e129c15782e18b2e177a157c203009e305c37c8a9d137621b42d38bf910b229b418c90a1146a2cdc32a885305e23c242a983ba8293071c006849f006209841548b09021e2a7457f8c070546185426b87d3055e21b42d387d90df22a744dd85c70d8a2fe442c8a6d063205240b982e1146a1e1416e842485c30f8c305819f0d5e309421b8433102e0bc41d684a9172d0abe2b885970cc617d479885ab1c3a178c28f936d01ca208c37842a985520bd41704261821e071c54e8aff001a127c01882a30c2a2a1c1888c9f1a5202ec10182af04c22c2437c8c17094e179c89c859684c3098473a82f58ffe3c42157c00d0062043c0e38a9d150e34a41018c9f01762bfc30a87d31cea2c2437c82af10da165c5fd42af81762a7418888590b4e08e62cb85e2838f043c006849f0062301c0e386430c2a0abc671888d0ce60b84677823885c30aa47eb8260855f1f4c154829d90c216da0e3c64304ba275410d8bb30ce6071c5488a7b15ea3bbc64f41c78c862ecc1518beb1b8e171c3628e0d15262edc53e83111eca23341798dff0c16114a0a4c7d70b4e231432f81750642195424686330292170a087c27f093e00c40dc800d0546301c30a84d70d8a043c14e8cf7064e2edc4348dc705d6134c15a895b05c6249c26b86c5074e21842d38a630df2071c696429d853a29ec26a8af4853b21a45db8dc705d6134c15a895b05c6249c1d3888f07d64c1437c8d2d0b4e071e0ba81c710b1043e24f8031037221a40068861021e0aa43e9907b05390aa62638ea30d0d043e4308a61001a127c01882db10c2131c60382a3037221a46e382eb09a60ad44ad82fb12220e0c26b86c5021e1f4c5e0888e821f1d04012879d22961e8c3d281470a0e043c35685a7092a194c6aa42a38c2a1d0c07084c7055d06e60dc87bd05c1074e21b82f50865054e20f87a70f9d053e1d68439029e054c7a74175856a0ba402a83c4806300c413f414190de05d421b407790aa164415180fc808b1dec0a0403190b601dc006803126e6190c7698643008a038431881d3151a2b2c1f28bb283a7135c62b86430d8a338c26d888d111e371c5f085f10b4a2a4c1f582fb00d20ad437c891f1252256c1c588590b2a071e0c580530cc101160228ce31519011632184d70d8a338c26d888d111e17c454b89950d220fb43ac82b511be256c21a80530b0e3c244128a3b008a10b42a882a8806301dc00681c71592391457a85a50be22be43ee87db1522345c55287d30c86135c36284db1af60bcc15a82ab122e254c0e98081103213d453d835706223ec423a85d51e8e2024018843683a701a44948af50be22a944d381d30682383c52384f514f60d5c7a3880c83a72bd42d285f1154a02fc2aa88271a0e1c5c27a8a7b0622123c42c81d3042d071e0e39372843311c41c441c780ee071c8bf8c570c86136c67286890d2208641d3c7d5047908662d28a9716062fe43f086f905f6216449b83190a520c8424684790a5645620e3c7d300ee00340e38acf04320d7c1ab8a4109ea29d210cca8d07ca1f743ed89a10fa6190c36283a705e6))))) (q (q (q (ReplayFast.packedGroup 6 0x75c06740bf8df21d640118d050e1e1ea401884a9017e3c22011c48d00460c2c17783ab19920f12046c5a70b7a12342df8b9f0d5e2164188823b1226255c046810882531d642d38cf900de1f3c3748827025220fc135817482530d5c1f38d9310aa375a07ac3110ca226b41c781291669006e4ad85870cd5002e4308cb110c2002c00d860314bd006e430801b14d9007632681aa8037002c00e801b10c2204c52f80f516a606aa07ac8130b9a03d20d5c6790b4e21a46de85af03f216f431786e71df211ac4a340f58c9a19e42d388691b7a03d2068c90b01a103d60ea85ae8037217c42d937304fe007424f81ab0036086c1f28d6a8037007424f81ab0436204c00580f5047a218400d8d6b10d6034c6bd8f5107ee06a45f58237056a24bc0e98a610d923094125c2b511fa180c17c87470df213ac0fd8de913e626aa11ec01d093e06ac005886114c6086c6b588ff2529086e3d7805f04361744323421b8eba45bc1d083a5082e0a0c29180610a3a17b42724217820a17d42f680608357002c0d5860316dd06ae0d5827e835306a41d6843283b712a43bf84fe838f1be427d86c112de4e0c27f41ab803a204c0058861049606ac12e8a5700362dbc3db90f5131a086c6c78beb042e076c11e885914a616cc19a41ab90c2295c4308bc1001609545b78851109e092c430801b14c6294c24f801d0f5e017c40981c716ea0cdc66f80bb0356224c3e984dd2126028405185bf0c960e64323916f17de0e820d5c6830d0a0a14034890b126a074c0d586c91d8616fa12ac49f003a21845e087af111e22443e9867309ba424c1cc85ed050d092e005886100360074409871d04aa09743db821b13aa092c12c86730b8e2a8c5388a890d0a048212cd0f50036086c52f8d8f0d72364c5294255893e00743d787e90f36145c26e805f1e72424c143916f07422fb42f68398800b00140f19052847b1be4392848f14f5076e5378a91132a0d5c37c83fb11221a0c34281db184a0b8c27c823b10b216cc79b423b90ae3e142c4421794fa2a4c1ab831113a61a141334207874a17b42e8938883f3195c2e241d58c9a19e4434855f09a6074648881b38b4e06ca0e3c5a50cfe2fa435888931dce21447318d931b2a090a0dfc12b05ba056a0d9c5bf011a3bca0a8cd8f10b2176404986d50356089a079c6e70c06169476a8e651d6e21646f582fb113a0c6418b8021044e1ddc2ec80f30da905362d9832c8257428406f820312aa17a2090ce031bfe02ec078832e820b17442c140d587de0fb4174401d90c20074658407da68e139200ec85f26e62184530800b12e20074430801b14be038406a8a670c062edc6fa807d0b8e041434286831bea180c6718bb714c6334490f8c19009e074417482fb0556071c4a9858501de11cc93e40d592e20a7400ec85f0039031e27380170bda0f1c09b85f500ab15fc0ad401da6e633dc063805501ea180c603800b12e21d644308df501aa263400e8105912610bc80483ef07da15f42ed401d8d0a1a0c33987591bea006c301810507da0bec97881111432193c19780bb01f203ec05280a9003a13c47ce80fc820b1a14341867325e2044450c864f065e10dc05d903d0dd1035606a912d14a5035600d8bc10ce6294c67980bb065e17a460f838c818f015407a8c0719ee01f630189710eb2218403e87591bea31643018a45112640241f783ed0bb501f6341857d085d015607a8c07093e002c12a89710fa601f40a688610036041453087dd0fb6180c02a87a90f4e205430082f3131a071a02ac7dd0fb61f4c301900f0242402406383ef056a035402a88fb14b2478c73a8fe5146d0486301868511160bcc09082ef1f7a209a090d00f09f23624249849514b207f48f189191e9904163e9814d10c21c740828ac9247a0b5c6bd84a71522048427384d7001a005c2f683c7026e13949a38880820b31643ee87db0c06291408287a9036504163018c59148a40243ee87db018e0fbc44382b5055603544a98a5b00aa169475b84ad0256280a063c7dd0fb6180c4488e25220e3e04082407d980e031c67b897101ea01f4902410582a230a203ec7dd0fb60fac1ab886100fa1ea43d38817086e26340a8407d86ae0fac3ac87d30e3a35140df807d186639dc082407d8fa619cc52c84c71916177c30c807c818f301c67b8c5912e21f743ed80f50c06031c3d487a7102a180417981c782a23482063c97101ea48143ac900f0fba1f6c30183eb06ae35144308a45186640244268851220e1c2c19b8f810046035406382b4837f0d5c3ee87db0b0a18349068c9d0c020bbc1798069123e24a46e482171e6d06ce3d3881502a21b520a6c743181e0202095c47516f103d60058b3081ab40240fd86571d5d002e42d886114da218452b800b0256127c07a8607029a06cc06a86430c1621843d788bb14c636fc32186c514aa191452c92f107ca071c2cd87d31e9627320d9c00b093e1ebc0d9866910fe0a0c2b741b38f5e43b42f588bb03650536005849f10c204ac45d88ff10861dcc52c40f590c2295c005812b093e053407a864310be218406a84d314c636fc77c854705f635ac1f28645038e24ac5cf85a714c233443578c2510b20d040ea81fb024a0e4206ac6430f5e22ec6b583e51af6338c33987d31d2e035207ac86114ae0abc2d388690706217c43084d3047a) (q (ReplayFast.packedGroup 6 0xfd4604407d90c2299401780c300fa2afc0978a5280fb00bc4c680c3012201f45b780c70ce61a0c0878a5510d606e4533410f96aa0e4c0418f032266040e28f82b0818f030c04887b7018d01f687a84d710d2297c33c80c700fa3802063d2c1111a1f4c6c040c3805e002c1c183bd01d601e606180c7205a029c0ad8da1144a01e42738016814f16ac05340eb81c621a452f864d0cf236f40d581b3111a2444179409190c22994430802f01c6012c12082370326263404880eb21ea043c70081490206192c0ef886b079a3b640ec8f411b7a205415a8ff30dae2b2451181a7020d077e96d8f20820700bc025809101d6043c0ef8d6b10d60f34081888b1d91052652981490faa38b497d41df805e043c025809101d6064c6b581ed14a5052687a819314a604bc91e92db20b621ac76c90a51eca0b8c8338f70825f274c790410f805e012c04880eb21ea038c4c68193021e192c0a48d6b10d607646de812e829300bc048810f0c96012c075817b029219cc0d641d995ce2bb453c8255151d06b62ef85e320d23c0c1584149820607c450e410f805e024402580eb0326043c6b58a5f1ea204be529812190d6171c4e98c6f07ea19cc090410f82f6043c339810314a9043e06d85f520d24ad2075c00b077a030c0638881065203ac220844513920f544fd40eb82be002c1de8d631b363d5c100910b08aa09ba03cc00b077a016c09b84e5042e147403c40c78186002c4388b4d0bde04bc272851d0a45015600583bd013e01545a6902d02b6177c83480da80ab002c1de805b026e015410b40c3801617b42e88b4d00c20a0c223409f8016027c2f685d110f6018403383ae813f002c1948871025e2784063409194be299c2278a5880fb0b4c15b87d51116134403e8a7b14ea16b47c4847e811313c4385407d93a6175a017c07d005e17c456a800b0c1628d43038ac31a6629b203ec85f00fa00bc00588610122026c3058a1880fb01f401785eb0016022424f8861018602d430585a7143206f404f90f519a2216204fc00b117e02b435180eb14d21bc2044c07d01c200bc044809f03be06b42f888d71596335c520407d805e17ac03e849f10c2064c04885c7016a174c0568d6b0c16294c1028a368123218401785f114b5022692c802e80fb00bc2f588610326022404f85c70ba602d403e80ad1ad6182c30385a7021e2fe40488a1b079629ca056c00b117e27246cd8f570cd207ca04fc00b0bd613a415c804707620ddc12b4089805e02242e38861032617ac04f8643015a2a5430586070b4e043c5fc809114fd043e51483cb156d02b600588bf0ae2198c2cb82e10dda14e4148409f8bd6002c1de860b145a002c15d832a811317ac00584e9015a0ae2017c85f10c229b44308a61011200bc24f81d9013e301c5db800b01360c9c05a88610b8e1b142158a6319a216dc50c8c351a5a308c447810f009e06141648d6b05d21a54029814883e704bc68d41d9816a027c4308bb70186299c17581b994c6294c66885b707162ecc61a81850299030e00588bf0ae2198c2cb80c30bea145c28f8ee31e06326a05ac8690372190a044c86114c200bc24f809f00162184044809b13be0aa409c8bdb016a129c50c8a371f9e296205ac8f71fae0f0a044c07d10d2027c60382eb0b4e002c4308193131a171c45f8a53024e1c140ec8f6510b20bec37e84f1016a29541de8d9b1eae358c3348289011204bc788877c83b3002c4308127117e43d41de8d9b1eae19a414488811e221e94706820e816b380c05e8090813f0a8c120407d801615c433185970186145c70680b517763662017c86114da2184530849f005e01f400588bf013e35ac60381f30c86218436281d883e7218412c41d994b63b645f08ed505f603845fc8bb719a218f412e8fb0818715c4172409f80160ef42018085013e3d5c6b1836d06d60a2411892c280fb002c4308a6701862b2457a87d50a164b242b8807c8187002c4308a6701c2064c5db86c50186213c42b925d0b4e09542b8925300fb0ef41e78b4d026e01f2061c86114b6218453380e103262edc5318cd10b6e294c6968ba722da1ac40f981d91f8a32ca056c2bb076100be430802f14d900f65f28c86805f00bc10d886114c2002c193871d0856299c4c682eb10d2169c52d86891f723b548028d8d0dce0bcc44e82e30042254423a84b904323ec2017c86114c2086c4308a670eb2127c0568d6b1db2096400580ad1ad6190c5fc8571047a27844c6871d117e1b1452d812717c63b5464382fb05c6254412e88590df600bc26b84b9208e3b9c0618673143204142b3402f94b6296409c8021005e00f212ec93910aa0c646f48321091a1aac94342598b4a296a10dc861043629b211ec23d0015086e24f8c0710c229844c6825914a6169c52d86b1043509660c9898d0d8a02b487a86431ad6294c12aced91eca0fd44e98c6f1c06233417980cb0b9619b2097c00b077a101c44083a1025e2d3211ec5b5020a17d44e781311699086e4348a5b0d12233a107c8551c761c2a0f6c9d3101619cc77080da8247048c3ce400b80162184064401983da47f400c852083ab19dc28141098d52283c35e919e80f3368403c40cf8b4e21b45fc8d010b7a12342df8b9f0d5e40e461880cf0df21b7c42c831906420bec4628f270a26104c10740cf959619d4908909b21e2) (ReplayFast.packedGroup 6 0x1e403e80b510c2021456a80991599021603e8079010e02b404285ad001622f405a80d3049243d456e913115f62f346db8a3881a701f403c8085162102b603c8e2904fd021e03c80b500fa002c184836b04fe002c45e8b8d081e36142a0408590c20264536407980fa02d40058883037201e4042843f015a021c0c480d30322169c0a08acc8323002c18488bd0eea3bfc16f819110f63f820a0c68904d228aa069c00b077a05041e74087816a01e456680870d1216b403c807d0016021421f80b5110606e405682691e1629fa043c07915ba01f444181b9010a02b4005843f061222f405a88610ae243d40c480870eea3bfc7f085230b6a034a056c00b117a06b2043cd191f61021603e81b910c2021403c800b061222f405a89dd0bde02b456581910fe63bac043419180160ef40d589c91b46148a056c00b00fa02d442d81b900f2218404289dd077a0c24580877516de19fc53f8ee71e46129c5168737090a23e2042c08500f2216c530817d15d5021603c871d1a3202d40dc888300fa218404281910f0e02b4566419180160ef418488bd04222fdc43d84e5026e319c21140ad8e3a2bac33f90c8810b2b7487a8d6b10b2077c566407980fa21840428a630372002c03e8861010a1ebc42d80b500f210fc8e08bb7002e098c0c880ad0346164c3f68e828323169c434819321ea35ac42c90a511ae084c344882c802f002c3d78571079e0a9c11e83d11402005a03cc07d10c2216c40980b5164207c405a886104b201e46b5886b037221840c841df852a30f492e41b9893e01f4005836b061222f40dc8a01081a260c23141b983b21ebc0058309117a211c4248e8f1e3906b60de8469188902d6430885f016904162d38b70816b127c0d680b5037201f40a281df020a07b45798aff1fd22b0a0f6c07d037202d40d6810503be216c40981f2820b077c00583770ad2051418488bd00f207b40ad8105177625fc6298465131e09940d8843d04fa280406f83a324e507ce45981f1803a297a0d6c07d035a29940efc00b06121e1c45e87c517761ebc4249019140231a43638c6a835b01f40a28a6d14ca02d40bd81b900fa077c0f6815b0bc6177c0d680e720d2280478e41ed8f5e002c3f78f5d1d1e2d2a0efc1b910b602d452f8a6102fa298a05ac07d016a002c0de856906ee185c25a8ef5139d05160a2800a816b299403e800b087e06e41848e6f03b20bd405a8a6c83b3002c3d78309117a0dac20581d11402148c2c9927283a306d42068462816b002c3d78cd1016a2804939879b0b32164c2909069139e379437285e4816b02d403980ad21ea34920dcc07d010a29920d5c00b077a272423040d3801606d42b885f51b3e04c45fb40c386d616740258c78810b002c45e87e90f5e395203ec86100ab32c44308029819221840148a6c808b01bc4a088208053217c014403d9d9e0d22014c86114ce2184014402f9d9e2e02014ca6514c200f402a802f001601f404280d3008a00a445980df0186116479e8df2808b011443580f1064e10ac76c8f511e8206ac5228c351596122400841ab837219cc0d541b981be38742f48619094e07420d5cebd07ba4552022c23710d61d641b680f10b3a01145908ed91ea23d0415a88df008206ac5da8ab4835708944358ebd111a0f743e98bd30e8202ec2538cb319ce2aca042c02f00aa00f403e808514a9030e30c8b32810b0c9c005842b0706100c0428f9b01863d5c59088691aca19e4307828908021f4c3ee87db0faa224444e81731f4e06042918c270daa426c5598579159613142bb403d807a2982061c00b080602146cd8f5705121004061403d94ca00bc02a800b007a034c52f8a55077a100c0428d9b1eae0a24200809f018704f409b8523169a01843cd8575020900f60178a5f03561edc01780550016297c3ac8f410356076426b803d176e08dc19381b90d0a295476c82e3124e16dc5318cd10186487a0ecca5f007a074425387b702f606e46af8a4483a3306434041b9807a16dc44641ab80160ef404f8078807b3f9c3db89df148a00f202ac86100a9069e188886b0df20fdc42c8f8f0b520cf202aca6710c20152048ce592072078c280405594a600bc02a9123005e01540c990f516de069c11b86431e821c147b282fb05c62444493809114a9069e33c89d301d50156430805514cd04be301801c821f1614161405590c229944308a6110c2294c0178055025e2cc40d381ab03a206e4426810e837326347a081b883a32d34194800a8357002c1de8544834f0e0c075412f805e01e4434800b00aa0ddc11b83bd070603c421582eb025e264453c839d0cf22f143738177113a29cc0c083cb213629d2097c02f00f20e0c09780eb8c0603aa03cc00b077a01e20a4c15b014d03ae33c80ea825f218403ec02f14bd015602a807d005e218489140eb90d219346c881d104e5027e2d3864d1ebd01564308a6510c2299c5298055005e2afc02a802f00fa297c33c812f00aa00bc52f86790d0630ac04f81b8818f192c2fa405590c2299c529805514323c8c52d4055805e01f452f80c700160ef402a80eb025f213404f810f946e16dc7e98a6281d7094c615913b111a22447a087d307ba03ac73a81b881d735c41688d5b15c5015652f817b00aa192c88c40c7805e0e0c43080ea8187062c2ad409190d638b48528e030622))) (q (ReplayFast.packedGroup 6 0x1abc05b82fb009213dc241870f22b249f415281fc813b081430588130542077c37c8747071e30ac36281f3065a0be464281e10f4a02740ec8e3d0956078c29881dd0b15027604e93788473185479882e10472280426184bf1d9a03920eec2d312b506a610386151e621284170414798560a846b5897103be2dbc1fb8f51071a0bec0a3820f055e06a461284f90495051e150897103be2dbc1fb838d1ea20b8c4a882fb02fa180c37c8c2b0b8e10543e9937906de09b40ec81dd000a1e946ce85011336051c6f581fc84db081c1b282a103be1d1c0df86f90b8e102c184815b06fa0e8c2ef87a502f61c348ac8c850f0e07840778d0904d90df611b81df05421be419384a7085a1cbc68a81f303920be20eec20706ca13744da879b0f3a14740ee8ecf06f90e8e10381bf02b6177c2f4817b01ce1e1c5008f16852f30ac1508d6b12e2077c5b7821105721d1c37c8311079e2f1411082651ea242947018069050a0f0c6d8892d122a0e8c0a582970e1d105690f822104060f741be43f9a41e4de20ffc6070c16010a088c11103fe10540ad40f7831a03da17fd0d305fd0f4e2cb83d287b70fe41ed443387ba084a19acf0126f1036619a80d8885f165c729433385ca0a0c19f42e586660b9429143d58d260fe475e436b86d6435c9bc840f07aa1de48d0407f83fa1e0c03f8824821f0adc1189241030a259c55a810f158e1c042588d68812b2c8416181f1054207cc0698094885b12fc2618ecf1385104620886dc884707c419b8fb8883f3ee40f843d981ce0f6220ec1b51182166c35386150de9088e0f882af1f7107e63398d4c83db088c91440db8b2e0b9406d90690a3e17a4073931b01c905be77f815b18922724291813d056217d40b7853d03d905461c681f105860cac14a82431d6e265c11881f90e460542209c05f0562147421143ff8a46132c7e543fb8666017c172868c87df01d43f6894487b71a3c75e40f7a19a0f7c3e886db01ed0f564dc840b245509566ce8e80800f001c12a408d800e023207ac00701e906ce00381b282a3001c0a840f3800e03ca0a6c0070299053e003814e80ff001c03f43d1800e19221e7c00707f50e1e0038386879b001c34b4021800e0082086c0070cdd002e005810c82d3002c0b441178016045a055c00b01550e0600583808797002c4f74161801605820cdc00b033508d600382348027002c00942ff80160bfa166c00b0599063e005818e878f001c4e643c3800e37fa1dec00718c10eee005854a8763001c382431f80160c7a1d7c00b24890e9e0038bf88747001c236439d80164cea1ccc0071765052e003814a872b002c29d4393800e3cea1c8c00711990e3e0038c22871b001c84e438b800e3b521c4c0071b1d0dde0038dbe86df002c3ad436d800e34ea1aec0071b8d0d4e0038c62869b001c44b431d80160c721a3c00b0c410d0e0058352867b002c64142d580160b5219bc00b19c10cd6003847c865f001c373424d80160932196c00b0c3d0cae005929e8653002c60a430f80164cf207bc00b01ed0c2e005914485f3002c3a442f5801632b216fc00b06990b5e0058e7c85a7001c36f42d180160d0a164c00b14150b0e00592428577002c50a42b9801648e215bc0071d910abe00584e2854f001c35c42a380160c3a14ec0071e810a5600590aa8523001c7d84287801612f213fc00717c509f60038f8e84ef001c7b24273800e3e9a137c00717c109a60038ef284cf001c7254265800e2faa131c0071361098600589ae84b3001c6c84257800e2162129c00717d109260038c328487001c61b423d800e2ffa118c00711190886003888e8437001c3194219800e18ba10bc0070c6d084e0038890838b002c0e2421180162a12107c00b155d081e0058a6a831b002c0c64205801628ca100c00b162907ce0058ac083e3002c56941ed801619c20f5c0070729077e0058afc83b3002c52741b980be0e842bf89c9035b056c28e82b08193002c064410b8bf6419205bc59b112a042c3d280b681af001c42b83191daa14a415582fb1b1a25647f783208107002c3bd8083083a035a0d5c6890f81068e0338d0283270f6c5884191800e16b4344900517c63b5437382428313002c4db877e82d71fa42cd877303d5051645c8d7d26f1007e005800715e22c746c889b72486007c569414180162a6c7f38a84826f23040de8aad1ae9049e00387e126e9034e003862281930264587405f826e367402f40b58b2e18542cd93690dde17d4460936c815b18542cd93690dee13cc788409d91820c241b581d10a8628041108fdf24c9021e3879159054a1812042c0db0a3e0e62035c51f068d01562cb8e0c805323043f487730b36353c4a4809d0602018419f81bb02d60bb412f401786121dd463d4007800e002e430805514ca01ac014801710d2002c3d788bf0876049c0428b4f0cd20c1c7e48460810b002c45f8881139e112422585991c72367a035c06b14d901f64e48523036a117a014c861005101e607180ff116500a6658802900f201f47148a6522461ebc00583bd00be081c0d1407d819229b452f8085164201f4014408594be180c014814514da00a452f807d9026007203cc85f016a218452d808700fa002c0428079015a16b40698b110492201456e90f52261034e0058e6f14d9021e03e808500f20ffc0ec8b10810b) (q (ReplayFast.packedGroup 6 0xa40f9875f065a181c06b8d7b19c6204c073832b1cba028c9bc820712e2083c0f8836d1ad6338c0f982af00461c7403682a703b20b9c72b83b50862078401f83a9040a0da419240e7840e1b143e981f30b8e10bc102804b01ce07643ba83671e1a46cc5dc81ed041206548d840e7807e4d241da839081af25c46bd8b6f05860e24090821126f2081c1c48d7b19c6204c38e88ff054e07641738e57025a10c421b81e1040a0ea43648369212900a64b88017055e008c0148fb903e2012671a9378805325c400b88131ad6008c38e8029038e04949bc4029802e083c4b88d6b0046338c6bd87d3124a0b0a00bc1df102625c46b580230e3a00a40f980490776071c0ef81f30ebe0cb430385a724fa09347f48c5f10261c7400b809b032207c200bc32d03e6077c4098c2b040a012c052801703b23e344ad895d0bba02240fe82a51c4d012640989710e3a01240e3820711820d940b8856326f101260ef81f30c0e1d7c196897116de3d4403d80490242084203dcb6f03be25c461581f10586094c0108353094501260f980b101be039c102804b02f6005c0ec8eab094e0ecc2b085de8053204c4b88d6b004600a406b8049057201ec20f4029839600a49bc41cb83be25c45b78f5100920844090801e809301249bc40b18162056c0db41c782fe08420cfc2071172071a0b8c171033d071e1b2840f214e0f246cb41b7840e0d941a58bc30bd2103473041b5840e23041b98fc3037a0c0418382ed08be148c0ca85b502260b64059935a833f081c1b28c4d05b216d42d8873a82e3081c2cb88c106ca313437981b511f204d41a48ebf0a1e310209ad1bd1f4504c610383650c722f6c5e1834901ca1ff45d7406d8d42081a003c311000d019e03381310b2e01b430b81bd0bea160c3ff8135033904c61038e29038a167c2a69187032e314c0db80b305fa05c40988522832f081c8c38061049e0c0c50480ae826b137409a8061256e0a042f98522826b13740988ecd0269060e3f484ec82ff0c441fa839304ee0a9a01bc20706ca00dc033802e82c31fa43ba8eff19d638cc5d7815b236244cc2f980a10562058412a40198ff638a4263802b0dc2360473a828d031a0094352879d1ada14fc00c41039422081a01bc20706ca019c767848b168249fc1a48fdd0456148c01b8197020505ae2b0829a824b1dcc77b822b15ca38cc260803701b216d42f9816b0bea02840b68d9c81b3081c11283670c7502fe103851906724ab203dce0d04523c42024c2070ee60d9431c8e331dd62b9426080370915008e103817f0542080401181f1009207cc135819e8093081c06c8205004607c42ff80491c5205fc10082a11ad630ac03d86c509ae049405f820e826f12cc29481f50c7d049610285ff1c5216b4150814504220314188872704ad008e0bf8d6b0092008c103820110c6060a011c20701b208140bf82011ad601ec36280491c52135c19a820f0c1604944318e290b4e0a843a68c2b03be066c37c86af074e00d412b915913fe0c640114125824a19541d68fcc81b305fc10082a10e9a35ac0248e29026e07c42d680d903e6337405d9339040e38a40f885ad0542066c194836918710366103813703e205fc024807b054235ac06c820f040230ac3628e2909ae0b4405fc0bf033f218c0ef40bf974216b437c8b57074e0a4418c80bf00a20eb493e8651029d04de0bf80491ad6080409b9339030738a42d382a103be0cb40cd80351a0904de1038049054235ac714813704220c442d3886304ae1be40ef40d9840230ac7148183033e06a40f9821101b207c20d4c1bd0c81067e10381bd06e622e420786111901060e1038009001e16e206cc31101b101ee0bf80491c5201ec6158d6b04022dbc10280e30306083c19e85a70c9a30c40aa8d010dae3444433418384022dbc71485a70c9a002c2de8d0103ae029499c82071c52169c1508c2b03be066c1dd83a7091a429c1908203129e12dc697407ba672060c10782a102fe08043a68b6f1856012471481df019e07cc1a18d0d00f5033e0ef820f05421d345b78d6b1c52169c301864d03360c9c09b80ce83072dbc6b580491c52169c301864d0b7a4ce41038e290b4e0cb40cd8c1d026e02ec7da81f082ff03240244147877607ca09bcd59040d04be5b78787008e169c270819b0e2a07c208dc109116a0aca07dcc4b1805012610388630091036e4b880d7825e2dba05bc207037a0dcc30b811a816b02bc08c4049809230ac1508d6b12e2077c0f886f906560b4404ec257074e1d1c37c8e8d06320e2c6f483f708ae035a029c3dd1d9e14d410940498092171c1508d6b12e2077c14b82110df21b1418882570b4e0fd418889d30726099413b86948093077c15087470df225c46b58c2b028e0fdc1c78049041e0abc164937900a64564246832d013a169c1ed83a71ba2095a04ec42f047202d42b98d9c80a7077c150874726f20e646bd86f9071e0fdc615904f013a169c1ed8547074e095c17d88fd12de0c6419087ab091a014c3578d131f0d02760ef82a10e8e413c3d28c2b0d8a171c21786950472036c102819f02fe060c0f9825b0c9603ec17c9039007e215c0e381cb03d5012610381df054225c4024836f243e088410183dd1681012610383650542077c37c8747071e0fdc6158137040a182c04e8615083a06a425085a707b6) (ReplayFast.packedGroup 6 0x469a045c77523c60c24061402583b20d8c1024001804a0004045409d8df20272045c00700af083c1ab821080030094003806f040e015c1938025000e08dc1508971041e0d8410284c908ce4ce40f981f1073a077c8e0826701a6411c37c800080af0094003805700df083c1af81d880af00944b882af00ae018e161821280af081c0038025041e0d8410282a10e2a0b74850878503e6080c2128753130e129c609933903bd00960038351004a08141b1835b03b208440318057040e218c15081f3061223040e88c4d03be4de44608a0118fe211a031c007004a08141b181d906b60844184835100ae23040e8851914024de202bc2070542001c012820506c6076443181df0df21d1c1ad821112e235ac615842b10262dbc093838d1ea20aac9bc895302fa09b402b4025840e25c46b582a1000e0d44012821105720d640ec886303be018c018832b0335018e078897118562dbc1c682130cfe1a140d340258542001c1a88d6b00c607cc4b880250136011408581f0804b081c193800706a235ac03180f112e22dbc04a87851d820f745e2822126f21f4c012406d840e07cc5b7832705421d4c078897110c602540ef878507ba2f140df4063840e03c41508c2b102603fc99c81df0df2018c6999371189e01140f882d1065619cc32580b904ae3d3c1348319062e240a031c2070542077c37c800f149203fc1938971185610ac5b7817d037e0e3402bc1f1058603cc1294037840e0c041838037067e06d46bf82d8808b081c62688c1037a2ab401b86f30aca0cfc8c383071f8500de2d8825e8063081c30b81bd0dba2bdc01881990852461c2cc8e071de900c610382ad15ed00962b0851d056216ac0b189f0804715846ab4017840e48ac2454009837a044c051824c800f4ce401180070062002400c81f31ad6005c7148025041e0a1c1e585a7002e08440ef8201041e080c1888e2918561c7412b83a726f21bec07a90af075a0eac2538491046611dc72e402583be38a49bc8f7d0775006630381f28013077c018820105be35ac0118007002e08441888e29110630ac38e801903e216b412b9379004a00dc0ec8009041e0f2c64f8e0f05e2033406583ad1c3e0112004c207042238a40048f7d040a05945b740378ff61dec6458db3094e0f746b780aa804b0b4400cc0311ad6008c0038017006e009400c9378804b081c7148023001208142d384c71ad6084418881df1c5230ac12b83a726f21bec7be87fb1cea0a345b78203004a141c8548bf10f3a02f41f883af0a7e13c403081d5052614ca01bc77b07f100c60648006802f077c714888318561c74045803103e61d7c01581f10b5a17ec064820100de00dc00b820f007e076417a8e0f05e21da490683ad075610dc2c0827b00ae246c4bc87e700c60b2c28881ae807f081c71485ad044a46cc5dc8421017646644b640179912005a01bc20703be00c40f9875f011600ac0f885fb1c5216b4064820100de220c38e83dd0ada46cc00b820f006e0bd2018c2070116077c714888318561c7426b849d03b20a8c01581f10b5a0e9c0648201002e083c17a82f11a0e155c01f8431086e3d341d582d1006216b433a92110d9a086c6f68218807f155c1f1803787c220fa00bc2071c5230740cf80bb21362dba003c20710c6005c100800712e235ac615802303be3b6401b821105720c444e98c6f214a380c13b82650fa60a1403482e3122a24a4496803f079a18b42c681cf03d500fe188814b039e09e414c8051220100de4b88d6b002e080400381f30eca3b64011871d064e00fc17583db00d224a4036820f044617346718d7b16de1f4c33980371ca6076410282f11df501b64b88d6b002e080400381f31db200fc17583db05f64de40ef8c2b0046014c0f886890041014e09889df027100fe01180170402001c0f9876512e2077c6b58c2b26f20cb43038029041e0abc6718d7b057a1f4c0f8803703b204e41788737086e129c0bc8ce7021900de1038367044a2ee42ce91d1009608740724029840e181c1b280370f4a0ebc7248bb11b120784051864b064a461c28b80531f7e1822003d33912e235ac01180070052084415c8c6f214a3ee43e982031cea07c2014c007002e08040ef89711ad6008c9bc8029041e088c2e682a916dd00a6103810303b23b6417583db05f600a40f882d11e2a3ee2014c5a718560aa47338b6f0016038c10286790c9a385405281a109e2079c07e4007802e08040ef89711ad630ac0118029042231bc85287d3040639d40f88c3d000d00a600b820103be25c46b58ed905be30ac011871d064e040c0ec8029041e0abc6bd82f11c1e099421b8f4d02f201a417182fb056a24a44708341020e382424a8d0703fe14bc6c44029840e08040ef897126f23b6416f84d70e3a00dc1d7802903e20cac13783d5074e0aac17d8953007e02ec5e1848b07ba1ff428e8213134a0bdc161403f86560b440f88c2b052a411c12e8475052100a610383650206131c02a80b11cce00a47e581c5068a07041168806802f081c43180168053131c2dd8c2e802f204c4b88d6b00461c740ef8017041e0abc01481f30ebe338c6bd87d3065a181c01f8c5f07b6169c81c927d02fe0a9c315821105960b141638fdb086207ac0ec829f10aa0624642403f804635ac4b888130e3a071c0118d6b002e083c4b882af03be)))) (q (q (ReplayFast.packedGroup 6 0x28c19281e105f23924243871d02821ea408383b103fa01fc4a683d10fb6205425d8cfa8023081c00781f303be00440af82a106de006c87c81f08063081c4b88001001e07cc1008c2b046e0dcc1db80f116de0c7c0bb8011018500be45c8b7a8037081c1b983b70c2e165c1e981f7060625cc13a81010bc5004610383b700720792003c20700020dcc1db800708de25c40ef801b009a004401781bd11823f0c76b845f080e2e8c0f880ab006d00be0f983bb26f2008e1038001076e002402f801f239a084200dc207000211bc4b8842b070603fc1938f9b0a4a2aec0f882c30542099c65a8231042606043f0889c8023081c00083b7116613a40de88c1016e3b5c06e8ba2800f081c0008373076e003c57b80070022077c10881f3003e0eec00493788023081c18483b7178e102445b92c68013081c1db81b8800f081c000800f076e0dcc57b842b1fce045c03640018002002400880068003081c4318009000e01bc004800700ae081c000802308ce006c274802f03be08040f981f104d600fc150402f840e008c08d80008037081c01180011c52119c2d381090d8a03c4004800706a2135c24e804702d2186c0708bad185635ac10781df04020b440f882a10df21abc1d38ba7005e45645cb8059091a03041c3801a805f1be412b83191c521abc9bc87a9027637ec291927d0b1e120c0a784fd094e3c9a011c023000201d47144023840e0024000849d0046033c1004023840e000424e80091c5204bc6b540098012001c0128207001200047148007011630742dc80bb01be2dbc84d81f08013001c01180090089008e1038863040e008c0078009000238a46b581df042207cc1888029035207c411a8805054100a62d384af16dd008e103800f000238a420888631166077c0f9810516dd002600080090043081c60e80bb1c5205140c740098002103c8408779002e46849bc4001800e0024037800700120004008c20f06c20812000c0070012015c1038009000200442ce886304e246cc1ee84e918b235ac10781df03e607c44b882bd040100461038863040e35ac0088467004607c2008c00101c235ac0048971041e0f94109867300520ada004c20710c6002400380250012001c04589710062001c1a8802f0a9e004404d871d01e200046158d6b03be080416881f126f23b641ea80530d12008426c405385ee01063fe851d134900c60088009000e35ac01181f10136022a011cc5712e217c42d281df013a0a82008c009000e00940008d6b12e20024003835101e2008c590808b064e00c438e802f0a9e2dbc10082c300f607c47a88ed9002100c64b880bd16dd008e0048007011600040118009027225c4040800706a2382c1ee8213044219cc3e98029237a1cda014c207000225c400383511c160f7411082a102563912011c20718a203fa004c00700520114103802900121b1411b800101e2003c99c8241004613a46b5897104220ae40ef820103e60cac0f8821306a61a243498c6f07620bcc171893911c201043334023840e000400780230052002499c8c2b1ad625c410882b903be0cb410081f30622181c10993790762099401885a707b6317c81c927d056a18ac0fd81eb0532351a018c597040e003c03185650b0500a610380230002218c8d983dd093609044b881df065a07cc9bc8053083e00a2011c023000200c44b84023840e218c00480011ad6038401182050c162edc03381f10b4a0a844b8809d03bd019e19382370816005c039854f0c4e0a844b881df03e60dbc1c082f9068e0fdc34f81851a45008e10380e1001e026c150836f073a0c3a004c20710c600240038045040e00040118241001225c411b80f100f235ac5b782b903e60cb410083431ea2099476c8aa709bd018e1039187094a00e40358067032e05b40b18b2d0385008e1038009000e03fc0224009840e00244b891b3239e0f7410982210fa60b0c8de91f68013001c0048045040e218c00480b900024b9c1938971046e10ac011836f021d008e103804b02be08244b88b6f00c6102c00b815b02f6008c74c40b9840e218c05c40c3868e0a8205cc00112e22dbc05c80bd83e219fc1c040b9800225c45b780e11ad63d4426b8327046e171c20580170a9e0a841fb82ab12a6077c100836f061e1be469680ef1a461c3a031c679070100260008971001200c615082b9068d00261038009064e003c078809512e100260008971000e0d4470583dd06de0882000c0070002002402b4001800200240458006800300c40048001000e0d440318045040e23041848775001e1b7457b91870b32361c74e88f903320b62031c031001225c415c806281631cd410340318012001c018808b83b20d641084031801200c4003804584220d6c1024031800200240038351006201140c94075828e077a022c207001e4ce45b782b9178a05849bc403d840e087c4c24009800e00241a88001140a01ba004c20710c6000400391c9004a000404582070a4a0cb40038351007a07c4022802f0fe601d48e4804d09d231340048ca90c960b64506930b19460d149aa8ebf13ca109c9bc40ab97e60022010c2130042128a01ec207007a1fcc26786a3194606dc09a80e50a1a3afa045c20710c6000404591c9000e35ac012852500f607ca045c9710002001c1a8808b004a081c7058c752142037c1ee82130ce6) (q (ReplayFast.packedGroup 6 0x10c90690391762055c32d402f8036000411b8011005e089405990d707fe2b6a017c00d064e003c1b782a120e613fc0e48214805338a400d800f04020004217811100e6382c1ec8b6f06de300c592816b03e5003699c800f0402001c1078c2b00020e0c0ef802f0066169c4b8802900de076417582f106ba134c15a81070caa3d3481c83dd001a02040f840298002001c007803312e200a40f8868901720e02014c00703be0e6c38a802903e500be007937903be0804003820f185603c47148971017601bc0ec82f106ba00bc0f8832b05a20d4c1b682e3056a2384083927d09261c240218766805f38a400d8001085e04443aa802e817738a44b8800f03be0c9c1008007041e30ac11b80bb03e20cac168835306da0d7417182b5124e041c93e832d0e0e09c412b836f0542062c83940bb9c52006c00780010222382c15083dd068d02e6219807480674de420c803316ca0bfa04dc0a3013502de35280478032011c122909310022d943e88187260502d63d281a326f102ce20b8032815f006c00080731c16037c1ec8e6107ba10642f489710ce6084a055c1e5040d027641a8206813725cc10340959eaa081a048cbc7040d022e057820681031e14103407f8416081a03dc0e9040d00ce019820680f30c141034075a366081a039d0a1040d01b6819820680d72efc103406786ca081a031cb47040d0186192820680b70efc10340538782081a026c3b7040d00fe0f7820680770dc4103403786ce081a00dc369040d00661ba8206801f03240074015867e0062007d339000e03c400a820f03be0a8c0378971003601340f9832d0c0e00e401d833704220994110800f09a6169c1268fb924fa241c19d90fc801f07cc01f82130ce608843e980010c2e00dc2ef85e3099a1b4c0079378806f00049bc803700b60f4a01dc1f30c0e077c003820f01e20c9c02984d3049a028c01d861703e20d4c7dc86891f820fb4743822680a710bc01fc32b007e40e201cc1f30c0e25c4003820f01e22dbc1dd8389005e0cdc108825304ca08845fa8e131cb900be4b88007041e2dbc1c481f30c0e03c40008327005e044419581f105860a5472e827f065e2cf2017c207064e25c407880388037001c0ef801500de07644b882a3041e03c4017801b066e0844132821300a6134c211868908860a841bb86f9194a0a1413e80d080a7001c03781d9042619cc11087d3041e006c10891690b36186c61580f10c4a00dc22182d103e23d1c01f83951952241c2468322807f0004325801926f100de103821103b2001c107800105424de4652800f1b3a017c26e80bb133d006e26b8007041e03c40008383064e006c01b82a105a20cac0f883770df209fc1c582b505c6095c46f804300a600fc7e08093044d014e0f882d118560e54654808f091a07d447781cd048d00fe000864b07f64de2017c00703be00540378971041e30ac078800107062dbc1c4802f066e084412982650442007c5fa8e19088619641de8657054230942c8402f840e2dbc301800703be00544b882a3041e204c000801b0542036c0df802e8077081c1b481190176037c0f885fb1f8100de10383692142382c06f83d901f5006600c82068063017c2bf83330749006602f80188037081c3b98ae5082e00ca00ac00701e208dc00d8c2b041e077c4b880310b4e00dc0f9832d0ebe181c81c927d0b82134c00a8057066e08447dc822104ca241c2e78450802b081c2d38467002a07c434482ba806f081c000803112e2006c1ba8007008e13243c3861b0b363eec2d083050a0a018423d937908460f5c2a49035007602d2018c20712e2001c107801b06ea03c45b78031178a0f7419b83eb1a961e1404a403196de25c400d800700620cdc5e2401b8002077c01b801b26f100de4b88007041e30ac078800107062dbc01b81f3071200fc02b83370422094c110826517ea2ec470c8537209e19642c883bc807f081c01b81f30ebe25c40788327002a00e604a81bf054100de5b78971000e083c00080f10062015c19b821104920964129822104ca19cc5fa93791c32017c063403196de001c3018971041e204c00a8715054200be161821307da054200dc20716b2017c19f80198c120b9428b88ec802b081c1ba8dd4801f081c02f800e8023081c0f78b48801f0a2c2fe90330f62149a003c20710c6081c0008373000e003c00a8c2b03b2077c10089710032169c00881bd157603fc108804d03e60cb43038c5f1cba49f40518df9076204740fe861707a207c2008c0190002001c007801512e208041c18b6f038a03ac00882108033081c0008007001e00540ef81d901020dcc1db801b037a2aec00c80ff26f207cc196802f212e3962017c1f3040237e43628c2b0002192c01786d902ae49f45d8832b0f4a0b9430b85970b060a240ce402f8f4e160411f85c88037081c0008007001e00544b8820103be07646158373076e2dbc0e286030022426407f821126f20a740f9801f04b20ec40a482fb0c96024200ac20706e60edc7148bc708123d544a182cf064a116c05981b1002900661038001001e2aec07f80188023081c1b983b7080611741679364801f081c00083b7001e077c0f980111c52102401780288023081c000800f03e6181c19680070402077c6158241046e0dcc1db842b070625c49bc80310022169c62f824d24fa) (ReplayFast.packedGroup 6 0x30646fa85130cb205542fc84728007001c102800f041e0d844b8860b03be30ac0008813004e1b1400a85a70d5e000c0c882a103e21fa471a81f3065a49f400281d9070a3e34253895d0e823f940fe4005804e000400a85a7001e001c102860b00060a84107881312e206440f88e35065a49f40ef81f32072134c1b08c2b046e00fc47f82a70422173c1c94003800e0814007820f03be182c0138001002a1abc2d3897109a6204c1b08c2b07061be4093838f0a8e01a415582e305f6095c4b7892912a6256401681f100220764002800306360c341f5848d184a1eac8ac40038b4e000c0478093012e14242df824d01f2085c32586150b3607e2008c001002a204c11b8011005100b60008383022900a60038205041e182c35783611856084419b83130476309432a81da802308dc0008327006e435c008818b07b23c446978a010a46129c2c985e90aee146c0724015802a016c0184027902600040038205001e083c1b089710c162dbc19e801d0712017c01382a100520f741d0806d00a6145c1604029844230ec153402792e2001c102800f041e2dbc305833d047a0e2400e836103be30ac00086f9024e054415a82ab05f6171c4978953004e0764002850102aa37ac0fd90771335009e1078237005a0cdc0e9400f801e4de2011c77502dd003e023800112e2001c102801b00460804014802f004e084400783b103560bac15a82fb03e23c4470680398b4e001c102860b03be30ac196824d24fa02940838088804f00040268fe7004d00be00d80ab05ca184c19f8041139100a601180010036011c026897103be0e0c0e28b6f013e02ac1858149005e007c0a04023808e000400d804d12e2001c10287e9004623040188029008600e4108822f035607c403f8740808f10ac1508057008e4de202bc1df05421be44b88c2b00020e0c100838106de0d1c39581850aba34b4093814d1139011e000804d12e2001c1028023118200c402182110356011c0f840299182006c026803b0051011e00088c10086084402680310b4e077c37c82570626001c102860b0d5e09f46158ef9079e003c17d808d0642192c32a848d015a021c25581f280870004026802708060272011c81312e2001c102860b03be2dbc00e8022807f0f7403a83368073057402e4027800e00048e6936500ce009c4a18060806700fc1bc402f8002001c00d80ab014e0ebc3398da1144a350c10989c119f900b601b83d90eba06b4291402980d60c2403e81bb1b3a0fba00dc4050512025200cc09901ed003e34783fd0425001e0078007001b4ce416f4007a6720034108800700ae003c100820f01e2077c00c81d905e200a417a8d070fa6155c01681f1005e220c714803300720b445ab8cf90036079c695403991060f9c1f4883e80670034003800f00ae00640ec80290402083c68382f50fa6155c01681f103be0844615820d172e00e41318c1303c60fa418a8136805f08441078971066e0d741b682431e9a2d0c21b402d800e083c007820105e2077c02b80f10002171c017803307be063430b86a511520f7420d8039005a0a8201cc00f0402266c682852d003500ce108820f12e20cdc1ae8c55078d00be108820f1c5225c419b835d049210dc13986cb0d2900a600c81d9000e003c006805703be0844100820f185600043d293790f4e1ea400d83dd066e0f9c1f4802f05421be41068029171e304c0f887d709661974131402f9e720b32014c6f9063a2e3a00dc007041e003c10082f1185600041c1834f1c1d0066003800f001a077c1088201041e30ac000801b003200a40f880330b5a3c7c150897105a22d5c9bc808303e60cb47f4927d025100a600c801b046e001c007800d00ae077c1088201041e30ac00085a7005200bc15087b926f206343fd86170d4a174c0b3402f8df227fc5cb8d0504ae09f4246831307e60c84491837f1f0207a2014c01b000e169c00c8237001e003402b81df0422080410780f112e20cdc269835d18aa0924175839904420f1c0348b6f0ce60a843e982ef124624a47068dc90799006600d8019000e003c00680010f4a4de4014802f00660a8479c80830ff604cc16882cd049a1e7477080a3072e09440304033803607c42d6800f001a077c108820118561be40a1825706260c541688cf90a520cc2017c00d003600a400093790f4a077c01786f905421fec0918132805f1e940079379001a006c014802f0002169c10081df0f521e9c1088c2b01e209f412b83131bf6195493e85bf065a0d3430c8673008d00be00085eb0c06181c5b780b703e500a6108800700ae003c100820f01e225c419b835d18aa088440b83c6803708dc003800f001a015c0ef82110402083c07880011c5225c419b835d26f20e64110826505421f4c00d802903e20db412182e3050a0b44490892712363d1c69a81af1e6e2e2421b40298002003c003800d00ae0804714897126f20cdc1cc82a104421f4c00d81df1b0207cc01c83d31762016c04d401b8f4a02d426e90930772449c04580a0801b4ce400d8007001e0004006803312e200a40f8868904260f746d740298002001c007803312e2006c1008e0b07ba0e6405782a0801b077c0068327001e0804003820f01e238a44b8802903e20cac168827f26f20d741b682e3050a23844938965005e01bc0ec82f505e2341c16b8f491c12))) (q (ReplayFast.packedGroup 5 0x50400480bf0046007a004c30900061d0c01d8007009609d403c800b09de00f4000804d00121db41478071027e025447c928d16150026003803b0002002c0258e6b007a3f9c026800900be060c2098063074a3674824879701da271424080b080174ce400181df0e8e0a82001d339000500163e982031925000e0018007040a00040028361004a0114107836b004100169bc800f000a000c00087fb0022002c2a787d121a60b32005c003000a080400382050c1638a40ef86af001e0004008820f0026002c362871d002e220c61583830dd200540f880190f522084094883f04220afc20c82cc8033083c1008c2b03f6164415a856b057e0f7416640158ff60004003820518560e0c01586a5170a08449488d6d0a460f7461f80770ad5004e00382051c52005c0008c2b0706019475681f1005608441f483550ad60bbc2c84011812220146f8811f0ce6004a007d379000600141008007040a182c150800f041e38a42d381df0df2095c00b8c2b00160054362801103e22e8413581530fb205d200bc5a70c16199200ac1df0006001410082a11c52169c37c8257001e083c00580110d8a30ac00a89ff0fae00d4187921f042215742ac820d04fa214c10c4015800600141008007040a182c00b85c7001e083c714888303be30ac0008383056a0bec00a803900a2135c0ba401783be01640a1803504210056142865f05d2245432a81b280231be47148007040a182c35785a7000230ac1c1817300ca3ab45b281f10d4a22a47cb83dd042230942b5827d062616440ac8b368017001c10280031c5200045b78019001619340eb81f0801f077c37c80070002024408f8409040a182c0ef937900360dec9bc8e2916de004c32686730cee19d433d91a1011a07c400b8210800b0324001d379000e0814007820f12e2182c0ef8c2b000608041ae80050d8a004426985a705d61abc15a82fb0072135c33283c480230004003820503be182c007820f06c2000c00880050d8a25c4100835d185600540ec82f1004e07c4195835306da0ad44b08029020e341c7a4865b20720f12014c1a51e8a10e2013c05507a604e402d8283008227dc5134015800225c401f80330442084c3e98673010a0cfc02d8283134a17841d240118402083c4b88c2b05420dbc37c8d2d071e0d1c101804f07ba0cdc06a81a501523f5407c400592e2001c102800f041e000c100835d00020d8430581df18562dbc19e8d3707120a7415a82ab12a6001400883dd007e0764702844d075207cc1d0839f1ac604f409f840113c24c9424c826080230d7414e838905f6088421b82ef10363482002c20112e230ac150838106de) (q (ReplayFast.packedGroup 2 0x2400580030546077c3af81f301b2084401f8971041e001c102874300aa01ec0f8832b018a0884002905e801f002400580030546077c3af81f301b2001c02482d480134ce4004800100161fc44b8804d1026001c00182a303be1d7c03d81f3017e00745b74009a672000400587f1009a000c1c182a303be) (ReplayFast.packedGroup 1 0x110300060034064933912e20024005800300020a8c0ef803f0ebe07cc00780051f720b6c0f84005801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438096 : (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) p2438096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  intro h26 h42 h53 h58 h59 h62 h64 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2846,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z896,Z3989,Z896,Z896⟩,Z1560,(R u42 Z2234 42)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3208 u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1037,Z4073,Z1037,Z1037⟩,(R (R Z1687 u105 105) u113 113),Z2389⟩,⟨⟨Z555,Z3415,Z555,Z555⟩,⟨Z1198,(R Z4153 u53 53),Z1198,Z1198⟩,Z1849,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z703 7),Z3868,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1427,Z2023,Z2686⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z2881 u64 64) u184 184),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z929,Z4020,Z929,Z929⟩,Z1579,(R Z2272 u106 106)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z3259 u123 123) u125 125),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1073 6),Z4092,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1743 u106 106),Z2412⟩,⟨⟨Z586,Z3491,Z586,Z586⟩,(R u122 Z1314 122),(R Z1900 u69 69),Z2604⟩,⟨⟨Z746,Z3919,Z746,Z746⟩,(R (R Z1477 u89 89) u125 125),Z2061,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨Z162,Z2906,Z162,Z162⟩,⟨Z965,Z4038,Z965,Z965⟩,Z1620,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z480,Z3310,Z480,Z480⟩,⟨(R u7 Z1116 7),(R Z4111 u62 62),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1775,Z2432⟩,⟨⟨(R Z627 u69 69),Z3610,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1354,(R u70 Z1944 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z787,Z3944,Z787,Z787⟩,Z1513,(R (R (R u42 Z2141 42) u58 58) u170 170),Z2791⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u122 (R u121 Z2979 121) 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,(R Z4056 u26 26),Z990,Z990⟩,Z1637,Z2359⟩,⟨⟨Z512,Z3353,Z512,Z512⟩,⟨(R u71 Z1156 71),Z4137,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1827,Z2470⟩,⟨⟨(R u70 Z667 70),Z3742,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1394,(R u7 Z1978 7),Z2662⟩,⟨⟨Z845,Z3968,Z845,Z845⟩,Z1536,(R Z2218 u105 105),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2853,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z903,Z4001,Z903,Z903⟩,Z1564,(R u42 Z2238 42)⟩,⟨⟨Z368,Z3227,Z368,Z368⟩,⟨Z1045,Z4077,Z1045,Z1045⟩,(R u42 Z1698 42),Z2394⟩,⟨⟨Z561,Z3425,Z561,Z561⟩,⟨Z1207,Z4157,Z1207,Z1207⟩,(R (R Z1875 u5 5) u53 53),Z2560⟩,⟨⟨(R u71 Z717 71),Z3904,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1440,Z2034,Z2693⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2890,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z4025,Z937,Z937⟩,Z1586,Z2279⟩,⟨⟨(R u42 Z434 42),(R (R Z3263 u123 123) u125 125),(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u70 Z1086 70),(R Z4097 u53 53),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1748,Z2416⟩,⟨⟨Z599,Z3505,Z599,Z599⟩,Z1327,(R u6 Z1912 6),Z2613⟩,⟨⟨Z755,Z3926,Z755,Z755⟩,Z1481,(R u57 (R u42 Z2072 42) 57),Z2766⟩⟩,⟨⟨⟨Z188,Z2910,Z188,Z188⟩,⟨(R Z976 u148 148),Z4042,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1624,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z487,Z3315,Z487,Z487⟩,⟨(R u7 Z1127 7),Z4125,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1783,Z2439⟩,⟨⟨(R u6 Z638 6),Z3633,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1950 70),Z2650⟩,⟨⟨(R u1 Z795 1),Z3949,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1518,Z2181,Z2800⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z3117 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z996,(R Z4060 u26 26),Z996,Z996⟩,(R u1 Z1644 1),Z2371⟩,⟨⟨Z521,Z3375,Z521,Z521⟩,⟨Z1172,Z4141,Z1172,Z1172⟩,Z1831,Z2474⟩,⟨⟨(R u70 Z674 70),Z3754,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1404,(R u71 Z1994 71),Z2666⟩,⟨⟨(R Z866 u26 26),Z3974,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1540,(R (R Z2222 u105 105) u123 123),Z2833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z913,(R Z4011 u62 62),Z913,Z913⟩,Z1569,Z2242⟩,⟨⟨(R u1 Z379 1),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1054 u69 69),Z4083,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1705,Z2399⟩,⟨⟨Z569,Z3443,Z569,Z569⟩,⟨(R u57 Z1229 57),(R Z4161 u53 53),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1881,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z726 71),Z3909,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1452 u157 157),Z2043,Z2699⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2896,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z947,Z4029,Z947,Z947⟩,(R (R Z1609 u64 64) u160 160),(R Z2298 u173 173)⟩,⟨⟨Z453,Z3294,Z453,Z453⟩,⟨(R u70 Z1095 70),Z4101,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1754,Z2421⟩,⟨⟨Z610,Z3546,Z610,Z610⟩,Z1336,(R u6 Z1921 6),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z771,Z3932,Z771,Z771⟩,(R (R Z1504 u26 26) u62 62),(R u57 Z2080 57),Z2782⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z2925 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z981,Z4047,Z981,Z981⟩,Z1628,Z2333⟩,⟨⟨Z496,Z3319,Z496,Z496⟩,⟨(R u71 Z1142 71),Z4129,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1794,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u6 Z647 6),Z3645,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1375,(R u7 Z1962 7),Z2654⟩,⟨⟨(R u1 Z806 1),Z3953,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1523,(R (R Z2191 u59 59) u171 171),Z2805⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u122 Z3195 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z4064,Z1001,Z1001⟩,(R u1 Z1653 1),(R Z2381 u106 106)⟩,⟨⟨Z527,Z3382,Z527,Z527⟩,⟨Z1181,(R Z4145 u62 62),Z1181,Z1181⟩,Z1835,Z2484⟩,⟨⟨Z682,Z3811,Z682,Z682⟩,Z1412,(R u71 Z2002 71),Z2677⟩,⟨⟨Z875,Z3978,Z875,Z875⟩,Z1545,(R u42 Z2226 42),Z2837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,(R Z4016 u26 26),Z924,Z924⟩,Z1573,Z2258⟩,⟨⟨(R Z391 u137 137),Z3246,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1065 6),Z4087,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1720,Z2407⟩,⟨⟨Z577,Z3471,Z577,Z577⟩,⟨(R u57 Z1235 57),(R Z4165 u62 62),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1889,(R u122 Z2587 122)⟩,⟨⟨(R u71 Z732 71),Z3913,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,Z2051,Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2900,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,Z4033,Z952,Z952⟩,(R (R Z1613 u64 64) u160 160),Z2304⟩,⟨⟨(R Z473 u106 106),Z3300,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u70 Z1102 70),Z4107,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1769,Z2427⟩,⟨⟨Z618,Z3557,Z618,Z618⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1935 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z778,(R Z3936 u62 62),Z778,Z778⟩,Z1509,(R u42 Z2126 42),Z2786⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z986,(R Z4051 u26 26),Z986,Z986⟩,Z1633,(R u42 Z2342 42)⟩,⟨⟨Z504,Z3325,Z504,Z504⟩,⟨(R u71 Z1150 71),Z4133,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1820 u164 164),Z2463⟩,⟨⟨(R u6 Z653 6),Z3670,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1384,(R u7 Z1971 7),Z2658⟩,⟨⟨(R u65 Z821 65),Z3960,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1531,Z2203,Z2813⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3200,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4069,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R Z1661 u161 161),Z2385⟩,⟨⟨(R Z550 u140 140),Z3388,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1190,Z4149,Z1190,Z1190⟩,Z1842,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z695 7),Z3825,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1423,Z2011,Z2682⟩,⟨⟨Z886,(R Z3984 u26 26),Z886,Z886⟩,Z1550,Z2230,Z2841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2847,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,Z3991,Z898,Z898⟩,Z1561,(R u42 Z2235 42)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3211,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1039,Z4074,Z1039,Z1039⟩,Z1693,Z2390⟩,⟨⟨Z557,Z3417,Z557,Z557⟩,⟨Z1200,Z4154,Z1200,Z1200⟩,Z1850,Z2541⟩,⟨⟨(R u7 Z704 7),Z3870,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,Z2025,Z2689⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z2883 u64 64) u184 184),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z4022,Z931,Z931⟩,Z1581,(R Z2273 u106 106)⟩,⟨⟨Z421,(R (R Z3260 u123 123) u125 125),Z421,Z421⟩,⟨(R u6 Z1074 6),Z4094,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1744 u106 106),Z2413⟩,⟨⟨Z587,Z3495,Z587,Z587⟩,(R u122 Z1315 122),(R Z1901 u69 69),Z2606⟩,⟨⟨Z749,Z3920,Z749,Z749⟩,(R Z1478 u125 125),Z2062,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z163,Z2907,Z163,Z163⟩,⟨Z970,Z4039,Z970,Z970⟩,Z1621,(R Z2324 u105 105)⟩,⟨⟨Z481,Z3311,Z481,Z481⟩,⟨(R u7 Z1118 7),Z4112,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1777,Z2433⟩,⟨⟨(R Z628 u69 69),Z3611,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1356,(R u70 Z1946 70),Z2647⟩,⟨⟨Z789,Z3946,Z789,Z789⟩,Z1514,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2792⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u122 (R u121 Z2981 121) 122),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z992,(R Z4057 u26 26),Z992,Z992⟩,Z1638,Z2363⟩,⟨⟨Z513,Z3357,Z513,Z513⟩,⟨Z1158,(R Z4138 u62 62),Z1158,Z1158⟩,Z1828,Z2471⟩,⟨⟨(R u70 Z668 70),Z3743,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1395,(R u71 Z1988 71),Z2663⟩,⟨⟨Z849,(R Z3970 u53 53),Z849,Z849⟩,Z1537,(R (R Z2219 u105 105) u123 123),(R Z2829 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z4003,Z905,Z905⟩,Z1565,(R u42 Z2239 42)⟩,⟨⟨(R u1 Z370 1),Z3231,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1048,Z4078,Z1048,Z1048⟩,Z1699,Z2395⟩,⟨⟨Z564,Z3427,Z564,Z564⟩,⟨Z1210,(R Z4158 u53 53),Z1210,Z1210⟩,(R (R Z1876 u5 5) u53 53),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z720 71),Z3906,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1449 u157 157),Z2035,Z2694⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2891,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z939,Z4026,Z939,Z939⟩,Z1587,Z2280⟩,⟨⟨(R Z442 u26 26),Z3291,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R u70 Z1089 70),Z4098,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1749,Z2418⟩,⟨⟨(R Z601 u5 5),Z3519,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1328,(R u6 Z1915 6),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z758,Z3927,Z758,Z758⟩,Z1483,(R u57 (R u42 Z2074 42) 57),(R (R Z2777 u53 53) u62 62)⟩⟩,⟨⟨⟨Z189,Z2911,Z189,Z189⟩,⟨(R Z977 u148 148),Z4044,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1625,Z2329⟩,⟨⟨Z490,Z3316,Z490,Z490⟩,⟨(R u7 Z1129 7),Z4126,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1784,Z2444⟩,⟨⟨(R u6 Z641 6),Z3641,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1951 70),Z2651⟩,⟨⟨(R u1 Z798 1),Z3950,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1519,Z2183,Z2801⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u57 Z3118 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,(R (R Z4061 u26 26) u62 62),Z998,Z998⟩,(R u1 Z1647 1),(R Z2376 u106 106)⟩,⟨⟨Z522,Z3376,Z522,Z522⟩,⟨Z1174,(R Z4142 u53 53),Z1174,Z1174⟩,Z1832,Z2476⟩,⟨⟨(R u70 Z676 70),Z3756,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1406,(R u71 Z1997 71),Z2667⟩,⟨⟨(R Z870 u26 26),(R Z3975 u62 62),(R Z870 u26 26),(R Z870 u26 26)⟩,Z1541,Z2223,Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z916,(R Z4012 u62 62),Z916,Z916⟩,Z1570,Z2243⟩,⟨⟨(R u1 Z382 1),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1057,Z4084,Z1057,Z1057⟩,(R u42 Z1707 42),Z2401⟩,⟨⟨Z574,Z3445,Z574,Z574⟩,⟨(R u57 Z1231 57),Z4162,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1883,(R u122 Z2578 122)⟩,⟨⟨(R u71 Z727 71),Z3910,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1453 u157 157),Z2045,Z2729⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2897,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z948,(R Z4030 u62 62),Z948,Z948⟩,(R (R Z1610 u64 64) u160 160),(R Z2299 u173 173)⟩,⟨⟨Z459,Z3296,Z459,Z459⟩,⟨(R u70 Z1097 70),Z4103,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1760,Z2422⟩,⟨⟨Z612,Z3548,Z612,Z612⟩,Z1339,(R u6 Z1923 6),Z2626⟩,⟨⟨Z772,Z3933,Z772,Z772⟩,(R (R Z1506 u26 26) u62 62),(R u57 Z2081 57),Z2783⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z2926 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z982,(R Z4048 u26 26),Z982,Z982⟩,Z1629,(R u42 Z2334 42)⟩,⟨⟨Z500,Z3320,Z500,Z500⟩,⟨(R u71 Z1144 71),(R Z4130 u62 62),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1795,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u6 Z648 6),Z3651,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1380,(R u7 Z1965 7),Z2655⟩,⟨⟨(R u1 Z808 1),Z3954,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1528,(R (R Z2193 u59 59) u171 171),Z2806⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u122 Z3196 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z4065,Z1002,Z1002⟩,(R u1 Z1655 1),Z2382⟩,⟨⟨Z528,Z3384,Z528,Z528⟩,⟨Z1184,Z4146,Z1184,Z1184⟩,Z1837,Z2485⟩,⟨⟨Z686,Z3817,Z686,Z686⟩,Z1413,(R u71 Z2003 71),Z2679⟩,⟨⟨Z876,Z3979,Z876,Z876⟩,Z1546,(R u42 Z2227 42),Z2838⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2869,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,Z4017,Z925,Z925⟩,Z1575,Z2267⟩,⟨⟨(R u65 Z396 65),Z3247,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),(R Z4088 u62 62),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1725,Z2409⟩,⟨⟨Z578,Z3472,Z578,Z578⟩,⟨(R Z1237 u26 26),Z4166,(R Z1237 u26 26),(R Z1237 u26 26)⟩,Z1890,(R Z2590 u113 113)⟩,⟨⟨Z735,Z3914,Z735,Z735⟩,Z1462,Z2054,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2901,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z954,Z4034,Z954,Z954⟩,Z1614,Z2306⟩,⟨⟨Z474,Z3304,Z474,Z474⟩,⟨(R u70 Z1103 70),(R Z4108 u53 53),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1772,Z2429⟩,⟨⟨Z619,Z3598,Z619,Z619⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1938 70),(R Z2643 u113 113)⟩,⟨⟨Z781,Z3937,Z781,Z781⟩,Z1510,(R u42 Z2135 42),Z2787⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 (R u121 Z2973 121) 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z987,(R Z4053 u26 26),Z987,Z987⟩,Z1634,(R Z2353 u62 62)⟩,⟨⟨Z506,Z3327,Z506,Z506⟩,⟨(R u71 Z1152 71),Z4134,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1823 u164 164),Z2465⟩,⟨⟨(R Z656 u142 142),Z3689,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1385,(R u7 Z1974 7),Z2659⟩,⟨⟨(R u65 Z824 65),Z3963,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1533,Z2205,Z2814⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R u122 Z3201 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,Z4070,Z1032,Z1032⟩,(R u65 Z1670 65),Z2386⟩,⟨⟨(R Z552 u140 140),Z3390,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1191,Z4150,Z1191,Z1191⟩,Z1846,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z697 7),Z3854,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1424,Z2016,Z2683⟩,⟨⟨Z889,Z3985,Z889,Z889⟩,Z1552,Z2231,Z2843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2849,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z900,Z3999,Z900,Z900⟩,Z1562,(R u42 Z2236 42)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3225,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,(R Z4075 u62 62),Z1041,Z1041⟩,(R u42 Z1695 42),Z2392⟩,⟨⟨Z558,Z3420,Z558,Z558⟩,⟨Z1202,Z4155,Z1202,Z1202⟩,Z1851,Z2544⟩,⟨⟨(R u7 Z706 7),Z3871,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1429,Z2028,Z2690⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2884 u64 64) u184 184),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z933,Z4023,Z933,Z933⟩,Z1584,(R Z2275 u106 106)⟩,⟨⟨(R u42 Z425 42),(R Z3261 u125 125),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u6 Z1076 6),Z4095,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1745 u106 106),Z2414⟩,⟨⟨Z590,Z3500,Z590,Z590⟩,(R Z1316 u89 89),Z1905,Z2607⟩,⟨⟨Z751,Z3924,Z751,Z751⟩,(R (R Z1479 u89 89) u125 125),(R u57 (R u42 Z2067 42) 57),Z2753⟩⟩,⟨⟨⟨Z164,Z2908,Z164,Z164⟩,⟨(R Z973 u148 148),Z4040,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1622,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z484,Z3312,Z484,Z484⟩,⟨(R u7 Z1120 7),Z4123,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1778,Z2435⟩,⟨⟨(R Z630 u69 69),Z3613,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1365,(R u70 Z1947 70),Z2648⟩,⟨⟨Z790,(R Z3947 u26 26),Z790,Z790⟩,Z1516,(R (R (R u42 Z2143 42) u58 58) u170 170),Z2793⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u122 (R Z2998 u106 106) 122),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z993,(R (R Z4058 u26 26) u53 53),Z993,Z993⟩,Z1639,Z2365⟩,⟨⟨Z516,Z3372,Z516,Z516⟩,⟨Z1163,Z4139,Z1163,Z1163⟩,Z1829,Z2472⟩,⟨⟨(R u70 Z670 70),Z3746,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1402,(R u71 Z1991 71),Z2664⟩,⟨⟨Z852,Z3972,Z852,Z852⟩,Z1538,(R (R Z2220 u105 105) u123 123),(R Z2830 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2855,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z4007,Z907,Z907⟩,Z1566,Z2240⟩,⟨⟨(R u1 Z373 1),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z4080,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u42 Z1701 42),Z2396⟩,⟨⟨Z566,Z3430,Z566,Z566⟩,⟨Z1212,(R Z4159 u53 53),Z1212,Z1212⟩,Z1879,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z721 71),(R Z3907 u26 26),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1450 u157 157),Z2038,Z2695⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2892,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,(R Z4027 u53 53),Z942,Z942⟩,Z1592,Z2289⟩,⟨⟨Z448,Z3292,Z448,Z448⟩,⟨(R u70 Z1091 70),Z4099,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1751,Z2419⟩,⟨⟨(R Z602 u5 5),Z3524,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1333,(R u6 Z1918 6),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z760,Z3928,Z760,Z760⟩,Z1484,(R u57 Z2076 57),Z2780⟩⟩,⟨⟨⟨Z190,(R u57 Z2923 57),Z190,Z190⟩,⟨Z978,Z4045,Z978,Z978⟩,Z1626,(R u42 Z2330 42)⟩,⟨⟨Z493,Z3317,Z493,Z493⟩,⟨(R u7 Z1130 7),(R Z4127 u53 53),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1786,Z2450⟩,⟨⟨(R u6 Z642 6),Z3642,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1373 u123 123),Z1952,Z2652⟩,⟨⟨(R u1 Z800 1),Z3951,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1520,Z2185,Z2802⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u57 Z3124 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,(R Z4062 u26 26),Z999,Z999⟩,(R u1 Z1649 1),(R Z2378 u106 106)⟩,⟨⟨Z525,Z3378,Z525,Z525⟩,⟨Z1176,Z4143,Z1176,Z1176⟩,Z1833,Z2482⟩,⟨⟨(R u70 Z677 70),Z3757,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1407,(R u71 Z1999 71),Z2675⟩,⟨⟨Z872,(R Z3976 u62 62),Z872,Z872⟩,Z1543,(R u42 Z2224 42),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z919,Z4013,Z919,Z919⟩,Z1571,Z2254⟩,⟨⟨(R u1 Z383 1),(R (R Z3237 u59 59) u191 191),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1060 6),(R Z4085 u53 53),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u42 Z1710 42),Z2404⟩,⟨⟨Z575,Z3446,Z575,Z575⟩,⟨(R u57 Z1232 57),(R Z4163 u62 62),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1884,(R u122 Z2581 122)⟩,⟨⟨(R u71 Z729 71),Z3911,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1454 u157 157),Z2048,Z2730⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2898,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z950,Z4031,Z950,Z950⟩,(R (R Z1611 u64 64) u160 160),(R Z2301 u173 173)⟩,⟨⟨(R Z469 u106 106),Z3298,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u70 Z1099 70),Z4105,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1763,Z2424⟩,⟨⟨Z613,Z3550,Z613,Z613⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1924 6),Z2639⟩,⟨⟨Z775,Z3934,Z775,Z775⟩,(R (R Z1507 u26 26) u62 62),(R u57 Z2083 57),Z2784⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z2927 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z983,(R Z4049 u26 26),Z983,Z983⟩,Z1631,(R u42 Z2336 42)⟩,⟨⟨Z501,Z3321,Z501,Z501⟩,⟨(R u71 Z1146 71),Z4131,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1798,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u6 Z650 6),Z3663,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1381,(R u7 Z1967 7),Z2656⟩,⟨⟨(R u1 Z809 1),Z3956,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1529,(R (R Z2194 u59 59) u171 171),Z2811⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u122 Z3197 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z4067,Z1003,Z1003⟩,(R u1 Z1656 1),Z2383⟩,⟨⟨Z532,Z3385,Z532,Z532⟩,⟨Z1186,Z4147,Z1186,Z1186⟩,Z1839,Z2486⟩,⟨⟨(R u7 Z691 7),Z3823,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1415,(R u71 Z2004 71),Z2680⟩,⟨⟨Z880,Z3980,Z880,Z880⟩,Z1547,Z2228,Z2839⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2875,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z926,Z4018,Z926,Z926⟩,Z1576,Z2269⟩,⟨⟨(R u65 Z399 65),Z3257,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z4089,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1741 u106 106),Z2410⟩,⟨⟨Z579,Z3488,Z579,Z579⟩,⟨(R u122 Z1308 122),(R Z4167 u62 62),(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1892,Z2594⟩,⟨⟨Z739,Z3915,Z739,Z739⟩,Z1468,Z2059,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨Z141,Z2902,Z141,Z141⟩,⟨Z957,Z4035,Z957,Z957⟩,Z1616,Z2311⟩,⟨⟨Z477,Z3305,Z477,Z477⟩,⟨Z1105,Z4109,Z1105,Z1105⟩,Z1773,Z2430⟩,⟨⟨Z622,Z3602,Z622,Z622⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1940 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z784,Z3938,Z784,Z784⟩,Z1511,(R (R (R u42 Z2138 42) u58 58) u170 170),Z2788⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 (R u121 Z2976 121) 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z988,(R Z4054 u26 26),Z988,Z988⟩,Z1635,Z2357⟩,⟨⟨Z507,Z3328,Z507,Z507⟩,⟨(R u71 Z1153 71),(R Z4135 u53 53),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1824 u164 164),Z2467⟩,⟨⟨(R u70 Z661 70),Z3690,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1392,(R u7 Z1976 7),Z2660⟩,⟨⟨(R u65 Z830 65),Z3964,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,Z2214,Z2815⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R u122 Z3202 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1034,Z4071,Z1034,Z1034⟩,(R u65 Z1673 65),Z2387⟩,⟨⟨(R Z553 u140 140),Z3412,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1194,(R Z4151 u62 62),Z1194,Z1194⟩,Z1847,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z700 7),Z3866,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1425,Z2019,Z2684⟩,⟨⟨Z894,Z3986,Z894,Z894⟩,Z1553,Z2232,Z2844⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2850,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,Z4000,Z902,Z902⟩,Z1563,(R u42 Z2237 42)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3226,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1043,Z4076,Z1043,Z1043⟩,Z1696,Z2393⟩,⟨⟨Z560,Z3422,Z560,Z560⟩,⟨Z1204,(R Z4156 u62 62),Z1204,Z1204⟩,Z1852,Z2547⟩,⟨⟨(R u71 Z714 71),Z3901,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1434,Z2033,Z2692⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2885 u64 64) u184 184),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z935,Z4024,Z935,Z935⟩,Z1585,Z2276⟩,⟨⟨(R u42 Z428 42),(R Z3262 u123 123),(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u6 Z1077 6),Z4096,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1746,Z2415⟩,⟨⟨Z596,Z3501,Z596,Z596⟩,Z1322,(R u6 Z1909 6),Z2610⟩,⟨⟨Z752,Z3925,Z752,Z752⟩,(R (R Z1480 u89 89) u125 125),(R u57 (R u42 Z2070 42) 57),Z2765⟩⟩,⟨⟨⟨Z187,Z2909,Z187,Z187⟩,⟨(R Z975 u148 148),Z4041,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1623,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z486,Z3313,Z486,Z486⟩,⟨(R u7 Z1126 7),Z4124,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1780,Z2437⟩,⟨⟨Z633,Z3632,Z633,Z633⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1949 70),Z2649⟩,⟨⟨Z792,(R Z3948 u26 26),Z792,Z792⟩,Z1517,Z2170,Z2794⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3052,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z995,(R Z4059 u26 26),Z995,Z995⟩,Z1640,Z2369⟩,⟨⟨Z519,Z3373,Z519,Z519⟩,⟨Z1168,Z4140,Z1168,Z1168⟩,Z1830,Z2473⟩,⟨⟨(R u70 Z673 70),Z3749,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1403,(R u71 Z1993 71),Z2665⟩,⟨⟨Z858,Z3973,Z858,Z858⟩,Z1539,(R Z2221 u123 123),(R Z2832 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2857,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,Z4009,Z911,Z911⟩,Z1567,Z2241⟩,⟨⟨(R u1 Z376 1),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1053 u69 69),Z4082,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u42 Z1704 42),Z2398⟩,⟨⟨Z568,Z3441,Z568,Z568⟩,⟨Z1213,(R (R Z4160 u53 53) u62 62),Z1213,Z1213⟩,Z1880,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z723 71),(R Z3908 u26 26),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1451 u157 157),Z2042,Z2697⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2895,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z945,Z4028,Z945,Z945⟩,Z1595,(R Z2297 u173 173)⟩,⟨⟨Z450,Z3293,Z450,Z450⟩,⟨(R u70 Z1093 70),(R Z4100 u62 62),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1752,Z2420⟩,⟨⟨Z609,Z3545,Z609,Z609⟩,Z1334,(R u6 Z1920 6),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z761,(R Z3930 u53 53),Z761,Z761⟩,(R (R Z1503 u26 26) u62 62),(R u57 Z2078 57),Z2781⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u57 Z2924 57),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z980,(R Z4046 u62 62),Z980,Z980⟩,Z1627,Z2331⟩,⟨⟨Z495,Z3318,Z495,Z495⟩,⟨(R u71 Z1139 71),Z4128,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1789,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u6 Z644 6),Z3644,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1374 u89 89) u123 123),Z1958,Z2653⟩,⟨⟨(R u1 Z804 1),Z3952,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1522,Z2188,Z2804⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R Z3129 u53 53) u62 62),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,Z4063,Z1000,Z1000⟩,(R u1 Z1650 1),(R Z2380 u106 106)⟩,⟨⟨Z526,Z3380,Z526,Z526⟩,⟨Z1178,Z4144,Z1178,Z1178⟩,Z1834,Z2483⟩,⟨⟨(R u70 Z679 70),Z3810,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1409,(R u71 Z2000 71),Z2676⟩,⟨⟨Z873,Z3977,Z873,Z873⟩,Z1544,(R u42 Z2225 42),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,Z4015,Z921,Z921⟩,Z1572,Z2256⟩,⟨⟨(R u1 Z385 1),Z3245,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1063 6),Z4086,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1716,Z2406⟩,⟨⟨Z576,Z3469,Z576,Z576⟩,⟨(R u57 Z1234 57),Z4164,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1886,Z2583⟩,⟨⟨(R u71 Z730 71),Z3912,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1456,Z2049,Z2736⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2899,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,(R Z4032 u26 26),Z951,Z951⟩,(R (R Z1612 u64 64) u160 160),(R Z2302 u173 173)⟩,⟨⟨(R Z472 u106 106),Z3299,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u70 Z1100 70),Z4106,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1768,Z2425⟩,⟨⟨Z616,Z3555,Z616,Z616⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1925 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z777,(R Z3935 u62 62),Z777,Z777⟩,Z1508,(R u42 Z2122 42),Z2785⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z2928 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z984,(R Z4050 u26 26),Z984,Z984⟩,Z1632,(R u42 Z2340 42)⟩,⟨⟨Z503,Z3323,Z503,Z503⟩,⟨(R u71 Z1148 71),Z4132,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1799,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u6 Z651 6),Z3665,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1382,(R u7 Z1968 7),Z2657⟩,⟨⟨(R u1 Z811 1),Z3959,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1530,(R (R Z2195 u59 59) u171 171),Z2812⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3198,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z4068,Z1004,Z1004⟩,(R u1 Z1659 1),Z2384⟩,⟨⟨Z538,Z3386,Z538,Z538⟩,⟨Z1189,(R Z4148 u53 53),Z1189,Z1189⟩,Z1841,Z2487⟩,⟨⟨(R u7 Z694 7),Z3824,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1418,Z2005,Z2681⟩,⟨⟨Z882,(R Z3983 u26 26),Z882,Z882⟩,Z1549,Z2229,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z2880 u64 64) u184 184),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,Z4019,Z928,Z928⟩,Z1578,(R Z2270 u106 106)⟩,⟨⟨(R u65 Z405 65),(R (R Z3258 u123 123) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),Z4090,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1742,Z2411⟩,⟨⟨Z580,Z3489,Z580,Z580⟩,Z1312,Z1895,Z2601⟩,⟨⟨Z745,Z3916,Z745,Z745⟩,(R (R Z1476 u89 89) u125 125),Z2060,(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z161,Z2903,Z161,Z161⟩,⟨Z963,Z4036,Z963,Z963⟩,Z1617,Z2317⟩,⟨⟨Z478,Z3306,Z478,Z478⟩,⟨Z1110,Z4110,Z1110,Z1110⟩,Z1774,Z2431⟩,⟨⟨Z625,Z3603,Z625,Z625⟩,Z1353,(R u70 Z1941 70),(R Z2645 u123 123)⟩,⟨⟨Z786,Z3941,Z786,Z786⟩,Z1512,(R (R (R u42 Z2140 42) u58 58) u170 170),Z2790⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u122 (R u121 Z2977 121) 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z989,(R Z4055 u26 26),Z989,Z989⟩,Z1636,Z2358⟩,⟨⟨Z510,Z3351,Z510,Z510⟩,⟨(R u71 Z1155 71),Z4136,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1825 u164 164),Z2469⟩,⟨⟨(R u70 Z664 70),Z3696,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1393,(R u7 Z1977 7),Z2661⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3966,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1535,(R (R Z2217 u105 105) u123 123),Z2823⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R u122 Z3203 122),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1035,(R Z4072 u53 53),Z1035,Z1035⟩,(R u65 Z1679 65),Z2388⟩,⟨⟨Z554,Z3413,Z554,Z554⟩,⟨Z1196,Z4152,Z1196,Z1196⟩,Z1848,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z701 7),Z3867,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1426,Z2022,Z2685⟩,⟨⟨Z895,Z3987,Z895,Z895⟩,Z1555,Z2233,Z2845⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438096 ok2438096)
