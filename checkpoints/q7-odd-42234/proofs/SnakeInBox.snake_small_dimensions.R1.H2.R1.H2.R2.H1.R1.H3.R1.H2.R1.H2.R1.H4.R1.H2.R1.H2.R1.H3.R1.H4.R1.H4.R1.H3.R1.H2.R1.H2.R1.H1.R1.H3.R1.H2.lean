import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3539297) (lf 548869) (lf 548869)) (node (lf 102816082649251) (lf 131955757547606) (lf 102816082649251) (lf 102816082649251)) (lf 12175328519692063703115) (lf 1117024664621220008)) (node (node (lf 401425) (lf 12482723845) (lf 401425) (lf 401425)) (lf 1499191) (lf 121510599237829) (lf 13577312605488510992432)) (node (node (lf 50029859676187) (lf 11274616849) (lf 50029859676187) (lf 50029859676187)) (lf 11658900736126696652828) (lf 51133398212635) (lf 16980582625)) (node (node (lf 11476983971) (lf 105565330604086) (lf 11476983971) (lf 11476983971)) (lf 13624729795) (lf 53332690051105) (lf 3211569))) (node (node (node (lf 565253) (lf 3342701) (lf 565253) (lf 565253)) (node (lf 12685025453) (lf 136354475212896) (lf 12685025453) (lf 12685025453)) (lf 13758980293) (lf 59930565189677)) (node (node (lf 10268876947) (lf 15435874309) (lf 10268876947) (lf 10268876947)) (lf 855785096552431766) (lf 1540282755446259734) (lf 1693419987324829752)) (node (node (lf 6241394717) (lf 15033171985) (lf 6241394717) (lf 6241394717)) (lf 35738356211759) (lf 68725987057749) (lf 3227907)) (node (node (lf 30239724216359) (lf 117660227125306) (lf 30239724216359) (lf 30239724216359)) (lf 43435608825923) (lf 61029808136231) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 3424633) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452199) (lf 138554169589866) (lf 11745452199) (lf 11745452199)) (lf 14027448523) (lf 69826572574827)) (node (node (lf 47832447049751) (lf 11275395112) (lf 47832447049751) (lf 47832447049751)) (lf 12416639129) (lf 66526426882121) (lf 1144052859522465978)) (node (node (lf 10805829787) (lf 92369177608216) (lf 10805829787) (lf 10805829787)) (lf 105015911309471) (lf 53332690034767) (lf 3293453)) (node (node (lf 127005875364007) (lf 126456722931776) (lf 127005875364007) (lf 127005875364007)) (lf 118211393151171) (lf 66527500755045) (lf 3375433))) (node (node (node (lf 253969) (lf 3441023) (lf 253969) (lf 253969)) (lf 91882494582086001678942224) (lf 62128917192781) (lf 132507192058031)) (node (node (lf 1253401) (lf 15033491552) (lf 1253401) (lf 1253401)) (lf 136901614182553) (lf 123709622509769) (lf 1720444884026638398)) (node (node (lf 53328528777241) (lf 100066832859176) (lf 53328528777241) (lf 53328528777241)) (lf 12953575613) (lf 123710025195679) (lf 3490073)) (node (node (lf 128104447385737) (lf 139651399532616) (lf 128104447385737) (lf 128104447385737)) (lf 110514274869385) (lf 66528037642281) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 1597573) (lf 1597573)) (node (lf 1053944579064430763) (lf 123159932829786) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 120410416439491) (lf 1630363545496281162)) (node (node (lf 1450129) (lf 13422362629) (lf 1450129) (lf 1450129)) (lf 1396149973103861798) (lf 120960776315076) (lf 13577312604388730732592)) (node (node (lf 50031738707987) (lf 12482723857) (lf 50031738707987) (lf 50031738707987)) (lf 16980091067) (lf 1558296054712582170) (lf 16980385985)) (node (node (lf 55528088969251) (lf 119858981978166) (lf 55528088969251) (lf 55528088969251)) (lf 55530505183301) (lf 12986944728738600452128) (lf 3424567))) (node (node (node (lf 1613957) (lf 3441009) (lf 1613957) (lf 1613957)) (node (lf 15906349229) (lf 15704342628) (lf 15906349229) (lf 15906349229)) (lf 14832738501) (lf 68727060930637)) (node (node (lf 14295441557) (lf 16107217008) (lf 14295441557) (lf 14295441557)) (lf 35737953558553) (lf 122060287959190) (lf 136904835801273)) (node (node (lf 12684861595) (lf 15435874321) (lf 12684861595) (lf 12684861595)) (lf 69823350956063) (lf 123709890978005) (lf 3350935)) (node (node (lf 56628003266595) (lf 126456320278586) (lf 56628003266595) (lf 56628003266595)) (lf 56630687899719) (lf 13208364209916567142438) (lf 3473729))) (node (node (node (lf 7379454313395251101828) (lf 3539321) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040452263) (lf 139654083887216) (lf 16040452263) (lf 16040452263)) (lf 13893198023) (lf 62129856897103)) (node (node (lf 100615582834835) (lf 12483354682) (lf 100615582834835) (lf 100615582834835)) (lf 101717107875993) (lf 66526963769429) (lf 68726792364093)) (node (node (lf 10671579287) (lf 109961363914776) (lf 10671579287) (lf 10671579287)) (lf 9371810785588751548590) (lf 69825498701911) (lf 3244303)) (node (node (lf 1384489) (lf 138551351017536) (lf 1384489) (lf 1384489)) (lf 7896134315035445444742) (lf 62129454243913) (lf 3490121))) (node (node (node (lf 1302673) (lf 57349) (lf 1302673) (lf 1302673)) (lf 8855234388183685070992) (lf 101553901350691461298487312) (lf 140203773452495)) (node (node (lf 84628054252200188107210772) (lf 15436144742) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 33539064422427) (lf 123709622493385) (lf 2089183)) (node (node (lf 106113677910169) (lf 116559507521576) (lf 106113677910169) (lf 106113677910169)) (lf 12953559225) (lf 122610245099727) (lf 3490079)) (node (node (lf 8560118005452542083208) (lf 14227898452) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 128107668906181) (lf 132506789404873) (lf 3359067)))) (node (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 7315267629) (lf 131956025983066) (lf 7315267629) (lf 7315267629)) (lf 1679437) (lf 1071986469458493610)) (node (node (lf 1812127763) (lf 14362001413) (lf 1812127763) (lf 1812127763)) (lf 1396149973036613654) (lf 990910679573102740) (lf 1024121)) (node (node (lf 837756402579759250) (lf 13422362641) (lf 837756402579759250) (lf 837756402579759250)) (lf 16980091053) (lf 14967070923) (lf 1144052860462170336)) (node (node (lf 11342749859) (lf 128655075131446) (lf 11342749859) (lf 11342749859)) (lf 112713432342723) (lf 15101321433) (lf 3178809))) (node (node (node (lf 319495) (lf 3539313) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 17046683748) (lf 7449485359) (lf 7449485359)) (lf 5436465227) (lf 132507057873069)) (node (node (lf 17044108140563) (lf 16912523388) (lf 17044108140563) (lf 17044108140563)) (lf 66524279136281) (lf 1777753) (lf 2072795)) (node (node (lf 12684861589) (lf 16107044881) (lf 12684861589) (lf 12684861589)) (lf 69823216672815) (lf 123709890928845) (lf 3514795)) (node (node (lf 100616656707747) (lf 138550948364346) (lf 100616656707747) (lf 100616656707747)) (lf 98531217785703672605851654) (lf 128108608413863) (lf 3424579))) (node (node (node (lf 9887797121271134814212) (lf 3391869) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 35737416622121) (lf 16040714439) (lf 69826438324327)) (node (node (lf 118209782161559) (lf 13422878792) (lf 118209782161559) (lf 118209782161559)) (lf 12953526425) (lf 66526963769417) (lf 2072765)) (node (node (lf 14966579351) (lf 123155503644696) (lf 14966579351) (lf 14966579351)) (lf 1581121) (lf 69825364451415) (lf 3490067)) (node (node (lf 89464347790445215167578120) (lf 119860189937736) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 99135754527527676485877828) (lf 57731273269289) (lf 3342667))) (node (node (node (lf 1433735) (lf 1187845) (lf 1433735) (lf 1433735)) (lf 12685090965) (lf 8265082710607389065360) (lf 9372026984762365821102)) (node (node (lf 88520954929301) (lf 16643981319) (lf 88520954929301) (lf 88520954929301)) (lf 855787295844155546) (lf 119311307448473) (lf 17114833145)) (node (node (lf 8264866511433774596240) (lf 11275108392) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 7121298999747529801888) (lf 140202699579551) (lf 3227941)) (node (node (lf 32438613270563) (lf 136353669906516) (lf 32438613270563) (lf 32438613270563)) (lf 8560262142083443769480) (lf 128108608430249) (lf 3342685)))) (node (node (node (node (lf 1089541) (lf 3391851) (lf 1089541) (lf 1089541)) (node (lf 11879686315) (lf 15033204832) (lf 11879686315) (lf 11879686315)) (lf 5436448837) (lf 62129722712141)) (node (node (lf 10403111059) (lf 15033171973) (lf 10403111059) (lf 10403111059)) (lf 105015642742935) (lf 12617996333166656798742) (lf 1024085)) (node (node (lf 2214830107) (lf 14362001425) (lf 2214830107) (lf 2214830107)) (lf 35738356244535) (lf 53332555817037) (lf 3162371)) (node (node (lf 1368103) (lf 139650191573046) (lf 1368103) (lf 1368103)) (lf 918844288368394372) (lf 7315693605) (lf 3522875))) (node (node (node (lf 1368199) (lf 3342709) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 138553901154406) (lf 11879702699) (lf 11879702699)) (lf 5302214727) (lf 1135039063399415980)) (node (node (lf 47830836387863) (lf 1187975) (lf 47830836387863) (lf 47830836387863)) (lf 66524279021593) (lf 48934106603545) (lf 2089147)) (node (node (lf 4228128799) (lf 16912449553) (lf 4228128799) (lf 4228128799)) (lf 106115691372719) (lf 139103053717661) (lf 3178765)) (node (node (lf 127005875314855) (lf 117660629778496) (lf 127005875314855) (lf 127005875314855)) (lf 127007083520195) (lf 1071984270166769830) (lf 3162439))) (node (node (node (lf 1417373) (lf 3539325) (lf 1417373) (lf 1417373)) (lf 62125695672361) (lf 53331750412361) (lf 69826438291535)) (node (node (lf 6715326495144419672198) (lf 14362402902) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16711622809) (lf 123709622509781) (lf 2089087)) (node (node (lf 35736342749209) (lf 131951596797976) (lf 35736342749209) (lf 35736342749209)) (lf 11806208975238779502624) (lf 69825364418639) (lf 3375385)) (node (node (lf 97318121824421) (lf 128656283091016) (lf 97318121824421) (lf 97318121824421)) (lf 99135754527527676485877768) (lf 66527500738633) (lf 3391829))) (node (node (node (lf 1695919) (lf 11274616837) (lf 1695919) (lf 1695919)) (lf 12617973908) (lf 8855446076609772716176) (lf 62129722695729)) (node (node (lf 7969822186296669536392) (lf 17046683655) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723839311931) (lf 136903761928345) (lf 17114800369)) (node (node (lf 2886000675) (lf 136350717116456) (lf 2886000675) (lf 2886000675)) (lf 5033746499) (lf 9371954918371161129118) (lf 3506473)) (node (node (lf 58827831861283) (lf 123159664394326) (lf 58827831861283) (lf 58827831861283)) (lf 58829979639883) (lf 136904835670185) (lf 3440993))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375461) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 129204361715875) (lf 136353804124246) (lf 129204361715875) (lf 129204361715875)) (lf 113813212455107) (lf 1925227)) (node (node (lf 663569) (lf 12483338298) (lf 663569) (lf 663569)) (lf 34638441930775) (lf 121510599237781) (lf 111225344864161882050265136)) (node (node (lf 50031738724379) (lf 11275477032) (lf 50031738724379) (lf 50031738724379)) (lf 12953559227) (lf 1558297154291458122) (lf 16980582593)) (node (node (lf 93469629776035) (lf 109963377180726) (lf 93469629776035) (lf 93469629776035)) (lf 111063963566275) (lf 53332555800657) (lf 3309873))) (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (node (lf 15906250925) (lf 138553498501216) (lf 15906250925) (lf 15906250925)) (lf 14832738507) (lf 68727060930661)) (node (node (lf 14295408787) (lf 15436128358) (lf 14295408787) (lf 14295408787)) (lf 104465886920854) (lf 122610110881991) (lf 16712016089)) (node (node (lf 6241624093) (lf 15033573472) (lf 6241624093) (lf 6241624093)) (lf 35738356211743) (lf 68725987057741) (lf 3252619)) (node (node (lf 56628003282983) (lf 119859250413626) (lf 56628003282983) (lf 56628003282983)) (lf 47833655337027) (lf 1612349146718330950) (lf 3375425))) (node (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819226795) (lf 139653681234026) (lf 12819226795) (lf 12819226795)) (lf 14027448519) (lf 62129856929871)) (node (node (lf 84022336846697872777953286) (lf 12214255623) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16711622839) (lf 48934106505241) (lf 2072701)) (node (node (lf 10805829783) (lf 100065759117336) (lf 10805829783) (lf 10805829783)) (lf 140200551866551) (lf 69825498701915) (lf 3326221)) (node (node (lf 6715398561535624495238) (lf 128655746220096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127007486173379) (lf 57731273498697) (lf 3408201))) (node (node (node (lf 385041) (lf 3473791) (lf 385041) (lf 385041)) (lf 106114751783081) (lf 62128917192777) (lf 140203773485287)) (node (node (lf 31338296188951) (lf 819207) (lf 31338296188951) (lf 31338296188951)) (lf 9150449853405433495704) (lf 136904298930391) (lf 1720444884026638398)) (node (node (lf 53330676293661) (lf 102265856147496) (lf 53330676293661) (lf 53330676293661)) (lf 12953575609) (lf 123710025162959) (lf 3522841)) (node (node (lf 6789194545579406164104) (lf 117661971955796) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 119310502125705) (lf 62129453998121) (lf 3473751)))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 14630551642) (lf 1417261) (lf 1417261)) (lf 129206509461699) (lf 1630363545496281130)) (node (node (lf 1712273) (lf 13422862408) (lf 1712273) (lf 1712273)) (lf 1396149973103861782) (lf 120960776315028) (lf 16175194289)) (node (node (lf 10404368998033204142098) (lf 12483436602) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953559213) (lf 1558297154224209946) (lf 16712081633)) (node (node (lf 55528357437477) (lf 123157516910646) (lf 55528357437477) (lf 55528357437477)) (lf 55531042054213) (lf 12986944728738332016672) (lf 3473719))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486564) (lf 16107044964) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15906480325) (lf 68727060930605)) (node (node (lf 14295474325) (lf 16643981317) (lf 14295474325) (lf 14295474325)) (lf 66524816023607) (lf 118761685827734) (lf 136904768684216)) (node (node (lf 10805813397) (lf 15436226662) (lf 10805813397) (lf 10805813397)) (lf 69823216705591) (lf 121510733455565) (lf 3416479)) (node (node (lf 56628540137507) (lf 128655343566906) (lf 56628540137507) (lf 56628540137507)) (lf 56630687883331) (lf 1612349146650951718) (lf 3506497))) (node (node (node (lf 237585) (lf 3187075) (lf 237585) (lf 237585)) (node (lf 16040583343) (lf 138555109113976) (lf 16040583343) (lf 16040583343)) (lf 14966972619) (lf 62129856897071)) (node (node (lf 118207768879251) (lf 12885426183) (lf 118207768879251) (lf 118207768879251)) (lf 136901614297257) (lf 53332287332377) (lf 1711436585126035516)) (node (node (lf 12819095707) (lf 116558433779736) (lf 12819095707) (lf 12819095707)) (lf 9371810785588751548574) (lf 53332690001951) (lf 3260687)) (node (node (lf 22542605918217) (lf 139650862661696) (lf 22542605918217) (lf 22542605918217)) (lf 8486430125394151096454) (lf 62129454243881) (lf 3539273))) (node (node (node (lf 1433745) (lf 1105925) (lf 1433745) (lf 1433745)) (lf 8855301943827497320592) (lf 123709085556937) (lf 140203773452463)) (node (node (lf 84628054252196339615170568) (lf 15704342535) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1414164371881812010) (lf 136904298930389) (lf 2089151)) (node (node (lf 106113677893785) (lf 117659019165736) (lf 106113677893785) (lf 106113677893785)) (lf 12953559217) (lf 140202699612375) (lf 3522847)) (node (node (lf 8560118009301034123400) (lf 126458065109076) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 128106595131529) (lf 132506789404841) (lf 3391835)))) (node (node (node (node (lf 1597587) (lf 3506535) (lf 1597587) (lf 1597587)) (node (lf 4094009381) (lf 136354072559706) (lf 4094009381) (lf 4094009381)) (lf 5436448843) (lf 1941613)) (node (node (lf 1234000593027235859) (lf 14362386518) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 105015777091751) (lf 1761367) (lf 991333)) (node (node (lf 981871590655615122) (lf 13422960712) (lf 981871590655615122) (lf 981871590655615122)) (lf 16980091037) (lf 999920078253801626) (lf 1144052860462039232)) (node (node (lf 11611185315) (lf 131953610063926) (lf 11611185315) (lf 11611185315)) (lf 117111478853827) (lf 15101321425) (lf 3359035))) (node (node (node (lf 581639) (lf 3195253) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 128658296356966) (lf 4228243495) (lf 4228243495)) (lf 5436465223) (lf 139104396091597)) (node (node (lf 30238247673875) (lf 17046683653) (lf 30238247673875) (lf 30238247673875)) (lf 35737953443865) (lf 53332287348821) (lf 2072763)) (node (node (lf 14832345237) (lf 16107315312) (lf 14832345237) (lf 14832345237)) (lf 69823216672799) (lf 139103322218709) (lf 3547567)) (node (node (lf 127004935774371) (lf 139650460008506) (lf 127004935774371) (lf 127004935774371)) (lf 98531217821735768159698950) (lf 130857454854342) (lf 3178821))) (node (node (node (lf 1286289) (lf 3416479) (lf 1286289) (lf 1286289)) (lf 62125695688745) (lf 16040845519) (lf 61030076833839)) (node (node (lf 100615985488019) (lf 14227767303) (lf 100615985488019) (lf 100615985488019)) (lf 16711688377) (lf 53332287234073) (lf 16980484285)) (node (node (lf 14966841503) (lf 10201366552) (lf 14966841503) (lf 14966841503)) (lf 35737953509409) (lf 52232909938719) (lf 3227925)) (node (node (lf 89464347826474012186542088) (lf 123158724870216) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 99135164195684672269221896) (lf 66528037642341) (lf 3178833))) (node (node (node (lf 1695879) (lf 1089553) (lf 1695879) (lf 1695879)) (lf 12416491669) (lf 8855378520966094717072) (lf 9372026984762097385646)) (node (node (lf 119307280507017) (lf 16644104312) (lf 119307280507017) (lf 119307280507017)) (lf 1548349) (lf 136903762026649) (lf 17114833137)) (node (node (lf 8265006124671624773776) (lf 126455112319016) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1597507) (lf 9371954918371161194702) (lf 3375401)) (node (node (lf 58826892337187) (lf 138552693194836) (lf 58826892337187) (lf 58826892337187)) (lf 8560262142083443753096) (lf 136905372803273) (lf 3318163)))) (node (node (node (node (lf 73733) (lf 3457387) (lf 73733) (lf 73733)) (node (lf 11611234469) (lf 126458870415456) (lf 11611234469) (lf 11611234469)) (lf 6241787981) (lf 62129722712109)) (node (node (lf 84672462880915) (lf 15033475168) (lf 84672462880915) (lf 84672462880915)) (lf 104465954168998) (lf 1540282755513507862) (lf 827477)) (node (node (lf 4093878299) (lf 14362484822) (lf 4093878299) (lf 4093878299)) (lf 35738356244527) (lf 68725987057755) (lf 3187075)) (node (node (lf 25841275035683) (lf 105565599039546) (lf 25841275035683) (lf 25841275035683)) (lf 954875284410613892) (lf 59930162274341) (lf 3277117))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 139653412798566) (lf 11879702695) (lf 11879702695)) (lf 7449731147) (lf 1135037413930401964)) (node (node (lf 47832447000599) (lf 10200743943) (lf 47832447000599) (lf 47832447000599)) (lf 11511308765289750265880) (lf 53332287348809) (lf 1925339)) (node (node (lf 4228112411) (lf 16912621692) (lf 4228112411) (lf 4228112411)) (lf 106115691372703) (lf 9298167940976811278492) (lf 3195149)) (node (node (lf 100617059360931) (lf 119859653066816) (lf 100617059360931) (lf 100617059360931)) (lf 118211393167559) (lf 130857387475110) (lf 3211591))) (node (node (node (lf 1679517) (lf 3359103) (lf 1679517) (lf 1679517)) (lf 62126769446957) (lf 62128917192783) (lf 69826438291503)) (node (node (lf 7895918115861830975622) (lf 14630469639) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288604825) (lf 119311441764553) (lf 210015244632158)) (node (node (lf 53328528793625) (lf 136349643374616) (lf 53328528793625) (lf 53328528793625)) (lf 11806208975238511067168) (lf 69825364418591) (lf 3408153)) (node (node (lf 92919941079177) (lf 131954818023496) (lf 92919941079177) (lf 92919941079177)) (lf 99135754527527676485861384) (lf 66527500738601) (lf 3424597))) (node (node (node (lf 927837191354318982) (lf 11275378728) (lf 927837191354318982) (lf 927837191354318982)) (lf 12349374612) (lf 1744981) (lf 62129722499121)) (node (node (lf 7969822190145161576584) (lf 17046757502) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723839311917) (lf 9150593986187843141784) (lf 17114800353)) (node (node (lf 1306066984232058915) (lf 138549740404776) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 1450199766641705027) (lf 9371954918370892693662) (lf 3522857)) (node (node (lf 96218878664867) (lf 14362116182) (lf 96218878664867) (lf 96218878664867)) (lf 58829979607107) (lf 1117024664621465800) (lf 3473761))))) (node (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (node (lf 837765199746654370) (lf 138552827412566) (lf 837765199746654370) (lf 837765199746654370)) (lf 120410282221763) (lf 61030211084363)) (node (node (lf 1187977) (lf 12885426181) (lf 1187977) (lf 1187977)) (lf 34638307581975) (lf 119311307415701) (lf 13577312605488510795824)) (node (node (lf 50029859659795) (lf 12214255633) (lf 50029859659795) (lf 50029859659795)) (lf 12685107373) (lf 1558297154291458074) (lf 16980517089)) (node (node (lf 1351717) (lf 116560447045686) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 12986944728738600517712) (lf 3359031))) (node (node (node (lf 1220741) (lf 3375473) (lf 1220741) (lf 1220741)) (node (lf 12684992677) (lf 139653010145376) (lf 12684992677) (lf 12684992677)) (lf 14027432133) (lf 62129722662989)) (node (node (lf 10537345173) (lf 15704342533) (lf 10537345173) (lf 10537345173)) (lf 1515577) (lf 122609976533143) (lf 16712016057)) (node (node (lf 10805813403) (lf 819217) (lf 10805813403) (lf 10805813403)) (lf 69823350956087) (lf 68725987057693) (lf 3260675)) (node (node (lf 56628540153895) (lf 123157785346106) (lf 56628540153895) (lf 56628540153895)) (lf 56629748359235) (lf 1612349146718330918) (lf 3408193))) (node (node (node (lf 6198790635083801870468) (lf 3473785) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040452267) (lf 136355548954736) (lf 16040452267) (lf 16040452267)) (lf 14966989007) (lf 62129856929839)) (node (node (lf 84023517546408279781031942) (lf 12214919222) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115288719529) (lf 66526426882073) (lf 8389501021)) (node (node (lf 12819112095) (lf 102264782405656) (lf 12819112095) (lf 12819112095)) (lf 140200551833775) (lf 53332690034719) (lf 3162383)) (node (node (lf 8486285992611741450374) (lf 131954281152576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127008023044291) (lf 57731273498665) (lf 3424585))) (node (node (node (lf 647185) (lf 3506559) (lf 647185) (lf 647185)) (lf 106114751766697) (lf 101553310987325458780586000) (lf 131407411994831)) (node (node (lf 48930482233367) (lf 1106020) (lf 48930482233367) (lf 48930482233367)) (lf 1531963) (lf 136903762043081) (lf 1720444884026638398)) (node (node (lf 53330676293657) (lf 105564391079976) (lf 53330676293657) (lf 53330676293657)) (lf 12953575601) (lf 140202833862871) (lf 3244315)) (node (node (lf 8560118009301034123428) (lf 119860995244116) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 128107132035269) (lf 66527500509225) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (node (lf 3288703019) (lf 126458467762266) (lf 3288703019) (lf 3288703019)) (lf 981897982156300482) (lf 1630362445917274154)) (node (node (lf 1204243) (lf 14227767301) (lf 1204243) (lf 1204243)) (lf 1396146674501730326) (lf 118761551593620) (lf 16175145169)) (node (node (lf 120407194837147) (lf 12885426193) (lf 120407194837147) (lf 120407194837147)) (lf 12953559197) (lf 14967087323) (lf 16712081601)) (node (node (lf 10773096719422698307588) (lf 12214632502) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 97926090784102505085681668) (lf 12986944727638820388896) (lf 3506487))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 16643981412) (lf 3288719399) (lf 3288719399)) (lf 15906611405) (lf 110016824881924623227781164)) (node (node (lf 7822122132367603810436) (lf 16644087928) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 31339772715033) (lf 999917878962077846) (lf 2089213)) (node (node (lf 12684894365) (lf 15704342545) (lf 12684894365) (lf 12684894365)) (lf 69823216705583) (lf 139103053766869) (lf 3449251)) (node (node (lf 56628540203047) (lf 131953878499386) (lf 56628540203047) (lf 56628540203047)) (lf 56630687948871) (lf 131407277777095) (lf 3522881))) (node (node (node (lf 368657) (lf 3219847) (lf 368657) (lf 368657)) (node (lf 8781505959783715651750) (lf 139654620758136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 16040714443) (lf 69826572574799)) (node (node (lf 100615985504407) (lf 12886007872) (lf 100615985504407) (lf 100615985504407)) (lf 136901614297241) (lf 48933972287513) (lf 2072813)) (node (node (lf 14966579355) (lf 117657945423896) (lf 14966579355) (lf 14966579355)) (lf 9371810785588751483038) (lf 69825498701903) (lf 3326223)) (node (node (lf 26940786663433) (lf 116561655005256) (lf 26940786663433) (lf 26940786663433)) (lf 8486466157489704943750) (lf 66527500755017) (lf 3162443))) (node (node (node (lf 1695889) (lf 1089543) (lf 1695889) (lf 1695889)) (lf 8855301943827497287824) (lf 132505178579145) (lf 9372026984762366017742)) (node (node (lf 84628054252200188107210760) (lf 16107044871) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1414164371881811994) (lf 123709622493337) (lf 17114718399)) (node (node (lf 123708011454617) (lf 119858042454056) (lf 123708011454617) (lf 123708011454617)) (lf 12953559201) (lf 122610245099679) (lf 3277089)) (node (node (lf 8560118009301034107016) (lf 128657088397396) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7969930299079227113608) (lf 136904835915977) (lf 3440987)))) (node (node (node (node (lf 1597603) (lf 3539303) (lf 1597603) (lf 1597603)) (node (lf 7315365933) (lf 138553095848026) (lf 7315365933) (lf 7315365933)) (lf 5167996997) (lf 62129722712165)) (node (node (lf 10134659219) (lf 14630469637) (lf 10134659219) (lf 10134659219)) (lf 105015777091735) (lf 52232775720983) (lf 991317)) (node (node (lf 981886983952629915) (lf 14227767313) (lf 981886983952629915) (lf 981886983952629915)) (lf 9298023808194401632412) (lf 1810525) (lf 1144052859925168320)) (node (node (lf 11611218085) (lf 136351656640566) (lf 11611218085) (lf 11611218085)) (lf 117111747289283) (lf 15101304993) (lf 3391803))) (node (node (node (lf 1122439) (lf 3277173) (lf 1122439) (lf 1122439)) (node (lf 7449600047) (lf 131956831289446) (lf 7449600047) (lf 7449600047)) (lf 6376005711) (lf 139104396091565)) (node (node (lf 47830433718291) (lf 17046741118) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023593) (lf 48934106603593) (lf 2089195)) (node (node (lf 14832607389) (lf 16643981329) (lf 14832607389) (lf 14832607389)) (lf 96111964126363120197550110) (lf 123709890928797) (lf 3383707)) (node (node (lf 100617059377319) (lf 109964048269376) (lf 100617059377319) (lf 100617059377319)) (lf 113812943986883) (lf 130857454854310) (lf 3260741))) (node (node (node (lf 1417361) (lf 3441021) (lf 1417361) (lf 1417361)) (lf 62126769446959) (lf 8781650092566125297862) (lf 69826438324303)) (node (node (lf 118209782145171) (lf 14228185172) (lf 118209782145171) (lf 118209782145171)) (lf 12416524441) (lf 66526963769369) (lf 16980484285)) (node (node (lf 8191210140627843104918) (lf 126454038577176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11806208975238779568176) (lf 69825364451407) (lf 3162391)) (node (node (lf 89464347826477860678582280) (lf 13422592072) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 99135754491495030974873608) (lf 62129454227529) (lf 3211601))) (node (node (node (lf 1433759) (lf 10200743941) (lf 1433759) (lf 1433759)) (lf 12684927125) (lf 8855446076609906966672) (lf 9372022478413690945710)) (node (node (lf 6789122479188201341064) (lf 16912449543) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738222026797) (lf 136904298930377) (lf 17114833121)) (node (node (lf 8265006124671490523280) (lf 128654135607336) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 4765294659) (lf 8265145767599913156766) (lf 3424553)) (node (node (lf 58827831877675) (lf 139652204838996) (lf 58827831877675) (lf 58827831877675)) (lf 1663051) (lf 136905372803241) (lf 3375457)))) (node (node (node (node (lf 172037) (lf 3506539) (lf 172037) (lf 172037)) (node (lf 12684992683) (lf 128657893703776) (lf 12684992683) (lf 12684992683)) (lf 7315529805) (lf 68726792478821)) (node (node (lf 1220629) (lf 819205) (lf 1220629) (lf 1220629)) (lf 104465954168982) (lf 1540279456911376406) (lf 1675407239156629588)) (node (node (lf 6241361947) (lf 14630469649) (lf 6241361947) (lf 6241361947)) (lf 35738356244511) (lf 53332555816989) (lf 3195139)) (node (node (lf 30239321546787) (lf 109963645616186) (lf 30239321546787) (lf 30239321546787)) (lf 954875284611965060) (lf 13134568226422339960868) (lf 3309885))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 131957099724906) (lf 12819243183) (lf 12819243183)) (lf 6375989319) (lf 1957999)) (node (node (lf 47830836371475) (lf 10201653272) (lf 47830836371475) (lf 47830836371475)) (lf 12953526455) (lf 66526963769431) (lf 1925307)) (node (node (lf 6375858207) (lf 17046683665) (lf 6375858207) (lf 6375858207)) (lf 140200686117047) (lf 1826911) (lf 3244301)) (node (node (lf 127005338427555) (lf 123158187999296) (lf 127005338427555) (lf 127005338427555)) (lf 127007486189767) (lf 1908841) (lf 3227975))) (node (node (node (lf 1679533) (lf 3383707) (lf 1679533) (lf 1679533)) (lf 62126769446953) (lf 53331750395977) (lf 132507192090855)) (node (node (lf 7896026202252887867526) (lf 14630838362) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 136902151184553) (lf 136903762043093) (lf 210015244632126)) (node (node (lf 53330676293663) (lf 138548666662936) (lf 53330676293663) (lf 53330676293663)) (lf 11806208974138999439392) (lf 123710025195735) (lf 3424537)) (node (node (lf 128104447402149) (lf 136352864600136) (lf 128104447402149) (lf 128104447402149)) (lf 119310502125765) (lf 57731139051561) (lf 3359063))) (node (node (node (lf 139273) (lf 12214255621) (lf 139273) (lf 139273)) (lf 12617810068) (lf 51132995510293) (lf 62129454063665)) (node (node (lf 7969822190145161560200) (lf 10200743953) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723839311901) (lf 1794139) (lf 17114800321)) (node (node (lf 11208532131) (lf 139649252048936) (lf 11208532131) (lf 11208532131)) (lf 13356277955) (lf 1843297) (lf 3457325)) (node (node (lf 102815948431523) (lf 126458199326806) (lf 102815948431523) (lf 102815948431523)) (lf 12175256455500821782594) (lf 1080992019110232232) (lf 3490145))))) (node (node (node (node (node (lf 1335429) (lf 3424613) (lf 1335429) (lf 1335429)) (node (lf 1053937981860438178) (lf 139652339056726) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 129206375243971) (lf 59930564976683)) (node (node (lf 1319057) (lf 12885991488) (lf 1319057) (lf 1319057)) (lf 11437260579666835849238) (lf 121510330671253) (lf 13577312605488242360368)) (node (node (lf 50031738740763) (lf 12215001142) (lf 50031738740763) (lf 50031738740763)) (lf 12685107357) (lf 12765570287955624935450) (lf 16980517057)) (node (node (lf 24741763391523) (lf 117659958689846) (lf 24741763391523) (lf 24741763391523)) (lf 55530236715075) (lf 12986944728738600517664) (lf 3408183))) (node (node (node (lf 1351813) (lf 3408241) (lf 1351813) (lf 1351813)) (node (lf 15906218149) (lf 15435874404) (lf 15906218149) (lf 15906218149)) (lf 14832771277) (lf 62129722662957)) (node (node (lf 117108525703317) (lf 16107044869) (lf 117108525703317) (lf 117108525703317)) (lf 35737953558569) (lf 122060287959238) (lf 16711884985)) (node (node (lf 10537361557) (lf 1187940) (lf 10537361557) (lf 10537361557)) (lf 69823350956079) (lf 105181121531399715324264476) (lf 3326211)) (node (node (lf 30239724199971) (lf 12483067962) (lf 30239724199971) (lf 30239724199971)) (lf 47834058006599) (lf 1612345848116068390) (lf 3440961))) (node (node (node (lf 7379382255801213173892) (lf 3506553) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819226791) (lf 138554572243056) (lf 12819226791) (lf 12819226791)) (lf 16040730831) (lf 69826572574823)) (node (node (lf 87421443301523) (lf 12482723847) (lf 87421443301523) (lf 87421443301523)) (lf 136902151184567) (lf 53332287332425) (lf 8389500989)) (node (node (lf 14966595743) (lf 105563317338136) (lf 14966595743) (lf 14966595743)) (lf 140200551833759) (lf 53332690001999) (lf 3211535)) (node (node (lf 8486322024707295297670) (lf 136352327729216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 127008023109831) (lf 66528037642343) (lf 3457353))) (node (node (node (lf 9961593105864873607174) (lf 3539327) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030833321) (lf 101553901283135817486237712) (lf 131407411994799)) (node (node (lf 48932092846103) (lf 15435874311) (lf 48932092846103) (lf 48932092846103)) (lf 34638710399019) (lf 136903762043033) (lf 2089199)) (node (node (lf 87045020344130017658339344) (lf 109962437656616) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12953575585) (lf 123710025162911) (lf 3277083)) (node (node (lf 8560081976655523119240) (lf 123159530176596) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 114912455598217) (lf 136905372803303) (lf 3539287)))) (node (node (node (node (lf 1597575) (lf 3424615) (lf 1597575) (lf 1597575)) (node (lf 4094042157) (lf 128657491050586) (lf 4094042157) (lf 4094042157)) (lf 1053955576194228418) (lf 1630363545428901930)) (node (node (lf 1543675923) (lf 14228168788) (lf 1543675923) (lf 1543675923)) (lf 11437260579666835849238) (lf 120960574849172) (lf 8892402629997261095088)) (node (node (lf 120407060603027) (lf 12886089792) (lf 120407060603027) (lf 120407060603027)) (lf 16980123837) (lf 14832853195) (lf 16711950529)) (node (node (lf 95119098552483) (lf 126456051843126) (lf 95119098552483) (lf 95119098552483)) (lf 97926681115943859833552900) (lf 15101321437) (lf 3522871))) (node (node (node (lf 188423) (lf 3506545) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 16912449636) (lf 4228259887) (lf 4228259887)) (lf 8707854109071898132676) (lf 132507057873101)) (node (node (lf 1237015) (lf 16912449541) (lf 1237015) (lf 1237015)) (lf 66524279136297) (lf 122060220711062) (lf 2072811)) (node (node (lf 14832378013) (lf 15704662122) (lf 14832378013) (lf 14832378013)) (lf 69823216705567) (lf 121510733455517) (lf 3482023)) (node (node (lf 96218610196643) (lf 136351925076026) (lf 96218610196643) (lf 96218610196643)) (lf 98530627489893313900199942) (lf 131407277777063) (lf 3547567))) (node (node (node (lf 630801) (lf 3375485) (lf 630801) (lf 630801)) (node (lf 1450033) (lf 139654889193596) (lf 1450033) (lf 1450033)) (lf 14966972615) (lf 69826572574767)) (node (node (lf 118208171548823) (lf 13422362631) (lf 118208171548823) (lf 118208171548823)) (lf 12953526441) (lf 66526426865689) (lf 2072797)) (node (node (lf 12819095703) (lf 119856968712216) (lf 12819095703) (lf 12819095703)) (lf 9371806279240076607646) (lf 69825498701855) (lf 3424531)) (node (node (lf 89464347826477860678582308) (lf 117661166649416) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1646665) (lf 66527500754985) (lf 3195211))) (node (node (node (lf 1302663) (lf 139269) (lf 1302663) (lf 1302663)) (lf 8855301943827363070096) (lf 132506252353737) (lf 9372026984762366017710)) (node (node (lf 84628054252200188107194376) (lf 16107233392) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1414164371814563866) (lf 136903762026697) (lf 17114587327)) (node (node (lf 7084274890716363292816) (lf 123156577386536) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12953460897) (lf 140202699579599) (lf 3522851)) (node (node (lf 1400875) (lf 131955623329876) (lf 1400875) (lf 1400875)) (lf 8560262138234951729288) (lf 136904835915945) (lf 3490139)))) (node (node (node (node (lf 873787397950718084) (lf 3359083) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 90673421238059478307651620) (lf 139652607492186) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7315497035) (lf 68727060930667)) (node (node (lf 10403094675) (lf 14630821978) (lf 10403094675) (lf 10403094675)) (lf 101717107859607) (lf 1540282755513507910) (lf 1024101)) (node (node (lf 981886983818403986) (lf 14228267092) (lf 981886983818403986) (lf 981886983818403986)) (lf 1564735) (lf 53332555817045) (lf 1144050660901912768)) (node (node (lf 774711505958748292) (lf 138550679928886) (lf 774711505958748292) (lf 774711505958748292)) (lf 117111747322053) (lf 8302034753247350751392) (lf 3506491))) (node (node (node (lf 1237127) (lf 3309941) (lf 1237127) (lf 1237127)) (node (lf 91277957943850287122169894) (lf 136354877866086) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 7449747535) (lf 1135039063399416012)) (node (node (lf 30238650343447) (lf 1105937) (lf 30238650343447) (lf 30238650343447)) (lf 66524816023577) (lf 66526426882133) (lf 2089179)) (node (node (lf 1302559) (lf 16644186232) (lf 1302559) (lf 1302559)) (lf 106115691405495) (lf 139103053717709) (lf 3178761)) (node (node (lf 127005338443943) (lf 116561118134336) (lf 127005338443943) (lf 127005338443943)) (lf 118210990497987) (lf 127558852591782) (lf 3342661))) (node (node (node (lf 1679505) (lf 3473789) (lf 1679505) (lf 1679505)) (lf 35737416605737) (lf 1712209) (lf 69826438324271)) (node (node (lf 118209782210711) (lf 14362001415) (lf 118209782210711) (lf 118209782210711)) (lf 16711622825) (lf 66526426767385) (lf 16980353213)) (node (node (lf 1318945) (lf 128653061865496) (lf 1318945) (lf 1318945)) (lf 11806208975238779568160) (lf 69825364451359) (lf 3227927)) (node (node (lf 89464347826477860678565896) (lf 126457259802696) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 99135754527523827993837576) (lf 62129454227497) (lf 3342673))) (node (node (node (lf 1695903) (lf 10201636888) (lf 1695903) (lf 1695903)) (lf 12617973924) (lf 8855446076609906933904) (lf 1974385)) (node (node (lf 7969714099905612644488) (lf 16912539772) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738222026781) (lf 136904298930329) (lf 17114833089)) (node (node (lf 1335331) (lf 131952670539816) (lf 1335331) (lf 1335331)) (lf 5033730115) (lf 9371954918371161194654) (lf 3457321)) (node (node (lf 58827831894059) (lf 119861129461846) (lf 58827831894059) (lf 58827831894059)) (lf 58829979623499) (lf 132506789159081) (lf 3408225)))) (node (node (node (node (lf 303109) (lf 3539307) (lf 303109) (lf 303109)) (node (lf 11879686309) (lf 131956428636256) (lf 11879686309) (lf 11879686309)) (lf 7315628109) (lf 59930565189709)) (node (node (lf 10182981046451145187332) (lf 1089636) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 101167352037526) (lf 12617996333166656798742) (lf 2039929)) (node (node (lf 4093911069) (lf 14630920282) (lf 4093911069) (lf 4093911069)) (lf 69823350956091) (lf 68725718605909) (lf 3219847)) (node (node (lf 56627600613411) (lf 116560715481146) (lf 56627600613411) (lf 56627600613411)) (lf 1630279) (lf 1892455) (lf 3277119))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040468655) (lf 136355146301546) (lf 16040468655) (lf 16040468655)) (lf 7449731143) (lf 62129856929895)) (node (node (lf 47832446984211) (lf 11274616839) (lf 47832446984211) (lf 47832446984211)) (lf 12416639145) (lf 53332287348761) (lf 1794235)) (node (node (lf 86441664369572614550798358) (lf 17046839422) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911309487) (lf 53332690034775) (lf 3260685)) (node (node (lf 127005875298467) (lf 12885721152) (lf 127005875298467) (lf 127005875298467)) (lf 127008023060679) (lf 62129454243941) (lf 3342663))) (node (node (node (lf 918828892453732484) (lf 3408255) (lf 918828892453732484) (lf 918828892453732484)) (lf 91880723694654925561987088) (lf 62127843418185) (lf 132507192058063)) (node (node (lf 7896026205551422750854) (lf 15033171975) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136902151184537) (lf 119311441764505) (lf 210015244501054)) (node (node (lf 35736342732825) (lf 139648178307096) (lf 35736342732825) (lf 35736342732825)) (lf 106115691421881) (lf 123710025195727) (lf 3473689)) (node (node (lf 128105521160359) (lf 138551887888456) (lf 128105521160359) (lf 128105521160359)) (lf 128106595147973) (lf 66528037642313) (lf 3408215))) (node (node (node (lf 270353) (lf 12214902838) (lf 270353) (lf 270353)) (lf 103366442385556) (lf 12544200349672429617172) (lf 13577312605488510992464)) (node (node (lf 1269787) (lf 10201735192) (lf 1269787) (lf 1269787)) (lf 11658900734477227884572) (lf 52233044189259) (lf 16980582641)) (node (node (lf 11476967587) (lf 102266795671606) (lf 11476967587) (lf 11476967587)) (lf 13624713411) (lf 53332690051161) (lf 3522863)) (node (node (lf 129204227498147) (lf 128657222615126) (lf 129204227498147) (lf 129204227498147)) (lf 12175328513094859710530) (lf 1117020816129196200) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p2223197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dd4450456b912200040578021003a006c39188b30df61bc444c88af02ca03bc3ad875d0e561cb43ec87f90ad62a0c446852108fd15ae29e856b0b0e146c44a472381ca0c5c057832515ae21f2256c6590db503964488001015e008400e801b01ca221438787030dfa1c3444c88af1166229c25684dd09ca223444486ef8a42118c23f87d90e561f0c3fb83d310d21612256c021003a006c377888908c61c8c446852108fe1f6439587c30fee0f4c2c2839f0a7a12b2391c4630042006c54184ab0a7a0e7c1e984950f811bbe5668a83151e14f422786df10b6218439a872d0ee61e2439186ef10f903964488001015e008400e801b01ca138c26e84e511322234444816501de1d6c3ae875f0e561cb439787d90ff21f1c23f8521115e1bfc45384630b160f4c434c53d154d03960008021003a006c07288b30df61be444c88a702ca03bc3ae875f0e5a1cbc3d387c706b6097443c8aa915da16f4190c88908c60f6a072c891000202bc072888d0642226438087bd8d3222ba3bdc2c30d550c8600e801b02ca03bc190875881cb224400080af01ca2a0a3bbc759092b1cd442d86de81cb14f400e801b0dbe216c39a8759159603ba000c0e5092a000455044cf8e661dea000c89101ce02bc000888509621c3c37e870d15b2133c44c88b3114e22244468a9b151e0eec54188a1073e14f43bac6470db6216c43087350e5a1dcc407872310fa2a242d48adb0b961aac16e88788e470b1c54e86ab03322b6a377ca89051116ae42187748acb1b7c55188028003000443e889101ce02bc58185650dde22ca2b2ca8d058612c435585bd0332007c00d8aaf10f2074c3b983218e6a216c55c86de800302dc44880e701ca12c4057886f000221a43bb8285064a0c8445985ab0aca1bec37c806711422264453874909a61c8c44487bd075e2bbc00f801b157a09740e88a790b4d1dde2588abf1166159437d86f91142226445384d311122bbc00f801b157a06943bb4abf8962007c00d8aaf10f22afc4508a9b11321c2c453825d06b61e8c3d387350e5a216c3ba8b0503ae178c4444abf955e21e40d28aff157e1c2c42d88a70e6a09743d1835a955f12c45768889113a134c55746358c6618d254bcb1107522a5c4094b138c8e168a588c5bd033206e42fc88a111120ea42d34adf95be2212587c6470b7e1692586c3a9092d2c2e19b829c961306e42da4af38a921b7a24ac0bb10fa02bc25884c5097e130c24a80e7115622644448b030e1e1c2c37d8885114e22cc36f885b0e6a1e8c579835a960f0efc2d94b03862e2b5a57bc6db15e32a8c3fa4aeb848e01ea3edc7db0b1a2ba639687f88ddf1bbc56b4437886e1b6a56dc01f003616f42fc8ada956b15742544565896215942588ab5095622641df8af6900b214c40246358c6a017a570ca690ee52a2654783bf1142069443c8af105ba1aaa3b0c7ff0ec1133e26784cb15112b6626984d715132b8444c45ab95d622ac57486f90df622bc453889909a6132c22d8889111a2a3c541839f077e14f42b588a1112a192428d85890b562a243fa4565911a132c266889911121594581477783a609743bb8ad906b52a6e26984cb15352c1655f86df114214f4581c3bf09592c0632885aa95ff2264265888d150614f436f8afd90c21cb43c4828895f70e5c2444af98f0a21743d14af789a62222578ca8b15e12bd6396884095e7097457746ef89621bbc2544af1914217e40d2887895df21e4576c5f915512bae26784d5111a2ad444c4ae98dea1bc444c84d511552b9e192828895432a844554adf8e062b7a572c39508060e0a571caa50dbd2b8638788aa95bf22bc56ec69711392b6e0e9887895b31cbc3d44ad785860a7256ac72f0eed2b4e1ca848895a305fc103485190a62142567c88d0d362272566c69911192b2e0b28a9f91322a7c44e4ac989ba1aaa563c2cb15812b16163886b151a2adc12381c502fa2b0e1b0827694ef29dc42d4ac183720a7a55fc70b0dba191c4534abd8b961be44534abb8a861b7a55cc53d09512ade15e829c956b13642b284a8956718f42da4ab1857e0a7a557c899153f1a5c54f4aad873e12aa555c64707b61b7455187c095530b5c3554aa7873e12ba552c83d1547217442d4aa18d26227254fc701115d1e4e39a8792953b21c443582c705420cec19c807a953722344448a99877e2a3a54bc3d70f931cc43e44a958fc2210c4304a9390761ef2548c6510db92a3e26d84aa951b0b0c14f4a8b877e13942554a8990ba202a543c0a309152a16185805e9507137425447cd8f9a212c3d94a7b88a229ea540c6150c1529fe0d985ef0b6d29f630e8608902f217440b4a7b849601ea53cc80b14ef21743b941ab818202fc0d54a7585121694539c78b102320b44084a7181760a2a537c1a505111d1e3a3873b80a21c7e38f873a94db18fc2d247198e32000a535c00300a21c64425873894d321743c24a679016168a532c32b0db9298e1df84a6881310241c141ab835606b4530c00300ce1c74426874694bf1d1c0334a5d81a212aa52dc0a9091929664c08a57856a258252aca5513f213444e74a55897a13044e94a5394a628b451b85bf1489294e5298a270b8e28aa529c5c10ba628d2264c9fb097a286225bca53096e278c25e89e6896f132425b89f894a727c450184b314412946349869513d1) (ReplayFast.packedGroup 6 0x175c5994bc586560bb25e1ca650dba2f0618f8980977f06fc151434b829e054c5414349869601d41a44bbd8ab61b7a5ddcb6314c92ee605d84c309392e3e5c786dc976f203c42188610db92ed607580e902ca25bc01f89d297670f2422184510d1d2ec629c853700bd2ebe2a3858b0866125a5d6c36906c20a6a5d5c15306992ea6231863f0b92185c33f4ba784f609dc09880ac974b1adc35f89b29747285c35c89a297430a9c5cfc31905112bae01c8aea973b0094014848c97371374245474590961d12207c37f081d2e6650984ef13a122e62f988b8972f097434448079086201a5cac8610ebb210c3ae4b8f971e218a3e2c8430f892e4e26d8a629723028c13c478f8f5e1e3a5c7c8110b452e361cf80af095d2e2e24b85a3171320443f148b98116021445c806d07e20fcc1c983cc970f2dec3d44b5b8d9e2d6a59ec4bb16792e1657a86a09707135c3504b818c8e24ca5bfc64116c62cba5bec8630d0e2dee416882a96f30c7c36e4b778c8e0ea45bac74b0db51d263a4806696e71abc4974b4d969a24da5b8caf10b0d2dbe0b285871083210435047fd8ffe1ff25b6c069117202a405180d88e6b1cd43fa4b6b810e021416c84f316b92da60b287dd16cf161c5b2c72b0fe92d8e33f885b90b62d8642e882496bf1a4449d4b5d815203f25adc93b0d2e249a5acc6ab16af0b1c38a4b55810e02140688b53859a03ea5a8c63f0b452d3e23184d10b092ab60578aac8e631cc43fe4b4d8d26249a437c0d110dd2d2e05482e28e5b203c39688610db52d260458085168f0efc2f684e507e12d1627286aa968705942c34b41834a169259fc4c7167b118c2c24b3b90c21e2642187889673218459bc843101d1cc658a8731105d2ba63f287ff0f1921065748840966b09740ea47dd8176126a39ac7350fba126a599c25d0d012cc6044808505962b2a597c6410db518ee31d868e965b0c5c36f4b2b837e16ea594c1bf0b6d15ae0b2856a964f1acc358890b123e2c9618f8aba8f5b219c1ab87338e661eb2591c3a9164319442d14b1f8a921b6a58ec69712752c6e0b2803f056603ba58cc2c304ed2c5e231867e962b118c3444b118ca21692582c2b90d412c0e349893695ff02ec577c31905152b7e28a8385091d2b7634d89168f0b1e1442e875895b71bfc499463b8dfe18ea56cc63d0b651c76426871c8e8f1d1c0334a678752118c33f882510ba299a39cc15d06460d6a38dc73900a11c6638d8718959f07d40fc85050a06040c08483fb07ee29aa370c31f0dc12b360be829704f52b2e0dc81ea958f19840de85b4958b0b1414d4abf945a19dc2ea8a53077e27723edc3c70fb52af600a83c50b6616dc33081c2955f10a41cd4a9b95362aac4b385d713a92aae2f185d512e12a9e4f085dd14612a6e54d8a2a9543222c2ee889e953f00fc0774a9d940e13744fa4a9b93b617744bb4a97952e275c2ee8972952f170c2e2896695131ab43588a4d0a86284a53cc30f04f121c61de85b290df137c255486986320d5a0d7c1af03d11f1e41687c68fb7197c2d947d9833216ea3e1c32b15e51ef60cc829e8f3f1cd43ee84968eeb15243adc3250dbd1d361d4854915e61d2e54a84968e5f210c3f0472b90ba1f72394c22504f51bbe12e81d6866b019c19a874b10461e7a21bc3a90b4510d621a843686870c0c13b400180022a82190c28506b5039603387290e99000607280bb10fa0004057834301c60c822b5c4630b150c861908ad7151a0c5c2b588850e1e1c0c37e870d113222bc45988a70a922bcc42d87350fea162c2c384630a422224277888c8ad70acc43c81b911422a7c18b8add115e1bfc37888a711661bbc44484ef159d0c8615286ab0b7a21ac010801b15ae2a3418b82470ad621e415988850e1e1bf43868361113222cc453827715e605f442d81c50e6a17b43e083208ad716f4010801b15da17bc4448a97114111fe405885d0f810d0e07280bb000202bc54f887d0686059456f4343803a006c07787590e6a216c1a188850dfa22cc5818af28687006c00e80ef0eba1cb43d387590e6a216c56b831706ae2bcc45986f1068622bc17c888081cb224400080af01ca038c2b584e309ba139444c888d111211fc44282a90e562c0c43e447f80420074381870d08fd1cae2b584e31132137444684e511121cbc45982a9056621f443c8ac70e562282397c021003a1bc437c847f915e229c29084630fb611fa395c6ef114e1bfc3de46ef8042006c23185c9155515ae010801d0ad6221438787030e1a226445788a70dde2234290847f0fb21cac3fb8ab90b0d1bbe2b58885054a008400d8a83095614f4355839f0b7a1bbc444846307ae162c391cae90f891bbe2f685f910f20ab4562887c8ad721c443582a9056621f443c8ad7151a06d425584a9089e054c03d43d386fa0f2a072c891000202bc010801d003603941e984e309ba13943538899111a22242b588850e061c3445786ef114d15ae18b8021003a006c0b280ef0eb61cac3ec847f0a4222bc37888b3064a0a7443e43d381ca224400080af0ad6221438188af159a1c3445386fd11661c0c457870f113221c4435802100362a0c255853d073e113c391888908c60f4c3e2872d0ff2161428a851b091222541be856d079601ec397887d03822a72397c32b0d7e2202391ca830956113c1cf853d077e)) (q (ReplayFast.packedGroup 6 0xdd41d94b7f8c2a118c5bf4c4988c6190433f4c479252239c3a34c458bca2752621c03f02ca03b2620c4df187f03442544c3d8e3630ee28c8c3988ba161261bc1510af130d6068829c986706945884c31947a118c4ec4c2f8ffa1612616c64715ee2cfa615cb65167930a654a86da984f1ccc4334c2587522e2a611c32b0515308642f86da983f11441e44c1d84ba2c5260dc2530d0d3066197832d0e8d085e0c582f504ae07d410b4a6b821229aa60bc46307b13056041807f0b15247e50c89fb0a7e282a3dac91f001e002c00687b4909b0974426476d8efe205c567860a842f188410b416782ce1c9c3b6400380061efa608cc11182628242a889f89827150c2a489f698232894503853f142d2a265448a20981f111422783f0981b0c6417c8354981725942eb89c49813118422d8746980f02ac1868278980b02ec24f4c039806258415c894298070ac415789409803264430e898c97ff289428d8a16848b0914124818297fb06f42dd4bfb8bd216ca225c44f08960e0a5fcc03b006e12aa5fbc95912aa2ea44a44bf5888a11da5f9c4c30fb92fc60b2858891e72e944794bc1863e0cac4c04ba58dbe23bc5e04b139486187451848fb91de264c597899091ef18fc30448f393361d6c4bf48cd919a28f430e8a2a91df0cac36f48e988c600fc1ec48e58ae6114c2bc807502a219cc2d684aa8aef009c012827a8ae715dc03b857291c301cc037857a91bb054406d48d991b2237426884d712a123764e984d512912366510895b09a6277246ac39707d922d61c983ec912f22d444b45e18bae17845164049810a0122468c8d112c20aa44a048d185660a9c4a148cd8c2e188c51448c9814e122a462ca1909aa254a460ca190a36282a45ec94f0176262245ac8b513f213144a84133891a04cc24448b781aa0a7245ac4bd09aa2532458c7b50a3620ca43dc01110f5225e5108a03097e256a449c03b007216ea434c2a505b20b0c4ac899302ca21a2441c5bf12e521ee051887784f609e4439c225032d21b6277886b8bda1aaa42ec319054e0d52429c16505660d72426c319054e06941448af906a9212e2df8b12802f22a400b48439126212a41dc88f108520e6443883a906f21fc41c4835916220da419c89b106920b64568832904722d441647ff9116208a3f7c8770ffd1fae45187ee8fd3227c3f547e590f61fa23e7c8830fc91ed644b87ce8f4321cc3da4035804600d2015c86d0055006600c87a080f708e45d2404980460122022c0230089011e0118046808301f40168040801f003c03d400d801a01ea005c00b00f5005e47780169097236400b484391aa005a41dc8cd002d20e64628016906f23dc00b483591c2005a419c8f3002d20b647d80169047234400b47ff917a005a3f7c8e9002d1fae47280168fd3230400b47e59192005a3e7c8dd002d1ed645b801680e301c400b406f80de005a01dc03b002d00e601c8016806b00d400b402b8056005a3d0c86b002d01ce0398016806f00dc00b40518f420142001c7a100051c9e41187268e4b208c39247b190461ed2390c83b0e411dc641d87708eaf20ec3ab475390761d4a3b4c84d0ed11ebe42687ce8eab212c3aa437b90860dea049c84301251e6642987ea8f2b214c3ca477f90ba1fa211bc7af046d05ee3d7817a827f1ebc09f477d8f5e1e623b1c7af0ec51d0e3ff87428e7f1ffc39f476f8ffe1fba3b5c7ff0fc9085e41682168d3b20d434e476990661a723a8c8390d391d3e41b869c86f71ec41bd42378efe08da10bc77d042d05ee3b7817a827f1dac09f47438ed204fa049c74f01251cfe3a8809280a31d0c028473d8e7a0142393c73f00a1000e39380028e4b1c9400147218e42000a55ec00f157906ae01781aa976700ec5d948b989de22e2130c08104c1059e03f8166831b007c0c640c5805e0312061c02f01850ebe01983ae876700cc1d943b180660ec21c6c02107190e3e010838e88cb020c232409f803a027a234c08308d1119e04184668083006c0204bed85a60d0a5d2c08917d92d562738b5487a700ec1e94b318bde2cc2557c029155d11de0458476879b00ec1e643c980760f221e5c03b0795012601a804888f3022c23c4471811611c223ac08b08e911ce0458472815b00940564269811209a2136c08904d909be044826e82df021c0b74045806a01120bac08702e9011e01a804682e3021c0b84a7b807629ea06cc03701b1036e01b80da81bb00dc06e41c38072070a06fc03701bd09ae044826a82e7021c0b941c78072071a0e2c03903890e6e014839a873300a41cc439d80520e720cbc027032d103e210840e97472e945d14bef898a1f725f6c21904d52fae42d86dc90372bc42c54819905a206a3a2c04301f918c642988188c5f18bc318805e80cf1d140334be987b20f6c1ba838e8fe7153c36f474180a21fcc3a04be78aa2125a5f2c51b13c920ae2318b63163d1c7e415882d0ff51c7638e800284bf097c028871f0f012f8e117822d05112f8630a89ec97bf0e7c2d94bdd90b61a025edc5150b0d2f6654a87dc97af13e43554bd58ca21b6a5e9c3b7094d2f463ac80ec8fc3210c3f0849a96c319fc405cb6110152f3e2fc8b44901f218432385bf101d2f362fc86aa9797102c1c1463990a2209a31bc63700ba18e23dcc84b0f712f260dc829a901f210c40785a4978f) (ReplayFast.packedGroup 6 0xdc435e823915a209da69cc2bd04f134de30a86089a6b25fc4d98c33135534be14f8029053904c613d8277026234ba699c2771a630c14183805e9a5f08a402f4d2d8bde2aa2695c2d705b201123b7c76f10c934a6125834f00ee19c2612c4c31849349e26e8488824b144c35f8141024a0442692c61907ee182268fc1b70b693446483800d0016003c41b402197262a640a880d8803f008400f859c9a0b21d447e87408fb318f43ec47ef91fe0034007800b0fdd33f667682890516069405d895499db29bc4fe4a8584b61d1a002c005150933860028cec98f700146704c65800a319262bc00518ad01c6002807091c30014470406f800a01ba01bc005006d01ce00280728073001401c4bf9800a2fe201dc0050075224e0028892976300145d8462f800a18ba5d3c005174d18d6002863480bf001402f4b9d88560e62550c5510db52a2e00284dd17f104a60948110915b001431e864711261faa454c27904fa0b5c0cb48a388c62eea44fc6930fd1226e2a48584911f02ec074488b8292036a2bbc551165d154e2f58b08804714fc24b40078172001a004c107063a04fa003c553093500160028009000e15dc44f802305863442443c0d705451ef605787bc90ff154424d482d8aa21b7a3e7c53f093511f634b883486d308f41354029848e0712013c6a50535009642887a48047227c0048007000a34440118025004e1a9c13d402386d2221c43f80250012001c002802700460c643e7827d061220d45ce8d048047008c152857680470da444380250012001c002802700461e243d3847d0051008e0048007000a008c416847d8012001c00286951a3d008e011887f05120a2c0578369110e00940048007000a009c13d82d705b21f943f781a50176228c4218a8b173a222c550888f08fa1c0467e447d807e13343d587fd0f4e1f143ae8009000e001444d816501de1a6441a86ff002e118c62a847d0b19008e1b48887004a00240038005004e008c014c8ad115209ec13e889b05b20bcc63d87ee804721fc14580af06d2221c01280230012001c002802704fa0bcc1ab815701ee1fbc0b2889b0012001c00286910d2a00a2454c369110e00940048007000a009c13d827d05ae0bcc3f2835504ba22a2691c25d1a43118c3434d1f973a20ea2acc4df09190e9e2ac83a7092d347632086dc9a37050c06f4d198bde1aaa2a3c54718dd345e38088349a2b070c2dd43338caa019a05bc333016e0a2a689c7270f350d7e13d835f04f90ff61bb83fc8183030424d4369804a009c13d836904f92ee61d48bb8805300a441a4d118d2620b23f9c32f0fe5047e1ad811f06a92dd62ac8b749a1f14fc59e4d0d90c21b7a685c5b30b6e19840e140cf819e05ca684c25d039d22a638588a89a0f1a8c2cb4d058d32223a42ec25d10b9340e1d48b509a0303f407c814302e533fe378883499fb1a6441a4cfb994e0d5a67cc14702e533de2a488f299eb13642454cf385b233c6054827899df11fc1ec4c9999320f62676c3110626017a237c46f07e133ae1be83cc99d302ec4af432385f2213217ec2fd02be0d72119c28b04660c8c0334ce78dc2216c5e3438d882a0e32419c923001a002c4194ce585860a6a09ec033027910f626e84a6827b1cec21e813d14bd08ce145823305192a166038a8499c70e5c6514ce1801a003c01b44ad8aaa12b266fc4ab089e0f4a66ec4d70986280a66dc08300fa0f6c4884cd98aaa1b6a66bc385194933562a889fa99a7114c33a4b758c9a0e9c5ba4cd18ba625c2667c0ed199b1d8c3f34ccb8e1e2432664c3df198f0df41cc4cc58a52122a661c6db165e191c5194cc18fa6119265fc08301021a1a196c32d0c9e1b72014c0250052223c2998490997b14cc2454cbb93822e4c4dc4a6389c2298a65cc5e70d5532de1598c7e8767134c1d94cb588c6134c6268c390b1614946474cb384b21a22658c2b302ca0d6a657c19f0b4932b62448cab86fe10841cc4ca9863e31ea653c73310010e8e1d18496994b02742474ca389b61222650c4df0915327e12c862b0d0132762de86aa9813020c6044c9b893e326639587c0992f17b4583486b89f221aa5a9c0d109ce2d4a64ac4e514c51dfe3bf87f499270c7c36f4c918b1630ec647c15b0e8d323628e8c8c824312ec2318b3d0242162a22fc45f0c3219fa646c1030a09322e01f83d68837162c20d858699130e1462a4c8783760a6a642c2ed0f2a1e921d9c03f07b20ecc1ed4c17806600b460b88ce99071c1c4e34c1b8c9e306a640c32f065a297a22cc459074e0f6263fc31f18fb0be463dc16506ad2f962908be498f304bc07e4c77801a1f9263ac00d105930e62918c3898e7023c24d4c718ca228da637c4590b15007604e8b9a80371374279894c8003007400d800101d50246048849a98db15643a584ac886b153421a4c6b8bd22c1a634c65114392bf650f864114392ae657e86dc840b060410247878f0e217c14586df015e2ae2633c9cb06322662632c1bf078e315a631c07d0102075a21ac4350b092d5648388ff16aa246a630c6471381317e5158641145131764e186411389316e340867f04a6302262cc0bb1281315e007800b0071315601f83da88c31894230867e98a719742d94c518c8229923bec77d10cd313e50d8647143d2cfe59f8958989b118c2698584989714f40578a828767))) (q (q (ReplayFast.packedGroup 6 0x16da6cac7031409080e101800c9b2705bc2cb4d9187ee1d1a5a5c277169609f26c7c33705350676153819d15cd173e6c789710b9e289a6c7c5c10bb625ca695ca210a2e284a029c0531a5504c602981309a67014c699400580a60012670c05319c131960298c64801b014c006400b80a6002a007c053001d2ec60298bb08c5f014c317463580a618d2022c0530089011e029804680bf014c02f4d8d877a16e26c5ca15105a293a6c4c0530a5e14ac02f4d878a7e2c326c2c0a9025f04bc2454d83856e13143504d7d815235f263ac053001e31d26c0c44f08a62caa6bfca49064a27125c7c6470b922e3a698c0531a6135f60298cf104f600146bdc2251af304d418a42298452089c13f4c7780a6003c63b4a7b80a60a7c2db8a7b0b6935de31c867e9aeb12a46b9c09501b12fb6192832b13922fb44d84d718916123c27483989adf014c298853500bd35b634d89f29ad71b8c6b4cb390b49359e19286e29acb204c3b584bb0a922c326b1c1a50ba2169a6b0c3a909862c0c5c4cb89093d103622483810819354606a82a29a97004c06d4c578292315a6a3c12b02dd344e1dd84a685230cac1484ac5836a2b12681c15d181133de0d981e899af138c2534c89838216d263dc44f15b531be4d68623134d315e04c811098930aa418c8c7c988f170c2df89da97cb014c0058c7a9703168c2e285bf12ed147e5f289e70a3e28225b9c199049e07925b7c1b5053520d6029800d001e002c41a439b87de0fc4212839a94f7053c53d4b5b808607b25a6c24915652d2606b84a89567014c5594b1d86a233da337c2a91aa1135626a8b1c8cdb19b403c866e966318fc69f48a19142311a58ec2b716dd151e25d854688b312ec22c4b038b92340a1c6c4d919790dde1bb838c840b090410247eb80a60034005800f0fd520e6029800d0016003c41c487190e22baa445c09911152bae029800b001e00344494add92f206e451b4adb80a62baa559c00d18ad249e1cf85a680a7014c493493f8eba16ac07687bd03a524ee3688714926f150c28d858483af00fc15981d69267118c2e4863f16c2340a497c549165d24ae25d8b0c9247152448dc49f152a2bca489c0d105820a7a487c5e31891242e17c885c920702a416a827a91ff0b3c13b48b983322aca17fc7c51912349a0bfc4bd0f9d022e0bf819680db344c17f406b815209f2034c1b10535015616a84f101521d12029c053127e1a4c6a5893680a72c0c029890f0d2e015202bcb390dc50156381893a80a7015c02a8b0300d62c0c02b8069123601541a886d9169a2b7426e82c300a624ac65c89330e2a19045b9405385861b643288adb125e1af4029406980da01a456e406d9606015402b806b966224ac56d8b1c80d32c0c45c8913169a248c5a488ff02ca1524249805700aa242c5ad863d06a21b6448182b3007e17742cd893300d224ac1d4879f0eb21f040778cd707ad01a65ad806b00d201b42f3808b0b660f241be80130d7a036c244834d0d4e0a722cdc5dd007e0acc0b2825d08c6162c3fc87fb0b561f145bd81d718aa166c58a48b989262c0c02a805715ba22e45b5c2c310d92d5606d8d2e96932dac581491789e632e2485cb4d1246242c24984bb097e12cc48988ff122e0b3443688b9925622e45c0490b89620a045a6892312362d542698913169224ac3238933083f17cc3bd4215842208541ae4089883e10742c640858a9a31ba02acb0300ae01542de80851236242c59889030bba244c2eb8933169a248c2a482c30d5621ac43684b10dfe23fc04489169217015c5a6892300aa021448d8549125617142df85c3120624cc48988b9122e12cc57684f90dfe23fc044c93b02ca14845b88b1e810b16f40448085121624dc2ed85c1120624ac15f8aca921716f416186ab09ca244c2e185dd12562cc4481405580aa0c7c6b0890a80ab1a4c49b80551256015c36e8861166e16940cc8d471ac31acc58e4d4786a21b640358069069a339202ac05700aa240c5988b0280ab351c58e405380d601a402a8053062a0d3413b829b1abf05f40cb4d4780ae072434989370db20d44035806900aa1acc1a682c3053606fc0cb86d104ed2c9e313871a920f0a9c2e281a50b4a20543c78ae68fc31f844304057963a241c02b8903064a2d344918b2710ce1ccc34989370dfe24cc12e8cb111fe2dae34d8b6b122d2b6e3238ada964f2d344918b2716392fae3208beb178d350e2a1875a80af2c0c02b8d46998f1b64043c69f0e2d015e33b8b4d06a21b6438b8add120e2d344918b6d1226118c02b891b0976331c47f84f305c2021a663c549064a059424a8b5f8fea162a02bcb5b00ae349c26e8b5f17352db62778aec969b2d346a1893696bf2db466384aa969b2d345af4d5d8aa22c326adc03f16692a1612a8a848ab702e42ad849a9ab30ca409f4d439a86249a6abc5e30ddf00fc15986ee9aab0bec1aa4d538c822de25a6c701169935461928a709a9f0c9c194833286a70d4c58a4d4d84f602545d341df8546077c14e463b8faa119a045c08b0112015402b863a9a971bc458e4d498cea1a3a6a3c9330dfe2c726a2c16516e1350e3808b1c9a83172458b4d3f8b923092043c087010a01a469c43318662193c3714d3d8e560e9a69dc1990b6d34e607e80fb012a037a568c0a9091508e619b82bd00b234e4093812b05e2) (ReplayFast.packedGroup 6 0x38f671b848b081e0dfc65580730bf238ee04a8d2e8b5f0ce45918df70bda32ac2898e37012e35c455985b10b5e115421284789c6f38dc2894e3996761b9271bc097091538d615e88769c670f7c1c98a8f012a01c2717ce2f1c4d36f619c856909ba002c6de88349c6315a4007800b17f138be3868df69c5712a42538be501aa0f0401d4e278d6e37fc5918421069a0d241258247021e389c38a855d1c5613ac716c48b151a2b4405180da9c5701e470885bb0bf638a61f483930916028c0384e1187be3842713cdff16461adc1a6810f00f20d2418b8e250e1637da712c53d0af638943898b9b0be617d42f3809d07a612ac05780d11c4e29044e48a4f147225ec511895d13be2a4415984d3172a2ed2713c697134e26fc51889711432254c70ece1d19252c8e03b8b22821f01e4207810f0a2538461be83c89ae32e6c27986a9053e2ac604c80da821f01d404b810f06c60d8413c410f9bfe01d404b848b048e092c35b84210692043c71245ff9482194451c410f80ea025c24584ed09b213ac1f4810f00260df406d85bb156217fa087c075012e01c46b8810f00ba0c547084e258d461c4a6b0c9d5131a28a451389fb1ac2254a711c9a70d2626ba710c2d504f1227e2af889e9a2b17bc68a4e1b8016005a44fc00f0016227c63a4e19834a29b26e4c703024f372434d86951459025e04b81269c23044462b80971562065c13e4dcb824a165a18ac05b00ba0c52210c6bf08412b8e0c9822a884310845918ae30019358605d8d608947128c1e44b2382a6052c28986bb081d2b8e35d86b70486091c03a8dff084200441c285bd081e2b8c59183e91b96060c0c28df30bf217cc3588dfb0a7a0c5c36f886110c6201c5bd8e11145e37c451589711c1e233434083391c2b09744df4e118b3a1a5c7084dfd86721c526f9c6b11bed372e6f9851296472b8c210840f0d6e01d46ff801500220e641e5805b0222144c6e58e150a7a1ac403a83170b7a386470d86df10c22cdc6fe8b229c3700442ae84dd173612ac0c881850d6216f42fe80a904e61c3406c8e1b0d2e269c51389bf145228644b889531c3f2a4470ecc27196d386e4ef8a41147225ec4e48a2312ba2a4426982b302ca00fc49f88609c331ac46fd4e15832217fa571c24b15c60f7c5fe4ae38842103c35b8247049601d46ff801500220c5c1c285bd0732016c6e58111030a144c358853d17fa0f242ae84a515c6179c5468dfb1c2a385e4668e11145d38562b2859d134e28ac4c68a2914322754451c64111452b8e3588ae303221802571c3170b7a17ac38983611bea0ce446c8ae31bdd384e10081829c23290430a8a469c1f25c45138a29131a2a44706cb391865382e36f86dd1bc2191c6f14e098e0235b26e5cdcb1ba3054c0a585129b97003456d82430305108635f8dcb0d6e10841f4839700ee01e41a78dd1069937ce093848a9ba3122c6c0ce070156064c02f4127824e044252aca5513ba280c25d8a20884301dc35f80790d6e0d3c1a6801500220c5c1cc805b00ba108408885130d761ac429e85691b0208246f9870d0bfa06c46e84df38b7a37cc36f8dbf10c22cdc3498df886cf0d9c2cb4e07861a381615e82769c07293c520872d1471372e35f807900ee1adc1a68dcb1c031c0c6b64dff8d6235b26e5c6b11b9534366868dfd966e1a5c6fc4dfb9bd6293a591c9df140a29045918a389bf328a44fd8a27164627526fbcdbf1b831a446e04ae395c636fa6fac2d119e12b8e6018ae30d4137ce5268691149d31c66388a3e9be328a43288a269bdf36b45264ded85ae36626eec9df1bba291a6f5c697146137a634b8a2a9bcf293c50285491445379634b8dcd9b9a27ea6f1ca1b0a9227f26f0ca491402152450f4ddf984e366a6eeca4f140a29045118a391aca2c0a6edca01149228d451e8dc51bb319445c54dd7949228d43968a3c97ef2fdc4ab4dc5946a0ea44ed4d6d9b8a35b45174dd5940615245104dd3899228b26e8c1910305373e320882a9b9b152450c4dcb9b8a37045254dc993d21a4c4f84dc794061a4c4fd4dc58d2e1a644f44dc39b8637144a584bf13cd371625984b912a1370e4fc89e3099625326e0c693145d36fe5168697149536f63488c749b77351c2cb4db9906a36de34b87e8904700344114cf7832233da6dac429061936ce29f84bd092d137e26f8ad09b63137c2ac80a9091610a45d88ce11b5f065413f455981521562681cd0306b529ae0818a6a9b3f25ec474c95d148e23a4511488783820a8c44384a517f9344e26d8d129b1b16442c784888cd319a46c64d51878a00ea443c887054635446cf8dab006d221e1a3888690870f1c19d8339108536b63498a309b570f142dd4da9858a2b02411c00b001e208a6d3c33b15b60af419c8be5053d210e00688429b4b199c3328be48ee31dc439e4da3857e2f22421c3c5078e002c01d4737801e002c0068842818b0afc560408f811e0312201c40308aa10941c140418e6e01025e9cbe501aa06ec5e98036974f07ac0f4821f04d52dbe15f8b6e815b2e9c0568059032d09a610f82689b4313b46b7848a9b3f19a43358be48667195c199430d861a0c2c02f4d9d8bf213bc16586aa9b2b36544a382ab1285365615b82b113012c464fd86971b291cb6328872d1621366e12e8cb09b33064413b4d978d2e27ea60fc5b5183e)) (q (ReplayFast.packedGroup 6 0x2b8e5818b551c8e23cc3288de283bf0f7c6f98d6d0d6e00a457181de962303c41b841df99560e6402d84290e2a1a8c2fe848b15a21aec0ef8e8b1bf637746f48b111c22358634b8d609c231524662c69714312b8e6628d6d072e37cc2fc82d3061a21ec57184871b1209fc0c9847c95c733146b68397061a37cc16983e907be00a42458ad10156017c13b821b043e0dc45718170998b1adc1ef8714955f28e45178a4712f627244cb88938c8e241a1f2ce87149d0f7e6f98d6d0d6e00a41c285bd155e13ac1ef85ed0bce17bc6558399084a38ec746855f1c220f9222ac6a50883070414d43e589d6331435d8e3b0abe1584558853d1c2e3a44051870f112601c431e8245030a37ec479886110c6201c5bd859d1cb628aa1efcdf30e1637cc6b684eb198a2abc1ef8cab073217f42128e3b0abe158408780a30e1e01c418a8dec87bf37cc3878df31ada13ac66280a3155e2b442fc83e507be1adc01485bd0d4a37ec35d866d1bfa110422a8e3b0a7a158436d8e45160721845918b3716061a5c4c6832b1c1d3a4602e82c319ca1c3c6af831504ed3a3e6e28a009d1b157471d4dbb9646293a288c077012d1106207851100ee11046dd4e8b913e15b42b48d73079612aa744c47300ee111471b4e87936628ec524897d13960c8c4cc489f913e12a2742c697144d3a0e34b89a69d03270418c898e9cff269c73ec69b133d1dc63b88a049cf7191c5bc4ba1834a2e8271ecc2716f131866498c610db52c8e5918b391c7938be50d89a51c5e26f266ec9ab148228744e18975196e255a260c4c119ba13144e74e79933a0c7c4da4e7789da2b42738c6df1c5219447384e498c2e1a0247fc30d11fd23ee47d8e4913552e165c288608133026401b4e758f9220ba633cc67136539ce4d889a50a42267a738c9a9063e2702736c1511cd939be192899a9bab37545264e6d8292144a729ce530db5392659789ac96ab39245bc8b551349318663089c49cd70afc13b4e69943610dc4e94e6793fa1f744aa4e6593fe1f744ab42118d0e084433f4e639342261c4dc83190b2139864c18b0d131d397e4f589e313ce24ac4e64e5d982a24823b8c9f90a42278a0c6c7710319395e72b89849cb716743408e159c2a25c272cc095006d395e18c89b685c70b8c43b4e55934e29944c64e539ca6191c4c988ef1359394e4d488ef131d36de0068db69ca3063c0c14e4f80ea19ca6e5c19504ed2ff634b898c83bf077c15f829b03ba06c401c80950901224e4498bfd1b9615842af800c9c9b0e5c6704e4b93360c944bf4ae38156028c186805f15c601ba724c9cb13722c7c4de4e4793fe28747148af29c8b0a7414d803703762f92721cc27195139063498e32898325342608948990f15a42b684ab116e2f946438bf89c7f26c419589969a3703f443d8d1b01f138f64d88a391482265c3288a649c77144c2cb81411c6d38ce4d3831f137d38c64d8831f139138be3288b789c5326ac18f89c2955f14a45574e27863226fa6fecdfd0c8e19045194dfd946a194451e4dbd85a609e222ac55f08a934d621e8d35095500a635f80289b3f17cc1cc4d358ad22f92694c14f17c933b64c8861713252d5658f89a08a5f08f40f14481857e09ea1b1c9a1017625121afc2c104f500a635d80288297053c0a5809b00dd043e0068cec8053043c28686b7021e37fc29684870a5210a41af80290be61c5416980f7861a09e2014c35f01ee043c2148cc91bfe120435b84a70a5a121c29483170b7a0e6400a80290e2a0d8c6fd8ddd1c161a5c4308b371bf10d8e2f78e351a523452014c5f50bce00a4386834d0692053c546435f821e37fc123c52d1bed03de0878429199237fc29784810d6e129c2968d89090e14a403a824b048e0d8c0098015072616ec6fb80f70e1a17f40ca835e81ef0d240b987150bea012435280f716a90d8e0878dff0a5210a435b8d890a5a0e646fb85f30bf237f41a4823d04860d841b1822b032621ec0384d0d9a6209f223ec47d0fd1043e35d810e99db002c6dc42b1931a0ac44a94c5796722a42619c2bd000a09da591ca41132e28e4619897a960726a469a896295870b1c5614aeb88f21152558c67115d523864d486471359227e62b85128e23025c2894591930e33b44b5442196722c82000c00110e90d9e6cf89de869f290c30b8a48852b26e44da89c11606271207bc0f7052a03f2087c6bf0d6237fc59184210d6e389c7178367069e091c11e810f0e221c3c7148601059e1644568848b008e028c05581e300e206541ca805e8e232c8c1b3834f00f215ec3888b9b1c660d3c03c857b09ba2e6c44f83d3095635cc1b08cf2913f13742d7cad1091635cc0518d5109550d9e591833906ce16bc387889e8b5f0d9c29e8b23062e0e142de85af11c20fa42428df7058e2ac42f78ddd1a1a37aa558ce171bf61b7c4308863100e2dec5588da9830a09ea470c367164616bc29e83851bee0b1c24583611b5236f41c985f91c7623826dec5fd1c5a077413b4da99c2e0c5c2de85ed0bde37ec36f886110c6201c5bd8ab1030a09da558c59d0bf7275451489711432243c51545af867236f4718436786722c8c2d7870f1ae20d9c1f484ed0c0232ac2898ab11b5217ea1b3cb231c6e103c22083669ae3136471545af964616bc6fb82c71c7a0fa424285fd1956144c6b881dd04f5) (ReplayFast.packedGroup 6 0x386e0e28ce498671aec31b80291dc616f42fe8e1b18663772771c52909d6122270dce1b1867349c2958d890e2a06546194e1b8d2e3a42706c00d1c35345651e89771326383468a4cef99de168a770ce5910ed3b0e0058ec29dbf061404e827a88431aec2104edb95f22e8268dc0a905b213cc68d4a9182fa00e2210c4210d47289c34b8a38884337cc38686a31db617cc2de84211362293c52089df0bfe27245bc8861166e2c8421b839f094e2812210cdf30e1a3b6c2f985bd1ada37ac548869713aa10841d489fa952310f41cf8697084328a42108a291c662a4276ec01301b137c66f88a309db71be46f94005800a372a31cc2f9166618e43654817902e209276cc9ad12c62ccc4cd4ed7946a3b564e28993174225da769ca33138626445d089749da328740b289569d9f27f431f8a009d9b18fc69b4ecb832a39aa764c145029e03ea07bc2cf01ed3b1e13283709d8b169c409876b16193b0e006800f0fd13b06247887704f6064c6c44ebf9392288c4cb8a0512ba0594447409780b2025a75ec0cb006d3aee4088b7b0c96169411686809d7321843c4866e8f5b1eb45484eb78e12271a110c2250442078a75ac5491acd3ace3188d369d630e142ce46d58daa10ba2b4cc3f122630d42b4856d15b508a61148d889d5f0c146c44db58ab2336c6da8df49cf7291c4e48e7b13613ab6095812d04f13aae34b8a0499b713c45684833801e20ca1c5c9150716336a754c7051441320e18f8c829d4f020c03f858c860b0c146e545898faa162232cc659075a168a752cc271925162652f846702ba1622751c07f01020d6a63bc00b18ed3a8621985a29d3f11b42174e9d815e03a2722c2bd07760edc6d388b71c893a5e0d1865b0b493a2601980310b4d355612b8d548117086c0454e259b4e0a72707c2b5056e25026cfc0a3091d358651e8a1d186219fa69acb39168134564d68a651325321e40c886298eb13c452d4469819200da04bc0ab012d106607287d707ae0f6420c8468971337f436e4b579d2e2932588c9df075228121cec3170db9025e6c4848e80af002c63a4029805210a402b80970bda179c2f7839d0732121c2968529002a2b8c581c2d310ed2b8e35b871480af1ac402b43df87be28c202bc0571ad923fe5e08c668d1b25ac4fe8b41130d077e4f384631399015e35b805700523624243868d0d7e077c1c985fd05ae065413d468d80ae00a4294852d090e1a3421485bd0bea367c6648015087a1aec35f870d1bf621dc1618ae2915318744df439d8bda0e72346c50d005116be4bb8a35132606946eb455f9bd2291a1bfc97113aa321c50c42a3886e0ea45c442478d4a0dc2092c6971d22289a086c99d12ce275c4c18ba11369025e0938057848e00a60148e0f1be61aec35880571ada0a8c1bf86b7002a1afc2898013024a0df41c983950abe16bc04b810d00be065447f87148b5f17f42d7807700ea39b43388d1516ae0a722d7c6a31c6d157e2758e890b2d0a8e6b685e70bea0dfc35b80150d7e004c092837d0b7a10f42af870d1bf6044403a8e6d038a0a8c571456189e62b42088c513012f044404b812900b222a22afc4eb0d19015e35b86bf1606383c35d8df30052015c6b6445585a609da02bc55f00ea01e41be801500260e4c1ca80570af613745cd84ab08aa1c54186807505ba2b141318b1101b1115626e80750bfa16bc0e08ce480af157c1c9853d0b7a15743878dfb08aa17bc02b8e7716de358222acdfb1c2e14f42fe8e2508aa219c3998561148225ec71889c9145e2fac52345618d2e269c4b88a2b137e242c4c6455f9ada157c1be837f002a004c1c983950e2a34d42b0805f1d3a065447f4e9d9a6a23242fe8d15058e0a743518ad10d5134d62b684dd1a69158646485611a2a17f41678c069193114c3384561858e0a7435188c90d51157e2af8561001d0a5614a89c29c4b3a2c22a8d7e960737cc37f8d6d1be600a4707801506fe1aec74e86bf0e1a179c2fa853d0b7a1adc6fd8b0319ca2b5c0e28e6d00f2389471986971c612c0e6fd8b0311e53a763858df280af29044ef8a39140a38c43288057086d3a6e15f82788d1b1a342cb4e279c4e269a738ce710db53a661d484b5171535fe36f8e93165e35fa74bc995064a271a74ac9bf0eb6263252cca5905560abc4b24e9393861d6c4c84b7d96fa1b6a748c9fb13aa28c46fc8d6514313a366b284369d1737f436d4e8793220c944e14e5b965e19045ee4e3b889e114c2dd4e13948e19045274d7f9afe264a708c9c1064a263a707c6bf03bd373e4c689bf064a383a6b0cd611bd12ac61818df4914726fc30e89c28bf7384c00641df8d62077a1efce331c1d0f56518869b13e9077e35b8df3005235b41ef81df0bda32ac1cc805b0852179c2f783850b7a1a8c2458ad101461aec70b88a3113e15b42b48bf90a7a2ac40de8ce501b212ac1cf8dfb11f621842fd87c513be291c4bd895d1446118c01f83d48bf7218c5bd86970bf5321e4878a289147122c35d8e1701462b446fd86a915ae321c4d889df148e265c52088a31445321e34b8a19145627544fd8dcf14511aa673680da83bf0f7c6f98d6d0d6e00a40ef85f31b3e17d4386842900ba016c6558315190e12143548278990f33cc24580a31c22227c2b68569079612ac06c82c3190d384635d85bd0d4a37ec13b8d5f19ca)))) (q (q (q (ReplayFast.packedGroup 6 0x27527ddc0a904fd3ee63568df69f6f177c4ea4fb58baa28b27d9ca4712f62ccc4e44fb1948e290469b8a2e9d87262c5cf89bc80af3b0c34980569f5f10240074fad947e28b430e8a4a9f5717642ed89669f531a4c4df4fa7813a3e827d2c16512a53e8e1c085b29f433c8c34b8f8e95f3288c4cb8a0512f626c44ae831915f2366a7cfc3c90b653e5e5238f97138934e60978d389f3b06e45d34bd397a63392675cceb08e904be0b9812b025d3e6e34b89d4845313cc56880a905b208a427982d914b600a43554f999e4627227cbc9591326287c50089ad1f2b2be46244f919c2e3e4451c4f9396ca162a182c2d706093e465238f17145d3cd64e28f351385202e4058d229f1f28644a9898d134e1e144fd4f35938226f479a89b89a3f199c68f4f8d83720b2c53d8bc89f1726744d685e312c502b605688769f133d2c4e14f87939225ec4ef8a230b3625727c2c2d910d50f8e16b83e29f073ab40b94f0f9e1e3e0634d8ec29eff2b1c0064f7d93920c944cb444f889e114c2d94f7b847e08ec2da4f6b9ed627ba7baca4f1eea265a7bcc9db0c8227627bbcc5f14613dd64e483251ec93dce16f886a990f182464386dc9ee300e401d85b688130f0c2044f6f939e274c4ed892f13b109262db85b3049219c27b6c69910693dae32089ec95fb2bf45124eb58a923ad21f1c6ab07c607aa75ac74b1d692d362db8b4d0b6529fe2f783c914fe3daa224c44d089216ca228c5b508a216da7b5c3c9007216da7b4c8eb12b93d9e2e58b329ecb293c5178a47139225ec5f58a409ec710142174e91864a06943238ab8952f2a5c4ea8e91144d22a66008e87064a22a27b0c697136123ae34b8952914b28e44bd8997034a380a3a3c8a511d624b43a34f5f913a238c4928746895f00ec01b84ae9e8b03441668f4518693d760da81ea9eb7293c7768f59967623ca775c9a51dd626f2776c9b11dda2722749c5f51df138467498e110dbd3d5e7ab89cd099625227abc4c709a6252a749cbd51d251a2e34581ea88eb0fc41f7842508e93b5e76b89ac9eab26fc4c68ba112e1241e4cd8963134e241c4bf4f538bfa3bf2737c28b184639ba77cc2e11df13b4676889c29ea30ca46044f4d9e9a2a327a7c99d1a46258a7a6cadb15ad3bbe7778a3512e6178c4eb4ed1943a3b44618858a9dff3bfc4c24f4b943a28f44ec89570b3625d262bcc5716413d2651a89730c2a2f1a7a3c6c30e293d1656d829e9e8700dc01c829e9e8328c42108b1e9e73293c2ff8f389e7f1a5c5234f17939229044cb897b0c7e3c5a79ec9bd1432287c50e8beb12dd3cee5138a2b146225c42e58dce9e7328e44e48a2f149e25ec48389969e6f0b5c2fc8ba69e6b24cc4da4f3390162cca690c5c91a413cc636d8a4e9e5f118c542868687570eac2d14041808203b233dc54b0b1508be3408b8706b904e6117867b14be04e42c54f2d817a1c820b0c1610b0d3cae0ae858a978317e45e04bd78be62f5a6dbc00b001e36da794cbfd132d3c9e3808f259d0626c2755ceab13f53c8e34b89be911f07b40f4823b038d1e160b282a915fe1e144474f218d62293a78fc9651b62260278ec953131a3c6e3ee8ae915fd3c660cc8ce49e2f16fc5e3880b16813c5627c8aec9e1f002c0078f0e9e271bc44d84f118de228123ffc00b001e00343ff4f0f801a20ea786c63f13d93c2e3838a44886b0d4421a4e0b8db2382a5e9c0d717a5166e269859a910f0d144434e198b8610da6d8c5cb1c3119ae3358c8898eb0b546d843078cee31d211cc3070471316e65f8c5a9aff1b646bf4b558db22d523a6c4bb0e9931b61d68c6c9d7716fc75d410f801e043a443c66b110d3a5e2e28e96963b0b9458e4569858215a263ac59f18e9361e25d8d8698cb070463248ff85ca23fa562c33915893c2615e8a7889831a7c26044a3889e128a1fec41507f9192e39d871b14be192c38c4b5b85b62d6a783c07f01020d72325c64b1e0b06a42d24f038a922f52780c26106b13bfe34d898c9dfb0b6477c4e679cce263a77dc9e3136e252c57f89849df3139c3554ef78d3628c268aca491a2a28d277ac6ff1ad93bce3788d6c9de32cec6114eef9dde17442e489769ddf276c2e589669ddb265c5d0897a9dd7262c5d0896e9dd32a543e1459193fa28044b585cb0b21395e4a38319128531f672b8985136e252c15489e713c626dc4c2894b18fa2be657c8aff85522bfa773c14302dd3b966628a2297830b84355445d92fa308c4b0443582ca2f043d387f910c232a41ad84350b1a1fcc5e182f505ee08c422e87469d2317444b840058d620012727c69b13dd34566fe8d149b7728745f5c61517d530ce4df869b136d1a364f785af8d3628aa002c0050d4516463468a730b21143e014848888fb291c3238a4e884328ac3238a3087bf01dc72740058d6e37cc1ef82d70bf235b421085bd0d7618dc0148ee308fa349c2958d89000a1c5223ece910d2e37721efc6b71ada37cc21085fd09de30cc2de86bb0c6e00a47718489091a028c1ef82d31b7614ac1ef830d1b12143c13b819308fa0e0c1cf83b70b5e31d42d1881110c61a5c72ace5514610f7e6fd83df0d2e2aba63acdfd0c7e290a2d7cde10b5d30ce6f98d6d08421adc16186bb0c6e00a47718c3309de367463a8489091a21ec29587151b0234bc77280db1c8a10f2772c0750676) (ReplayFast.packedGroup 6 0xf0c02e8227091e11c404e8b5b0c7a3b9469589c9132e293c75a8a049a5713cc26e8ee50d3e146c6958c11117934ae25884f309ba393a5d9cc1f1abe05f410f82271766342a353cef509de13742f386a71a5609d411288771abe005460f4d2b8e1a1c2c77a86ff096213cc26e86a704f602746958ee50a3639547278c109cab137427984b10d3e22f4727c6bf1f41392e4af8785136522f650b8989129e26ec6a782a9117934ae4ae89c9132e293c1548d2a917b12c45cc8a1713ee253c4dd896d117a00fc24a816517a1319e3e28c5496e32dc46a148ff98ce23fc7254dc98f1221842bd4c019802265a589cb13149d37165058a150c3a283a6a7c989064a26ea695c99717da379c3bb8ebe968725344fc8b43137133a652789cb144a26645038fdb12bd337e17c86ca829712140a54bc38e162ee637f8ee496b716d43478f7b03851ece2fa8aa887a713341e980771ae510fe527847d0db505063d987b700ce014421f8210825b04b40a08172964f34c41cb855895b7262c2a18988895f13742578aa895831e8c55187a70f1223cc6258e6e879b12ac25381510799111e2238d7294db26b44d3884b135115ee5e18e4b0db912be63a84ae8aeb145469344af895e1b3c69344af8bde1a942fc84cd095e15d45d886d71b9515d626e86f10e0617e435285ef099a035406b8575094e1c045cd80ab0af633843a2cdcb00bd15ee215839500521acc7a1857900d201e45d5457586fa0f4c01d807900d21acc1a6451f8e5a38a46b544cd89ba337c54144af89ba0f34223c07702a20f4c21e43cd9ae6036424580130a6e0e621dec0bb097e1f3a1dbc625164d0ed63978bb887373c6c4cc4391802a05f460f436f88f613cc6748a9c82c314740b042db88c610cc2c1872f0a3a146454088f702f208341bc85010e761cf460487bb0e420ebc6398fb683d734ac4f8416b93d2282c28b8a1881ef147c50a8a230a2e27ca078cf5713a613344a840df859a33cc05484f312061aac0ee81e105362eb406f80fc81973cfc07b8a3d0a7e05ac06586f10e0629244e281eb10c21cbc0788e4f04cb33cc05486d719c2098e1cb849083d7324c35e89ac82d7032c0b541af8bde3e320b5cf1513b60b343558d190b7a1bc451a8dc5149207ac3f1874d10220c5c78c85a681ef0b3429f84930c06032c35585bd0d2e291c37880f712ee3c5468c89db0976376a07bc26301960b3440286ab0b7a1a5c52381af01ee167434d838513de33cc05486d7092103de13180cb059a1aac2de8697148e1bc4381879902d606140c5827701ee1044670426384c629243788f3e84c7217c3ef86030a7e1b7c74583171f0a2b5c4ed80af0976126a0f5c2cd1e2a276c6c384bb146a1f3c0f4c0af158105ae29f816a835f180c70b861f0c4214fc3cc80cb0e061bc407b816b991a05a635989ac81ef29244e282c30a7e229c47689310392180c38d873d01ee3e14078872f10c21b7c6a786da81ef292429f88a711da24c47458dfd1bae28d443088670332067c0d18b3705360a7c32c83ab062e02bc033872102ba041409f40f1858615f402489db09761f3c0578ad701f6037e7648f82819713cc72740c79eee395202acfe100aa010c16d80f90152031c6b640c98aea1adc2bd40c780860b6c02a80f901523722050ca45146e29b451f40559fc20154054848d19b610a407b405580aa17e4093405581423f840b4805515da049a050c0c71fc20b6c02180a10e8a05ac0658be507760ed40f480110192071c1b781ea81973f840b580c705b6010c1318b5b03d606440da83cd01960edc25284ae8143031c7f082db008602a405080a501e206bc72c826507de0ed41db8be501be098c7ae41af802a06440d7800d03d20eec1cd42659cb20e44186805f04ca2b6a063cfe105b6010c2f881b7018e2f941de816b07e202842238b09160e037a063c5f105b6010c67b8fe1018e053c0b4806f0e8a0ee405283f107de10941868ec700bd06de0db826303d53f8627c84f1024d2b6e56d81eb06e20a640e34adb80f201d413181eb15b60dc20b5c2db00861d141f883ef02d610941868daf00bd0f360e3807900ea0f320f4c03701be06440d881e8879b0f3400980de9fbf2f240dc8a7a8637094418d8cb09fbb0b4c6034d8581560b642798d8501f93f6e2be8493142e304428d8b68999b02745d180e9199a1f3a7dfc6b713450ff61fe8fbe9fb31a4c4c643db95a2225a01ec03d07b53f5e3498a2a9fa70aa44ad4e0d801e38324c2c9650572251a012c9f3133e26144f7896905f2242c01286ca804f06fc0138b289017202c5a04eeb9fa6297a681ceeb1435086e08f8d02840f086c1034fd584b6186c3404fd3823e3f4a7dbc0bd0125389e713898c9f6b05944a445db99a229142ed8a2a99a3178466889788bb3152c5228a2b0bb2276a2a5c54b1f6a27722e9c9a513160c644de454b8ba63eda060c54b0181295e1558a5688bf117c7974fd39d462a1439d82f506a93f4617a873a9f9f1bf441c4d1f8bde347a7e6c5c113ae3f2e2ec8a2698fb267c63e89f29817302c4df4fc98de2385a7e3c1df13dd3f160dc86688bb7176c4bb4fc3945628644a989711c2a214c4df4fc18b4628e27dfca41148e23dc51c4f8f9f1e26fa3e6c15b18110ff61bb87cd07f93ef64ce89a71c3226822e6c9f91c3228622e0c5c10b9a)) (q (ReplayFast.packedGroup 6 0x1f6e00e80ee8d4f247435b893c8cbb152429f89990d6e2622317ca5709a21a822d0cc2f10c915b612e85c908c600fc0b2858d0ff21fec2d587c516f62cd41ec85a11a41148632384a38b923a32224c4f31b0a08a42ac8ad1081f10a429d43c996261adc6e2405980b214ea102c3bd12a5024e37f80931ad9070e17b8fd08223293c2a18a1481271bfc3858ee50126245c65c84dd0dfe1be4385870d022230446f384fd1b2e15244e5899912be14842b64111812632e426e891709621bfc37c80390e161c3408881cd038637aa0e6c20512b9070e386870b00721be437f8cb90962245c26e8093022207342c381c310c20e4639783818d2e126c4a980bb1319070e4798af303861afc6a741c39f32350c0e141cd8e1a1fd455186971d29044650389b9130e2d0c056caf10eb5024e05686ff0e163b9434f85e70e1a1c2c01c8cb90df21bfc48b886d09ba04440498c1109620e044fd89b912d6006c4e78b43056600fc0b285dd03990e0638686ff1f321a7c2f3870d0e1600e465c86f90dfe245c43684dd0222024c60884b107020e442c381651ed10e463fc87f50eba1cbc55186df062e339456b81bf015e21dc43f809d10690e064be8aa712be2784159816506eb00fc2c381cd8ff21d7449f81199dbe03ba049c4b119d23b94608847b096222f404989b9130e2d0c5788d42812730447cc88d1016607343978497073e0dd442f88650f321ff428185050b0e1614209811902ca024c4a1437595b21b6a0e6c7f910c2161c3ba81c382ca250a094c9bd1316254457f89a4822332e448b85e70dfe1be4385870d039a044431e865f0cc204a400a81c3001d08164e48375132d070e43d84dd10da12c443b809d09061afc1a088ff1f1e3b9410286dd10c21d7434b862e825321b426e887b09623dc460f81bf072209ec35f8fa716b5044643d84dd10da04442da85b31522128c1e4827700ee09ec35f81290906144a088c4dd002a16cc2da837d0786070c064887b1d82120c35f8110838721ec26e807503860d042418ec0839b32e426e886d0bce07347d184491f3d073665c89170dfe1be4385870d0cba0732102c9cb1332392c50341cd8c7a21b465583f51d82027435f838080731c2c2f3870d0a2a027c3bd82c30df21bfc77a891710da13740e6887b0d4e01dc10286bf0d760d041fa80390c7a0e042078ca4870337ec26e84b10fb500e62da85b3037e0e0401c47db96aa218442f88670eba18c43998cdd0c5e29f450c89bf12a625c43b8ccb7134d18be4ae897b1446272458d89de86831aa46e88ad6840b027c1618ef5039a21ec35385e70ef6137443689170dfe1be4385870d18221d4c3b887db14f60d040df803910ee02ac3608c530cba18bc1c086110116081410e82768fb71dec25882c319ca2b5c0df80af10ee02743ed875915461cac36d849f153b18f45ef47db906a227c28d895d12f61f6c4e4489f937a25bc3ed8950906b253c4dd896d0fb70acc5da477197fe293a3a9c9f9140a146c4fb46a7813e0b0c77a81cd10f6179c3bd84dd122e036c7a6829f0cbe06fc01c83c30b65073604f80ad8bce3e3204ac877012a02b204fc5e7013e2aa437f81cd09ba35b20e6c09f0dfe179c55481cd09e635b20e6c6ff039a3ca2345c697132d0736386870b0df21bfc77281cd0d4e1d4c34589c90a361afc4dd475392ba146c35f894e8d4f281428d86bf13ed1a2e1ba851b08e2148635f8a1686eb293c6f3819c839b179c386870b013e1be437f8ee5155212c40e6877118fa39cc290895d1392379c78d41cd8bce2aa425882d70dfe1be43868b6d008e07341ba8a4f140e257c2b6cf9513650dd67b48375092b2684238ceb90ee90dd6755836f8eea2cec57f41cd928e272c4dc899b0a9202ec3e188610f121cbc1488c0503320e7c34585b8833b3ae43ad409f8df2027a059c95d12f6288c4e48997142a277c5028165077a00fc05d8cce813f145477a86ff0e16179c386809f19720a9416c8bc3033a25744bd89c9132e293c0b281cd157a2e6c693809d014602ac5fc8021158e277c65587db106a134c01f80b301de28543ac8aa31a8507365278165064a379c5028495097e02ec57987a30eb221841ad80ed0f120734147419d813e2f0c65c82d90e1a1c2c28d819d06de304450b898913ee253c4dd8d4f1d721b7a1b7c5151dea027c5e1819d19720b64386870b0916027435f869712a627ec25f8f8e833b145477a809f1786146c65c82d90bce2af45cd8d27014602ac5fc802119561f6c7bf80b3017f1a5c50540b38d7e15b444f409f8e1a1c2c77a86ff096213cc26e84ef0d4e11c45ad8ee509de13cc258847b013e272c4cc897d153a257c4f0836f11a2059401f80ed0eb229a457f8ccd04f9027e28d84dd09e6027c4a3898112ca26e44dd82ad0176152435f88f31de2266a04fc51b09ba13cc468809f130e25844a189890a92387435f897e813f148c29284ef09ba13cc258847b0126365a001c03f02ca1d743c487c501da06741ec8c55076602cc1ba800281270c943ba854910c22194433875d0f121cbc3fe8733000230543378941117625240ce8d5507461cf43a98721013e02fc048809296b725744bd8a231392265c5278de7140a277c5f68165055200fc05d849517a111c677a84dd09de12c42f3870d0e16145437f8bb3002a342c0cb839f06fa) (ReplayFast.packedGroup 6 0x307e2698c54982b1c2c3878a491aae272a5ffc6ab0be61c52324c4bf1fb504d62df86491d4219fa053c0a7026a122a5fccd891a4d2fb669189ca97cb01dc03c834c97c330ac6c34bd98e06272a2dccef716da27d21f1c0931f0a17e40628da3037235340a78195069a0da412583e30b712f4638086f113ce150c4fa48b19162279a5e1cf9b13bd2ed63238aa08ae315c40054bb38e3e1612333c463021d10fe21f8a38840728ec4e5899912fa2e844d9418f858634bc03a814f1c3505c67568170801b063c0068e50837b002c0de82030cce0932122c1bd048a16d25bec3c516d3129c2b18b5a83fb01740fe8d3105e12d6e2558917094d13062608a0312b6130c4ee4b5580162d362b384a90286165a29ac0ab0a6a122a56cc95f0c82255a563c44f16992ace4e9854313c12a2e5188a190a86282a53fc01f113922c67e38584915b2934501802b142519c62da84510ce1224e3208a4480e3369c6d1406f80de01c23a2c6970702263477489a6859f0b3c603830d0e8901ce41e8aa311f637ba038c07300e2002a41dca4d12b6284c4ca89af140615445ec88ee8cc3198432f800a9073154450a4837935227044c78aff12a920ce4a985d71281208e50c85d712dd1ffe51785d712f51fbe1608c348fd7122424583970156017a276c0a909da32f23f4c82d152a21fa3a5c5510e9620b23f2cad10ab210a46be47b593961adc4dd47a1868a0d1c7e2800a846b1b6c11a86de897b12f42c347378aa237622c6c9991542261a25cc993131a16fc4c744b5868e002a23acf0d13dd10664fd89bf1e3a269a1c4c2c304f109ae5f582239b36254a10cc42b091106ae4aa8a35143615ac4eb416d8d36282a09cc4dd077e17b45c9812b981e11d2087c16509a6163207dc9d50c2a276202bcbe113d100ee01f8418802f18fc7b3400f844609aa006c21903cd002e02b800d0016003c00b88331b6e345a01ac1a5157100ae43f8551185100662a88b76802f005c006800b001e1bc46dc401780561ffc006800b001e05b400b882302561fac32384b90afa208c005800d001e05b401587ff02561fac39b854901f600ec01a80190db616f443084750e5e13e408787ef0fba3442095c5ed1ee1006625c87371046152436d8861166e12e439b83ab0a920034005800f01f61e8400c8be515661b6c63688610e5e126c2d281ab025500ae25c8737001a002c007816d002e00ac3f585c90272208c3238e8c82730034005800f02da005c01587eb08c612e42be873701f61adc3da853f1b0e1cbc3fc8585116233fa015c00d0016003c1e784b9005629fc3f2402b801a002c007816d002e1fa425c8737096a00ac41186b70f6a14fc2cd8fce805712d401f800d0016003c0b680170fd2175423184b90e6e03ec3d08019005615244568837027231541c48b1f10c621945bd87fd04221a1c090858b04a6323a09cc5490baa118c3e087c70f8a2a8c3fd88290dc6048410884610d0e19fc39d8138906f34f43e08458896b0034007800b1f0220ec3f781c90972003c006800b096912e6005800d001e2a2c787416d80160034007816d15161cdc25c87ef0df2208c3868839021e34442388ac6897305b4386810f001e0034005803509e62fe438584b905c234e225cc00b001a003c0b684f317f212d608780351a3511be29f8b6882db0034007800b10761bfc7b6410f97ca2acc54640fb80ae03ec3f782d902da03ee07d8e0d0016003400784b100ae2fe439b803b006a130c25f87ff08de20ca07dc00b001a003c2588bf90e6e03ec3ff810f098605b63f7816d0962003c006800b006a2f9405480f8821f03ec3ff84b1001e00340058bf90e6e130c3f782d900ad03ee33b805709620034007800b007600d407d86a508ea1c0408740fb80ae03ec41c8703021d03ee007800d0016015c5f28ab301f604ae546883681f7003c006800b00ae05b43f4886d0fd612c435585f918ee0a9c12e81a501f61fbc0958893104504ae0b68057001a003c005803b17ca1bec5478833097e1cda07dc35100ae12c4007800d001600d45f280fb01f2055c09581730df6208c57383250f121e9c1ad416d80ae12c4006800f001600ec01a8be5156620ec56c8737096612d425c88330ffe1fbc237801716aa03ec0ab816d1e9a3cdc41c8d111bfe1bec63b825d0f6a208c1538551064a1d6c613835a96ab0034005800f00ae20ec56c873709720b643f7446f8be611ba56cc00f0962002c0068bf8958f1c2c4194abd8aa2191c5be443585ae024a010c021015b3bd438a4021957a10d438a85e7197202b4010848a957b1ecc38a4aa7875235944254a878d5617d438a443594462a1c51c8a2f1e721af421a4a91891a249e2148b9a886b25ec2e28997034a3d6c776853d0f1610f44088926815b288c54384dd0d56257428a8a4f1392265c16b8435008a2af4246842907322e4c5a3853d08ae02b45f8443585ae008204fc70b1445008605186f9132e293c4bd82a512ba027449c88f5115e027c385870d1446272454381650042277c269803f01de1d643ae8aa3086a350c4d886bf14292a1e2be81cd839a281253ec151150e036a53dc7a315461b7c6f74917894a05445a6409585a6339455b81bf012903f618b8f18819f137416c8d850152112407c80fd0e06033a45ec2d916a630d40a28f8290f71bfc41ac6971429))) (q (q (ReplayFast.packedGroup 6 0x2b44554842919ee09fc36b855e99ef06540f08cc39b0a017a634c0491722346a1afc0a906bd032e065868d09e60b3435585fd0abe1c0406f4c3f81a213325fcc7030abd1a366f4868c964f2c9c678468d948e13e4132868c8197032c5fac7010abd032e50f81271f0a2fd45008ce9045201245088a2b0196346a5facbf508a717b42294bf589ce34b4024812717230b642738ad1019e16562ca8b5c803b145400e4a5d859a139c61f8a5d17ea22dc5c84bf589ce29741e38c3f02a63d125dfc5b119c92e466a884a5177d2dce25784089643025c2fe49338e221c2c2fe488f815234023a2c4ef17fd1aa63548a1a8e231c2c04b46a998d22892288c5ff08ef1a5c6f843fd89ba1eca04bc1b7024e1ac435b8e170c6e025c2de85f900523b8c772855f05ae37ec6fe8bc3162e209455183fd19863aac29e8d271d5e00121b5cbd506d62c820f6ce1703da37f45e18e8d105628d204bc2d7012d0d0629085d5144d07b652189331491025e0f68ded0d6e1ac40938745081218dc0db871515522db411480971632065413c82cf1b121214051806f080a3d8c354834117ea2c2c3884097808e18dc44781951b122dcc6cf848f012e01bc02f84051ec62fd423b86bf0a22144a5b9c48504f11d1609384eb0d5507b63588637024e07b4771802909d62aa2204c4dd06171aac16e871483db0c2c35886b7036e3b9431b812703da3aac34b8a2b1462289c2908b6d13a90ff62a48e8a86171ac435b81b70c6e385c0938a4f148228bc5238a390b7e0c2c0c282d703da37746f385f90e5a2dcc72d430b8d6206dc35b8637024e11ec27e81ed06150dae29e839f08790c2e5238a2f147216fc5208a4f1dca385c6ee8eab079e24bc430885f100e2cdc318859d0cb20ff20f6c2d70d6e13745548a8700520c2c5fc41b7824e1ac435b85ef19d234b425884dd09de13ac023843505ae33dc70b86370e2a06dc1b2836b03da10241818dfb0e8a29045178a471446277c4cb89b10c82118c2ea8bba8e8b1a5c50c89fb1b9a1d12204cb91032a01bc13c8d890156121402f840908ee3d8a1b5c6b706d619c40ec827686cb2b2c1b28da28cbb262c32e898699d313cc1708d1888a7114c5834ae38d622b8a60ec9cb144a25f460e89e099ab34747234ccf85963462666c3c50b6524ce4f0893314752d962c58b650fb9329673d8a38992b291c4e4895d1446199c4ef4c2d8a2e30b2647c54317a931de3788a42986b12bc0934c2787f236425e7ca01129a27e42cd896a9757251426989a496b70ea476248dd853a0a6c46e801103890f3625384ab079a05446b9848c873726cc4af839b139529c61958a7081a726ec18f89a28137026c037403781a600da3e6c991138628746a18a0e8edf3354505445389ca17b41df8c9508a62d6a3b3c1c314bd1d9638089a48c03180454d89d50df61d943808a2e8ecb254c4df82b3007e28ac5188765024e26fc159825d150614f435e89a71c660be475283548ecb28c44df8a2b04ba28a47bb8e49105220942d58aa303aa1a640cc89e9151a2a0c29e8e948e7325d430e89708e632eac1a686798b2e01dc23942e784ba059431f8017045e209c41886310e66182c1738d9a8b5f0c7c5928c271961131e398866684d705941548c3484ab343c38f8cb683e30c643c5878916f61e9c58a87390c323baa01ac2ad006906a62c387cd0b09049e0d4812683bf2de475b41a9991e077c34d8e01137e131c4ea8d6d0d66269c2d7867714523bcc5188f771c662de443387330e0228640d48f8512a609ac265897105ae2f3c1f18dcd083106a60ef869b143216bc33b8ef31eee35b435989a7145238044df8a3116f2217c31889f10f32218459b88671c662494471889d144e37fc5058a8b02d634943b78c8d159e141438d83fb07f20954305810714d6019c33c81a9046d042e48f841881230bb4175809102161d943b3872103e21c9a263cd6d0e06077c34d8d6d098e1c0450c44c78b5e077c34d8ef3146226fc6b686b3134e118c2638c7718f31ac450545a18b42324a63bcb250a86145c2d04ae981760ab43ee8ae9184502960528c78825704ac2534c6d8bc631b2616c54318591dbe28b85431ce21dbc28146959f6a26d22d7c1df0d2a16ba5e8c7030f3b27146a28c928d2b077c34d86951dea28b228fc73b19021d043ce830105da041c28f49f18c3607d4305451f8e361d0460c80670f3a07dc18082ea84ab34942d185050a062b3c083810908720fec305861b0c95077e52880579ada27c4652805713ea3bcc4f840579ada2f44433873310c62dec43087890a3e27c464789ed0c821b6412a870113ce27a402b86b318ee27340ef85d50cfd32de2f18d2297a3147c4db89f1191e27b43208b79165e267c35f89e50a8638244f34b63925e216c487451f9c0227c212ac9f11ada1bfc12a44758cce059427f858a85b7216c597425593d627a44f785bf191e015c23a8d6d0d66267c6ff89e513da223448a88d30de21c0c3808bd113ea26dc63089e70a3e396c18f8b6310c2217c12a8c570f3218c454082db159d329637f89ee991f1abc6b6491b8a9202bc48d4025804a26da63ec53f1e3531de4fa89b7133e0c7c7c2894b1b3625a416b83e3179e3bea5b1cb6316f131b6691885b16f1314e2f78ef8986b33ec3334c2f830a24fa615c43716722a82614cc670ff1) (ReplayFast.packedGroup 6 0x268c1e8c9a1092a185c5b143638282266c4d28db9133e058c16e85ef19d221b438180471362146c4d1836502c617bc16e886d19d21b6433b8b7313422eac4d2897f06c60f4432084958d7626aa1e8c5490fc22c7a0a0c6d90cee26946dc899f02c605044ce85ed07a2251445c89631b3a2dcc24a897e917326944a2867702c621b40e480450272268423882c312fd1b265ef849687a33e140b14141879e269433b81631b72267c0a08ce91f160f447a7864113560d4436c854f8d5e1c520a0c3d11b72267c2a689a508c60f3c1a886d90cee058c4a28047175605940a085ef16e626842a484710b1625fc3fa82cb15463e744978d1f1355050623183cf0cee220448488c712c63e2c7a78b97007e193c36488010f96153c1ec89a902822fa2364c2b304ba05943998853042a1b2403643d19b72267c4d28463079e19dc28a8163105220bc3e287fd14da22e44a281650b1614f42a489a109ba349c21e83851a5a0e7c7c583d091730f3c4d28db9133e058c67484f300922d7c16688b90b16055c5ae4b5f82c636e44cf8b0199d231a2536c3cf134a36e44cf8163175612ec67489a100922e422a6c9a514da269c4b1864d0a9a0f3c0b185d51e9e166c41289451546359c4bf8a5d134212ec69e4a6d934a153423183cf0db219dc0b185ef19d22dcc4a28bab1342059469e8b5e8a9f153c79549a98baa118c5428f2f0d12193c03383b684db07fc1158183047609b2483c51b1e251ef65ea88610e5e2cdc24f87bd160121be28d87648fa303b407780af013a133424647658a7e2d9c6c34163934e38040b1445b85962a1a0b1c9a702c61bfc7b041639d0626c40b183ef8d62268a0b1ce8313621c0c4d989a91d0626c40b18701134a150c4d68647134e16fc73f88811212231c4cd8e0d10c2217c4318b370f322dec5368461073e1d941f78963120e3b6412e8e9710de189c30a86871342116c2c183ab0a0614141ff87d100a2040407247659366269474189b1135a191c4d385bf128a12fc4d084af1db2185435789aa82c73a0c4d887651d0626c438189b30a8626a44d686470db6218459b87891d0626c473f89a71336058c4a28dd9095e26847de866f1b3a25fa0b1c9a7135a26a474189b11366150c32386db10c22cdc4318b7b10ca1ff40b1851d133629b41cf85bf08c21cbc73f88811212231c1f78963120e3b6412e8e97195e21bc31386871342302439e87cf07563cb20b1c99b135226cc32385bf08c2220448488c70b0e16140b2816302ba116c4a28a8507de1a044b186271d2e30225d3c703136113e627986aa87df26a44d98e1b13463c9c4d286ff1c1a218459b89ad0c8e269c5368b0f073e06641f784af1cf90fbe79382e113523ef402184f90bf20fbc6758079174d30ae2e48c2a9c3708a46ff4e0d8a862382704cfbf136538063788f609bbb13945768045168e17b41df812b0b26335a6ecc9ad0c8e258c2eb825d06a2220446386db10c2218c4328867166e2dec3fe87331d2e3b6434381611b36189c7a84db988f6049a5dec32917792ad632783270db922e629e8549188226822aec4d9156a15742948e6d1c6d215642a884f0f122a8c53288b9052109261248b699f722932124c249024d13861df84e116d109262ec82490a3f28fc3578df684931b6430182491406147c2a88db8849316f45228a53157e2e4c22782488a3f147c4ca85bd148a294c6688dd1857e3f7a28fca451b6e147c6dccdf31425147e597885f0c621e643ca8867145a1b64172860309fa1b04361832b0c8222ac4788935150234dc0fa81f7159e0fdc1fc85010a2a0bb40918cdb184e147c4ad80b902b20022239c6170c82150c16dc2db162d110e23984430ac6129a6dbc9af0d6637da6cfc39f190714f42534b659446118c523464b9d12192a560c281158102ce69580b28947128c52743e39b3a0f8a377ceef0ddd2c362498b0c964312fc5b24a678b92299a324c4710c911e1637f8c82822f2c846f940a3897e1e12037c0a300dd035606a806e811b023403740138026045a089c0130225037600980dc8023004408940d98022036206dc01101b51bbe4b9895513ae28d437789c09a130acc684456d856615b26c8ca15144614fc5024d419a82285a21fc111087d35065088a0d141227443238d409afb14fc2318d0f0b16146c6a645219422285c50689d10a4227da135c31904d535b65238a4f147228544ef895d140a0066261801891c31b6c63088e09acb28e450a847d13be30ac5024cfb8196256259fc94912a233ec59f4d559efa293a6a8c98f12e6270442e89a881e33d5c07889e69a9b288c4e4816512b9351658b8b331369316e58b88cf18b534e64e989d11292260c4da8d318a3611be25f846e961b399c730849b161a02ec4a44d2b91a2251c4b282ad13010c8e19189869a4b26944c589bd12a23c6c4fc4323940a27f44d0896b064626e2691c4ef024d345e2a88987064a26e2688ca35135228344b989551382286c12e85ae9a17150c5064cff92de150c4b64cfb92a2150c4a74c15982a257a67bca4f1362265c502897b15d22572652ca391dda2cec6524bab9756267245bc8b700d201ba251c6471446281425189de97bb0cb41298bdc84ff124c2be853f04fe3782346c3950705032e065812684ff1adc50840cb89e602a4246868d019631a405482d909e6)) (q (ReplayFast.packedGroup 6 0x1ce40a48321187e133408984d30e450c86361855700460bc435b8dff09ba2184103845b02921ce4181875d1146123404e8569022605942698a9e840f37fc01182f1119a0ff42ab86c30d6e2c4c4548c01166e1e241e8802305e237fc26e8739029206946b18aad051d008e2ab88a307a21b0c1d482071802008c6e286b7162622a41908861166e358c39c8711060611c419ac33502250c8636186b716260c8436f4023919a21cc361820718020f441d485571146233425d83c900461cbc430875b066d081e1e883cf0aae228c46686c311020b0c45c83030f7a371443781650d32044c120820701be01223dec6c311720c0c1e482c311020f441d486b716261ef4493c69714510f262a4853f079122e638588cc8643233436186f90e160c845894881919a12ec43945718ade15c21e8c3d10b031b0c3488fad0b023004466888116261c3438588a311520c0c45c811302ca0aa44938dc51a86219c39986c706ad249e46686c30d223eb4093870b06061c3445188811626160460088b9022611c417882a902ca22a436383570d7e2b0245cc6c30d223eb409388cd0bce226e16c84f89103233436186910df23eb2439c70b06051cd614c85ba8e4702bc0688c430225160636188cd0d220da47d645578d86233438686911f5915362e08fca858b0b3c56282c5156e01a406b80d500160f0457243d1944e187451943698586024a1a1cb3b0f850cd634f86c31f5a0b6419a433d9b9e0cde37c8b12866b1b0c7d68127119a13e45eb870d0bea0124103430386062862190c4930a923734181c61d14390bc64ff861d13f509064f6861d13d108e64ec861d13a905260a48e170e1a37047d6414982920a9470b823912f6272415a82a71f5a30040498bd7147201244ef8a97040e27cc6ff86f90e162c4c51188bd0bfe304c74c8a04847305241528e170e721a5c4df82b5054e3eb4600809317ae012454b89d5144e385c37c870b162637c450c88bd1d1a27ea103c0a909e636143858d008293052439c81130566228c0a481130e720ae47d6870d1c2d052670b897b12ba0acc15c89c90e1a3eb2089c9570c3a254a04cc30304720af419b8b0b0536004417882410302081c1a1401181320524008409981320524089431589b20f1c253416388520e62095c55706521b7a07cc4e5077e1c3c095804505ba3462001c12702c603e4001819799d205ce7c28c6880073c943808002828335bc248400380060b4c4cd82d700a60a9407c897f028226b437f8f24828325144d2816512c605040b1867704ba05cc4d08139133a3e2c5d5803f0cce1fe4400875d0b561ccc0768321166905ce238846f1c11000e0b1886d133a024c4d68f27134a118c5d5894501f225fc0a0800312c617bc69684dd134205cc4d9889b0a921fe43fa872f1546301454e8b1e82e7050435b86fd134611bc4cd400382c621b47938bab134a267404989ad128a05042f180030de21bf44d8899b04ba31bc263400381f2058c436899d012626b400187031e49000e4d9897f055a178c4d2846302c6167c44088c7133623fc2388d9b0a9a000c3d340f9934e03e458c86d11ec103e60b182c3066a03e424289a710da024c6968f8b12c61dec0668385135a05040cb82270052268c793817313661ab47b04197866a03e42428163058621b40498d2d1f16258c3bd8487015603341c289ad0282017c6af819708560e5414d849500521bac4d189b302e61c041e886c082e725144ce89a51756118c2a18c550e46313207cc163058621b40668047066a024c13c827b044a03e426e849510e617bc6d18acb06ca0da207cc2c304f609e4112886d1a5a065c00a8495124e0e62066c2c310da33a427980a906be33cc02480f9044a36145ae80cd00be0db40b9870106290cd619a84f314b50cd60b182c310da267404989ad0502050448488c7128a160425884eb09ba26944d088b9092a123c04e806f120e06e44b1833d15ae02bc6a58137066a2e8c29f873518990cd601f8549189a1fe43fa875d154634f40758af3046a0acc19a433d82c606e44b181c10586024c4d68141062e0a6419e8347067626cc4cd8af315e2199a19ec1630586024c4d68f4d1f5e0f0c4d183830a7e102c4d389ab0b3618544cd8b63067a26ca483c2c305362a340a78d4a892b0b0c0df84949173058c161886d133a024c4d684eb134a118c26e89a109620504241827904f60bcc1128d891762268c4d8853f0b0a1fdc4288c6f0d9516064d384890d9e3d820ffcee31ade1b040c981ff0305125614d8a8d07df053c06d43d189d61dec2f68d27195633d437d82c30e1e01bc1cc8b9d037e109414d8a8d169a0d341218da50c210d8e3858ddc82833c9c0a089ad0072058a0a0c9a506c626cc1f781410a4614641e843ef8a4a14741e8c3ef13610d8e4d286b7120e268a142c5e3172d05060a0899b174e05044cd8677134a36e44cf85150d86146c4d18363050a13cc16f88b909110d8e6dc899f02c60b4c4364285928a36e44cf89a50a36268c1b189630282266c33b88811212231c4ce8f8b175612544bf83d1055a00fc23185151736349c04e838518aa1f043e587c715461d8c26787fb01de03ac2c083310db61b7c3268285196a09640ea4495933a36e44cf89a50a36268c36186770a2a0b1c24a84dd1a4e22e635580290d7618da24ac9a50a36) (ReplayFast.packedGroup 6 0x31747a58c5e860b1b643e689911d0e219c238873313fe366c5b9897485ff007444d8126803b0bfc182863f060a1c0417f8dfd0bde17ec320897719f60acc2f68f79007e1b640658351024e0c1435886131eee2bf42a184d302ca18046bf899310c22194238875d0ffa2f3c077801d0b0d09063fc88610481180617f85fb0c8233ec6fe85ed1ef21b6457e84d30bde25dc01f83050d62184c2de816505660d4436c86b30586000c49d8b2504ee30bc43045fb860a180417f8dfd0bde0d4409383050d6217b436c8f77009215f41f285fa8c7f1c0c62e42418a86134c12b824102c230f2309ca110c82283a300c701143917ee50785431f1116465bd828485ff0bfc37883048aff02e40044575944e28a431f8a2a85ff0c143808a4314920c1c7bb86150bda27842f7897d00920c143588a170b7a2bf4231869b13ea158c4af84d30a62281c38189cb183a097426388290a2a0bfa298c53f0a61158e38183e48a6329244be859b17b111f630a84dd13c2118c4be80491722257c1e6803f09a60e7c1ec87c510521c0c60e4305860a1adc7bb847d0d2e384a23ec3050d6e11f2182c30506291296261887e860b0c1425286fd1c2514a6269853f02423242252c3050dfa14a2182c3050df6129470983050df614a634b8f76894b1bec23ecf770d2e2902182c305062b249c52043058abe0c5418285ef0b7a1914772813d827a0d9e4bd818b8d2e25c209ece17009210344578939142a28bc4ef89c90d36118c14289f3105220bc41883e50b561f143fe87331f0e25746ab8c951b3615fc0c5851d0a3204f41b3440d881a10ae28d80be881b3c8c12e840d11d6131c7cd440d8092049c1f2c2d909e6361444743cb89a615b2183c30714750c562af828f062a3a14147434b9d0a0c5631f8926860b157c2f6828f124e17b4147863f1d090a3e51c8a470c7e2902138c4eb06421aaa137c47d147109b64c58a2515fa2992126c463126d09163208d36848304ac033833319b1088629f85490f6908064078bb483ff1ac47cc41fd88c630a46be41c792c2260c65b8980837b136c093407b88c62c8203bca7314dd00360d9800c802335cc76e83990919003e27185350ab2011c0078cd70956158c2b3858f1b1a002c67a8d7305861dec00885fd0382110412585ba802306d45b7823d03c606540c8805f072a0352007c70109c61c3c37d839f001e1dec3558aa9054a004403b86bd0df6138c3bd870115521c3c12086971ee901de794800311fe0f946528f991786157c17c8ac1171e3542008c4e3001e1aac5be83c70022349c67a839904e601bc212824516a900462718b7d15522a6c35582a50ef61c0429a870f0ab21bec28a85290b1e14c46b78a83073202bc008848d04e209cc0378d75069607f400188ff03fe1b040cc826d0c2637ec7cc855f1ed23ca414788550f16337c56a89df1ab625ea007c70109c614d42ac80470df61a940de8d8d091a3b8c2448a831ade0044007833d00ee17f418a83c50b62002c100806f067e07fa03bcdcb044206d40d88d70801f3b8c298840d09c614d45418011015e35bc38086fb0d4a1c3c0238d7500ee01d41a582010bfa3da41e58305032a005400181c703c60934339800f00f61842126cf291bf637f47cc82a91b92308a100cd6f0e021bec1e285b100de07f40ff41bd8b7a1c0438785590df60e14664837d00ba14c4212842b19ea0c8403785750a7a158c2b384a50796002c7a685ef0b5a16c413781bd0d7a08042fd8e17049a061418b85910b3a200c4048aa3099e1b7c37d89e1182a25f22c8c60112e106f61a481bd0d8115d627185350e1e2a0c7738d068ab3138c77e812715a215642c78531199210f21e8c9ff1d9e1642125c24b1a510cde4b889bf1c2a242c5c38680866b17bc584430396660bc642d8aa084831c2c554877b1e7508e61c2857480471b0c3488fad066a233436186911f5a0cdc36186911f5a155c45188cd0046300445482a90e160c0c0b286c70aae228c1e887ad124d008e0118239119a1b0c3488fad0be60904258877a8483008c11c88cd0d861a447d685f30d320904277877b0d861a447d688cd004608e434c82410df22c4c38583030aae228c0b282f10d8a150c6e284ef0be61aac1528c010d7e000c5608c488d8b008c11c86c30d223eb427788cd06061be458987230d8a161a391c557004608e446686c30d223eb42f985810fea2a8c3bd8e1085e31b0c3488fad119a008c11c869904821be438583030aae228c58982f108e230042f9861d89de1dea2b4c2d5111d0dd62b18d12867b159c5a440238d86008c6fb4113858233c2011c02305e2052446687b3124e16041e78a970d86044c2ab88cd0c3a0cf2089c11300460bc40a4c4dd024d044e36182071b8a008c17883cf0aae228c2c088cd05861ecc37c870b0e7205240248a9716260c0c45e85430a36044c0b284d306e9081e01182f10aae228c46686c30d6e37fc58984dd0e160c0c10383fd091a1ce40a4809d0e4615a4089816509a600fc077875d0f4e31fc3dec6bf00051c8e2c08dff00460bc41e788cd07fa2a5c2ab86c30d6e2c4c1e4c6971b9d081e466802305e2160438586c30d6e2c4c2ab8207079222a428886dc879337fc26e861300521dea190c0291dc5081e43082070eba008c17885811bfe137435b83cf0aae228c361830308b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x304413289e1062b0ea425d8b8a84cb13cc132413389e629243818265139628ec2e581c909e628944f080491016266461f8c4116a604cc67c42e793ea07cc51d816914921ac44af8315147629244be85cb144a290c35987030006272c1598a310c2a0b9a18ac5b9095e27845038c111a7d07ce4fa870303e50bf605c80b514c107ce5128a4903e617b44f08463146217bc024897d0b7a1ac450b893d116623e4521816917da209c41786310ffa1acc1f28a811a6e000c4af81f503ee0fe418a8529140d07ce35881690e06272c5128a4903e616e45b98ce913c2011c5038c1112be118c0b28b2113320b2c11fc335159608fc7ce41f3944a29244be81f3069e257c17e861d13c10bf617e89ca862b272c5128a490272278417ec5e317da0a4e1a5882e83e725f44e58a25149207cc56486b31dfa014c47f895f0272366c4f0834b0f5507ce5128a0718221acc0b981f282d305a401b86fb1bd6058e0b480370df61c04527403782c605a401b8a071e22058c01b8d9684271e841658bc8827b2db40934037827a00dc0b48212851f1bf44e142139bd604ee37e8f22806f00dc09d8f85051d00de01b82130d6e04f4149842b0d2e282c4a9846f13190a4e662813c842704f41a88f46806f04f41a886c30e2a04ec147801d006e0d141a3800b0cd20a4c4368126806f0a3c09d863d003a16cc2da8c8910e20ee40df803715ad04f609d828f02d2084c09e8b6b024d0bee3d08da284271adc790413d827a1bc409d8163051e05a457e8c110e063e1435981f392be12fc1cd413d83e6290432181631b2228540b48a4f003a0a3c09d8e17027a1bf44cb89c910da0a942778a2f127223d44578a231f0a2db4029895d1a9a25ec3ff83bd08de2c8412e87df0fce147428c8457100a1e3c39982fb07e60d741098eb0827b28544cb8a2301ee3e1437e895d08de272209dc163062a1bc4755828f027604f45808126827b07cc18383150d6e04ec0b186f1027a01ee51189df132e36444ae8d4d00f504f618a86b7017e07cc183831502761bc435b8d39198a12ec29f813d07221fe217dc0bb055208cc38d413d897635f209dc127062a1adc1838163051e07cc00e863d069e0cd4378813d13a627644da88cf111224444a489cf12ce27444ef8645097e059412e82b30a7e185c28d85870fee200442887990e661b2c282850319620bf417d813b184d04f618a86f11dca0c1c31e801d051e0c54378834f066a1adc0b181f308c604f41d18957128225344a7895d097635f430b85910ff504f60f9830712ca178c4e18645062a1adc09e43a389a607cc231863d003a0a3c19a86b702c605941d1896b12da14fc2c587f90e5e1adc4b6853f0d910e8e0f98463069620bc7e4828486970acc01f85e302ca134c23187610f921ff40778c550cce027456f4315860e058c0b4801d13c22bf4503831507460d2c1a7895f0e2a1ac450b853114610d3e16684f8869705a44f083a312fa012418a8307139626641a583e512bd0d2e15381f30bc6097457e816302d2281c25d846302ca00fc05d834b01da1ac43af8a4f16f60d3c58a43a3862a05a44f08afd02c607cc231830713960a3c31e8ce912be059419a8999012e0d2e5038c1116410c560b483d485bf0b7c27c430782d209aa143c6fd146109ae37e87031bf5058e00e81630ce6049a0f8c9c313b22874333895682c700742fd81270696058c3748a8282c70d2c147801d0c7a333435c80030b6a066464b83150df61adc16c81f3060e190c32282a5015e0a5c0b18e59036607c413589c9137a26d44b286170bc61032135c28712f625b44b3896f12c20be428d826a850f09741438997131233b44c589830a36178c263428784ba0c6414387890f4e30346cd8a2283e3254447e894710ea22ec4a489431282395c12e85e303e20a1a0b1c4dd051e007431e8ccd192e2e6c0b1848c86970c54147801d0c7a1c540938b07001d0c56183828f03e605a400e863d0e022c1c16182d70de22bf44f08aab1eee11f41ea4307862a05a463b428f83e605a4183834b0de20a3a1a5c34b03e50bfe16b85fa83e705a452486f10abd061e05780ff013505a636c82ff19f61a945238187132605a4500870115fa11c431f41698db20bfc3528a470e022bf4358861307463dac28b854303e605a45e88cfa87470bfc3528a470d62184c36c801d1bfa1c0457e854303e6061c4c98a3d0caa195c67d80cb1262229c4768ac916e61c0c152804518ba35fc09c86b310c221944338f7900061e243fe8733187621a405b876683e70bfc3528a4719f6032c6fe86d9003a1c0457e84cb09a612fc7b589db14022dcc0228138830f0bfc3528a470d62184c36c8dfd003a1b143808afd0a861c0c62e8a3d0caa195c67d8931114e23b4359877b000612c426e84ef063e2c943ce8a011ef22184433851d0a321fa4397855b015e02d41d1806714be0314546871d0e3625dc0cc81f3030e05ea362c01d05fe1a9452387030d62184c36c8cfb1ed61acc3bd80030e0212c457e85170a861e72352c2ff1bd119ce1698ac88ab72ef454a855a85ff190417f8a410d2e317a300cae1166917ee5648126860b178c12c862b16290bfe3208dfd0db2007431e86b10e063174093870115fa0bfc56c8305066a007432086b10e06317409387010db22bf417f8ad9060a184c2a1861d0c82) (ReplayFast.packedGroup 6 0x3b8c1c284e307ae1f2c267866889c7049c27580830bc6138c45f449f8c96235c04183cf005e00cc24f87e315aa1f1c334866311bd19a604181270102239c018802d0e1e13ac4658d2d117e0acc2f18b348933020c1e7864b11ae00bc01986b70df6236c46f838b097612643f187c70cc7305c2ea88e2810723b437f80828cb71c0c34c88f48c97020c32586b111b5192e04186ff0102239c32588cf1bba192c46780811f0a239a325c0830e06232c37888f90dfe23b42b188df11c602044738031005a175432588bb14ba314c46188bf054e350c53b8b348c97020c37888f90ac6237c2a1870311961bfc47688e30b361a6c45f84af11a503e62f68f7301f1158e3808083810623d2271c0811a5a239a041c69711c50206040807f80fe23c2040c8e30106020447c88e300621a5c3238b0f11ea204438186b310c6232c5bc88c68103238c37880808717154429f81330df6237a0a4c549012b00bc01984a0810723b437f80818d2e23d203fc69311c501f650886ff1425019641c8a0480c733a40934061944628544e4899712ba11bc502404f896234b2026cb6d1785012e352865b126a020448e804b1c3623f2025c1491232196c49a8081024e1c0449085630e06243435386ff12620184031804d00ca012c027807f1142025448084bf08e2397448287fb00fa36742e489108103196c49a86ff12620184031804d00ca012c027807f1142020c49e80810b7e2492041c65b0de224d2040c14912320184031804d00ca012c027807f114202040418abc8293196c49a8095120201940318061009e012c0268127095e19a203fc64b0db20254480865b126a17bc2718919155210d42588931071624840a4856300fe1fd418b8aa31b462cbc482892d06561af4484438b8cb624d404a8901086a24c42f78aa90cc624e4040806500c60184027804b0106013427a89111ebe188c2ea838b1cea1a22271c65b126a025448085ef0ce624842718aa88ce7198c49c80951202196c49a85ef0ce6243416e8ac90d9119ce33180951202196c49a85ef15520d442be864b0db2196c49a84dd0159198e32580951202196c49a86630e021c0c68c8921121a12c43598909063e01fc61a891880ff01fc041856310362bca325c65b126a24f432586f11271192e49e865b126a198c37c864a8cc7196c49a809505ae2402325c9310d4e196c49a893d0df6248428d8663024e192c486893d0cb624d437d89210d4e025448085ef19d22b2447e891908de0cd448246638cb624d437d8921012a2404040806500c60184027804b0106013431e86630e8e185c342882f0ffa3a9c2588d188c9724f432d86fd1269158e29f85490d4d01f65bd87c7197e18f404a890100fa020c3238929037216ec584839f0be20f6448844f78152240c0ca8da0873b0c3c7024095924a025432541478092158a097c4f318822d4c0a3812e812b1b1449c8673124a0184031804d00ca012c027809511421b1449c86ff1262191c2e58cbf104a2a8c4148b37161e2d040cc8905073a339222ac3930911025604a865b1269025638e804d009e0184031806500963d7c22a8185012a13dc2eb87a089ef0134032804f00c6012c03087470102020c63185ab10521a5c49c86ff126205a430a8682812b0134032804f00c6012c030871d0e8e3d7c04a85bd0bce24c430a869712721ac448e80810de21c0449e892108a3150c72d4095854a0134027806100c601940258f5f0d5613dc2588921012a1de43fe8e5d0d2e24e435886f1123a150c49e4095854a0134027806100c601940258f5f012a175c0498930812b11540c2808100fa07440cc82a50d5612c4026804f00c2018c032804b1ebe072403e80830b6e16d4228839f0c7a1c8c1ec891110da21ac47e82ad0566241404a890c8e47020404187c510521a5c34389390dfe24c227bc4f7199519ce378893c88ab196c49a867304f60b6422a46738e72115647e86a50cb624d438e86ff0d6611544988909121a1d9c15988310e663a8c391867288ab0c3c22a47a192621bfc3524767809a01940278063009601843a3867702d2020404186850c2a249239cc0a9122a1a6c492472385e60c3c783890c829312c4490893d1cba15240a489188e3b1abc35246c98d322452362c06500c60184027804b009a1a5c7af44f7854a0acc35584f711f919ce18c86728d4b0134027806100c6019402586698cd23d7a1c5c911096213ac1c5467396322412334c6971271196e026804f00c2018c032804b0d263d7a325c693126919165088be71401190e50a8be7140918fe52785ff1f81103e02f8d6f15f5029e17080a919e22b44114848d014e103a30ec385092116e60b080b50c9516461c980d48a632e4c54c815101b1132e5bc8a771aad131e36d83d50db90c9e74b865b064e2eda23eceab0ede154441a442b9dca2a2c34b8110812b369c04a44279422150c50f440d92b227144c98aff14010f5668b8d4e877325dc4ac899315d228021d1c42711a90e6e0be8ac28723036c77041339bf61bfc357813286bb31a409343478bfa2b2218ac165056603b2178c1511ae62a42008c4dd087a12ac0a8801085cf064c0c141f385e21a1a099cdfb0e0236e46fd8a2513ea29240b486b103e628ec173813312fa16e425789e1140e30442e48314826728ec3588a25149205a42e58133140e)) (q (ReplayFast.packedGroup 6 0x1a443498087145d119e21c843107b10d161a284b483a3277c5028b1103a211fc645403389fa150c01986da860325f45928962855f0fdc4f882270353140405e40878d5a049c180853308ce021c09383010a661a4c15784c90e3613f448f8a191762082c29b8515113a1a7c3838a2b09a2254c37b81a91461134609383010a6e33846fa42af8d26049c180853314322ec410585370a2a1c6c27e869f08ce28ac2ef85e50dee28c438e80a91b6a31d478489d50bb225c44c682af09a11c763498a191456227434f812712a623140d4c1a9059e25c46688b04835320f44238aa30ffa08d40b081a88bcb14cc37b8a8a8bbf119c09383010a661a7c66386ad1bdd13465a784d11081119e3498707137e049c18085330de628c438d84fd151619dc5d8820b0a2a227434886af0d6628a44d383f708ce324c17b885f07b601443cc863110421414113862d020e0ccc305406d841e01b22e3c1f70a4f07e401643018e3613f434981270d661ab451885270ede171c50c83010152336c4ea85df05aa0b0416880ed11e63ea4552862e8bbf1a4c3568a310d5e28a413c8a7905e6119a05ec3db0c960bbc0fb81f900ce02f427145c78e3613f434986ad1462149c3b789fb0d5e28a41fb83f907f61acc4d3889d024e1c2427689bf08ce254c2628c930386218438287bb0e5e2bd45158be71b06177c2e383b08a4f1a4c3568a310d5e28a4359812709be254c180870909b226fc71982b70a4e14f4253839f0e0a1a7c51585e51a3a315c4308a2715ea298c5c189d48a4f1a4c4df82b70d5a28c42be871b0d5e28a41fb83f9134e2274348869f024e11ec649886110be218c57a879916f6119c17a82f703861c1402887d514563ddc3f885e50a4e2e0c2828465020e19cc34345e58b7a17642708a5288cf1a4c4d389bf1926217c3cc87951c66227438d85e50e390c0634989530e361abc51483f707f21ab451886b3134e227427e869114322a2c462846706a21c1c5158f77165e217c3ca87990c6232344f884990c961e6c180867d85da17961758501044d119e38d83f707f21a4c4d3889d137e38cc15b8165164a218442f886510ce2bd43ca87fd0e661a842c3858b06ae0d6c28082f5038619f417787810faa07dc13085e508cd1c8627884908e3b269c4df8e3305da1df4649471b9b821a4c63c438f882a0e3a38cc1690e3113164a984c513f51c664498a3e8d4b0a7c14e81990d4908365108a031baa14fc35b8a1282cf117c0b341eb8c622a0451641bd8cd2192c371885f0f2a0bba0bcc677144209245ea8861166e2d441cf886316f6217c31887990c821b6450983cf145a36fc30a82451502118409a8e5b07f6083438c8179037a129a0bcc6d90cee36fc35989af04921cb45ea885f0c6219045168a8102f2284c12283fb0c2a218459b886316f604d475d879911561c6c113851519b607aa38dca031156256c44b802d11591c6629e8a2111561ac43598a130ae626bc24983af0f7632341f146c9937e11c450c4649941219244dd46c58c8e2bdc62645218e1a1482353c83713f9080e10189ce8d4b0c5c6b5469b89c60f6a344ca2b0dfe28ba2dcc06707b50bf66b486da8097012c2dc41678096059a016c02d00960bf2120c04b005a0902294c02d009614a2342c04b005a309a341c02d009626a20e1c04b03850ede02583b6835300b40d44091805a012c048403b805a012c01d418d8096063210dc02d0435117e016804b08bd097e025825e8ce700b40258a848b1300b402585888cd300b40258a6a866700b4025833280db012c0364663805a012c3b64233809600b4119465b805a012c640464b809600b460c4613805a30222b1c02d0e4913d6016872089c700b438c44b3805a012c52f449f805a012c3a44067809600b403340e5805a012c072449980961c9a21bc04b0e810146025805087df012c39e43e380961cea1edc04b0e35089e016804b159d04c61138130854728e450289df0bfe257405d82a287af0ab40c54221937a08844dc438b96723862101c9b508e225220e8c5d1086d052625883db096d03b67d58c4512e102b614f83ef053502566b784e90fd5020e67d8a0118fa287a040caa314d223cc101407f94a6291451b8979149a265432381a5065635aa019c8fb0a86184a018c4ed1bed00be1848112805b01fc016872b0c96235c0178033006223e435b88db07161282018c56311be00b4395864b0292235a016c02d119602044738083119e0b4c43688d3005a196c465402d8eb2020c467864b11ae02044738095118600c446f802d1f0a22ea016c02d005e059415484bf01d900c604a87730102239c04188cf006200b427a8f850e162bb446888ed117e2cd42eb88e2812b02044738083119e17b404a84f50ef5025604a88d306a21d6404088e70106233c2f6864b11ae00b401788df09663e1416188bb062a22fc10980ad0d660f8a04ac08111ce020c5b588ce8107192c46b808111ce00c4016812701060f5c25d84c311be22ec38784e319d2232c45f825d012a1dcc59a81d1054e06141af88c2812b192c46b83d7098622ec093849911f202542a8822911b50256395864b012a235a1ebc64b11ae126447c8083024e0f3c04088e7005e00cc1eb88bb19d222fc2f1856311be152464d8c1687af126447c81270c96235c0168033093e15442a488db11be) (ReplayFast.packedGroup 6 0xb4c696877b007211fa13fc69712a614444b8407b824e137475584f309d613bc03d86971182254c391898c8493049c26e8eab09e613ac27784b10d6e1bf403d810b8d2e042a11fc6db0265088e13f8a008437118c5d98b16842f2184431878916f62c5c2064205929a26e42b589ce834334ac50f89d31d8625444de896f007e18020c3ca71051221d44a3894f128206640d0885d04ba16d417a863d043607ca08dca0b040a2632048c0b112b501b62e8896480830a1c2de8087024e088c516806d1406024452686b70de6284c52285d914a6178466885d50dee046c17d899519b61bd40438a0312b602ec4e382a91442083444b8165077a2c843f384310ec61e3c11980408237271c09385150a6e14cc6708a211ba208fc4ca846f12b5024614386cf050e049c0438223012233445228a2d12f217744ee811b138e01b450188ab0d621c143598a131442083435789af164a336c0a48a3f10be218c433895b0ab61e6410b8733191a0c6c342411d8a6e18cc1cb8e9e8123021c1438223023601b41fa812704920bcc1848ce1135e104429b8187012204742ec839708d61b5208ec705050d0246043895b138e0c7c50188ab1442083444b816515e6156c430885f10ca1cbc3ca87fd092e0bb42c383790a0204740484187824e02a44e3831f0a6e280c2768149091e2884106839515e6218442f89030e5e1e540c8849b030e0bb2124c087050e088c08d89c700da28b40938249035a021c50182870b7a256c1dc89dd0b8628dc6e8899508e23aa21dcc08707ea049c1dc84e9144211c44ca82bf1b9609e45d880ab090a18d474f805e8773049c3828a2108e2265415f8dcb17621faa124c223049108fe09381ad8152388208dc2870446021c03686b114261abc11184fd02363344785411b8446046c36c8a030b7a01544ad87070e12294c38c88971ba222b405d899482371c1c2ec406d810e0a1c1118a2d077229143798def023627742ee85c312f228dc143812718ea021c4ad89dd0de622ac36185bd0e0a1c1c5108a8911b2271c0b28dd1132a2d5c154875b10c2219443387890ffa1ccc05b82890b0e021420d835b06ae08b409184b3038601b208dc2870446049c04383b9148a1bcc6f78a2d0b7a046c4bc85c5047e28da08dc287010e29142de84b9146e1c140438a211512021c522812709b6152c055863518ea256c38389c702ca22ac08d8ca319c61acc1c98ce100be26bc35786b100de082c133819504561e146e58a3f142605dc0f782a50f5a19441fd83f907ee0bdc0de411b810e049c63a895b148a1c1c4e381650de622ac28a852d17621b5c509820b032a39ac4ca8b5705521e1c3ad84c90f32219443381ad0a0a1ff4399858902360d5a2a5c12709162ec436b819504f912e6093823f97260efc11f43b9824e088c2de8677157e152c5298b93047f2a640a88ac684471b0c2de81270dfe1acc3808703000608fc25784dd15923bf43788a9b18161dec15281331bba0c7c25c8ac106621a2450c822312e10cc619885d711050cc64bb85c5146908fe2de8703024e1c0437f8331077213bc2798c471536011c16b86f1026612d438d85d5143e27145008a3508e208fc4c9471b93a626d44e789d708e208fc4c144b59292175467d43b986621acc00185bd0e061c0437f86f10d562aa43bd813305b2302c25a83b9106633ea25ac96b0bae28021dcc4b5143e09fc25f83b8896b175c411847112c10cc62de87030e021b0c34489fb06621bc43558aa90ef628c416c883308031b244c643318e0626fc093870114321b0c34486b3000612c427784f313aa254c23181650de228c42a4881b19250a1e2de8127096a1a5c6fb871b131a081c16b8b6d15522b2427c89d5096213ac7558953050e1c3437c86c914610a1e34b8a191bee28ac231871d050e15245ba87dd16421cbc0ad87f910c230e449b892f066210043d784b28e3b1c8c38a86b71181081e34b871b131a37dc4b8871d05a60b644a9820714562a6c2e58a271bba3aac28886b70df6230439145119d561a5c51589bf131a37dc518866f0f121e9c430890b1d2a000c35f876e840f1a5c6fb871d05b2254c16989bf054a25c438d898d0b7a00e451381a50e161be450c8a31064a2b9c55c87890a221e9c35e877080731a5c16c895305a626fc0298971131a049c01c870b14321c8c4fd84dd0df228c41038b93153214f40a88c0f1c3a1ef42bc42078d2e049c16982d912a600e438589bf14321c8c4fd86f914620a9426e83250f0e21440b289d509a6081c5058a8b16e1081e01c89bf0d76081c35f8cdf134d1c8e50c89bf0d9211bc09986b714151c762de81270d5613bc54b809315351c6e6fb85bd024e0b0c3bd8ac909de3aac38d8a9706d22a6a38dc697024e16f43bd84ef13aa0d3c023895309d612c41618691145617245138365047d1a4634b8a19086a1c3437c8a27137e28c40b2874d10de38cc35f8a0a8b1305945f88587082610c426983e30b1117964e785e31401177e4ac8a01142234c44c944d189a2274a2e8c9b50bc62712268c5d1143513266a18b3b15cd12d60438a4b096a28e40938a2f0b7e170c2e2855f13be25ec27787b2896b021c5258127145e12d427789df0bba17544bd84350abd12d62de8d2d0ef61aac3ff82d905a6157c23fc70b0df2008203dc49300f50a5e14b809a810f))) (q (q (ReplayFast.packedGroup 6 0x2dec1d9819910ca1ff442f863110c21e2435886c305e20dac1e383c509ba071c61180af095214f42bc80750ce20cb4139806f030607bc1048399091214540978cfb13b6134c3ce412f83e22a04097897087672ae40e381a086d7034418282f1073e049c143800f022e01042fe8ac9054a0b4c14486af0d621acc35684391a29045e182828701a2049c26e8041095e34b455482f1001e1a8c1cf832d07a6122428a81170d6a1ae437e8e1702d2000c2d1880d102621443fe8c950d2e337c4df4117824e137418280d11a5a0bc4554832d07a6122428a82d7095e1a8c143800f0abe04cc0268a871ed23b9408b82cf0d8a14ac088432d824e13745cd842909190c1609384dd0ab20c1425780a6860b03441ae428781a2049c1438e9318d10a1e09383fd0dfe1c34068812709ba34ac178839f051232e42f3828685130d9c79480410d4606942d388150f1e0a2418286b90d7a04cc1e48d54860b3bb434b8e2685e3049c26e84ab00220bc4253425f89a631543e087c715461fec49b843e825f0104093847b025e22144a389b5138626ec4de803f09a6150c1fb8463165e218442f87c50f3218c45f48c8d13e201443db412f8082021c093847b16f209744318b7b16661a1c3a8874f025e30c450e412f882e2de442f86310f2a0c7c12e89f10c0e0bac17b80511a0a22642d7889481a3049c020808701a21bfc35786b10d661ab42578703001e05a40018133009204bc16186cf0da2349c13b8385030a03944538cfb00fa25dc4e28a3d143e276c2d7803f09a605941598251127e0902072c00301ca27644b389d5136a39e45f540e581ca25444de84cb12dd0396072894119fe25d44b6896509a62cbc578810081cb118c6368947137e270c2698c550c2a39d448740d1824e1374161877b02a6035c12f855f001e0c144ef80d10d4617f407286e90dd601a45b78e2a81cb049c1fa81330e2a0b3c162831706c22e3c74d8ded073e1a3403740d1824e13740a980d112ba288c2698a2f0abe01040d78367051a272437e813301ca385c0b48a41162e20a441287c515460dac47440e5824e1374020815301a22574517855f035e0d9c14689c90dfa288c2698b650926180c35e86bb0006285408880e510c221943e287fd18aa31341c285150911039609983670b3e134c2af82c3008208fc19687f30dbe10ec25980e5062e1ebc3df8ce5076606fc3e38ee10ff60dcc61d83fe860b049c12f800f0abe13740a980d10ef6010434b895313aa28642698463003a06bc1b381cb007e1bf409984730d7a1aec0018a0b151624dc3fc87f70ff61fd43e2879916f62a8c2338c55191a306c18287f3082a3d7a239c4630b0228a40b48b17105220943e28aa307b20dae6cf8b2e803b1a5c4ea855f1432118c02086a3022e1ad43758e1719ca066400e41178d2e28644ea8041026611cc35d811684bf049c26e8153015e1dec02085e70e161c341fe86f90d460d9c0248133025e097c34b895313aa28644df803f09a60acc18a875f0eb21d744088aa30f4e0dac63f8a290d7a000a0a9c4a9151a2b5c255815318f5097e09384dd12ba277c51189c91a9a00fc26982b30fa20104093875f0eb22044551836b14821af435d8003164a2852108cb3716f62c3c108825f1a4103f62a4874d01fa2d6a300c829104a2cdc551836a8bc3257451c89df140a3644612401d803a2d842d2418f80de063c6a544298852332400845d19736349c04e8e9d099911ce34b8a1915162304362411793aa28a408b8473141516d62af86a31c2e3ccc5a0456f80920f922b5c2d909f20e5c1f58cc28a97049c27982650e02051c288c32915a1140629e843d1bc1132637f84af16da3a3a1c8c391151912e625f8b0c8903255450d86ff10ca219c3fe87331b3625cc2578b6d13fa378c25f81aa80ef01dc6d8447593a214fc4e9446f89de12c44fc89f7003626e44e78b170e3e0402235c71f162d11863cc8c8c88bb09940a34439800604cc0b484391022218c36d86dd16f2034c2a189bc887304cc6888003024e13740b485a30b4a0e7c0cc84a7095614f40a880af18c215e44308be50f12339476988ff1a56373c78f8beb08b910c62d78a1c87233394483814f0721104e0208c111d16218459b8df9075e218c5bd846110be18c43cc87950e5e201c4328d411ac229fc3408b170cfe0fec1fc8c8d1faa182c1ed8673044e273c0fc84e3020e160c1578c730e7d012e67d89db09a6376a003c00700950ebe73489f8838f071c4c9437987ee0fec02081070cd2040c34286531e09097e116825e865302a45d886d705f5096e17b8103190a0d5a080c46308e902e61bc843916f6191c3408ebb0cfe096c20984650fa61f543dc806707c60ebc0808159065202e43a144118c8e0c0a1f9c56f1a25016602e80588773064424042fb85aa36ba154c06f0915082602e86af0411072e34b89d5137e25c44a98127001e072a146c12714462d941a5882f0ef22e5c2cc8d568467157c093869712a625c44df819d1bba003c4ea81cb94320d2c231882f0f562e5c3638fc2833b1a5c4c689531d5609fc37d871c80c33aac517895d132e27244bd80610df604cc032819c80c325744cb80bb139228544578041144601846c88d4d097e0ef428e8b210fbe1f9c22b8431100a1d8c3c783f3062a0a34119838503960edc2ce428785b2) (ReplayFast.packedGroup 6 0x12c40208087024e22244a489d308ea277c4b389d91732276c28d86170cc61fd4412858702c2327c0ad8c5a82171a5c48f88c1043503f6025826a81cb185c10d40b3930625244e789d31f2a26d200ec04b02661ab406886b9024e1bec00e828d0dfa1adc35a80e51dca3aac5e184bb021602ca072c127051a1ecc69681691f2e1a8c7728eab1786385c533401d809604cc35a86ad0df61adc0688041024e1dec37c86e702d2039419a80df0bc200747b440e58586012c09986eb053a339435a86f902d21dec37e86ad0df60344093804907ca01041fa85fd1dca3aac2af8bc306ce385c7b481bf0b62118c25d8d451dc20e0c414838518cd012e068804107ea049c36c81210586012c1b481af01fa050c35786b10d6605a4066849510ee027403789070b620e0c1c283950e0633843808b191822061436d80e510c2287c67d89db140225dc4e2875d09762c6a0a1c04b01fa04840d7804906d20b0c06883f5024e2f0c0e384eb0e1e072c24a887700de241c2d88383090e0e540a18145053a352c53e8678828b0484161812701a2012c0d7804901fa2f0c0e384eb0e1e072c24a8877028601bc1fa89070b620e0c1ca848703820da41b3855f1d561b6402083170e621afc35e81691eca385c34b8a0b060626fa0a1cd47028a050c14e41cb8b2a2b420e3ceab05861b640938ee50a92071c279811307ca0db45ae41c79d563b9425d8369039606bc1b382c300820fd409384951ed221dc01f806f120e06642d88383070a0e5462a87c10f961f1c38a872b099e1fec703849b0b16061407181d281fb048402581af06d20b0c36c80d1024e0d3c3bd849509d603f438a830506c20a74057888b160612c402083f5024e120c242806f038e0e0c7558bc31ed20d9c1cf849b039600fc64c4305892a06bc1b482c307ea049c6de8e05090a01bc1c18907078607047128da7001609a40a1837081fb0484093877b09d612c4068804b069e12541b482c30db20fd435786b10e061b440b48c1104f21b6c242806f10c221941c1872f0ffa0e7c3228497040a27e2025c1210db20344020812700960d3c3bd84b109d603f437f86af0d621acc38181691822000c6308ddb10c2219459b87fd1bf20a547688615082503f6090804b024e1dec27584b101a2010407e41c78a7a144c60840fd9d563b9435180fd1785012e09080d10082012c0e38eab1dca1a8c2a48bc3125612ec3978b5b10c20664151cb2d19c9071e02580d10e16051c2af86a30c8e1b6402081271d5617f43518bc31aca11f427b8c2511d5051e35d893280971c0409081270096037c0a3404b81a21b643588c110d66000c37f86af02d204841618041024e1c0c6308861166e0ebc14a804b063e12042d28199151a241c0568e590da20e22090c1270242071c279851118d1071e0e38121024e0a3627980a718d1071e090812709ee31a2090c12101a2071c4fc87011d55071e090828d038e0a8c38089d285e31e2453841c7860e0bc414686d901a2071c387836b10c2131c18286bd11fe0cb434b8d8a86d702ec3c4872f0cde26d425289ba865b1c3c3b78419098627520e3c28d0242071a183c2f1051a048435886bb0d7e0c1c0e3c1c714450c1e001870f060a15ec430878914e21c4469543058e1605a2178c28d024225247b482a385461c044a842a38d66000c37f86af02d20bc435980030dfe1abc0b486b100821c0c26189bb0546154461289c085e319bc59d8b788547049c4de89bb09d615446968ae912c90a3609081a99316059e3808f2882430a340908943130612fc794887d0a921bfc35786b10d66264c4c881691312000c5ba83f707f624bc015885f10ca1e543cc86310ffa32344f881a91679048614685490afa03440908949097e1f74397886102ce1bfc3578f6e82cf0484146857d038e277a090c28d0a9215f436c80d1008212ec09081c712ba07343ee82d30e5e21843e186db00061af4151809302d1048625d854900821bfc35786b10d6605a4001832b0dca218442f886310ca1cbc3188b7b0ffa1f741d380c11cca21d467d894f07ee118c4f8812102ce162a146c0d1139e261c448857d0db20104043812708f60a3450286ff0d5e1ac43598a0113fe05a460889f70006118c1fb8b2f1776217c30a861b0f321d446468050851b03446cb41c7838e1a5c143c6c91ed1071e068870d038d09ce25c8b0d097625220e3c6970abe3da47558ee51b9a275423184c307021cbc3fc8861126e2c7c50586bb060d04be22384cc822f2a4c24f40d1822e0c1414380d1024e0bc4007839f038e04cc097870306ce3ca47b48bc31dca157c020812703960826156803f09a60f643e087c5154629a4414820900061af470b81690cfd08264778c4b1845072e2af8b6508c63312097c1c70266049c09780d1060a0bc41cf8287001e045c020871512761abc35886b30d9e09dc0b4857b1a4e061443083850f8a039467d8977143e276c2698c8a838f049c1b58287001e045c18280d100821ab437e83670abe08cc0e3412f824e0a1c0078117060a0104169812f0d5a0d9c2af81cb038f277c517895d051a2722097c2d3024e0a1c0078117060a034426e8041025e157c0e58020825f04cc1698127050e003c08b80d10d5e1acc47f8f3d008203441438305022e049c00782a505a604cc35781690d66000c47f857b10c6)) (q (ReplayFast.packedGroup 6 0x167c004801d010e37dc3568a4d0c821acc4d786b1142628b430a812709b60f3c33b88ab0082338c66d8ca30fd6122c4ad839300de064c03f89c70e2e0c7c5bc857d18ae218c432839f190602e203fc6b3135e1ab4167839d0e122a2403f408f98d62e4c54c85e90cbe245a030c3a90e6d002600e80870012271c52287071bed0026043801d1b6e021c00e8009063e293400e8fb880b305941598315011e03ba004c087003a2da400e8df300121b641728087003a291430187050d81014e0818107009707dc0fa86848013021c00e8a4511562884025897900a6284c05e83fb07ee150c592886110be219c59b87950f321ccc646806105ea0fbc07281f703f21a1427a815d0012016404840e5810e007445583f707b60fec177810706f219a43428333146e08dc0d385eb1ba2265205ec087003a012c51086d905ca180c455812708f6284c36083f907f60fdc2a18b250d86217c43387950f3218c4646806105ea070c02887810ea20984118822d03ee06f4305859902f50186043801d115619f2029c01d1be5012e00e8351010e1b640258a130d621c4a025c01d010e288445583f907f60fdc2a18b2510be219c3ca87990e663234025895b00a6016403081f505ea0baa030c3db00ce0ccc0fb8237033606f202cc01d010e2884093815d06b60d6415282f319e1014e2a18b2510be1e64646879510ce0fdc1fd83f9010e0074455812704a2095c342815d020e002428280bd0a2a137c501404b803a021c5108543164a217c3cc8c8d10ce1ccc3ca83f707f622ac2d781650636095c34283db020e002417780b103f2138a00ec087024e0074277804b0dfe1abc35886b30d5a000c099870316da1c04029807d143e33ec4538977147a27142138165164a0acc2d7831f04b62184433825104ae1a143c4857f001202dc50080af02a6264a029c04b0d5e1c0c02c80531385016602586ad02661acc001831f00b1014e029804b0d5a1abc359800302661c0c38086ff0d6203940b48041128e26ec44289bf137a0fec1fb86150a8601845ee86db1cb60cbc42f825908c21a12030c615110a04cc4de86dd17ba150c42f886310ce396c3cc863116f609646468a810cfe0fbc30981f909ea056c08380b1027d0166029804b0d5e1acc00186ad02661c0c37f86b101ca0974380805917d6254c50585af14310166507843112ad014e00e812700961abc35886b30d5a04cc5b680030e061bfc0b483cf008211ec4b8896d12ea259443c861507f60fdc5bc831f10c2217c40387950c6227c454081f90cd20bb417b818d00a216743db83768097049c00e84ef00822db41b380530bda17cc351855f00961bf438781330c8e01642158061047e34d479440598d761afc02c4061824e007402985f30abe17b435184ef00961bf4099864705a6301c3878b6d008210ac11f8861166e16942d18199073e2eb46fa8e05008a01841d1853a80c32a34672814f024e13bc3f584891c5a064c2c84059824e1b0431b80050a1a143a025c01d00a617cc2f6812716da010403086b70df61ad435c816900060344161804b19b633cc02c8d7881a3385c07e855e8097018435c86b501a2007402985f30bda049c5b684ef0dd6042c3f58d7904ee357c672804b1f21042e093801d00a617cc03086b51c2e05a437d86b70bda1a8c5b684ef00820164244848b072601bc0c9827705e608740c181990b4a205459b873310523f0c34b8fb280c3034400e80530be6049c2af85ed0d462db41b384ef008204cc7cc80e51ed20acc7488f2905862ffc04a805d00c206641c840e5824e33cc05482d912761ca46d040d1824e007427780e501a23da416c8b270fc9039600e80530be6049c2af85ed16da13bc02086b50d720fcc0b48e170006039407ecf291f221a5c19b40e582a60d143748bd281a3007402985f3024e157c2f686a316da0d9c277804107ea04cc7cc82b31d223ca4161815317fe035c04a837500160174030819919ca092c19f82430aba1b04098861080c3191c2d288151022133c4318d0916f20614699800280a700740938b6d09de1dec35582a505b2014c169806108a60a241cf84ab094e0fc460786e902a2164c2bc8d730a1a2e6a030c127003a13bc35582d300a60b64152877b16da012c23f855f00c21adc35d8f7480973aac7948697033a1c2c37c82870265007602581330d721ad435686fb0d6e03440208127003a12c427980e50df23b945e1855f1c2e05a408585e1035e0922072c01d009604cc35a86ad0df61adc0688041024e039450289ff0df205a4500861701fa11ba072c04b02661be4093801d09e6012c09986b900061ad435686fb0d6e0344020816901ca364409080fd04420be40a1853f044605944b68a0f04ba0acc30b822e82872874504896f143e185c27f86388243253c29f895081cb012c09986b70df61ab435a86b90006007409384f302d204842588041028a050c4ae894f12a2255c0728cfa828b25ec4bb896f12da25d4072c51b01c9050e02581330d6a05a435b86fb0d5a1ae4001801d024e13cc09084b10286291c50a8a4107f603f45118041010e049c23d8f8703fa1a743d8838e8287012c09986b502d21adc37d86ad0d72000c00e812709e604847728697003a12c4515804b02661ad40b486ad0d6e010409384631c2e19fc10d882f0a361bf41a589ba8243) (ReplayFast.packedGroup 6 0x15f40c6806512ba134c5238463145e16fc13780bf0a5600441cf8cef007e05064bd80958d76025a032c4f300ca029c00b806519d202542fa85bd1e2a293c2ac81471ac901960d98a39002e069c0cd82cd09e6293c11480a906be21dc0c9817d12262a346728a0500ca02bc18b8d8b10c21cbc2508b110e8a15ac0a041b3834e066c166834f09e6005c2f685e70092072c38a41a783360d3c0d385ed156201fa0d3c19b0e1e288c386834f0b7a0b3400b8a4f147209bc11480a919e2044443b8bad159a1a920cdc97b145e005c527899702e628e40d2819b0e1e288c3868a47161e20444318229087d066e0b9889b002e293c63485f3155d06362518a46820301d42f1825f04721b1203ec0170d7a1afc08888a500fa380a00bc6b50202348c00b86ab05ae063400b86fd0df2385c5238a2f14721dec78b418d82023e1437e89c90df2291c00b81010df637740938b6d09de1dec35c8af8802f1bf400b417b82fa071200bc6b5020217cc4e485ed1472291c2fc897b1482385c00b88270c62002447b41018df2040206cc0d91dba3b820bcc6b51c2d00de37d86b5006d040652389df02f228bc2ea86fb144625742698b650d6e021c37e89c90d6a29040b48e170cfe209c41786310ffa040469b417982f205ec51c86b513be291c2e486fb16ca05a45238e170cfe209c31880091f6105ee37d8351024e33a42b741798dfa27220b6c3eb0921058617c86b9000505160a28697123d03ce2f786f9059619ac0dc8ccf04263e7402380f3066a1bb4150415d86d21c520adc5e7086a00e601c8092828b1adc6f281328287286c05a89fc827f002464340b58a9214fc09986b7010d016601f831b016a0162098cd7719bd04be6a28b1712cd04864e282ab1325042e1688fba81fb274c2e68a1a81cb313c21386471a15034e1e08bca81931a4c26240bd813a187205cc2c908d20a7a052c6931431010e02182d5014a15a205ac757093d021e043807481233b6c624407d83320b1c6c7407594161a7c03a807d106901d65058075106901fe0668c6880eb1c0c359813301a626ec03a896d14162fac3578a0e80eb049c505807f00ea253c04a85f5142233a450682e10122282c0438133154e1a5c4fb84af1429021e50586f1106901d607082d716da011c03a8087086a17bc6d18365159608f47ce40879416283404389f7017220d2043c087141501d65b680e100ea145405e80b513ee02fe693812f173502d650582d7012202f450685c3131202d42698b6d00ea225405c8a150a46149405f86fd0df226ec5088165076a118c31187f91052151c58a867b0ce502fe249857d0a42192205cc69f00fa1bc405c8132817b262416b80b50bde2b244fb80bf142a1acc3788703000604cc1b789ba817302d45058aa713a202446ce82dd131211c44dd40b580fe282a04ac2e109f1024634f89d117322f3203ac16d13ca282c03a8087895e20d203aca0b10f6282c03a8a1113ee05b44f28b6d13a2282425d8463017e285435986f10e06000c0998c110b4226ea03fca0900eb1c0441a406188c63e4c495404180f201d4064401d8c8e30aa004c087003a002428f4031855a29ba004c01d024e02440188087003a010403f8a03017a1ac450986ad149a02e404a89dd00c228dc05a8979001219043598a4d1426280c41d802b015e031204ac087003a02d44bc8127012202f429986ad0d661ac405c807f09d212242458393072e01bc04a8ce1032639ac41d40b5810e007405e86ad149a256c05c807f14061acc4d786b11426002432083f707f60fe436188ab024e11ec2bb802b10be02d43ca863113e2039434e87690ac6126432d81f902060bba072c009010e007405e86b114261ab4526807f140615dc42f86310172190401583fb07f21acc4d7895b1156010430a8a8117ba149a05cc4b101220074043807f1406002409380b9017a1ac435986ad0a6632f450989af149a12242a88a2d0c2a13b44ad84c1012a0e4c188806f032609dc15280e5132a3b2c1ce897919ce271a072c32b1c7229c205ec01d1bed02e600486770c060074043871916d1024600e80911bed0286646877f02c10246004801d010e288403f820d140622ac02086b10d661ab450989af149a0fe41fd83f70c8215dc42f88630f2a1e6431881eb16f632344f88607044e192c157867f0b061fa203fc087003a01fc4ee8009008237dc51686b30d5a18544d78a4d0c8202440ef8009010e00745168df70d5a2934320885f0c622a040f786150082049c03f89dd012213642998489070a2184403859d030a218c5bd853509da0e3433f868108ae093c5a680b901421c2429e8d928173049c26c853519c2017c366822a8143002400e80870d5a2934320885f0c622a040f7861500820e1443088070b3a061459b81270d6626bc33b8603072a1c2403789c70306339c0cc897903660282048c6ad149a19045108a8905b501fe048812709b6002400e8041010e37dc516807f0d621acc3568615146e26bc5268b9315320efc2f886410a7a0544057897919ce271c6da80450e1214f44d78a4d0be225e467389c70cee23942bc86db0b761114430819907da201c3c483850b3a0a440c2839d1329024600e8087024e37dc35886ad00fe28dc5c98a9909c2113c61b407f803a021c6fb86ad149a1ac4004812700fe14cc544817880ff)))) (q (q (q (ReplayFast.packedGroup 6 0x2a8c3788999163a1acc001418d986a3ca20b0c435132501860d48f2902a6250c77f84af130e12fc2be865d0dfe264c4c78703130205945b680611305057e3818f2882a7049c0a98c6904ca3ca20a9c127131a13cc56883290d150546004850282370f0420141119c1e2612080c0090c1103e629f84bc81d7046c4fd40bd910e15c204fc1611e4501f609980211ca501de64989bc80eb1c0400b4065938627144c089c100ee2592010c0f90e29005e093809f00ca137400b807d00ea1c343858020813f01f403a8065002e1c3423f84eb039901f603a809f00ea01944ae807d0962134c20f89de80fb15f403e8a3900ea01944ae8a2f002e02f450284dd0e1a27246a6845b12f6171415980eb13be044401f81990202204c40a8761099e03bc0e9809d058636a2080c06512ba13742be801700ea1c3422d897b01d62724159807d147228bc2e28d4d149e169c2d2839f0bfe129c29e810119261af44d840eb89ba03aa088c0bd140a13742be801700ea1c3422d897b139201944ae89df007e054429e8111087a2a0c05783150ebe20441cf807d147228bc4bd85c5002e1aec31f415180ca257403a80bd140a137438689c90afa005c22d897b0566353403e8a4f0546040643088650eba1ff45ed85d0817b01f451c80bd09de005c5278493162205440cc810082a32a3467283171235040603e8a39145e02f427789df0b86005c527854916b502f600b8a4f0a92124c03e8a3900ea02f43fa879f083e2c4205ec06512ba01d438689c90afa005c22d897b056601f451c8a2f0b8a353452785490926161c28a80eb13be2c4401f879f0eb21f0407780bd191503ae20f807480fb01d403e8369132d01f6140807d00ea1c2c032801708fe13740e6407d8e1a01d6032801700fa01d426e80eb0bde333c2048b7d001e14c45c98a991cb2163c24540eb80ea01f4032804501d6040409cc1391726164c5a34101802e0632075c01700ca01f403a8101004f0b1c02280eb001e13740a980d702e20544253802706721cd46d386651191009e26e80d702a2129c7ee82c715921104013800b01aa112c1ca8e07061a017c10f824682a3210c6328ce4820301d403e8065008a03ac0078a2313be2d9452387ff12f613744ae8017149e265c16980d9073e082206cc4a70956054406c40eb8e1e04e203ac0750e1e291c08087ff12f6005c5278a0500fa01944ae8a2f115e1a7c4e482b303461254161887710da027403789df120e00fc2618199166a1dcc3bc85ab154634f43b08829177a2ad407580ef00ce02bc0af83b7053a3ecc18b819b0e31068e08080171eea281435e80171aaa265c4e4806512ba000c57f878910c2066e35d8d8a820301d42758d2d00f901d600b8a4f140a01f4032895d144612fc03a897b02020b740a080470336265c05d81a3020b1af435f81690209068e4cb85ef002e293c0018e3f0f86248c430839f0f1234ec148419b85ba17bc1b24101802e1c5203ac0170e2a005c6f38a05149e1a7c08087190d7601d20a3c343184501d603e869f002e293c5028de702021c64523864d0c9e18f40e4806512ba288c25f8a2f115e01d42b98147132e0b1c43689df16ca066c32187cf073e02bc5958e351c4a01bc0cfc40b08062baa0cdc5d70fc61cbc5bd87f90a52189c6594147940a005c0e4806512ba288c25f8de705021af467b4105805601d2080c06512ba04044cb80bb144612fc3f080171e6104065238a2f0bae01944ae8a23002e293c03e88af058e21b44ef8b6502021b6c5238a2f0bae288c4318b7b162e1aec70b4101897e01d455081f316ea219412c82530ffa14a203eca4700ca25745178017149e22bc51c826f0b7e01f403a814712f604140808a05176a080443081a3033e2cdc32c83ab0e1e00b451184bf00550406082870f002e293c0808bc309de04140328147008a25ec03e8a2f148e28e42df826f144610fc4308b3717022d04587839f132e066454784a701ae15e42228bad116a23541c48d8101a904060a3897b002e01f451c8a4700ca257452783cf1ada003c5118b6508560402082c07d00ca005c08283cf1ada06360078714820b051c4bd8017145e293c51c807d13920c9c523825d00ea16fc137806512ba22bc0cd8b81195e0634502847d176a07cc20886590756219c20e802d005612fc23287d300ce138c08281591ab1066e5278a39064e291c12e85bf04de204459b8863105210fc256812b178e1a1c03386251981063600b8a4f178613bc032895d028e25ec4e482b3148e097403e8075145e28e42df826f115e0e7c253853d0db6218c4338b7b0e662f1c34386271c2e189421986bd000638c42d7811f08ca01443eb414796da051c03e8065002e35b426e800f08b600820a3c1c9002e01f403a8a2f148e28e42df826f00ca257452788af06a20b740a089df1ada003c5118b65085610fc362886110c6147428c8210828313bc5e6407d802e05045e184ef028e01f42fc830a80fb1aec0a38a23002e293c0a08bc309de28bc5238a390b7e01940c6802100fa2c8a0c6c63709de1dec01486bf091214340024147802e293c0a08bc316da1aec31b82710e1e0b0c5574141945e291c51c85bf002e09bc032895d079e051c772800f1dc628141c284c303a205020a3c3cf1472005c2be818d09ba051c04a85fd16b1051e00b83cf1472) (ReplayFast.packedGroup 6 0x4cc09d8bf5020a0c7c048800f0d8601846cb882d10c201fc1b58f6883431bec03a8091001e13ac36186bb0c6e0c84138877b05b209fa09dc0751e46024403a86c306ce013403a84eb054a1aac2fe86c3054e0acc03080cd1ed1024627580750d8601340488f9903160a9c15980611ed20d7c08980a91af608942b58490821b33ec1598976812301d436186fb026602444368f99009a000c2af810585f20c7c0c5869704ba289c1aa84211c7902465fa86fb009a0b0c03082d9000601d43618133020a365c34b8367012226fa082c04d00060b0c03080750d861bec0998ac11f32242c0c540918d2e242c4a982f10f4d014e35a8091009a000c35b80870df6041437c8169021a259c4ec888913a6276c25780170a36185c37e89b506320be466f8857109e20643c988f70c16014c176410d8dfa1bc437c86fb0d6e021c00b8f23021a331209cc3a50cd1043600b851b002e05a402680031c2e337c09c88590b921ccc0864139809a000c66f885710b22dec3998b17021b312467d4105939e1be437d89f913fe1adc026800302d228042e484630dfa26e437880170ea6185c09840918dfa1ad4048853d034a072437d8281009a000c08286f1087a005c1cf86f902d23bbc2d48815166e1e3c4148ed51a0604345d48ed2820b0724140804d000626e40a28319054e005c37f83d081231ad410881c90df60a04048810518d22542082c6fb09a206940e4804d00060a04070813b06a21be40d040918122041435b80870df233ec0e8880d1b620a3a082c04d00060be442686f919f502460268003012204ea04cc9b90442270c4e089c5128e2cc44da404d809a01d40e38f230e1e0136026870d038e07fc02680870dfe005c0e389bd020a270435e89c30df204cc328821e809b071c02681050d7a026409c89c50442270c4e089bd0d66005c34c8617136e3cd45b681ff1e3e088c04341398e0604e2111c1d11019071e0e386b30455081e1048016838f0414513869f038e06fc37c83510d3e071c0df86b7010e1bec09386f1002e01340a286bd02d202640308a2913f6008c50c88c1145607445338723101a27544a98db109de2f044b841df8d3208420e3c1df038e026403083250db2041435e8a291be204fa026c1050d7a026402682230dfe1be400b8133044e08bc1038dce845f088c37f822b8d2e005a113c70d0447077c11186bd02d20134082809900c21b0c34b89bf145625c451385cb0b69088e381870f02731bf41118138809b049c257804d038a1af404b80870d72088e35e8169002e04cc10f8ee4838b0ff4093404d895e1c2c00783cf009903c6078801701ee1a640e289ea843b217c0b9c79902a1041635e86b3002e008c08281398d7e021a082c1730d7a1acc10e870f0e161bec099809900c204e46bf886316f6005c11188610f123c8c082866f19f5041604c8061043a1bec09986bd020a1acc00b870b0e1e05a409c8d7f10c62dec791832502e62a6c599813f12e905ce3598127043a1c3c3858099020a05cc00b8363033904e627e821d0df604cc093870f0e16026408281730b3e1af429e85510272218c5bd822306c632ec3b783d513fe25ac5f58a0084470874387870b0d7a05a40828223137225ac50085e51665088e093821d0e16003a09cc099043a1bec09981270e1e1c2c35e8169020a05cc02284c70272003a10ec6b3002e1af410e86fd02661c340b486bf010e087c6628016843f150c0e88c20843b1acc00b80990d72056c38a421b92820ef44b541b7828a2fcc4fc4105824e1af404c869f19d21acc6968b6d086a005c25884dd09d606dc0a28105037e1bf47918ee5010e074428d85df0fee0862082c6bd024e06dc04386b3002e34b427584dd028a10d40b484b119d2026403086d90db6217c0e889f912a202ec082401189ba07cc246839906fa004210cc5850b0e118c34a421393fe28044fd89cf040a18542ea846a84231bc400b420f8e06005a104c6f1037d0806216821883fb10b4211861083eb1c3c77241f389ba2a4204cc6bf013107ae25880171ed23aac3488bc281331ae404c81df8d66005a0e5c0170dfe0cc43448a270b9625c204cc1cb0266026404386bd198a150c043813303a2217c23b86da83a31e6428d8150839b12ec269894c8133072c361836901321c520e5c133010e049c34f84eb0e1e1a5c0e58ccf0e1626fc0e3897114560b0c4368c9d001e27ec18186bd0e31072e093870f0d2e13ac3618133010e26fc513870b0ef6108451585bd039625c40e3841116663aac30086bd1451072e3858a2b144e04cc6ce804d09ee003c4a980191d55071e35e8022838b26dc4b489ef13ce27342b6894a8383000c4d741bf826629320dec3fb07ee1a6a0d9c30112c906a6133822a834f083c1f1863a834719cc340419b88360f6a0c6c113024d045e08b83b082e30af43f78ab706e2035c0b84087810e282a0b3c4d7153d058622a82a882bf2e4c54c8cf50ace35ca04cc6bd0131015656982a880870154278804319b5021e04386931425054e51d86b714190186794816117fa265c37f899300ea262c36c815315b6057c030415397fa1ac44cb40618d6626044cc806112c2054c4a1897f11fe377c5d241618de22662030c06102c2059c09e898282cf06340b3865d02a6250c4c58987097e118c5fe89970e0626040b2858b0fea)) (q (ReplayFast.packedGroup 6 0x7c016c0cd032d007e00c801f096212fc696894712ae25040318cfb009e254a00fc0870926006402680030d3e00cc0d782c306d21254436887702d202740378373120e066400f894719f625044a48c6d04aa06fc28d8210803f05a400c801f137e25c451589d5052632da00fca9b02d2006405a800f009a000c0338f4b02ca007c0868977114e276c01f80ef0ebe1d6456a87c70e56074c0ea84590f9e0624128802c803f059430a812f1052209c41788070e5e18c43fe801f0f9e2ebc2e38a8080cf006434f8965138627144da86151e462d8c1034033810e006405a8493009a000c030841900ce10d4019816900ed019e0268019016a124c20c8061010e000c03d886d023e05a403b894712ae019c67d4077877a3c6c3ef89c300ee271203dc04d003202d4249841900c601840438019016a124c0b4807b0fba399410d8947009e33ea041c6ad037d01ee0438019016a124c02680030d3e1f9c397878f0ff2218420686db037e1ab400b851b0431019e027894080c7047c049404f8cee18540b48bc700ee209a019c957128e01340018061010e0064007869f1a5a10d45b681690106252425a8615042e01ec01982088033003c0268003137a018c070801912de019c0918a1f009e27e4161806102521e243d3890b002e1bc403382c300c2003c0918a1f009a000c4de801912de018c070804f13f204a43c487a71216005c43085d302661abc66a404f8d3e04c402781be8263019c16180610262005c007804d0ba6048c50f801912de26f43578a1d17d62862098c04d0006003c00c896f137a048c50f825d00c60acc34c8c0d1582279a091c00f1771047e37f80170586056a033c00f00ce2ee450f406780ce003c0278133009a000c4de831f023e1b7c0a280170d62304208fc019001e208c4de896f009a000c027813304ba019c4fc831f00c60acc070886110ce16ac3c4873302520d541798389163206140e78199151a241c0568e5880cf0134001800f137a013c099831f00c600644b782b3113228640918a1b0b8a0c9c0988a1f189e09745bc886110c6219c59b8b7b0e66212c7b3868706b6047c1db843302b2019a098c00f0dfe01fc2728bfe8247003c0498a1f1432013400189bd009e04cc18f801912de1c543578dba809f003c02740f390ee063c697407780123aca00cc00f00ee0062078c00f095e13745434077824e12bc7724019801e2ee40078019009f33141084019809e01340018133001e26f418f8e0b10c22cdc62780770032021c6ff8d9d01f90066027804d000604cc00789bd063e382c4308b3700ee287c50d89f900c6038400c89d31b3a370c3f480af151a06645878a1880ef013c00789f900c6038402685d302521e2443080771c1604ca03bc06301c2013400789f902521e343b5806104221a640db89e716da274a027c0770de2003c00b814500ee018c070804d01e6013c6924077801e27e403180e1009a000c09980f1002e051403b88610f12057409440f1801e27e4099804d000626f418f806301c21bfc50f86af0d62335404388610f1204a41658ccf096207a43f44063801e25440918063001e04c4078895102463c5437f89bd009a000c3788133063e313c7058861166e03f2098c123186a03c2091c12701e2003c22e895081e303c400b4119869e13cc007804d07ca02a41af8049071235ec0b640f1801e3312072c59b144d00de161807f1dde003c0268003006e25dc4e2810d19f6276c0b284d3007e0464099831f19520bcc58c8185127e21845bc88e117121aec07240378586012400788bd00fe00dc07889b5011201fc0998347136e37fc6168086806f0b0c024800f117a02240268003006e259c4a0846309a6059408c81330c8e2de443287fd0b1614f467f8dff000a2b2208cc049001e22f4161807f01e31adc378834701e100de024800f117a022403f8eef009a000c34f8105129221d408c81bf0de2005c01b869f009a000c08c81bf0d6e021c12e8d211052209c59b8799195e013400184630a3604c400486290c56168c09c85088233191c636410584ba0134001869f1b36214c18f82f9040d022603f8049001e013400189c1143625cc51a89d708c60974082813b117a04644aa87f910520acc6cd816509a6043c429831b050a0c7418f8215011206ac09181530a82228209dc7a7023316ac3ae810513ae25cc0078a1b138201fc02488bd0586255437782b302ca134c01f8118820b1a7c08281bf144e1a5c108410592e6270403082a7009a000c740807f146a09740078a1b020a32c47a98954820b01343d18ac1154637fc6a1808680ff049c37f86a30dfe1be4099804d002e01fc34b8e3280ff04cc024800f08920134001801700fe1aec048c697137e28644b889531516387203fc04d0006003c6628697137e25c44a98e1f1451003e007812680eb0ea43a5400f8e16003a00ec04d0006018467e8c2318b2398a007c07f003a01d43618b6d001e3aaa00ec07f003a1aec388401d809a000c03a86c30df604cc275807f1a5a3e645b68bc3010e02442618cfb0d2e00745134091863e20b4430872f0d862f0c6ae8e8480ff01d47918bf50276024454d800f009a000c03a86c30df604cc18f81050342021c03f82c3019a125443b806f120e06646cb882d10c20d9c5e18f690b56356a03fc1a1010e013400186fb00ea) (ReplayFast.packedGroup 6 0x1bc40438019001e005c07b869903a21fdc458406d81e2049a033c037038a007201bc01d0046003c01b86ff03d61eca01bc039003e019c0268133003a01b473888650ffa218c5bd8861166e1cbc0118019001e05a414a8097010e049c03b89d71292276c4ea89cf178603ec6238135097e00da03bc1cd042635740d5406d8032003c0a28c130d62005a033c0230072007c00c800f0d6e021c37c80990de2005c0a2851b03a21fdc4138bf702ca161c25f806589a6273a01bc04d000602d45c584c90752252444489d913aa059405080091a6e207440f86310ffa15fc413841b034500ce35b8086803b00cc37c801f00462a5c00f80390046007400b803300fe003c0924033803a003c38a8023003e003c01980890286024a019c01d002e006435b80870a36007c011812700660b0c01b89c519f6276c0b284d30eca0d1c5004037803a005c00c851b0046007c777803902d2003c0328067006e1ea43d58b7b0ffa04bc30b81f080cf02644e7896b07962532032c01d002e006428d8023092602d40488be100a712fc4a44033802e006435b80870a36003c026800300c2014c24980b501662f847cb401d8de2013401980611a5600e435880870046007c37f8eef02d20064007813311fe34542a18ab900ca019c688801d0102069405f87f51282259c28a866680671ac437f801f001e013437881331a221ac404386f10066008c00f86ff1dde0332019c0390dfe05a435880230dfe1bc40364023803e008c4aa813d003e289c351801f12e600e451989c100321bfc0b48a35017a3d22011c0230066021a011c039003e003c02686b71bfe1ac40998b6d002e1d1401182a50586018447f807715823374328813e806700e400c800f006604f409384ef0ef616f42f980cd0de2005c70b851b013e1b2c42c87330d2e3f0a066c03902d20b0c27e801f0032003c02681330a8623844308b370b4a168c0cc839f151a33945f2814f0af210f406d80f2817b2e1c0824033827a13f400f8039017a25944b88975006625dc19880cd0c2a00e40b48061009a000c18c869f027e0822066c03902d2007c02680d1000502f627e80bd00671bfc37c8032817b0024030801f007205a406680bd1682172c2af40cd8072007c0268003101a2054318878f1da63b5c7668f54817b1b0c37f816303962d0201cc039024d022e7d289be80ef0064007804d002e051403b86b7010e1be428d8f970646022c3f681508117018400c804d00061e2439786a704360ef45d0894680ef003c0a2801c807300e403b8b6d0d6a1abc04540778d5e01da049c019138225cc4eb8a3501ca2552048c0190a36003c0a2809113b625244da89670432329c08240918032146c5f0886f138a059467d4077802e00e400f800f0d6a1c5403b809101e201fa048c0170d6a003c38a8039012201dc0f58a86812300e4045c6bb006700cc00b401d8266013447f8d2b003901de099804d003e003c15282d7058601fc47f8145003b3d6400e40398d6a00e2027c0a909e60b6427c800f07ca01341f58cf104f635ec2484039809a04cc00c80391c36021c2a1804f11e62184397854b00ed01ee194856080ef0064099801f1c36021c2a18f1505b2003c00b8a870d32139c2798e5e809f003c06f8126807300e43578119024d00e616c854b009e2f5c1ae4025809a000c0f7808b05d60bcc13b401f804a007c37f803880db04cc033c019010e150c7ab800f009a000c36d88650ffa019c28b8b3f04321e72033c06d13dd007e00f80250dfe0064026800300ce032c4e28cfb114e37740b289db09a6049c257810d12ee00fc35880870d5e28f435681330b5e150c12882410f3a1d7428a87da80cf019c093406d936e2734636896880cf0094357804d000600943788133003e12bc37f802d1bba2a6c00c800f0d62021c2a18067105220943e28aa30dc225944da86cf08c6349c1c28c1f128d019e54d812f01f6118c3438e150c2a3e2200fc0250d3e007c104404b8c16012c30440398d5e05a200fc04d003e009401c896b00ce2534016812680cf26e400c86ff14020134001825d0b5e018e35880868073049c01286f1026634b425886ff003e0064026802d16da00e43588c12807326e400c8a01009a000c10287f5154623bc37080610c7a0cd2012c01f002e365c03180250072049c05e84dd094e1bac5df40398072013a012c039001e009438a403382660134001800f0121009601980630bde012401c80170d320064007804d0d6e021c28d806707ca032c4f486230049019e03185ef0b7a00e4033406380da0bfc031406d858617ea031cefd0072013c35b8087024e2b240318033007201b4033c233002d018e6958127002e006428d8061009a000c17c800900c631244a0890b10d1018e02680030f4e1e943c4879915de312c2814039802e10d42f38369007100ce7c285ed0066377408f8b4480673e1400b8699003e278c5b6886d00c60b0c0ce401f824e018c00f800f15c5007e031803300c2021c026802d003202d42498003003e1bc409988ff0f86218442f886310ca1e24397879916f61ff420680eb077a32344a3887500ce080c25d8c3b074e03043414067810e00cc0308019009a000c3e188610e5e0ef443387330f1200b45b685ed1a5620cc0c3401f803e1ad4027c00f0e2900ce00f800f06d21ad42a7401f809a))) (q (q (ReplayFast.packedGroup 6 0x1e60018fac80ef000c6e9406d800637ba033c0031c4501960018b4a80c3000c6e3405d80062952029c00315b9013e00188d8809b000c44b404980062a22022c00312f101060018a208073000c45540378006271a01ac0030e2d00c60018a3e805b000c4ca402b80062912014c00313b9009e00184fa804b000c5014023800612da010c00312b5007e0018a36803b000c516401b8006294a00cc003112e010c52a4017800636544ca8fd3138d00460018df6801f000c45589af147e042408181bc800b000c7d489c680071a7c00780230042018400781270e06005c026801b005a0044002870f0032000c19586df10c21cbc01a801d00420184018800f0e060014026800306561b7c43287fd10c21cbc00b801f010e006428d83bd167a33ea00ec02100c200c400781270e061c3c002804d00060cac36f88650ffa005c00f8087003600b40088019079e27e4500801d04990086007870300223aac00f8087001e1c0c00b802b0a36001401081730fbd0086093804d003600b40088019079e00ac00e80250c7a125400782d3004206bc387887700de007c35a85730266021c0188be710fe0e7c057819f1c490096007870f0e063b9400f8087001e00e400b86fd043e04ca010c01f009a003c01c86fd0d81007e0028031001e1c3c35b87030266005c00f8a1f0d7605a436d886316f61a5c010401f803e00c45fc800e803f003c38180170d6e00641e7813300360044018801f004a1aec0b48557035e27ec54d882a804b007c02686b702660014001806111de218c5bd86bb0043003c381801700621c3c35b8019079e04cc00d80970b020dfa00fc00f0e0608aa00dc01b003e021a00dc01b002227f4007870f143600640188a35000a00e400b851b0041007e00d80310d6e003c3818019079e04cc00889fd146a1c3c50d83410d7607b2008c00f0e06005c00d8e85001e049c26e86fd02660b4c3818ac9000a00c400c83cf009a000c0168d2d004e018400880d9065623bc05585ad078a16c442f806f0f2a00940c1819300be080400f86c103fa32b4308401f824e137400c83cf001e0b4c026802d0dfa00c46968027002202ac06c83c500de2b242d8813300060184195800511de217c3ca80250306064c02f82011b12143a002c031024e003c169804d000614f4015801f09ba2b2421e8a830dfa1c0c0998543010e08a40028d2d078a16c401386bb1dc201840b4863706562994014885f1a4e1e546c4802505cd007e007870f0081006e00781270e1e0b4c00c83cf006e007c00d87030d563aac7b480a9019e07cc02481e1061a042a00fc59f006e007c0228133006233ec007870f00321c0c5bb84bb1dc900de00786fd006e167c018800f024e0b4c00c83cf00723aac56485fd001e167c099803900621c3c00b804500323b9404a80870a361b142af4045801e1c0c29e800f024e1c3c169804d002e05145648005085500de007870f05a6006402680030926130c1d4801f026600dc18b832b00c2339414e8199015e127439788610072005c0a28031001e1c3c099801916ee287c02285c316b501160188f40806f006426184930062003c3878037143e2ddc020c145041d00de3a68018804307440104035836e2542018c70d001d00863fb8d0e8033049c0078019006e1c34277801f026601040108b6d0e1e0b4c6da8ac9008a16f4018804f00ba339456b80530332035c722843d0a02375c35d803480bb2db40078db5008a13bc6d383611a260eec2228dbd151e235445a8d811cb1014e007864705a62b242de8ce515ae066406b8e45087a14f417e404f801e1c0c38680210d4500d62bc8079088a05ec46a8e068063003c38680210e06005c7428133009a000c030832b001e1c0c6da8f69002e2db4018818b0c8e00d2018c133009a000c030832b001e1c341698ac90b7a1c0c3878db51ed22db44bb81a500621e2c3c4881110c2169c03e839f0a010086007870f0e060082020ceab00731c0c0074019803200ae007870303e90066249800f0afa006416380370e1a21b438186fd02660104043802b0072032a015c4930afa0104043800f09de1c0c163814110da1bf409980170e1a23ac07984bf015a05f40c08e07163201741b0829d015e036c01583df02d207f43f54041801e13bc163804d028221b43558229000a03cc02088dd073602b201cc017043e191c3514037801e1c0c5e140198926003c00c87031786003c16f84f30bf2346c05483eb09190066030800f00321c0c00780610dfa005c026800302663da405d83d7028d008e37e81be8033013400180b5001e0b740a08019129202ec01180870d6e04cc19587e10dbd008e02680030f9e1cbc430801f0f8604ca00fc6fd001d007600c80651299006625d8052801f0064007812704ca013a007c1270032003c1f284f3009201ec053401980720064007804d0006008c00e82d7006e019c0b48097010e01b400f84af1592005c0bc85bd1e46146c66f885716f620640808d60803f007401c8067012e021c00f816900460064007804d000630cc03b85410a8a01fc28b816b0a3a27ac4e689ed111a27bc2e1861508be205c025407f801e007c01c802300ce0064619816900fe27ac4e68fc713da252c4f489ef021e170c30a846a80ff007416b803703be01b203bc01d00460b5c01b806700da00e404b80191eae) (ReplayFast.packedGroup 6 0x12c28a80871a86150c10e404b808200c402b801d005a00dc01c801700b6009404884710eea0084430885f0f121cbc3cc86310d66018c0408cdb0382030424b802915ce3234025839f0fb203aa02dc05b008200c40168037064a015c01c801709be00840b286b300c601240e088f310c2217c43288670f1218c43fe8733051602dc1ab80af05ea0bdc254804b09620ccc0cd405b808200c40168037064a1b6402b8039002e14f436f886110be219c3c487990c621ccc35980630382032c26f802102ca02dc654835b05ea0bdc5f186850c1a0ba428540558e3204fa00cc5bd1fbe025a00bc019002e0152019c31f0fd1005e019853700b6005c152835f0152044c0468191091e0e54234809b025a03d40ed80b8811b006400282b50d2625c2034c3970e41016e276801900b60adc7d4405b807a006202acfa9056e00f634989528067006400b82a519c2044c13c82770156017c0ca81108033005c1528019015e00cc1af8113044a00f4021cd5f053d00f601980a9002e044c1af822517620c4c670802f01c2006405782810392064415d848f0f220e543aa808d0136030c09b80cd00c500ce01b8017054a00841598045013e00cc670805f015609e2019c2a5002e00dc01082b3008a027c5d8805504f2034c2458309038200f401986f50086009a02ac05b054a005c01b80210566011404f8019015e031402a82770d5e01a405980ad0d661ab414e829f006a2f940da81dd03b211b46a440ad80b618d4356803480d3008435986ad007a070202ac017006e00841598045013e2ec400c80af054a1b4c034848500aa06c414f4075863e04fa034c309038209d4179805b054a005c01b80210566011400c80af018a027c5d880e301ce1ab40df803d063e026401280b300820244579886510ce1ff4399858b06b2115c127842f006a17dc07b868f036a06c4226806f080e19d201ec037003a06fc18f8069037e00a400b8037003202bc1598045018a007c073807500c5006601b8017007a006402282b300420d7c054811309e208946708bb104c500661528017006e00f435681bf013e2ec466d80d3015602cc02f8099004a02b4026806f003202fc08e803481a709e4726848e807b1ab401e40ad836202b201ec01d007a01a60128063002e00a401b80430152008402382b3008a027c5d886b300d1027e1888eca80d300dc0df81c1063e005c02180a900420acc02280ab054a01a413b86af1d96037c0c8803100ae017c02a84d90082150c069805305362f941258dab000604fa029c199013e014a069c0c5053e007c0cc809f8b861cb2034c037002e010c0548021056601140df82a519c209d406c848909b201042a1806900de027c062829f003e06642e1872d0d5e00c204fc045037e035c04f829b16de0664029800b0b861cb40698030813f0a64297834c80d306c404f806881b312141ca8055116e06c404fc29f03c6053c11e834c80870a9413d8279044a0c24670831317623284245848f00420e541598045077222dc06a814b019a026a01ec1bf006e124c031801900ba13b403e40198fd20c7c0784017854a005c06c8c7509da041400c8103006e00b401281c1007a0c6402181bf0fd2018a021c103007a005c06c8c75008600942768041006e006408486f30936027c03f87e30e5e2dec3fc810a807b005c06c80a9021a2ec4247810f19c20e5405782a504f6064404d80ff05e631d4276801902120414021802d0082009401481c10506041c0df80330de6027c03f82ed007a1e5a087c01701520a9413c410d86220bea085c02908c6162c1a986b500ad00f623187c90ffa343c2c5851502ae123c07a83850079040e08180048213024411082ab0cb9041e1528017020a03642768c7501520014081802d01221d6c42f8795038209e41798ce1178a14dc07f848f072a09ec0c8809a820b0c24678410385563f6206cc0d914b200da080c69313a903ee0e0803100ae182401c804b001e0bdc17640f783c607942fb804681bf36640374079878a0e0a02bc05700f21c1406f405780ae0072079c5030efe161a028c051104218b202bcdb901be01e4383807900ae018a075c031003e000c1c58f0280af01e402b80eb01e31acc0e040eb808203ac0df803701e203ac0df8041007200c430f862101e61e642a186550cae181407b851d07c612cc083850a81e701e436786310f321e5407581bf006e0c7c02085430062188430f861500721b8c43088670e660024307850303ee1474285843705d21e0c079802919b60084654816505663c0207bc6550cae18142838107020616e2079c61f0c420f8c17582ed0c0e07dc0fc81070cd212cc1c383a106f503c642f8b2481d7037c3798078800f037c6d9817f0a7e006c2ba8a29144e254c1d5861b0c320eb400340e589b6122a06fc0310056185400e40db82e61fda06cca57005a0a9c02240d1809a2d0a021c4f70085033e27e8578802713f400940cd89fa0452065c4fd0ae5021e2968086817f101404340bd84a20902053c0a7083102ee027889e80ef01dc7c740b5888611e2059c4e9081d008e15c81668033006401140a7898a007204fc1210055026629b8ce2812f0f3c2a64095918a0072001c00318e1024e00185da8123000c106408980060b8a040c003029101ce001807280ff000c2ec407d8006130203dc00314f5)) (q (ReplayFast.packedGroup 6 0x2a006c85f0f321a4c0a885431431002e000800b0156001404c805f0006005c3598063001a3b2c01a808f003620f4551800f1b59006e2e786a100331a4c04a400f803238bc50e400d8156002c00080051946026402f84db02c2064c2988065006a18d42fb8267035206040fd81e707ce0f843478cd3094d002e0558001000a026402f84db0a6605840c986b3001a0cf41ba800b037607ec0c1400d8e0a005c00180010a6636b426d816102be23fc00d8dfd1712217c31880090d2628a44c68a2714ea183c0cc81ef0305001600686b3009a000c00b86c3006a19dc03180090d260014036889d12a628645148dcd13f6269c719855b001e05940508af305ea03cc42f85190c620f6c02883330c110056349806d12a610044fd400d8002000c00b853309d205843598063019200343828033012600da006c0030d66018c6d680610aa21a4c05340018d5e1ab40008bb1010e14cc001800d0152044c08680ed0d66029400a80050c5e040200ac8ff107a2a8c55d806c801b00045d880870a6614540018017009e00341408ecb01da1a8442387fd014a005407c801e802b0054052401f8d66212439988470ec220f455180ed009e02940d9801f13c2272c4af89b309aa15142a08058803f20fc3cc854302a10056349808a801b00045d8800d002709f40c98026801b005c00180010a66021c01a80131762120c3598021008e0f341e2806f032601942f5800c80270004299853902ea14dc5d880870a2a000c00b80cb006a007c01184870732005406e837d00520d2400981550cc2009401685b30b7a00f426a8004804f009c13e4025944a00944de40299a1a009e0ca80888047000c0008533004e123404e86b30045007e027801f108a20f442388110e561ff4014802d04e60342016c53f0a86281a014c6a901f9008e349807680031abc35680031b5a00a4016803f00c61acc0018017000200d200cc5431ce10006089804f00321a8400c8113009e211c3b080010046001200cc5bd01da170415f8dd10032275a011c83d1546211456a8af50226008c04e8e9b04fa06140528b25036626ac4a2899d017a075a011c8470ec220f4551803b1ce21b7c18b8e791b46008a01dc83d154604ac4238761108a1f1c33b804f0a7a150c5598555143a25444d28b790c7a1aa432b855312de02ec5c6803a805b00fc35980290226000c00b8705071a136403f80ab067a12240b780430b2e14f46d68067008a218457a802c808b324c62e86da8087109405a403f80c61acc0148003002e00fc6d6811300fa010c4308af50d42007c2de8dd101d9010e720803880470c7c4d28963128a0594011403f8052044c03e80630d66000c00b870500fe00de350883d154601b401b89c3137215dc4e24037806e27fc5008d53134100de2a8882d192638a42bb89ac805301b401480371cee01f403180050006005c382807f0d4220f4551803f0aa235fa01fc9ff130e28041928d1c806f00a40028003002e0174359806311fe00dc0d680ed0d4220f45518dad00732aec41689f8806f009c012848b133228944af8a0713660274051402f8d26373a014c003002e137c014838d09b21c14244807f0d660f341be8399084a2d346ba853d00e600b6350869312a6135c4ea40298006137c00280170d66018c0368025809e029447f8abb0a86218442f886500f61d743c487990ffa0004349815112a627544c6808b134e14640428b9f016e0d5c1ad81c3045a12ca010c04f003e20f4551806d11fe2aec354857a803f3f3435040038d5e000a007c31f1c862bca001c6ad006e015c0078533008200b45d88311000600ac7658093008a0974043803108a206fa001c00f0a66010401b802d17620c44089802102ca00c404385150de606fc2a18029079e000c012804d0ab6161c07987f90fea0fec1fc872f15462f9c6478235022d000e00b802d001e1454299808717620c4400e81131d96011402080370042059437981bf0a8600a433b820b0d66070404781bf063e150c0b2803100ae00e400f8003191e0c9c3d68c8710ca0bdc3fe85888053010402780db0b0d003e01b800f005200ba019c1911cd500be37a81bf0e32015c01886b300ea0702014c705001f00c40168041001e0d7c054802f0582044c650822519c20074012809100d200a402e8033005601fc3568b7f037d00ce00e81c1008200b401b86f3037e03ac0318033015e0314021400f8d5a00d401f83cf0de606fc33b8041006e00840b28039002e1acc0e0806300920c7c0078025009a2bcc430886510ce028439787fd0e66106c5d7858b1952069c1ad400f806e06fc0e0831f0062015c01c808f09b6007c0018e71091605843f587ad190e217c432809d02ee082c17b87950c6206f400780fb01621cfa01fc6f3037e010401b8021002e00fc1798309038232a43d18aa3164a018a01fc04f0052008400e803f004a009c37981bf008203ac01b8165005a005c3598063038200cc592848b015e218404e80c50eba2a7c022403f803a1bcc016804f005206fc02080370042059400b86b30382012418f804b013a014c022803f0eee03ba029c09d037e00c40e482bf00a60a6c14f80df17ca092c0578dab01d22e54738404b805206fc02b8e9b091e09f40228385030a17742b2859c805b1abc0418057006200b401b832500aa1c1401680370082) (q (ReplayFast.packedGroup 4 0xae4350883d15462cbc68e8dcd062e05c414d823b04d1001e357800500020e74784800303221a4c44e8a19012a3ddc514800d0cda002c6e689fb165e218442f886500121cbc59b86310ffa18240038062801700041878f090016049a006cda3018a01c40dc833b1cb20f0c2dd8e3b1a96113403c8127090a129a005c2bd059e037c16283951b4e112c08d4005800a00041878df514a1001600180050126300c35986af0d2602545c280c6800b2944001801900c61acc0058003001a1abc7eb80050d2621846e6898d12a627ec3978bee801b000404c82ce80171abc03f800b0d260ac4350400b800620f455186b311f6002c2a18062801709b44d2400591f615444ff89a10c8231442c640038e12000609386d10d5e1ab40008003000a02a408984f1003e06b4035800b0a2a021c5d88193091a0e4c007800d1d7a2a6403685cf005d00366d6800d0071003e35988fe8017001466d8000800b0004005801f001e021c5d8800509b612341c9827d0026064c06a8a8f0952026c1dd814d019d003e005800101ca00040058021003e000c00b80630d6609e4245848f07ba0fa41c980151d3636b4011800f154a006a011cb2917f616dc31e829701fe008c42f879900121a4c6e6850a80472a8436d854313f1008601a801f8a6613a4245400b8d9e) (ReplayFast.packedGroup 2 0x4400087090d5e001403180030062007402081bf0a86001c0158009165d000e00087070005002642f863100120912003c7070001000e00086f70005001637b8000800701b47eb8001061e00140c686af000a000415e839d061e000c00380930d2602544a98a2912e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223197 : (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) p2223197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  intro h58 h90 h105 h114 h123 h125 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3764,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1041,Z4128,Z1041,Z1041⟩,(R Z1876 u5 5),(R Z2699 u114 114)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3911,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1322,Z2154,(R Z2881 u64 64)⟩,⟨⟨Z584,Z3981,Z584,Z584⟩,(R Z1507 u26 26),Z2285,(R u128 Z3302 128)⟩,⟨⟨(R u65 Z830 65),Z4064,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1679 65),Z2439,Z3546⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3817,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1097 70),Z4144,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1938 70),Z2760⟩,⟨⟨(R u90 Z450 90),Z3927,(R u90 Z450 90),(R u90 Z450 90)⟩,(R Z1373 u123 123),(R (R Z2196 u41 41) u59 59),(R (R Z3077 u59 59) u64 64)⟩,⟨⟨(R u6 Z648 6),Z3999,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1539,Z2341,Z3321⟩,⟨⟨Z903,Z4080,Z903,Z903⟩,Z1747,Z2613,Z3613⟩⟩,⟨⟨⟨Z164,Z3860,Z164,Z164⟩,⟨(R u71 Z1148 71),Z4160,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u71 Z1988 71),Z2808⟩,⟨⟨Z493,Z3946,Z493,Z493⟩,(R u90 Z1404 90),Z2231,(R u125 Z3155 125)⟩,⟨⟨(R u71 Z714 71),Z4015,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1572,Z2384,Z3378⟩,⟨⟨Z942,Z4096,Z942,Z942⟩,Z1783,Z2649,Z3652⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3883,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1186,Z2025,Z2839⟩,⟨⟨Z527,Z3964,Z527,Z527⟩,Z1421,Z2254,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z752,Z4033,Z752,Z752⟩,(R u128 Z1617 128),Z2412,Z3437⟩,⟨⟨Z993,Z4112,Z993,Z993⟩,Z1829,Z2665,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1054 u69 69),Z4132,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1889,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3915,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2164 u105 105) u122 122),(R Z2885 u64 64)⟩,⟨⟨Z599,Z3987,Z599,Z599⟩,(R u90 Z1514 90),(R (R Z2301 u41 41) u61 61),(R u128 Z3306 128)⟩,⟨⟨Z849,Z4068,Z849,Z849⟩,Z1705,(R Z2459 u64 64),Z3575⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3828,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1103 70),(R Z4148 u114 114),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1949 70),Z2767⟩,⟨⟨(R u90 Z463 90),Z3932,(R u90 Z463 90),(R u90 Z463 90)⟩,Z1381,(R (R Z2219 u105 105) u123 123),Z3098⟩,⟨⟨(R u70 Z667 70),Z4003,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1544,Z2356,Z3328⟩,⟨⟨Z911,Z4084,Z911,Z911⟩,Z1754,(R Z2619 u59 59),Z3617⟩⟩,⟨⟨⟨Z190,Z3864,Z190,Z190⟩,⟨(R u71 Z1155 71),Z4164,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1997 71),Z2812⟩,⟨⟨Z503,Z3952,Z503,Z503⟩,Z1409,Z2235,Z3178⟩,⟨⟨(R u71 Z723 71),Z4020,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1582,Z2388,Z3385⟩,⟨⟨Z951,Z4100,Z951,Z951⟩,Z1794,Z2653,Z3658⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3895,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1212,Z2035,Z2849⟩,⟨⟨Z550,Z3968,Z550,Z550⟩,Z1436,Z2260,(R u128 (R u125 Z3240 125) 128)⟩,⟨⟨Z771,Z4037,Z771,Z771⟩,(R u128 Z1626 128),Z2419,Z3465⟩,⟨⟨Z1001,(R Z4116 u114 114),Z1001,Z1001⟩,Z1839,Z2679,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1073 6),Z4136,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1905,(R Z2749 u113 113)⟩,⟨⟨(R u1 Z379 1),Z3919,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1348 u25 25) u59 59),(R Z2169 u122 122),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R Z627 u69 69),Z3991,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u90 Z1525 90),(R u125 Z2316 125),(R u128 Z3311 128)⟩,⟨⟨(R u90 Z873 90),Z4072,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1720,(R u128 Z2467 128),Z3581⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3832,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1120 7),(R Z4152 u114 114),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u7 Z1962 7),Z2783⟩,⟨⟨Z475,Z3936,Z475,Z475⟩,Z1385,Z2223,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u70 Z676 70),Z4007,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1552,Z2366,Z3337⟩,⟨⟨Z926,Z4088,Z926,Z926⟩,Z1769,Z2630,Z3625⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3874,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1168,(R u71 Z2003 71),Z2817⟩,⟨⟨Z510,Z3956,Z510,Z510⟩,(R u90 Z1413 90),Z2240,(R u128 (R u125 Z3188 125) 128)⟩,⟨⟨(R u71 Z730 71),Z4024,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1587,Z2394,Z3408⟩,⟨⟨Z974,Z4104,Z974,Z974⟩,Z1820,Z2657,Z3670⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3900,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u90 Z1307 90),Z2059,Z2856⟩,⟨⟨Z554,Z3973,Z554,Z554⟩,(R Z1475 u89 89),Z2264,(R u128 Z3291 128)⟩,⟨⟨Z787,(R Z4041 u114 114),Z787,Z787⟩,Z1634,Z2427,Z3491⟩,⟨⟨Z1009,Z4120,Z1009,Z1009⟩,Z1850,Z2683,Z3749⟩⟩⟩,⟨⟨⟨⟨Z35,Z3803,Z35,Z35⟩,⟨(R u70 Z1086 70),(R Z4140 u114 114),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1918 6),Z2756⟩,⟨⟨(R u65 Z405 65),Z3923,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1365,(R Z2192 u41 41),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u6 Z635 6),Z3995,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1535,Z2331,Z3317⟩,⟨⟨Z898,Z4076,Z898,Z898⟩,(R Z1742 u114 114),(R u58 Z2559 58),Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3849,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1139 71),Z4156,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1971 7),(R Z2801 u114 114)⟩,⟨⟨Z481,Z3942,Z481,Z481⟩,Z1395,Z2227,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u7 Z694 7),Z4011,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1565,Z2374,Z3372⟩,⟨⟨Z933,Z4092,Z933,Z933⟩,Z1775,(R Z2645 u123 123),Z3642⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3879,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1176,Z2016,Z2823⟩,⟨⟨Z521,Z3960,Z521,Z521⟩,(R u90 Z1417 90),Z2250,Z3211⟩,⟨⟨Z745,Z4028,Z745,Z745⟩,(R Z1611 u64 64),Z2399,Z3432⟩,⟨⟨Z978,Z4108,Z978,Z978⟩,Z1824,Z2661,Z3708⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3905,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2063,Z2872⟩,⟨⟨Z577,Z3977,Z577,Z577⟩,Z1485,Z2269,(R u128 Z3295 128)⟩,⟨⟨(R u1 Z804 1),Z4045,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1653 1),Z2432,Z3514⟩,⟨⟨Z1022,Z4124,Z1022,Z1022⟩,Z1866,Z2693,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3775,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1043,Z4129,Z1043,Z1043⟩,Z1879,Z2700⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3912,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1328,Z2156,Z2882⟩,⟨⟨Z590,Z3982,Z590,Z590⟩,(R u90 Z1508 90),(R (R Z2297 u41 41) u61 61),(R u128 Z3303 128)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4065,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1687 u105 105) u113 113),Z2446,Z3550⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3823,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1099 70),Z4145,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1940 70),Z2764⟩,⟨⟨(R u90 Z457 90),Z3928,(R u90 Z457 90),(R u90 Z457 90)⟩,(R (R Z1374 u89 89) u123 123),Z2201,(R u128 Z3095 128)⟩,⟨⟨(R u6 Z653 6),Z4000,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1540,Z2343,Z3322⟩,⟨⟨Z905,Z4081,Z905,Z905⟩,Z1748,(R (R Z2615 u49 49) u59 59),Z3614⟩⟩,⟨⟨⟨Z187,Z3861,Z187,Z187⟩,⟨(R u71 Z1150 71),Z4161,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u71 Z1991 71),Z2809⟩,⟨⟨Z495,Z3949,Z495,Z495⟩,(R u90 Z1405 90),Z2232,Z3158⟩,⟨⟨(R u71 Z717 71),Z4017,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1573,Z2385,Z3380⟩,⟨⟨Z945,Z4097,Z945,Z945⟩,Z1784,Z2650,Z3653⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3884,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1194,Z2028,Z2843⟩,⟨⟨Z533,(R Z3965 u114 114),Z533,Z533⟩,Z1426,Z2255,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z755,Z4034,Z755,Z755⟩,(R u128 Z1620 128),Z2413,Z3439⟩,⟨⟨Z998,Z4113,Z998,Z998⟩,Z1834,Z2666,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1057,(R Z4133 u114 114),Z1057,Z1057⟩,Z1890,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3916,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2166 u105 105) u122 122),(R u128 Z2894 128)⟩,⟨⟨(R Z602 u5 5),Z3988,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u90 Z1518 90),(R (R Z2302 u41 41) u61 61),(R u128 Z3307 128)⟩,⟨⟨Z858,Z4069,Z858,Z858⟩,Z1707,(R Z2460 u64 64),Z3577⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨Z1105,(R Z4149 u114 114),Z1105,Z1105⟩,(R u70 Z1950 70),Z2768⟩,⟨⟨(R u90 Z466 90),Z3933,(R u90 Z466 90),(R u90 Z466 90)⟩,Z1382,(R (R Z2220 u105 105) u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u70 Z670 70),Z4004,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1547,Z2360,Z3331⟩,⟨⟨Z913,Z4085,Z913,Z913⟩,Z1760,(R (R Z2620 u49 49) u59 59),Z3618⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3866,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u71 Z1156 71),Z4165,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1999 71),Z2813⟩,⟨⟨Z504,Z3953,Z504,Z504⟩,Z1410,Z2236,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4021,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1583,Z2389,Z3386⟩,⟨⟨Z954,Z4101,Z954,Z954⟩,Z1795,Z2654,Z3660⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3896,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1213,Z2048,Z2850⟩,⟨⟨Z551,Z3969,Z551,Z551⟩,(R (R Z1450 u25 25) u61 61),Z2261,(R u128 (R u125 Z3241 125) 128)⟩,⟨⟨Z777,Z4038,Z777,Z777⟩,(R u128 Z1628 128),Z2420,Z3467⟩,⟨⟨Z1002,Z4117,Z1002,Z1002⟩,Z1841,Z2680,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3791,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1074 6),Z4137,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1909 6),Z2753⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3920,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1353,Z2170,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R Z628 u69 69),Z3992,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u90 Z1526 90),(R Z2324 u105 105),(R u128 Z3313 128)⟩,⟨⟨(R u90 Z876 90),Z4073,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1721,(R u128 Z2469 128),Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3843,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1127 7),Z4153,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1965 7),Z2793⟩,⟨⟨Z477,Z3937,Z477,Z477⟩,Z1392,Z2224,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u70 Z677 70),Z4008,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1553,Z2367,Z3339⟩,⟨⟨Z928,Z4089,Z928,Z928⟩,Z1772,(R (R Z2641 u113 113) u123 123),Z3632⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3875,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1170,(R u71 Z2004 71),Z2819⟩,⟨⟨Z512,Z3957,Z512,Z512⟩,(R u90 Z1414 90),Z2241,(R u125 Z3193 125)⟩,⟨⟨(R u71 Z732 71),(R Z4025 u114 114),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1604,Z2395,Z3415⟩,⟨⟨Z975,Z4105,Z975,Z975⟩,Z1821,Z2658,Z3689⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3901,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u90 Z1309 90),Z2060,Z2857⟩,⟨⟨Z562,Z3974,Z562,Z562⟩,Z1481,Z2265,(R u128 Z3292 128)⟩,⟨⟨Z789,Z4042,Z789,Z789⟩,Z1640,Z2429,Z3508⟩,⟨⟨Z1011,Z4121,Z1011,Z1011⟩,Z1851,Z2690,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3806,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1089 70),Z4141,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1920 6),Z2757⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3924,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2193 u41 41) u59 59),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u6 Z641 6),Z3996,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1536,Z2332,Z3318⟩,⟨⟨Z899,Z4077,Z899,Z899⟩,(R Z1744 u114 114),Z2560,Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1142 71),Z4157,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1974 7),(R Z2804 u114 114)⟩,⟨⟨Z484,Z3943,Z484,Z484⟩,(R Z1399 u26 26),Z2228,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u7 Z700 7),Z4012,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1566,Z2379,Z3373⟩,⟨⟨Z935,Z4093,Z935,Z935⟩,Z1777,(R (R Z2646 u113 113) u123 123),Z3644⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3880,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1178,Z2019,Z2824⟩,⟨⟨Z522,Z3961,Z522,Z522⟩,Z1418,Z2251,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z746,Z4029,Z746,Z746⟩,(R Z1612 u64 64),Z2401,Z3433⟩,⟨⟨Z980,Z4109,Z980,Z980⟩,Z1825,Z2662,Z3710⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3906,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2117,Z2875⟩,⟨⟨Z578,Z3978,Z578,Z578⟩,Z1496,Z2274,(R u128 Z3296 128)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4046,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R (R Z1661 u41 41) u49 49),Z2433,Z3515⟩,⟨⟨Z1031,(R Z4125 u114 114),Z1031,Z1031⟩,Z1869,(R Z2694 u114 114),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1051 u69 69),Z4130,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1883,Z2703⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3913,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1339,Z2158,(R Z2883 u64 64)⟩,⟨⟨Z593,Z3985,Z593,Z593⟩,(R u90 Z1512 90),(R (R Z2299 u41 41) u61 61),(R u128 Z3304 128)⟩,⟨⟨Z845,Z4066,Z845,Z845⟩,Z1693,(R Z2456 u64 64),Z3572⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3826,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1100 70),Z4146,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1944 70),Z2765⟩,⟨⟨(R u90 Z459 90),Z3929,(R u90 Z459 90),(R u90 Z459 90)⟩,Z1375,Z2214,(R u128 Z3096 128)⟩,⟨⟨(R u70 Z661 70),(R Z4001 u114 114),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1541,Z2345,Z3323⟩,⟨⟨Z907,Z4082,Z907,Z907⟩,Z1749,(R (R Z2616 u49 49) u59 59),Z3615⟩⟩,⟨⟨⟨Z188,Z3862,Z188,Z188⟩,⟨(R u71 Z1152 71),Z4162,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z1993 71),Z2810⟩,⟨⟨Z500,Z3950,Z500,Z500⟩,Z1406,Z2233,(R u58 Z3175 58)⟩,⟨⟨(R u71 Z720 71),Z4018,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1578,Z2386,Z3382⟩,⟨⟨Z947,Z4098,Z947,Z947⟩,Z1786,Z2651,Z3654⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3885,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1200,Z2033,Z2844⟩,⟨⟨Z534,(R Z3966 u114 114),Z534,Z534⟩,Z1428,Z2257,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z758,Z4035,Z758,Z758⟩,(R u128 Z1622 128),Z2414,Z3445⟩,⟨⟨Z999,Z4114,Z999,Z999⟩,Z1837,Z2667,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u6 Z1060 6),Z4134,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1900 u69 69),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z368,Z3917,Z368,Z368⟩,(R (R Z1346 u25 25) u59 59),(R (R Z2167 u105 105) u122 122),(R u128 Z2902 128)⟩,⟨⟨Z610,Z3989,Z610,Z610⟩,(R u90 Z1519 90),(R u125 Z2305 125),(R u128 Z3308 128)⟩,⟨⟨(R Z866 u26 26),(R Z4070 u114 114),(R Z866 u26 26),(R Z866 u26 26)⟩,Z1715,(R Z2461 u64 64),Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1116 7),(R Z4150 u114 114),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1951 70),Z2779⟩,⟨⟨Z469,Z3934,Z469,Z469⟩,Z1383,(R Z2221 u123 123),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R u70 Z673 70),Z4005,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1549,Z2361,Z3333⟩,⟨⟨Z916,Z4086,Z916,Z916⟩,Z1763,Z2626,Z3619⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3868,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1158,Z4166,Z1158,Z1158⟩,(R u71 Z2000 71),Z2814⟩,⟨⟨Z506,Z3954,Z506,Z506⟩,Z1411,Z2238,(R u128 (R u125 Z3186 125) 128)⟩,⟨⟨(R u71 Z727 71),Z4022,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1584,Z2390,Z3390⟩,⟨⟨Z957,Z4102,Z957,Z957⟩,Z1798,Z2655,Z3661⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3897,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1214,Z2049,Z2853⟩,⟨⟨Z552,Z3971,Z552,Z552⟩,(R (R Z1451 u25 25) u61 61),Z2262,(R u128 Z3246 128)⟩,⟨⟨Z784,Z4039,Z784,Z784⟩,(R u128 Z1629 128),Z2421,Z3472⟩,⟨⟨Z1003,Z4118,Z1003,Z1003⟩,Z1847,Z2681,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3792,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1077 6),Z4138,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1912 6),Z2754⟩,⟨⟨(R u65 Z396 65),Z3921,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1354,Z2177,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R Z630 u69 69),Z3993,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1531,Z2329,(R u128 Z3314 128)⟩,⟨⟨(R u90 Z882 90),Z4074,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1724,(R u128 Z2477 128),Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3847,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1130 7),Z4154,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1967 7),Z2794⟩,⟨⟨Z478,Z3938,Z478,Z478⟩,Z1393,Z2225,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R u70 Z679 70),Z4009,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1555,Z2368,Z3341⟩,⟨⟨Z929,Z4090,Z929,Z929⟩,Z1773,(R (R Z2642 u113 113) u123 123),Z3637⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3876,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1172,Z2005,Z2820⟩,⟨⟨Z516,Z3958,Z516,Z516⟩,(R u90 Z1415 90),Z2242,(R u128 Z3199 128)⟩,⟨⟨Z735,Z4026,Z735,Z735⟩,(R Z1609 u64 64),Z2396,Z3422⟩,⟨⟨Z976,(R Z4106 u114 114),Z976,Z976⟩,Z1822,Z2659,Z3690⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3903,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u90 Z1312 90),Z2061,Z2858⟩,⟨⟨Z574,Z3975,Z574,Z574⟩,Z1483,Z2266,(R u128 Z3293 128)⟩,⟨⟨Z791,Z4043,Z791,Z791⟩,(R u1 Z1644 1),Z2430,Z3510⟩,⟨⟨Z1013,Z4122,Z1013,Z1013⟩,Z1852,Z2691,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3808,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1091 70),Z4142,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1921 6),Z2758⟩,⟨⟨Z421,(R Z3925 u114 114),Z421,Z421⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2194 u41 41) u59 59),(R u58 (R Z2972 u26 26) 58)⟩,⟨⟨(R u6 Z642 6),Z3997,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1537,Z2333,Z3319⟩,⟨⟨Z900,Z4078,Z900,Z900⟩,(R Z1745 u114 114),(R Z2564 u49 49),Z3603⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨(R u71 Z1144 71),Z4158,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1976 7),Z2806⟩,⟨⟨Z487,Z3944,Z487,Z487⟩,(R u90 Z1402 90),Z2229,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u7 Z706 7),Z4013,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1567,Z2382,Z3375⟩,⟨⟨Z937,Z4094,Z937,Z937⟩,Z1778,Z2647,Z3645⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3881,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1181,Z2022,Z2833⟩,⟨⟨Z524,Z3962,Z524,Z524⟩,Z1419,Z2252,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z749,Z4030,Z749,Z749⟩,(R Z1613 u64 64),Z2409,Z3434⟩,⟨⟨Z981,Z4110,Z981,Z981⟩,Z1827,Z2663,Z3716⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3909,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2135,Z2878⟩,⟨⟨Z579,Z3979,Z579,Z579⟩,Z1497,Z2276,(R u128 Z3297 128)⟩,⟨⟨(R u65 Z821 65),Z4047,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1670 65),Z2435,Z3531⟩,⟨⟨Z1035,Z4126,Z1035,Z1035⟩,(R Z1874 u5 5),(R Z2696 u114 114),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1053 u69 69),Z4131,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1884,Z2710⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3914,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1343 u25 25),Z2161,(R Z2884 u64 64)⟩,⟨⟨Z596,Z3986,Z596,Z596⟩,(R u90 Z1513 90),(R Z2300 u61 61),(R u128 Z3305 128)⟩,⟨⟨Z846,Z4067,Z846,Z846⟩,Z1696,(R Z2458 u64 64),Z3574⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3827,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1102 70),(R Z4147 u114 114),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1946 70),Z2766⟩,⟨⟨Z460,Z3931,Z460,Z460⟩,Z1380,(R (R Z2217 u105 105) u123 123),(R u128 Z3097 128)⟩,⟨⟨(R u70 Z664 70),(R Z4002 u114 114),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1543,Z2355,Z3327⟩,⟨⟨Z909,(R Z4083 u114 114),Z909,Z909⟩,Z1751,(R (R Z2618 u49 49) u59 59),Z3616⟩⟩,⟨⟨⟨Z189,Z3863,Z189,Z189⟩,⟨(R u71 Z1153 71),Z4163,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1994 71),Z2811⟩,⟨⟨Z501,Z3951,Z501,Z501⟩,Z1408,Z2234,(R u58 Z3176 58)⟩,⟨⟨(R u71 Z721 71),Z4019,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1579,Z2387,Z3384⟩,⟨⟨Z950,Z4099,Z950,Z950⟩,Z1789,Z2652,Z3656⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3886,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1202,Z2034,Z2845⟩,⟨⟨Z537,Z3967,Z537,Z537⟩,Z1430,Z2259,(R u128 (R u125 Z3239 125) 128)⟩,⟨⟨Z760,Z4036,Z760,Z760⟩,(R u128 Z1623 128),Z2415,Z3446⟩,⟨⟨Z1000,Z4115,Z1000,Z1000⟩,Z1838,Z2678,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3787,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1071 6),Z4135,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1901 u69 69),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u1 Z370 1),Z3918,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1347 u59 59),(R (R Z2168 u105 105) u122 122),Z2908⟩,⟨⟨Z613,Z3990,Z613,Z613⟩,(R u90 Z1520 90),(R u125 Z2310 125),(R u128 Z3309 128)⟩,⟨⟨Z872,Z4071,Z872,Z872⟩,Z1718,(R u128 Z2464 128),Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3831,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1118 7),(R Z4151 u114 114),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1952,Z2782⟩,⟨⟨Z474,Z3935,Z474,Z474⟩,Z1384,(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u70 Z674 70),Z4006,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1550,Z2362,Z3335⟩,⟨⟨Z925,Z4087,Z925,Z925⟩,Z1768,Z2627,Z3620⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3873,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1163,Z4167,Z1163,Z1163⟩,(R u71 Z2002 71),Z2815⟩,⟨⟨Z507,Z3955,Z507,Z507⟩,(R u90 Z1412 90),Z2239,(R u128 (R u125 Z3187 125) 128)⟩,⟨⟨(R u71 Z729 71),Z4023,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1586,Z2392,Z3405⟩,⟨⟨Z973,Z4103,Z973,Z973⟩,Z1799,Z2656,Z3663⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3899,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1215,Z2054,Z2854⟩,⟨⟨Z553,Z3972,Z553,Z553⟩,(R (R Z1454 u25 25) u61 61),Z2263,(R u128 Z3247 128)⟩,⟨⟨Z786,Z4040,Z786,Z786⟩,(R u128 Z1633 128),Z2425,Z3486⟩,⟨⟨Z1004,Z4119,Z1004,Z1004⟩,Z1849,Z2682,Z3739⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3801,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1079,Z4139,Z1079,Z1079⟩,(R u6 Z1915 6),Z2755⟩,⟨⟨(R u65 Z399 65),Z3922,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1356,(R (R Z2191 u41 41) u59 59),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R Z631 u69 69),Z3994,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1534,Z2330,(R u128 Z3315 128)⟩,⟨⟨(R Z894 u114 114),Z4075,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1730,Z2483,Z3595⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3848,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1132,Z4155,Z1132,Z1132⟩,(R u7 Z1968 7),(R Z2800 u114 114)⟩,⟨⟨Z480,Z3941,Z480,Z480⟩,Z1394,Z2226,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z686,Z4010,Z686,Z686⟩,Z1561,Z2372,Z3351⟩,⟨⟨Z931,Z4091,Z931,Z931⟩,Z1774,(R (R Z2644 u113 113) u123 123),Z3641⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3877,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1174,Z2011,Z2821⟩,⟨⟨Z519,Z3959,Z519,Z519⟩,(R u90 Z1416 90),Z2243,(R u128 Z3200 128)⟩,⟨⟨Z739,Z4027,Z739,Z739⟩,(R Z1610 u64 64),Z2398,Z3425⟩,⟨⟨Z977,Z4107,Z977,Z977⟩,Z1823,Z2660,Z3696⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3904,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2062,Z2859⟩,⟨⟨Z575,Z3976,Z575,Z575⟩,Z1484,Z2268,(R u128 Z3294 128)⟩,⟨⟨Z792,Z4044,Z792,Z792⟩,(R u1 Z1647 1),Z2431,Z3512⟩,⟨⟨Z1019,Z4123,Z1019,Z1019⟩,Z1860,Z2692,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3809,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u70 Z1095 70),Z4143,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1925 6),Z2759⟩,⟨⟨(R Z447 u26 26),(R Z3926 u114 114),(R Z447 u26 26),(R Z447 u26 26)⟩,(R (R Z1372 u89 89) u123 123),(R Z2195 u59 59),Z3052⟩,⟨⟨(R u6 Z647 6),Z3998,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1538,Z2335,Z3320⟩,⟨⟨Z902,Z4079,Z902,Z902⟩,Z1746,Z2594,Z3610⟩⟩,⟨⟨⟨Z161,Z3859,Z161,Z161⟩,⟨(R u71 Z1146 71),Z4159,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1977 7),Z2807⟩,⟨⟨Z490,Z3945,Z490,Z490⟩,(R u90 Z1403 90),Z2230,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z709,Z4014,Z709,Z709⟩,Z1571,Z2383,Z3376⟩,⟨⟨Z939,(R Z4095 u114 114),Z939,Z939⟩,Z1780,Z2648,Z3651⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3882,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1184,Z2023,Z2838⟩,⟨⟨Z526,Z3963,Z526,Z526⟩,Z1420,Z2253,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z751,Z4031,Z751,Z751⟩,Z1614,Z2410,Z3436⟩,⟨⟨Z986,Z4111,Z986,Z986⟩,Z1828,Z2664,Z3718⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3910,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R u90 Z1321 90) u122 122),(R Z2139 u41 41),(R Z2880 u64 64)⟩,⟨⟨Z580,Z3980,Z580,Z580⟩,(R Z1506 u26 26),Z2278,(R u128 Z3301 128)⟩,⟨⟨(R u65 Z824 65),Z4063,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1673 65),Z2436,Z3543⟩,⟨⟨Z1037,Z4127,Z1037,Z1037⟩,(R Z1875 u5 5),(R Z2697 u114 114),Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223197 ok2223197)
