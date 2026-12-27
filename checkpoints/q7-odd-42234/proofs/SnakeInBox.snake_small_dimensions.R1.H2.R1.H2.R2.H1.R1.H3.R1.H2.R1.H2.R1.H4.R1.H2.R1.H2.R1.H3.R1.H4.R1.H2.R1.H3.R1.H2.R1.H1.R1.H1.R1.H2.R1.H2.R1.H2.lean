import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2458783 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (lf 1387141674337476628) (lf 8781650092566125297862) (lf 16040730801)) (node (node (lf 29139004497941) (lf 15435874321) (lf 29139004497941) (lf 29139004497941)) (lf 136901614280857) (lf 104576584816600607743361050) (lf 8523833435)) (node (node (lf 2214830101) (lf 15436562534) (lf 2214830101) (lf 2214830101)) (lf 105015911309487) (lf 123710025195679) (lf 141304224555201)) (node (lf 127005875314855) (lf 8412670172895966150788) (lf 9076870067985174806694) (lf 3522881))) (node (node (node (lf 11342651529) (lf 14228168788) (lf 11342651529) (lf 11342651529)) (lf 105015777091751) (lf 14295916739) (lf 974931)) (node (node (lf 7822230220957683957892) (lf 123155503644696) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 9224227824150620029082) (lf 68725987057755) (lf 1711436585126035516)) (node (node (lf 8117414157133615939732) (lf 125358553464916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11806208975238779568160) (lf 141302345490641) (lf 3260681)) (node (lf 101716705222821) (lf 127557309087940) (lf 16712016103) (lf 3440987))) (node (node (node (lf 253969) (lf 12886007872) (lf 253969) (lf 253969)) (lf 66524279136309) (lf 120960574963908) (lf 8121147479)) (node (node (lf 13745439023113) (lf 136350717116456) (lf 13745439023113) (lf 13745439023113)) (lf 103916399665309) (lf 121510733455565) (lf 14093884494345342271550)) (node (node (lf 14966579351) (lf 138553095848026) (lf 14966579351) (lf 14966579351)) (lf 141300197728433) (lf 1603340847951945796) (lf 3227927)) (node (lf 12819243183) (lf 6241755211) (lf 1941613) (lf 3424615))) (node (node (node (lf 663569) (lf 12214255633) (lf 663569) (lf 663569)) (lf 66524279021593) (lf 5839167513) (lf 8121032761)) (node (node (lf 50029859676187) (lf 105565330604086) (lf 50029859676187) (lf 50029859676187)) (lf 9298023808193998979228) (lf 9298154428528259072156) (lf 9408965512754617893054)) (node (node (lf 123708011454621) (lf 139654889193596) (lf 123708011454621) (lf 123708011454621)) (lf 14161633475) (lf 1612353545167503463) (lf 3522869)) (node (lf 12953460909) (lf 6376005711) (lf 8523735119) (lf 3539315)))) (node (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (lf 101716973625493) (lf 15101206735) (lf 15906513073)) (node (node (lf 86321931657363) (lf 16912449553) (lf 86321931657363) (lf 86321931657363)) (lf 136901614182553) (lf 122610379350171) (lf 16980598971)) (node (node (lf 6241361941) (lf 116561118134336) (lf 6241361941) (lf 6241361941)) (lf 140200551866527) (lf 140202699612319) (lf 17248821441)) (node (lf 1035927981531652230) (lf 13893165251) (lf 66527500754985) (lf 3162439))) (node (node (node (lf 630813) (lf 15301910628) (lf 630813) (lf 630813)) (lf 105015642742935) (lf 1744981) (lf 2023635)) (node (node (lf 47832447049751) (lf 138548666662936) (lf 47832447049751) (lf 47832447049751)) (lf 1548349) (lf 68725718605901) (lf 1153060609606910172)) (node (node (lf 4228112411) (lf 139652204838996) (lf 4228112411) (lf 4228112411)) (lf 106115691421881) (lf 141302345474209) (lf 3260685)) (node (lf 8560081976655523119240) (lf 127557309087880) (lf 1908965) (lf 3342687))) (node (node (node (lf 1433745) (lf 15033491552) (lf 1433745) (lf 1433745)) (lf 31339772715033) (lf 990909030104334484) (lf 8523800631)) (node (node (lf 84122774184073) (lf 12483723316) (lf 84122774184073) (lf 84122774184073)) (lf 106115557138605) (lf 139103053766813) (lf 141304358887647)) (node (node (lf 35736342749209) (lf 136354475212896) (lf 35736342749209) (lf 35736342749209)) (lf 7121298999747529801888) (lf 195720318328900) (lf 3408169)) (node (lf 16040583343) (lf 7315628109) (lf 68726792429645) (lf 3211625))) (node (node (node (lf 1712273) (lf 12885426193) (lf 1712273) (lf 1712273)) (lf 136901614297269) (lf 8120967253) (lf 141303956185273)) (node (node (lf 120407194837147) (lf 123157516910646) (lf 120407194837147) (lf 120407194837147)) (lf 69823216672799) (lf 69825498701915) (lf 141304359002305)) (node (lf 8265006124671624773776) (lf 55531042086981) (lf 128108608643239) (lf 3473719)) (node (lf 12550840499) (lf 7449731143) (lf 16040911023) (lf 3424633)))) (node (node (node (node (lf 1351813) (lf 1089553) (lf 1351813) (lf 1351813)) (lf 828761849185206420) (lf 1712333) (lf 17248690353)) (node (node (lf 117108525670547) (lf 92369177608216) (lf 117108525670547) (lf 117108525670547)) (lf 9150418326558640242840) (lf 9224371956933029675210) (lf 1144052860663316666)) (node (node (lf 12684861595) (lf 125357211287616) (lf 12684861595) (lf 12684861595)) (lf 9371810785588751548590) (lf 1144037465621381278) (lf 3416479)) (node (lf 1333122667527872520) (lf 1035941177349128326) (lf 1621361843598295080) (lf 3424597))) (node (node (node (lf 1679505) (lf 17046741118) (lf 1679505) (lf 1679505)) (lf 9076653869361651925142) (lf 46734814781461) (lf 2056371)) (node (node (lf 100615985504407) (lf 12483625000) (lf 100615985504407) (lf 100615985504407)) (lf 68723570810909) (lf 68725987057693) (lf 1153060608667254972)) (node (node (lf 10805829787) (lf 15435874390) (lf 10805829787) (lf 10805829787)) (lf 141300197744825) (lf 9445746397716005126304) (lf 3211535)) (node (lf 11879686309) (lf 6107553867) (lf 15638241449) (lf 3514795))) (node (node (node (lf 1695879) (lf 16912539772) (lf 1695879) (lf 1695879)) (lf 35737953542169) (lf 6376054855) (lf 17114800375)) (node (node (lf 101715631349897) (lf 119858847760436) (lf 101715631349897) (lf 101715631349897)) (lf 139101174472861) (lf 139103322218701) (lf 140204310388927)) (node (node (lf 53330676293657) (lf 136354743648356) (lf 53330676293657) (lf 53330676293657)) (lf 9445602264933327044768) (lf 130307497435301) (lf 3178801)) (node (lf 167130062790672) (lf 14027432133) (lf 16980484301) (lf 3391851))) (node (node (node (lf 14161191059) (lf 704529) (lf 14161191059) (lf 14161191059)) (lf 101717107875993) (lf 1549291054145634328) (lf 136905708339384)) (node (node (lf 102815008776339) (lf 138550679928886) (lf 102815008776339) (lf 102815008776339)) (lf 106115691405487) (lf 69825364451415) (lf 17249067233)) (node (lf 125906229469349) (lf 15369543875) (lf 135805726941383) (lf 3277117)) (node (lf 12550824083) (lf 14966989007) (lf 140203773452463) (lf 3187075)))) (node (node (node (node (lf 1368199) (lf 12080685108) (lf 1368199) (lf 1368199)) (lf 1396180759832100919) (lf 5839167571) (lf 1153052362329948336)) (node (node (lf 117110136316053) (lf 105563317338136) (lf 117110136316053) (lf 117110136316053)) (lf 138001528627387) (lf 9224362949183415074970) (lf 1711436586065690684)) (node (node (lf 14832378013) (lf 139650862661696) (lf 14832378013) (lf 14832378013)) (lf 9371806279240076607646) (lf 12986944728738600452128) (lf 3547567)) (node (lf 101716168335525) (lf 14027382921) (lf 128108608659625) (lf 3490135))) (node (node (node (lf 1417373) (lf 11275395112) (lf 1417373) (lf 1417373)) (lf 1515577) (lf 12544200348022960848916) (lf 1126035161941164210)) (node (node (lf 819742003801809030) (lf 119858042454056) (lf 819742003801809030) (lf 819742003801809030)) (lf 106115557187757) (lf 123709890978005) (lf 14093884496544902529118)) (node (node (lf 10671579287) (lf 123159932829786) (lf 10671579287) (lf 10671579287)) (lf 106115557171377) (lf 15369789635) (lf 3326223)) (node (lf 15906218149) (lf 113263389532354) (lf 16712016041) (lf 3457381))) (node (node (node (lf 927837191354318982) (lf 11274616849) (lf 927837191354318982) (lf 927837191354318982)) (lf 66524279119897) (lf 47834326425623) (lf 17114783927)) (node (node (lf 828746454143238280) (lf 136351522422836) (lf 828746454143238280) (lf 828746454143238280)) (lf 9298023808194401697964) (lf 9298167940976811344076) (lf 9445881521099734106302)) (node (node (lf 123705863954585) (lf 138553901154406) (lf 123705863954585) (lf 123705863954585)) (lf 15235326147) (lf 1062975421309026468) (lf 3391797)) (node (lf 11879702697) (lf 15906480325) (lf 1135037413527748780) (lf 3359091))) (node (node (node (lf 12013756563) (lf 15033171985) (lf 12013756563) (lf 12013756563)) (lf 106115288703129) (lf 52232909905995) (lf 8523849851)) (node (node (lf 837756402579759250) (lf 1523798) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115691372703) (lf 69825364418591) (lf 141304224751841)) (node (lf 1026919682362613892) (lf 14295867589) (lf 9076870068535266394278) (lf 3350935)) (node (lf 169328817668149) (lf 16040714443) (lf 16040960209) (lf 3416479))))) (node (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (lf 101716973740197) (lf 1712209) (lf 17248919785)) (node (node (lf 46732801155093) (lf 15436226662) (lf 46732801155093) (lf 46732801155093)) (lf 106115288604825) (lf 104576584825607806998102042) (lf 1007707)) (node (node (lf 4093911069) (lf 16644522104) (lf 4093911069) (lf 4093911069)) (lf 105015911309471) (lf 140202833862863) (lf 17249018081)) (node (lf 127005875364007) (lf 1630279) (lf 1908841) (lf 3547567))) (node (node (node (lf 6198790635083801870468) (lf 1089622) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 105015777091735) (lf 14295916691) (lf 203417839386706)) (node (node (lf 7822230220957885309060) (lf 125354526933016) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1126004373065261210) (lf 53332555816989) (lf 139105067180221)) (node (node (lf 1302559) (lf 126458065109076) (lf 1302559) (lf 1302559)) (lf 11806208975238779502624) (lf 123710025113761) (lf 3178765)) (node (lf 101716705222793) (lf 114362498449544) (lf 136904835915945) (lf 3490139))) (node (node (node (lf 647185) (lf 14228185172) (lf 647185) (lf 647185)) (lf 35737953558569) (lf 990909030104334484) (lf 8121147447)) (node (node (lf 1677910037) (lf 138549740404776) (lf 1677910037) (lf 1677910037)) (lf 139100906021045) (lf 139103053766869) (lf 115457101795695841518534718)) (node (node (lf 14966841503) (lf 139652607492186) (lf 14966841503) (lf 14966841503)) (lf 141300197728417) (lf 195720318353509) (lf 3277083)) (node (lf 16040468655) (lf 7315497035) (lf 8389501029) (lf 3457383))) (node (node (node (lf 1187977) (lf 12215001142) (lf 1187977) (lf 1187977)) (lf 106115288719541) (lf 8120967255) (lf 1693419988264484920)) (node (node (lf 155033153011739) (lf 116560447045686) (lf 155033153011739) (lf 155033153011739)) (lf 1564735) (lf 9298167940976408625308) (lf 141304359002361)) (node (lf 123708011454617) (lf 15235375299) (lf 1612353544764842054) (lf 3359031)) (node (lf 12953460905) (lf 7449747535) (lf 69826438291535) (lf 3252619)))) (node (node (node (node (lf 106662426886276) (lf 3506559) (lf 106662426886276) (lf 106662426886276)) (lf 103915996881045) (lf 1712335) (lf 17248886993)) (node (node (lf 99516071190675) (lf 16912621692) (lf 99516071190675) (lf 99516071190675)) (lf 7084382990303170461848) (lf 121510733373595) (lf 17114816731)) (node (node (lf 6241624093) (lf 12885606464) (lf 6241624093) (lf 6241624093)) (lf 140200551833775) (lf 1144037465621479630) (lf 9482770506747171569856)) (node (lf 1384489) (lf 15503777987) (lf 66527500738601) (lf 3178833))) (node (node (node (lf 147339658625040) (lf 15436128358) (lf 147339658625040) (lf 147339658625040)) (lf 135801968320663) (lf 6241820755) (lf 2023603)) (node (node (lf 1252047977422454807) (lf 139648178307096) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 35738221977629) (lf 68725718605853) (lf 1153060609606910140)) (node (node (lf 4228112407) (lf 14630469718) (lf 4228112407) (lf 4228112407)) (lf 106115691421857) (lf 1153045214564942032) (lf 3293453)) (node (lf 8560118005452542083208) (lf 127557309071496) (lf 15638241449) (lf 3375457))) (node (node (node (lf 1695889) (lf 15301927012) (lf 1695889) (lf 1695889)) (lf 66524279136297) (lf 120960574849172) (lf 7986798679)) (node (node (lf 101715631349911) (lf 105565196386356) (lf 101715631349911) (lf 101715631349911)) (lf 106115557138589) (lf 123709890928845) (lf 141304358887615)) (node (node (lf 53330676293663) (lf 138553498501216) (lf 53330676293663) (lf 53330676293663)) (lf 9445602264933595545776) (lf 128108474425541) (lf 3424553)) (node (lf 1071961176731410598) (lf 13758980293) (lf 16980484325) (lf 3228009))) (node (node (node (lf 10134659219) (lf 12886089792) (lf 10134659219) (lf 10134659219)) (lf 106115288719529) (lf 6510256153) (lf 140754200477928)) (node (node (lf 102814874558611) (lf 125356540198966) (lf 102814874558611) (lf 102814874558611)) (lf 1432179870104207390) (lf 69825498701911) (lf 17249067257)) (node (lf 8265006124671490523280) (lf 178126521466949) (lf 131407143526599) (lf 3506487)) (node (lf 12148170899) (lf 7449862223) (lf 17114718415) (lf 3449251)))) (node (node (node (node (lf 1613957) (lf 1187973) (lf 1613957) (lf 1613957)) (lf 846776247694688404) (lf 15101206733) (lf 1153052362330144976)) (node (node (lf 117110136283283) (lf 98966247473176) (lf 117110136283283) (lf 117110136283283)) (lf 9150449853405433495704) (lf 8191345281055680184474) (lf 2072701)) (node (node (lf 14832345243) (lf 126456722931776) (lf 14832345243) (lf 14832345243)) (lf 9371810785588751548574) (lf 1144036915530023070) (lf 3449251)) (node (lf 1333122668064743432) (lf 14027382981) (lf 15638257893) (lf 3490133))) (node (node (node (lf 1286277) (lf 1105937) (lf 1286277) (lf 1286277)) (lf 9076626847213796245654) (lf 6241820741) (lf 1859795)) (node (node (lf 100615985488019) (lf 105564391079976) (lf 100615985488019) (lf 100615985488019)) (lf 1423172670715232284) (lf 68725718556749) (lf 2089087)) (node (node (lf 10805829783) (lf 16643981398) (lf 10805829783) (lf 10805829783)) (lf 106115691323553) (lf 1153045214564843680) (lf 3244303)) (node (lf 12685025453) (lf 120410416455883) (lf 2040041) (lf 3375461))) (node (node (node (lf 1433759) (lf 17046757502) (lf 1433759) (lf 1433759)) (lf 66524816023605) (lf 6376054807) (lf 16712130791)) (node (node (lf 6789122479188201341064) (lf 123157382692916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139100905971885) (lf 139103322218653) (lf 140204310257855)) (node (node (lf 87046200935750735069642768) (lf 138553766936676) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9445602263833815416992) (lf 1062977070778040516) (lf 3211569)) (node (lf 106114751783085) (lf 14832771277) (lf 16980484269) (lf 3457387))) (node (node (node (lf 10403111059) (lf 1187926) (lf 10403111059) (lf 10403111059)) (lf 136901614297257) (lf 1794139) (lf 1153058410315186360)) (node (node (lf 120407194820755) (lf 139650191573046) (lf 120407194820755) (lf 120407194820755)) (lf 106115691405471) (lf 69825364451407) (lf 17249067201)) (node (lf 125906229502117) (lf 117111747289283) (lf 131407143297191) (lf 3309885)) (node (lf 837769598330101906) (lf 16040730831) (lf 1144045712428351662) (lf 3219847)))) (node (node (node (node (lf 1630343) (lf 12214902838) (lf 1630343) (lf 1630343)) (lf 11437512784544570728470) (lf 6107603027) (lf 1153052362061512880)) (node (node (lf 117110136348821) (lf 116558433779736) (lf 117110136348821) (lf 117110136348821)) (lf 105015911276699) (lf 9224371956382669815962) (lf 1711436586065559612)) (node (node (lf 12684861589) (lf 14227783764) (lf 12684861589) (lf 12684861589)) (lf 1581121) (lf 123710025212113) (lf 3383707)) (node (lf 101716705222823) (lf 15638077637) (lf 16712016103) (lf 3178841))) (node (node (node (lf 1679517) (lf 12080701492) (lf 1679517) (lf 1679517)) (lf 35737953558581) (lf 121510330785989) (lf 2023543)) (node (node (lf 819742003734659206) (lf 123156577386536) (lf 819742003734659206) (lf 819742003734659206)) (lf 106115557187741) (lf 123709890977997) (lf 14093884496544902529086)) (node (node (lf 12819095707) (lf 125358956118106) (lf 12819095707) (lf 12819095707)) (lf 106115557171361) (lf 15504007363) (lf 3178773)) (node (lf 15906349229) (lf 119860593524939) (lf 8255299693) (lf 3539301))) (node (node (node (lf 139273) (lf 11275477032) (lf 139273) (lf 139273)) (lf 35737953443865) (lf 103367511432038389123694614) (lf 16577781943)) (node (node (lf 828750302635278472) (lf 138550545711156) (lf 828750302635278472) (lf 828750302635278472)) (lf 9298023808194401697948) (lf 8265136760400524181660) (lf 9445881521099733975230)) (node (node (lf 123708011454623) (lf 139653412798566) (lf 123708011454623) (lf 123708011454623)) (lf 13624729795) (lf 1062977070777794724) (lf 3424565)) (node (lf 12953460911) (lf 15906611405) (lf 1957999) (lf 3391859))) (node (node (node (lf 14161240211) (lf 15033573472) (lf 14161240211) (lf 14161240211)) (lf 136902151184565) (lf 104576584825608357357961290) (lf 1024123)) (node (node (lf 981871590655615122) (lf 14631256154) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200686117047) (lf 105784551419033653416149022) (lf 141304224751809)) (node (lf 1026919682631049348) (lf 15369609413) (lf 8781695141208057757862) (lf 3375425)) (node (lf 1387141674337476628) (lf 14966972615) (lf 16040960177) (lf 3441021))))) (node (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (lf 103916265447589) (lf 1513254010252525584) (lf 17248919761)) (node (node (lf 46732801187861) (lf 16643981329) (lf 46732801187861) (lf 46732801187861)) (lf 136902151184553) (lf 122610379350219) (lf 17114833147)) (node (node (lf 6241394717) (lf 16912957564) (lf 6241394717) (lf 6241394717)) (lf 140200551866551) (lf 140202833862815) (lf 17249018049)) (node (lf 819750800968704134) (lf 56630687948871) (lf 66527500755045) (lf 3227973))) (node (node (node (lf 237585) (lf 14630821978) (lf 237585) (lf 237585)) (lf 101717107859607) (lf 14698569923) (lf 2056439)) (node (node (lf 1237015) (lf 126454038577176) (lf 1237015) (lf 1237015)) (lf 1126003273486450842) (lf 51133398294605) (lf 141304224653533)) (node (node (lf 4228128799) (lf 136353669906516) (lf 4228128799) (lf 4228128799)) (lf 11806208975238511067168) (lf 141302345474257) (lf 3195149)) (node (lf 6789194545579406164104) (lf 1044949476048404616) (lf 15638257833) (lf 3277149))) (node (node (node (lf 148439304486928) (lf 1106006) (lf 148439304486928) (lf 148439304486928)) (lf 35737953558553) (lf 120960574963860) (lf 8523800679)) (node (node (lf 2214797333) (lf 139649252048936) (lf 2214797333) (lf 2214797333)) (lf 139100906021037) (lf 121510733455517) (lf 141304358953199)) (node (node (lf 8191210140627843104918) (lf 125359358771296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288670369) (lf 1603340847951945796) (lf 3178785)) (node (lf 12819226791) (lf 6241755205) (lf 7315693645) (lf 3539303))) (node (node (node (lf 1319057) (lf 1523729) (lf 1319057) (lf 1319057)) (lf 101717107974313) (lf 6510272537) (lf 141303956299961)) (node (node (lf 87421711769747) (lf 12214517814) (lf 87421711769747) (lf 87421711769747)) (lf 69823350956087) (lf 1826911) (lf 17249067261)) (node (lf 7084274890716363292816) (lf 8338874188302428700867) (lf 1612353545167495238) (lf 3408183)) (node (lf 7084346957107568115856) (lf 7449731147) (lf 17114718439) (lf 3375481)))) (node (node (node (node (lf 1122437) (lf 3539327) (lf 1122437) (lf 1122437)) (lf 846777897163571364) (lf 15101206735) (lf 17248886961)) (node (node (lf 117108257235091) (lf 17046683665) (lf 117108257235091) (lf 117108257235091)) (lf 9150449853405433594024) (lf 138003542139035) (lf 17114816699)) (node (node (lf 10805813403) (lf 119859653066816) (lf 10805813403) (lf 10805813403)) (lf 140200551833759) (lf 1008928926708908190) (lf 3219847)) (node (lf 1333096279248805896) (lf 15503843527) (lf 1621361843598311524) (lf 3211601))) (node (node (node (lf 1286289) (lf 16644087928) (lf 1286289) (lf 1286289)) (lf 7010591510958326464662) (lf 5704933445) (lf 2056419)) (node (node (lf 87421443301523) (lf 98967321215016) (lf 87421443301523) (lf 87421443301523)) (lf 68723839311925) (lf 68725987057749) (lf 1153060609606779068)) (node (node (lf 6375596055) (lf 15033172054) (lf 6375596055) (lf 6375596055)) (lf 106115691389105) (lf 1013431976714698912) (lf 3326221)) (node (lf 8560118009301034123400) (lf 1663051) (lf 16712016101) (lf 3408225))) (node (node (node (lf 1302663) (lf 15436144742) (lf 1302663) (lf 1302663)) (lf 66524279136281) (lf 6376054867) (lf 7986798647)) (node (node (lf 101715631349909) (lf 116560312827956) (lf 101715631349909) (lf 101715631349909)) (lf 139101174472885) (lf 139103322218709) (lf 141304358756543)) (node (node (lf 35736342732825) (lf 139653010145376) (lf 35736342732825) (lf 35736342732825)) (lf 9445602264933595545760) (lf 130307497681093) (lf 3457321)) (node (lf 1450033) (lf 14832738507) (lf 15906676941) (lf 3309929))) (node (node (node (lf 10403094675) (lf 14227767313) (lf 10403094675) (lf 10403094675)) (lf 106115288719513) (lf 8120868889) (lf 1153058410315186360)) (node (node (lf 120407060603027) (lf 126456051843126) (lf 120407060603027) (lf 120407060603027)) (lf 1432213954964668446) (lf 69825498701903) (lf 141304358969569)) (node (lf 99517413531813) (lf 13758931139) (lf 131407143526567) (lf 3522871)) (node (lf 12550856883) (lf 14027448523) (lf 17114718383) (lf 3473785)))) (node (node (node (node (lf 1122439) (lf 10201636888) (lf 1122439) (lf 1122439)) (lf 846777897163456660) (lf 1843409) (lf 1153052362330144944)) (node (node (lf 99516339658901) (lf 100065759117336) (lf 99516339658901) (lf 99516339658901)) (lf 9150449853405299277976) (lf 9224371956933029675162) (lf 68726792364093)) (node (node (lf 10805813397) (lf 136352327729216) (lf 10805813397) (lf 10805813397)) (lf 9371810785588751483038) (lf 1843297) (lf 3482023)) (node (lf 10920940896786848227336) (lf 15637995717) (lf 136904835916005) (lf 3359063))) (node (node (node (lf 1417349) (lf 1187975) (lf 1417349) (lf 1417349)) (lf 9076653869361651826838) (lf 6241820693) (lf 1859763)) (node (node (lf 711652314142883974) (lf 116559507521576) (lf 711652314142883974) (lf 711652314142883974)) (lf 1423205656265465884) (lf 68725718556701) (lf 69826975227967)) (node (node (lf 12819112095) (lf 16912449622) (lf 12819112095) (lf 12819112095)) (lf 141300197744817) (lf 1153045214430625952) (lf 3260687)) (node (lf 15906250925) (lf 120410282221763) (lf 16712016041) (lf 3391845))) (node (node (node (lf 1695903) (lf 10200743953) (lf 1695903) (lf 1695903)) (lf 31339638497305) (lf 5839052823) (lf 16712130743)) (node (node (lf 720660063086346376) (lf 125356405981236) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100905971869) (lf 139103053717709) (lf 140203773386943)) (node (node (lf 123705863954589) (lf 139653278580836) (lf 123705863954589) (lf 123705863954589)) (lf 13356277955) (lf 1062977070778040484) (lf 3309873)) (node (lf 11879702701) (lf 15906513101) (lf 139104127590605) (lf 3285391))) (node (node (node (lf 12013723795) (lf 14630469649) (lf 12013723795) (lf 12013723795)) (lf 136901614297241) (lf 52233044189259) (lf 140754200363192)) (node (node (lf 120409073901723) (lf 12886425664) (lf 120409073901723) (lf 120409073901723)) (lf 140200686117051) (lf 69825364451359) (lf 141304358772929)) (node (lf 810742502202318980) (lf 125907840311491) (lf 135805189808295) (lf 3277119)) (node (lf 1482805) (lf 13893198023) (lf 16040960233) (lf 3375485)))) (node (node (node (node (lf 1122313) (lf 1523845) (lf 1122313) (lf 1122313)) (lf 1396180759429439510) (lf 6107619411) (lf 1153051262549885104)) (node (node (lf 6641530511650192507012) (lf 10201251864) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 855787295844221082) (lf 1810525) (lf 14020088513050138345532)) (node (node (lf 14832345237) (lf 119860995244116) (lf 14832345237) (lf 14832345237)) (lf 35738356260913) (lf 141302345490653) (lf 3178761)) (node (lf 101716168335497) (lf 14027366537) (lf 1908967) (lf 3359067))) (node (node (node (lf 1679533) (lf 12214919222) (lf 1679533) (lf 1679533)) (lf 31339772813353) (lf 117112149942421) (lf 8523817079)) (node (node (lf 1253401) (lf 125355600674856) (lf 1253401) (lf 1253401)) (lf 139101174472891) (lf 139103322218715) (lf 14093884496544902398014)) (node (node (lf 14966579355) (lf 126458467762266) (lf 14966579355) (lf 14966579355)) (lf 141300197728441) (lf 126459139875010) (lf 3227925)) (node (lf 1062952877965025444) (lf 119860459299010) (lf 7449976907) (lf 3359079))) (node (node (node (lf 270353) (lf 12080021521) (lf 270353) (lf 270353)) (lf 66524816023593) (lf 6510272597) (lf 1144050661371723958)) (node (node (lf 828750302635262088) (lf 139650057355316) (lf 828750302635262088) (lf 828750302635262088)) (lf 9298023808194401632412) (lf 9298167940976811344028) (lf 9445881521099197104318)) (node (node (lf 106113677893785) (lf 138555109113976) (lf 106113677893785) (lf 106113677893785)) (lf 14161600707) (lf 1892455) (lf 3473717)) (node (lf 106114751766697) (lf 8707854109071898132676) (lf 8523735143) (lf 3424627))) (node (node (node (lf 7748434236364146507923) (lf 15301640209) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101716973658265) (lf 104576584825608357357961242) (lf 8389615707)) (node (node (lf 1286173) (lf 15033909344) (lf 1286173) (lf 1286173)) (lf 140200686117039) (lf 123710025195727) (lf 17249050849)) (node (lf 100617059377319) (lf 15369674949) (lf 9076843046387410583718) (lf 3408193)) (node (lf 169328549208084) (lf 16040714439) (lf 17248936169) (lf 3473789))))) (node (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (lf 103916265447573) (lf 14027448525) (lf 17248919729)) (node (node (lf 1243039678521868309) (lf 16644186232) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 136902151184537) (lf 138003676373211) (lf 16980599003)) (node (node (lf 4093878293) (lf 17047175294) (lf 4093878293) (lf 4093878293)) (lf 140200551866543) (lf 140202699612367) (lf 141303956119745)) (node (lf 1035923583082487942) (lf 179226167328839) (lf 57731273498665) (lf 3342661))) (node (node (node (lf 630801) (lf 15033475168) (lf 630801) (lf 630801)) (lf 105015642841239) (lf 14698569875) (lf 2023651)) (node (node (lf 47832447000599) (lf 136349643374616) (lf 47832447000599) (lf 47832447000599)) (lf 1126004372998078618) (lf 68725718605909) (lf 141304224653501)) (node (node (lf 6375612447) (lf 138552693194836) (lf 6375612447) (lf 6375612447)) (lf 11806208974138999439392) (lf 123709890896033) (lf 3244301)) (node (lf 8560118009301034123428) (lf 127556637982856) (lf 16712016101) (lf 3318163))) (node (node (node (lf 1302673) (lf 14630838362) (lf 1302673) (lf 1302673)) (lf 66524816023607) (lf 117112082825364) (lf 8523800663)) (node (node (lf 88520954929301) (lf 100067638165556) (lf 88520954929301) (lf 88520954929301)) (lf 139100906021021) (lf 139103053766861) (lf 141304358953183)) (node (node (lf 1318945) (lf 126458870415456) (lf 1318945) (lf 1318945)) (lf 141300197630113) (lf 195720049893444) (lf 3211553)) (node (lf 16040452263) (lf 7315497029) (lf 8389501005) (lf 3178857))) (node (node (node (lf 1450129) (lf 1523857) (lf 1450129) (lf 1450129)) (lf 101717107974297) (lf 8120885273) (lf 136905775456441)) (node (node (lf 102815008792731) (lf 119858981978166) (lf 102815008792731) (lf 102815008792731)) (lf 69823350956063) (lf 53332690034775) (lf 141304359002337)) (node (lf 8264866511433774596240) (lf 1613893) (lf 128108608643271) (lf 3424567)) (node (lf 12282405043) (lf 6375989319) (lf 16040911055) (lf 3408249)))) (node (node (node (node (lf 1220741) (lf 1106053) (lf 1220741) (lf 1220741)) (lf 846777897163571348) (lf 15101206733) (lf 15638077617)) (node (node (lf 99516339626131) (lf 17046839422) (lf 99516339626131) (lf 99516339626131)) (lf 9150449853405433594008) (lf 138003676356763) (lf 16846119099)) (node (node (lf 10537361557) (lf 123158187999296) (lf 10537361557) (lf 10537361557)) (lf 7084410014100092207262) (lf 1144037465621479582) (lf 3350935)) (node (lf 1333122668064800809) (lf 127007486173379) (lf 1621361843598311464) (lf 3342673))) (node (node (node (lf 1417361) (lf 16912523388) (lf 1417361) (lf 1417361)) (lf 9076653869361651925158) (lf 5704933397) (lf 2056403)) (node (node (lf 100615582834835) (lf 100066832859176) (lf 100615582834835) (lf 100615582834835)) (lf 68723839311901) (lf 68725987057741) (lf 1139548160517701820)) (node (node (lf 6375858207) (lf 15301640278) (lf 6375858207) (lf 6375858207)) (lf 106115691389089) (lf 1153045214564941984) (lf 3162383)) (node (lf 8560118009301034107016) (lf 6107537483) (lf 136904835899561) (lf 3490145))) (node (node (node (lf 1433735) (lf 16644104312) (lf 1433735) (lf 1433735)) (lf 35737953542185) (lf 5839151175) (lf 7986667575)) (node (node (lf 101715094446217) (lf 12080300084) (lf 101715094446217) (lf 101715094446217)) (lf 139101174472877) (lf 123709890928797) (lf 140204578824383)) (node (node (lf 53330676293661) (lf 126459138850916) (lf 53330676293661) (lf 53330676293661)) (lf 9445602264933595480224) (lf 128108474179749) (lf 3522857)) (node (lf 167129056083984) (lf 15906480331) (lf 15906676909) (lf 3359083))) (node (node (node (lf 12013707411) (lf 14228267092) (lf 12013707411) (lf 12013707411)) (lf 136902151184567) (lf 8120967193) (lf 140754200477880)) (node (node (lf 120409073885339) (lf 136351656640566) (lf 120409073885339) (lf 120409073885339)) (lf 106115691405495) (lf 69825498701855) (lf 141304358969537)) (node (lf 125905692598437) (lf 14295802051) (lf 127008828350631) (lf 3178813)) (node (lf 12282388627) (lf 14027448519) (lf 140203773452495) (lf 3539321)))) (node (node (node (node (lf 1237127) (lf 11275378728) (lf 1237127) (lf 1237127)) (lf 1499191) (lf 1728595) (lf 1071986469257216176)) (node (node (lf 117108525703317) (lf 12483493912) (lf 117108525703317) (lf 117108525703317)) (lf 105016045559963) (lf 9224371956933029609626) (lf 1711436586065690716)) (node (node (lf 12684894365) (lf 138551351017536) (lf 12684894365) (lf 12684894365)) (lf 9371810785588483047582) (lf 6510338141) (lf 3514795)) (node (lf 97318121824421) (lf 13356277897) (lf 15638257893) (lf 3424599))) (node (node (node (lf 1679493) (lf 10201653272) (lf 1679493) (lf 1679493)) (lf 9076653868811560468630) (lf 5704818709) (lf 1728691)) (node (node (lf 819738705199775878) (lf 11274993704) (lf 819738705199775878) (lf 819738705199775878)) (lf 106115557187765) (lf 105180088500219139439820828) (lf 69826438225983)) (node (node (lf 14966595743) (lf 17046683734) (lf 14966595743) (lf 14966595743)) (lf 141300197744801) (lf 15504023779) (lf 3293455)) (node (lf 12684992677) (lf 120410416439491) (lf 1908905) (lf 3424613))) (node (node (node (lf 1695919) (lf 10201735192) (lf 1695919) (lf 1695919)) (lf 66524279119913) (lf 52232641470487) (lf 17114783975)) (node (node (lf 828750302635278484) (lf 126455917625396) (lf 828750302635278484) (lf 828750302635278484)) (lf 7084401006900703232156) (lf 139103053717661) (lf 9445881521099734106334)) (node (node (lf 106113677910169) (lf 136354877866086) (lf 106113677910169) (lf 106113677910169)) (lf 13624713411) (lf 1044961022799544484) (lf 3375413)) (node (lf 106114751783081) (lf 14832738501) (lf 139104127590573) (lf 3482023))) (node (node (node (lf 14161207443) (lf 14630920282) (lf 14161207443) (lf 14161207443)) (lf 106115288703145) (lf 51133398278219) (lf 2056315)) (node (node (lf 120409073868947) (lf 14228602964) (lf 120409073868947) (lf 120409073868947)) (lf 106115691372719) (lf 69825364418639) (lf 17249050873)) (node (lf 1026915284316102788) (lf 125908377182403) (lf 9076870068535266394310) (lf 3309887)) (node (lf 1387141674337476628) (lf 14966972619) (lf 17248936173) (lf 3391869)))) (node (node (node (node (lf 145137145610249) (lf 12885991488) (lf 145137145610249) (lf 145137145610249)) (lf 11437512784544570728470) (lf 14698586323) (lf 1007735)) (node (node (lf 7822122132367603810436) (lf 119856968712216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1126004373065261234) (lf 53332555817045) (lf 14020088513050138345532)) (node (node (lf 14832607389) (lf 123159530176596) (lf 14832607389) (lf 14832607389)) (lf 11806208975238779568176) (lf 123710025212065) (lf 3227913)) (node (lf 128105521160359) (lf 15637979273) (lf 15638257833) (lf 3391835))) (node (node (node (lf 918828892453732484) (lf 1523847) (lf 918828892453732484) (lf 918828892453732484)) (lf 31339772813337) (lf 121510330671253) (lf 8121147495)) (node (node (lf 18143619768341) (lf 126455112319016) (lf 18143619768341) (lf 18143619768341)) (lf 103916399665325) (lf 123709890977949) (lf 14093884496544365527102)) (node (node (lf 12819095703) (lf 136354072559706) (lf 12819095703) (lf 12819095703)) (lf 106115557105825) (lf 1876069) (lf 3277077)) (node (lf 11879702695) (lf 5167996997) (lf 1630370142700273738) (lf 3408231))) (node (node (node (lf 401425) (lf 12080783412) (lf 401425) (lf 401425)) (lf 66524816023577) (lf 8120885333) (lf 2039929)) (node (node (lf 1269787) (lf 12483739702) (lf 1269787) (lf 1269787)) (lf 9298010295745849426076) (lf 9298167940976811278492) (lf 9445881518900173848766)) (node (node (lf 123705863938201) (lf 139654620758136) (lf 123705863938201) (lf 123705863938201)) (lf 15235342531) (lf 13208400242012188368966) (lf 3506485)) (node (lf 11879686313) (lf 1695823) (lf 7449927759) (lf 3473779))) (node (node (node (lf 1220629) (lf 15302008932) (lf 1220629) (lf 1220629)) (lf 136901614280873) (lf 104576584825608357357895706) (lf 1040507)) (node (node (lf 2214830107) (lf 15302344804) (lf 2214830107) (lf 2214830107)) (lf 140200686117023) (lf 140202833862875) (lf 17249050817)) (node (lf 127005338443943) (lf 125908377247941) (lf 9076870068535266164902) (lf 3440961)) (node (lf 169328817643540) (lf 16040845519) (lf 17248936145) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p2458783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7f2559c7fb15631c4c3ad81fa955f0bd41a74aad855a07ea555c2e3053d2aa63f387b58e221ed42a14aa78b86150a552c7e515471c6c3ecc7d90c452a8617d8350953f0bd44334a9d855a1a6a54dc08303f50b6e1ab83cb07010b6616d803905b12a6620f849493fb1bfc54b89e30ba227f254bc6ad0d56135c51e4a3f882628fa54ac26b152706040d649e385a2278a548c3d507a2154a547c26b045d2a2e5458a8d89a217543544a8b940a1aa435584d313c52a261ed803f09a61762543c3d707012a062f4861a94fb00bc01880690bb218722ebca7d0baa175c5404a858a6e155a541ca7d0ba61744540c99b007e29fe16886ac94fb1aa435582cf133529ee099813f069d266e264899a8f9f0fe41f6861a88f31a7c3fa871b0f9e1f642df84790c4529e62f5840b0c3529de17d86850db529d6141816301b529ce166820e94e30e342bb4a6f8c66111a536c59d0af1289608c83db144929ae0f1834a94d30dc42ab4a678d022962532c61d0386184a531c1b7007d2986140866e94bf1a5c52ec9d70fe9296e2758a598c920b9435e479590061e5252bc1b704211dd64e487b285d7011417587350faa1dd252ac62714a705c42d5855487c710544e843e187c20f8a4f3c27713cd29460f482b704191ea613b81e306911ce63d4870f808a1c3c39c4a4f883a139c23e4a4d8c8a178c35c4a4b84d219c2524c0f7054d291e2e6803e8e9f1c643a7474b8fd61d2a51cc9d70f6508061008a390d3529163d9854694870df42a94a418ba2187251fc5cd0c3928f62e88a249477196417d89ea947325f43ad4a1185de284251bc1810af128d627586470d7928ce5138748946317bc36b47ab8d72275c3d54a2f838a0162516c59b0cd528ae134866e94531d643be43e387c61ae23b7c76f05691d663fc8758944f1fe43da4a258ba600fa511c5b30cd528862ee8564943f132c50ec3790881286e3b188030ef51fa638987e894331fa43f5877e942f16e44ee43eb8d7a0fac35d4a1593b21af2509c1e306a128460f68230941f1f0c2b14a0d881a1862505c37f007d1d3632a81e704d208c238ac7150e992826311875710061f62503c5e50c2928162eb803e9407168c500c2850cd927fe2f286d893fb135435449fb8d3627e63f389f78ff21fda4fac7070cd527ce13d866c93e3263c3ab49ef8e221efa4f6c4e90d7927ae0f38263046127a620a853293ab27543a649e783c60d4a4f2c5db0af11d8638c876093c70b3c01f49e18fce277e3fc875903f91e4e38b879293bb09fc33849db8f721d724ecc7e513af200c40049d58fae1fb24e9c26f0cd927461be83aa939f09ec382866c939b079c32a82690465272e381866a9393200c3de49c7812611124e2c2c9007d270e341841b0c4526fe1e689c4937b2004403871b0e261d5c3bd876703f60c8405f821a9377155c2aa83d90b9e00fa4c4c3fd131126e62f883fd00b126863298638933f18f435d499d8b8616fa4ccc5c3130616fc3fa898b90061f3a4c4c1c900b11b1632886eb0dad1a9e33b867b1296262c4c486a70d8a262c33f894d0cf6252c34189390cee21ec4248827058e0b1401f8999092a125c31483b3137a1b824ccc67b12960b1c43d8827058a00fc35386c5131619fc4a68683127219dc424829701ee1b843148491076a002a353c68312721a9c077887b131619ec4a58677104e26e4162803f1376174435446a790921a0c49c8827133a19ec4a5867f129a209c43d86770d0624e44c586c51092267c18389a109321a9c35782c7058a00fc1da8999054d1a9e33d894b0cfe253433b86831272212443d899f060e1a9c15149a193421b6435482c7058a18a401f83cf09311b1633f894d109221ec34189390d8a17b44cf46c5931619fc4a6867b12961a0c49c867710f6212436286cb137a0fe424b82970d591b164c5867f129a19ec4a58683127219dc43d8827137e26e4163803f138618a43628491138b0f3c35449c38cfe253433d894b0cee270637286da937f19ec4a582c51373262c33d894b0cee26224c5c67f129a19ec4a58683127219dc43d8849104e131c264803f058a26e4315898b137a26fc4dd86da937f122415149bd86120c1c02c49bb8cf6252c33f86e51299262e4dc81f11092209c00586370c561a0c49c867b1296130c33f894d0cee141c1db849b0536262c36d49b98cf6252c3418939098e21ec41384c9007e0b1433b829f0cf6252c341893910f6130c33f894d10920c241838059133e26e43288962937319ec4a5867f129a19dc4dbc6e5136b17ac36b49b38f6a1fe43f349b18b7219aa4d7c2190ac226b63b487c38fae1f0a4d5c07f03f926a608f82a0934f03dc24a49a585e60a823dcc7150f71268e053821a93430a8431586d8933f14242838058933b109c212800a9337131c01f499983e2002a4cbc7310e1b00ac3868724932b1f9c4c9c7110eb207e24c8c2190fca263e4018762931b1f9438d87bd0ac1262e3718962931319fc4a686e50d59261e1b98440930b18d4315897893070ab434c4981876e0d924bfc731008925f638987fa92f709c406d4979830215f24bbc099088d25d612988e092e723844b8c25d115d25be1be844092db25ac4708253118d25ae1208247119525a649784631289258e4b1896792ca246c231891e92cb11a422f892c92c72494499845d1291) (ReplayFast.packedGroup 6 0x219c34781ed0c712d9e4398329097a130c43d845d10dd1ede3f587b696cb0d6c1dc4b6385ca2d7a5b0c70514592d7e54e823b169d2d762c3854696af07b4177829e9003200c4008abe969f1fec3c1cb0104351db63c1876c96970b8c1a74b498cfe1aea58fc07901f120d6409883500152c1e29b8af383ce18e2577c00900e62b72194c71100d201940168031065221bc26d84e116962bca571c6e50bca195c5a647c180d2018c41a804b07520eac1b783908f2f276435c41f383e618e2352c5dd0d710ca619488870f2e133459643298f2e1c44017802d16921a9444786850ca21b6c337866b169a08e42c185e50bea220c35582a906522bbc16b885f060a218c32681f915c62c7a352c797099a21ec43b84e90d021acc5a48b4f145a220c32286b9100e1fac3e08b070092012c2f986a4945b194c5164b4f8bb62c3658685dd11052d2637b8796964f1c0c4434797805a00c426f871100d2019429987970fb31c24381886b110e094c3ec47978e2201a4032802d0062137c2998703110e1e5c31e86f1111d1e5e5a785830e2201a4032802d0062137c2998877111619f45a4887f00c61274593843f07521bc41c1888f10e613c420e85c30d2e1fec3f5879708b6119c05280d510ad2d3e388806900ca00b401884df0a6621dc445867d169221fc24e8873169e1c0c5ab888696b71fec5acc7eb0f6e150a5abc66316ab1f9c3fc87f716a7170c34b4b4f8c82191c44386ed111d2d265a48031005a2d3c2704b518b5a27425a7c5a913a12c3e17182e5161d2d265a485a90d492d3634286d696971be42994b2d965a21ea3ecc7d910bd2d262e5806900ce00b40188b490a6e164c2a9861d0dfa0df426d4b498b9601a40338049009617cc37287da938714dc0b885990aad1f6e2d4861c8e671ccc02246df8ff21f6c4e146dd8dba189436f4b478b26154a5a2c5cb15b529de3748a768f5f1ec43d74b41801203dc56e4b3b96661a8259bc887165b118c4394af983da0c1457ac68d053d2b06032806305022cb2389c7130eb607e23b1c7f50e371c6c3b1821c953f1bbc033806505f609bc1a847d9848e097c57a886310ae02bc04c8af88f7b19ec4454711966e21cc388851d0dd621ec23188868e2f19ec54e471196762cdc4398717093a1f6443587bd10c61c4444385b30cb219aa388c88b00ce1c4453e89d180d2018c4e847118cf61c442c186410cc6097454f47bd893a1c5c4398b3716761ef45608886967b19ec34b4ac1911619ec5a08ac10e231f9c38887f7167a1a5a5a0c06900ce018c4e88a7c8f7b222c3288b410bb61794441864f0cd619ec2c185a70ac221fc3de85c30e361fd434b4b4180d2019c018802f0c3618642d385d89583160c327866304962a7e2db885a8fb32a7c5a088631116193c033806506a20d3c11c82a916861fd43ec871b110e1d8c1438ac110ad2d0e33d869a8fb31fd438d87d910ee13fc231887a9683019c03282fb06a209bc136888708ce215a59fc1ed054d1f6633e841d0c821f6259ec5c30b5221fa59dc7170096011c26184cd0a192ce638887db0c452cde38b804b008e144425c85128ecf201c389876704392cd634d8b338ffe1d840fc4b3183d20a82597c06900c6160c2c583ab06fa21fa596c09901b92cae52e869a9653297435c4b2780d2018c592c58307552c8e1718218964307b414f4b1180fe2c4258fc7630f7a08642b082e30bb61b6258ec09304252c6e0f4829e963326343314b179552198a58ac28d01320a4a589c0fb054d2c461b3844695ef2bdc31c4b0f90ce218c0f682a08d4b01a4033861b0d4a185a586c06900ce1bdc585c59b0c352c262e08540960f160c2b049ef8c4615844f787da960b0864581c80716031fac3b34aff8fd61f0257ec1fd086e151a57dc1ed10cd2bde004853c95eb0194031823904be036c42b4af395f6221a38bc86f10e62bcc439886f00c61c5c0328af701b62bd257bc71710e621bc034806500c6012c41a802d10262bdc28e8afd08c2215c06a80a100122bfc335865307220ea257fc06900c6012c41a8031102616b41c085a107220e8a57ec28115e92bde43787998ed621ca38bc87310de1c5c3b5c45d10f51c5e437887315e621bc272851d15ee21cc57a806500c600b44098717015e09d405080dc8e2f02944378873083201a40328063008e20d4018881310c602ec327800900d6037411c821d0ed61c5c3cc845b07060ea42d6838107452bde0328063008e20d457b8afb110e28ac05c828101b92bee22f887295f301940318047106a02d405d826701b92bde4398047106a01ac05d8af3145719545154af588c2215a579c45f110d2bc6016881300e20282577c66f0652012402382c314560c3a576cac50c712bae33f806900ce00c401786f70d721764574c5db0c2d2b9e30b861b0dee1762572c54315461eca571c8030ead2b8613f866c95bf1a1c25e86ac95bb0ee424d4adb8d0a1b943554ad98d0a1b94354469f8cf61a7a56bc53d0c712b56406878186421c6638c878095a717cc30d4ad18bba157a567c4eb0d712b3634686d892fb25f43db4acb8cf6170c34c4ac98b361bdc3364ac78586219a562c1e910cd2b0e344829e932f265c0224ac1814e087255fc67f0bba0b944cf4abd8fca1c6c3de8abb8bba158255cc5db0ac12ade15e88668e471c8c0154ab58106)) (q (ReplayFast.packedGroup 6 0x224c13a88c6908f23ac13a88a2908b08441078843836e05da420c5a10ce120fe12781f8907b16b4338483b8b0e2e2a41cc701151520de3478b4090671a1c541482f8c8a2882005c8230015209641088389027207c41b480f903620ca401c82f10051fe641387f88fd720b43f547e390621f8a3f0c8190fc11f7e40a87de8fbb20a43ee47d5902e1f523e5c81d0f951e9e41287a680b3204c02c477990221de200ac00d0029008e0068022803f016c00f4059901e0162003c00700b1001600280588017211400548399086002a41bc841001520ce41e800a9007214400547f99092002a3f5c84f00151f8e429800a8fc320ec00547df906e002a3eec84b00151f5641c800a8f9720fc00547a7908e002a3bcc8330015013e027800a809b0134005401b8036002a00cc0190015005600a800a80a301440054017802e002a015c779005501163d380448e5b1f5439647298faa1ca2390c7d50e411ec63f187ca8e831f8c3a0473d8fc61cf238fc7e30e3d1cde3f587368f3f1fe43cf479d90061e723d1c7b10f45188e3f086228e6f1f7431147358fbe188a022c73700891cb639a804480571cb401547298e5200aa57bc64d043111e633d8478937b08fc4de4a2580ca289203cc07915ed2bbe2138aee9683109c5a04a838dfe2a0a4ccc67b13312ffe3248bfe975b19245d64acf8c8e2b3a53ec06714f930b631e866298570a245f54a018b5e28025d9c65b17652e861368ba0960f196c58349b98b0e150a4dbc01b1371074602f81d0839f017c0e7415380ba054a202c685136d01860308404985319e44c14c278cf2267a4cec67b1339294613d8a50979b09dc5e64a778cb229da543c013150d0e4600d8390813b003c04e409f801e027a0f2c06703c90596032816480470054011416b80ca05aa0b3c06502cd262600d8988816b005c05a40b9802e02e205bc017016d061600c81848177005c05d40a3801e028a0b4c06502d1062600c8188830f00640c3438180260e020bdc01102f505de008817682f300440bc4175802205d25e5c0651795028600780a097130f2c5c442db80260b6a612c15104a20c82602c11f09c62ef601e82e096f3308c4928c05184624945de82ef05e6246c612891f1236119c5bc816311353096611846312492de648d884308ce2de2611c2850e0a2faa610c707183f0a145f54b79913600845bc4c1d82c614d260dc15d06a530661ff83f10c35305e30a83f30c393056324821916062d22609c5a30ce11f5e01083a88fa71f5c3e94c1180420372607c62514011d6e3f5875a980b0a0c5e24c0189e224723e8c7f90fa1280e3298a028fe7195c56646738ca619ca398c65115991c9633c8c030bc2011439887f30e4a30146004c0d86f6156a605c13d0541302620e891a980f104c2984a258d5628943564995932a198a602c5c70055300e25882b10d35300634c8697056212bc0154bff85d22ff627786bc97f71a3c14f408181020ac40fd4109821207ea395c02b0f4e1caa5fcc11d0a592fde250891c87ab18541ea861a97eb04dc1a84bbd977a0a141418bc512492fce0b0834e97e319e434c4bef92462fa62ee89288f0b1f8c3c24bc985522f0603f81fa977b246c5de889b17d22f045f54bbd97822fac010882112c62ef45e44bed857a1aaa5f5c5b90ce92fa62338924977b058c06e8bbd06992f9e2dc867097cb16e44b140a180da043c0504be38042034a5f0c02101b52f7e33e84a10d2d2f763b2821c97b707e45ecc9f104391c9e393802a97af16c43384bd580420eaa5e9c1e905392ef60358bbc97831c145e04bd1881e14b25e7c3710aa52f360b88a5095870af45614bcb826204340b34bc9924a246c4b1846711362f1e0108a74978b246c5e1c46711352f063848962977f1a3c15346738b7219ca5dec2b7057602825ddc41d12392ee63848bb7882a186a5dac37b0aa5291e2e78a4695ef01ec57b47f18cf61a623c4c7f10f112ece0c0822e97632ec4324864f126d2ec6472864711e52ebe320864311c926fe4ad864712610c4e24881bb022226fc01f4311871a15f211ac31300a60c42116c2350c5608b251bc65b146d2eb61748bab89f21af25d4c4d709aa00fa5d3c4d109a600fa5d2c14306292df631f858516fa198a5d1c211041a046c04f4ba185f202c41184b9f8d161a3c4834ae18b6a2b825cec64d135d28be00c8a2e973717b418386d8973307642f6861a972f003c0098446972b169c2ad4b8b9716150a5c9c84f00b12e463288932971f00240f94361892a125c1b083b8909b2134415800a971b150c51981929717276c0fc4b8986ae0ee23bac55f0eea15025c3c00f023628f25c2c00f002611225c1caeb16ff221c439832916fe21ec25c8b8188be21ba5bfcaeb166d2df650787ec8e5f1fc4397804496f70c1411b4b7981b6037403580ba95d70ca457584c310de21cc25e876a96db1944375866a95d72bac5ba8b6c96ef17cc30b4b758b661f023fbc7f90fee2d4e33d8b52959f19e45674b738b822dc633c869696df08242ab4b6d8e2201a4032802d0062138c381853296d701a403285328f231fac3c84aeb8b42194c4398329005a00c424e8b67111619ec33587030e0a21ec271886b083e2bac40287f90fee2a7442f8ac116d3119442b4aeb8e0621ec375888f09d6191c382886b0ca6296c57588630a6e) (q (ReplayFast.packedGroup 6 0x350641188271a6218dc5cb4d3f8eda087269ec5eb00b134ee17a881c9a730bd437786da9a6f11744114d3595461fd2699c3f7093134c622e88209a5f04d436d4d2d826e05a23afc2810e2b02641074667807600e42ec46658b660eaa1aec35d07de0e42054c2d305aa00fa00ec6530caa24dc33386650c7618943138239111e20c400e83670e2a1d7c4558289015225541bd85cb14c71aac3548555023e298a3afc715003a24dc33286251a5a223c4188907152e0b14163875e9a4b1db4311475f975200fc1ec86a88e2b007449b871512aa34bc313871512aa199c3af85c10aaa258432a88f303ea18ec312862b04720a1c48c82ad03f21d5c4c7821905c6241c153829f036e3492697c8ab06fa34b23c9c2ad03f11d7e38a8955003a24dc1be89290ebe2464143846111551d7e00e871512aa0df4494837112c20d9c32986670cca08e4156875f03f21d6c3fd84350d3d1d7e11c893708c222ac20c81fb0ebe1e4c21c845d093a253420a85350a560344695cc5307511c5600e83670caa23cc32989370c7608e4054828505121c544554c47882a0ea25edc35507212f6620a85348e3b107439b4715926e029c4b08919055a18ec11c8bda8153256c479888d118a161c5ae87b30f7627244c7874f188e08740c983850152029c38e401d83ea194c4ad86670cca18ec3138239003a25845ec8289050e231448c82ad03f21d7438a87c31926255441d85870b82063c2b081cd0bb61852692c11105c1007648389370cca18944478831003a1aac35482c5174e2ea4690c94d08ba24a200ecd21118a194c4ad8239111e20c42e0801d05520b1c41d8a0512a9007669086670ca6199432a86250c5608e400e86ac9a43195447989370c761894315862904720a24690401d8b82256c4478831118a34944aa858713721ecc3dd89c90e9e311c0c98383003934965028113054934860fa88ab014e241c690876504360b8c6928d2c9a4322ac69081f50eb207ec1548d2b1a5b11844944d2b888e349e66382a497b318a44558d21126e195447980a70c7608e45ec8d269a53189431582a69a4f08e40fe401d803a0e9a692c4471a47331c1534d2180fe020c22389289a3f05c42aa4d1d8c6634042a04b4f85ca2d3c6144d1b826e059268cc26904ce2a0a1dfc3bf06d52fb63188bec9a2f1a9c47e4d1590f600143fc4d1384d208ba688c70d07ce04bc4bf4d0f8e0a274a505c445088e047c50549c598ce2712686c021074d342e2c586629a13001c00b4d0782c60372682c4f31499340e0078013089534061b3844099ff07f44ed8b5c99fb0dfc5a34cfb89e61ae267ccaa30eae07f267bc4130a6933d60f0861899e718bc678c6fd0d5933be26684b9128133b63838cb499d71fd43ce847a99d3058c2974a9b84a22a6a39cc41f0972111227dc73909f52dae26986ac940b175450247118e222daa673c00f00262084266844a8e23019403487110a691c76397871d003d3396317844499c7056c1a74ce184ae093c48a4cdf8972337620f896e997f165c65f4cdb8b5a155266cc41f18dd335e329865511d9335620e8b3899a7194c4204cd187ea0ee2664ccc90921333e21381ef0c7133362c985370b961552665c13d00f9332609e8498998f043c036809c998b0f243864cc390be001400387e09983118c49b4bf7895a2fda65fc537148532f608c80dc8f4b297435e44b7896e1ca43d2473d8e7a021a4e9c5a713a532ee0f0861c997317744ab4cb789d624ca65ac26f190932ce1be855a99630ddc2204caf97821112656c01f032532ae20c893699531ee42a1473380b6017c0ca40ab84361ccc0554ca78b5a19aa652c4190e6d328e04281fa994304dc1a74c9f800e001400c4c9d8a6e164c2aa43138d0e1ab435483130929326e1fb8b889933107c2618444886310c42a34c979102265a64aca270eb2151c58881fc8f2f1e5c3314c938aae154c0dc81749923106463c4c8f8e322032646c2870ce9274e32a89d29917177459c8c89900a1ae2643c5370aa5321632a866e9907150c4bf85c50e1932062cd866c98ff160c2a14c7d8caa09d4337473d8e7a1c9a43bc877000e00143d34c7b850e19ba3a0c9290c8e246a399c7410e6531e659c880498ef234427388ce98eb31d412e8253115931d64598257119531ce639824b04ae231a639c8ad048222ba638c68111f531be6378c71127213c44964c7189d213ac4954c6f929a24dc273894298db2524250893e98d70fc41fd83a898d322ec23188b698cf026c165820e98cb3194457826111293196126824b1121318e2e188ea98c304f407d4c5f929a12844a14c5d92aa162c4624c5b826e059a62cc59d0aed315e0a080b898ab054428c4c5387f60e4255dc645157531366268c518b862552627c13d01f131362a089549897170c2a04c4991ea296446f4c4792b623cc32685628a1f004400782108a17143c02a850a988b01440268510988719e44834c41828202d261fc37907452a0e6178a82987b050405d4c3b8a7615da61cc177042930de4a2846f114530d644f80a711cd30be617892d08ce2282619c447023a1102618c1eb084618e2617c46308de22725c5c09901ad2d063fc846300152a2e3d384a10ff12a0e4a4893308ca229a510c8d3119e118c46c4853807603e2428c01b00321602427cb390ac6212e22c821c9093) (ReplayFast.packedGroup 6 0x52440d80010006193c00543698586084a0a4c993103235040078003000200443e5814904260aa4161880315162d0c0a489931032000400187cb1a82003c0088213058600dc410882704220da43fd87e9102e20b4140846b0fbd0ad61548aca82930ad440f881b02920b9441886f1000600040a4850f0fd6206c15a881f0f960b94418868d1ade31825cbc7e7102319ec59c450f8002000c40d82b5103e1f2c17288310d1a19443768c60829305241b4c9931032350411c850e8293264c40c82b5103e35040078003000200446b287650ed22c043b68a270f861dfc3f78817105a0844109827f05020aa43ea87df064205240a8814d104e1c0c6c68a2d109a366c4148369172e20921b4c8110ac615841f4897f0e1a0da45ae4d9b802600442d38d9a972f367c5cb48179a82003c00889931032084400180010cc6369440b827d1b2336443ef4da58b161dcc4144da1894e19f434d4d318dee28b2683c7031459264e4118993104e341c41882b5103e206c172864f0476086458088070cfe296a683c8231326209c6988d070002000c4118993104e118c3f54d93860e0a7a697c0f5054d341e4c98d07102a0ad4019800f001a00043288b97006e18bc3718d2f01aa02ec61e813f0db5362663c8a589a97167c2bc40ab97fe0fac0554d4787ce157a673c23b166526be0e4831693270004001800b1a0e205440d8003000236946c982890faa264c41886510dda339c3428c61135e341c40a8da5000600044c988310dda004c007800d187a035451685231a8d31866a080330006000417186db0f9613fc63049af8dda19443358583169a176c4d78d4a99cf000c00088030cf60ad440f82ad19ce208420c8da09327000c0008ce71042106440d864f056a207c11d82e51326200c10c86791a492b7e156823b0e26201a3d2c679094e13c43d28d6893270ad440f881b05ca000c0008ce710421064327823b13261e9c3408d889327369415a881f10360b94327823b043212f456f89930ec9369667388210006000422f87ea99470aac6514da385c60a7c3e54ce7800600042148ce71006340c25c87a70cfa107415a881f055a368640d864f1b3b08ec50481f89b27003c006800101b2037409980ba9a0f000c0008d071b261faa6c5c6bd07d613ea6bcc23b0f25341e00080030016341c232882698c331841534d079046341c2308ce69a0f0ad440f80010006200c01a803303ea0b8440d8823014e193c6a08013001e341c24e8461104a111c39c86290c5e1e9c33e8b5f05c60b943e5883105421bb463086da9a7716d41454d079046004c007844b08c2208256fc00300020aa415688030f961be440ec6890d590ad640d80030002004469d88310c92207415a882d14a21f846ce8803057a1bec6c58d7919ce2b7c68387a70fbe1a0420d808319f1362e0008003056a20b44138d8b0fbe11944114d9d8002000c15a882d0d2636744128da1006f00cc009800f006e111c681841f09bd3686009800f0e0e111c6cfc6291445367615a882d1046117423088271a0e20526cdc5571b33189c3354d598e0a16cc33a4b8595661a6215ac81d1a82003c00882b510320adc10942b5903634ec4188003000235643ea82b5170a20a26cbc5e10e5d2e160098011170a20ac6c2c59715092e16120877316ab359c6164773802600442c185891b090ad65aa858b0482192433187e7144e1d640fe81f9162e041c18d8811056a1dcc39583c7878e151a096c64905d2086c09686bc96ab162c5c2867904822d525c2c2410b1630b43f3875903f2192434a8b169517000c0008827170a2a2a6acc013001a00440f18d59104e16dc20a81a917720e940e385730311356623788150b6e35625aacb55185910c62188b389b2b004c00885ab0ab5364e00080031b23119c0054d8f883e11223b8c2b50e521dc2535c6ff14d53636009800d0b06358a6acc2831ab1362e007800d00020a1c06e80d902ae02ea6c4cb391aff1d9410c4d07850e341a4f8c9f103f5341e007800d1a0d35e6007800d047208fc6838814970b000c00084ad170a107c4124d3b9a761bcc00080031afe36243f58d790db235be3148d6e9b131bbc398881c9b0f194436c4d6f9ade208a6c0c6290c5e1b5a159c7290ee20aca6bfc0030002002c69e8d791b0235fa6c2ca85105535fe6bf80030002360e5a087ea9b0334f46bc8003000235fc3f582ff0dea141436d86291adf004c00780030002117c6b74d7f85fe000c00086510dde1b6c2828141026e209c4118d7f08ca1f7a6bfc00f001a0a1c0694d7d954a198a4d7c64d135e350411c823d1af7143c40c4d798d1a20726bbc2b7053d040e1928103063d35d60bf81d7039535ce27f86da9ae305f417b822c9adf111c4124b858006000424e84ad170a20926b6c2e504312c662c28b189ad7004c00784471ab620826a0c003000218dc6a08b97104935a633c8a9c9acf1fb43e18aba9acb086440d4d59801a00446ac4d63882a0eaa58bc58b162d35860a1813d0545357e28184049a5f34b469781689a83000c0008d411abb1fac6adc45f001535660f181ae9a7b17b469e4d578aee35562be85e90309354e144866e9aa32d6c4c14d418c5635045114d4f8e261dfa6a0c7031a813536381866e9a9728b44154d4989e2299a6a3cc530745351632789a29a87037406c813302d1)))) (q (q (ReplayFast.packedGroup 6 0x1822b3c06900c60eac1d1835f0ace314a5bbc03116ee34ac6ea4c6198c21f9a695c54d110e21cc1ac863308ce372c2224b7786b201a403185370a9634aa587c6b9106b201c57f8aba8a9b18cc5758dd110de11046e7806900ce012402586eb106a21fc29b854b0a9a2dda41ac6270c662bac6e8886f08820d642d986710472373c381887b0dd6223c37b888b0e0a11142e18835111619e4435862d0092011c017802d009601b4046809310ae330c1708151055a260c5878817902e0c826e8c06900c600c42148dd10cca37561ac83809ba703dc24c4dd18b5a14dc29c806900c6012c1c883a89b9f189c5114dcd8f761d84557879310d52abe0338065155d2ade55b886a97072ce43b289a2965f0d4417a82de952b107463c89c093a301dc05d432980d20194023804b0d660ca4441845f08ce118c437885710f61c444e8887f17062a5429685830cc22cbc289885b193e1bf4435888b0cf2170c6e68dcf187a01ac39c4dcf80ce018c0c082710359373603280630092011c02580db01aa09f403f8cc3055a2e124e8c59713a1110e0fe807f0885372e42b808d10692e0606e80db00d602ea2bfc6270afd1f6632d863886531acc0348065008e012c22f846310de21ec3ec887f19be144c194852c8fb31f643884a958d66012c023806500d214b4289863d152a117c233886f10ae107c3848b8110be371e04c844497031acc025804700ca01a42968513083e371c4458c99088202341b78834952b019c03280630092011c02586630472117c233886f10ae037406d8099011a330c05d825304ae21ac42d85a515291f666e587d91701372e37e888b1b961f9c4fb849d0b862dc26e5c7e513ae18f437e888b0cf201a4032852d09ca1a926e4c3a917b60eaa6e3c7e713ee20ac43547d98b0a18f4331846310f61f643884dc585de370c087829c9b87098c1074dc183d2079c46f4dbf83c618526dec2c31635212e327884a9b772aec4834db9846601641184db78012027a6d8c211041a046c6d84db583d208346d9c2bf058200fa6d8c1bb007d36be0f8880e9b5b168c4ee4dab84fe0a0401147a38f46202a6d4c3db023e00fa6d3c1e90e291d0e24884930d1e04c408680f881c71d0c0714da59b3e1a242698a9713c6368e16286aa9b3f1a2435686a9058e278a6cdc7b70a8d363620a852a9abb167c0bf85789a9b0bfc36d4d3790c60014003880e9a671bfc684c1e30c39340e1f5812712fd327e20a87090a69311632d85770716006a620c41f1a662a625f5c07718811f7e42b8007000a1f7a4e2c23b04310d761d5835d074d000600089c4815300040544ba980023422502c0011409298e0008a6294170004505431380020c4a5d3c001193d013e000804e809b000402640178002005a028c00100a1006600080188037000400d485180022142512c00114492e8e0008ba8948f00045234a9780022e9a544c001174528f60008a9693fb000454449e3800228f24efc00113f9175e00085d69073000441c49bb8002278a419c0011065266e000899a932b00044dd403f800200fa416c68109e21ae2414c0011889209e08880f890470b341978119022a1ab4318820e904304541a748158232059a3d3c11301f5190e120864313290526107821304fe05da01bc4f905ce1b02008c2ad0d410036135822c800709cc5f54001800600040068d5d001a34dc4138821001a0524001800104ea1f7c230800a801b0044414800300022094681849d001a200c01b84b90f4e19f440a86970ff636345ac4821829219546a648158002000c4ef8824806f00dc006cd03000600042668b4110462054006882c902b000c0008b41104220b2006c149104e119440a82750019277e68180111052052400180010b86200c266882710462d04232882d102a1bdc63e44318862277a6cac6e50db1364609c80b49b0b17e42984d7b8b3e28da6b7c6f90cd535ae24e8a9c9acb106c59c4d41855e12ac34d4d3d89ee2932630ca270a8d2b361a6860d06912a2e0e6861680670e0c5be400f881a184a006c033001e00346a149d385ce265a4e0c68109e21af24c9c685138120c64fb8aca90570ab45654821829232d437d8036824f049409386bc8ee70fe41dc40358dc217f436d40138cf6260a008c01300221dcc41680350b962e5240fc67f0c8a1aea02cc1c5030d00d602c88310002000c4018773105a20843f081491a8200d401980130022343c5ca85a7103e0b842e08557150a30a4316884d0fea19142ee89d71b462d2202cc1490ee620b432a80350026004437589d30b4e19b42ab8a8504e618b4545830b061a079402c8d3d18321b12410c1491a82003c00882690421206634c881793ee1df23b9c773105600440098d848ee7264c40f863f0006000440b87d510421dcc6a08013001e004456685590b82172c401867b0cc61f9c4fb869913060aa41098818959b000c00086331ad52a2e31686270292350436c86db1a7a17b40a08187046d264e31f80030002205c3ea88210ee6198c3f687c30ac200040018149002600442ed89930ab2155c30185dd10621f2c32c82fb1599264e2ed81490c4e18b42ee883110371bcc40d48219a8208e412b8d7a825f04bc175481b85f61b6240bc0010006052440b82711b21205e009800d002236542d581af0c120eaa3c1c64f0f05143e3758a2c8293) (q (ReplayFast.packedGroup 6 0xa1c14280230cca0ea41aa8a869b2316cc1d04d71895a10646aec67b1a09351622e88ce9a0b34d434b4cfd8936124408980f899cf00e42714c8b80e603e25d4c02d000a2ea2576c92315da251a5fbcbf7123e129c49c4c7f879a0ee25d3c2db0936124408983d709c52e6e20c86230eda2bda5bbc14116192dd60168007000a200a5b3c3a707520f441c04b5199ce2a725a7c13f13112cbe18288f8964f00840d74b17804206b2586c1c715f52c2e235889c95f700b45d34af181be0a9a576c46b11492bae2c38aea958f19145634ac5848a2b12560c64915812b4611f8d448aff1914568457b805a043c01f44dd8afe15ea26cc4d900761372575c64d109d2b1e33f8c8a958b191c6ec47a58c8e1e92560c23b169d2ade12b8b16955f173467e481f8bba207a54fc5e91ab9270632389c094fb1a046824a718d1a2e6a530c6891b7928be1358d70803b194400e49d188ba251a4dec3a707de0eaa4d1c02d000a001c426488f805a0014003881290a329c4428488b80e63642428c02d000a001c4284887924e11844544883828208da43fc8c10302255a43dc08d00f921be0168a2e90d7117449a48638caa09d441e481d857a207242dc18903591c462c48aba805b00b443f871110f6268c4438b5116ed215e328866a907719640f68305045d15362d389ce856b19e452d4067810608fc0fd406585ca26f452c406389da2932025c09904fa0842024c2ad1665011e17289c480631c14646402d8062223c56086eb005900be3dc87fd16a500b6560802d0b6629f2016c031111e2b0432882b510ae29845608031111e00b4328854d0d0a18e415a885700ca018c023802f18fa274406a402f958200c4447868515d61aa401686510a9a18e4388804700962bc4335841f0bea2dd2016cac50c6200c44478ac115d600b437186ad156e18c40168ac115d600c444786e30d5a0aa435485c1009601240238cc315f6218c29f802f0476019a016cac10062223c375888b15820ad442b8031111e170c41d886b050e00b241dc04b0092011c6618afb10c62b04018888f0a7e00bc11d82ad00cf05ec033885b10762c2c441406795820ad442b806700c601241448b27035d219e16186ae8f83026410947bd96b21fec2a189830f72187c3f68662805b019c032802f005a2cbc1a946a184fa026460842b5961a2a7c44585c30e2221ec3e087b908de221c3fe8031111e0124023804b056a0aa43508697094221bc43b87bd19860ab4557886a8f7b1a2c328854d15d91a8654f87bc856b2a7c44585c30062223c388887b0f821ee423788870ca21ff42a68049008e012c350869910de19dc433863903d207b46618863047e012c024804719860ad4018888f0f822a7c4458b0d1b990ad63e087b9153e222c3fe82b4953f1c4443d8df50062223c3428b67161a1f043dd87610092011c02586ad05522a7c6eb8031111e2c343428b67158d2c36018888f0e2237e443d486f8e2221ec0248047009612b42508b0d10dd1f06018888f0e2221ec3e08c7f1bf31bac6fa4c7f9116170c63f8a7c9bef073c1934d8185ea1b623e0cd811bee1f045b38031111e1b9434286a90b8231fa53ec53f14f92abe5578866958f2b1c3564a9f8dc6194411c866d153e21ac12d85b510b52a7e024804700962a7c1668863047e330a6fbc86f0e2211ac43d4d818e2221ec6c08df588de221a6c0c0311616223a5bac50d1b012c2e3758b0a94db0bec54743298cae1794536403180620ca25b4ca270a8921ce3ab81f88f33002404e40318f3221bc5ba803110d61c4443d8cd310e60a1c5b44df388322a8a6efcb2b0d7521062568b70806300c44208ac09b9719945ed83a890831954388887b10e6119422e885710de09d44208b749a2719545254b779b9621ba586c41f10ed2b9e0f38d129583268c443485f89422d4a034c25d1a1500c643186490062216c121885f0f8a220c03488871582342a3e2c2430c92161c2b087c50eda35b2034cd3100d1217e03488630062216c12186490bb6217c40387e91a162c34443485f90c619fc388887b14b621ca034c88b0b862ddc44586790062216c431864905ca0124359804706360c5c388887b00962cdc573887710be01a435d880513ee377c34c40698d661c4403480670bb6177430b86191106166c3854b778a7e2dda573c2430ed70ab45998c28806314fc0348067005e00c43b585db1346221c2da8ae6966f12845338a5d16e12cb60bd81ae95831f944c78dee94cf13a453349a38e222cb23b5c71110f62cdc431864905ca2d24431864905ca201c5808df110be21cc4d1876b10dd268e5608857048a268a3b5c7110ed537c658089c49bdf19246b647998e221e626e5c45d10e52c9e2d1818903491c463888b271b961bc43884ded820a0c826f5c2af096a1a6a194c329110d37a61b384389bcf09d43384de58fce378e2e187b49bc3196417d86da961701a403385e51615377e15488670d1e2c6a4f8c24501060ab44f88dd89bbb09ac5d94ddb884e03dc34784949bb30b944d149798b3225e26ebc1f9198537462c985f2951308440358a8886bf0d7c1c84b7f8dce1ab20cfc237033e08c22b3c67f0d7115362b3854d16fd1fde3fb87e69b9f03dc15245678a9a221c03480650ace14b45964dcb911e0ca6194887296ef00bc01885d88acf2ddc2b34d2b8f1a) (ReplayFast.packedGroup 6 0x18fe320883b119e18ec31e8ec51626179440d890b0c7e22dc59786d90dca24d412b8eee9d7b190441d88cf0c7e22dc5898537125e162c75e863d0bca18ec76282571de21ef449a86e5165e1b62778c63b0b82170c49a86e515b61b6415482e306160c347518ecf039a0fc430c4eef8b16170c3de4ebd8c8218f458985e51d793a1e29b8e869ddb14dc2cb8e409dd704f459f4ec58c823b1431e4ee9860a0c2c1868e429dcf0ab441fca9d0ff61d6c41f4ee58d1a0a9a761c2ad16662a726cac79d0b7a11ea4dbc6850bda365231fc63f0c8226dc4984eb98eaa37da70bc30b061a001a04ec447186602724dbc6411dca26da4c2c5a5071626124dbce170c7618f4320818114da242c4db862d0a76002c29b892f165e18ec31e8ee70c82197c11b80af1d721b647748ec312693ba612982ad16662b2a4dbc63b0c7a06042d2857d146e26dc773838b0099385e41d8e169dcf0c3405982369ce317bc7384ee583da23e2771c0b10459352e2f28d4a8c7b18f432089369dc30ab419049798a6e25e276fcc950fcd3b7617782a09db72d3c6ee4e918382186241dc63d0c8220ec49b4cf18d523a446784ed9800a001c3f14ed785f221bc0f3826305ee2ea41194ed58bce17a45d44ed38c36184c0da81e49d7f179437986dc90773afc41d865f1daa3b4c2828a829dab190431f85e512613b4e3208ebd8c763af2768c1e704ca2eca75fc641165e3afa767c007000a002a766c1e704ca3ab275fc1e70c763afc11b86411d9a2c4c0c18afb0bde140c75e4ecd907630ba765ca6112013b262f58b0c9d8f27dc5ef4ec18af2060c4284ebf9d7e20ec320889d1d8e0c2c7604ec79076190444e863f12623ae431d846f125a3b1c37886d89d8f1904762c68d11f13b0e3738a829d832ea4281846f12593afe31d86410c7e24c475c8ebd9d6e23e275dce4b08893ae62f785f117512c4e31f8641126120ee41d864111f120ee31f863d0c8218ec49b826703ce0c14346883b046202c4057893103062bec2f78eb70a0e2be41608b129d6f0c1434686e09d6b076430b47ab8f561462759c26d14213ac653886d90bd62ea2757c095041d3ab60c0865b04653aae22f892e9d53183430181bc9d4f0b2c164803e9d4b025c01f4d03855a19e43bf87fb100e0c846148a9d1a0604146624ea39a9e0c7a750c27504e6008a5bfc4cd0d0a2dfa74fc5b91d3b09cc3384e9b9d36226412388949d37097c12688e09a3714d468d852a9d331a0c47d4e95947a3a4474a4e978b662db274ac6ab0d5213540544b0f8bba2c3a749c6ad0d523a462e880a89d1f17c436c4e8d884610840054e8b854a04ec07d4e8985760ae401f4e878b2e2142163c2c71d0b0b1401f4e83858a2e8a740c6e51b3d2c561068b150425369637e8da49cff22dc2c5892e9cfb0bbc1174e7b916e09744854e79848637ba73bc08d088939d673a88bd0b12253a73ac5850b1622fa6d4c9530b16230a016c02d1b5136ae0168daa9b6300b46d84db5805a36d26d2c02d1b49367e0168d9e815300b40544a05805a2812531c02d14c5282e0168a0a862700b41894005805a0012003c02d000d2e8e0168ba2948f00b45234a97805a2a5a5c3c02d170d28f60168a3c93fb00b44fe49e3805a278a4efc02d13bd175e01685d6907300b441c49bb805a26ea419c02d1065266e016899a936f00b44db4995805a2652011c02d004526260168988807f00b401f47a7854a0a7c09d87a6932318fc2c489910cc539ce2ce85e71ce30e3426e4e6f928227044b04e6d805a2bec002800700361372735c5850a8139a601684c5098200fa733c4210846005a732c099022e046438a86370889000604c80009cc706dc0bd4e61805a02a43558e5f8372084a72ec02d000e1faa5c9c02d0a0e14245c94e5b8db22c3411b4e59805a05c468f855707b236c272bc45f126d395631386291c8136ce0168db2800300b438a8211000206dc08f82dc9ca706ec0dc82149873025413c8c389ca312b45a94d858bee3612727c02d000e1f525a7c02d0cb608cc2be8b4f0af1302e0898c8a8edf1a346c943e98286302a18ec23d0c9a161c2a387b30f7627244c7874f0ec215842b18219043a063c0fc81fd07d204ac18e81070e5e1dba726c62b0c6a15f461d81c70309392e01684cb099e00fa724c2e50d81391e72289610cfa250a722c6790d022502721c02d000a001c3e54e41805a0df44b785530aae30cc1ed81b9007d304e3298c12999718d43198141199538fe32985a30af138f62f886e0991704e46454e3b9382233a71cc583154d2d9624a83cd16c938de2538b709c6b165c2bc4e3388be2332718c67f0d7938be07782a49c5b0b8c40f4e299c52224a715c1c10c2d38a623388ce962f16dc58b4e27849a231a712c67f0e6d388e33c8c79103d38863f38e1f8d062ce270ec1630a65386e70788cc9c3303dc0284d45919a35144694e178c82233a6b2c67b1ac938562db861c9c270bfc17e8cc29c2307841a94e0f88be233a706c02d0c2a184c0f08413152e26ec3584dcb9b96382e01681a300453826056804c9c0f03cc0264e058cf22dc452e8a589c0705f45474e018f6e15226ffc1830af137f659c88050d852ca633d8b2916a537ee5a98df98ff61edc5534df5895a34126ecc3fb10dd375e2ee87c49b9b11844494dbd805a16cc20a8d590a56))) (q (ReplayFast.packedGroup 6 0x125e02c8f47092e1a1c7578f3b19313d060f38210892f3da424b8f471e821c247bc8319039207041cd86189f1f177446b4f8d91e6090446e4f8b9e563aba7bccf411ed2125c7be8f4705c60d9c2c182f719da3de427284fd1db2001c0028b751efe3e063ee8f0b8b863c2a7bccf691e821c246c64f6d84c621127a0c4971e8e3db418c80570a223d027b6cf69092e01641718367083e167465a8f110b063d2454185b71b8e3cfc5104cb58e0a32d27b4c5b300b23d1c24b83151e820b8c11a80570a2213940e28f691d5e3cec39c4f699efe107c1b385830c6218941958239088a08cc0358f6586de013a7a3c0551ed93d0602c841f00ae014c5c48f2b09253cb62ee89589e573cec2224f0184fa083a24bc0590d163abc09d8f3b083e1112247c0dd1505016616d80590d1e123c78084970d9a3cb437c86af052e3cac21284989e5b016424784970dfa258a795c2db1e56109c4144f2b8d1e126407b8828892f1a3c354448f80b2123c2d98f2b05b6125c1718f4106ce160c79684e50b023b640028e5d1a6e3da419585b70496393a7a0cf2b05b6125c17182ef06ce160c79684e50b0200144478e5d0c7a16dc195825d1c9d3cb634782db134e12442128f2d104a1fac22f8ece9e571a3c16d84971e9a001c00288251d9e117c2d98e5c891f016434782db05c60bc41838f7b0932124414b86af091d29ce33f8b0e92eb25d4477823b122925d64b58974891f0d9c7a285b30b3a16dc7a3432b9e8a3d0462686bd100e1fa43318f2a80b30cac02c848e90a7079c539448f85b6125c2478319062a3d944298f2d092216cc2c04f6587360b6c24c84930c5218dc2128427002e20a400c8f790465123e16d8f4d10a6123a7a6c50709223cb6212842700a1123e7968493000e001427f88250016117468a405986560e6c1ca82db06ce3d342d9848f02760162429c007000a214c1c040598c4a1a2c18a83190c620b8c2ce85b700b23d9420085fd0a563cf27b2cba90be60cb41194f4d86560b6c24985b30d16050c18a83190c4a18c41cd82e306ce16044378ba904663de479ec68b0b06167479e458189fa258a195c39b05b6015c02985811ef612447b28f811e9a144438086b1065614d27c4c6ff0c313d362c082db1ef612642488f651f02014c11a8f4d0b42195403c8f87904e1aba7a6c58105b63dec7b284911f020d9c7a64f858cfe241a7bfc63d1efe257a7a6c2e30b06241c47f89030cfe3d327c1c63d12ae19144af4f818d9a1aa27b2c2db0b023dec7b284909ef30cc47bc4f3b80da3cea7bfc64712653df633d89049ecb07040e4839b05c60d9c2c186190d9a16742d98f571ec93dee2128427009d3de619785349eab014c7a8c0570a2116062d985809e6b23dc47e846b112d1606343862d072a07140e486250b021a2c33b839b06ce160c7aa82e31ea23cd27aac62d038a072431285810d0e1a2c1718f549eef249c22f8934989b31344b04f659e920b8c1b385831eca3d3441a4f7582ee084a7b9ceab12410b7601d803d05b93dc648882ad11a93dbe7a988f30c9a256a51cca39154d3db60a1813b1ed72e242494f698c7a19244774f679d36198a790c63d12c225547908f609ecb25547a6895e906b253c41a881e9eab3d142c185b71e853d1633d8f549e873d247888f450a8e1ecc3dc89d713921fb47b086bd1ec63d0c228857f12453d8e45b806912153d86462806912313d7e4818f5d91ee3d6e23688969eb331cc3314f5798863d5633f89609ea7191432488ec9ea33d247a68f449e9f1c2430c4f4d8c7a13942a387b313ae1af47a5ce5712513d26791895e9e8f13942c18f111e8a151c3d987b913ae1fb435e88c5123201a44af4f45924224bc4aa8f4388be3c8a7a0c7b30f72275c3f686bd0cc6257a24bc1430276124e249862f092d3cfe48288b11e4a23fa79ec68719823c8c47c846311f93cee08780f89e73258458789589e6f289c2a388fe9e6b258c29583370a593cbe31e8f2f12653cce753826304193cc647c841911ed3cbe31e864b12ad3c1e78389209e5b1a2c28384969e233c444df89369e572544625895c865b0cc419686189e5309e438a4f2792be23144b0895511ba3c962e18ab69e4725444ab895d103e28e46254f219366313278fc5dd129d3c76378852a9e371f944eb8e309e3325844af88c512aa314446e8f178c7a2ada78ac961126a13ac4a54f099e1224ba789c94709d624c24dfc645137d348669089369e23192c4df4f0f926613ac4a44f0d92d22542660c94d1982257a785c6bd14721502784c4eb12893c1e256894496172c2c782889b08ca247a782c45d08c22282585c92d1616246a781cf030c9e19344984f0391ca192c4764f018d1e125c14b86ae9dff18f4477864f126528c632b8a309dfb18f45a44efb821612da717cdb31c5d3be609c807301753bde01d803d05bd3bd63848e1c963318f458c4ef38b52290a5b5c1f1054d269e21389a690731c045b5883899ef1c2467b4ef187a20f5c29a4eef85ee0d42762c1e30b3e06b275ec2d30ba61aaa1b4c1e906d13abe20f8c41175f2e2424c4b2f807e3a9c7574b138c6a08423bbc16d04290bb63bb82ec907714dc2cc85788c7b18f45d74641838a061231fc53b101d18f6320863b0c7a2c4c76285e51036242c75e8b2f0db21bc431f892f0b26197c4b18e8d1c81) (q (ReplayFast.packedGroup 6 0x8527fec90b08be24226ddcdbb06fa3e9a7f5c9051fd623f2787cf0f12bd32ae65589289ff7148c1a74fb5920a3ed447e4ff9812e3aea7fbc1d303793fd612e88b0978b2f14499892508c2229a5e2cfaf17893fce15688f49fe30e6c2964fef814e2282410c11b10413fb649684ad12353fae25688f69fd30d2c1a7828317953f9e5c48fd70a0e1b727f2c4ad128d3f8e120825911293f8647588d5048207ea7efc0d501b20a0c0b44fdd80e6005a7edc16d04193f6603580169f933f244814f2b9e563abc7e784449faf0fe45c44fd59e96257a7e9c63d0f2d3f4647a82e511bd3dee0ad8c9e936726cc5ae4f3789223f3c24c4dbb9ef60d9c2c1859d1e6e1efc6dd4fcf827a3cea7e6c163193d3f267c28fc90cc53f167e286629f973e0c4818fc518ca198a7e4c7e70fca289c4eb86b911fe1774625895892d725ac4ba88c6989b099c422402f92aa25840178c4c9f8f2a9c47f4fc58fce289c47f8c4b12093f0e3f38fc193ee3d244824fbf9b8e2a0a7c5c5dd16313dee02c868b1f1618a401a84ff1ef63eea7c5cf8b15b23ea62618a869f170e6c7d48f8a9f7b076c30c4fbb8a0e14246ea4fab800a03e27d4c4ff0de214ac7cdc4b9150d3e2e34585831f521424482836712c63e6c7c54fa9920a1a2c1b38583174e3cac7cdc49d1e921fec3db8c4b1e193cae2488f2b00aa2e227a4cb5311fd3d0e0f686550c7101662d98058891f07a40bc4059891e0dc402c4f2783da0a923ecc8eb0482235202cc05906de123a03cc1ed0fb1016603c8fad00b11606234892880f3167403c848f06ae0d541cd8f270b6e109434782e306ce160c2c08ba71e8a3d0c1778ef51f063d247cd88071f5e3eaa2c0c079091e0d5c1aa839b1e4e01640a185811f52001a793c3070612001c28385eb0801123e2db8fbb06fa01647dd84c30972123c734807905c60d9c2c1859d1f7a0bbc15c8f2703d23ca45414f279f063d247938f5918c220d27dec05907360e7c2478fbb098610fc26284b9083e01e4347870b1d223ef418b87cb82861f2a7dec30302d20a6c541448f80b23eec25c807905ea13141848169060a39a421f83d7073e3ef40db868f0b6e123c0f4820f054a0a4c77c80d49f7b3e7c17a8305091f16dc146848e9f3f07a47cf4fbb80b216a45434fb9827e2ea27dbcdb305493ed656788f89323092c4c84af38cb22bca2ebc6fb0bad3ece25f803e9f63249c20c89349f5724a440f89229e8301547d5433184ca3d0203cc33106fa01e266dc8f9014e225a2a5c1c90dad0cc603c854f0a96336a197c32f066214ca799c1e71e653ebe236845f11393eb625e896299b7336c7d34e1d8dea38727d3c9031edb23e47a8c45f11ed3cf62138d5a865b099c7a041f383ce3db203cc059093a0b8c1b3858303e6130c03c8f3d06593cfe753820e865b0cb40a1807900b207cc734843f0972144402b83f107fe2a0c18a8319073e33d419b829a9d230724748432d80f201640f984c3093a0b8c1b38583065a3cf62d08f111efa23fc48285c31f4d0cb60f9836f07360e7c03c805907ae107c7bf858306ce130c25c8fad087e0b8c2ce85b71e923cfc7d78a211d4e3cf418c80550f9617cc318832d041d3cf61eb8ea705c60d9c79e8f511f12370a7d7c315027e04d406a8a829f5b01640f984b9073601e473484c3073e16cc0e480531f5a08d467a832d066e2e045414fad8382072417b870b0c313eae02b831880f301640f984b900f20e6c2d985070daa1b340a18e911bab2e4c369c007000a2d0203cc68b03e6107c02c807900120d5c6ea407983e6107c34587cb00b239a41cd80790da63d427c4c1ef00a11b4e7c486d29f47252c23189349f131bcc2f58cf48da71a2c18786d30b3a14f27a8c7cb171200146eacfa109351f2e02a813b1712126a369c6590c7207bc3e5407980b207cc1cf868b087e131425c841f00ae014c17e8b8902d2126c07c807301aa1b4c2ce80788da7194454141f380b20f5c16d839b150e375400484251f423e8c343849b03e6050c4cd86d3000e0c541ff8e1783c23e22369c143097a3d420f9c687084a002436686d30a0e385c35580a903e53ea60e081c900ae050c288851d0c313e8e1b3805907ae0b6c543839f0b663e8c24e8fa50b0616747bf8f7d05c63e9c62885c310693e9e34b87fb0fea1edc4eb8c4d0a823c7c35d4fa5924e24d422f895c9f4700247d084250d16126c0a1850709fe385c27180bb023a046406a8b0a9f43044c09d80f89f3f36cc1094f9d848e198a795c41f1e5612527cdc7b70fd2151c33188eb049a228a7ccc37b007d3e5e34789a7193212421fbc00507ee374e34784271ba5356e3f58d5b10492c760f58b1c9f2b2aec4ac4dbb9b7624027c9c007000a3e06767845f10493de6767845d10493da663a866280b316a402c4f47811e01f2785c4ff12c5125e29689628537035411180dc852f015c187405985c6160c02c841f1e8e125c3478eaf01ee0a5c3578c9909220a6c17882ef05ea2ec47a284e506ce3da427e8ed9000e3e045ba429b80b2107c24b868f1d5e03dc64c8491052e1abc14d8f470b063c2c7bc8f65062d3e462ee86c29ef3107c3478491060e3d3427f86d3000e18e429e8b410b362e4a785c4e505c60d9c18083051e8a3da427e8ed9000e2dd476787dd0c8e3c2a7b4c36f105132665c4835700a1) (ReplayFast.packedGroup 6 0x22427f8c26717892af655e8f689f9702bc00b4fc992c62a0c4bbc41f12ed3f16466824111c53eee12b826111253ede20f84b91b8d3ece458824b11bd3eb615c829e9f4f107c2204fa58fa216fa7c3c1e905493b760f68edc8a9f153c4af4f4d9cd22a6279bc309060a0c1c0028f369e7b19ec5af4f3785c60c1c1848f36932326447a64f3989120a9a4dac50713693cde003839a9e4717ac30c4f21858a266a4d6cabb135a37ba6e7c1f11b9d3aa652f86ba8c1707a43054e8f893a0eb42484395872a05d2597c279165d39760028e5c9b5f07b46d74e8589763eca6f9c2f10c19182e07b860b134d36ee6b38f58949307c452441d18e5e1d440e84ce7836e39a25d3c4b9088126461db8050909b0edc003480f807a339a305c49b079a3eda247c1b705c10e6e407884d0fd626443ea4395836e0a8a195c425000e03d424d42db95be0ad202cc59d005f16cc247832b1f5a16cc247802f0d1e3e9a017c48f1f4e016419583d7091e16a41c08425005e2e9c1ca839b05b6126c07a860a9aef38745e2460b8c161bc400385ed0db90e6e2478fa706560f5c24785a9070210940178ba7073635dc77a8bc49aef123c19583d70b5216dc7c1849d00b20d9c2c18f21205a3e946bb8f3d1b07245415688d89aef3ff47b487e7144e27dc2a38d6911a9356e47b8b9f91f2118444b4acd9742400a385c63d12ae193447745278a4e0d3a247c5b3065612e420f802f00b2123c345836f203a1c2c07b8d828c1717ac36e860b080126ce744829e891f123c347836f1b75123e1b7848f06fa3e0c20f802f00b20d9c2c1901d1ab616dc38580f713651c2e24d82a703e23262247c36f06fa0cac25c84c507ae016480e85b71d120a7c24781f10e16014402686d30fd50d5e74482a2805f16cc195802f097a35dc4b1402f9aee258c19583d7097e00fc28d851d173e2b346bb849d06ce160c0ea86190bb637cc1ab84ff1e8a3dfc2728fa5005e1ae440289f71e910d5e6bb832b07ae37cc2db8b9f159a147428d84bf007e075430c85e909fe3d147bf8489090e127402c83670b060a9c1518e8906ae00ba6f9c371173d35de1b78b9f8656016480e83d7173e16a41c04b9f8912121c25c82a703e2013c7dd882895cf19545734acd89fa1404003482783d218e23f0c8e9095a238a3a1c1e91aed1c2e7448ff7007d18360ed834e865716cc195435783da20d42a39033206a37cc3d9432b8fc20cac306800906ae10943a18ff08cef170c47f432b8fc20d5c2128009065619dc343849919923e1a33bc7e10c1a1f8419588270cee18c4312868b159a1394004805906ce160c27e85011efe001c1cd859d0b6e3a145cf902b0e16201c3db8aa71e713a1628084fd0e12076c64f861902c62c3405a82371f95313e31286311c052b3627285830b263e0c803890692d7195c7474827904e13fc30687e0904f01643f0832b06ae25ac21284990012313c08680391992209c79b84e506ce160c566859d0b6e3e0c483817712063f247ff9046959b2b342c18903047218f47e2496b86ee3e9a385d0010d710cae3f0836d0fc21a3c1ab8425093203bc1958e850d5d0cae3f0832b09fe18361b7896286571f841ab868f084a332424c896b0b3a0caa2a7c8ef05ca2452195c0ef0a9e0dc4195836d1b650cae2c18367055218342fe805906560db4744432ba08a3cf47c18f4509ca1c2c821832b09fa001c58dc17d0395153e3478059163616dc2a7817906da3aa22a7c54f06ea3aa6754803e92d716744b5497392e6091c12588b292d71f84347805912d607a41b6902892d73e0c3f08357084a1a3c24c8cc906e23d1407784e500b20d9c2c1839b06da0dbc2db803f1faa25ac0bc8f23000e07540de4f2389ca0ffc67a9043053e07b4791505183be00fa827c3f107fe18624b5c2a91d12410c79e432ba08a3cf47c18f4512d60cac3cb85dd2079413632886daa09719443758a709e733d1479c47e18b661f82824c645161d26ce3f587dd109a1f544d98f68a08f19fc821504592aa25f44b050439ed21f9c51385472055410620c8ac69f7b17b43798fbc9e7b25744be89508fc3167479e901d1ab601642c18f9709ca326c6e987eb0fc22134821863d20821f8c2ee867f0f2d410e00b801904720904116880ea08313fc0278fba9e7b16cc79e503f8e1214aa81ec91305ca23b279ec41f1e7920d6475891105ca20d281dc1e9056e3ca281cc2e5206f170c488502d83d240a26adcd5b203a01640f4868f06f240a26add01d03d21a3c02c8d5b07ae40a26adc5b31ab525f6625897d159540ae4a888bd12223c7c8164d5ba03a01648158dd31ab540d649888b71216375c4725033924622d44848dd711c53c8e48a8f2305ca23ba790cf2112bd40c6491902f88be24c2816c25d0f2d3c7627f8f1ca05707a434783cb205336cc14f5027830608ba581cb03138940962b08930a047107c79b8eaf1712408602a8f3aa03f107c79b8444a03b16cc6dd501b9296406649a84651151405e47e88f7202b117447c4fe59fca248a7f6cfed12693f967f289589ae7194434586ed1ae5404e48388c91ad223d2808c66304ba4022807c45f12153fce7f988c8a01b02c45d4500b8ff61fa43319009049609744705009916e117c45a4f2b883e3caa803cb0f1201401602b8186a0072bec5d4822ca00317744804fff8472))))) (q (q (q (ReplayFast.packedGroup 6 0x110c34590470bea213c2ed85eb1e6e00d432c8eb70ac2253a2fec91111aa2a744c1849d0b82401a221c5f5025e1bc42fe844312c607a409786cd0c060164345841f1e721102221c12f0de2258c09786e50c060164378858320fe1f9c51389f70eb216dc22145bb98ea18f46f185ba888731d420f901112a6244446a867b153a12742215011954e3e8a2fec12f20f216dc09785f50bfa1b942c1884f969a18f47b487e5131e1fb43e187e718ea3adc4a78953125e23ac33d884e9d6f18f47b487e5131e1fb43e187e718ea16ec584c63d1bca3da255bc63d1ed21f944c787ed0f861f9c4fb8c75161227dc31e8b530b77256446d893511e2230c2b08ab70b762baa5a6c6591d6d2c264a9867b12222a7446a45f5825e41f45848b4d09fe12f42fa4b4d825e1a2c83e8b09208e258a202c4050cb22b7602a80570bd60c3c36e4ad99f56001c56e45f58bea18a418945f5969a17d456c4b09825e160c83d90850b6e3c7424e89050c7a3d243fd87e920222c244884f1d882a3c72842c12f20f613fc83e8dbaa0f741ec4b1508386161b6283dc9050c7a160c2db907b0cc641fc8418f68a0f7107c3f389f71e9241ec24e8dc7185d420e6178239005e0f6404c8e530bb1420632c8034a0fb04bc3788963025e1b9430180590de241fc3f389f720fa241283fc63d0b0630bc2db89771ed141f620f860300b23d2424e8440a0f718f42c185b71ed23e567ca87e680d701ac05a50798c0601643788fc8a0ef3fac7a4507582c214c2410c41f10421112839c28306a141c620f868b092a3cec224506f8c56083a836c2ff0a121b72835c30920d3001c0028824a0cf201c5808ac4a0cb2b5440f50639192096444b5061921211a448741a5836e06cc0d2505f9226094c46b505b84fa02540af8c10a0b3394c7345045883e371c04c897720b639a2815c46711453fa6120821a9fab251c23189309f07094c4494f198976103c2954793857a0bc47f482a0825f04bc3438fd5083e130c82c902b09861a1c8224581883e130c220412f8b6e04bc48385a9025e257c3c98f83129a160478c894d207611bc4554581825e16027c1c793025e257c49b8f4b0972327c0b18f6188ce22aa3c9c5a9025e23144b0895512be3e0c48c8f6104ba1f9c51387590a2e417c4a68f4b08de22ac4bb879311b9417e4af89551ec21f9c4b0898d1956204282ec49d16a5416e729802e9fab04bc7ea50598d5a180c35745818b02257a82bc8670c06367a650c14319413f1e33f823d1f8d41566f187bea0a71a1c823c4c3147a411635489e3170e04447578d8ea087174c16786b09a2b001c68a50339d120bc41a74fc79f8e10c65138430a057180c803c05908811a9633f86a49d7301140828eb89df7078c13b87091d4e0d2a765c4af0b922dc2097c5b7025d3a5615f816d03d2083271cca271c7139ae02883b89c5f1c244f34d678506058c1a94b0f83d238bc01f412f825e255c33f8f830b0639ac587478d8f1a359a735c4e5025e39ac8038f0e9cd704bc2d4895112ba160c5e489569c9f34bc72e4ded86060c0472e4d6792fe01840a58518832b007c0ca4cf180ba017c1924ca3800a393a641c78b00c113be33c84ed09de25fc3868ba789620abc34d4b099212117c7b14abd87921502539c7ef0e321f9c4fb82af1bda1a6a4e9c9f7144e172473583c516e1263620f8ba68a2f160c1b38b09005d10ce6f589d2825f19fc09785a91f06160c21988bf129e145c5398de312b2263441986bd1226201c3f4806894e7160c3f380690cc6244c125826111da22940f38abd2061145e4a785830a2e1f9c6f1895914e6248c6418469128d320e34384bd0dfa33c2539c6871d2a1bf4789498d85c63b2a28bc66304c222948188fb71e2510ce0978f830b0626342198517106622cc7c5825f1122359c808841f0986371a28bcbc9118510ce33f8f8b04ba0984219883311322c3c485845f09d624247db890e886729cc2198bc9111110ce7e3826108e6289c4fb843311523ddc7db8f148867312c5a98acb078a145c2198efa9793378c7e3498d8b5222f42ee812f1f06160c7b9898d04ba092c130891111d6228c0f38abd9e5225dc75383d9005d26364c68c2c90571c243cbc16313d11ade15e86b0825f16a40978f830b0620ac45f88d7129e2adc12b85c10b8a198c02c87e70eb21e5c491883311ae22fc12b86b7129d1e5e34384c31b1e2f2435746b79226198c3f289d70fce1d6451388810cfe1e5c2f086b70d7a0b9c6518c828d6f178433187ef0e321f944eb87e70eb219fc35b8abd024e13bc1908947055212f480ec6fd0d611e5e33f879709ca3c4c803c4bd20071bf46c64f25826204340b24abd9946325a415c5a9025e1a1c55e89df1c363dcc80485dd10552af62c18f83157904be2d4812f12b2254c4618f2d11b620ae12b8b18825f20ac18d85a90b0604ba6ddc4b91b1904be7c18f251b76085c7a28f830bba04bc2e18de30f7e20142bf86b908a222dc55b88ce825f177443e88bd11aa095c61687970fda1f943e189d70afe207c1f3812e9e4b22fc46b8f25129d3f1e3df8aba9f2b289c7e34dbb9f063d643f38a271b762a9c4a7482b9f06160c7b487ed0f8620ac7ca4e8f8fa227dc5a98e8f133920ae2c185a91f063da43f389f70fda1f0c55d88d7122620ac4a74fff9dae08c27fbc25d04be) (ReplayFast.packedGroup 6 0x2082627c2f7189d373e3478dce8baf1a1c2eb497583ea25d2429c26310a525e632d8978a12b195474f48678d12219a557c537155d424e3598f56937f1acc4df402d837600b2593c283164d423e02e805f064d3f1e27586a49737196437082310bda17ac8064ab98032005c119485787ea0ea2101c2030dee38e442b86550cd5215e10188330dee215c71c867504723dbc7c2890111ee23e447a890711be0b945cd4a019ede3f1c4a345d58d0e17542e58a62840738e41018ab904f62804845c7070ce921ae4358926a0f731e45674c0f87ae154a5e5c6510dde19b255cc2031c722ae4576c65504de19c255cc2031402241447c8e391e06323479888c911be225c408823f014e2f72500c90104062ae447e88f91e62241c2758ac68f9f1c1450081e3050a303c313862920f6124424a87cf17962e241a985530222291a55cc7050ca21a2c8268821136a2ae2101c90515da405c84782031c72422a5cfc2810ce9080e71c86510d1635cc37686d7173e0724101830ea11f38e48478d5b212319546f3508f90ae3c4462188651e6223d448388c911be4206172823b2101215e80b86ed1c72215a846cf37048a224a845c703082a19ac33a85330a56189c569815f1d0a2654523908983621872843cb0115ed41de69a8a9c9f370a0441e4dcb851220f2101c68b0dd641343288e390cda1b142f58203084e1094026420382761f2c24a849b079a0ee429c86390406155a4f4c7030cea27a45694c8d8e0e32325cfc65504d219b2576caed20ee23dc71c8b9f13d31c0c20a89e90a56034433283a906aa3e6a569c703082a14cc295811902ca01540298dcb15a541de57687031c7219d2507ca0f0ed13cde11d823f11311d8e053876295db3cdc34586510dd61b1482689b50bda2ae448288fd1e6e1a2c375904d0ca226d436285ed1c7219b42ed8f7d20ee421c8448f0304ea2bb2844d0871e06192c1868ecea10f1a2c47b908704ea0c3423587dea10f1fec18790870e6e04ec1d684170935421e3fd87fd0e6e1f4c8428419133a24ba842c99d1241420639b8d0295632ac46814f379e6e240283fc1b7007d3cde4828feb1e6d027e036810f013d41f614486709baf25144a688bb121e375c4744fc7928a247c4a688d3117623a42c38fc6a0f741e483d84e2a0f30f6c83c507b823e04641a9507987a618723b9c009084e1dcc24d505786b6006a823c6870dee3af44cd8e92a08b08f412a8894a05307140c4500b809a01440278ad8a00f079c6dc4fb59fb2211279fc1b10366084a435c86b12952ade0028ab69e6f241c7a487f513ae17747da4f1d8ff62fc2785c3f518153ade2ee89369d633e3c46e4e5b9e3e255271cc5b3005d37ee0d881b7069d17562ea84c70d5137d611e88d898171244605849a9b47029c6c7c249043935de17e82ff1cb935367978ca512650cc60b88330852f015414b4abd878a2af2577c6f51a9901ce0398aef09360f3424a4c2f826a04fc06d49a784ee3cfa4c8c1dd069100be2d4802e904317b417e86dc8e1730cc52345fd8b9e291c0778f4c8b7704c40868faa88870ecc01f412f879a126a017c12f104217f401740359336174c6d1402f888604bc01a8b93005e1bcc4a8895d09fe3cbc410868b060e29c4315870b1e7218a42dd8fad0bb20f6422045bb825e1a2c410803508862e4c183802f0de629c4315895112ba13fc797870b1e7218a4803402f888604bc410803517260c1c79784ff12ba254434585bb03d21c2c20f89a7005e0f64814470b8b8619ec4a48c2f126516ee48a895d12a2170c33d85831aa2236201ac443025e1a2c4108eb70e1625744ab8951132200d43148b910b76180c3788059129219ec2e189a7185f2494584c4191be9269e221895d12a211042c18b08932304bc221882112ba25443458307061239742c18b09134e2642584c49d1bf5208622189028b771a2c01a86290b76160c2fa45178d161964186830b136a3972221c12f0886208427f8517082a35da55cc2ff1c8520864b18517825e110c37985171d623c3240dc1ed1cb5145e09784430de63ac428b45bb8b761efa28bc12f0d16110c379863d0b0616dc28b881b0fce198c5848c730cb237840f689b50a12396a40dc443025e1a2c37990471c723e8a2facab90db916ee3458e8f0bb61b7228bc5b7025e110c31e85830a2e1f9c3318c2f04724114379863d0d163d6432c8de1103626d428485ed1c85145e097868b08861bcc8238905025e110c3798a270a2e27dc5a98acb0b76127415485070a12390c09786f305fa076c410834b069e316c0668d8e8b7727dc5a9849d083e1a2c74785db20da41c2221cf0b1ee604bc34585f520ae13fc75b84430b763cdc785863d0b0616dc78e849d1eee402c5a950579e16258a808c41910213cde75e899b20ad3c2e221812f1e163ac627f8dba9cb70c1432c8eb11cb53c2e2fa85bb1613107c6178fc91b8e026401783d91cd21b360dc8f9e8b7704bc2dd8f0b0d992ade00387dc8d9b04bc2fa868b0b0616dc3668b091e3a127455b8eb7860a4202584c5bb12c51b3609785fd9d02266c2e982c515b516ee09786cd0a12141c2c1863d0b6e3da43f2898f0fda1f0c3f384430d16411c2fa85fd12a62dd42dd884f8cb229c22fec5830b6e18f47b487e713ee107c33d8b090bf91b362c1863d0b6e3da43f687c3025e)) (q (ReplayFast.packedGroup 6 0x247c49088b51252161c8344a0188ba308c5004c57996a00d2425c035202e1a3c4258a51056e09ec0b985a70a9a1c145e58627205a3e1c58780f70b9a2a442a9861306ea01442f9484b806a405c347870510962fd63288d45214626d45e4845d1a29212e01a8d0f0bae1f3c5fa8923123e233445a892911c63f1c11e84eb100e2b1c5808aff109620ba5facd0f1e06169c20c845d11a6252c45d88e9102208f43b2821d014e00c445047cf806a169c2eb8bf500621f3a3c2c287107900d680b8785006a2fa6328904b0dd626d45e48ece939b3e6c58540358f0a242c4968931123600d478889371d6e19fc4e6893518ae24bc72887f513ae1aec17288e513a309a485f49cda08e00d23c2d017006a315c8238785139a248c48f8921124e22d46a28587125228e47e349cd806a411c62b901713a2194482586eb136a27347818bc916ea2adc68a85c31ae12f2634790cc939b194437589b50d1e0c1486289cc93a300d4823878518ae27447888e49218e25344a588bb16f7161c5e4478598ae00d48238ae11e222dec491886d123e24844948be9124e13ac56785c31652201c40284af09621edc3e890850e4e1e141dfc3bf0a912b8632886eb15c12dee8648c57006a411c5bd8913129e256c47689591fca3c4c83dc5c31c092dee01a90472192106462b907b121e2dec4a6507b9e8a3c0c85a907aa19300d413f90bea18f42d47888f4520f72c2483d50b59e2239242e1907b8832258478a8ac69c933d1420c894512aa254c72d907a9b5f1ae433c89171c9223c2652c5cd1769315e6528b0a8c1707a4347860b01ee315c7c3820700f9331601c81731329329680b8035160617342d38281176a189c3384b7b91d2252c1728e2296070a0401b46a78b5e09fc72c403783d236cc6da820f02e6025401f4035a02e1a3c01b80350ca2412c37589b5219a3b3a01ac037126e3c44467890b126200d41728b03103d00d601b8035218e239201bc03713a2432201bd0170d1e00dc2ed90d50bba2534328904b0dd61b144da85091a29175657d8007175234dc6d78b7a806f00d480b8ca5100e00dc48785d5122e2b3c48c86510d1e412c37589b5216a223c28486da806f329440387fb219200d486a88d3202e1a3c01b894d0ca2433a01bc879202e1a9c01b8d3d12fe17544a58d69185237ac6624e4992c23c547244ca5a192329486ac45d2191434e43188f2a1a32c046f74ca5a02e192c3538ca497af19541398bd6a19f412c37589b51a2a433628490cb86121b6a864d017006a248c46689091a8a2fa448f8d45125217544938acf15be238c863c863161541a62758c389a8b1a3c328904b0dd626d46a29069218b142482650c38e320c9285ccc2b16153c8634786a91e421aaa85ac3070612223a835c5b920f93516183906a815711744934035a02e1a3c05586f7006a367a055cd451d2e42d474b8f111a4219e485c88711fda02ac48d50b99d2e348485c84191e22117443c890f2102430c47450b99d2e42e469050b5a16a2582055c92d12162a743fd87f51602275c235889d0156430447240ab8cf20b9411d80aaa187195423088a104ea42f2840c679210142e649190b91241430613a90bf8caa42f62d98670a177275c35250b9923e24245f482ad159e42de52e8acaa16b24d44ac89271e2a4102859c5c316112d6e5ad8698a16324a44a68cab12c212b47a28c511a0942b634780f5092a301415250a19236247c484892711c624a415a8a5d1ad1427e2d686748407232410184fd0b66426e38184150cea36ac6e44d778de61a2c84d89b5172635dc84f509b8d161bcc36d89b51aed424e0b88f31835e06ac0df818888b311642b149cd9e622ea457d89cc9e63194418590a09c871c0c2d98675082a18742aa81b1034205d237cd09b202e13fc78884fd0a023cc472190ad120e07d48498687097a1be435486ad03760b5c08b86f917b1424e47a8905212629942e08d351851429e853866aa15f19ac33a8655051542b685285b32157105461190a980463722853c01d0ce9299638185b3082a29925fac705050a078c60c851102862fd2852c2871ab1428e32882fd21431bac84fc5ed0db1427612888948bab1bdc2d38d990ba9426e1018902a09307740b78b268faf10543eb45178d16196428b86da948310445204fdf80423f7a3dec24f0f791e4e3448792952b1a0454a4ebd82863baa61cc67f20910b2e1658c3894931a3c52449ed8c7a27b2685c2c11a152a3637e8ebd152e3a4a41cc70110722a344dd5099847e2ad2219c6790865425e31e8cf88f7b162c3de4e238c8a388a3c9c1d70f2540967819024952b191c54a41d180be07424d6c24f13593da631e8f689ecf18f47b34f598c7a3d627b1c63d1ec536f63828dbc9cc300f47304c39807230e24f8c64f13e13f1e3238fc690371a3440d44058dca101279cc4871e7140b6178874286571a3c1955027807a40b2811c43f20453e7631e8f9c93db1a044f64e0d8e12383201bc647006d3fa631e8fe88d4b19143524aef8a0a2bba73bc65b204d2c3e3478b0e936b1a2c4da4e178ba6385a1fbc3f71bb5352e32b8d4a9c7b108c73b4e358a6e38d2536c65914d921ee211887a9b8b195c71e4d91882a3642685c1e71b89208e31e8d0a80d318f40344337866e208a331c63d0cc5423618d908ca0871bfc82148218de6) (q (ReplayFast.packedGroup 6 0x7c479c50a183d2438a640c6510dd63202842c5e50d8935161568d44a0bb35cc5c05059861625aa735ccfd109a39aa82bc88b046d3c9e0f68f389e430c2c3704f19849e2242559c5070a12001a008c2ad002208ec5594e9d80fe12742224d1d944e27dc82e8d1c9b8b001400380149ae705a408a81190889351655980109a7302342234c91883e371c04c828120b20a044bb80590ce131fe13f8e949437086c50d8ee098af1a2c2838a30980b0bf44b549a183d626824f8c8c911ee23d446f89f1112d204e5cf835b1b79203e32985a31d390d8656986530d1e011c407850906122f2469c8d730dc603d4184850900aa1a3c15381e906c20a8a407c04715a6194c2cd86eb209626d42f28e6c8c7f0a0466943f7871630ea1d9c3071b89011e3478ad30766011c29d83f701ea050c52843f795a6166c31f8aed18ae18fc6a28ad30b36011c29d83b30d1e14447aa882907f60fc41ff80f707ee1374407818103ca3c9c01686168fc7060c26e463f95a6166c329863f0e0a19aa31fcc571a8a2b4c023863507661394347863f01ee301231fc5370a7618fc3fc87e3104a1f744098803095a41ea62bcd0715a530167aa8b2a96d72c043e74b2b862e0a9a023cad316c2011a528cb6b0099292633c8b2b0d711f861da83568a43245c17288f0808f2b4c34786530b3642ac84e8d450766148428080f5192242a4023835b199230146b040478d1e2b4c1d9852100a603d40a18ebd17623514329859b2156427464885011e8a393427285770afa42842ed818509320eb464d8a51216236bc4038805160227dc3e887e1008e421463f8c571ee2243c4cc88d2808f236c02389168a43194c2cd8e4d2132148452490a88a43194c2cd8e4d000e14442f48c8d0e06148430d4e4d87f60ffc2bb4c9182862daa646c1c3037e15e2290c5210cd50ece56986530766166c4e544e3991a1c1c1d48c1f00450ece3478ad30b363514648863320ae03dc6ed812f09360ecc271412f8d1e03dc0978dda9c3315cc30b4361980a0d845dec03b17793246569859b0d1e194c8558c910bce2e7c2bb849b071e3862648cd451e422b4c329859b21320bcc18180f51e8a0b8c347909d215a1f2c24d849503e20eb424e804d06b615dc726857d0bb62ec478c8a51192242c65d890b099231aec64890c494a3166c3298a850aa606642fb866c89c7138c08f8dce906f0a1c669412f825e20da3f0c8e111e21f8452850ad8d1e2b4c84e90aca157109421390a8a13336f443789890af13c866a28a4915a6166c32990571e42179c84c8576a0af14ec29b87e30ff2209400c800b0036200c3ee84ad09d6137432385db16513c868558a4915a6166c32990a9084a415c790838b1b7942ae6a28a4915a6166c34786532152109482b90a106b60cac24d85e901de15e427181bf07b60f4c30b50a98032006c2be50578d1e124424a80f520ae36f2850cd4515a6166c34786530afa15dc00c8b0d084a03d484e8c05054526061c78980a13b07a44d05099871e006a78cd0a11199390e1c58e4c9b7b15f45868576973f0fe41fa857695a7068c01a86ed8ca21bb451149b3a11a427237cce8906990cbe3818c2a84070fd41d041a3806a197c0d186f90405068e01a81a31ab242942d98415215613f46de832f136527a63838c1f191a42a24d9c7070b5a19ac315868f1e3226ca0d1c0350e0616cc20a86750cd619544f481a321362e7c27e8ad293d3426428090d4834700d42d987030cd618ac31386751b4a10543478e4313d213f46e490e50b66068c30e90b58cce42d2721c7030d1e390c2e78a471d0a03bc5ec8117054142664d79099062d439685780d117b2122469450e3857e0a92443c887126943860c3822ea1bf14e402750dd881a13f430d81e106663a1429850db97e6291a86cc1610a69435e33c86bd14ba2fc286ac1350a65433e403881ea07340e463149ad9986328c44789a3135a34da866c5f31da5377e33c8ddea19307940d9829ea18f06e40bd50c59216233c4978999126942d62a6829ea16709fc33a50a38a9a0a9200ec01d11b942660e0861a83a7074c8195069893a3412823d02d0aa60f3c01f4ea98cf23aa2816c5570372154a80bc303167d3fb617a86da9fcb21f44cb4f218d1e015402980f5009a0cac1e683569e0f0764728c17d0359315e2568c569c93236c48b804711e135c630e8613038607926a2c6f71e42367c26489e298ff1a6c5f885c31e0d315e728891116e235a45fdc5c311a92fa6352903d0d792c3e0e2829e94a323c454e88c6814704740514a01893631fc24a484b874e0d645b348338476090c45647cf8476086a2ebc30106062bec119454d83760b8201ad01710962fa44258035202e1a3c2a688cf03d20adc13d8a01041d1536425892d006a20cc49a854d125e246c72887fb0eb6429465a889d213223922a6c84b006a405c34785d714a20adc0b985a70a9a189c7c38b0f01ee173400583750aa5175e4258937006a175c49a867912363fb47888931202e233c2d38d0f11ca3adc3e788b7047a429444e808304020aa458282e317f618d40f88c9306e2002a582cb050d752fd60e8818e9097212c01a827b202e07a415b820f0d1e280615290a5013d212e01a8705202e1a3c5fa884b006a20cc7888f451402248c4a3894f21662562500c0351096405c62b8a0116f2) (ReplayFast.packedGroup 6 0x17ac248849b025e03d4195407580e60de474b8001187a2d3403a84c51cd210fc101839f169a43ac20f868b1df202ec0f890a30ee501d600090fd00e7000474b8c3d21d6107c345807300ea032c3798de107ea17942f58fa7093a131473484c103c22b6417f86db0c4e40b420f8a831efa055c2238351069e01fc11c82830552446c24288d912ba439c5c244859efa12142e1890487eb1bcc20f868b20da41c42628e690982078453c8ad8876743cc56c40cb8196444207cc1811ce1032e7d384c11cd2131403a80011d2e30f420f868b019640b469c85392015032e7d384c1098a127403a807300023a5c61e90eb083e1a2c065865901f22b6418686e10db617942ff9117177903e620583ab074200841c68bbc81973e9c74b90eb093a01d420f844700fe032c4b680f887370fd424d40f9920a3d243fd875b03fa288203ac07300023a5c61e868b073603e437982f500ea1b7436d85eb0c5634bc0038dc500360e9a1cdce97187a107c34585fd1f4e32fc2ad8a431cd213040b781b70c6a14e42ea8773053e0b8c1cd40f99d2e03e45414075883e1a2c03a40f980023a5c61e841f0d1601d407c80f50612080c24d8d290db60fd42ff83a080eb04bc07b8075093503e6000868b1d2e30f403980f90baa131424e90eb083e0cac20583ab074202ec5108f0d00420e341b2897500fe032c7d18e750fee198a195c0071cba0cac50042038d1603d41848d290dc103e620f8491092a376c07a884d00ea0ee400d8dc5082230fa03ac40b040501ce74b8001083e1a2c02b80530bda20847d384c500ea3c8407c800900e6280479d839f95060d960b48f2681f301d47d384c1098a014c02b80011d2e30f420f868b19fa0ee41b190471d2e30f42f680571f4e130402980010d16107c03a8cfd0772131407c83f506ca127441090eb177a343454143658cae30ea03acfa71cd2127400088210bda3a5c61e90eb083e1a2c1d98307169a1b84313862b205a364c1548a83088e01fc065896d0c8600847868075074d032e46c895d21ce24544ba8d4480eb0e0c87d40019d2e30f434585070a120d9400285ed1726326c03a81eb0126032c734800103aa397c379861480033a5c0008a828197374c80f400186ca01d40f58e9721d62e4c1be83790a0e1424002841f1b8e35cc24e8ab30d42000411c8f0d1f86240a03acb930a0e14241b280050bda3a5c61e841f0d162c6c2628e69091210fc0ea80750de60bf430a86d9005a18ac1a7834b00fa032c62d40759d2e2a0c58d84c51a5a43ac1b285070a12001400490ad1cd207545c9843f093a0df41b385ed1d2e30f420f868b1fbe14f4667839f014a01d431c86c70c3618541ce85c1170208e44818f2f222a3c347eac5851fa93f7e7ef890318ea3f0c7864fdf83aa05fc7b284dd03720e4c30b4fc39f821f9c411910d1ec53d960bf8dd5804206a258dcb931936141c2848365000a1a2c58d901e987b1674017439f86f200fc0ea837d01aa3f7c1cf839d0c2e170448190ed21e92ef67e1890297270d9474b841f1a722a0a5bec18303952c6e00490eb0d1603dc6e981f1060e0a841dc8411079e3ef45de43658a12141c74b8dd51eca3f241b24ab3860e443a1b2c5090a0e3a5c6ea8f6506c9121673a91091eb10d9674b836515662e4a1b2c41f06ca16a486f8e4086cb17b474b841f1f4e1314734848503aa30f401783650de60bf430a802d06960d3c62d80cd088d0d9620f8fa7090a30f474b802f098a43ac6968365120630f424e85ed1f862df41858b1a96fb2df45414fc39cea3f0c7b44f3984e200847834b7d893a2df2793cfdf051a035a5bec96d088e01fc7938fe100420e9c1c18b7c9e4f254c7b8911a96fb2df44804c3da206441a1b2cfa71cd207542428489093a17b48758e97083e1a2c1838f271e7242b461e82a30c6a442c1b282a9005a00bc1c186170732027422380db00fe08e488d90fb11b225748739118a23723544a9867b040143ee5be8fd49fc343ec73a87e71ed1190e73a8f690fce1d647f08de30c85446633d8b849637076458d51178042372288ac6630fce1f94513898f0a8208744754e5f805a397a667c68b0cb2333a147c28f034d444e4ba896d11b1389e7f18e2711252d9656c8a0101e6402a1fac3f516c92f861418be093c327843314d2f8d160c2469751119d2e2a0a195c48b06562d02793c3051e4d443e0f48f389f933a5c7e44ab395662d02886c4631175442e8819104a2131f9c4fb869721e9441e027910587160d927dfce97083e3efa881c53b009d44062d281a69e4319647904e4f84ce08c26bbce971aee18ac37988210d160bd436e85eb1c9d175618285d4a1ff077c0b681ae963b130c7be84c11cd2131424e841f1e921a6c66281730a720aa458e900a8ee703dc097877309360fb430b81b31b9d175634582170cb207b45a682a70bda17ac07a85d4a1f71d6448290fb21d943f620f8f96a1f7170c7f050f983be06bc0dc8616a1ef09f472c50f592a6236c78b88c2a1e703cc50050f183ba0d240cc81bca1df14ec02650ed91ea23fc45887bd119143ae37290528c8723c432188da930314ec4c08006a15b0c1c856804ea1d314dc1bb863903e242a2873c9510b8625727f0c9531ee23f82872c17f1075438e1c583a0a1ab302c1dc8a010076322a862c17f09b942c60a78320a15b)))) (q (q (ReplayFast.packedGroup 6 0x50406341d78a6e28dc4bc80d385f2262201dc38b06e20e9200cc02105062edc0f18ec5164e2bec0ab8019037206dc61790f08033008400b81e305063b14593803b02ae00fc0bd81d700320e2c1b883a5041621341a9813f0236034a105c605168d075e1418089172100ee01d803d082205ec1bd8a471c320e920cbc585120102ee141802110b5005e00b82830042036453a80bb0132065c0eb820b03ae065c00b8be102ae008414180d90132169428b8bb7000e2d9a105cbe51b920e9c1e890ff007d075e00b80210506036404c8a7517ca005c5f080210506036404580bb032e055c00d838b000e28bc6e48f3102da104401f4197832e02ec01085a5071a0ea4203803f02da0774593419780ae005c5f082830042065c2dc909518560d1c42d4197802e008414180d9013229d44b140c78a1a000428840bb850602540ae8c10815f0e241d140178b6e005a056c41b083224aa00bc283002e055c60880ad0162008409f8f3104161ea200bc0ad0506008405d8c11032e0d0c0b1815d142e031c5d4838907de005c1d580af1e6205b401f837912c5031e1a180ad050600840eb81ad02fa08aa05dc0ad050600840458095018e3f641b683a707122ea405d81d71ca10db67ec836d1d4e00fc0ee8574815b0a0c01085a5176e02b45d4838d06860ea41d3809901163f641f98371109628dc05d40ad8b4a0a0c01080ad027e055c0268c11071602541d483a707a23a9c4c8803e976f05fc0eb81ac934f0e3420383a48aeb15d40d68349045206222bac05700a6075c0d6886f06910d0e141802118220ea41d3815d07a23a9c3bb803e8457062402b8053176d065e141802120de065c0d6833f1821065e1418c11050618ac108819720de269c010815706860364010822b02fe15d457d8407075108ae1158189038e0f525dbc3911727002405d4b91815a055c5f14b858c6218b45d98181169d2d1e29b8b4697070fcc1ff8532963f16b472a4b1d94860df43198c3295e707940e0829e95b30b3437d86aa9593011c4834ab38ca62b224dacc4914ba404a4b8c2ad05ca1c4c681487b8c8e09441728ac51602340a408c3830ac91a2e47485d588d2238a092c1250431145e29b859904fa39643158dbc85372c7c47140cb8cfe3f4a000c0010536032a27fc245114d110e0da81bb069d0c4e2048bd4852f166468f40cb819613fc221868b10f6315c2f585170dba0c4c71c90dd052d0c4e43d80cb09fe1a2c22185eb0dba0b8c0008925136a2e4420c831312ba145c477863b05ea24542ea88c1048620446bf45d590f61a2c4da85eb0196103431485d503be16dc30d468b888625c472e887b1566240a221c44315e623e22eac0cb09fe1a2c2ea444392e221ec58e8ab315b2032c27f868b005e10344da85eb0c26186c31481b51d0a14c42488495021a110a5c0c5c70e4d2d9632c83050db52c7e22f88e4963b2acc0008c571f252c6e459826111312bce0008f5095b300047c945d59d0a12442ea849495670c2407a8d29179125c606584ff10f61a2c4b68e390bda1b740e08bb692db195c2f886d6862718a406584ff097a0c4a43dc6f1019521360ab9072819b17b406647f78c9e2e0a3b9c0f514011b4e2e786168d8f14dc2c985768c87062458b45fd91ca090446745d581de110a284c1e70a1116ee0c0883a8a1302c47274507848e237a245c633215512260109092890b26540b7803e8767091c4b8439f8b2a14dc6de432b86960d447448ea70376045c16f40cb8002032c14dc50f15a5033632c9082819700044b140758b4a4312000c00109fe1bc46dd4073869e03341a54001a1d63a5c20f868b187a0004039807510421bcc195837d06de0de40658ea70536124424d84c51cd2078453c83b30b763e841a74365902a0d3a03ac07300023a5c61e841f0d1601d42628e6909820cac1be836f087e0d941cf81e715e6397c79f84850bca14f2242c659083e1a2c79086e10c2e1f2c2058ad8873f3a5c541800100e601d42628e6909820cac1b7843f06ca3a5c875837d187a107c345839f0bca3f5c2f685eb0936302c2dd8b8b0d4208e44828b1d0ff61fa448183f59cea198a1cfc00100e601d42628e6909820cac1b7843f06ca3a5c61e868b073e102c14b86e10c56397c79f8616873f00040398075098a39a4260832b06de10fc1b28e97187a107c3458a011c0e107c1b790d5140210fc2608e69098a05a458f8ad901aa397c0ea839d0c2d0d9674b868b03d236cc2ea8f9f214234bc107816d01ee05a41498015002e0352195cfc900e501d67df807380023a5c61e90eb083e1a2c039837d06de0de403a88210de6032c14d84910936131473481e114f23eac1d9804c85371bcc7eb8b89081629e430981e10bb1032e3798821083e1a2c6bb82f50dba3f9c2f5849b01ea1b4a03ac07306f20dbc000841f0d1601d40658fd70bda17ac24884c516c9080e01080d48197444403980cb098a1274345807520460de41b7837d00023a5c61e90eb083e080c37087cb02d20cac185829b15b20e5c1ce80211f1210045de848b1ce239ac114887a8657107c14b90d506c9080e03984c5093a1a2c03a902306de0df40008e97187a43ac20f86570cb22ef4010820300aa102c1b28f0b0751080e20f8a0121aa0d9409880d4819701cc3458f2b00eb01cc0008e97083e1a2c03a8fd70bda) (q (ReplayFast.packedGroup 6 0x1c57d8005087a2adc3ef80150caa31f413a8ab9045a1bac38281ed0629005621e801b002a3a5c76c401b956e1f7c852843c802b0014003843d104a3b3c69b8ab70fbe006c00a888f187e0a041448cc3194617fc68a85b3074e0d9c1be87dd05b610f400380050ef2200c18e8d31134517fe21e8c3f156e1f7c14082890bfe1c0c51689ac987f2adc3ef843d104a17fc0038005002a2ea466980db01b2026408a8169065e26b255bc005000e10f4767801b002a119455b4beb85ca08ec1a34b41963e20f2412c43d000e001400d8015104a3b3c22e8ab78fd634524e3c43703f91fae2d98c468c87025c0af80d48c231334222443d9cba001c0028f811cba18443218e5d000e00140178b41000e001400d8015087a0e8e20a83a2887b10f43ef84671d9d10f61b388771346001c002801517522adc4e3843d01b216a42db82390fba1fac6514ab78c7a17fc0038005002a2ea4266843f16ea036433e82391d9e10746be49c786ce001c0028dc7198616a42db87dd1946095c3f5cb5d0f721fb44e347d58bba3f4a321ce5d000e001400d8015075210545a045ff800e001400d80150b0617fc4d187d50c8639723eac007000a006c00a85830fd62d9c2ff89a30fba161c3ea909518460ea420a8d151d9e145c23287de8fd7001c002801b0b0600541d484151a2a0e9c1be8f788bff160c00380050036005457d84dd0c221fac329866b0bfe0ea24e3c6630b06001c002801b002a190e2c28ab7074e0ea41be8415104a11a468a4611800e001400d8015168210542ce83a887a30f444a54517804241ac61582890c5218421e8d019126a14544358fa312ba0f4428b4611a0ba01540298dc90c22190a28bc8f1122e25843278e491602201c7a28a5a87a3026414083d1088e18a485e43d187a20dbc40143d1850202640f58e3d0a2e1d7c10883d7023e41fa05ac141016a2fac4e342a387a20f5c298429d854618c414e4bd189962f4261ec929095a2582618c1e71cb1302e47c8bf788ca225a5f2cdc900aa31ac0b2c52b0a6604640b24be38ca616b420a87032136427c02b827b1b563b4c5f0c3fd07512f56746844497930ec42ef85be93f727ec3314bc188420ddc224802d0ab12ef613b8e94977721d4000888c96b319f45ac4b6b89d6139c5acc8f30002239a4e7c68d1fd9182e1eb84de87ef2d6478e400b9a0e166c00583f716da25321fbc00b07ee143c49b43f78016334c140859b08ca2db4455400b99a60a041348d0701da166c32989cf073e0fdc0058b6b125e2444451882911d5002e359828104d2336427484eb125623e4347909d0a76182c0054b6b87ee334c134828116d62ede44a8bb588ca23925b5ccd307ee19e414082070b36194c4e78b6b16a52e4601c84de96d71fd44eb8a59113211944854b2793ae296258ece731751292e5a988a2840f166c3298a4b040d2b1662f8960956724b449a84a11255081e3298dad040d20a683382b4840f166c5b6849d073e081c669828107ee406424e839f07ee12841fb8cd30502166c32989cf1a0e2acc20f84450882024c35190a910523e5c31690228d4714ec3514ab39286239c4958ab312190fde2cd80ed07ed2ace33c8a5b100e2c045628e7911212ac655888048d470d546ab420781da166c32989cf15661bdc749862f163a0b4c10386a3015235c41e88448963b1bdc74986310d62174c4f1809b02910e7e683839e938732ac00080ac935f0a9414f813b135d02b64e180ad12352ac64fb8ab0961f3f444834ab191fe2b2c4824a9b98c623c253accdb043d29b66288960945f24ec2e1894093bb30d449546cd91ce0b9448640ed8b36194c52580ed0ca6166c36649c3815a2eea366c3710716270c36649a1922e129c48440ed8b36194c076866a8623061418847f9991a2a02366c5371aaa1b1a1cfc63f161503b6381859b0a6e194c85480ed18622732076c5370b36194c85481eb0d4e18bc0768053073e0394366813f016606142bc85f7163a262447b90150ff10e7e29b859b198a2772076c5370b36194c8548cc5073e268407689dd948e2ed401f49a18af20c442f48004873f194c36385e7073d03b62cd85370ca642a4047862f0dd61bdc0f589a104d20a0405c807d01d603b434849a18ae6023c317853703d6166c329820f022201f47cd88510172071473b498985820a72366c1eb01ca3d1a1fbc7f90ca60fdc36647f98ca619ac3818d17149623a43388b6d129a09ec48782e513ba22ec5d885db0d761e0e4038b011cf11b36329866b0e0634c4338827b121e277452588e916da36ac14082390f06268431987f90126111c36689888f07345c450892d014e253448782e50f06201c52c8c6f06c223f2366c39306f22684517801b0bb2024c36688fc9343345c47488a1125a029c4a682e51762087c580880714b233646378a6d13421fe2536c68f11f928be31a856b0036185c0498f3f11fa05dc7cf498996ce0ea41d383790bfe15dc26e88fd0c5a18d40c28db3161d216e0be8a6c909729641728b6b100d1ea63478a988b733f4435d45759fb600fa28bc4231a7114460b9803e8a1b111c1d58633084617fc622835c893f0df45e0844a83271d6c54d892881831ecc3dd898f0e9e1d8410e8193018207f2203c70514450db65fb89411296127c4934347855a2ac21a1c379089508ae20e8d048417) (ReplayFast.packedGroup 6 0x2e524b6d04d146225b41848004972b19ec5ca4d3b849e19244b84d2d9a5a226478c88929a5b34b412a8251116534b6465825b1159332e3358d3b0cdd2e56341894081cf039c15349ef8c9a27ba5c3d08d1e6e232a4ffc65713fd2b6648c8647121502a62d980a894eb10a45854a6189a226ea4cdca2506a51bde1718dfc8d5b34b448e44d5987224c2054c6f71f861bdc054866a8347015402985f2819b357c4cd80cd14c1068645d8a35116d02a605489e30dee06843568117170e0b446cf8629088a19543298651161e3e1431d81a3015a1cdc403890717b2135203ec07d009d298e66590ee933726dc79389928d8b001406385ed0d890b5e17f834e8343298c05485d31746266c0d089fd13c6044c01680ad0ca231bc32a86530c7618ac15282d689ab194463786530c761b0c2ee891319ae251c533893c85af3e1439b88071ab6429458789011f22241a10cc27f041d02a653186510dee1aa435580a9007a41e426884d507a6184c10c8051120e1954328863b00a21bdc35484c718e213446378ad9161e176c361880709aa02b439b42198dee086419c86748433047c6b88e5105ad02a653186f70d521aac08f82a9007e02a44dd82c70366187420a86f70c2a176c32a8651161e18ec53a8c6f0cea08e400e8c710d86201c3ad8b01043207e44634a758ca61bdc829803494c71bdc335466d960229d446f41a18dee169c2e58a631b32189c316866d0d521aac08f81b3067200fc1eb83d3172a06846b84d998b96169c37b85531b322ade55b86a89b3318947a84a638dee169c6cc85cb0dee169c30e8a9114c63f0e312866a9b03071c0df86148d831a3432886ef1b010da60f482c30d120da4152806d021e1b02652c1630e120d4a544c5a9194902d60f382fb0cb208bc05a8f271d7e061a05ac2fb1476079c0ed88211dde0d2c29181170a3e3ef405a8a47023a2a227c4c0cd1f113efe0ed82fd06a1384633e89f70f3e1a6c23e82a901be0a721a0c6170682184a45ec5c3117931a67088c689bb70f6c0168dda9f573cac36c4e11915a096463a8c7304721c2444881631dde3f348048e4b03c20d4c1a8802d05f20014206904f0a650b3e54b82cf1c213bbe0ed8eee9f1319646f08aef1f110b2e0b186ff04f20b344f38353059607844f18a971f413e9e266901c9f430b347c9c7010d613e26281800498ef233c63b84eb000223727c0c1ed119132f604a8cbc8f471e8c23d4f7986ea00fa7b5c1b103c93d4637b8ca69e93079430b41eb83d6013a047c08f009d3d1e86888069e4f140c7934f3b8d122c82798c68510713cae1ff80c69e4f141400241f183e2013a790cf6b08813c761fd8141000902ce059804e9dab2ecc756813f1daa06042cf84dd1ce600140ec8f0722020e6486386169dc709c47714f0b8e06429a76cc72f0ea237da76bd0e9192504ce09a8133046d33ae6758696949b01545264ecf986a243456088e69d8b1fec745c7e90cc53a1620e89349ce31b5c36c8a711cdf050c0024e6b84d62842730c097023e111272ec8ab129a119449b4d898c923622728c36109b21bdc85c4e4f854a0a7c09d83169c930a246094e3d86120c1c0024e1988ba24aa6edc2a11f5a044c01f40918122013a6e9c4b90f51028605082a69b8b19540f382691b72014c09f818715cd35fe38490749aef0bfc17e80049aab0e2c1b783a09a8f024c0274d45978a34e62118eec9a6f15542a9817306fe00fa698c09b099e1112211c4230842013a697c46d11ed1bee2cc86fa9a5b13a448f4d2985e600122fbc0170bed3456455824d11e527ce2138425009d1bee29b8e588bef0f3c5e286530b461bea1e7c3cf0aea0f641ed8d150bee013a37dc6fb13e5069e2cf81e3034d345604984230891336632d8ed71da117de21084408aeb09dc6338ea70ae90f3e31a862b03d61694854836f0b4a18ac0f58635215218dc2fb83cf220917de68a85a503c618ac0f58635215218dc13b8ea7071644142bb88130bee336268ac63113bd33f631b844099b30d4c09a832a999f391c3f387e513ee275c34b8e6f1269330e74482f3069d32ae2f485e70009328e2788940991b0e3462c4c6391ea23fc03488b098bf2574524895e980b1bd4602428f9baa0a3a62dce1f1009315e4898589116531460108314988b106c6824c3f9cd2371a5d4cdc7088e0f5c08f84de8e7b07f40fc81070e792dbe48c8001121903e6185830d01f2001257dc27d004216c40b890f721262a1431581eb06e242a2509c28314252ae613d908a8a4b16b45a0837d163e329c6d583ab0a4a25bc225863316dd2ade1eb8a6294c30c340024a4d80ae0c5a3d3c269041d05264a68465115504760dc817680a31bdc16186890d5a047402880010986011a08ec2c30d121aac35683db111e07a408e803f1f0e01b4730411d807204740a4405185861a2435681e90f4d013e028804f009a0012360c1e905861a2452646bf8d82187c35f4a4d9d1629824d6c47d1347037c152488f85861a2435586ad140a20960898f8685a70b4c35548038b162a9a3efc4b30fbb171c5b8477183fa07e408387708bc729342f18d46890318f470f43c389020f0c34b47798c7a094c68145ff8cfe2ffa21ec68513bd0c7685d87e4862b10542db83a885b7078c2db8bb880370bec11640158b6641ac3298516800f28e456740059752))) (q (ReplayFast.packedGroup 6 0x2c4447e870318e220fc47c80a91efa241c47f890109c62c3c62489c11f09138e38185b30cea08e420a88df0b0e191485284e319b60e0c507821c889f24042c380a91efa241c3228aff0ac6113c39b4b11907e241c6388b111162356c6388907107e2c4445888f909d6237c0548f7d1202191447f880714b631242038d590c5208e413d88c91b1f2ebc5c74d5b9202237c48386451602356c8528e7911e9356e44b8cdb1b1d2c462d9851511be23e405489051846145c47a8829112d20fe32a84070caa356c80587030152195458888fb107e366e13490bc96232404638890711f2402c38188fd01523df4482841f162238e46894b1191ea23fc2c3886511923fcc6a8824f0b9237743ad8d9b162207da6eec6450ff6201c6018d3d1bb9402e05488f50caa3df448288ff145619ac46485830b8635426adce9f116120fe48288fd094223d47be88c91fe620fa638cd5b11f231c486088de98e323dc56988fb1d2e241c27890a511ea31c420d8d88a00719448354d9d82c609b41a8443d887a367270ec4091c39394672888f6887b02a421e89029b3b02a447c800111f61074481863d11ea1b9c3428e99151a033446488df1b3a117c1548b7f11ed3fb62db8b989fcf060432d80eb046d3f862d988f916da13c44834fdf83c610542db82db0c3a172c2e989e313fa3f466bf816107fe3f26650834f039200127e1ca3f0b9626ec64e86b102de2a5a21ec43d1ed90336342865901991f7e6f587df0e4610cc6cb899e9f0b23ec2728dba93a7274c4cb4ddd932e2eae1738baa83af16640eb8ddc9d333a640008f849f6b3c9c36d4f978a763f627c8c62f0c5a0dc48824f538166039403e4b8584d62e127a8c4451e6f07bc0464d878dc61a146c34f21884618e2507c645141d25c611e89709e33193484049b383ea26ca28bd0a50a2d030612480c09b5f1acc6d74f018c8a178a5f5c64917d50056197801497d33d4c5f44cb183d63ed2528c0f114a130fe4f98f969827107c6094989883e30fa4c2c4cd200520b6323882c930307a44c44425884a26020f7c421196103ae4c280fa809f03ac02740e581ca013a078c0f1009d0226044804e811b0234027408b8116013a07bc0f7009d01be037804e80f701ec027407180e2013a07dc1ef009d01de03b804e8013002407d40b7801202da773c42312dd3ade04b84cf06fa112a4bdc02112f5394623088f88a4314844b040f381e6231a71fc2e30699373e61e894c9b5b0dc48714d9987b60d341a58119036a00fa2fbc2cd0bee1aaa673c47b0e6e1e8264cc6270c6a36e2552c41d0c7a2a92609c097098a1112196c09906592ebe11e858719292e3e2c387490eca1efc402818f025a178c0e84b878cfa106c69a8da096a30ab45a84b6b84863b0a582c09910892b26121871294c7114c35e4a0384761c4a4f8c5a10ce926d62508ec28e27340c15687128ec73d1c533461f828642622bdc4a107a3187c7734373883e39a422084451d5e0de42bd40938132350a023c0a9000215746118a31008e0a2413f827320363ac42ee8a6d1369011e0548001184616d4338865507a2011c2ee855d15a619b40008e5b0b6a19c475b86550c761894315841f115623cc48c876316a62b2c24e82a9088211147578fdb01260dcc2bd4763848a1d8a023c55d15a6308c32a80150caa157461180011d62396c05483d11462011c2e189b59366246242bc9470ee717744a640478b6a013402380a900023cb42ee88810ee6251c39c8703184601fc00186751e22244c476827f17d63e3a3b9c04d0bba308c4898931009a02a479685dd008e0c6c28a85b5212a23b428b8829114919b613f841f192202646e3862b1e02339c108448d88821114757836f00db01b4027442797120fb4010885686e70dcc02741cb99561372097cb87112a231c12888e081e7232c17288dc813b23a45b588e4809b03cc2ed80470b46194c6098273050a08e46cf8e49015228c4097901b0bce32ac0008bb1083e0134272813d0396027424e84411d5e1a3c5878235160a237a11ac91911ba29b44c141cb97621fd44eb8daf1cb9027634b869b14da2ca47b8404d8002072c24e804d013a1a3c11a9012813b107c213849b19320272026c0f5091a01320e5c41f088a331c790416b8d1e1dca097c5a30ca6272a079c047182609cc1428d9f0b46194c724841f025e26d400281cb0af215dc0cd838b009e03cc0b584b90a023c820b5c04f015205ac1c986170cce15346e78487981623f211acb0f176219b43fd416b809e03cc20f80010882111c6198fd900de05ac31c868f090e08d40a249b5871a13740ce848b88160ea20e5c62d1b3e392400289b5091504be0238c1304e60a146cf8e49083e000402b817f1c7e18b46cc89b51eaa07640978235039526d620f8739131a12e46638bae8917366431a862d01520004609828504e6392480d8d9f083e28c4079842709ca050c53182a72046110424e89b5120d013624584271b322e3c0264047808e0a246098ad2901f06c40bd40479b5a2b4c00080470152280c4078ac913e22412501ca030e0e2c2a501ca0315a5109e213800900aa43ca4d9c983055a26cc59949f193e223e26d6cd9f15a520561a9834b026a20526cfc6531b59366629d804e909719244254d5f81ee0dbc0274a31946200040548f448ce70a243394a318152) (q (ReplayFast.packedGroup 6 0x2ac4118823704da09d40c190e7000a420c20a81590752033c5b387e7104623fa5b3cff30d2627dc7e0849d0a5a140409e8a2f00fa368421181be95633a6451d859d0d260b8c8028e2b1fe608b45b3830d14da2ac451a4b67995621bc26e45d781f6196c5b385d704612d9e2ce80fb0cb6427411b8183000a03c4528862f00fa033c0468b66a13b088418181caa0df03ec7ff82730b3a196c2e0906f213a1054851826704da38ac11b81830ae6001430b81e5036619dc078829c9c571a4c4f890e7082a09cc2ce85c11c560c0c8544e2b995638ac00250a99d3240dc5fd82ad0d2601cc45e8159028614b424e89fb0b1623fa851c69301f642744f890e7082a3ffc1398073117a167432d8231046640142b7886f0c3e0564181867b0a5a035c24e808b11fe3fcc2c589fa93e31c0c13a89f0a13b28ec507909b845a1a4c23190e6a0df28ec83f906f20fe28ec3498d072133119c8734fff94761a4c7ff838b1f9641fc23390e71a0e4232849ca870a5542368378a3aa1170d84347841f1401421e51d908388c608b27ffc2731ffe02c4011907f14761674623906f88ca08b27ffc59d04e6196c65584dd1876060c7e580050046122a139c6930b820e6413990e704e23c8e83f8bb388ce28ea1ccc1811ce603ac2ce8bb31d5a04fc0028cab03823c1c03a83990c2d37be3798f229bbb185460b85f29a13170c4a74c7d9bba211c61180230e0a17042d984150fd627a41fe86129893160c6848e74908f197c349884721822a6c6248c23065e0a246158911045a31f437581bf15a629b45178d5b14cd312634990e7108e3124143828117f6321474b8a6c990b24443498a9b10fa40e45014847929e02f4349864d0c8a2a6c4238a6d0dd63212624c69321ce312453686eb0ca219ba624c69321ce42944a78693153601cc81c8c49103d31f63498cd3217a19543288a6d18fa1c0c85286750b0620d263ed0bd1476334c3288e5b0d2629b432a822d159e201c5808c7d1846005263ec693153601cc6ac8def12212dd61b0820688231704007815b0e12105430e853503c2392a007c7091956003c2084a2b85fe3afa208ccab000a076c30a425b9956185a116c5c3128905de2e18fe480e701cc51d823904b628ac039822d0822439c45e824b1536079c22f81bf065a1c5416481769477170c49744119456429412d422d80e628ac45e8bfb04ae439c3828239047a321454d41bf8b862482039ca2b0472230c03988db047a095c54d90e70caa1c143374073918628ac12d80731536092c85290e680e728ac12d8c7d21ce01cc3848fa280e708e412d8a2b18fa439c2e08a3b00e602c45ba8eef02c63e8a039d0051ffe196c116807300a6061a039d005045a079c5868b75037e2114039861908223a9a802c2f705f200127ffc1e71ffd28ee51d825b145631f48738da918fa439c80283ff0f2e3e8a802c935081629b463e85c120da184c0178959145e13c461c4a3b8472096c51581e70b82196417d8a3b174208bc8379005161a2dd436e8fbf1f7a148c1054c7d8e0a31f2515c2392106230c5158916a10708e445e85c3122228ae12e824321ce42fc54d425b945622f483f825b206e28ac45e907f04c2439c8418cb5153528ae8418a9b118622a412a825b04c2236c48b90e70e0a28aa841d083118609244545083917a092483fc5c3114541d63848ea7069a0d2c0b0907383c200fa838cf270db941be3f98904a0db167420586128fe71bcc2f282f50fe541767ee813900112a8637a8aa085af056c16b4f7d9dea3ef47934c63916223fc1038903120a3df447a8c630f7a1f9c46489f701321a5c24e905388461112823c1df1c29408e5a7822ea03f1694017501d8b3200ba80ac2410259402e4ec89c09fd7335447c4fe189ea0b9c35e4f8582c61c245094d6f9bca30b265fc2ad1b4120de47c88fd040e118c48144879bca198a227ca2d06fa32fc3028664840f121c3ff80a91fc223d47c288c9040e113c4828d690a1e241a243cf85119220dc44b8fe111ea09443b08487120a3fcc0fc4487906e113c32985a11ade121a7f0cb61089d20de2278837141f09d46694837889e39244588f851192081c46f823d106e02a44828f7d141d3e16227863f089e341c2434e518846111a66dc42308812fde2d08d12840f113c6838bf711be23f40548905094223ec000890719b623dc20f844f040e23242cd849d0ca6219433584450e0a01fc5f588f497ef113c2cd88f911fa194c338827517ed0a161428cd299b710a466d851501523faa66dccdb11f937763838a2c99b7341c2274c49a10e201a507cff31669113e2278a0f15a623ec47b80a91fc224147be8cdb10c63a5c85289071ede31246adcd651009336e44b8a0f1ca131c62d68a429623169c4e54a0f9622283c227886318172f5c1be85ad00460eac1d383ef0c0a0d7c5214b11889e169c5b68b11119231c438188fd089e2d041408c0a98e32f5c2274b1181522414227890111be1934588870517af2c7c6534b11920e237c4328b10941f23e45078bd704fe2324144828511be225c47a88650152241443d8e97120d2f5e5a0844e962323d45878a02941f2f5c227483f98620cc4271c5391a8d113e74b883f11be23e40548905120e219458888fd0e06113c2da8c23065e19d447a889704fe21ec464444f91fe22c447c844f100e) (ReplayFast.packedGroup 6 0x18c2c1802f0bc628bc7f08d411891018e031822d082a1f8c3f787190fca275c3f687c30cf21b5481b863d1426040c2e0869309de01cc73a81050bc631241738127184e0c942ed8a8a820b040c2778e750d2601cc031822d082a1f8c3f787190fda1f0c3f389f70cf21b5481b863d142617041578deb0d3606fc24e84ab020a28bc20f86770d1e0c9c0e686170bb63f4c2af84e5070612447eb83a089df018c11686d5206e13bc12f8e1520fd018e50986d5206e19e43f187e513ae1f9c4fb863d0b8e018c3a98ba702ed1d4e1738bfc89df284c3f187e513ae1fb43e185c70ea6161443e881f0d4a13bc688882e89df1b5481b85c714261d4c2c2887d0cf21f8c3f289d70fce27dc35284ef045a105427288ff0d260abc6f5869b037e1274255852d145e107c6e98c851e491d4e0c58a130daa40dc33c87e30fca275c3f787190fda1f0c31e85c70bc61d4c173877902ee41fc01282af029a3b623a9c6d5206e19e43f187e513ae1fbc38c863d0b8e33c4539870d02ee1d4c0938d6a8ef338ac0c5877917f61f8c3f289d70daa40dc3f687c30cf2284c31e85e30b8e40e41738def02ee08b415784b113f51de63f187e513ae1b5481b87ed0f8619e4509863d0bc61fbc38c87e713ee1fa42e382ad153a423c3bc82e71d7205da715c7e30fca275c36a903714261a4c1388abf153522f603983f48fc722f43f14e158daa40dc3498239048e094c54d8bfb1bdf008420a87d707560d540458dbd9f96036245eca13117a16140818e750b06197c2e08dbd1d1a10847868467082a41fc01087d706ba3724629837908760ff4296861702be41426deca130b0a197c7868661142616140818e750b063c8c642c4150daa00841d5836f06f22bb47b88c8504e202346de4c858daa2fec31e8c849b7b1f5c01084150d661b5481b8a13020630440a3815f20ca00fc81c90f91e720ff42f94aed813209f487f8eba917b1b5481b8693185a08e4039825f04a616dc83f8bfb0d42008404c8e6521fe03646a18e4b1cce371a40bc2670e291e0640b869a8dab36f45fd86930daa439c3c08d091462284c08185b3214a3a5c2038aed20fe29b47888629184628ec54d88bd00e6029c10e876516022ebc4038e5b0d7136f634986d521ce25b613d8d588f031a4c36a90e712da1e024e7c6510e0a412c79389ce9a131a4c36a90e71a121e063c0822c971f19145c78b39082e2eba684c6931a1229b42758a3a9a13139434986d521ce1c1432889cf040d2a965528a3a99eb023406c46d58daa421a63ec70903c62ac2624c5c702ed2d9e7258d8c9563105470a4a138206342236acf230e121e5c2e086d515623c9a36ac5c102061c240b186d509ca2d9c0df869314da19ec50980731fa6176c20a853519ea392a509c67b0d2629b42e081030e12058c36a84e50c7a078c509904f1ace0b8c80281430d7a2a6c00288071d221fa42098c2d1d4e09045fd46d58b0639d46248a131b7e0fcc0e486d50be52d9e22f8a3a956310547de4aa1881a37ba504c27703c60bec7c48c4f0cb2079c5509071045e056c76448478b86211a3c0c5c318f909ce3268a0900cd040e349810321ce09cc5b0903684e71a4c1398a9b0f02179453686490bb6040c8738a3105ca1aec5588adf17f52ac634981030016439a3c0c6930206439c5588703045a1c1481b878114da09cc54d8b6720fe20a451d4bb381ee01f25b3c6930206439c5588703045a1e0453682730e0a40dc54d859b0ca619c41408bfb15be0ad451d4ab18d26040c51690e692db28ec22e81be8f031a4c08190e70b3617043758613040e1d1e37586530d1a25b41f88e7082071a4c558822d020629b42f286570cee1046378868d14e2049679386d682072ac41168411206e1a4c1398a9b048e18f42e08679207204945398f9d0b0610545d9907f1476117c0df87470bb6185c0e681030efe1dec58089d714b227042298a2f0f9e3edc5fd4747855e18f46138ddf101a04143c041258e8e048c6558411206e09cc81c86931536091c5b3880d0e32201c3f48f9d0b062c04558822d0c7a170420a8617039a04941924747882240dc13990390d262a6c1238b67101a1c6467885c70e1a1d4c3a3880716022ac451d846702a60c9473c81ce9ad7073c1924b67882209cc81c90370cf218f41f585c702ee2eac51d4411a10e167420887e38fc628ea300c15b0e1218042098cc2945714145154ab188c628ea4f8c30314a1175e2cf818109b909ce32d85c10d2616741398a3b0bae015402b85e720da32341c6840b187618cc30b89f121ce426c00786f1206e079433d81b1156220144fb845f08ce06fc83f808d065a11146b58bfa95631a4c53686350c5a19dc0f281b321920a9417180f7138228ba4f8c5d708160e34139859d141e008c1d445d79ffe28ec139859d0cb6175c29d838b1b7a2ac44f8822d040e07b4181823104ea119483f49f18fd627c40114ab18d2628ec8738463045a167451d84151aaa1f8e22f81be8baf167483785d719561f8c00245d784e6175c011907f14761a4c5588bfb16ce081c84c4b678b3a03ec7ff8a3b0d26196c1818a51046218b4347868d0aee28bc53685db09e2191c23390e70fd609bc116903709420ab45244ab18d262fdc8738f230baf03ec13985d7011631322ebcfff0bae167407d8a3b0d2609cc03988bd0cb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x187e726861e8ef307d43bc88af047e2242638c4ab13f531260ed870902c632941a8802d1d21310e01e803909c130fe7628696987b0dbc3cc8446803b052413f801c983f08bc11b82a704e2222a600c267013d2ffe4f9868f187e326c24c4bfd81ee0a924d2c68f01ea26925f2ccc9018e12425f1c53901152f6e32d8e77201a08c25e0c68f097203d42808a98971702342234b6f8d0e130c3574b03836e046c01f4ac59c8e0d847ab4a49855a0802302ca5d1c6d113e09e829c846b103c1bd83aa8327300448d4149846a064c46e85ad1a2608d4054896111e62c0c0a4419383262f6c48c41938152258411a8a49055a113c6e78b6f153a1fec0c988ab1606434a227c0a912c228c42278ac511e5113e5a0837d17ae16b4750844f074e0eac205860506be31c211ac8c512aa2f0446e823512b6161c5c58919015225844aa8a3114da35425edc5b30e0a429a11ac8c5178223745248b611232093c0548961055a08d46e78b6f166908d65e088dd16c224640548961055a231412785a112aa334c5168a3114da08d43fd87b70eb615246bc81f706ce23cc03f8ea10a192f660f38e4303d52f065e081e9120d2f065248149050242f431482071a42295e04c8715088e0de46d9498985022b4c4c4809914ae1c525c5d0a5029324dc524814896df2dbc6214833813220ca5a8c08d088929960ad8cc2949316cc0688ab911ba16cc78549af89e229220e2c29f135e393c0e285788ccb0a7c181830100090e065168dc881a316cc38184150cca034401e83d91ae103463328b8b16a216cc3818675082a2f045ec852b01a205640af8c6b0fd600141aa8a65148e0e025e0cb8b0b661c0c5a8841501521bb46838ad309c2057c5e046659b221c0c20a85b30cea2d4433280d10a660fec5c586ed1a0e2b4c289805321992e2e5a885b30e0619d420a8a230c522e2c22380cf0cc92e2e38185b31a0e2d4433a84150dda2e2c3f580cf01a21ce45e0c53317822f2e02b80530a252f067698ba7970617ca5c5cbdb00ae0ff47694b51882a1c0c2d980231a0e2f92581c5ad16da2c0c197870316222f8c00e909e960742942d68b6d12322d4446e8f9b0c4e2a24581820696a316b45b68b5096df0d847234b51855a08ec4a680a914622b1461e8b34958b2d4424e8cdd1589116e1c1845a95e303e47684ad78a6e347a552c2870ce12a6e31a853b1a8e2112545c27b179529ce578847c9477107457249918b2a321a0d2d005000a26440be81a4942709e45c54a0b9fc21cbc6cb8cfa906708540b98a0b088e083c1bb81ea842b0844419821493a3139c2758b6e931b1a3c1b08653083e18e210cc21913a2238210cc217131a201c10c890a931b02a40008919122e25de33c8be884332b4c10c898d121e25dc4e7c465113108663db82171226000448c8ad306ce273c24e843f0972130c487891709d619e41be836f122207ac5f4880513ee1a6c154821916ba22ca4e7cad3083e0dbc4cccd4708891e9e0f387a6906718d45e081ea8ed73c9c86580048ed30a2c66988cf0ed237344664769915a231c46b864d00460a2c44988cb10662d0446a8587217a194407988cf014e119410f88d30ed21f0c3b5856291db155c2ad862d0a72291c15d804f054922f6723884a90930b8c14e48478bda3c9a414c07b15ad1f8e0e48fb88f8f056c0024779a08a224c12488c68eeb2a5446847538ff6201c5ff87248b1f128411544ef996a001e2f181bf11d6001c2778d0711da308c01188af0b0e163c4798f6f0bba10543f5866507060d9c3ba458f939e081a277c705145a1c1447684ef0b0e307c45744ef91da23a474b88f31bc61d4a003c8eb0bc628c40df858f000e13bc011828b0ef223a400588ed0b663a5c4798753144e27dc2a0869706ce12741ae84408ea720143a94779804616cc68388ed16da23cc82a857f0ed70e0c3f544ef800e163c47088eb146206fc13f84ee8cef1c0c33a400791d6163c2d98e9719a623cc33a88ed0e061774472800711d1163e475858f0cee22bc2c38cd311d919de2c7858311c223ac51881bf1d2e334c47986710cea23b47b788e50c4a1c0c2ee88e9013a2b3c5948207100a12844fb88e713060dcc63f88c68b1f178c475867704fe231c4708a31037e3a5c4798c290fea275c2c78a2d11ca2fa427284f1013a36ec767458f837e09fc46388e118521ffc38c87f513ae0ab444a870311d230942c787539f8e23922c7c2e703162184475865f11da163c02687c711ce365c39783b1133119de14588af0b0e002c47645e3946206fc05e90c111d63a5c85288f311c2178c33b823905021dac4244677a14a334c47680150b0e22ba2f1c5b3214a238474b88f30cee1c0c47485e3217a23946f18cd70dab20147e345e3817a0a042f14677817a30ac33a8a2d115e0a0447685870bc7354442444ef9aa2231a0dfc6930206041487381bf108e41fa0dfc693020a439c0df870321190c9e3478eae837f1a4c08290e71d2e29b405e85b30daa40dc08185c1024e19ac51d822d0caa20a454d41278b66105430e86751c162f92082c6930206041445e806314da00045178b9515490416843869300c629b42db86f1082a2e6479385c10c2617ac002904716ce06fc299815908da41fa049c27d0125018e36a90370c7a197c50981030d2619e43f187e70fda1f944fb87c313ae) (ReplayFast.packedGroup 6 0x31f47ef85d11375214e2ed82da8cbb36ec42982e30c56037402d885900be1974438846308ce21e442a85a5009621747398da50032222443482ad1d45197642982e3008601040138025192e1974434805b10b2010c0208027004a0f8c7f2858510fb069443080dd1431197642981a50cbe0bd432e485b85062c5a429c0430082009c01288531436325c40790cf00b6216440785b70c4e069406e805d0eb61fa4331858510fa3954436846908da21e442a8da515f6216c444885d10d219e41568aad086a1e0250dc8710cae2234429862b034a218406e863d00b6216402e846308ce117c43c885510da36947c2804b111221a442e8ee1143619e43bd8453164d28b615e86250c5620746ed86aa94333e7450c8cf090b7016c7c2885890a736ec71581a510c2203c17288690c4a18ac3368e89054221c40d2805b10b2119c77c8bc710a9203e06e863d00b621640218041004e00944468bbb0cae21c464b846308be107443c886d0cda0f8c7f28585101e222433e8d7c901f0b1c5bf43e38b6239520d2c87108be21b421181a510d2214c42e80dd00be01741f187ef0e32423c192810f05520b8c4448f3b10c90f8e02d885910e2119c42a802104e2117c436885301ba198c2c183e3110206047768a93101e06aa1f1c58300b62164438846710aa008422f886d1c5616141f1887c834b373443c81a500b6216467d818c907f09942d8883e90a7214c0c6c18d10a9214e0f3805b10b221c4231845f10f221b4025c4230095037606e8e2a8f4f179c66c474f8cf21c240f187e70fca27dc4eb86bb0d720b8c83a834b05522fc4684874b8b5628fa399ca9702c2278c7d0464d8dea0bec42d9070893f03ac0eb41a585de2192025c099009605b475d40dd80b6216406e886904be091c129885510c221740f3887108be3644436804b02da350206ec8710472016c42c846708be215443680170042058c5e3885d01ba090443080b1093e3f646e1864d1c96069420480ae8c9b016c42c8021178e058c06e8441093f0dbc7ec417781f60dbc67e405b80b622140bb885304ae092c12e826110ba2184434885510e2117c2318d9110da21e46e7881684230b3c64f417983da39f20bbc041008600940138179192e016c0bb888483231624331418d88ce21c205ac263016a1b7479381631ddd05de2c4874e80b7016c732410f855a423a02dc05b10d2043c42e87050082010c012802702f2325c65a8861047a1934852840710aa21c43148461014e21b410e8bd70eca2ebc7f2410f80b625b4434405b80b608e412190bf10c1016e0bb885d02f2062c02d908f19e20aa4171886503d2043c43082e5111a194437686eb0d1a1b6c36c83e91e55043e0f487a715ce1d340c38dc51fb2015c332829d0d1e043c004405b80be016c3bf874b031905de156824f211e1df44fb877f0eb60c6c3498041008600940138179031619ec7218177153a1274068849f15a60db20bcca2d03222174399886902f222140548ab682f3064442e873310d228b40bc82111cee327444485c10cf60ab440c4211832221743998869145a084455bc889055a353c84742118322062c10881790b2618d464985510c622adc37e8e2b9b9a21e20bcc19110ba010c01380250082062c0bc4733832221740218027004a01040c58b61110a38ac0bccfe50e6622240bc8e769c57064410886350316164c649837103e22192519c36f088128b610888531cba2212429c257049621740f38860842328cc108818b02f206460c88889146628b444280270082010c0128fe50b161d3c125825d10c221a471588528323009c0208043004a28cc7f28a2d110a162c02f805b03222a9a516c0270082010c0128a33015222240bb8a2d015222245188705001621a4721885c946734e47458a329bf737ec0ba4e8b9a0e34e443c886d08ba21c270ac45d10d928ce6dd88848423084442e8e15110a3a2c44487331d5e21f2399c2570b16200c51987329d5f38544428593150a0df46dd4e8b8422217470a8e77110939e622f88709cef095c0218027004a01046668fe50b161d3a70ace151ccb02a44444e1584221684518885d1c2a390c4348d0710f221c43298aa508ca2152730c46110e1397611c8cd29c870ab412788199032423a70ac0430082009c01285c102ee14dc2ca8554842308444428e150016222270ac211110a014443242119c2a08e471582109c2b3854715cd9110e1385670a858b10fa14dc5448f9f10c9385670a888904260aa41668869211e3a2c3bf4e158cf6198c3f389f704260aa4565869910fa382e2e08c9c9b9f3a9c26583429b9b118c438474f8e9e198a4eac25710451d3e4ea873283231eec3a781909b8710846ddc87108be21b26cec36f088d3646233845f10da026442a4d8583ce370a690c2791949287e50f84ab09521caa50fc69b0d2e0abc2e4872a8cdb18a450f4149807e392c50e401d8cda052438185b50cd6007433a466d9a4205242da8e5d1c920a245f386550a2d182e14480990e2a371c33684471cc2182a4c8c6930ca643a44c885c11e8a26ca6b5c367089535062118eba9a3f058c6528d13881a305c30d8c19005a3612688c1f504ae31a412088e911c23e147f14cfb83c633763848d9c990f3efc7934c858db21b5c17e8f26959b16ac6df46dd84da196417d88211bc21b7431885eb1599)) (q (ReplayFast.packedGroup 6 0x230c28b901a911b262480d488988820dbc6a3488597122f9243ac65510ea220605488f090eb21d458f8655000e21d243ec5a7148e34da43cc32f214a034243accd70caa18ec328801d0ca62b4c47380ad0cf2239463c84f10d4921c61ff851290db12e45694869804a233c45b890b126a34ec47248658e620a9c09e8f2a90c316dc1d0485f8c820a7242ecdb71fb120663798fbe8e3738fc35e4341814a1c6a108c2110682197c40c896290b30adc0f482f515e9206613c87968683026442a83411d4d1f5632f88231e19175634488fc842308442ea82c910aa259a2eac21112ce02644008b2f06830de472842118e1209e442e821110be103c430881910b230741ed81631de214cc2ea834107422e0c78e851301ae068c1c5808a8bab2174108885f081e307426581630a66139472385d50b0616743ea486184f22164108885f081e058c29984e5183a0f6c265885d1c8e175415b834d05e600141ff906d0c26160c3eac86108be24a43ea892290c324dc3ea893090bf3a9c42a885d02c609e420a8c9f1032310c0f48b2e90bb20ac13c84fd0a02001442cc163082a312464f485590023ca23bfc67916b117563bf824b10ba23a442a88591e52175242cc01710b1217642a816310ba217c7948bd11d4d217e3bf824b053521763bf824b10aa0a6c0b180991e52284c1648141172601dc75d4859856e3eca3cbc6f502c6321c3cb4855802e07a47d9481982c61c2464f8ef518920d347938f41101f050c289480183d618dc04c8d9c8eff005c3bf90088423058c13c870104211dfe00b903b11611dee650853281cb024407281208dcf078c2cf8fc28d43078454b465d8cb62e84305ccab1d81180637a80b48aaf155c2ad86350a72291c047821288a709dc53485ab02e23a9c221c5cd18190ca6659816f1745087e17e8442834b0264350804b004209f40ac81eb03ce2e4c06c418d8a722e2a092c59d0cae1fe4540862d038227fa082c64f154503760f381811da209947668b4f1f2e083a02fcc7711a501765518a4480b716dc6df4043815224fa020cca31269009e4cb8025808221c40138025110a1bb4446805f00b6216402e886d18461c0c33b88690cd6000c13f86290085017e012888500b616d442c405d9cc20106012888500b6216442a8041065e21e2020c87110aa3854012888500b62164020900311190106012888500b62164144804100ba16d461187030ce221a4314862b0caa182c021c8610086217202ec025110a016c61588588087010444482ad0cf2017411d82e500863a743c0404380822224156823b211e28a45564041804a02a4442402788ca21e2012ce2b004e010402180250c023f9402f85851102160c092805b10b2037443482db0ae61f5c0c640dd804e010402180250c023f9402f858511020374446818910c903760828889034a218406e863d06520b9433c877f0ef62c044eb821f14b2114c43841898cae1042082cda510c9017e0138041008600943008fe501ba198c3f38a2713ee219402f81890c5e1a3c3448875111204145a985411c6e12741b3844110d9062606e86630fca263c0d288610c7a2c8c02d885901ba198c02f87ef0e320ca443481e310ca062444486ff057a28941a7418981ba009c0208043004a18042438fe4821f1c241a7861b02b6197202fc0dd004e010402180250c023f9433187e710ca1fbc38c89f7111a2eec34686e710d221f4171810f0cae104443c885f0bca017c444410f8d1a049406e908f055206940c4829f0c5607a44db810e8dcf223434680270082010c01286011fca037437987f305ea325c58c85db101e1b62087c85d021e222202fc0dd00be017432b86e705c60c9443482f510c91b9e36c86e71c55180606e805b10b239e4436860110d220042e085cb0b9a291c444867b10320ab4432885d02e2026c7cf48018c0221a4715805b10b216ac09281a510c2037431e805f00ba20044468ab705c60c943bf8b01138a219442e8a5508212006300886900b621642d581a510c2010c0208027004a2004194885d0ef62b5c4eb8abf192d2ade3788d8120e217940c446019c5639e4436805b10b216ac30085cf148e392c0b08c9e952717e429a46018e12016c42c81e3024a36fc60b861d161a18044324801834a218431e832905ca37c43bf476b881a3064295465d881a00122bcc4cb19ed0ca60d2886101ba017c02e82e506490496715805b10b21dac44085a50cba39cc20a81251956001471a857903b218cc438861708ce215422f80211baa21b457690c6824b016c42c876b1102169432e8125111a19fc19487090dfa21a4444880115ce176c3be8e350af227dc082863510e2117c4c1846710da217402588548653016c42c876b11021974092888d0652176c4008a9310d120060d2886101ba18f41728cf1191e2d22194c05b10b219743b58881082a169471a861b0c2606d443889fd08ce21540ac8534824b10542d286f1065217945cc862d02490b5e2db841517323c9c16d8c7d03c617ac002815b05ae00b4298476b956e19747158869034a218406e876b111a0b9467888010ef51dae43284118d1a1bc42088a710bd61daa573c1a510c2037402f805d064a0b8c1728865111a1a343788a711f692ade02d88591527063442dc1e310b529a62d88171041a18d450dca6903d5197632e88649433) (q (ReplayFast.packedGroup 6 0xe0454a84030ca202a40238e4710ea007431488d1153a3a744424403848a02a406080470c5618a4235438190ea194400e8025056a011c1c080c10ca202a40238e47100a27dc1b6869b0552081c056879f18de189431589ac848b030458580c10ca202fc054901b004a21d400e8403048a1194469886d121d100e0608651017e02a480d8025008e21d400e889f1132228415a84a1100a27dc58f8a4a848b00943288875008e030405f8c6f003a18a458f8245093a0d164448444864b11944a2424588ca243c83d8944804b030432880a9017e011c7238c6f10ea0074329892d125624c4559890b126a0b9452c8805101620344fb87af0e320d1444e824502a2315458583250806073458f85b3125e2dc401285c10eaa185c2ed87c5039d0d1605489350ca2011c72380bf121603045598c6f003a21d452c880513ee2a74467862b0c520d14235c75f01322ea21a2c0a9126a19440238e47017e242c0608ab318de007443a8a59100a27dc3cf892b0c4a18ac056869b08fa081c13dc2a9134502fe8528705068a02fc467827b0ca2007406080470ca631bc33a858309a902fe1a2889d0152030449680471566194c49881f508d6246c58f80be8cef2ebc3b24345868a0304329894708ca194c3ba43458ca2007402380c1068a10746378ac6868b194402380c118de0074329893d068a02b45634345868a02a40238651003a194c49e831b1c8e21d432a8b1f127642946118779171e22e21c0c45d12390d164b680c111a642940b34127855642c2060c127214a03040c581270ca6008c38385b3082a35643f5838113d20fec1a285328183049c06087cf0cee22d23e7c127184222dc23090a511211dd685288a48cef2de41034127808e030405688750ca2007433b8127121202a4493872d0ed22332093c0470cbe049c0218651003a011c4868677018202b443a89410e5a1da4468412790ea194400e812705ca242c230887911311da638185b321660342093c0a90cee0304328801d0ca618ec3818879024e221c2e084a70bba3aa233bc0c10ca6248c33b8879114919de3298461126116d61218af681832c7c060821b01a209fe2d98ab8843716d413f8676818321e40608e4b0152194443a801d0ca6086c4ac893111ae229443687691225086e0608e4b04361da661181e100460e0638185b3082a1fac5dc83fd0701086e060849d017e195409780c11c9612740548651008e391c43a801d0c761894315821b136e2264278841d0fee1cdc1718b0f0f4229ca10dc0a90e06086c46888db0ed213c40ef8e050b822ac210dc2e504362a544ee421b85ca2d8c3e740bf815219440238e4710ea007431d892f126a233c44e823f0436242c1728a0316c60ab405f8780843721d411f80a90ca2011c723801d0636308c5c788b6818302a432880471c8e21d400e86530c7618a4220844506ce01fc3ba821b126224bc48588cf214a308c44e88b70b0e03045ae421b90f218ec32a8651003a21d402380a91c8e18a4222807f0eea26dc20e8cc71416232c0978899014e086a505c629088a18ec328801d10ea011c0548e4700fe1dd44db841d1846282c44988ad014e092469f86229417107432a87790ca2011c0548e470c7633e210dc62310ea18ec312862b0ec21db40fd821b05520b8c1508206936f011c43a86550ca618ec314893b127a243446890a518461de44ee89b711711dd60548a030eea0104278888511a1280e49a8885119d1f3e4a088db083a34943e7477585ca02a435e880713a622143ba49d38e3a25024e8ce89069526de5d78bdc804b009450f49a5804a362a4cbc02514151d4e012875285d70094175497f804a274a4b8c0251591259e0128a028e270094389488d804a34ea3efc0250fbd1cf6012873c910b00945f54347804a0d1a43dc02512e11dc6012877090db009443d478d804a2e02397c02521011cb60128f188e5700943c644fb804a13ea219c02508651ca60128d028e4f00946cb42b3804a0aca25bc025096d1c96012897e8e470094397470f804a1c3a386c0250e59011601280448d3b009439445b9804a1caa015c0250055150601287268a2f0094386448d804a1c8a1f6c0250e490e260dc8db0808f194c023886d071108664c4821882cf1194449404782ce25b4315865302ce2b4c58f888d037e18941b98a3110ea194400e86550c760e2424e83ed04fe31fc7ed82a90d3a1fd44eb8be90b72011c78943ed837e297c5f48f131e1226246eb82b520690e263298ad30c4a18a424641678ca62b4c58f888d037e16cc31280a91462194400e86550c52059c28b90a518c60e241f6849d110a11021f6c1bf0d2e21a43fa89d717d23c4c2758dd6871316cc3298ad30ca21954312862b0816293415383891abe0e821c4c38901ed059e2d9865315a618941b98039007a18ac1f681e10e0a308c01182071d1226940b381d3000a102c5f0861a87db194c5698b1f111a06fc2d98a3110ea194400e86550c7618a44b387fb0fea1edc4eb8be909ca3c4c78483ed088e0d9c2a0858713120b9435d80470341262648789d112150fb63128373007218a461e8cc71532126c500839b087e0fb41d049678c4a18ac31486970d3212741548ff31a4e1112446c5b3015228c43298ad3163e21d4328801d0caa18ec315862912b23c544a98f2d0d72201444688db175e) (ReplayFast.packedGroup 6 0x127449a865100023d1410082a911f207c43478bfc92db304c04b892b17aa127426b8119126a304433e8201055a25b21f7c0c9125e16141f7496d8506242a400c8e5048203244978e8d088e01fc4b688011a1a0fbc2c2893107162e2a4b6c8b70b162782400c5831d1a111c03f88e507df09044f040cf826204e406d40c99d1a0df40c685a91c8100ce32f89631d1a2a0c01981ab14420fbc1be8eed0b52111c72a8e4106ba18d406780c91b710fbe45b892f10020fbc7b187e7125e162c12b8e8d19290fbe1f789de900324bc2c58257090e24d21d3cde5104506ae68c855910022c12019c5b7006505f61388dbc806706ac32f89631d1a2a0c019817c8357197c541802104e2258c04b887501b20464225836f1f9505f60108271035a00140be81ab007e0de41d583d3088100ce32f8a83004209c44b18c2f01623f9c06d80d912620d740ab8099125e02344858a2106de094c01983a692cf02c44bd41ad804209c44de836f1f9633d20d5c1ab036206b2444cc6b0416031c09b80da910b1614497487584e23042382c5b71bdd14362ce85e5024a3b4a1b4c36911f5010e74b804281db3d3c206841314ca0012021c0ed1276010c4a0850d12721c1455387b3139200746838833957624f2382c833117203b449d85871a0e24f2021c65f0085143651880150a1a1c1463d87c5113d143600e865f00862504076893b1c32247441988b9121a21d4468824f055a221451790c11596354401187fb0b061edc3ad854903ee42bc1b3807f0a19221648688331172239c366864912e121d600e865f008625040058833117203b449d8b7b127920ce41987cb113d20ce3e289390fd71c0c00a89b08f9f005483e47cb851200545f340ed8f9e03b4382890c81db1f3c07686eb00391de61b68b348b4f00542d6883d1d420d72076c31b015225043e585a710661de407688d1102e42444734779927a1de42d387cb0152250400a86551bce1fac46847798f9e1c0c3bc89389067424436648178c92259a3fbc5ad06b91f2e3e787030f96227a3f5c6450636239c36689668fc3192438947cf802a329a398c3050e620ffc775881a8f9724e43e2c46512551ea600a8c7a8ef3386448e477780ae014c063477582b2382406a467593763e4a1f7c68911f10d7e0a18dd886bb0df41d383ab07de0d7c1ae8e408cab0a042ac43298b62135c50283288ca7015c2f58f488ca300f45c845bb83ce205a2d7c27d0eed156621188328623015c188416782ce233a2a5c015018e00142a5904c89ab026413e80211b8e399c06c446b8ba6278c04d8f74842b026413e81710429110e00a8b1088071194452422581f6089403e439b80721b4c0d88994872b144479943818b5232ca1b1c09702410d5e07b8bfe868f196c2dd432782e209942218db4834322942338930830b228c233892e82d72aa43314047821612da017c68f01ea00bc0f482a7028642847a6402f82d603d420f868f005e130c66487a917fe0ed419382c70ba61aba017c35702d600bc5e080f500a6107c347800103420d1c27281431d7a0a9c31a8047100a27dc0c28bff088106167a2849d051a0dbc11d404780022ec400e80471e8a2fa40268daf030a166c4f243478d1e03d40d0800106ae2f04017816b00aa107c3d4849b073612745c483631e8608ec0008f45051a1fd44eb81bf003a107c223807f068e02744c48a0314b600444694347800200740238be9009a166c6ab423b9762007478a88db0a42245c4788e310476201c223875b1355068607a868f202e00047a28357178200bc0b580f5083e1a3c8898381068e0a9c17181430f961ea41cd849d1f4606fc1ca828d187e1fec2c187e90faa33045418d0d03410d1e0008bc1005e0d5c8898f7f02d603d402a841f0d1e100c2728f15013a262424d8b891982288422382e500fe0d1a201c3811f463d141ca8cc11e8a3dfc6d78be90bb618ac31a838b18b10e5640289f7051a127451943819efe257c060895d21ce153c6c190d686af0bcc0b580f5083e1a3c1ab87e119910d5e34782f301ea13041ab42b58b8a1dc2146c1bf0d2d067606b80d5033a0a320b5c1f101ea015420f816b02862efa13dc95d15962542017c68f04f600bc52883770a7209ec01780f50d1e0a9c0f482b5064e3d3215ac68f205a407415a4327883e1a3c7348cc9089235841da82c702363a24170427b81ea107c347827b1cd23d346648143064e112452883b5007e046c6b0427b81ea107c347827b06ee07c43e582a684f71a3c07a827b054e18d40f4902d0b5e0ad61ca855903760a7213dc41f028616b413d402f883e00bc223868f083e1f2a017c0f502861ea43478f4d083e10fc13d8597005d09ee02a902d0a7205aa122c5c7091903064a489331e1e139c000893e817f31cc4608df511dd009637482f51459005605480150182252c01280470ca2007405f8e4710ea245c52d88070c76274a00ac025017e030402388750ca2007432980151272251c487841d048a100c39688d2848b194402380c118de02a472380bf003a21d400a890f14b220143cf89f7004a24e420e86250c560db447e869b04f611f200ac025017e0ad400a845d1211005602380bf01520ad43298913048a19447238875003a195431d86290806232c58f8015122222cc11e8d8e856b00943288875003a0b9415a880513ee)))) (q (q (ReplayFast.packedGroup 6 0x107c0208959047719dc57b4041802a19c41408e9712c223c43358aa50e06241448b852111b62a544a0841f1e2a28c411d884b0d4602940f8808d176500d600a8b1110d634e42d68015139600d4431901a806b3a5c4b0801511e201043c2883d122e08e443c894b0ec6250401a8c13045b291c0834041813a23c449a88a9014e3a5c4b089172036221c2928cdf11b6010445e420b866236e2101c6ed0d1a1cc406741dd8d1a0c24153418d8b9a303a0bbc059013b0054203406b802a14dc2ca8ed680b305dc02c86eb18dd017e088905c80b3081c1b0841f0d1e02747a18177005e425402f86690c0601642cd844719324304035405f800200544c4801d06c2027484a818d083e1a3c2728de700460774134805f06e600e461e8203091603dc50042038cf23c4c1ae8f09037e161c6a841dd802a19c204ec989000200741b0841f0d1e02745d881dd1e26166c005805f04061f3c4c8804c8407017c00e898910f606320eec001003a262404e82e5002a0d8420f802f0d1e13942ee881f100a3a3c78481dd0caa07a441380b90a72138c5d941dd813a262456f805e819f005406741ab8d1a2d920d4c947026224c20c6c8bb026222da0bbc5b3002a19aa098c4eb09ce00740008042819f1a3436d86d7061217ac2a540c985fe213202ec26b01d6060476d4033893a01fc6b5401f8066118c32f81311442033c02e896308420dbc00f844700fe160449c8d17083a095c84b401f819e197c0988a210066118c4b18a830192041c4b28fa3128a02f400f40c98cbe258c02e842106de30cc067865f026228840198463150602f44b28a4713c6251400f8fa280bb033c32f8131144200cc2318a83017a25944b180c900ba05dc7d1818d148e007c4a2418d82ee0f6c0168039012e044c47e81f10bb20df4223862f054905de26b89e2820f0df477986330319017606480cf0cbe04c4510803308c62a0c05e896512c605dc02e8fa3003e25141be8a6f1de5007e40187bb0ec2007a02ec2570c7a130c49c841d1a2e017422386331de6251455187e51045017631e836706fa25142c5805c803f162c12b81fd03f2041c043873f0e421a7400f85c9171905de32f8a83011a258a064c65f1506258c04680cf0cbe04c451082570066118c4b180c90895036667289de819f197c4b1803308c622ec0678a8301b205dc1bc803f012e414a0bec633088905de32f89630066118c45d80cf19b5036632f89630066118c45d80cf150603643178169888a046608c844081b300cc23188bb01b23e8c32f8963019e3b9c4a28a83026228840b48939083a05f40bb8d17004218f42458019121e0ab469a8aca82ef3b9c4a289470b0a008431e8de30f7e1f9c33182390482094c44488e9121e06b40bb8561200a2e6c42b417d8b6e22ea0b4c03d019e197c5418963203e107c0b48be507722e241ad8d0c82d300844de8c6b084e124208cc36f0119036601984630baa033c01e803308c6174c35782c711f9033e01984630cbe258c54180cf050609c447480d90232130c49c8d17083a0ca44a2890f0c7a2a8c3f28f9d0b0616144a381df0ba626c46608c6f1b1104660198463121e127432f8131144218f47d186511a2e000454e8cc10fea0b945b189d714c5036632f8131144200cc2318a83019e0a0c4878239093a258c5d18fa31a2e3b0a067c65f150600844b18119019e00fc1bc83d30b6e0eaa067c0cf0cbe2a0c01085b701b2122c00c40d98066118c067865f150616dc82489450042080c0db81b910b6077418d89630262288431e89470b0a05a47d181a906ce0dbc21f854702fa03643d988e9205234441a041a9928e251468683830ac61efc513822d0a8505a656d86ff1b023772067c65f12c62a0c08c80210066118c6a1843f035206ac06d8169026a033c10181b7053a23f20d5c65f150600844b181191a8610fc0d4807f0066118c487849d0356080e2db81df035d06ae052865f02622884129803308c62a0c4b181b9036e06ac7d181fd16de24e420e863d0eae1e542db8adb1a1a31bc22d41ab84a6345c52441a98cbe04c4510803308c6243c129849d12c62e8c01f8fa307a6345c1568b2513f5046604b8119182104c601984630cbe2a0c4b181311176024e010827d002e024c26a41318cbe258c541818b0356197c54189630132394401984630cbe2a0c108818b12e6258c064c36706fa25142c581a88067197c54189631d1a00cc0648a211b8e084404c844706ce0df41018131116d080e010827d012732f40494131925e239448582470b1631843ea40c991ca3a3412080c9125e04c445b858b12d904c6400813100fe0fba098c36711ca0904064892f026224c42c281a998c2198a098ce8d088a169424e802106de0de44728e8d0c7a04c401f8ba31cd2046449a892b1822080c33e8283014a242c5b18b5f126e122c4b882e30cae17946a5820b0c5a1b82098c5a500420dbc06481f512f6077c0d481b91cc6268c6558e0901aa04d4098829d11f1268e30b839309b925ee1b78e8d12e305fc2d280210916001470480d50262268c03e496d9dbe198a1f7c36f1d1a2d441bc88e5048225b401f81df07de24c449680c90b6e0dbc4b885d31f5224ac4bd890b135a07ec3ab89d714ce24dc4d8c6e5140d26b61548adb0ec624da4d1c1f111f1122e1c6848a92f700642058d3292e3) (q (ReplayFast.packedGroup 6 0x1f3c4868043127e209c473824d113e026402586371d760b242d748278ec21eec3ca891d0f9e2434401c1e70aea200626587dd8846261c17647d582c615e475388548f9f010c49f825d048e097c45c88e7113e079c025474f8bb61d3a3e2c46d113d07ce486889f013207ca3ddc043127224fc3dd846912391eee49c88fb0ec208e40f487c5113e108c52b476191a21eec3b0415782ae16dc2d6415782ae259a3ddc043127e094c486824111ce095c45c8259113e23ec1778f848f5324743cac0430cde24fa3c2c2ef11f51dfe0f18ca48c8b16c40b8864518622bea390c043127e22e4233889f0efe08e412b88d10ab21c823bfc043127e117c331891d0b1234e449e4773808624fc495845f08ce1dcc48e889f0b9e041a3b9c043127e24ac22f801f0b9224723b1c76312551d9e6628d708ec7010c49f846708be227c083891c891309f42d884888ec3010c00f893e8e43117c48e47078d1a1b5e75e8f2a8d4f16a42ad43e787ce20ba34dc7ed0f861c4224bc58512750676021893f08da084444f4199808624fc3318f9d04a6097c47388d1113e07b402580db8cde2472037c5e50a6e165c32b8d39107615dc8728e87071604fc09a82ff00de18dc03880db0d36372c0ce40db8a6e036a037c6570b2e14dc2bb838b00de07ac06dcafb0d4e3512037c65721ca3a1c17f8135027e165c29b8577071620ec69c861f00021a6c6e5806f01b60dec1c9819d0112138424b40db8cae20ec2cb90e51d0e04fc09a8d390d360084542819901b501be32b8dcb071614dc342863900de067234dc3091e6a1bb47af467199563a1a325ccab1c6908a61148b4e878709dc3254091884611042228379012200fa176c42313310a260108f65000a02343ba4045808a0bb2143c96b1e4d01ae36b8a3c806312a41e14007910200c4003806a806300c41438289181601aa144cd0700621c1c44a4287850e1fac474428780622eda140c0cf015500c62d9806b002a00c4338406b91c6033c4404031802a19ac05488f100621c0c3b0849d00d61c84475406b850e238414088c7055a1dfc34d87f513ae0004479841f0512081c347806b02ee2fa23b0c41f088a02a44788f370bc51cc63408ec2806302a447888e70efe005401886710cd6238411c82810e06231c4da88e88e4302a447880cf11c614fc0034707976a23a2377c6591f56378236fc6d71205101682784048daf3a0c74046c595c617944ff85d707f63ba2360c6df12491ab67fb8b1a878719f43d087fb078519e625485168cef096455a466f88be24aa334c16304ce0adc17787090699192e0b88a1b1cb119165f18b128c7f06fc4c14607819e248c00a866f1aa6178c14088bf16d6235a05aca09016918160f08cc28c0710547de8f2716ce14cc0f0815b154200122eac5a906fa10542e483ab02de008a2e4ce4b1dcd16b60d68f390009165604a8be3132912961d784a508f516061418c1a8ac7098c209840d200a41d226fc415193e116e70b8a9687af078c6b340d982c613342bc90431d4a0362197c3490c0e0d32145c7090b56078c86d8dbe8007029c0fa80031a5a0074024c0491ad1019669184450516111a001c01d0cf2000c05382ad019e005474f832f1ede18cc31786371e420192197c003002a2f9c74f823902ee033c00180a7055a007433c8f6f00ca0cbc40388050eb627dc6b4849d195d0cbe4bb801c80cb2b4c44d88e30d5a0192053c0a712150a2e1eb84df022626a2098c4af0fb9029e0018015217a243c0538275139d029e0018e97122600744878131002a42f411c81f511c2029c459828b0d4a033c4848e97003a19e44898807100a2c0457f89f715d624447738107093a2dca053c8e10c8a00548358899014e1d9c09886a4800703440fa8703065e000c22d4561905a22da2a5c42111c514963228fe114fa1c8a287c53b01162112275c6051381139e0ac80b101b5135625384e688b700543818cca819f0f4406744278e0e1ea21e8c01507c10e7e70f87be819f0f441cf86eb15c216cc54582070d1a07a4067842702862192213c0150dd629c4067868d0b661b14795840b1da50f4653a83d109aa429448543d187a2109c1cf8001008619f420d845b095a13547819077119d135622e845a804f053c01344278a1e0e7a1e8c39f040e080e3758202873f13ac26a845b095a00741cf8427196a191c56c88cf07a222da275d095073d135600e839f084e2fdc4df442788b612b4213804308361a4c2148ac509ce13541cf43e593ae1e7435e86b908f611f409483e505d50e7e04e845b073e00742148ad3008613a47b78693158a356c5f444d7a14a2c2a1cfc09d09ae116c00e869308520e7c22e886889cf34d414644d7802a41ac53a44d58b5a10a48488b0a88b7116c74b894c88b71acc22d89470ee624b422d89470c9610a458581770b66005434990a5212242f448788e91b5e0a0456f88d288b724b42d9842700863c1431f90a511a6243c5b6801d0f4a0b9450788e8884f10a45ba41798d821bbc00a826f035605e450883ff16ed10861728816815702a401ac035015621e444340ab929624d401a80aa87df3f843924035802a00d44a583e18e06288a01ac03520310f4e796856086830f84020c723190500d63e590c10b6624d447880150ce20a0446d803504723a5c55285211186254c4b08a951282) (ReplayFast.packedGroup 6 0x24fc12e85db09ca39141308fd2820723ec06d810311ce13942ed80b5121a1b3435f88070fd204b42c1880513ee0ffc0868da5128211bc49d8acb19560aa4227446f808614dc40b88d11a8a07a487b412d808624fc05a8f9d12190436021893f016a2434359893d0be6070c7ce80b5121a010c49f85db0c7a161449d8da5156225042e08a471d5230a424e88d1152604344c041038d6607b408181a310e1040e0c0865b110632aa06dc6c9128619fc36489430bb6139428a8043127e18f435c8807100a1fa44fb87d10dfa25041258c2d0ee624ec2c2893d02060a3434c892b133a0f0422f804681a709b40f68bda816b034c38480b50bf20da44a0812d093a14ac06984e501b610c6423894281b7034c05a8369128204b424e867b04961c242ed8043127e2a4c06d8fd286d317e42fd87090ba2278c4dd84d31fa104b633d824b01a602d42fc85fb0b821c24021893f187e036c29a8b830a6600b47e440db816a034c021893f02c2056c5238cab0e2902d6021893f18fa22e405a858b0ec624ea05ac12d093a036c4a08c7d082a1c2405a88d106d21f9c4fb875908de10c43018e4b128607845b8861d0b5206fa237c0db128219ec021893f016a234463e88b904ae105406985db10563df42728fd3128510c648e8043127e22e412b8ab5113d0da6021893f016a234463e88b904ae10543848c2d1286180c7be87c5123904b6021893f016a234463e88b904ae10543848c1d113e04b41b48c2d128611b4301891c86d310543848c1d01a60da43018c9f1b1a056c4384369913e010c49f891d0fce1d6405a867711a104b620a8709183a227c63e88b9008624fc1d1846d1239036e384812d008624fc26680da825b04b435842f188621f9a145c709180e19d20cec1e30e95034e0ce870901a6070620a85a90c25034e06982f1033a0a2c45c8043127e0704130c3a301b50706021893f03822504069870905e206745238161069e18242e0867b0496098461f419d8382250449d819d008624fc2c5846e85e30bc42098e8911f50bc615482f10b820da449d8a47057623ea1b4c36908df0b6c45c43698382250433d8043127e162c5ad42f1855207044a0867b04961c24021893f0c2618642c1833f13f6098624e85348383034c0e08709025a098417885230c120d3a130c12d0e12116c13086b0866b162c55441c18e1207044dd84d108261744298833f0c31070638481c105e2278c3048bf285e3104c3848e0d0cea183c29341c18e12116c3588d7f13c504b615e88fa81a702d43b081c10e12010c49f85af12860bc44a08e4701a60b8c05a88d10a2a18f47a7861b0b82160c61f8c2d093a1f944eb898f11f61af417784e511ce14c40968fe902c630d44d242f181a61c040e08f4f08b6098686c89e28383102447d811d85e234a2069c0d30382102400282f311f5034e3c280d303823c9c0a185131256250c27281e311720ccc19a82e3016a2344021893f1e82047449d82611282116c29a42618c7a19ec50a89d4823b250c021893f0c7a369472386bd13b21c82069c333066a14ca05ac709023a19ec1258043127e18f40698943016a239c1b488b904c224f42c486630fce1fb43f289f70f86263c2d785f51e4e17b40ed846f1a42277410e45f5808624fc31e85f48b5f0bd447d42618e12034c4a185e5145616bc13081db1e4e41c4199853284c3034c4a18a2b0b5e1794384811d04c2186c2c9819c8b5f1c242068413000a3a9c41082fd03b63fea1b4c70901a60b5c4a1419d808624fc12586630fce289c3a740d38e12047433d824b008624fc31e819d11ce158c1b48c2d0fce1f944fb89d701a6078c2d7861b08de167c3998e2d1279034e0ce88e701a61ea23a7caa712750da62b182630e12010c49f858306d222e42c4858b127a24ec29b865b15121fe433882f920e90da6021893f03c609843d3893d08a6125a0cec24b008624fc10b8369100e1fa4616819d123a0e8c45c87d5113e119c7468d3118fa291c1e787159276161449e43a3808624fc2c4858b127a34e449d4369842e1c2408e867b008624fc31e83690bb61ae44cf84e505c623ec15b873311720e8c2c48715127a17ec6718caa8e67078c13b834a8e2b160c15b8709023a1a4c021893f117216242c5893d1276084420a8cab0a6e290c011815b151200ec29884e1009e0a722d7c2770e9d0e8e021893f023a092c61687ed0f8619ec1b485db0c7a1ae42728709082a0e8c0ad8532874732ac419436987461054021893f023a092c1b48c2d0cf61f9c4fb87ed0f861c2418d861b1e9e170461f8bf10b5e24ec2c988328b5f289c0fa810b0a8a0f14159446f85523a9c34c84130b823d3a1d1c043127e092c1b48c2d0fca085c108889f03c622e44c7863d1b4624aa1b4c217008624fc13081e3117216242c5893d127608446a242618b062ee204fc09f1db907ce32b86f5180a2bbc64285ef000904764a0836912821c04166811d0d6233bc3d4411d83e604741668e2f02da1cca0f9c701111e23ea069c2630636034c44f855903e5034e021893f01a611bc49c40d384c6079c63382610e2a3614106802310020e5401f8d47023a06c41b785631e9e0e8c069907484c30adc47d424b808624fc11c87610f761e5448e87cf121a16bc45c82610496227c47380990ab20cb44218d848b5f1d843dd8795123a))) (q (ReplayFast.packedGroup 6 0x2e001800700ca0074324800b0086000c02480111a0e00bc20f859b002a047c29d86a31026441208fc00300220274024802f002a166c032811f000a03dc7aa908a823f1a3c02b83110c6a14ec07b8b2a801728c40548035023e1a5c3fd8065003a341c005831b025e05e2005c00b002228c4001871d10d101963f9806482f30054203890e825f2d84001800b015200d40088a310b1e21a208fc0a9006a166c683800b0022000c00380150942234c45d823d023e2a945b6890f003a0b943f0411f9a0e02a401a800b0942234c0018a3113662d84487405183de0bb2026c4e91d8e3222005c051001600d2008cd9f050a341c2d18049002a0044347841f005e01348748537153e263421281f08023020472480a91462000c0038035008606fc18b87fb0eb604bc06180110c9e35e448540c382ce234a008cb01043a00447f7892c802306fc02184a10e3a242c44e80c30021020669c80498502012405540658d1a00542cd85e5210a1bac8258e710e8e3b4c640861b07f6066c26e4049809224241b08003000e02044668065003a1924056872e80cb019445a86ed0dd6247c339891b08ca226a040c0651b3e22d2032c06500162332032c04912120ab4001800704861a4c1b08a310cbe22340cc86ed0ef1012668384d680070194750800303da1a3c0248015083e18e404085370fed0206032826904ea0124001841f0d1e0dcc01c8c3d1d4207b400a8639005e14f407b85a1054e0c04111800500fa310421f89bc80cb005485e4059a0ba044457c400380060c14346804903da01640328d8704c22e8c1ff8063058a364c002406580b2000c18281790dda07b43288af9023e01943a6905d1dc9019608f82e080b3000c3468305009207b400a8f2100b2108c772820b1fb90166001868d009200540f6842300b20c14376874d046209d40324059860a1bb43468d870dae0982001c0ab000609bc0248b410006012410b84ee80070c7410180810092085c2f181bf003a010c3408015000620144fb8d9b062d000e02c8f11003a010c34080150d72215c6cd8043094200743408f110d72000c75843598802001218ec0810b4e0122040c0491a7202041378cd28103010c00e8681040606fc5fb83170fea275c3fd875b002a166c6f390951a5a085c02c831d06b2234c48788a1125a191c2f08731010219e41f743599a5a1a04250835912162b6420e83e486b3059c2508730863b1a0441686b9125a242c467857b116d0c5e5ef869911a60ab44874307891e0a72101d09519da0342024c20306c2425405483d1006a033c3a0801d032602b445a8043002a0db418380491b362332183c0cf0cfa085c1f289090fea343c1464049849e0122130c6e30355092e0a582e70641082e1ac844083bb081c4814199803a257a081c5171a55032e29b862717c63f2c133820a804f052c013406b8dca01aa05ac2ef03da2b0a012c6ff057a1a2417a802513261b6479583e9194217ec5f64063827a077200dc68505f61ba400d81410ddd010e021893f003e010c49f866f00c50246133855880d3108c519809080c7018c49e891d082a02d449d85a906fa0eac03483a311723b9c0108e4b0baa173c65940698b520df420a83a1070601a41258043127e18f433187ed0f86157c2bf85db12861bc40cc81c1036a2d9a05ac069123a26144a08043127e018c49e8585008624fc125848680c72474021893f1a7224ac06584150b3a355407d806308ce227c0d282711da9018e034891d130a250433d824b016a010c69c893b0a2a24fc45c80db0746208c4a187e7144e27dc021893f1276018c14681031595032e2ce891d00d210544c2894104c2032c4a186f10bca184c5b381b50c35098605a8069123a26144a08d391276036c0df8043127e22e405a890d11ce091c4a0882312861f9c4fb86cd144e24741d18515199e2fc4081c047078a151206dc4150de21432065c0b511ce1b3405a890d008624fc123892b0c7a119c44f81a50e262342034c0b5121a010c49f863d09ca040c495826112862f2c1838317127a16743b9893b0196117c2338069123a227c45c81a50fae234478e82ad1fce1b3403190d6819702d448684e5019609844a183070cf60c5c49e87730b3a10540218bcb02061f9c3f289d714b223ec47381ed0cb61e5448e8d5501b60fec78e8005046e08c47f3813d052a108c1124295811a351c14a40db8cb624ec021893f01b631640318d1c862f09844a184e5063a0c5a1a2c42306890c5e1258043127e30b43b98496860f25046d288fa84c309844738043127e02d448682470de23c9c495863d082a3fb409288b9127a162418387ed0fca1f0c4c7821d11f636945ca845915450c1e021893f1e4e1bc420a8125127a3fb445c8589016a24341308f9d11cd098637885050a06206c47d412d83da199402fc05f054d040e081812d060e23ea0ccc4150b52186a096c10300ae203a086c67f14b1040e0a182e30196139405a890d008624fc31e8f2710ee2e944a1831707f61dcc49d80db020622e412e8f1b1045040e05a890d1286032c27281990bae1f9485d893c81b7010c49f858b0b0a22e42eb893c81970ffc06581c91cdd032e21880db020622e408680b5121a010c49f825d0bb6139406588b9016a010c49f85830b16162449d893d082a172c66690891ae1043605a890d0086) (q (ReplayFast.packedGroup 6 0x1ba012cda50049034e80280d289171674245449b8b4a2bc202ec5a500b9125e37986dc85af1bcc16b449383da1992247c5e720d9120e29b8a9a88df00b46cc44598b2e36b2227c7011431110e32d8dfe8863179c64640f98b4a03e2213c6f31f1100ee2cb803a83a700f40e9406b8d1a01aa212c27d0c8906160c280aa83430684056429b853604ba066c6e501990a5e29b8296881f3e8c09644078bfa047a201cffd02cd100683181dc87f73ddc09643f18fb202aa1f7cfc501a10fa67d981dc87cb3e340cc43e19b5204b21e8cc5d03310f1661b80aa874731a40bb43739196096444c801f18ea0a4411c80eb8042139c075436d99560c72075c181004203aa1b0c493008503ae07585a51d5a3c1c58e43578936010a192c9fd0a550c560cd832505220c541ab8eb0862b233c465825f1126417c63a829100860c5446e83578002232219ec10711990c56416880715fe008419e838306290cf6330857e864b232c12f889318ea0a4411c819b119e38e401084e70b5a38ca18ec59f0302196c41d8a37062f18d476a4311820e0df4211870a85db236c0968253122d000e0018cb8852b000c14a42c580061b7a149c0030d810a460019112817f000c05f40c18006030213dc00304f50a3e001828e850b000c62f42818006351213fc00321cd09d60018dec84df000c6a642698006153a130c0031b0508f60018f0c8437000c4ba421980063dfa105c0031629081e0018efe8407000c79741ef800621fa0d4c00319c1067e0018cb68337000c510419380062a0a0bcc003052505de00188c082d7000c4a44167800624520a8c003052104be00188ee825b000c4ae411f800624ca088c00312c503460018924819f000c46c40c78006229a056c00312ad02ae0018950814f236c25088d280cb16140b5405f8b6e445a02cc0031d3623bc27f8914808b000c481800180b20c140f6868d0cb20004022805300be08dc0c1829f054e20a4088800880bf029c022c1ed00020c14022868d00bd018e001895d12a2360c4be404580c61a340f6830500b2196411882651cd608dc85a819b033e10440228ebd0e0e02ac063404580061964735841103da0c14118827104ca08dc0c0823900b2085c0008043013a2d342f58005024601940df83170ff61fa40568d83008902b63318fd5186d01964a9806512b10116001800100861acc04e895d21ce255c48a894918da229c34c81510ffa1e043e98bc90089018e32c805900c6104433381ed060a08c411b868d030e1fcc14f8d190a99018e32c81ed060a08dc34680630c72061c2b4853b0ada29445a68e6d07e21a343f990c90c2d018e32c81ed060a08dc0c380030cb207b418282310d1a0004153842300f602b414f81110012018c0d5833d1fe20b8205cc40f074902b60f680010072002403185e5169902ae1f886168153000c5e2405980b202a432c841103da0c1411b80ab038e1ddc5a640ab8d1a19640c385e50d8e164c5a683fb1d7a39b2054c0030cb210440f68305046209c4541405f80be0a7a02cc30503da1a3402c40a7860a1a34000805702590166153800100b102765ca80011e8902061b38b6880cb000c2ed895d0cb208c411c8b1880a31a0424140499152119c49a40358bda0012017c1810cb603ac29b9022803b007c0cc4015902a1ac2001c003040d00460008042801718d42874007900e1d4c5674003813a000c003800b014e02aa001c0150006001c008821b1195005600180d10023000c05580cf0dda00740058015084e09fc46788d7119a27d42c18c3909ca13c40218739198e374a001c015080e001c00588cb0432001c4658043015200d406780071212243c005891300063c0c51880151d2e16cc00e90bd0bba01346d5835d037d001e14080a9002214fc01a81bf005e002c003836100063c0c024801d17de064c59487eb06d9012601a8361015a002c0018f0314621bb41b68d04800f3a5c01783610086002c008831b0006001c00e82e5152a40d2017c0490cbe00bc3e580a9006a01440bb80110a7e06fc00580031e06001c00a82e521ae285c15680c2809302a401a805102ee004429f81bf00920c6c00180071d2e00746eb8e05166e1274021841f08820dbc1ab405186361fac0684049802a0f840058011015200d42e1893100063c0c00380150352251c024801d05ca2cdc86b846500860ab44528c9111ad01260548035001624c4008853f1462000402186eb0806128430340118cbe0044017ce97033100460558003000e0b9418d800b1e0601944038b01002200bc4e281bf0006001c172800b002a235c2218050805f004401781bf0016005432a8a17181500be0df80cf0006001c18d800b06c2248c056872d119a00543b489cc8023000c00382e5019e012418d8003000e0b940328011001620d418d8003000e0b940328805146227dc4c1802f00163c0c754849d1dcd014646985b502ce372c456402f819e1acc0058003002a2fbc72d8f8f088601440f4865510ae3b1c021868f083e00bc31c80b90a722eca032c6b30016000c7818a310d762fa472d844302ed00460678003000e0b94008804986c2247454a891a802320144fb8bf116e20aa424e8a311306004402440518136138c43e40118b060054008866a8093127477388d4802307a43af8051125e228c38183248017020400581bf0155) (ReplayFast.packedGroup 6 0x14ec020c0f7054d009e028853f04fe0774344816b026e066427481670cfe17142e0802704321ae4403875b0082127425186af10ce1a7415480cf0e7e07e40ff8251010d01061d884e90cfe1ae4402879f045211ea013c05103ba05ac09b819909d2059c29f827f0b8a170402080ad1e221a944068719024e009c27486a5100a1e7c4038aff0cfe1eac08180610f161e2439180e108fa10741c3882e824f1a240b3849d09461abc43385b90a2e0aa406787550e4a0b9c0a5824b064606a40e740418a7e09fc0ee816b026e066427481670cfe17142e081270436053c02082e70e1e1e3c0b58199043201843d5404182ce05ac0a7819909d21afc402880b0f3e1ebc28c804102d6066427480e108fa08a620e811e8437170409384e902ce145c39282e70d7e202c3d7872a824f1a242748167093a128c35788670a2e0aa4392812305ce052c65586bf04122b52028c53f04fe0774344816b026e066427481670cfe17142e085db0bc2000c2de8127043608a4028847f0c42127425186bd0d5e219c28b880d055208243928719049508a63cf88051382047a10dc5bd033205ac27481670cfe0b9c35a8727091a128c0a7847f0f3e1eb440283410a31049e09b8199000617842ed853f04fe0774344867f0b8a037c09382e3167e09a2093c0df0d1205ac0cc84e901a2170410c86bd100e202c406875b0f5e1c64093886721422e8a093c4e902ce033c10481270e7a145c61282a90d5e12743954209819e08e410d81a9063a05da09bc53f04fe1a1437280c301a20b1451e40c388520442047c0c30d1a1a1432c808f00aa015c2f78e87026d023e06186850d1a023c09b42058de241c2047c0c30c5e18b42e080a7040a17c40028597168e0dc40474205814e030c3168205041200142cb8442841319642848280811f0dec2aa8173007e023c286420581861a1432c830b0d9e0c341028e8704fd081677480c305f61a3434280a7026e1a3431682ff0b8223f420682088187029c06182050b820bec774830b060a08a4372840505a60792102c0c302431b944ff40c38cb2029c090820501861b6c36c8f2b0a12064a102d0590cb23ba418685ef1d0e0812090c001024204dc18686cb061619647434209852e164c6628652840b06fc0008904801714ec0f382671f963ab400541218002048429b81368243029c00085c10cb2004411781830bca1bc43708121193a04de0df89048243079c2ce85771c9a3c740028231027a04dc10482050c72108c26c83fb024206fc5448510845f19640f38f2103ce196411782670151029e05386570666234c20888c88187195c14386da814f033c46b80c311aa161412180110d060c5419e88db05fa06fc3318c3f0fce127425380a7144e23342088c4b0c52340219ec011067a106c466806b11910cf606788d7018623542c283150cc61f9c2408010862b232412180cf062a369400f42fd819e235c2c288db062a3fcc7628aca8187030c464422d85fa3adc11642fd8baa17242e7838081870cf406185c10732233417e84110c4e3bca1ccce0f019d0cf66d285cb05f9030e46b8243019e0c5419e8589115a386c18883e30822030a19ec0cf11b600443418c3f093a129c05388cd082218a44b74333819e0bfe28a801e8487090c0cd42fd91a6033c06184690679090e12186f505fa3c9c42788c885fb090c37a81ab11910b5613581e3189e1f1c1a8424384860b5c4564243819e0b5416e82430dea162446b8415024a3c9c75f42dd9c4e3e1405f42d5819e0b5471382430b060bf47938e1305fe1bd406785eb081a186c309833303c6078429888ad13fa162446b86570ce10b5617e8f271c3a384a121c2430cc6033a10fc21f1e4d090e3f38011119e107424080ce8467119c449422383ea100209fc3b3025e090c0bb40dd90de192a005c537001500be2ce81e70cb608cc1178e73044604fc29b853b1f2e0014658820f06020e6401785d105b900be132802f0732394c01f85d905aa03720bdc90b02ce100c00f84671a72105444c8c510042144c1d583790512392c01f815f0c8614b478e81d902f61342144cc51071a008420a8d5503be0a240dc8617011a1dd46554373803e0a4463a83731196096444c85b7004210546e481ad080512960af84bf0a5908a637284a4844f1a0c11442238446089a27fc53b09fd144e0d28092819714e4065447388e6144a285c4730d21138623984e089b711cc26d400988e6002226cc47309b10ef623983bc877711cc1dd449988e6142a021c499008512462488042892b1254021459b9c0e010a07bc0f700850ede1db80428983130402144c5898a010a264c4c9008503a6074804281df03bc02140f581ea010a261c4c300850ed61da8042898f131c02145018a02010a27ec4fd008512fe25f8042897b12f402144bb8976010a25cc4b9008515ee4f98042883f107c021456d8d0e010a2b4c68f0085157e349809d1805001e33d80068a9f19fc4cb454d8cfa33aa026c67d0099101637284048a4b1a0429245458e12347a29ec59d0cb9148e87a812c8a1f192439744858b561212252c6850d8908a620d84a4844f089c11443278b520c9a286c0fb1ea513fe3198b8a89df1a047f044e784ce1c1226bc64717550b3e38082ce8033169400c44d18b4a3d9217bcf63023d03e617b8e02819707ac065406f81f2))))) (q (q (q (ReplayFast.packedGroup 6 0x19d2006c5a900ce1704013870901f2401400680b9000a076c66e861d0a36002600481dc81f310341ff861281731c2428281a3038100363848537001e196c30f815b028227ac0068dfb0aa900360c0800c8013009c03385c103da0bbc10d827f001215a414f85690436000417781ed1d1203e4153888b08261c24118823706720cec09180b90a6103b6384819c8013170410d806704fe009c0048e8901da03e63138a8881db086c00081ed0e1203b40eb85ab03c603e46ee412383b6071c30c40ed9d121c2407681db0b5228fa076ce890826086c0008709024614c40ad833f01d9048e74482ef03da1c2405c8339142243840a08593001d02e62098a3f0c32413c6e8400980ce0bbc0f6829f004e019c2e0821b04fe189405c82ef0e120d3c0ad816101da00242d486148013015c0f68b0d046e0a740048fdc81db1c24076800507e60ffc29540b98c4a009c03385c1043609fc05c82ef03da078c0f081db02ea327414e818720ad02e617781ed0e12098c15b8d0b069a083c0ad8743053a15a4036c00900d9019e01385c103ba02e40ca82a300ce0adc2d4812302a312ec25f907302a1048e2d487090ad20ecc20a81c10c3a070c00284fd07f20c32033c195004e077405c8569054620e4096870900220664091812f0b820e0c03384bb097e3a2401f81e102a2160c2c985ab015a0ddc5ce41518e12305c30e811d0a4d019e09780cf017200440cc8195004e0774151867f064603442e0839305c6054417480c700ce1d743e183b30496003c056824304e50ece384850102b614ba174c70902c60e7c1d980050a020ba429884131d110ece0b1870903b633dc819439f881a13f429842e98ad20e7a0a8c0b900220664097839305d20b8c0678195004e07742b482a3107204b438485c105520ac4122872307be05440b18df3000a0e7e07a8501054218dc24a41518e120e7c002840502b605441a6439f8022076c1a5815106160c121c9c5c1004e07740ca82a3017215a441c812d070604bc0088199024630521c1c0cf0e1204bc05f823f0b56078c0638c17023a3e12151c1950172077401385c104fe12f410d4195825e065405c80110332077401382a31b4a04b2151c0cf037b10840b34195817207740138195097612fc6d981bd007d065619180d104860a8c2e0802703ba02e40ca812d04fe004413481991b660e0c5a38e2301590e0e1e5837501ee15a42bd80428547170401381dd0172065413f81e90ad206f415280ef01ee00fc1da841306ea0f72124c0ef1ef203da0dec5c1004e077405c8195002209fc0f48569027e05cc0de4195897a219a05cc1dd017204b46d28026827f0754727410189e2047a07ecdf3000902e619180d10836009c2e081bf072606645d881010e1203f405c816102b6003c0568e1f0f7e20bc1c184150c3a0e840f08f9881730c8c068841b07262ec43418b390e920404013832303ba034420d81bf072606645d883b302ee02e407e85c1027e15743c687b10e3e1c242e184150492163430e81cd032a0344230811e827f106c0cc8bb101fa1c241518e891be62e9c0e040fd873e092a05cc39303320404091802707660c8c06881bf08361a0c09785c101fa04fc05683e3007e02e4151858313dd0a8e20987090c3a184c0ed81a3000a0ffc1fe82a3074102e6209870902b6058c01185a906f6070430e80b903b60ff400243e38e12078420a87da827f03f401381010e1206fc0ee85c10b26003c0ad813f0c0a00fa09fc1bf0a6e2a22091c0270e1206fc2e085db0006164c00786150c26048c0f084130e4e00fc07e824482030ecc1c98bb103320c8c06884a7037e106c34185c102ce09a409f83e3000616f45a38367086609146f582af0ff61e043c88101087110ce34187270a9e13d43d143e384d22ec40cc841b07c50ece1d9811e880b16ac38481e302b628fc66143e398b62d221d9c39303320c8c01384f1076606642788bb101a2106c3418461018e37f41718f8504d10ece1c98bb106460344253841b0d0616f46734393837e009c2e086f107260ec62ed81c0872707740138323037e17040c480ad0822081c08f80d108361a0c097829315461d943df87570726059c1d880cf14aa04fc2b2845504390ec66bc812e873311840634393882a3ef4793882b01510e1e11f80c686b70d6c6684381823a07721bbc2e3069e0d2c0b1815086833a240ee433d867a009a191c02706460cf613f83339b4a0772191c22d004d0c7615e81dc804f009c0884315841e084c0b88178808307c42b48040861b15ec248430b8b3214dc2f4817f03b2137430b83930aa50c162d585690c3a377430a81c9053a0a7c07786351522121217fc1df0da50bf6068811f01824102124c12f02ee08e412480bf018e0adc0f48037041e2f8c54442d38a720ddc2a94027804e02ac2e082d3020e031a169c0bd03250b16219881e850f1324143424b8b06164c1254297875a1242143c4c7007d092e55d80ac8487106408f40c38dfe2fb40f187931bb9009e0618026845f00fc07b90a084371bfc35b41cf8ada1aac35484c71375053e12a80c6804f14fc13f80d1004e049e4ef868903b9009e29f827f01a21704013812703b9052e2488fcf008504de64d8b8920421252093c56d09861abc20f8103943a0b1a070c53b011901860f6816b023e3f1c056807900a3) (ReplayFast.packedGroup 6 0x8fc5238239018e0e040ae81e306920aec0ee41c7823e081c11541c3804216c42048c1118d62fe20e0c2d10b01061e2e08101017e0a4411c81e30b56172c52385cd030e07040e180cf02d608fc2a280c6838702fc14881e3020208e471382410a8a234a0e0cbb107ca027405f829103c604040e08e270482236c148815d07ca015c02a8239119e070c40289f716e21a64420849d05520fbc1b1834906323b1c07741c3946a0b8c4648e890691070604e8239019e04b411f80c702ba07040e182e306820d220e1c5150182047c35e90d7100a0aa44fb845d03ba2dc406880ef093a0d8a0e0c58f023d061e11c80a70de6090419582f503b900d637981e31b7e305c01a415589fa124209cc70913760b4415e89e314c2104c7a08e911cde0a2a05dc85b0b6e078c0e380bb0bce0062091c5b703c6015c205825b01750406097801f025e03a671380bf05220b744158c5106be216a073c0ef0085039625c841f12dd00e60fa82570745009e2d88d3900420d72006c027067a003411680d0801b070c0cc811f083200e400684e501bf2b1c056400d8072009c004833d0666059c00686f1045a034404e812d0332047c2e380ad01be0e1413781d481bf02b404e812d0b8e047c0cc882f0f862bfc4048d3d03a90036013800d1b1902ce2b4829e811f15a407b849480cf294c20a85a90ecd00e600480270436027413f812d0a6e164c08080df198a05bc1308039082e108c2bd80d1023e129c12580db033100e6004821b04fe040406f816f0a6e164c0d885c1004e019c091808f001a00e42c98537168e105406d80e70c2d00e62e0802700ce002410d827f0b26040429b8123011e01540eb85c1004e019c004800d043609fc2c981010a6e048c06f8039198a05bc32d86c70bca059c0968055168e2e240598199013a061c0ee40b380aa14dc32d82d301f602cc31c80e501d201f41b082950a1609d411840e98b3603c428540e58a0204f430f83070a15037e08085c1004e019c004821b04fe14dc2c98123011e003406f8aaf007e055407240df8b82086c13f802700ce002408081390bca066407480d10b82009c0338009043609fc29b85930202048c02a812d01be15ea074c5c1004e019c004821b04fe14dc2c98101024601540b3812d011e04e42f28b471712066404e800d01ce25e40ba8b07030e142c280836101d23de42cd418781a201542b484a704e6047a073c0551712196c2b9835501f618e409d830301ce0a7209dc50b0a020d840748c8b027608da072c2d301c904e629b85930246014c6bd81e5082a185a091ccab1af6110c002840d1ed6185a080c21b1c1609fa073c139046d037e080811e811f086c13f85c1193a086c13f8067019a170401380670012086c13f80df023e06dc11680d1025a015407381f5160e023c2bd81990203129c15140e780aa0b6417081ed04ea039a06fcb47019a01545c48f91036e0334317853715122c0c286803e819b164c29b80a18cb6182a006c0270b82003405086fd091e009c05084bd099a03440668199093a019c78881010836037a050c027001a103400480670b8209fc05080570bce14dc2c983470c2e0e6c0f240a1819a002413f8199001a019c0138003024614a405680cd0332000c788812d0b8e002413f8027001a10341ef849d02ce019c28a822d0b5203440ee81d503da1e440c384bb035615a40e080cf04c20a146ef82e305ce028410684fb10ea0e62106c56907be015c2e090c909f61c8c30b8419048a0ff40428de90741070624e8173057e155c7cf811f06ce01fc20c8438830f03440c38198806f099c01b4123825a0664206849d0b8208b40ee81ed023e16a40e08c1707fa090c10681231ae20c9c13042438b5206ac2b481b307420a941b880f683ab1fec40382c4830f106c71240cd804e003403385c10de203342f581c104fd0036013800d030e019c01382430cb607540668f270bca09fc0c18e3483ab009c033818709ca0754068811f083212740cc821901be0a8e34180d10012059c03382730259075624e8011097a06ac0cc821903a9090e01381870a361474272849d00ce080c1218011097a06ac0ea81988487080c068811f0832139403385c10386066423981a30c2616a406f827e8387019c01380cd0089061e01381c303321bc40c38066841b00f401c84e08387070c121821b025a027408f80d1093a00240b38067042e009c13984bb03560a8c6b48b43019e0aa46e081dd02e609d42b48f9f041a300415342a380ce00240b38647013a04b413981d509ee13e43fd879103ba10642e085690e46124c12281b71b66033c042843906ce1a9a0eac6b303ba07b413a8569054e03d400281d509260aa414285db16fa000a139c647083213c40ee827504960abc122854f1c222012125c4f102462d0c6ca87f48487070c068811f08321274033802704fe033425e8199043213c406fc6830e6e1e8423e847b01be16f46fe82e303ba07b434482a684370ccc01341d7892607720e1c00d004d048e32389ae8013009c09180d100120036266822d04fd002600680270e1233a400441ab897612fc01f419d87520ff46e4419582b632aa0c3c1ab03b9048e08f800d004e20ac1cc400d804e019c2e0800d04fe0c7438486b1152e147c28d845b03c20ffc802834e817320e43168709082a16a4544861d0d42)) (q (ReplayFast.packedGroup 6 0x152421b81f681d708e4075817703520774090c7091f9a09b406982ef08de123a00cc0d90031041600e8b3881b31bc42f2859d082a049430d86131e4e06d4192401981b2233449480a9002a246c49389210c7a06fc78b88b501860084471848b0032100c15682e50a1e113486b40d98152383c00a801d08be18f428a83fb125e24dc2e18f17116e008424580190806260c3fd87f51602275c061829b202a0b9401389a4818709c407540bb802a241205cc2bb054102d600a801d122218fc4a940b38e12078c13582a306d9028e2b480f5054d02760f682ef016500962ce870903c6060402e826b05b60a8c2b581ca803b027400ac015004a007410c40258406005200ec015003a081c34282fb0241005600a80a3003a172c05c40158146009405a8a8d0c620074166801508d63e9a05ac0a3004a007416580a8804b00740518701004a133440e81dd004a007405180d90e02133440e805b912e119c47c4025804a0ccc0514025834e00547b99009016a02ec00a803901460074341805b1252009421e40bb814e237205ac01d01461c0400a86b30d0202d410b8007020a22b445a841b082a030c44881631f9a02ec53084d3152e116c4f181e1170617cc748834e820b3dcc05a8217000e1a042c5810504fe162c00e831b0d262b9455185c50eae1dc2082c217002a233420d8f59020a1f9205dc01d02c61c047e684150b3a137c54b8369197502d60518015003a02ec0b180b5024e22ba05ac1c111d602d447f41c18146369405d8681002a070401c88c88383028c00e81630382016c09388e2838300740b188c7024f09b41678fcc8187020c84b40bb8146369444b80a31b4a34ba051c01f024e044202dc41b0b160a1200dc7590569005600e8015040e0864101868503e6006a00ac01d0186005479882aa802b070400e80c30b9616ac37f81e3182e2b340e78015148202ec4dd83bb168a1aac358805b0c5e18c419484db014632ac7c8811314f601f20e0c01d0186172c2d58d330dfe078c60b826b200a094c1a5862d152226ea061c01d089e007c06140bb803a1bfc0e080ba8187030c00e8199004a077200ac01d0dfe0b3413b89e70e660cdc4f1801d03c61bfc2db8a41017626ec00a4253803a1bfc12989bb0ba241e43544253803a1bfc4cd41a78ada007437f828681870074227801f024e069c06180ad003a1bfc0ee868904a60af40e081228187007435986ff0aba0ccc2db81dd0d12030c12981c10579069e09380d1003a078c37f818b04d60b0c05681ef0b3e069c5c285f706da0be4731834a85870074135811f083219fc0f186ff0bba0ccc06085b7148226ec37b8a6a824f049c00e42bd819e001c33f811f018e0344041841919f10aae00e86ff0b56172c56686e70555016e00e81e30b6e1bfc52089bb00b6377435881a303920d92155c01d03c61bfc1b48ddd1a66072420989bb0a4e19d2151c15b05f20d42143c1cf0ba6278c1438a7e854304741a7401b803a09ac53b818100350a561ad80e68523226c12c88cc816b02d400e428b83e23eb2142caa30f661d5c57e427f88363022082c681020a233a13ac41500bd09ce3418a4e84a73a4c1618253104a278a036c30900d90906345824720c10076120801d0221096e55f88ea84af2ec41348b4884a71a2416186aa84830904199419184ba0642125c82d11f1090e4978e5b1059090600e8da51ed9086e11c821b18ea3ab4058836c847f0aac0fc423185ee24ba0c1c0f50a0212520a5c45f110a40ba08ac7111161040e2a7848c81c33fd447a40d58cb6110c2bb8851071627c204bc5010009023e0778f8680d715ec047401d803a025a01ac7e71d3200d200ec06b003a025e0a581dc806b18f47f5401d8846045400e814b023e086433f8035100e1c7408a84c3012e064a01ac67f022a030410c86890d7a1ae417182690bb6000c0f680790a76040c5288499032635cc04b80e11f9613fc01a80d5073a060a0a5c115003d025e3448a1d088a0b1c04b814a8207130c08184c30d12052c07782a0830707b403c865b14a23f2c11b81830ade0d62115c0430881086e1b9825f1f05038607080788233094c1b94117814a056406a41158846045426681190c2103ce0798e3a822b133437e84151a3614d408a811719e611120a5c9e30d5d04de0a58137088105561db815483af02641a141878fba00fa09cc89704be23d2080c1e7013208e442240e98a0e23d2064c1630af102fe536898312c100d61e683bc804f129c6224007852202fc0eb802701d2033c08f8207000e00441f2803502d60444188812301760fc405686ff013a04b400481871f8d00d60748291047202fc0eb877f02c6001c0088f8502720d0438484bb1dee0e7c08e4007817e0a44074802703ae001c09686ff0175001e07480cf0202047c20e82070cfa1cdc14880bf03ae009c01a83e518fa001c0b5403583c61bcc06485b70069061e0c38804841b35d400241e589ca1242091c01900aa048a021c4951936010a074c0e903c902ee05d805a83cb040412088cf08c6234a013c1d7017e0a4411c802703c606ba0e0c1e313c61bfc0e041af804216dc59681b9035d075e0808e27070e033a0c3cb09144e27dc765855f00561e1c1b58548804f061c71380bf03ae009c1f7415d948e057415d832e83af101c22f8187819e061c14880bf0202) (q (ReplayFast.packedGroup 6 0x6c46b8913055a20c20a9c70907ae0324744414d802a006420a82db18fa094c430844b07fa199c3cc8390827704cc0df806500c6006c12981a0826f00542338253115104ce00a801b12b2161400a895916aa258206cc01d185a1f944eb8525091a0abc63840c589ca3632031c063003602fe73a8de507e902965138759056a26e2031c01b1cea0fd43f687c3002a25644b0863d07a501262ce841503e6066c72581bb036a186c655815b0ef5006e00f80d9003e006400d8049126e018c1008f6080c7005400c801b097201244aa896100c623140f980c51231012605f80a50036012400f81330207040c00c4133803218f47f9859f040210540998b0f026e13940df90d6826f12e420f852d1e4a12541b0862d0c4a2e7c5c484408267167c20a8d550972107c32d818101f604ec0998cab1af604dc0be41338a0204cc296413b802a0604739859f082a355407d865b0c5a35ec2208cab171204ea024c049002a103a024c01b017e006400a82010091040e2cf84151aaa107c25c856901ee08aa07fc569030502fe00a801d014a006c0318019017e254c488814d13061fec3f486630b0623fc00f808d882a355425c8569083e03fc04640c5837e1ef205fc0a50036007c0318019017e06fc25c841f0b3a10546aa808d018a15a407fc0f70085031600e8ff30d321fec3f489d5116102fe0318019097200541f086630fce289c3ac80190a8e0d9c4d5844a811b167420a8d5501e6112c0468022814b006c052801f003212e40ff40a5803e006c00c84b903e5006e00a801d0036018c31e80a5003e031448c80bf0ff61cdc20e8936818b18f449b8015003a25840df841d20d207fa052c0a5003d00a60df8028814b145408182310cc6160c052801b0316018c00c842902f608cc014c01d0c7a260c3fa89d709de0ab43fd875b0ffe1c643ce82830e8a1d4407f8df70052054c06281fc846706fc0524103814a006c00f81bf02061fd44eb870903c60b6c63e81ff0bb632ac0168c2702b62d2a081c01d020508c6052801b00c61f9c11889f7003a167c0df898302f508c6052801b003e1f9c4fb801d037e040e34b80eb893a07fa052c0150036018c00c80eb122e103c00a801d0b3e24d427884671152030c010828911e203cc4258379014a190c01f40eb802a006c07580488037018c00c801b12aa0534118801512a6244461487f513ae24bc20e84f1020612a41d7854c820700544888953020612ac39842318462160c00f801512a607cc24e8e4b16e207843fa8bb913ae176c416892e8463005400e8953187e127425081f31289053600a81bf12a5006e00d83d1002a25841d388c48037018c31e80190852006c11984870b06162c00f8515047e22cc1568c290ff61fd43ff87e913ae1e7438c84ef029a1d143a88df701fe00a40a984670461053614188b281ff00743a8879b091a37dc255814d01fe11c420e84f108f90a0e31e854e847f07cc24e8e4b16e207843fa8bb913ae176c2b04233802a148c00dc1bf002a006c03183e1122e198c3f38a27078e198c3f289d70fce1d6411f81038c7a040a00dc063003600540df83e0803706fc33187e70636006a0cdc7090b3a07cc20a8cbb1c9503ce2ce8d6280c7018c00c80f30336233c1198201882a107c2cf802105120eac1bc8ff9007d07ee1718bf281e707ec46388dd0402232c7a380f311b9080603180eb1c5107fe64f819505b5018e456806311aa0cd441141fb91aa07ec2c588ad0336030c71441fb8cc61f9c51388d500c6150a0f9c59d1f9a3dec0118cab09162ee40ed8004835f10542ce8612834f0074551409d85520272091c01d034d011600a804482431fcc0ee40eb80ba06bc091405d84d60c5c02e401980320442031c01517f6236a00cc015003a03ac00c80d1025a018c130826f0ff609ea031c063047203ac06880cf015600640f9817704aa04843cb80c683e7094c0544121803a06647888709047202b42c38255018e20ac0b184e5023e09bc20c880715461ecc3ab8547086e07fc154871a80c703ac06880cf0156018c00680110836048431d808388220772031c0191e2203ac05580ad01a2033c031858702ee07cc63e80830b8210b409041f3802a0074067812d02ce09840f981fb04021d5c2158aa283e7007421a842f20ed020e0758019015a02ac2c3817701a2033c63e82530b82031c04181fd13b61522031c01d01d6006478880d1019e018c216843719f1018e00a80191e2203ac05580ad01a2033c05481f302ee018c129c1af18f907ce00e8b5d19fe1ecc2178aa283971c241778c7d05b6078c1358a8f08de0a8c3b58b0c835f078c14181ae810b007415884b5010a0802075c015003a03ac46680190396248449182531252249c0df8585015207cc24e8fcd1aa22422129c0150b0a35bc49341cb919a072c14840eb803a03ac008841b0c7a13540e041f3803a06fc05380a9039630fa075c0eb1d55073e08287e681d7383c05481cb003203ac2c2902e8397046401c882b18a2216c1af8f8481d703ac72b41c1802a0fea0d3cf0112fd03ae00e863d05e230b200cc01901d6049e0c481dc81d7006406880cf0432047c20c80eb000e049a090c01d0241049e00e80ab001a048655187b30eae271c2a440eb802a007400c80cf015602a4068812d001a03ac0ee812104c21a643fd87b70eb6) (ReplayFast.packedGroup 6 0x31615087270e4613cc2b340bf8ad203d480b4033806622d2041c23f02090186088801f025a033c0cc816b015a02fc00f801b019e020c0ee816b033204b40048003009a018205fc167023e023600680c51f8d020e0c580ad02d60664096853f023e03047e3880513ee157c09885170f92164461c40618b520df42b48c930c6a14e447680f702ea0ae415240338b121a6c331402b82f608c4352401b8056006c019863b01060864019c01b005600cc093801b025a02341308033067a033c01586f1015602b40308177082a3fb4793852b093a2cea046c01b0066023409080ac811b006c019833d005602ac030808785ae05da030c0110b0e07e2023c6f1084e0bec31882d50bd61932019c087008e160c00d81990056033c055812d003202fc0b3826103ba03ac030808d001a004c3fd87b70eb615240fb80330e6103ae096819902ce04bc1348729001a080456090d708ae047a030c01b025a033c05f816704c207740158103001a047c00984f10fea435c4eb82e30ace176c03040bf8056006c09680190e1202fc0df805d021e03ac0e340bf8e120122043c01b0332033c0968087025e02fc0de40c594ba004a05fc01b025a066402380ad03ba00ac055858702ee1c2416d85db018a02fc402882d023d021e01580190036011c05580ad0b0e05dc2c180cf025a0774028816704c2021a028c1ed0e1231f40f1826b05de072c336823a808f006c09680ab019e011c028816681930bbc0b180c904da1be2087c01b0056006425c841f03c6167c0ee80ff1956186c206811d041903567448b56818b15a400c84b9193e36340a6816109fa0dbc1bc803f023a0a2a023c01b0332047c00d80ab001a03540158709003210a400d8515015604b46f188050eca1d24006831b083e12e406281dd0ad203fc655810f02ee2a9c1fb87b30f720aa44c587fd16a6011c1e080630bc22d5c09781f317e9043e01587090036033c00c815303c6167c02e80c707aa04bc5688e8905c635d408740c5815a031435241f9823e035620e8ca9043900ae00d802b01aa04a6022820681ab006c015801102d604b4250800d1aba08a4008402b803600ac096826102ce033c043c00d1666004a030c1ed0cb6160c51b81810c5a307a028c00d051100ae00d811f033205ac06780ab025a0064214802b100e20143ad89f71d96157c34e873f010e07f2015c01b003204b40b581990182086408f80cf04f600ac2148e310ace176c2f080610ff61fd43ad879d00a204bc0f987230e7607f40fc82b1010f1194043405185c607742c1811f063604b410b82eb02520144250827280a307b42b4805101a9018610c81990182159c00c812d02d6047c0ee80cf001a38c41718bdf07da107c2b481f300c204ba015c11f043203040cc816b015604b421480ad001a000c7e38b29100e201425784b10f6e1f444ce802b0f0e0efa13dc01b043203040cc816b015604b40ee80279bf202ac0968a39025a02ac76580cf001a157c2468bdf0ad209ec1548e31004e0b8c590812e804f17fc1f6856709da1c8a00ec01d004d071e00e81c6802b005428542c5802a0bb2000c01500010b0e00a830684f7005413d42bd802a280a146c01d05190ad600e8c3e8557005443442a1803a4052039c01500e50a4600e84d6851300746a84287802a1482142c01d0fbd09be00e8f0084a700744fd4243802a268211fc0151f6108ee00a832a846700741374231802a3c52115c0150ccd087e00e83ea843b007439a4201803a1cda0ffc01d0c4507ce00e8bac83cb007436141df802a23c2096c0150259074600a89168337005446d418f802a22a20c1c015124d05ee00a8958827700544a54137802a2582099c015126904ae00a82de816b00542ec4065802a254a031c01d0b7d00a600a88c28037005400e802911aa254c0df801b12223dc45998982803700a400d8019003a00540088953037e18f4497841d0e6e1fec03186f3030a180c0b180c91056087c2ec4063802a254c5ef89448037005400e801b0052253c46a89530032255403180651cb606fc05a87fd0fea23fc3e989d70b7e090c35283ad083e12e42b481e480cb0054014895312aa006c31e80651cb6090c40280bf803a06fc4fb87d1051a16fc23b8b38814b00746168fd3187e1f9c23a8fa480cb018c014801b003224bc0328e7504a640aa032c01d09721c244aa8e5b018a3f4a031c9690053007c00c801b0052029c03180a5037e0192052c0a50052006400d80a700c602fc00a86f1126a119c45484150b6e00847f6819d0c363c9c0ef8b66817f00540088e850b0a18f40e78f68814b00a400c801b014e029416b81bf00c6005431e80bf0f7e1d943a484230636161409988b711f2000447290250476177c10e818f02560742099c01d0c7a004420e858515c902fe00e8011144e26e466a88b6814b005405281371269029601480190036029c05287e707e9029600a88c306360294031c015003a256437881bf00c6244c4c180bf0ff61fa43318583082a3fb47938b670a66077c53c800502b20682031c2d7002a00744ac81bf002218f473a8a3b126100a609980290b0a121a014c13b0266018c00d801911ae256c0bd877d0fce198c2c180290972105448981a100be13f40d6852d207a051c7704029803604ec099895b1226235c031818b00321454214802882f7)))) (q (q (ReplayFast.packedGroup 6 0x343f88ec7013900ee08f816b0daa066200dc01f023e05ac0568199019e04b400d808d02cd006e00d801f015a0664004800704720774177815d020e0bf200dc01f015a02ac08f816b033204b400d8261216e3f1a00dc0ab003205ac0cc8009000e055c1d1858700e61ed436a40098012006c31e81288037006c096806104c200240538011023e10740d388728037018400f803b0012006c020c5e50de2036c20a806f024a41c201dc01f0036010401d80a9001200440538061007601d400f801b00e21044313805e80eb100c156827f1c4201fa02fca89082a1bc402f84850a06057c2994071803e105403a803b00121bc4030801100e2017c2818adc80eb00ec00f80610012004400d8001018a01c67f9807500e101fe8188191170e22d203ac9f71b4223da038c7e701ed0186004806100ea047c097807f0022107470f876500e2031c6d1808680ff0044096816b094201ee00681c680ef119c0c74075803e002401d80a900e3058c37984151f9a20ac7be802d0a063c9c6bb860c80c3002400081dd00120184000801f1eba018e24b826d02c620647934061801200040ee803b803600ce116801e801308640318077001201c4031803b006604b4067816701a2047c13487a4806700240388063006600ec030814d0152006c03a84a708060a6c22f82e5057a233c1558f3d00fe03f4010811680eb01d4466400980c6002403bcf4b0331002603180a900ee01c401d806304fe00cc2ae8061003614fc06e807b019e03440048177023e13c405e81050e9204b425382010f421fec113869f056216e42a087cd0e3e1634656407b8382058c384827f0536327c24e807b08be0214467407b84fe246c0828805105a176c0d785c11ab901de0318f6d03b901c603180a900e203ac019801b00c2164c0f6865b0a6e10542188459014202c4181823717b62944078862f044a0224161899480e3018c054803b00c603ac0308033018603d400d841508b203ec32d80150b2614dc31c807100ee01ec64980cd02b21dd406b83970afa15dc11085db028a13942b3890681eb20144fb88f70382129c80940eb80c2006c019805500c602a202ac70902c609b477780eb00aa0be405882a3069a035c0f0811b01a604aa075c65b0b2632ac00286c7081a0e3c3098fcb148e022406b4063803634e4019c03b006604b4067819901d6059c1308013815a04b4006800300261ff43fa87d313ae018c352847508f103ae01981030076018400d80eb01cf02a42d484150e123f3441580e705e604f40d18613005a0a72073c82b1f9a16a408f819909e21c24239800301f2291c01681130526201442481e4817f1f9c3f289f70fa2275c5b8806308ea1a92019c0330076018400d822d1c3608b47a5822d029a08b4818822d0806039c05f8cbf13f204c2073c22d04fe039c054845f018a1cb447240e7845a09fc48d872d11c62f0c062c5a9082a09d4628802104e20ff411a90f9007e057c0e140bf921222d4156858904a612a406c40b98402201a05bc2010ff50216042820103fe0074403876d018a091203ac54b121100ce030801b006608b47a5403380c200cc00d8041845a0702019c0610036040c01d822d206208b43848033094e010409887e70fda1f944fb87c313ae38dc2e083b1105a1c4445b40418e1203b463e81e305b63a242e08a470bb607ec754403396f200ca01dc061003602e401d812d019e066407380b7008201d408f8167018e21b405f812e81cf077401dc01b017201840a8804100ea03d42808055003615a420a80e7097612fc0d58a470af60d5c07f802300760ee207fc59302de2e242ad40e78af603fa03ac0411956164c29b84150af6056c20a8cab0ad2164c29b8075004600ec544839b007e03bc0738153092901d6655856902aa00141858075148e173414a41558ad213f40aa806a808301040ac80f50a0201542b4841508b214b425d83b90af60d5a0adc39b035504fe0d9813e808332ac2b485930a6e105422c80410c522a241cd81ab007e1294073815389fa0ee2020c5370862010207ec4151956164c29b8a3718a200841c683ab000a05fc18581d90aa20a3a05bc10f01fa056c28082f301ea028c0a281f103da02da07ec7090b2632ac07e816102a503f63848593195603f40a9ca470c261854209907281fb1c2425f82bb073e03f206ec70901da3a241eb404181ba01020a8c0b9003634e47b641098972107c7a840b981d6042409680cf01a202e40b3800d0026035611987fa817303ac08480ad0332040c030801b000602e40688177023e04b420a85a9021e031c01190110eca1efc6d1812f01aa20441d240d58ad20dec06a412193ee1f4459e8063093a0a5a084c0eb1e9603ac70d80eb00c2006c0909031021205360c1845f02650426084900f02a204c40a680a882a31f9c3f687e50fd227dc3e189d700261c5c1e486a507ce0752084c515121204240c880a9116a053620a85a904ea314401084fd07fa08d425282ff007d042615687e713ee1d6400987170792042425b4131985a117c2c488b6824303ac0818061023b02a4087c7091056058c7e684fd0a0206ac0e98004817303b42d580b91d1212fc5238150820707740758f6c81ef23d44808191116103ae030822d003502e60f180ed0e123a241828a4702c20e7c05c40618432044400d8d3900c1) (q (ReplayFast.packedGroup 6 0x8e4029802f0d5a02240484035812e02a401a8052812f014c03fc039003d014e029807f012d027614d82470805025e074801280ff014c03f80e10025024673d845f011b100c12e88b48113001c0f380990122211203fc05300fe001c273801e810f228c12f891080ff04e4009407583a2097401440538176001c009805300ea004c029807f0046007c11c80a9010b001c2b1802d1c96132c16490751b0a401421f80af1a8d01fe00f80070faa3db203ac21118c901ce27e809680a7007c039807503c61c2420a82db0b6e01fc83c876b0a56014c2f94075803e01d402880a880ff001c7538efb1c5e3d040e487c680eb001c229801f002608e47c2877f05c60aa475384bb082640fc27281bf120e18f486b4073803e005c0548803000d005e00b800680e30fa4009405f8026225c12688de808f06fc6ae40418b522f3a009c013017500e63848046802b001c2c985370785004e00380130b3a007c20a8039002a179437880db008204940d7861b09363c9c10281b5061e04d44fe852e80af001c29b8cc4802b00547b6405380ae014c239403b800e1054212827d004243fc1d583d90169001600384150b3a0084628848b071600140458774802b001c01d8039003e1054009859d1a7235540f5805f002a08ac038802302f203cc1bc8389016901c60038061037206ec3e04061800e392c0eb803e802b001c009801f007200ec02f8051002a34e40df84150b3a35540f58b0f00aa008c0bc8c470906018430b85711e41018600384150b3a35540f5806100c5015620a859d1a7218f403786170bb600b424e805480df001c04c84150b3a35540f58f3f00c7392c0164061836606c4105405f800e004c00f84150b3a35540f5804b00b500166558eb5000900ee01c8013003e00ec0548007002600e4017865b003e10542ce863d0016099c050805302b2142405882e3174a035c296808b093a0e2c22c8c3b037e176c02ac2b51d520f4201dc007005e079c32d84150b3a00ec01180f3188e014400a802d1c9610ec21f8f3f1cbe18e42b5861680a312e4016402f800e0604132802e8077001c69c81e7018600ea01cc0070026007c01c82110e12011c054400f8b3a32ac0078bb90456076c0f0803f000a0f644d34049800e0b6c0ca8e2e808f001c02483cf18f900e600f80130e1200960128049007100ee04c8c4c807302a401ac00703ce002c29e4013802602ea013c00704fa1bc420a85b718a200847f683ab06aa43fc7938b672125004e0098039003d004e0138013000e240421285891161009e0138011006a198a01cc013045a02a2009c013032e23fa018c0090565009e05d89071202009c01c8055007623d4018818b00a100ee0038047004e00ec10a805a80ab0154480405d800e05c419885950151015600380270072015447a88f7006205c419885ab0b2a3d6a02ac007004e20fc023803b807600e480080f7116202fc2c485c701b100c601d80390c7a23dc07b88b1094e106c3f287e90b12094c4eb82af14fa13bc06c870d01c600c2023c03911e900ee4838901008e00ec5aa8589004e014600388f7116211b42448896808f24045aa8589003e00ec458800709ce02a201dc01f01ca009a01cc907004e00e400389010b12114c4584039804e001c61687ed0f8624042298114805b0d14003402791fe24047c589068037001c0b68e4b030d006624e828c80273e54331400983ea001e00480070026157400c801b019e059c10481a904a232ac0bb81ef018e3b8c18181dc8037002400c8007002604647c0821a8033006c0098009000e02cc1d180191f76053c06740198012001c009801b01661c2402a80490031006e009855d0012001c00d801f058a059c1308209019e093c12885e5195605dc0f780c7001a066477182e30432030486b401b8012001c00f8045003e0024009800700360e8c0678255018e196c01381dd01a63acc2f38fcb071e1b1a013c01f03320024009800700360e8c0678255018e05ac096865b0156067c10c81dd01a63acc2f38fcb0a760e3c2bb8583004d006e24f805c802700240038013014e000400d811903b9006e00d8013014e0024003804700c60e8c01c814e803700240038013000220da009c009000e08e400d802d019e004c063825504a205dc0b381e3007603b42d58c7d0e12291c11d8161200a344c1a9403b803600b40098019019e0024063825102ce09540bb80070b6e01442004013805a0664067812d00363c4401d816704c2017c00980d1001a035461440138026042202fc02d019e002401d81a900be05da01dc02d03ba006c01d822d005a3c44073810e8077006c384802d0012001c00c80c903b900b601d802d1c5100ee00d8009000e00ec63a80c5001200ec63a805f8036001c00c82750b6e06b201dc02d119e006c01d822d1c6500ee00d8709005a233c46e80190076139427884b919d100ee01688d5003623740cd8f111f9a12747588b28805b006c788800904b200e408c802d114a22ac0048039023200b438481e3000e08e401d80ed04460bbc4e8403b8012096401c8119005a227438480191146161402f803b09ca13c425c8d8c80bf09646f1818e807720144298566805b1c240f18009000e3e141eb8163200a10345c18535005a3d3a00dc009000e007c067801b018e09440b3816b015a04b401d89f703ba) (ReplayFast.packedGroup 6 0x5c029c0050151013e0378b56802f005c02781bf000a004c0008f6700871f9c51385430309005e02781bf008600147b387e70fca289c4eb8543129e005c4aa40438026010c05e8063003d013e02780130846031403e809b00a5015600289551e3e021c0524027856a198c24e87e70102110200bc25b1221002e26084c50166015401f4007819e002c0588423053201e2002c013004e00143468017003e1bc42088627082a001c5448a47015e057c29a81130139001e033800681c70c54003400b8016001a070d007000d037637d800681b70e5400340d99b0a001a06ac83f000d012e025800681a7138c00340cf8b76001a066cbd9000d032e6a380068117022c00340c99a6e001a062cbbd000d030e79f8006817f397c00340bd9d2a001a05dd027000d02d681d800681673e7c00340b19da2001a057cdb3000d029e6d380068143342c003409d9f0e001a04dcc67000d02665e68006812f2cc4003409584c6001a048c09b000d023e0f38006811b084c0034083841e001a03ec1e9000d01d615f800680df0adc00340658592001a02ac173000d013e13b800680870994003403784fa001a015c279000d009e00286b30026007c01089c30312000400b802712e618f40e783f4804f0014013801e8043001c20886290de21a340f480991b8e3aec72f90271e7e38f43688a0c800b00840028311029900a62b48029035615ec5a38249008500a60038569148e0b040474021800e001400b80130c7a1094188801f082a00a401b8021118a2464494895b08362e5c0c84021800e004c002801f082a00dc0148009062210940158020806f001c00485a9084a07a429b805708b22a246d9803f012a013c42f8e73006e01543f18f870c5e01f202ac0070a6e2a246d98e350c4a3e1a01bc0071b662f4a015c01712e6315c01b805508be00ac0988930805718f43f387e513ee275c015405598ae0b9481e8589115d00de45a8589124500860038029000a109400b8013001225cc188863d0cc61f9c3f289d71aca0082015c4ef043e0a12014c007002600141888425002e18f4014802b1386256c4628919039e0642015c007006e004c002801f005210542128017001225cc2d48311005640c42c48131116900a629b8028806f001c0098005003e10542128017001225cc2d483110cc600ae00387ef0e321f944eb80130ad2005c4b9800503d20a6c20182e5021a3bf427285db094a291c30b81cd027e0c7c1548af28053001c2b485a9151233146d9808f007d002600380cb151200da002c0090056005c032800500ea00a441187e70c7a020a015c0170012019400280750052208c3f289d7026e004c01a802b00c20a1c4e081328057004c01a80170012019400280750052208c3f289d7026e04ec4f68287007a00aa00cc0070972107c6e34009800a005c004808d12e6006402a83d11252129c0504055802e25cc02a81bf012e0ad202ac973094e090c45a892111c6246c41182e5201500660028017011a00640038099000a005c0468973003e105400981e90b3a01bc6aa80911c96397c30b861d037e32ac294851d00aa03c470482e302890246003809903d2075c6e3817d1b6618a431781c4803325cc1fa87e713ee0064016408d8012007c0028013007a01847a58017011a39d431e8091080640c41fa8253055e1f9c3f687e50f86275c27781231ee5023673a84a7048612a404680d912450186003832d0b7606dc16080608013004c01a801f000a02747a5801712e6004c01a829b012e0024050c1bf0569025e04b845f1cfd025e45a858b1241002624e8013006a005c20182e5082a30b43f387e50fde289c4fb89d7131e1c6408684e50a5a051c1908695012e0024755409d802600d400280170122100c01e809d1e9500f601e8006813b39d41fa87e70fda1f9451389f70f86275c81881bf04de207c04b82e7050900f62ce865b001600f2004c009167a042c31e8abd1ada0aca01ec0a10606142201ac0070ad2026420f8dc7088e1314260836f045d008648488e305ca00f2002c007002607a400f804b006a3d2c003801303d2012c2db841500420eac6288355150e001c2db827d004243fc82d803f082a0eac1ec8c5106aa0014273801303d2012c00b809d0806314c14d819d185a14b417286170fde051c0e690c2812f150c490409398a601aa01ac007000a004c0f4804b029600d202dc859000d00f64e0891a802f001c00982110cd2007a009c05b0026005c0498091000e004c01e82390ab100f600980170126024400380130126005c01e40938026005c04b8093013a06940034093800e004c00b80930481025e003801f03ce012c7b640359246161449040178026005c1f48007002e00d4300801e80bf063c233813280a7052400f403d820225ca01dc01f099600b200bc03b002e017a01dc03b002e02a201dc00703ce007c00982390846319c2ba803d029100162cf803b000900d6009803500a603a2044c00702c641d401f87e3012a035a038c5930e1201c420985cd0c2501c6003859300ae41d459786410c5638d2029c053006a01c2029c03500a6004c11c801f014e34540448007002a06fc0248c7d05b60aa475383db0bb632ac3f880970765029e003870903c6167c7c2877f1d4e104c1ea90791956050c81f409794ba092a044c1df049a063a01ac013006a))) (q (ReplayFast.packedGroup 5 0xc088802700660b8c1808b4900e620142bd8120806702bc2b4809701de02ec01f4027882a16a42e684bb06f600ec04983a0803f0014005801703323c44013800d000a01bc2b4801f023a05aa005c017003616a41be80430015009e00280030331007e002801300fa03442568aab1d51006e002811f0332006c278841d01bd006e0028013023e02b40558199004e034401981770b0e007c00d828d0ff62bfc228857e803f013c00f8c388067009c01980a8809f004c25984b50a2d00ce00280ad002e009c0cc85b7006609d4628831309fa0d54543806a8067001417e402780a2005c01a8192803f13e427b87248037001400981991e22000c5944017800a0772009c12d000b009c0198005050200cc009804f000a02a400d8005037e005c1e880230066007c0798367005a12745b887fb1c020612027c189003d006e002801b015101061488726803700cc00b8583002601f400f84151aaa010401684cf003601e2020c013015e01d426580688067001401980a8807714e40204033806600ea005c41f0015010e04880d3148e032201dc017000a06142c281a0802f005c0998043002f0014054804f002600ec0008017000a016402940178026005c01d8001000a1a34008807d01c6024402a806d01390156346807d053d014e00b8013055202bc129837f093a336a027c01300b600ee00b8005002601f402982390076013c06e8c6500aa1ab2027c03b00a6005c0278017000a1ab402c85ab00b9013e11c8005002601f4037809901063194050804f1b6e18947ec80e08077014c00b800500be014c11c8017000a004c03e80990136319401d80da80bf1ab406a805880ab004c03780050cb6025405080d910ba2842029c005002e0a0402980051f5d014e33187ed0f86014c4918abb1251014e0198016809f004c0378005013e0362005c00b0891010e0028076802f005c013c00500bd005e00281850026005c0df8001000a009c5548f6680630bcc0514017800a02a40df8027000a005c3568663056a1f9c3f28a2713ee1fc40858043095200c4246804f154e2552021c051004e001400b86ad0cc61f9c6f1823c802f06fc0138043002d013e4eb8282808700140178059056a12740164027800a02a403f8017804e06fc00b800500260004632804307e9009e029804f037e005c00280670d5a01540138e8d0342119c03188aa80f3032c0464067809e06fc00b8005003e06840c28067004e018c7b08e8c80cf00140118239010a3192031c027185a3a343f284f12175013e029841f037e005c002804f0d5a009c0c2404f883e004c2b481bf002e00140278c6500a2001401383c4802f) (q (ReplayFast.packedGroup 4 0x19465589fd0765002e003802b082a20ac7e68c4900e5001e0888001800634e400280010006049c0034001800a002c00d812f0032059c0cc8001018e047c8338d488037001400980190016001c00b807d0332000405580030b3a00bc20a8023023e08641d584f1005a1274725843f1652030c05f8ae880330144003400b800e00e40014007832600060028013000e00440068017004200040b584a1038d001e002800b02ce066400381770036006400b8061025e047c3c18d488037004c00281990016059c0b5801b094213a400e812f067a381200ec017007a000a00dc035002d001e00280130846001c00c804b02d20034047849d038d001e0098005006e002c0cc8003002e001c0538bb104d20aa4060833d21ad002e00280b503b9000e0028003023e080c0058013000a004406884a7083a003405b8b3d0025002e002801d03ba006c00184110d1a01f4378800b082a19b4057876f1e4e059429983091e4a0a9a00ec0050006006c01081dc8037004c0028003001a00440b584a1038e001402280028017000c02d801680070014009800b00060344788800d0039000e00980050016006c0cc8f11001a000c026822d02d5002e00280ad023e002c0688419003e009c0028013033209a47114027800a004c00d8f11002e15a4005800d0332) (ReplayFast.packedGroup 3 0x28003000e049c0098005001e000406880110332047c0ee800b001a13ac134800901510046003800b0006164c02b8029002d003e002800101a2047c1cc800f000e1c24001800b002a164c02b85370056058c03885e7195602242e6818d08262d1c29883750282022c06b400f800e1c2401280028017004c002800f0002034400584a700f5003e000801d0151002e00080a9000a000408f80110432002c00e800f000a004c0688419008d003e00280130002034408f84190022086425984b50172123400281670332010412b400b800a002c00380030b3a006401180cd001e00c40ee4019800e000c02482db18fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458783 : (runProg 6 (evenMask 217) (s2458783,get4 s2458783 0) p2458783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h44 h53 h58 h64 h100 h107 h120 h122
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458783 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1295 u18 18) u58 58),Z2005,(R u120 Z2895 120)⟩,⟨⟨Z433,Z4003,Z433,Z433⟩,Z1417,Z2301,(R u57 Z3117 57)⟩,⟨⟨(R u6 Z644 6),(R Z4084 u29 29),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1571,Z2412,Z3306⟩,⟨Z933,Z1744,Z2646,Z3619⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3918,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1353,(R u121 Z2098 121),(R u57 Z2921 57)⟩,⟨⟨Z472,Z4024,Z472,Z472⟩,Z1477,Z2332,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z682,Z4116,Z682,Z682⟩,(R Z1610 u64 64),Z2469,Z3355⟩,⟨Z988,(R (R u100 Z1846 100) u108 108),(R u100 Z2681 100),Z3737⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3954,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1379,(R (R Z2164 u108 108) u122 122),(R u57 Z3002 57)⟩,⟨⟨Z529,Z4045,Z529,Z529⟩,Z1513,Z2360,(R Z3236 u64 64)⟩,⟨⟨(R u71 Z730 71),Z4138,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1628,(R (R Z2562 u49 49) u58 58),Z3425⟩,⟨(R u71 Z1144 71),(R u6 Z1914 6),Z2753,Z3787⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3985,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1395,(R u44 Z2227 44),(R u44 Z3072 44)⟩,⟨⟨Z584,Z4064,Z584,Z584⟩,Z1533,Z2380,Z3263⟩,⟨⟨Z781,Z4167,Z781,Z781⟩,(R u65 Z1684 65),(R (R Z2616 u19 19) u49 49),Z3570⟩,⟨(R u120 Z1204 120),(R u7 Z1967 7),(R u53 Z2820 53),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1309,(R u100 Z2042 100),(R u120 Z2901 120)⟩,⟨⟨Z448,Z4011,Z448,Z448⟩,Z1421,Z2306,(R u121 Z3138 121)⟩,⟨⟨(R u6 Z651 6),Z4091,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1576,Z2424,(R u120 Z3310 120)⟩,⟨(R Z950 u81 81),(R u100 Z1773 100),Z2656,Z3642⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3926,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1365,Z2117,(R u121 Z2937 121)⟩,⟨⟨Z493,Z4030,Z493,Z493⟩,Z1481,Z2337,(R Z3205 u122 122)⟩,⟨⟨(R u7 Z700 7),Z4122,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1614,Z2477,Z3376⟩,⟨Z1000,(R (R u100 Z1850 100) u108 108),(R u120 (R u100 Z2685 100) 120),Z3757⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3964,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1383,(R Z2168 u122 122),(R u57 Z3012 57)⟩,⟨⟨Z555,(R Z4049 u29 29),Z555,Z555⟩,Z1518,Z2365,Z3245⟩,⟨⟨Z745,Z4144,Z745,Z745⟩,Z1634,(R (R (R Z2566 u18 18) u49 49) u58 58),Z3509⟩,⟨(R u71 Z1156 71),(R u6 Z1925 6),Z2770,Z3794⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3989,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1405,(R u44 Z2235 44),Z3096⟩,⟨⟨Z610,Z4069,Z610,Z610⟩,Z1553,Z2385,Z3294⟩,⟨Z789,Z1710,Z2624,Z3577⟩,⟨(R u121 Z1249 121),(R u7 Z1977 7),(R u120 Z2839 120),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3901,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1319 u122 122),(R u120 (R u100 Z2049 100) 120),(R u120 Z2905 120)⟩,⟨⟨Z454,Z4015,Z454,Z454⟩,Z1425,Z2323,(R Z3155 u117 117)⟩,⟨⟨(R u70 Z667 70),Z4095,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1582,(R Z2433 u107 107),Z3331⟩,⟨(R (R Z974 u18 18) u19 19),(R Z1798 u107 107),(R (R Z2673 u36 36) u56 56),Z3710⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3938,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1371,Z2126,(R u121 Z2941 121)⟩,⟨⟨Z506,(R Z4034 u29 29),Z506,Z506⟩,Z1500,Z2345,(R Z3210 u122 122)⟩,⟨⟨(R u71 Z714 71),(R Z4126 u107 107),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1620,Z2485,Z3384⟩,⟨(R u70 Z1095 70),(R u53 Z1866 53),(R u100 Z2689 100),Z3763⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3976,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1387,(R u44 Z2175 44),(R u121 Z3026 121)⟩,⟨⟨Z570,Z4054,Z570,Z570⟩,Z1523,Z2369,Z3255⟩,⟨⟨Z758,Z4150,Z758,Z758⟩,Z1638,Z2586,Z3545⟩,⟨(R (R (R Z1187 u22 22) u23 23) u56 56),(R u70 Z1944 70),(R u120 Z2793 120),Z3803⟩⟩,⟨⟨⟨(R u65 Z403 65),(R Z3995 u107 107),(R u65 Z403 65),(R u65 Z403 65)⟩,Z1409,(R u44 (R Z2245 u36 36) 44),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z618,Z4075,Z618,Z618⟩,Z1562,Z2394,(R u120 Z3298 120)⟩,⟨Z886,(R u100 Z1722 100),Z2637,Z3602⟩,⟨(R u121 Z1261 121),(R u71 Z1993 71),Z2850,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3908,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1344 u19 19) u25 25),(R u57 Z2067 57),(R u120 Z2909 120)⟩,⟨⟨Z463,Z4019,Z463,Z463⟩,Z1458,Z2327,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4101,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1586,(R Z2459 u64 64),Z3339⟩,⟨Z979,(R u100 Z1832 100),Z2677,Z3722⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3946,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1375,(R Z2142 u58 58),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z525 u107 107),Z4039,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1509,Z2356,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z723 71),Z4132,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1624,(R u121 Z2522 121),Z3390⟩,⟨(R u70 Z1102 70),(R (R Z1901 u69 69) u117 117),(R u100 Z2693 100),Z3780⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3981,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1391,Z2185,(R u121 Z3038 121)⟩,⟨⟨(R Z577 u108 108),Z4060,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1529,Z2376,Z3259⟩,⟨⟨Z772,Z4156,Z772,Z772⟩,(R u65 Z1676 65),(R Z2592 u122 122),Z3564⟩,⟨(R u120 Z1196 120),(R u70 Z1950 70),(R Z2804 u117 117),Z3833⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3999,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1413,Z2287,(R u57 Z3106 57)⟩,⟨⟨(R Z627 u69 69),(R (R Z4080 u29 29) u107 107),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1566,Z2401,Z3302⟩,⟨(R Z895 u81 81),(R u100 Z1730 100),Z2642,Z3613⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),(R u71 Z2000 71),(R u120 Z2888 120),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1297,Z2011,(R u120 Z2896 120)⟩,⟨⟨Z437,Z4004,Z437,Z437⟩,Z1418,Z2302,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u6 Z647 6),(R Z4087 u29 29),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1572,Z2416,(R u120 Z3307 120)⟩,⟨Z942,Z1746,Z2647,Z3620⟩⟩,⟨⟨⟨Z188,(R Z3920 u107 107),Z188,Z188⟩,Z1354,(R u121 Z2100 121),(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58)⟩,⟨⟨Z473,Z4025,Z473,Z473⟩,(R Z1478 u85 85),Z2333,Z3193⟩,⟨⟨Z686,Z4117,Z686,Z686⟩,(R Z1611 u64 64),Z2470,Z3372⟩,⟨Z994,(R (R u100 Z1847 100) u108 108),Z2682,Z3739⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3958,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1380,(R Z2165 u108 108),(R u57 Z3003 57)⟩,⟨⟨(R u44 Z531 44),Z4046,(R u44 Z531 44),(R u44 Z531 44)⟩,Z1514,Z2361,Z3237⟩,⟨⟨(R u71 Z732 71),Z4139,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1629,(R (R (R Z2563 u18 18) u49 49) u58 58),Z3446⟩,⟨(R u71 Z1146 71),(R u6 Z1915 6),(R u53 Z2758 53),Z3789⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3986,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1402,(R u44 Z2229 44),(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z4066,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1534,Z2381,Z3291⟩,⟨Z784,(R u65 Z1685 65),(R (R Z2618 u19 19) u49 49),Z3572⟩,⟨(R u120 Z1207 120),(R u7 Z1968 7),Z2823,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3885,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1312,(R u120 (R u100 Z2043 100) 120),(R u120 Z2902 120)⟩,⟨⟨Z450,Z4012,Z450,Z450⟩,Z1422,Z2311,(R u121 Z3143 121)⟩,⟨⟨(R u6 Z653 6),(R Z4092 u107 107),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1578,(R Z2429 u107 107),Z3313⟩,⟨Z951,(R u100 Z1775 100),Z2662,Z3689⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3928,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1368,(R u44 Z2118 44),(R u121 Z2938 121)⟩,⟨⟨(R (R Z496 u3 3) u9 9),Z4031,(R (R Z496 u3 3) u9 9),(R (R Z496 u3 3) u9 9)⟩,Z1493,Z2339,(R Z3206 u122 122)⟩,⟨⟨(R u7 Z703 7),(R Z4123 u107 107),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1616,(R Z2482 u108 108),Z3378⟩,⟨Z1001,(R (R u100 Z1851 100) u108 108),(R u120 Z2686 120),Z3758⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3966,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1384,(R (R Z2169 u108 108) u122 122),(R u57 Z3013 57)⟩,⟨⟨Z559,Z4050,Z559,Z559⟩,Z1519,Z2366,Z3246⟩,⟨⟨Z749,Z4145,Z749,Z749⟩,Z1635,Z2570,Z3510⟩,⟨(R Z1158 u85 85),(R u70 Z1938 70),(R u120 Z2790 120),Z3795⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3990,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1406,(R u44 Z2236 44),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z612,Z4070,Z612,Z612⟩,(R (R Z1555 u23 23) u29 29),Z2388,(R u120 Z3295 120)⟩,⟨Z791,(R (R (R Z1715 u2 2) u33 33) u36 36),Z2632,Z3578⟩,⟨(R u121 Z1252 121),(R u7 Z1978 7),(R u120 Z2840 120),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3902,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1320 u122 122),(R u120 Z2051 120),(R u120 Z2906 120)⟩,⟨⟨Z457,Z4016,Z457,Z457⟩,Z1426,Z2324,Z3158⟩,⟨⟨(R u70 Z668 70),Z4096,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1583,(R Z2434 u107 107),Z3333⟩,⟨(R (R Z975 u18 18) u19 19),(R u100 Z1826 100),(R u120 Z2674 120),Z3713⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3941,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1372,(R u44 Z2128 44),(R u121 Z2942 121)⟩,⟨⟨Z512,Z4035,Z512,Z512⟩,(R (R Z1502 u22 22) u29 29),Z2346,Z3211⟩,⟨⟨(R u71 Z717 71),(R Z4129 u107 107),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1621,(R Z2486 u108 108),Z3385⟩,⟨(R u70 Z1097 70),Z1880,(R u120 (R u100 Z2690 100) 120),Z3775⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3978,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1388,(R u44 Z2177 44),(R u121 Z3027 121)⟩,⟨⟨Z574,Z4055,Z574,Z574⟩,Z1525,Z2371,Z3256⟩,⟨⟨Z761,Z4151,Z761,Z761⟩,Z1639,(R Z2588 u122 122),Z3546⟩,⟨Z1191,(R u70 Z1946 70),(R u120 Z2794 120),Z3806⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z3996 u107 107),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1410,Z2276,(R Z3103 u108 108)⟩,⟨⟨Z619,Z4076,Z619,Z619⟩,Z1563,Z2396,(R u120 Z3299 120)⟩,⟨Z889,Z1724,Z2639,Z3603⟩,⟨(R Z1263 u81 81),(R u71 Z1994 71),(R Z2858 u117 117),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3910,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1345 u25 25),(R u57 Z2070 57),(R u120 Z2910 120)⟩,⟨⟨Z466,Z4021,Z466,Z466⟩,Z1466,Z2328,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u70 Z676 70),(R Z4113 u107 107),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1587,Z2463,Z3341⟩,⟨Z982,(R u100 Z1837 100),(R u120 Z2678 120),Z3725⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3948,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1376,Z2148,Z2999⟩,⟨⟨(R Z526 u107 107),Z4040,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1510,Z2357,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z726 71),Z4133,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1625,(R u121 Z2528 121),Z3412⟩,⟨(R u70 Z1103 70),(R (R Z1902 u69 69) u117 117),(R u53 Z2702 53),Z3783⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3982,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1392,Z2196,(R u121 Z3040 121)⟩,⟨⟨(R Z578 u108 108),Z4061,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1530,Z2377,Z3260⟩,⟨⟨Z775,Z4157,Z775,Z775⟩,(R u65 Z1679 65),(R Z2593 u122 122),Z3566⟩,⟨(R u120 Z1198 120),(R u70 Z1951 70),Z2806,Z3835⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4000,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1414,Z2297,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z628 u69 69),(R Z4081 u29 29),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1567,Z2404,Z3303⟩,⟨(R Z896 u81 81),(R u100 Z1731 100),Z2643,Z3614⟩,⟨(R (R Z1292 u25 25) u58 58),(R u71 Z2002 71),(R u120 Z2889 120),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1306,(R (R Z2034 u36 36) u56 56),(R u120 Z2899 120)⟩,⟨⟨Z440,Z4009,Z440,Z440⟩,Z1419,Z2304,(R u121 Z3132 121)⟩,⟨⟨(R u6 Z648 6),(R Z4088 u29 29),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1573,Z2418,(R u120 Z3308 120)⟩,⟨(R Z945 u81 81),Z1763,Z2649,Z3635⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3922,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1356,(R u121 Z2107 121),(R u121 Z2935 121)⟩,⟨⟨Z474,Z4026,Z474,Z474⟩,(R Z1479 u85 85),Z2334,Z3198⟩,⟨⟨(R u7 Z694 7),Z4120,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1612 u64 64),Z2475,Z3373⟩,⟨Z998,(R u100 Z1848 100),(R u100 Z2683 100),Z3746⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R Z3960 u107 107),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1381,(R (R Z2166 u108 108) u122 122),(R u57 Z3010 57)⟩,⟨⟨(R u44 Z540 44),Z4047,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1516,Z2362,Z3242⟩,⟨⟨Z735,Z4140,Z735,Z735⟩,Z1630,(R (R Z2564 u18 18) u49 49),Z3469⟩,⟨(R u71 Z1153 71),(R u6 Z1923 6),(R u53 Z2759 53),Z3792⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3987 u29 29),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1403,(R u44 Z2230 44),Z3085⟩,⟨⟨Z607,(R Z4067 u107 107),Z607,Z607⟩,Z1541,Z2382,(R u120 Z3292 120)⟩,⟨Z786,Z1687,(R (R Z2620 u19 19) u49 49),Z3574⟩,⟨Z1210,(R u7 Z1974 7),(R u120 Z2837 120),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3886,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1317 u122 122),(R u120 Z2045 120),(R u120 Z2903 120)⟩,⟨⟨Z451,Z4013,Z451,Z451⟩,Z1423,Z2312,(R u121 Z3144 121)⟩,⟨⟨(R u70 Z661 70),Z4093,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1579,(R Z2430 u107 107),Z3320⟩,⟨(R (R Z972 u18 18) u19 19),(R u100 Z1778 100),(R (R Z2668 u36 36) u56 56),Z3690⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3934,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1369,(R u44 Z2119 44),(R u121 Z2939 121)⟩,⟨⟨Z501,Z4032,Z501,Z501⟩,Z1494,Z2341,(R Z3207 u122 122)⟩,⟨⟨(R u7 Z704 7),(R Z4124 u107 107),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1618,(R Z2483 u108 108),Z3380⟩,⟨Z1002,Z1852,(R u100 Z2687 100),Z3759⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3968,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1385,(R u44 Z2171 44),(R u57 Z3014 57)⟩,⟨⟨Z565,Z4052,Z565,Z565⟩,Z1520,Z2367,Z3247⟩,⟨⟨Z751,Z4146,Z751,Z751⟩,Z1636,Z2573,Z3512⟩,⟨Z1163,(R u70 Z1940 70),(R u120 Z2791 120),Z3799⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3993,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1407,(R u44 Z2239 44),(R Z3100 u122 122)⟩,⟨⟨Z613,Z4071,Z613,Z613⟩,(R (R Z1560 u23 23) u29 29),Z2390,Z3296⟩,⟨Z882,(R u100 Z1720 100),Z2633,Z3579⟩,⟨(R u121 Z1255 121),(R u71 Z1988 71),(R u120 Z2841 120),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3904,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1321 u122 122),(R u120 (R u100 Z2054 100) 120),(R u120 Z2907 120)⟩,⟨⟨Z459,Z4017,Z459,Z459⟩,Z1427,Z2325,Z3178⟩,⟨⟨(R u70 Z670 70),Z4099,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1584,Z2435,Z3335⟩,⟨(R Z977 u18 18),(R u100 Z1828 100),Z2675,Z3716⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3942,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1373,(R u44 Z2130 44),(R u121 Z2943 121)⟩,⟨⟨(R Z522 u107 107),Z4037,(R Z522 u107 107),(R Z522 u107 107)⟩,(R (R Z1505 u22 22) u29 29),Z2348,Z3229⟩,⟨⟨(R u71 Z720 71),(R Z4130 u107 107),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1622,(R Z2487 u108 108),Z3386⟩,⟨(R u70 Z1099 70),Z1883,(R u120 Z2691 120),Z3776⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3979,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1389,(R u44 Z2179 44),(R u121 Z3029 121)⟩,⟨⟨(R Z575 u108 108),Z4056,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1526,Z2372,Z3257⟩,⟨⟨Z769,Z4152,Z769,Z769⟩,(R u65 Z1670 65),(R Z2589 u122 122),Z3550⟩,⟨(R u120 Z1193 120),(R u70 Z1947 70),Z2796,Z3823⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3997,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1411,Z2278,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z622,(R Z4077 u29 29),Z622,Z622⟩,Z1564,Z2398,Z3300⟩,⟨(R Z892 u81 81),Z1725,Z2640,Z3610⟩,⟨Z1269,(R u71 Z1997 71),(R u120 Z2886 120),Z3873⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3912 u29 29),Z141,Z141⟩,(R (R Z1346 u19 19) u25 25),(R u57 Z2076 57),(R u120 Z2911 120)⟩,⟨⟨Z468,(R Z4022 u107 107),Z468,Z468⟩,(R Z1475 u85 85),Z2329,(R Z3182 u64 64)⟩,⟨⟨(R u70 Z677 70),Z4114,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1589,Z2464,Z3351⟩,⟨Z985,(R u100 Z1838 100),(R u120 (R u100 Z2679 100) 120),Z3733⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3950,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1377,Z2152,(R u57 Z3000 57)⟩,⟨⟨Z527,Z4041,Z527,Z527⟩,Z1511,Z2358,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z727 71),Z4134,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1626,(R (R Z2537 u81 81) u117 117),Z3415⟩,⟨(R Z1105 u85 85),(R (R Z1903 u69 69) u117 117),(R u53 Z2703 53),Z3784⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3983,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1393,(R u44 Z2224 44),(R Z3050 u107 107)⟩,⟨⟨(R Z579 u108 108),Z4062,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1531,Z2378,Z3261⟩,⟨⟨Z777,Z4165,Z777,Z777⟩,(R u65 Z1681 65),Z2594,Z3568⟩,⟨Z1200,Z1952,(R u53 Z2817 53),Z3837⟩⟩,⟨⟨⟨Z417,Z4001,Z417,Z417⟩,Z1415,Z2299,(R u57 Z3111 57)⟩,⟨⟨Z633,(R Z4082 u29 29),Z633,Z633⟩,Z1569,Z2410,(R u120 Z3304 120)⟩,⟨Z929,(R u100 Z1733 100),Z2644,Z3615⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),(R u71 Z2003 71),(R u120 Z2890 120),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1307,(R u100 Z2038 100),(R u120 Z2900 120)⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z4010,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1420,Z2305,(R u121 Z3137 121)⟩,⟨⟨(R u6 Z650 6),(R Z4089 u29 29),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1575,Z2422,Z3309⟩,⟨(R Z947 u81 81),(R (R (R Z1768 u3 3) u33 33) u36 36),Z2651,Z3641⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3924,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1360,(R u121 Z2109 121),(R u121 Z2936 121)⟩,⟨⟨Z484,Z4029,Z484,Z484⟩,(R Z1480 u85 85),Z2335,Z3199⟩,⟨⟨(R u7 Z695 7),Z4121,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1613 u64 64),Z2476,Z3375⟩,⟨Z999,(R (R u100 Z1849 100) u108 108),(R u120 Z2684 120),Z3756⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3962,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1382,(R (R Z2167 u108 108) u122 122),(R u57 Z3011 57)⟩,⟨⟨Z554,Z4048,Z554,Z554⟩,Z1517,Z2363,Z3243⟩,⟨⟨Z739,Z4141,Z739,Z739⟩,Z1633,(R (R (R Z2565 u18 18) u49 49) u58 58),Z3470⟩,⟨(R u71 Z1155 71),(R u6 Z1924 6),(R u53 Z2761 53),Z3793⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3988 u29 29),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1404,(R u44 Z2233 44),Z3087⟩,⟨⟨Z609,Z4068,Z609,Z609⟩,Z1544,Z2383,Z3293⟩,⟨Z787,Z1693,Z2623,Z3575⟩,⟨(R u121 Z1246 121),(R u7 Z1976 7),(R u120 Z2838 120),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3898,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1318 u122 122),(R u100 Z2048 100),(R u120 Z2904 120)⟩,⟨⟨Z453,Z4014,Z453,Z453⟩,Z1424,Z2318,(R u121 Z3150 121)⟩,⟨⟨(R u70 Z664 70),Z4094,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1581,(R Z2431 u107 107),Z3328⟩,⟨(R (R Z973 u18 18) u19 19),Z1784,(R (R Z2672 u36 36) u56 56),Z3696⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3936,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1370,(R u44 Z2121 44),(R u121 Z2940 121)⟩,⟨⟨Z503,Z4033,Z503,Z503⟩,Z1497,Z2343,(R Z3209 u122 122)⟩,⟨⟨(R u7 Z706 7),(R Z4125 u107 107),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1619,(R Z2484 u108 108),Z3382⟩,⟨Z1003,(R u53 Z1860 53),Z2688,Z3762⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3974,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1386,(R u44 Z2172 44),(R u57 Z3015 57)⟩,⟨⟨Z567,(R Z4053 u107 107),Z567,Z567⟩,Z1522,Z2368,Z3252⟩,⟨⟨Z755,Z4147,Z755,Z755⟩,Z1637,Z2583,Z3515⟩,⟨(R (R (R Z1186 u22 22) u23 23) u56 56),(R u70 Z1941 70),(R u120 Z2792 120),Z3801⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3994,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1408,(R u44 Z2242 44),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z616,Z4074,Z616,Z616⟩,Z1561,Z2392,Z3297⟩,⟨Z884,(R u100 Z1721 100),Z2636,Z3598⟩,⟨(R u121 Z1258 121),(R u71 Z1991 71),Z2849,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3906,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1322,Z2064,(R u120 Z2908 120)⟩,⟨⟨Z460,(R Z4018 u29 29),Z460,Z460⟩,Z1457,Z2326,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4100,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1585,(R u44 Z2436 44),Z3337⟩,⟨Z978,(R u100 Z1829 100),(R u100 Z2676 100),Z3719⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3944,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1374,(R u44 Z2132 44),(R u121 Z2944 121)⟩,⟨⟨(R Z524 u107 107),(R Z4038 u107 107),(R Z524 u107 107),(R Z524 u107 107)⟩,Z1508,Z2351,Z3231⟩,⟨⟨(R u71 Z721 71),(R Z4131 u107 107),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1623,(R u121 Z2516 121),Z3388⟩,⟨(R u70 Z1100 70),Z1889,(R u120 (R u100 Z2692 100) 120),Z3778⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3980,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1390,Z2183,(R u121 Z3036 121)⟩,⟨⟨(R Z576 u108 108),Z4057,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1528,Z2374,Z3258⟩,⟨⟨Z771,Z4155,Z771,Z771⟩,(R u65 Z1673 65),(R Z2591 u122 122),Z3563⟩,⟨Z1194,(R u70 Z1949 70),Z2797,Z3830⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3998,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1412,Z2281,Z3105⟩,⟨⟨Z625,(R Z4079 u29 29),Z625,Z625⟩,Z1565,Z2399,(R u120 Z3301 120)⟩,⟨(R Z894 u81 81),Z1727,Z2641,Z3611⟩,⟨(R (R Z1290 u18 18) u25 25),(R u71 Z1999 71),(R u120 Z2887 120),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3914,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,(R Z1347 u19 19),(R u121 Z2096 121),(R u57 Z2919 57)⟩,⟨⟨Z469,Z4023,Z469,Z469⟩,(R Z1476 u85 85),Z2330,(R Z3183 u58 58)⟩,⟨⟨(R u70 Z679 70),Z4115,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1609 u64 64),Z2465,Z3353⟩,⟨Z986,(R u100 Z1841 100),(R u120 Z2680 120),Z3735⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3952 u29 29),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1378,Z2161,(R u57 Z3001 57)⟩,⟨⟨Z528,Z4042,Z528,Z528⟩,Z1512,Z2359,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z729 71),Z4137,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1627,Z2541,Z3417⟩,⟨(R u71 Z1142 71),(R u6 Z1912 6),(R u53 (R Z2721 u49 49) 53),Z3786⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3984,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1394,(R u44 Z2226 44),Z3052⟩,⟨⟨Z580,(R Z4063 u29 29),Z580,Z580⟩,Z1532,Z2379,Z3262⟩,⟨⟨Z778,Z4166,Z778,Z778⟩,(R u65 Z1682 65),(R Z2615 u49 49),Z3569⟩,⟨(R u120 Z1202 120),Z1958,(R u53 Z2818 53),Z3839⟩⟩,⟨⟨⟨Z421,Z4002,Z421,Z421⟩,Z1416,Z2300,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u6 Z635 6),(R Z4083 u29 29),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1570,Z2411,(R u120 Z3305 120)⟩,⟨Z931,Z1736,Z2645,Z3616⟩,⟨(R (R (R Z1294 u18 18) u25 25) u58 58),(R u71 Z2004 71),(R u120 Z2893 120),Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458783 ok2458783)
