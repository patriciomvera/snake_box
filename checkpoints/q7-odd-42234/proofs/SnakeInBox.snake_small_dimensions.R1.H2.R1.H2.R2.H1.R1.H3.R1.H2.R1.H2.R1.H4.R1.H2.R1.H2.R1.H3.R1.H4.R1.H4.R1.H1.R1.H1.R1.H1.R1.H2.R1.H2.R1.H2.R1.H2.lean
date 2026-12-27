import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2474016 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 1187973) (lf 548883) (lf 548883)) (lf 3288719399) (lf 7315529805) (lf 62129856929839)) (node (node (lf 1450129) (lf 11275477032) (lf 1450129) (lf 1450129)) (lf 66524816023607) (lf 120960776315028) (lf 69826438225983)) (node (node (lf 50031738707987) (lf 12080414772) (lf 50031738707987) (lf 50031738707987)) (lf 68723839311901) (lf 53332555767885) (lf 3162391)) (node (node (lf 2617548835) (lf 15033253984) (lf 2617548835) (lf 2617548835)) (lf 9445602264933595545760) (lf 141302345474265) (lf 3391829))) (node (node (node (lf 319495) (lf 819205) (lf 319495) (lf 319495)) (lf 62126769446959) (lf 5436465227) (lf 111225344864161882050265136)) (node (node (lf 46732801155093) (lf 819217) (lf 46732801155093) (lf 46732801155093)) (lf 101717107974313) (lf 53332287332377) (lf 70926889525345)) (node (node (lf 4093878293) (lf 138550679928886) (lf 4093878293) (lf 4093878293)) (lf 139101174472877) (lf 139103053766813) (lf 3457321)) (node (node (lf 11745435815) (lf 16107159664) (lf 11745435815) (lf 11745435815)) (lf 55531042086981) (lf 13134568226422339960868) (lf 3490145))) (node (node (node (lf 1286289) (lf 11275395112) (lf 1286289) (lf 1286289)) (lf 8855234388183685070992) (lf 8781650092566125297862) (lf 1040439)) (node (node (lf 1237015) (lf 105563317338136) (lf 1237015) (lf 1237015)) (lf 136902151184553) (lf 14564270233) (lf 141303419248833)) (node (node (lf 2080595991) (lf 123158187999296) (lf 2080595991) (lf 2080595991)) (lf 35738356211743) (lf 53332690034719) (lf 3359035)) (node (lf 828759099802173604) (lf 44535120437257) (lf 13282196226605859799080) (lf 3375473))) (node (node (node (lf 1433745) (lf 15033491552) (lf 1433745) (lf 1433745)) (lf 105015777091751) (lf 132506252353737) (lf 1711438235534327868)) (node (node (lf 84628054252200188107210760) (lf 116559507521576) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 855787295844155546) (lf 52232909840411) (lf 3383707)) (node (node (lf 35736342749209) (lf 119860995244116) (lf 35736342749209) (lf 35736342749209)) (lf 1581121) (lf 53332555735073) (lf 3342661)) (node (lf 3288703013) (lf 972891882211803272) (lf 68726792478765) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 12214255621) (lf 1204359) (lf 1204359)) (lf 11879702695) (lf 14027432139) (lf 69826438324271)) (node (node (lf 1812111379) (lf 12215001142) (lf 1812111379) (lf 1812111379)) (lf 35737953542185) (lf 14967054535) (lf 70927023841393)) (node (node (lf 102814874558611) (lf 138550545711156) (lf 102814874558611) (lf 102814874558611)) (lf 106115557187765) (lf 68725987057693) (lf 3408153)) (node (node (lf 55528894275619) (lf 15033417824) (lf 55528894275619) (lf 55528894275619)) (lf 4765294659) (lf 8302034753247350751392) (lf 3539285))) (node (node (node (lf 1368199) (lf 16107217008) (lf 1368199) (lf 1368199)) (lf 62126769446953) (lf 7449731147) (lf 141303419363565)) (node (node (lf 117108257235091) (lf 16107044881) (lf 117108257235091) (lf 117108257235091)) (lf 106115288719513) (lf 66526963769417) (lf 70926621089857)) (node (node (lf 10805813403) (lf 116560715481146) (lf 10805813403) (lf 10805813403)) (lf 7084401006900703232156) (lf 139103322218701) (lf 3195179)) (node (lf 1384489) (lf 117111747322053) (lf 16040648871) (lf 3391845))) (node (node (node (lf 1417349) (lf 12214919222) (lf 1417349) (lf 1417349)) (lf 1387141674337476644) (lf 62128917192783) (lf 8658034745)) (node (node (lf 10268893331) (lf 123155503644696) (lf 10268893331) (lf 10268893331)) (lf 9150418326558640242840) (lf 123709622493337) (lf 1157561459784024256)) (node (node (lf 10805829787) (lf 136352327729216) (lf 10805829787) (lf 10805829787)) (lf 69823216705591) (lf 69825364451359) (lf 3277117)) (node (lf 828759099802157192) (lf 99135754527523827993837576) (lf 1630363545496281162) (lf 3482023))) (node (node (node (lf 1695879) (lf 1106026) (lf 1695879) (lf 1695879)) (lf 104465954168998) (lf 8855446076609772716176) (lf 141304224653533)) (node (node (lf 101715094462601) (lf 11275157544) (lf 101715094462601) (lf 101715094462601)) (lf 35738222026805) (lf 1558297154224209946) (lf 3244301)) (node (node (lf 53328528777241) (lf 131955623329876) (lf 53328528777241) (lf 53328528777241)) (lf 96718788228421268019740704) (lf 106390194929471084095471648) (lf 3424585)) (node (lf 11879686315) (lf 58829979607107) (lf 68727060930637) (lf 3473789)))) (node (node (node (node (lf 303109) (lf 12885426181) (lf 303109) (lf 303109)) (lf 12819226795) (lf 14027432133) (lf 1974385)) (node (node (lf 84672462880915) (lf 12886089792) (lf 84672462880915) (lf 84672462880915)) (lf 66524279119913) (lf 14899937478) (lf 70927023808609)) (node (node (lf 120409073868947) (lf 109963377180726) (lf 120409073868947) (lf 120409073868947)) (lf 103916399665325) (lf 123709890978005) (lf 3522841)) (node (node (lf 55528894341157) (lf 16912449636) (lf 55528894341157) (lf 55528894341157)) (lf 1613893) (lf 9445746396616225063072) (lf 3490139))) (node (node (node (lf 110512261243017) (lf 16912523388) (lf 110512261243017) (lf 110512261243017)) (lf 132503030849709) (lf 14966989007) (lf 1153054011731837136)) (node (node (lf 117108525703317) (lf 16912449553) (lf 117108525703317) (lf 117108525703317)) (lf 136901614297241) (lf 15101272277) (lf 141304224751841)) (node (node (lf 10805813397) (lf 12483117114) (lf 10805813397) (lf 10805813397)) (lf 9298010295745849426076) (lf 9298167940976811344076) (lf 3309873)) (node (lf 57727649128457) (lf 43435608825923) (lf 62129454227497) (lf 3539301))) (node (node (node (lf 1679533) (lf 12886007872) (lf 1679533) (lf 1679533)) (lf 11363464596172608667668) (lf 101553310987325458780586000) (lf 17181909176)) (node (node (lf 10671546515) (lf 136349643374616) (lf 10671546515) (lf 10671546515)) (lf 34638710399019) (lf 136904298930377) (lf 3219847)) (node (node (lf 10671579287) (lf 119860189937736) (lf 10671579287) (lf 10671579287)) (lf 106115691405487) (lf 14967070927) (lf 3440961)) (node (lf 58827831894059) (lf 114912455614601) (lf 1941613) (lf 3408249))) (node (node (node (lf 927837191354318982) (lf 16644104312) (lf 927837191354318982) (lf 927837191354318982)) (lf 104465886920854) (lf 1531274456747122708) (lf 140754468831420)) (node (node (lf 7969822190145161576596) (lf 11275321384) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33539064504349) (lf 120960977551514) (lf 3162383)) (node (node (lf 123708011454623) (lf 123159932829786) (lf 123708011454623) (lf 123708011454623)) (lf 141300197744829) (lf 123710025212113) (lf 3162443)) (node (lf 11879686309) (lf 13826097355) (lf 110016824881924623227781164) (lf 3383707)))) (node (node (node (node (lf 1351813) (lf 14228168788) (lf 1351813) (lf 1351813)) (lf 16040583343) (lf 15906480325) (lf 62129856913457)) (node (node (lf 46731190509587) (lf 14228267092) (lf 46731190509587) (lf 46731190509587)) (lf 66524816023577) (lf 14899789974) (lf 70927023611969)) (node (node (lf 1286173) (lf 12214632502) (lf 1286173) (lf 1286173)) (lf 139100906021021) (lf 121510733455565) (lf 3522847)) (node (node (lf 98967590576260) (lf 16912449642) (lf 98967590576260) (lf 98967590576260)) (lf 55531042021443) (lf 1603340847951945796) (lf 3375457))) (node (node (node (lf 237585) (lf 1187975) (lf 237585) (lf 237585)) (lf 132503030833321) (lf 16040714443) (lf 1153054011731607728)) (node (node (lf 7822122132367603810436) (lf 92369177608216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101716973658265) (lf 15101272265) (lf 141304224555201)) (node (node (lf 14832345237) (lf 12483280954) (lf 14832345237) (lf 14832345237)) (lf 35738356244527) (lf 9298154428528259072156) (lf 3473717)) (node (lf 89464347826474012186542088) (lf 1646791) (lf 66528037642313) (lf 3441003))) (node (node (node (lf 647185) (lf 14228185172) (lf 647185) (lf 647185)) (lf 101167217803412) (lf 132505178595529) (lf 2072701)) (node (node (lf 1253401) (lf 100066832859176) (lf 1253401) (lf 1253401)) (lf 11584834534455803985946) (lf 9150593986187708924056) (lf 3449251)) (node (node (lf 14966579351) (lf 131954818023496) (lf 14966579351) (lf 14966579351)) (lf 105015911309487) (lf 53332690051153) (lf 3547567)) (node (lf 11678351531) (lf 7969930299079227113608) (lf 68726792478821) (lf 3506553))) (node (node (node (lf 401425) (lf 1106046) (lf 401425) (lf 401425)) (lf 31339772813337) (lf 119311307415701) (lf 8658083951)) (node (node (lf 1269787) (lf 109963242962996) (lf 1269787) (lf 1269787)) (lf 35738221977645) (lf 53332555817037) (lf 3293455)) (node (node (lf 123708011454617) (lf 136354072559706) (lf 123708011454617) (lf 123708011454617)) (lf 106115557105825) (lf 141302345490649) (lf 3178833)) (node (lf 15906218149) (lf 5167996997) (lf 138554371571884) (lf 3506559))))) (node (node (node (node (node (lf 548899) (lf 10201636888) (lf 548899) (lf 548899)) (lf 4228259887) (lf 6241755205) (lf 69826572574799)) (node (node (lf 1712273) (lf 12080021521) (lf 1712273) (lf 1712273)) (lf 31339772715033) (lf 118761551593620) (lf 14093889002892771967038)) (node (node (lf 10404224882845128286226) (lf 12080463924) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570810925) (lf 68725987057749) (lf 3211543)) (node (node (lf 2885984291) (lf 131956428636256) (lf 2885984291) (lf 2885984291)) (lf 9445602264933595480224) (lf 123709890896033) (lf 3424597))) (node (node (node (lf 581639) (lf 1089636) (lf 581639) (lf 581639)) (lf 35737416605737) (lf 5436465223) (lf 111225898279995991998988336)) (node (node (lf 46732801187861) (lf 1187940) (lf 46732801187861) (lf 46732801187861)) (lf 101717107974297) (lf 66526426865737) (lf 70926889525313)) (node (node (lf 6241361941) (lf 12214845494) (lf 6241361941) (lf 6241361941)) (lf 139101174472861) (lf 123709890928845) (lf 3506473)) (node (node (lf 12282306727) (lf 138555109113976) (lf 12282306727) (lf 12282306727)) (lf 97926090784102505085681668) (lf 1958087) (lf 3514795))) (node (node (node (lf 1417361) (lf 12080021511) (lf 1417361) (lf 1417361)) (lf 8855301943827497320592) (lf 1712209) (lf 2039929)) (node (node (lf 10256632912558071889926) (lf 109961363914776) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 136902151184537) (lf 16711884953) (lf 1157563659344281824)) (node (node (lf 4228112407) (lf 12885721152) (lf 4228112407) (lf 4228112407)) (lf 69823350956087) (lf 69825498701903) (lf 3391803)) (node (lf 792726454291169416) (lf 57730333810761) (lf 61030211084363) (lf 3408241))) (node (node (node (lf 1695889) (lf 819207) (lf 1695889) (lf 1695889)) (lf 105015777091735) (lf 8265082710607389065360) (lf 14020102025498287898684)) (node (node (lf 84628054252200188107194376) (lf 119858042454056) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103366643761306) (lf 1558297154291458122) (lf 3211529)) (node (node (lf 53328528793625) (lf 123159530176596) (lf 53328528793625) (lf 53328528793625)) (lf 96718788228421268288241712) (lf 106390194929471084095537232) (lf 3211591)) (node (lf 7315267629) (lf 1663051) (lf 68727060930661) (lf 3391869)))) (node (node (node (node (lf 9798992004) (lf 12214902838) (lf 9798992004) (lf 9798992004)) (lf 12819243183) (lf 13758980293) (lf 16175194319)) (node (node (lf 10134659219) (lf 12482723857) (lf 10134659219) (lf 10134659219)) (lf 35737953542169) (lf 14967054487) (lf 70927023841377)) (node (node (lf 102815008776339) (lf 12080627764) (lf 102815008776339) (lf 102815008776339)) (lf 106115557187757) (lf 68725718556749) (lf 3424537)) (node (node (lf 29140078370853) (lf 868452) (lf 29140078370853) (lf 29140078370853)) (lf 5033730115) (lf 9445746397716005191840) (lf 3359067))) (node (node (node (lf 1630343) (lf 16643981317) (lf 1630343) (lf 1630343)) (lf 91880723694654925561987088) (lf 7449731143) (lf 132507192107217)) (node (node (lf 99516339626131) (lf 16107315312) (lf 99516339626131) (lf 99516339626131)) (lf 136902151184567) (lf 53332287234073) (lf 70926620958785)) (node (node (lf 10537361557) (lf 119859250413626) (lf 10537361557) (lf 10537361557)) (lf 9298023808194401697964) (lf 139103322218653) (lf 3309867)) (node (lf 57728185999399) (lf 112163609419908) (lf 15973531814) (lf 3424613))) (node (node (node (lf 1679493) (lf 12482723847) (lf 1679493) (lf 1679493)) (lf 1387141674337476628) (lf 53331750395977) (lf 13872528070709319761976)) (node (node (lf 100615985504407) (lf 10201366552) (lf 100615985504407) (lf 100615985504407)) (lf 9150449853405433495704) (lf 136903762026697) (lf 3162371)) (node (node (lf 10805829783) (lf 138551351017536) (lf 10805829783) (lf 10805829783)) (lf 69823216705583) (lf 15101321435) (lf 3350935)) (node (lf 1400875) (lf 99135754527527676485877768) (lf 1630363545496281130) (lf 3506545))) (node (node (node (lf 1433759) (lf 16107044871) (lf 1433759) (lf 1433759)) (lf 104465954168982) (lf 1744981) (lf 141304224522429)) (node (node (lf 119309428007061) (lf 131952670539816) (lf 119309428007061) (lf 119309428007061)) (lf 35738222026797) (lf 122610379350171) (lf 3260685)) (node (node (lf 53330676293661) (lf 136353669906516) (lf 53330676293661) (lf 53330676293661)) (lf 96718788228420168508112928) (lf 106390194929471083827036192) (lf 3457353)) (node (lf 11611234469) (lf 12175256455500821782594) (lf 68727060930605) (lf 3506557)))) (node (node (node (node (lf 565253) (lf 12885991488) (lf 565253) (lf 565253)) (lf 16040452267) (lf 14832771277) (lf 70926084202605)) (node (node (lf 1220629) (lf 13422362641) (lf 1220629) (lf 1220629)) (lf 66524279119897) (lf 14899937430) (lf 70927023808577)) (node (node (lf 837756402579759250) (lf 116560447045686) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665309) (lf 123709890977997) (lf 3162395)) (node (node (lf 99517413531813) (lf 1032292) (lf 99517413531813) (lf 99517413531813)) (lf 46734143692867) (lf 59930430971973) (lf 3539291))) (node (node (node (lf 6198790635083801870468) (lf 1032197) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 106114751783081) (lf 16040730831) (lf 1153054011731837104)) (node (node (lf 117110136316053) (lf 16912621692) (lf 117110136316053) (lf 117110136316053)) (lf 106115288703145) (lf 14564368585) (lf 141304224751809)) (node (node (lf 12684894365) (lf 131953878499386) (lf 12684894365) (lf 12684894365)) (lf 9298023808193998979228) (lf 8265136760400524181660) (lf 3375413)) (node (lf 89462576903014139050622984) (lf 1468216364241534982) (lf 66527500738633) (lf 3178857))) (node (node (node (lf 918828892453732484) (lf 13422362631) (lf 918828892453732484) (lf 918828892453732484)) (lf 103916265447573) (lf 101553901283135817486237712) (lf 140754200232120)) (node (node (lf 12282159251) (lf 138548666662936) (lf 12282159251) (lf 12282159251)) (lf 33539064422427) (lf 123709622395033) (lf 3252619)) (node (node (lf 12819095707) (lf 123158724870216) (lf 12819095707) (lf 12819095707)) (lf 106115691405471) (lf 14967070879) (lf 3473729)) (node (lf 58827831861283) (lf 119310502125705) (lf 62129722712165) (lf 3424633))) (node (node (node (lf 1187857) (lf 16912449543) (lf 1187857) (lf 1187857)) (lf 1515577) (lf 1531272257522401300) (lf 140754468700348)) (node (node (lf 7969822186296669536392) (lf 100067638165556) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570860085) (lf 122060489179290) (lf 3211535)) (node (node (lf 106113677893785) (lf 14630551642) (lf 106113677893785) (lf 106113677893785)) (lf 141300197744817) (lf 141302345490653) (lf 3195211)) (node (lf 12685025453) (lf 14631403723) (lf 139104396091597) (lf 3408255)))) (node (node (node (node (lf 1613957) (lf 14630469637) (lf 1613957) (lf 1613957)) (lf 1450033) (lf 15906611405) (lf 62129454063665)) (node (node (lf 46732801122323) (lf 14630469649) (lf 46732801122323) (lf 46732801122323)) (lf 66524279021593) (lf 1777753) (lf 70926889590897)) (node (node (lf 1946378261) (lf 12214681654) (lf 1946378261) (lf 1946378261)) (lf 106115557138605) (lf 139103053766869) (lf 3211559)) (node (node (lf 1368103) (lf 1032298) (lf 1368103) (lf 1368103)) (lf 46734412161093) (lf 1603340847951945764) (lf 3408225))) (node (node (node (lf 368657) (lf 10200743943) (lf 368657) (lf 368657)) (lf 132504104607917) (lf 14966972615) (lf 1153054011597390000)) (node (node (lf 7822230218758660702340) (lf 98966247473176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 136901614280873) (lf 16711950553) (lf 141303956250849)) (node (node (lf 14832607389) (lf 109964048269376) (lf 14832607389) (lf 14832607389)) (lf 35738356244511) (lf 9298167940976408625308) (lf 3506485)) (node (lf 89464347826477860678582280) (lf 1695943) (lf 66528037642281) (lf 3457387))) (node (node (node (lf 647199) (lf 14630469639) (lf 647199) (lf 647199)) (lf 103366241058964) (lf 132506252353743) (lf 68726792364093)) (node (node (lf 84628054144109948558278664) (lf 102265856147496) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1414164371814563866) (lf 1794139) (lf 3482023)) (node (node (lf 14966841503) (lf 136352864600136) (lf 14966841503) (lf 14966841503)) (lf 105015911309471) (lf 70925010329681) (lf 3424579)) (node (lf 3288703019) (lf 936859236700815496) (lf 59930565189709) (lf 3539321))) (node (node (node (lf 663569) (lf 10200743953) (lf 663569) (lf 663569)) (lf 66524279136309) (lf 121510330671253) (lf 8523735135)) (node (node (lf 50029859676187) (lf 116560312827956) (lf 50029859676187) (lf 50029859676187)) (lf 35738221977629) (lf 68725987057755) (lf 3326223)) (node (node (lf 7084274890716363292816) (lf 138553095848026) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 141300197728417) (lf 141302345490641) (lf 3211601)) (node (lf 15906349229) (lf 6241755211) (lf 1957999) (lf 3539327))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11275378728) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243499) (lf 7315628109) (lf 69826572574767)) (node (node (lf 1204243) (lf 12080783412) (lf 1204243) (lf 1204243)) (lf 66524279136297) (lf 120960574849172) (lf 2105473)) (node (node (lf 10404368998033204142098) (lf 131953475846196) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570810909) (lf 53332555767837) (lf 3227927)) (node (node (lf 1351717) (lf 136354475212896) (lf 1351717) (lf 1351717)) (lf 9445602264933327044768) (lf 123709622460577) (lf 3473749))) (node (node (node (lf 1122439) (lf 868357) (lf 1122439) (lf 1122439)) (lf 62125695672361) (lf 5302214727) (lf 111225898279995991730552880)) (node (node (lf 83418980840616371454885892) (lf 868369) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 136901614297269) (lf 48933972287513) (lf 70926889394241)) (node (node (lf 6241624093) (lf 105565599039546) (lf 6241624093) (lf 6241624093)) (lf 139100905971885) (lf 139103322218709) (lf 3522857)) (node (node (lf 12282355879) (lf 16644030584) (lf 12282355879) (lf 12282355879)) (lf 97926681079912863791333380) (lf 1958055) (lf 3539297))) (node (node (node (lf 1679505) (lf 12080701492) (lf 1679505) (lf 1679505)) (lf 1482805) (lf 53331750412365) (lf 8658034793)) (node (node (lf 10256632915856606773254) (lf 116558433779736) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 136901614182553) (lf 123709622493385) (lf 1157563659344150720)) (node (node (lf 6375596055) (lf 12885770304) (lf 6375596055) (lf 6375596055)) (lf 69823350956079) (lf 69825498701855) (lf 3440955)) (node (lf 828755251310133384) (lf 57729796874249) (lf 61030211084331) (lf 3441009))) (node (node (node (lf 1302663) (lf 1106020) (lf 1302663) (lf 1302663)) (lf 101717107859607) (lf 8855378520966094717072) (lf 1711436585126035516)) (node (node (lf 101715094462613) (lf 123156577386536) (lf 101715094462613) (lf 101715094462613)) (lf 104466155389082) (lf 1558297154291458074) (lf 3178765)) (node (node (lf 53330676293663) (lf 14227898452) (lf 53330676293663) (lf 53330676293663)) (lf 96718788228421268288241696) (lf 106389051217826615441096736) (lf 3227975)) (node (lf 4094009381) (lf 58829979623499) (lf 62129722662989) (lf 3416479)))) (node (node (node (node (lf 73733) (lf 12482723845) (lf 73733) (lf 73733)) (lf 16040468655) (lf 14832738507) (lf 16175194287)) (node (node (lf 10403094675) (lf 12483436602) (lf 10403094675) (lf 10403094675)) (lf 66524816023605) (lf 14564253847) (lf 70927023841345)) (node (node (lf 120407194820755) (lf 102266795671606) (lf 120407194820755) (lf 120407194820755)) (lf 106115557187741) (lf 68725718556701) (lf 3473689)) (node (node (lf 55528357437477) (lf 16107044964) (lf 55528357437477) (lf 55528357437477)) (lf 5033746499) (lf 9445746397716005126304) (lf 3391835))) (node (node (node (lf 40134926082057) (lf 16644087928) (lf 40134926082057) (lf 40134926082057)) (lf 91882494582086001678942224) (lf 14027448523) (lf 141303419363537)) (node (node (lf 117110136283283) (lf 16643981329) (lf 117110136283283) (lf 117110136283283)) (lf 101717107875993) (lf 66526963769369) (lf 70926084087873)) (node (node (lf 12684861595) (lf 123157785346106) (lf 12684861595) (lf 12684861595)) (lf 9298023808194401697948) (lf 139103053717709) (lf 3178801)) (node (lf 31339370061861) (lf 116561924366468) (lf 66528037642341) (lf 3457381))) (node (node (node (lf 1417373) (lf 12483354682) (lf 1417373) (lf 1417373)) (lf 1387139475112755220) (lf 62128917192781) (lf 141303956054201)) (node (node (lf 10671562903) (lf 10201415704) (lf 10671562903) (lf 10671562903)) (lf 9150449853405299277976) (lf 119311307448473) (lf 3187075)) (node (node (lf 12819112095) (lf 12885934144) (lf 12819112095) (lf 12819112095)) (lf 69823216705567) (lf 15101321423) (lf 3375425)) (node (lf 32438747504683) (lf 99135754527527676485861384) (lf 1630362445917274154) (lf 3539313))) (node (node (node (lf 1695903) (lf 16107233392) (lf 1695903) (lf 1695903)) (lf 101167352037526) (lf 51132995510293) (lf 139104127525053)) (node (node (lf 6789122479188201341064) (lf 136350717116456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738222026781) (lf 122060556427466) (lf 3293453)) (node (node (lf 53330676293657) (lf 138552693194836) (lf 53330676293657) (lf 53330676293657)) (lf 106115691421881) (lf 106390194929469984315408416) (lf 3490121)) (node (lf 12684992683) (lf 12175328513094859710530) (lf 68726792429645) (lf 3539325)))) (node (node (node (node (lf 1122437) (lf 13422362629) (lf 1122437) (lf 1122437)) (lf 12819226791) (lf 15906513101) (lf 62129856946257)) (node (node (lf 29138736029715) (lf 13422960712) (lf 29138736029715) (lf 29138736029715)) (lf 35737953443865) (lf 14497136790) (lf 70927023743073)) (node (node (lf 981871590655615122) (lf 119858981978166) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021045) (lf 139103322218715) (lf 3277083)) (node (node (lf 94569275629700) (lf 16107044970) (lf 94569275629700) (lf 94569275629700)) (lf 55530236715075) (lf 57731139018789) (lf 3277149))) (node (node (node (lf 7379382255801213173892) (lf 1089662) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132503030849705) (lf 13893198023) (lf 1085498367919390896)) (node (node (lf 117110136348821) (lf 1032209) (lf 117110136348821) (lf 117110136348821)) (lf 106115288703129) (lf 16711885013) (lf 141304224686305)) (node (node (lf 14832378013) (lf 136351925076026) (lf 14832378013) (lf 14832378013)) (lf 1564735) (lf 9298167940976811344028) (lf 3391797)) (node (lf 89464347826477860678582308) (lf 13893181639) (lf 66527500738601) (lf 3359083))) (node (node (node (lf 253969) (lf 13422878792) (lf 253969) (lf 253969)) (lf 103366442524836) (lf 101553901350691461298487312) (lf 16711876792)) (node (node (lf 12282224791) (lf 10201579544) (lf 12282224791) (lf 12282224791)) (lf 1414164371881812010) (lf 136904298930329) (lf 3350935)) (node (node (lf 14966579355) (lf 13422592072) (lf 14966579355) (lf 14966579355)) (lf 106115691372719) (lf 1008928926708908190) (lf 3506497)) (node (lf 10994520702001000833058) (lf 119311039013061) (lf 68727060930667) (lf 3449251))) (node (node (node (lf 139273) (lf 16912539772) (lf 139273) (lf 139273)) (lf 35737953558581) (lf 1531274456545656852) (lf 139104060407996)) (node (node (lf 7969822190145161576584) (lf 102266661453876) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723570860077) (lf 1810525) (lf 3244303)) (node (node (lf 123705863938201) (lf 14630600794) (lf 123705863938201) (lf 123705863938201)) (lf 106115557171377) (lf 123710025212065) (lf 3342667)) (node (lf 15906250925) (lf 14631420107) (lf 139104396091565) (lf 3441023)))) (node (node (node (node (lf 73735) (lf 14630821978) (lf 73735) (lf 73735)) (lf 35737416622121) (lf 8707854109071898132676) (lf 111225898279995991999184976)) (node (node (lf 29139004497941) (lf 15033171985) (lf 29139004497941) (lf 29139004497941)) (lf 94300641436780481776779288) (lf 53332287332425) (lf 70926889590881)) (node (node (lf 4093878299) (lf 131953610063926) (lf 4093878299) (lf 4093878299)) (lf 106115557138589) (lf 121510733455517) (lf 3408169)) (node (node (lf 10846928735012479320070) (lf 136355548954736) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 55530505183301) (lf 1603338648727093284) (lf 3440993))) (node (node (node (lf 630801) (lf 10201653272) (lf 630801) (lf 630801)) (lf 132504104607913) (lf 16040714439) (lf 1040505)) (node (node (lf 7822230220957683957892) (lf 100065759117336) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136901614280857) (lf 15101272217) (lf 141303956250817)) (node (node (lf 1302559) (lf 116561118134336) (lf 1302559) (lf 1302559)) (lf 69823350956091) (lf 1826911) (lf 3522869)) (node (lf 89464347826477860678565896) (lf 1646665) (lf 62129453998121) (lf 3342701))) (node (node (node (lf 9961593105864873607174) (lf 14630838362) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 846777897163456660) (lf 132505178579145) (lf 1711438235534458972)) (node (node (lf 84628054252200188107210772) (lf 105564391079976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 104466222637226) (lf 52233044189259) (lf 3514795)) (node (node (lf 8191210140627843104918) (lf 138551887888456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 864796144299262110) (lf 53332689952801) (lf 3178821)) (node (lf 3020251173) (lf 972888033719779464) (lf 59930565189677) (lf 3187075))) (node (node (node (lf 1187977) (lf 10201735192) (lf 1187977) (lf 1187977)) (lf 35737953558569) (lf 120960776315076) (lf 8523735103)) (node (node (lf 50031738724379) (lf 119858847760436) (lf 50031738724379) (lf 50031738724379)) (lf 68723839311925) (lf 53332555816989) (lf 3178773)) (node (node (lf 8264866511433774596240) (lf 14630764634) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 7121298999747529801888) (lf 123710025113761) (lf 3342673)) (node (lf 1433647) (lf 5436448837) (lf 69826572574827) (lf 1106053))))) (node (node (node (node (node (lf 1204357) (lf 12080685108) (lf 1204357) (lf 1204357)) (lf 11879702699) (lf 100344827939109294114947140) (lf 69826438324303)) (node (node (lf 1543675923) (lf 12214255633) (lf 1543675923) (lf 1543675923)) (lf 66524279136281) (lf 990910679573102740) (lf 70927023841401)) (node (node (lf 120407194837147) (lf 136351522422836) (lf 120407194837147) (lf 120407194837147)) (lf 95509714816837451367415836) (lf 68725987057741) (lf 3277079)) (node (node (lf 55528088969251) (lf 138553498501216) (lf 55528088969251) (lf 55528088969251)) (lf 9445602263833815416992) (lf 9445746397716005191888) (lf 3490133))) (node (node (node (lf 1237127) (lf 1089642) (lf 1237127) (lf 1237127)) (lf 62126769446957) (lf 6375989323) (lf 111225898279994892218925104)) (node (node (lf 99516071190675) (lf 1187946) (lf 99516071190675) (lf 99516071190675)) (lf 106115288719529) (lf 66526426865689) (lf 70926621089889)) (node (node (lf 85837127663781805736280084) (lf 109963645616186) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100905971869) (lf 123709890928797) (lf 3162411)) (node (node (lf 819750800968704134) (lf 16912466044) (lf 819750800968704134) (lf 819750800968704134)) (lf 97926681115943859833552900) (lf 1630375) (lf 3375461))) (node (node (node (lf 1286277) (lf 12214255623) (lf 1286277) (lf 1286277)) (lf 33538661720085) (lf 53331750412361) (lf 8658034777)) (node (node (lf 100615582834835) (lf 119856968712216) (lf 100615582834835) (lf 100615582834835)) (lf 7084382990303170461848) (lf 136904298930389) (lf 1157563658807279808)) (node (node (lf 86441664369572614550798358) (lf 131954281152576) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823350956063) (lf 69825364451407) (lf 3506491)) (node (lf 828759099802173576) (lf 99135754527527676485877828) (lf 59930564976683) (lf 3457393))) (node (node (node (lf 1433735) (lf 868359) (lf 1433735) (lf 1433735)) (lf 105015642742935) (lf 8855446076609906966672) (lf 14020102025498287898684)) (node (node (lf 119307817394327) (lf 11275108392) (lf 119307817394327) (lf 119307817394327)) (lf 1548349) (lf 12765570287955624935450) (lf 3195149)) (node (node (lf 35736342732825) (lf 14227947604) (lf 35736342732825) (lf 35736342732825)) (lf 96718788228421268288176160) (lf 106390194929471084095537184) (lf 3408201)) (node (lf 7315365933) (lf 58829979639883) (lf 62129722662957) (lf 3441021)))) (node (node (node (node (lf 172037) (lf 12483338298) (lf 172037) (lf 172037)) (lf 11745452199) (lf 15906480331) (lf 131957436039342)) (node (node (lf 10403111059) (lf 12885426193) (lf 10403111059) (lf 10403111059)) (lf 31339638497305) (lf 14966907031) (lf 70927023808625)) (node (node (lf 120409073901723) (lf 105565330604086) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472891) (lf 105181121517887267174711324) (lf 3490073)) (node (node (lf 55528894308389) (lf 16643981412) (lf 55528894308389) (lf 55528894308389)) (lf 1450199766641705027) (lf 9445746397715736690848) (lf 3440987))) (node (node (node (lf 79791760605864921497911300) (lf 16912449541) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 91882494649641645491191824) (lf 14027448519) (lf 132507057660081)) (node (node (lf 99516339658901) (lf 16644186232) (lf 99516339658901) (lf 99516339658901)) (lf 136901614297257) (lf 66526426767385) (lf 141304224751857)) (node (node (lf 14832345243) (lf 12483067962) (lf 14832345243) (lf 14832345243)) (lf 9298023808194401632412) (lf 139103053717661) (lf 3211569)) (node (lf 26940786647049) (lf 1630279) (lf 62129454227529) (lf 3506533))) (node (node (node (lf 1679517) (lf 12885426183) (lf 1679517) (lf 1679517)) (lf 1387141674136010772) (lf 62128917192777) (lf 17181909208)) (node (node (lf 12282175639) (lf 131951596797976) (lf 12282175639) (lf 12282175639)) (lf 1531963) (lf 136903762026649) (lf 3195139)) (node (node (lf 14966595743) (lf 116561655005256) (lf 14966595743) (lf 14966595743)) (lf 106115691405495) (lf 15101321375) (lf 3408193)) (node (lf 58827831877675) (lf 114912455614661) (lf 1630363545428901930) (lf 3252619))) (node (node (node (lf 1695919) (lf 16643981319) (lf 1695919) (lf 1695919)) (lf 855785096552431766) (lf 1531274456747122756) (lf 140754468831452)) (node (node (lf 7969714099905612644488) (lf 138549740404776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723839311931) (lf 122060556427418) (lf 3326221)) (node (node (lf 123705863954585) (lf 14228111444) (lf 123705863954585) (lf 123705863954585)) (lf 106115691421857) (lf 123710025212121) (lf 3539273)) (node (lf 15906218155) (lf 120410416455883) (lf 68726792429613) (lf 3359103)))) (node (node (node (node (lf 1220741) (lf 13422862408) (lf 1220741) (lf 1220741)) (lf 16040452263) (lf 14832738501) (lf 62129856946225)) (node (node (lf 46730922074131) (lf 14227767313) (lf 46730922074131) (lf 46730922074131)) (lf 66524816023593) (lf 122060287819926) (lf 70927023743041)) (node (node (lf 981886983952629915) (lf 123157516910646) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100906021037) (lf 123709890977949) (lf 3490077)) (node (node (lf 98967322140804) (lf 16643981418) (lf 98967322140804) (lf 98967322140804)) (lf 55530505150531) (lf 59930162274341) (lf 3318163))) (node (node (node (lf 7379454313395251101828) (lf 1187847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132504104607919) (lf 14966972619) (lf 9445818464107209818288)) (node (node (lf 6641530511650192507012) (lf 1187966) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136902151184565) (lf 14564368537) (lf 141304224686273)) (node (node (lf 12684861589) (lf 138550948364346) (lf 12684861589) (lf 12684861589)) (lf 35738356244535) (lf 9298167940976811278492) (lf 3424565)) (node (lf 89464347790445215167578120) (lf 13893181639) (lf 57731139051561) (lf 3391851))) (node (node (node (lf 385041) (lf 14227767303) (lf 385041) (lf 385041)) (lf 103366442524820) (lf 123709085573321) (lf 140754200232120)) (node (node (lf 6715326495144419672198) (lf 98967321215016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1414164371881811994) (lf 136903761928345) (lf 3416479)) (node (node (lf 12819095703) (lf 13422641224) (lf 12819095703) (lf 12819095703)) (lf 106115691372703) (lf 1843297) (lf 3522881)) (node (lf 102816082665643) (lf 972891882211819716) (lf 62129722712109) (lf 3473785))) (node (node (node (lf 270353) (lf 1032199) (lf 270353) (lf 270353)) (lf 31339772813353) (lf 12544200349672429617172) (lf 1153060608667254972)) (node (node (lf 7969822190145161560200) (lf 105565196386356) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723570860061) (lf 53332555817045) (lf 3260687)) (node (node (lf 123708011454621) (lf 131956025983066) (lf 123708011454621) (lf 123708011454621)) (lf 141300197728441) (lf 123710025179345) (lf 3490125)) (node (lf 12684992677) (lf 1679437) (lf 131957301805228) (lf 3473791)))) (node (node (node (node (lf 188423) (lf 15033475168) (lf 188423) (lf 188423)) (lf 62125695688745) (lf 1695823) (lf 111225898279995991999184944)) (node (node (lf 46731190542357) (lf 15033573472) (lf 46731190542357) (lf 46731190542357)) (lf 106115288719541) (lf 66526963769429) (lf 70926889590849)) (node (node (lf 4093911069) (lf 136351656640566) (lf 4093911069) (lf 4093911069)) (lf 139101174472885) (lf 139103053766861) (lf 3424553)) (node (node (lf 100617059377319) (lf 138554572243056) (lf 100617059377319) (lf 100617059377319)) (lf 55531042054213) (lf 1603340847750348836) (lf 3473761))) (node (node (node (lf 9887797121271134814212) (lf 11274616839) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7084346957107568115856) (lf 16040845519) (lf 991287)) (node (node (lf 7822230220957885309060) (lf 102264782405656) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106115288604825) (lf 16711885001) (lf 141303956119745)) (node (node (lf 2214846491) (lf 119859653066816) (lf 2214846491) (lf 2214846491)) (lf 35738356211759) (lf 69825498701915) (lf 3277113)) (node (lf 101716168335497) (lf 48933703852101) (lf 66527500509225) (lf 3285391))) (node (node (node (lf 1302673) (lf 15033171975) (lf 1302673) (lf 1302673)) (lf 1499191) (lf 132506252353741) (lf 1711438235534458940)) (node (node (lf 84628054252196339615170568) (lf 109962437656616) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 104466222637210) (lf 51133398212635) (lf 3547567)) (node (node (lf 1318945) (lf 13422805064) (lf 1318945) (lf 1318945)) (lf 864796144030826654) (lf 53332555800609) (lf 3227973)) (node (lf 7315234859) (lf 972891882211819656) (lf 68726792478797) (lf 3219847))) (node (node (node (lf 1319057) (lf 11274616849) (lf 1319057) (lf 1319057)) (lf 35737953558553) (lf 990910679573102740) (lf 8523604031)) (node (node (lf 50031738740763) (lf 123157382692916) (lf 50031738740763) (lf 50031738740763)) (lf 68723839311917) (lf 68725718605909) (lf 3277077)) (node (node (lf 8265006124671624773776) (lf 15033204832) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9445602264933595545776) (lf 123709890961617) (lf 3375445)) (node (lf 3288719403) (lf 6241787981) (lf 62129856929871) (lf 1187845))))))
set_option maxRecDepth 524288 in
private def p2474016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b5a039caf715e622bc5778881031e1f8c3d48185114e050c44c80731166176456788950972227c281869d0cb901ce0c287a915de22040c7818d030e2bcc57b8143113222bc2da88850f02229c24d804110021b74049825301720214039889f09722254567839f0ba2174c23788ab09ea1ad433b407395f620dc3ff80730dfa0e6400286cb0d9a1b9401f87058a0a11c237ec59908de174427a86748dbb1ea45798aef110206140c78af70286226437e86dd113d1bf645788a70972225456785d311561ad456146dd89362bbc440818f110a2bcc45785b515ee2be40c28afe828721f444088af0b6a221424d846b096612c444a889f15f21f4c3ec86d90dba1d443ce870f02862b5a37ac4f507221212369c5d90cbd050e0168273110a20dc3ff807304be0a7c448816d0d56038c0708093010e096c173836506d6050c10e80c50e021c1436686d30dfa1bd4052805d0246111c2b64af984e6192c355863f15f12bfe43e8273115e1f4c36c875104b60b9c18f8315112222340b686ab06ca0cf445b4af991220a7c4444af795de220457988af031e22143f187a9030a229c57b88b30bb22be4258889f0d3a197c173825495f3226412a8acf05ce225433284b90a06227a57bcaf3115e1e0424d8af710fa130425b889511320e7c57c809308e52be603f807d01da033c56b4af795de220457988af0b6a063c4428781030a126c57c84b1113e095457e82e7063e2bdc4484af9831e22140c2889904aa0b9c18f889115f22bf6049825895f7176c1d0859895f316d424d8af7113e12e444a839f08e52bde14d816d0d56192c3e987d90db21b743a8870f06d606bc0714af395de22043d488a715d612fc44a85b715e52bd6357865095e71664578c5d10bb2174c4598af111552b0e04180810ba2174c5614af181060204357863a9407280c3854aef830a020403e81c303462bb6574888895d712fc25a8895073e2262574c641116d1b3e3ef86ce95cf05ac379c6f300b92b962fc863495c707940f0836a95c302741254adf85d20d9256ec28d05d2092256dc4f708dd2b66372803e95af18fc4444ad58cc22b4e3f386d90e6e092a568c0a108e12b3e2d98acd873e1662565c2fd04952b2619a82dc958f284c2cc49c98d9a2722562cac1115d2b0e31d88aa958318f445b4abf85fa1a7c3304abd8142092a55dc3db11292ae62cc87ad08dd2ade0e781d309ca138c07e810107d20f944e34ab5831e2abc559ca070b352ac634b833d0d052abe050818f051e09323b8c7dd0ee10cb620583ac86570cb4026832a94671adc5568a1f0be628ca556c6730ce214bc5234aab854e2aa60d181c6943f0c8c50f4aa78836014c29585f8954b12ec4bf4aa3897e12ec4a94aa1882e0eb2547ca8f153e237c2d88954953f16f42d788e6953b183431c4a9b80fe020c44f84bb0b1d2a664af85b713252a3e547898c952f205c2db8822952b0c8c33943218cde19c419089ca95270a3c01680e2952312d44b74a8f92b216dc47549cb8a42272a546c69513492a2e18f8256951312dc24a4a878a9a161a542c23d06fd1dae3e4876a95070af43284a81940e094253fc2bd0ca529f611481bc94f70af453cc4c30ca928861598a20946b004c0078a348df70c2412a437d856608f41be46d580ba1b5437d4a178dae285a53bc44f0ad5295e52b847694eb1e043f2879a94e709cc32a4a7187721252537c11105c929b618f867294d71f6c0dc87258dbe1c9238fc7d50e3d29a650287a694cf08541ae4a65854a1952531ca5f0cc1298650989e8948f17cc5234a5f93661cda52ec9b30f05296e1a7826a94b308540384a578f0615b452ac6d90f39294e152865294a31cd43a74a4f856e194a39ac7e50e6929362a5849294971d9c524c7e50f51291e2fa8052948b1f64521c7a30e1d290636c87d28e271f743894a3f861e0b7a390c31505bd1b6e39083630db61d4a51ec2a504d528ee177866094731b6c3904a378582194251ac50308ed28ce296866e94631f943f14a2f8dae1f8c3304a2d897628ae35f864e945312d43294a27896a1952512c2b70ca1288e14f826a944308f41c3473d8dbe1cf250fc32100a528763f287350499286e150826c94331b743c34a178f52167250ac6b30ca5284e23987ad8f5a1f243c24a11849a283e3c38a0d8f461cea505c7e50f01282615d8654940f273c39c4a058fe21fba501c7d50f892806359874185561942370c6e10e8127fe155865293fb0ee44fa476d8dba1db24fdc4cb0c9d27e615b89f78d7a19423b2c6f50f9e1d924fac4b3092927ce152826c93e312ec4f7c6bb0c9d27b61dc84bf092927ae179824893d30e7c2ce49d7881a275a4f3c4b5092527960ff81d493b71dc43ee875c887b10f44ed49e38ba6172a4f0c5d90b91277e2ec89d90b9227763f087b58fe21ed24edc21900e1276617e868d0cbd275e207866e93ab232405088fe937726ec00249d382760b7a4e8c11109dd273e36d87ac939b126c24849c5800a06444e249cb8a3e014a379c6f30dcf00fc368c6d10dcd27263658004938f00144e2c03f0d961f7437249c38bc6270617e865e937f0ee424849bd873e254a4ddc05d0d9e1f7c37949b98de601724dbc0f9012602424dac65d13671b643f349b1819e12524d7c5a704e126b6146890e9357243c4d4c29711b109ee13d828111ed) (ReplayFast.packedGroup 6 0x30e00f80c2845f01e4117422d80f208b2052c00f0149031600f80c4833b00840ce43b380460eca1d2c01307490e8e00983a2874f004c1d3445180f6114222ac07b08a9114e03d8452805f00340174b8b8d662e2a5d5c2b70df52e9e0408ba696c3020c5b04aa180362a82546c6a7151900de012803688d3020c23444638106118a233c08308cd11960418464816f005c05b40bb802e02ea05cc017017102f600b80bc84830204120423f810208fa0bdc07f02f500ce0128032806b009401a49e583b627920bec07f02f9035e01380d6834f00a40d340bf802e02fa121c081048505fe03f817e875b006c1d643ab80360eaa0ccc0190331065600c8194832f00640cb412980fe04a25c3c017170d2ea620583f0865b006c1964ba783d2090a5d2c16d05160d925d1c13b0a762e8602883328f9310fc2188638886718cc219863a8f771f243dd4b9f877212e41eb47378faa1cda3dbc7e50f6d2e760aa82de9737117c2c64b9987761102378c6f100b92e5e0f781d8972b0f2c1e68389074d2e4e04e830504951bb601f87970dd92e462ea865e971f13ec4b045858b0a18ea5bec56b0f8f1f1c3e4879e8f9f2df430e46cf82ee0e0a002c6cf000908ae11586d1807e1b44397475f8f9e1d7a5c6c09304952e2e18786709713174c4b34b87811a04ac05e4b8589f619720a4c9130c8225ba094c149025205f25c1c6c108c218e25c0c45907b52dfe30f8b7d8cbe28c43e14b7b834609a25bcc5b115e52dde1a482d696eb013c02685f696e713bc27681fb025a275c0294b7182ae056c4f34b6f8fce1e742848661023e159a5b6c229067a0d8a21ec35b087914be297852d00a52dae294852b00a52da6027805106512d9e12c8255026e02e25b2c357019609aa5b1c93105de25125b0c41508c52d7e3528b309573127455c4a59805229625aec0170036120a5adc49d15dd2d6625f864e96af07cc1944b55896a12025a9c15709311bc63ee86f096a3281c1244b4f92f2132c4a84b4d802e04dc5234b4b802e006c2424b4988de1eb42ce4b478bb219725a2c2290c4d26d62cc87ab936a1eaa59ec5e3073e2cee32e8a5d08dd1e0e3ea87828b0318742c087c295d71b942cd46698faa1eaa072c56f01ca19a424c8063008a1c3c52a4669958222bc59d84bf112a126c0728b3d0a2a227c1d786691156229c451844f15d616bc2e983c71496166259dc56f09262cec576470b8faa1c2a5a1c6bd0c9d2d0635e8a4e967b2bb456088af0ade2cf425d8b3b09252cfe17e80a105162b4c5984b3d958222bc2b78041008a14ec4f38b3b81a6295259cc4b5055619523b4c7d50ed12cde25989be8cd3168c334470f811e1c3a506c5fd114d1f8e1cf84768b031f943f14539811e0b7a072c56f010601fc02080450b0203942998539141a2b12072c0e515892c4654d875290732adc2e540e58b0215bc0208801008a279c32a8b110756120c04580e510720a9405b4b358bb2229a599c4af0c951f8e3f1865c96630bf43304781866a0cf43c04a9b8f921f1a506c6b10b1d20de22783c68f531ea445b45818ade20dc2ab858115362b123c3c787141a092a41bc041008a14cc41b88b68fa705b435585670fa6192a3d0c7a30f412cbe2ea865c965b04443874b2b8ba6166a594c9dd0b952c9e12d81850b352c9617986609073017c41c80e50116035a590c7ed0e7a09223f7c7ef0fe21f0258ccb1111292c5e05980f68adf2c5c45b856f0a7a13d431e8641115e222425a8b11112a2c6443e8b210ae6193a591c72503792c8645988b7113e1a2c2558b1b0c9e195435e82a5112222140b682fd163f159c3308b1d94621e6a58dc64f0caa0aac3634b1980fe01f406782b101e92c5e2b7806300be146c292855495ff024c57f4b15815a096a589c0cf15112bfe1c8848295d3063c2cd456f95fe226445b856f0eae22aa3c0c2df11191d5e04180810c7a190445788890d5e2c4432786510c762ba444a84c3054a1744440887d110a228c2db8ab48cd3020c04086390cd218d236bc08301021abc31c456f8ade227c45b88990a7a13d436b889516221d5a36bc695093a2c143cd86d70f0211bc1cf88a28ecb1d9402e4b11810601f4587c3b9097e0f7a586c4bf0ca92c2e2508b0982da159a583c0a104992c1624e844f0ac515be2b785731582193c4574b03831e092450389e89603033c15480f495ff0114020853b0a9614e252ac8391002002a3e9ca550fa52be60c7825095ef08a40dd4af38452187a577c39f08dd2ba6040807d15af0abc5544a6994d2166a561c2af04d92aee17386748db31b643c1847093670aec3284837896a1d5a3ffc08300fa16dc55d47a98d5e1d5e31e88ae8e1f0fc42794665958a024c039849b096a2bac44c866515e2229a37ec7fb06ca1b7e36f87568ccb284c2cf4143889e1a843134073958222bc0c288a7010201f40a1807311221994442818f11020b040e44665856e12ec25a8aeb113e095444c82e7063e22cc2ec85030b321994372c9b30f551b7615282548d9b113c30e46cb8d5a113c3134073958222bc261887d0976227c0b684bf112a01cc36b8709030a126c57488890d9622040c7802d052a221407182a515f91b2e040807d055e07220a1cac1115e0614040807d097e22542db888103920abc576407395de220457988af031e221457b80730546)) (q (ReplayFast.packedGroup 6 0xc9c0294ce989ee2ff23c3c78708e5339e23083de99cb07bc1714ce385be07b41724ce185be0b8c1088b9699bf063c2b74cdd8b6217f42cc8cdb96f2336652487c299af0c040b3836a99ab053c0bd43a387f20e8a4e2c1891389334e18185ef0cbd33461528268999f0bcc27f8c32999b054406b4ccb83460abc0e24cc9812a092a663c6bd0e8133160bc80f6950f116c5434cc3898e27fa660c07b00ea0f344494cbf88be164265ec08b016d32ee2d688e699731afc4ff4cb78bc61872078c17901e132d63f0871109c503c615480f0957b0a2c55e4cb38d62193a658c1fb065132be2d88b2a995b162c655c59108621192595c18f165532a61478b06994f13443274ca58a9e153460a4c9f803a0084431818f037115be334859a80ff327c03f80830ade1642651c52509012c060bc84bd160132863e1861c993f01fc041858e993b06f40dc8201045d310e1788c4298eb0a441448948937f12e44df475f852a315a374c44f09562ffc5f5856b0a1231d21d3c3a70ebe1ba264dc4f51575326614a816d06d1325e23e8c9588160eaa629c33d18a5324e58e856c99231b7c3d24c8f82d6048c2b34c8d81261212645c4b308f93226374875f1729321e25b8480990b146c2404c83851e2af2640c2250bd6187a63fcb25163a158a226c07b089931f61458c3698f7135c32a4c79897e26fa63bc33d17b30ba45ec4c7582c61bca639c42f08cd31c65aa8c5d09dd317e62f84ec98df113c6324c6789fa319a636c33d18d70ba45d24c6988761552633c0fd09c931962de8c1298c700b41e44c6198ba13c262fc15509e10ffe2b583ff0acd3176095808d016d316e38b874e9793008c00e8bc910a531661d783ca95c30bc45704bd58c0a2f5262bc33d18ab0bbc629c16d06c9314644280090f152e3e2818b8e989f0b5c12587370e89313638b82d698971fac3d0856697d7141c5f54c49847618ea623c4470ad5311606780f29887028c1274c4189862fc261fc9030bfa241261ec09f01c530ee4c185fd130130e62808bfc8ac31cec5218a190e721dac05084a1005a0e7c5778a930ac20f3261bc2e9183930d64a68337124530ce3c384709863033c5384c2f985a12642a88c1494e313045384c2d87763052615c07500f206f2614c79b1609309e4c685fd131530964a285fd128d308e16182ab117930864018c0b8586302a60fc4d70c9d30760508ba5183729441254c198146092a60bc14f070530560048028982700b41e64c11831e16825b9c67316e619ba607c4371751303620c83aa9817130c32945018a0a14043734c098ed61c32603c39f0f0611ba602c0a114222ff2601c5b713d1300658288ce97ff113c255856281e3033c0784bfd89422b425fdc5d317f3113c2fe861c97ef12d43274bf594921cd42ce8aff04992fce25b8bf1819e124a5f7c2e904952fb625b847c97d7112c2b14be9819e09aa5f3c1bd037606040ce4be58452203a5f1c93b055624425f0c995089e255a5efca7508dd2f763a2878f156e0b525edc4470de52f66114828906c52f5e11486ca97ab087c3124bd3869a0d2c3794bd18da208ba5e7c4cf179b0ac43294bcb8202271a5e4c44f07952f1e03d80770ad52f16161865290731c443da883897870ac43284bc18a020e842374bbf8f061e3a5dec2e910612eee218843b07bd113622684490de50f561ea8634977302d418e8256976f246c2ec8918976b262427d897c9767264c2da88f0976300ac0138494975f190445e4bad82da15a25d3c33d0692243a51fc8791387266c2ec899290f316644c946658cca228a43ac6411219219643289950bb22632438c87110ea12a425788c890eb254c25688c290e3261446884ab12b521b62d885bb131d00de03e803690d321a446c827f117121a614a827d117921962ea85e313152186241813908f92176069826a90b32c9432e85e31201215617985e3109a297c32f485191760ac4479484d831e27aa424c9190562232a422c0ad1083096412b81f7032920f61d5847c90630a240c78248904f0cdc13e8362903b132c32a480f82da0a541b548018d46270a005c82900151f9640c87e48fbf204c3ef47dd90161f723eac8310fa91efe40f87be8f4720b43d14797906a1e5a3c8c8270f211e3640b878c8f17201c3c5477790061dda3b9c8230ee51d6e402875a8eb3203c3ac474b903a1d2a3fec34f147d01c64008070804b005401247f1840e2e9a01bc015006d00ce00a8032806b005401a402f80ea007401740718ffa01c2004c00900e1002e436800a8fcb216400547df90a2002a3eec84900151f5643a800a8f7f218400547a390e2002a3cbc87900151e46434800a8f1b2154005478b908a002a3bbc83d00151dce432800a8eb721040054759909a002a3a5c85d0015019e033800a80cb0194005402b8056002a014c02900150096012800a80d301a40054027804e002a01fc74b007d01763cb805c8ddf1efc37746eb8f7e1baa3a1c7df0ee51ca63ef87288e4f1f7439347018fba1c021c7c7d5071d1c663f2878c8e2f1f943a147118fe21e2a0a3c759028d1be63ac8710880f1e8c20341278f46049a37bc7a30f21101e3bb8406871f1d6c1c741478e32051a093c717024d017637c805c8ddf1bdc02e403f8dde00fa374c6e9007d1bae375803e960716dc581443d805610f25b2c2a916c9) (ReplayFast.packedGroup 6 0x12ec4ff8019102501c66908014808f001c68f800719f2011c3ef801b1a5a0aac0734047802a1a1441a8693105a12ec327401b802a33e4003849b0036200c02387a3188a0aa469e40478036200c24d880a8037126c00a868519f2001c0238819094a129c250878d105a207c696801913fe1f7a00cc0070016342c00a40178d7e330a00ac019093633e400d8017002a001c03881b10f46128c253849f0f1a200c40f80cf01de0ee424b857d07b106c600c849b0caa01c400c8cf9000e0ac43bb84a51a0e1e32038c0071ae21f92023c49b16b9006667c8007008e006440182b11a3d00660238cf90032201c00382a51a3d012e0168c1308460f22024c5ef05fe197a00cc00703621f944118d1d0032290402487a30c9616cc0384049800e354a00cc00703621f9450e8b4b05ce0ba43ac8d37000e03640d887e5152e1f543f3875106c20914023804900961e8c1668abf103e05b400c85f70d9219c200cccf90346347402480150032070c10d823506d207645644abf8092012c55f86750ce61ad42fb4b4b800e06c43f28a1d1a6e1f9c3a8800703621f9406c8361048a33e40238d1d002e005400c87a3059a068c0e1821b06d605b440f8abf19e518ae315858c952f2d2c54b87e71aa12a5e5a580071a3e208c0038d630eb6337c54b84cb16b92d2e41180070bb21e4250ec007008e33e43ef82ab1a3d06c641180471a3a33e400381b10fbe0aac15387a30eb616d4402c64b0fa21cd455741b18142208c68e8805031e284405081b108e5284e1cf8a131a6106c668e80a1104620140c78a1d0e9e1c241b08047048a03640d482cd000e0e7c3c6824d0e72273c56884f51ad21344326881f169605b43ea80e30ce619bc17385d106d606c42cd4d698142208c68e8805031e0d84023824501b206a41668007073e1e341268739139e006c00a83e11ad220a4230881f1a72351c3ea4d699046001c2d88b2b0f21341e00d80151a0d35963588ca6900b20140038cf9008e0abc68f4d1b85f206441284abf800e13d42928abe98e729244f440718f1a12cc5ae4047906a001c0238d631a35011e6b588231ad201c468e8cf90092001c3ad8d6f001618f44168d650f1621543ac834f14b609a40d28241008e1afc6394d6f9ad201c40038d1b097e34ca6b5c071000e1f5441a8d671a3535a66b7881700e2347400380e7198a354e69b87e4998b207c41180071aca1e2c1cf8d630eb6063c66287af0f62286439e846f09ea140c3ea86b31aa619ca662cd311045039e41180071aca1e2c40b8cf9198a1afc3bb8cc310320e7c0508a13000e35943c58cf90d7e330c40c88231a6235a2023c0470cae0e140a580e69a230e542ce4d0988b618c22acc16d01b901c60038d1f000e01c440f85590faa1d2e35886508ab301c440f80071aca1e2c40988230e961aec0058d110ab216c43ad474b80e2207c25d86568ab3208c00385e310021f9c6b18d0880e320d432880071ae61f54357800b1aca1e2c67c8d711032204c68e8d6b0eee02840b680710f3a1e9438586df01ba0304135833506d208a46b440719026001c6b5877702da35cc3ea86af0016006c00a8d7700e235d42b5407199f2001c6b987d51ae2206427b874b09ea204c6b5877702da35943c580a10d5e347429e855909de13b46bc870d0ea6037463680c10eb209ac24c810f06b201c26bcc0071ad61ddc00588230ed6195425f88171a220e7c2d78c130eb535de00d8015000e15b46bac443089e1e3425f83e09ae7001c6b2878b1ae220644098d1d1ad634e43bb4d719a6e35be0038d1e9adb0d1c3794abf957e1f5268ec273000e34744168d650f1635b43bb828f1ad135b668e882d04e635ae67c84c3188935a66b188049acf1acc3284d65802e006412c4d6399f2005400c8cca9ac3082c1214d5f8552033c52d4d5d819e12f452640e781ce12ec0be4d5b84520bf45bf4d5986c6355e32f8d5594621d3a6a9c2e7049135464ec88348847108c22a4d4f8726271a6a6c31504b5352e34c88349a9313fc3304d478d5e193a6a2c4ff08e1350e114844f0c4907860f08362829f03bc0a784929a830bf434683629a7f07641714c1985f6306256fc275066e2b7a69ec8130d2620d269dc181138d34e617e80a10a0612846194b4b9696207a69bc4b516b91f8e25287e29a6b063c559824c8ac302842b04cc589aa3312699c6bd0cad34c60c78c0295a72b4c32f4d2f8c0e1bc2696c01b002a118425c83e08e931bac3a44a858d6e2a12662c2c3198934ae285865c998b005c00a8cc49a5313546624d2787160faa667c0a1199d349600b8019063e096a038c43500e1348e35c86729a431a3c41a4b4b800e13d42818b4b0fc9347e3d18d1d8c7a20d268cc0150032346268dc63d0f45346611e81c89a2f12ec68ac6bf149d344e3b68754901720d432a82b10c82202a2b0c18f0ac20932688c049002a00640e281c90412090a639c4bf18e5343e34a88349a1b130c329c2c50ca5342e34b88349a13337c3ad4b51831e2d446084c45802e00546224d07897e0ee41ee48278452209a682c39f158d31ce00d801500960f7463983e09a0705b45688d0194ea159a67fc18f169133f61cf8b4899f70e841cc89c699f3202c320883499ef10dc2784cf581da053e0a7817e99e712c42404cf18322166a677c2bd19db02cc12b4ceb864a))) (q (q (ReplayFast.packedGroup 6 0x124a681c4a11a0535ce0cf82688ab302841458558866704dc1994d7187ba0f7c20883ac9adf063c6024d6b842e272a6b4c0d50925272e02089ca8ac31a842b04071851e01c266ec5d319b91f4e25687d299e317746784535808204ac02945318a62013c29a48af8b5e22ba506c5e3182915862d78a0c80e316dc2b04011802201c26adc6a31ab5039e00880e699bb1a5c66e475f8d321d7a629c69918a5315e3528c5698ab1a9462a47d385321f4a413c6a3104d1ea635187a898db1a646364d638d1a2cc26a9c4b119450e8e1c583a2999b023c6664d5187ba10bc1f04d4b967a244269ec1a311d929660208a589a731be43c44d37856231ea696c30f0ce534962818c049a430b9c04982569a3f09d41244ae782ca2b9a68ec6b317ed346629f84fb0ac5343e15e86549a1700b414a81bc9a0f033c151826c97f316f45fc4cf98d16197267bc2f315a533ae05082790495209e1778826998b1e0c5fe4b2185fa2c82623c2f30cbd2ec65aa808b13cd2d462678b3b858a195259ac0931486038a595c6bd17892c66161865495cb09dc5a84749862a19d2183c749060d2b16059825a95030bf466f8a7d8fce197a52aca0b08dd291e1b2836b040608b2506c39f0a06017a4dac6eb0dfe029245bc2b70ca922ce281865c915716dc016829502da08a4227856b0f3a1e7c38f8769153606f460985970d95229e26786549147078c0f3836a913f150c6234899854a289a44ac28b1a7122462ec86d30b360b9c0c282548bcf179c56c488d8da208b2442cb8d16a92206180850d0cc121f6285839b08dd204e15886548fff088452347a98bd6089c30f4781814209423abc5bd0daf00b414a8a7c8ccb2cc4072ca5d1a89020e177865e81030964045882c80ff058c2b3407d82220b8a039c5d90b35018e07580be8083010456240618ef6114a02fc5e3136901162ea8b3a808713fc32e40419146018402f88ab0082126c072808300fa011433280730086204c45b85a311320eb41ed8895073e12ec44f87571692140c45940618082011403184cb07560182031c045075a018602f88ab0082020403e80430b4a168c3ff8881111a19340e340438106020402180450dae2b9202fc05f0b5e2c6202fc04100fe12fc25a84bb112a226444f88a70ba62832020c0e50106020403e806100be010c0318045110a226423e84810126010445588a30756295440e88a7015a0f7c1398c510332169c3d481c3110216c4595818f15010106451864f0d76227c45b86af11661af407288851132120432a827314aa2cd4459889100fe018402f80430082018c04680a9015a21f4628833302da0bf44e0878115e335541b24ac18aaa124a442c64f010601f4022846b11460eb444288ab0d5e1aec1f088b3113e2254281849d073e22cc451807f114e2bc459d4885914601fc5608bb1112a16bc442889f141b22bc50688b69987140c59748858c9e228c5608bb1112a229c2d7839f0b32273c3f4807f0d621afc4598891116e33744ec8881141222125d8c04508d60eb4041807d07c12bb62d78bb09583228c2e988a6952f044427848af889e0e7c30e8cd90b3101fe342807f116603943378043008a17dc45b807f11662b04457868501ca0114327866510261d5c44c488d808626cc0cc8a969027132c409407f916e1a14343868b115e227c25d807e8f53010c03081d901ca0b9c022888d116619cc33a87a90bed223617382fd05e6224444682dd069e2bb2652c0b30901311611e8632956716dc0c78ab3177930e61578650985f0c5416e4c2d8ba61722189c3110626014a610c2bb057a00ca60ac6a316fd2ec62e98acc96e712d423e4889883604ec02944418d422152104c461077212e45cf888916e60eb41968419041211045b3854f0b12052c24b44418c16153422042098c1a16ac104863496e712e444489fd0fba022c2404889911211845cf84171542149c4fe8b3700a605642b9854d16ce08c454e452b96d614ac41a881f062e19c25b5c6730cde0c6440f411f97d6158c2b38447023e1bca5b3c88900121f725aecb3713fa056406b4b4b8d3e252c34989a68d3f1a1c34f894c9593118436085908b43004c00885a0957f33dc2774aad94ea11c2553c87d00121dda282c16b0a0a159a54bc08100fa070a523c2270de5001e0038cea9467001c6524a1f800e2dca190c007064128760038c2c9397001c60a49c7800e30ba033c00700cd01960038064804f001c0134069800e01a2014c007005127160038bb08057001c015452f800e14ba41ac00716d520b60038b669053001c5564823800e2a9a40fc007148d20660038a32902f001c50f46e3800e272a029c00700a500be050816d1a36038c61c86e3005d204e1d584849017149435a866e82fb04d40be4807825e04521ecc3d910071e8c3acc63d0f2d199e12b825b05760652211c6410f2d0f660038797004e00a44f986410fb906c617e866681cf0e841cc89c480e306340c389c6808f0a9c1a78b7a8037062412640198142284a00ac4d11a65001e00a80070032207c00d87d50d1620d200dc019103e005400d8d4b1025006e0038019103e005400d87a30d2220d200dc0071a4a1e2c02388290032006c00a868519f234dc155881916b2308468c8817198a0a3c3ad40478032207c68780148033001c67c80150d0a011c0058071105a) (ReplayFast.packedGroup 6 0x1a141358a5b02a6271c6ee8117146604bc09689890d3a048633989a68213190c4a682cd0d5609ac136898902a606945198ddc80b718f408488d5024214f409183af0776122424783b9138a377c4af88f1095e16fc016829b04ce0cd40ad8df31bc225341ac82991312152c02d8685169611b46a9845488db18f41dc895f0b7e12bc056845592de2b3c4c9405b8c7a25f449c829b005a16fc257808510ee22d4419863f16661f443eb87d90fb61c5c38c8a390ed6290c36f83c9079606ec1fe84550122024c0568a4501c625bc0b3839300b511561fe80f9022e0b6c27481190716108456c87711392074c1f64299895e1aac0b687d3166613d43eb87d90ed6290c1e480e30722024c236847f12dd099e2478ddf11e20a6c1dc895f005a16fc2578489138a09c451181a51466253450e89890d5605b40aa8b3301222cd43ec41238c7a048429e810911aa09141338de311e21e5c0698d83092a288c0cd81a51466126c4a689890d5605b409189fd12de0a6400481550aa602444be809309ee340423842998a7a15444be84f717661f4a091c8d5131205b4355849b0536257c2df802d166629ac3ec87db14861b7c07180e115c6021c09142678c7a042446a812102b60a6452c854d131212b413381a5138e25f40d180330862098419a853d10ee22d44198643092a1e5c42088451336264c5d9809312de136427b83db08e21f4c1c88783129a2d241a78185127209541738bdc853318f409082230b55048e4af88d516661f643d08a43093622d44198643131213640b687d308d6038c1ff81231369088e0ad843f04320796004879683c3336c2cd41bb83c2088c0de41218c7a042446a8ded1bee0eec6f9894d05320ee44af84af075e372419a879701a6377c24988f10b7e00b432587d70fb21f6c3b58a430f421b7c1e483cb07220ff4090896f073e264a062c1671879016e016805b06c606ec68581e51a75016e114822315b200fc380877d018a016c22a4121805a21dc45a8833096202b44c4848502da326422384f501c2038c2b38365044608740a281210de537de31e87971beb034c24c4dc98c7a37244788df19bce377a6e4cdeb0c7a264c6f68df10c8e1914342810911aa0eec567896f1b9214944c486ab129a37ce1ab8df29b9318f408488d50d0a19143238ded1be2264c567896f077237d46068dc89beb12140568796959f18f41dc895f005a0ebc1cf83c90ece29245058acf08de174427a866e9be7296414f83551afe09b26f8cb4b06ae0d546f7cde11bd537b66f48deb9bce12626f4c9af1bcf034c0134de5929a1aa44d04de385422dea60ac229182937861dd8009005505ee099817a9bbf0a8418e4ddd834a287424c4ddb810e03126ecc1c7038a07c4121482d905a02e40268194948b0a6c016864b148a037a67ac6f90fd929ae14d802d14d6192a084c10905462fa468380cf034a068c01480a71862024401b815301da271c1ae817382e6045a084c63d0f2e341c1518be906b6069450e834f0346033c0538c31092a12640488037097a042467a413588361acc6ec8383026a014c0f782dc9bb3106c0fa8053025e0b7a697c6091a5d375e1548a5a863b068c136431b863a0c6c0294dd586c629441244dd38d7a2d626e8c2b1055e00ca6e7c4b5092137362658dcb855e1952143c28711820a0445e428785320a1c4874cd58b2233542c3430d90520c346e4c6710cde14b40034dc78d5a08a464c4dc58ce619bc186c5f3000d0456171815302290c2e186830b00a50c6618c831700a5370e1f286f28a571ad42954b298da6176459441e183ca0782444c461097212541ef80c900650106020888898430104610452b808214aa5b5c04116d5001e0208006946701045194a1f8082287a190c041064128760208a1c938f01044e3400980820022297c0410a5d10f6020843c906b010441a4b4d80822d32414c0411051208e0208822903f010440f48198082206240bc041102d1b8e02086e2806701040194035808200d2029c04100a5201e17182dd02a6201a6e0c60b076e16aa6dfc0411396002401585aa9b7b010428e851900a536ee25b84829b7304cc6764db783ee06626dac28b199136ce02080070ce236c60fc825a9b5f1aec5ac431380820c4a6d6c1fb03f209726d5cc571aaa020a6d4c503168d18ae02083db07ae135c01946298c5218aa459c68b1165369e097815081af022c06b4b9d82b62e726d2c0410a46149c0294da393e60a9404588409b432d2c4d14d9f924a1a4c49a4d9d858234ca6c1c0d304e105460a88d829b3704c40bd4d99920e18f448543b5876a12426cbc2ff044e0d8a6cac21b038d15d62ba83829b27010431986310476117c41a88170ced364606880649b1f297432e4d8d91e619044854afb8c8223ca2aec6890b5e017a0eec0d1021a0242093c4bb092102663508503168e1fa43dd89e313c21f843888a9b0fce19a43f585d900be2bec2cd861d0c3e0e640c181dd089207fc22689b90e521d0c00289e507d6040404c8c6705ee15740934d8b881a0fc26c4c92f031e236a6c3c04d0a75361649985e3125d360e04781129b0309fc19b8c54906f16bc1cf849d106d35fe0208009004d35f60c78d1e971f2e3c4b184ff12e135ee6bc84f309da04bc209853a9af310b420484669aef0cb427984ed025e105c29d4d75819a)) (q (ReplayFast.packedGroup 6 0x1a2c4c144a98d121a844c444a393421a344a3448d8a0625fa23fc05b134511b60278051066111560c78289037105160b18567028a038221ec6c1197d0ed61aa838485330c942fa867085272afc5d484f0851b016c4d2426f8d3e252434689a484bb12dc652424d896e09340598481082e14bc003819304b909360598dba844703f45e54215877216aa02dc63d0c7e016c49141ff842a069a0f6ccaf0ba6336a0bac15505ca2e740f681d882cf00240d28d8282bf033c154826e824b12cc1da410982da0bf44008a4681df120c43080b68177129c25188c280b7379c0b3805b0c7a242c05d894d051a042424a83b912be04941368271066a05d439a874f0fa2088c3258b33094612a446a896f131203bc054879681df03bc6a9815f134e076e17e836482eb18f40b38493092a0494138815b066a09b41dc83bb00b6242c05d894d051a04243218de10f2e0d64105817512721c5c1748add0e9e092c0c283650126057c077803503860b32077c2ad006e03ba0bac33500120d6449c82e9049626dc16b41258c7a059c24a83b912be124c02d890b0176253414681090c8606940d18a1d146623c43cb815b02aa26242df808504d60244254864b059a024c3e880a914161cd4092896e82cf016c31e80bb021205d40b385a70936242c4a6828d0772257c47885bf0c961f4439a848d04e2062c49c8bbd1325059e31e81750772257c246849b00b6242c05d894d051a042445a88330352068c18e8271055a0cd446a818b12720ba4126836318d60d944c48167096225bc050824b0e661cec39a86e114321f4416a84730c96076c0ff839b0b722232126c28d0c7a1d44520864b044716cc4c9418b877610f41ac835b1b7d05d66f3849b00b618f448580bb129a0a340848499132605d44af84c113fa23544b7818b11e22ecc40241758c7a264c24c849b02ea23c40c5c1a30b56088c138417580b618f448580bb129a0a3408485b30c961f4452486430352063c0ba89e9033625bc54482cd04d905d602d863d1216063c148864b14d61f4446a8a49019e2a244f4896e8177016c31e890b0316068c47882910336042405d81750b4a266c3cb89931766034c0c784950936192c3e887d7149228e42cd8073036a17444d3821b0d6e18ca0c5c0bb0c7a062c12681e506aa191c0138270849b05d430585aa831703541ab827082eb03b46f4417384e2360c01340ed86ae0d546f040bb81761d6406986470fa603b46f08357135d03b602d863d121623c414889a101a627f44af85b908d6042445a88331bea2a2424a853d11aa126c2588b33005a26243e887d70fb2113c39a876b0f420f342b58563072205a427a840301da323412640ed8316063c64440bb8c7a26844b780bb0eb2042431e805b1216021406987d311e20a442dd80ed11aa0284253864b0fa2282c39a812481db034c3e98647012230c41548dd716ca00dc14c80ed138e05ca092c877116a049205dc63d12de26840848877116a016c48580930176262424f8759010a034c3e988f1052216ec32587d114161cd4092c47108e60934125812501ce264a05ec0cf063902ee31e89a10212016c05e86b9134e05d423680ba82eb2e1c049896f1216034c22a87d311aa02fc4788293094e04e42dd864b0fa2282c6a2897d0a9613ba084c63d00b61a14084817508fe268435386a91312253405ec0bd01a611543e980bf009a04c409b864704820e0c1ab80091bc215346fa4647834a0d546c140bd817602f40678c31097a05e402781391956124a23fc1750212191c342863d00b611fc4d38b4b0d3a262432480bb017a30c41548179160204dc1c3823d006d192604980d30fa619241dc88888fa70a9c18e464992be25bc48588f11426264a322c34f05bd1156069845488ff18f40ba896f0212024c324864700b6242c23f84f5027211c405e80bf0f12034c39e824d1326063c47882ad063911fe31e817512de042404986490c8a1a1402d890b0fa623c423f867705ce04dc12580bf0e7230c44e7895f1a62264a3e9c63d02ea0424342805b03460a6415680bf026e19ca0bac10901261924322868500b618f44858175129a2d2c35486ab1342262425885250a5611f449c839105d2092c39c89cf0d3619dc380c5d110f11a6e5a6866e82eb18f40ba89890d4e1a744d08819134d11fe2e88d35132511b6067845598620aa4580831d006d05d631e817503460a9c14cc26d01a61e5a0bac05b0c7a1a14084836d0962024c3248645121623c40ba89a70a4a19bc133c47d083220f20bac993138634d2084c63d021223c40ba82670532269c34e869b13122684258823d155603c401a836d9bce27f214cc2671aa6262435388191341099e4a68b4b0d56354c4c441758c7a042447881a30c92016c485896f0f2e034c0488d83063a03e419a82ad054e23544a68b4b01421aa435589a1131214ac49c82e9189d04266f3810882471a6c4d041218ba62ad2084c63d0f2e06a431e8091021230c401b8121129a1aac4c484bd1aba124c24a80ef02aa37840ba81a5022e0d646c141218552048c136410983521a1431e805b0212099c6c1826d02a60d3c1b68355001237846fa854d0aa2262408b869d025e0482133c63d04ce169c24c4267834a1a140aa8a3300122624218843f0d4e1a744d089a704ce207c3184267825e04b43394123834a) (ReplayFast.packedGroup 6 0x242c4af88f100e22352753c943125e24044c9896512fe232c19e8c7c9d4b113c050816d14ad07862e981e09d4721d449c4ea193123a7e32089169d3b1abc14c86e31b893a6e13b828f11793a6649b896d134e261c469894b1212362463e4e978fa6264a74ac511098e11f2749ce0310813a461cf895e9d1f07c40f9825a9d1b1a8c0414bcd89aa2f32530c39f04ae0954049818514c13a2e7118da89d130ba45814c7398e61d9a6d3c4ed1b4e13ca743c7b50f813a1649e88f7160e2302741c43907e13a064c0816d119939fe0fb8e7d825a014a73dc917122623cc5fe88bc9c17064c705470f811e1c3c279840d09dd394620684f289d713ac7284e799c5e266273bcb631c1e123471785d9010624f46d489409cdf05dc2c64c4f989e197a72cc95d1cb239ba064c0c9004d39d64a08a3b125912b61738676894f12b425389629a3f16745038d1e982f056c60b421184220b7a542c30b06a20e0a1a4c335067a0d244a48a85123d39ce03d80770ad92a1640b82a7150933c667886e519a539c628385ed0cb917be48182f312610bd62f782f50cbd0afe15f8179070d39be4938a3b127539b614a8c529cd71dec7354881868a220228bc35b06b2145a735c9b908a605942b44e6980ee01e41b44e6780121d6a22ec45d0839399600386749adb07ac0ca4881910235b2731c3a10bda1662448ca4914622242730c30f0ced12be0c78072817702ec46284af129d37ce6f9826a9cbf02b42424e5d8c82247260ac2ef1829031e06380269cb70a4414d88ba935726ac4d24e599caa257272bc3f1152d39564a7850312a51e8e18b86e28a2704444e88ce305be13cc6de85130276103429d451780121e8a289c5130a2d37961a88de49ca714645b34e5199c636f2727c6f10e5a08ba6c3c0511b0d393616f82e304220762725c94905fa241a5d3cba7186939264b1844f129d262e4cd89031ac62512189cb6703d60c4a24bc02b004e125a43cc8e712aa262c4bf46a791c2259c4b2893d03da23ea190c6b306411a3e353868f10f1391e372807299bf337c3f34e3d8d3a38f44cf4e45856e0952721c43f0c1d390648b8503122538f64cc895d12da264471e89869c5f38bc4c04de5846e0e0a655cbdd134e2624352894c8d5725544b284a511951a4e34989a5133a1a5c4a4469399563792348c691134a252434c89848d231aac349869112811aae4c486ab129938fe2e98e3d8bfa22ba71dc8fb031e2382189c31305b926ae48f834312910a164d58281050a237271cc641123538de344899a9a7f34fc4774e1f9c3e25a271ac2fd172138ce18482b49c63250c2ec89449c5f140c4b34e2d8bfa24724c5cbf9131538ae47289411c5333744c04e27834a09a25ecc91d11b22f644874e259bd20a4c5d4811380da044a324c5e30c91388e37285989c430a944204e1f933e140c4c14e1d8cc2313c49c88f51ac6249270dc661189e24b447a8b5f124938666278e0711e9385e2a584ec9c2b249c19e893a9c27175430f4e11811e009a61acc351271383e49b892d0a0624a2706c939134e253456780829c170a8412a41e38c4a078c30e4e09918a23845f2893c9c0f0bf44924e05978e2272700ce0112251f663ec88e69c07022c0134e01866e24f26ffc5e3188d37f621c8ba89bf7125406987589bf324941a1890c9bef05c45644ded892a022c4e24de989da13c46ebc1550225192e30682370c9537264c288d1094225aa6ddc64112413686497833d1285362649b833d12953576498833d128934fe0c7890896c730fc3308b4716c534ee582893a9a6b0d6469f4cdb99b634d44c18697128134d634a8699128d336e4c489a10d5a253265fc98912de242c4a68d0311a932ae349868f128d145e28b8052900b128c4024ca5827204ec12d4c8d92d2258c356893c99130a8c12c415382ae054c0488064989f0bcc17788f6987f24bc51d8942987b1b1c5294bdd97ba261c34c894a97bb1a34345894097971acc4ff4bb38d66302a5c3c23b10892d9e189825a96cb054c2774a8993a22a242764b4d96aa12d404584948faf24d44cb89a3133a1f5c4834b4b8cc2140c4b38b9112d12cd624c849109863332599c939134e242c5678c468247048c4d389a30d1e267a572cc3f12152b7616b89348947128c34f86a312992b3e4cd85d5134107960f2864116cd2a260348ba894d7016c49a8949130a234416b8c5b18a5292e6c488f4948b292c6094a418aa226de6f08d7f092926d6249849101a600aa4d6c93519ee241a446cab311e122262bb85790c6d200e004880284f709ec48f8275129109ee13d89ac90f31a444c146a79342262435389a490c3264c4b7895f134e26842b08988908b1adc31b412382462694344899c8227023408944a98952269c4cf8695130d20f6432865e865f013c028832e900b269c4cf869712951f6e4a182fd1201048e34381228fb308a44a147d78baa311a34ec8650d3a26423e9c64112311f4652487c30c82244448d8917123a2fe446c4759851a1aa602d8641123d1a7e34484a28d3b26642e9899e8c971b0431b41138256044a2dfc5a5134a16fc4d3464985e62b92323c933128e24144c18c7d119d18fe14f82548b7f1a744c4448d891a25922d2c5bf0b4a268a2dfc6870d22261a15ac2b519d916ee1378da08b4b1a2c4c244c185760952254c4a91342)))) (q (q (q (ReplayFast.packedGroup 6 0xca211c4230fb9084e307800b0aa2084c01584891bc204443278f470ca936fe46488c31c7e23326c3c8611c7a19044898917123a24442b08918972f0d7c5c5460f8016009466d860f0b4610ec0158dbf02220ee424784890422024432a82e704a604dc13980bf1e160b145cb896f1216257c4788b031325183e00585510427084c52c860f0b55084e1098dbf0b56019c537c20f14dd084e721821314de019a542c06b171515f62be8a84987735b41714ba19342264c2d7895e972f190471c8e2d0fa51f6e33085e30fb52e2e77e82e48aef15dc2bd864e965b264c576895e804b152c005c00b0a7600943c54797931a233c475801912b11e363cb89688a770eec0934513934223c45bc899287df25642fe8956879f309c4c9407d879e1622005c00b0f461e2c08889d1004a13cc6c3806f07de01f2012c111004a2742206c04f1741002e005806f00d204444e884f3081a144c6c3807d8a76076409d807c8a27002c034811109e610d44e8840d00de01b4289831900fa2e5c5c58df506bd002e00584a918761e3408880259ca22cb2005c5130c1e002c66d835306a236fa005c78d0a3e2a842338b2d004a00ac1ed800a8c1f08643074e2d9c5a3c4261dc4a9187535ee16081a104660702696c6b3146d1e364e8878d001514e63598d2c8a2714e4289878a8a7335ec28f83191da20eec24c85390f153b4628f8b2d0f1535ee4e8878a9aef25bc4af890b11e2235400c89929877002c6bb8d7b005600941ed4a899da2260a3cbc5fd12cd1e4661d89888f1b27442768a89005600946bc83da87a719541e981c680171e443cb800b0f7e1f943b98e3f0f193d4e76c893c9ea31aec7624d73855e35ca2c2c6bb0b0a3b1401a4f4f92da26444ae890911de0064469423f847e07a40f982dc9e9b07e40cc4f4b84ea2b527a4c0a1049d3d1e1bb821080c704440048091042204dc0314f45904a219c45286f29e87208443188a10de51e2e015802709311d6e4e284c30fca1d6c3c687730f7e1ddc038878a9e8309e45834f3f858227da09ac6b3026a34b2785c0cf05623c2c5f44f3d846a067c0e3498b8a06262a108c21105c528be1738a2e841b18ec318820d047d3cee32089108f471abc3d18b6b0a42207a79cc5d912053cde06a8d7e9e6b23cc44a88bc9e67198432f8e790bb21232798cb3509e5262e4c58da9128619746b1898b0bb22402797c6af18713cb6796894f0942230a796c49d09562312795c4a102da15ac30d836887bb0f7c1ee841108cd3ca649c8c3512de3b544c44f27925a258c4a088c911fe0ba455e4f2598a622ea791c2c514f13c8649e88c504fe244a76fcedf124d3c5e78b89449e3f25fc4c1895315da260278dcf1b13e53c764938d4311b53c6e52c8a3c9e33272c6ec4ea992de3aa44c44d8b89e6362c277402f894200ba78bc9811d022f842b546a78d4e25a24cac981132a255c46688ab11d135ce1ac8d729e2b174c5bc4f1384ea09f446b4f1191e6246c487891d03da236276cc9471db2250a787c9191236174c48e4f0d841a071a785ca5904d93c26013802904d935be4788d6f11a93c1e1618c7a9e0b1eb42384f039b76269a780cd6d032a07dc03e4eff992215b277ecce303b1088619f822106d1324e22787ff0c4906c664981b082d305a42b34efb82ca15aa017c7830e161cdc0174ef98442187a3d1c66f0f4619c277bc4d10ca93bd60b68c4a99a3066c6684ef38582195a2c2c2c10b0a3672778c94d157a2352777c943157a232a5b0c63916c218ca776cc4b0cb934ce16184d71a653bae004878c9dd3232434c88d49dcf0ba455e8bbd11713b963578d0c9c6b24f435289628e0b028c38248818d1a2202084c6a5021122ae25588aa98ef1a8c71a4a418aa629020bac15b02e904d609a8b8a978f1a5c63b42b98d1a0122126c2b904990a6635a8299106a3712017c28b005d047e5e3811e82130a2c08446e98d421ba22c2c6c10b0930761458c1c9c1b20147064dab8d1636aa455c6ad1155393e2638cb28cdb01e4727417580d605d2090c5b1024104d6336813497f31a545fc4db380a236ca189c0510625389623d8e2496cb056c5b24019894a00626cbc6a31b2d156625085589a331a2c68c4d938d82364a4e3c1a5138d2e1e2fa8b8681e312f40784a1d834a28725d3c2cf174d3b061b08ec084f7091413d4a8b853e2a2a693c3f91a4d01060fd80409dc701dc03c836a9dc308b41b34edf9c2a254c49d88f918fa230a76ec953127623e463688c29db7103c2fb4ed992822514457893a9daf0cf43234ed591aa242c63e894c9da739744d04ed1931a2414467895900e223aa754cea9132522be2e988ae9d9f1a6468144638c7610cc2314ecd91fe23dc34c890a9d573aac4824c37922623cc48b8c3711793b2e34589389d93258c345896e9d8f28ec6aa8c569d6725bc4a6890b1d66269a762c4d50ca53b0e26a88129d833ad413f88ba9d7f0af463d4ebd889a15b275dc2c518f53ae635f8bc589aa2f1275bce23010536de15286508b0b08f40e48db703320e1c0fc85849d6b09d413c88c090ab259447d896910aa2382757c7ed0dbe3602700c93d1c023abc4894eb1929a3ac44854e7f8172095c12c832f1cfd02e6046812b01713ace4c48eb1912a2352757c27f18a93ab620d84130c753aae47b86ad11fd191e32389689d53) (ReplayFast.packedGroup 6 0x1d743b086f1007e10ac0f146d199ee381c569433399c60ccc16f44478c82090e48b853f1229042625a82430126120427a8e1b01df3dac3f64049896a012424080b78906105c1d54049896a012429e89e7011603bc05b804f075501265fb8685096a1954160827301a22e7402489a7130e234c4908909129605b41a18adb06c901265d887370fce1cec3d080d1096a195413982c117ee1a145ce8109106621dc45a894d1312264c4af88d51216248c17e84ab02da2e945f5856b0ace0d0419f84470a121bc40248ad882132fdc34284b50caa0b040d48afb0fa62b7c669864113b22cc44048887117a245c2f685090da204225d8c0d1096a195413982c101262b2c56f80d1096a195413982c101262b2c57d8adb04952e7604987510e6e2b2c57d80930ea21cdc565824b15b62b7e320890e95b70bf46dd4acb929a242c56589a684873da43a886410e6e23cc4878bef1219034625a85e717ee1a1435986b10caa3c8c50482af01a2090c27a852d0a3619ac1d584831c0637b44f383bb0a7a15545ce8f6d134225344c4895f11aa242c491893902da12ac2278eff15bd090e7918bf7096a195415786b101a200d450486b30bce2dcc5aa8c9515b63d9432983bb0756013c02880b71762155403582430b4e070a7b6cf670ff63dae36f8f698c8232127b3ce390c822474487890d0bfa2ac2329c495092205643294f6587563d8e028819898370ba460d8ade990b245c47988bd121e31b44864c6189ea2dca56dcc850a363182329c0d7090214b41d545e78d5e2fda068cb5d13fa2cdc04580d1190a15545dd843f037e08522c2c585051917962f285e68b0b0ef4748896f13261e0c3298adb0b0a26247b2818f1ec53d963c1899312de0ef4748865315b616144c4866913d22a647b1c8f11ec311cc23780a10a06235477289a68b0b2b6c1de82451ec225342c28eb91aed2b6e4d0866912de2b6c4c947a389aa193a329c3bd0cd23d943298ba11ec6269a329c96f094a235424e89890936264c39b86b10ca6302c3d1894c9ecb25bc25288d5093a26247b08eb912993d8e4b784a511aa126c1de8e91132626842f18c111afb2cec47846538d622f346058653124625346be88f08f47264c4b7805b134a19a43d189a115b72bb44cd47a385d224e417e89a7077a3a444b787831ec21e8c4c4897d093a2b6a7b0cf61077a25bc4c983610cd23d8c7a888f1031e2a644f44f638e6e3bc27b0c2fd05d2269c29589389ebf11ac5484f5d831e16c42f1856e9eb71cdc55e896e82d313f40b44f5992ca25cc27b897e9eaf2e3c4bd898709ee25b27aacf2d12a612944644f4b920225cc4bf8f4789ee340a18bc6710cde0c5c41a4db993920bec56c4a8d8752121a1ecc0a707b11a3e347899d151a2612119c1a10466071a19cc21d0672326207bc0b5057a133c6dc80f6935311bc4b740cd892603344d44f1f8caa3c6616282c1055e0aec78f800b1e320b0478f800b129a0aec485896f058a235449c82e9157a1cec50c80a10a9626fc4af84a51d2211ca78fc2bb121625bc1578923058a235405082c1129a09cc4be8f1f131232cc4d382fd09fe3d2c794c6850c9d3c7e60c864e9e333ca47598d4719b53066342890b129a23544b788771066155c0b6889509ee33a425089a7197e30143c48a0b0d5e150439e86df0f36268460c822115c63af2788ca910ca9039e07384729c3b1a941b082451c393c364868c4711e53bf60ea85cc9d2325bc74889929d5f26f44b54083810630543f388e911ce237c3348aec9bb309fc4684d2b8bd234aa42ac8551251369e4b3896912ca39244a785af1bb230b265dc0a115a931ae7578a3a894f043c6c5449f894e231424f88c8935300243c5486d92c624f447d8c6b1189187e0f581d8844f089c2eb861e8b6b26a44a245b38b6626742da898c8b6721b465d88ec8b5b16b44ce898d0b6625622d6c5ad1b4e256a4dec95b073e263a2dcc963137a25fa2d6c5ad0b7126a649d8aed12850a0614089a886630bac373413386fe0e14185831b03f604cc1984ed18a06386a66cccd90d953a1e65789429caf26044bf88ff195e2392724ce4912d132c63398cb10cdd394678f89629c5b38b427945b58b6a23aa6d8c0411b6138b621a8d8a93bb17244ee883c9a4f0e8c4ed8d26880739940038db087fb100c1fe856296d32da433a4cb196ea32c26ecce870c3904360868d8a8b7316e44aa4da78b5e263a5edc44b17b535ae4cb898f0bb2268a0a8cda707e2362c0278150994306842d54ba382d60d925b3cb67062207ac1714b9783463762537c94b11de264449b8909045220b60c782e91ba91f5614488b88f7f0bf47a547778b62017a3adcf191ad63c32233c4cf1a1d0f5e23383d68c1f29242278ca08af3249c49985bd11b5108e416884087a719442bc8654842726544a24063927a23844a7896511562312014c2bb07a500964b18e0912d1002e0058025021e056c54240258426018c663802500c6084c3d1800b0aa23c2c014800906b2059a014c0270f7e00a43f280670fbe1f543bb89f3112a3142031c2130016009421186bd1e7e27e4328864f0c1e154424580628c1f009c4f6875a8847009410987a30016108c0888b9700de1834108860f174616ac52c8a6e9747123c244809104a61952307c40d1746395a074c3b9097e35c424a865501d2)) (q (ReplayFast.packedGroup 6 0x257c06084ab005a03843af87088cc713ac2258c21071a27e42ad894d132605b4331879b0ebf28c45a3899a8cc7159c2b484ab08862c3c4af455b89d6112c15e88d489d71d7c22582bb054a196456d855b0996193c61082bd04e627c44fc8b0f166e0ee44fe8b5d08b218b42d58159169a29642aa84eb0cc51d7e22582a513e23a7a2adc44b054a27c474f89f9071a112c15282bb0cb22b6c3af855b057a27c45d78641121e090c4888bb702da12ac776455b8c821f742ad80ad1e02394a3afc44b054a0af413989f113f23a7c331c75f0cc621d23afc38d13f22d8a331c7ed0dbe2ebc5d38c5515bd112e1c689f113f219543288af509361a145138881145e2a442258c3b14f612fc01a86630a7e231c49f875f1255198e4a688d5127205b47ba8a3a889727e44f8838d0caa2bd45138a2f152219443428a7b097e00d461f844b138625344c989a711aa257c74889390cc61f9c33487830b3e1f8c0c28afc889727e41c68af50ca21a145138a2f13e219544408a9114f612fc01a8c3f0a7a15142a18d4712962644469895d1cda26646c4816d0cf6112c6038789173a1b7c5d84c0789362bba5cec7890dbe19041b38b9d1241112e73f893712ba21cc458849b05ce112c4dc81d104ae024c23b877f0f6a173c1f184f2889724dc4a582eb05da234c0b6882f1162126c373844b180e15b2198c2ed0661351e57a8a2f13f20e343288685144e27c432a8a9114f612fc01a8c3f09362d8c3f387831a8e250c577893a9a8f2bd451389f9071a19443428a2f16c61f9c3c189f10caa2a4453d84bf006a30fc24d8d47124e2bbc4974d4795ea28bc4fc89f1071a19545138a910ca21a1453d84bf006a30fc24d8a3b0fce1e0c3af88cb15de230a3afcaf5144e1944342838d14761fb436f87e70f060bbc19e89f9145e27c432a8a9114f612fc01a8c3f093605b43af8d8106ce086c6a3891915de24426a3caa911be2bbc4734c3f927a25bc4b689291e42231451d833d05de3b1c0b687ed052a1b7c4708367173b068c6ca4a918ca21a144c38e750fce1e0c53d84bf1ed928be4408a270ca21a1457a8655071a27c40058a7b097e2a4451789869523126c5ce8c3b0cba1f9c3348783187e14fc5488e9108dd30fe4b0895112e6231c3f1839f0126167c0c282589877269c29f897a973b270c29f8f6491032bd451386510d0a195424d838d13e227e44408963127a25b453d88c502da159c3cd8a311c45220657a86510d0a19541c689f113f230ec44084bf145f29ec4f8897f144e1944342838d13022d1c52e8f6c910327e41c686550ca21a14513849b1102253453d84bf11aa3a440b68b9c910327e44f8838d0caa2bd432886851876126c5178a0b0f061e6c3f385670ac633e42008b6313f227c41c6865515ea19443428a2718761e0c3f3866103ce126c505879b1c0a1dfc3888a05001629ec7b28c3f09c60f9c5a385c310c620844a188810d0530fe7408944945f27e44f8838d0caa2bd43288685144e30ec24d8a7b097e11bc61f800b1a8e0e7c4a188cb145e25ca6a3c93b11862544517c16d1a8a159c049879b145e095a61fcc3f073e24ec4618ef51cb130fe4a188cb1dea30fa61dc49b130e252c4c88a7b097e234c4ae816d0ace301e603879c97b737046bf438d871a299425a8bda976b2ed44d34bdb871a299426189f1071a0a9457a8f5714ca2f6c2458553138e09b25edc9f109ea0e341528af51eae002c4fc8e7f09dd27a6420808b08451f4e18e848b09dd0e364f889f9071a0aec4d98a0915ea1a1479184b51eae1f4c0058e0f13d239dc3f686df0c8238044c449e993e20e3415d8af5141212d47b887d39c8224822adc7dd1cbe325454b438d89ea0e342ad8b55015a27122adc4b5071b3dbc56d8e9d029213dc3e941bb95b6351c25f849b15ea09cc61d8e9d14f627c44fc8ca51d4237e40a4816d03761a6443b88b511e2264c4be8a9912be3a44016846f0efe1e143c48711139e1dac37c8c130792038c062855b0896025c271838d002227a20ddc1bb0fa725f419cc641122906ee0b68ba7037614fc2b3879d0f0611bc32087d3073e24420ddc83310ee22d447889391532257c748802d08de1e143c48a0b14721dac37c86df0f36304c0628339037605145ed4adb94f600cc4f889f919563dbc56d8f571e063dcc4a6896f11aa12840b68f75138619727bac96f0fce1fac3c187a108de15b47488443161d3dce4fc8adf14f62ebc4f88f5702da190448982430942159c3cd8a311ed2197256dcf6f13f227c453d800b1ee63c0c56d8ea298d7190449c4adb99562b6c4a6892318d6235256dcadf195621a43208ada9e4324f4462896f1e423b1c4944f7393f2002c7b789f1195629ec7078f030a06380449e874f05de28c47994f718c82269a700c5031c0223127b7c9f11d413db64b185b91eaa11ba711c965168e259a652c90f0c82253261dc6af16d60c54338881f194a04bc61d4df9917a190446a4c358b6e0e7c7114ba7986a2e9c6fc4f6b924a1a3449b4f69976e24824e1c9c3134d3d964b9897b0bb225d277fcd4508e639b64ae839f1321386e4b9896111c625441cf85b7158d381e48a8343127d2fae4a584ff12792ec646988ef129639b449b4b9d97be159a331c2ef0cc52b6e48b890f1246248445e8ec7121911e62a784bb0925054e23c815283c7) (ReplayFast.packedGroup 6 0x29c60387010d0a1abc33582f911f6241447f88fd11ee242c29f839b0f361e6438c8a0509ca03e416f833515ca1a0a1cdcb0511f23aec58588ba85f3002c29887010d5e301c17c89891e46190456d891685f32e5c00585310e021abc3428c07014e13d47918c1105f20e6c4a38d03119d0e6e00584f50a62029c60387010d5e2e5c7918c1105f20e6c5fe88c115be3cb423b4adf897e372c60c439b8d0a282c3cd8b05073612fc6e58adf183319046284c11929a25f44d088d5051633a460c8a0b12461e6c1578c29161a0e6a17cc6850a7e25dc46380a10a7e24fc145816d0942216c40d85451822254425f8dcb0486381c60e82fb05f211c43c48a0b0dbe1e6c1108ebc982330a4662879c972f3c8c00585310e0225bc3578c070c82244c56dc2af1ae62c3401a8b968e03301c0058531014e13d46088adb0acb3cbc0a4864f093619441398d0d16b23cbc7508ca518a231547668ee90d3202840b6897d12be33a43c287891416273c37c873d0f36038c675856507820f1417387010ce1314647988bd1d9e248a56dcc11180e002c29880a709ea314465f8d0d19c21944157891d121e23cc45e86ad1a0511de66d8adb08ee058a56dc8cb1e96250a23bcadb08ee241457a88fc88ef0e7c56d8477127e2bd44a34adb95b6233a23bc0a102da340423b4ce1997e30e448b4cd197fa282c3cd8d031a7532fe00585310ca20b146088c07014e13d466d8c558c8232fa628c651055e05223e3c7c70ac530460058c1112c6258429f896e98531ab46144c3f920a22ec47f8eab11ee30a447c4c118a7a301c0058531014e30444be89891216343446a8ce90f17282c3cd87890e7a1be44c4894d16b2257c27a88d50ab2030461d8f2f124633ac1738671103e04e4097878a987726244a68cdb134230a62278a448f1702443c54c11801630e42234c07801634b42984c058f422ffa5e0c30f05b92eee7ad87e681cb25bc4b189611c92346204fc0e50085025e2528d4508de21f404f80971a9d0dbe3608e6e82f70dbc0bd4bb7816a149c2404bb191aa17f446640279762126c24a8bb7004d127e24f8dc8976f2ec424d8dfa97630ee405dc0bb11a225ac252895a973b14fc4b14b8992a614fc4af4b71932625fc29f897286a70d4c3f24b63922a13dc48b4b5d8932124c1dc84d896a7056c5a940698d662892033c5fd13390196032806900ce1f925a6c18f04ee2c1c5038d30962b183430587e4958325cc2d888e2952f26442d888ee83d307a412049d185462fa23efc3b90fbe12fc24a80d315bd184e22786a109f6160224bc8e9055e246a20cc6130c2e0daa201c4bb19650d7e55e8ceb121d0c4e12282e904920c4c7738e3a86273bbc4b241ef856e2852057c41908f902ae1cf88c2814f2d3424b80af0d62029c18a831306be02e405582e31c9a01440f785330e910d7e24b80af0d620c543338051009a14cc201431386262d3424b80af0d661ac418a80ad162a12d40688b711c4235b41af82e300de023c5604807854a095a24bcb4d0016125c4e88a97181e397a189cb4d062a1c8404683130ccd07ae0fc8194815f0c5433980af03d6125e28d800a815f0c543388673083602bc0298ce1011a36ca057c04d015d07ae18a86710ce6106c40381ef00a602be09c8666814f0c5415e8ced04aa095c00580af014e04540f58053092e19c420d8672892f0c543588496969b01a403380650011125e15e8257014e33b400584c300d2019424b4115862a045256dcadb1609045608a8c2e95fb12d41dc8b3707bb2eec1ee4af589ee2ffc56dca7516b52a9e48d8aed12312a4635085e3170929160b684ab0ad9284e4aa85d312ad272e5c48964936f1314673480389ee30123f2c0091005079611e8b82801300240f2477389962d0a004c0090ee612d44e24773948a0abc6bf89cb13e62a447338c51154e00243f280a1136e35fc4f6877314263baa548c2b1148b002478449b7893626da24bc555092d220656d88218576112a3b1c491092a154c2a88ccd042235fa3a1c3b91ae1175e4b78503134d0e6e342816282d3257c0b18bc31e75058e4af88f9127611ac2ab88c31dbe002c4a884f70a7e340a008c4f715062d6479689b30c222a3c0088821114225544c988cb11ce113c34a853f005a2ffc3ce879b0f3e1e0c3b487191536304c1e584e307360e4c21283b30ec61d0c1f68bf90bae1b9c04f8470802313dc5418b591e5a00441cf888108de235450586950a7e30a2008c61116b22a3c27b8a831e5a230c4af881510a6237c34a853f0022159c2b1816902c605b449d82b70c82244453e833515221fd43f98783146211c40498a4495231a5434186050c2a1134420818d01263c142cd4a7d856e28be4f48a2280231a54429889309ee1e743cd87a50f061c7c51886df08de11c45e083990126027c04b8011145e24ec15b8f3b148b2a2c12b895d05ce3522517c229052a19046e381b512220cd46684881894213dc54f839f089e11bc3c28a0b0ed61e6c60988f10d2a14fc58241bb88960e3415281ba8fbb0e7c2db84a1089e29145764681889e16c44558c130ede1da436f87c51b8e1a046a1475f92c225c42b0897a8dcb1afc2688ef28cc719743728c108ab715bc53e44eb93e213ac4c4855b0cc614f4275865908960aec1528273071a27e456d894d132623c40b68b3713ce))) (q (q (ReplayFast.packedGroup 6 0x23c24c47d1881e2da22dacb590256271420a800b196226cc337867303f63b6c6f4884104e613c407c8e21143e14f42e882e71c2e2a3c66d81490b6a26844ac898d0fa22b322daccdb029216d44cd8a6d931223544af89930fba23c22daccd91ece1f443f987fb0b6a394438b86df16ee314c45e4415938a0c843598a370ce629b4019881713ae10543a08e17161e0ca47544cfd92d21a544b14cd9926224a445f892d126624bc46d87dd124d0ca632083291231271628d8b73138a146c7128b54990b38e44cd49c5896a146c23e829302222712620c5bd0452174c66c8cae9873063c24e8cfc986f26844d3895f1326127459e46638b7a0e7c3314c2390023d743f346638bc6198a332cb8f0cc92f0e49488bf124e236c00c892e977f3cb45fe846f015702ac4654a6f94de267a3eacb9d11821f5445d4b9d973a0a3c14588dc973b23dc14a88d696d724f44a08bfd11811c06380896e82c7058c4a74a7594ea30a2584cec11d6a23da53fc92b125222fc67488f494a33b5449c488d929624f44a08cab1da121161f38dc2905322fc255892c8f172efc27146af8a52205a34dc2371089194e26a8a7e8bcf2e744b044e189221254329815901af035c24143759052149434d8ca2865323cc46c8913117a00644884323969a063c4018952827723ec49e896311c224a44628bbd14a231b2095c6af0c9e12fc35783290276207c0958673064637145b585d106ea242c4c98939129a22344af43758bce1abc32882730c9e0ca409d881f025619cc19182e71b8a2dac2e8878b0976104c26182c704be2f0c270842706ea230447b807112790dd621385b706ea2c2447d43758d320e7c2cc87b10e7a1b7c1ba8ba51dce22fa5e1c94f17c61a6476f4b09956624a23c5c5e70d5e193c194813b103e04ac339812d064637145b585f30ba22e9c5e184bb1b42385420984270f16159427884ef086e0fc23c5c78b141f230447b801912791e2e29f833d0d3223d44948f47117d159649f833d1255111e46d85b7124d0dd647f88f51e4a23da048c09100c90ca6357864f09761abc32784bf0276207c357812b0ce60c8c5b58c39174e193c24d865104e63b946e282e70bce0ca4320890f122e243434c8c368653242c4c4896f1d223bc45078f6082d33214491412b827617d429786e3104613d435786510c9e126c194812b1dca0abc79f84bf0aca14f4223890b131225bc748878b1ec104ae09d85f50082207c09786af0ca20dd40b48bc30e820ca4139812b0c9d0b7e6b7890a825717d429786e3104613d42e886af025505a669a82de825712fc754849b082605a409584e192861a64753412b9d5204ac213c8dd11ae236c45c88e1067a1a6463e41699276253c34c81688257109c47e88fb117614fc1cf8bdf0255109e2db818f0b361ebc3d88a190e7a3a141898b5b1251104e25f88ff11ca254c5528941156624b21bac3290d5e1944327813b0bea14bc4118375058e12fc20986411aed104e479891911b2245c611891100e2244a1bac4c30c9d0ca6357813b0bea14bc4d981ba85f30aec12b413b8d5e19bc338813b0c9e0be402981f30c7615fc25f846285f31abc328813b00a23ab4294852d08260dd410682f913660ca2095c8ff11ee3b3458441158ba616c434b8af30f8a19a42cd81850f861edc6168cdd07f219043e08a050d06109c4f1805b0b421c5c51881ed09b6152426e853f09c22d1c08a81d105ae0b9c6208d010dba220c421812a9a0322b4437812a9883221c423812b866226e208ac5d30b621a5c57987c50cd2166c0c286410f861edc4f181cb00b607846208115126a243449684bb0d62294a08ac3151a9a0b8c046812b022931064d18921130e30fe25d8a6483c316c42e98af30f861edc4f181cb0f8a016c3e686df0cd207b448388f5187e0cd41a181e111fa31041c88cdc83c307b447a8c3f068a0d1c42188830b62174c57987c30f6e278c61683e713721ca40f0818d030e0752620c8f3045206a40058e9505ba395c173880f117621445f44c3f8b62174c57987c500b607b448387c30f6e30b41f187cb0f421f045028a310cd20d8430881a90d0614f432088f31a0223f40058c4109da144459b84f5187d340626e853f168e395c201890899cf05e4360838699c323a42ec88e6876b08dc1da401b8036346c6dc8250815702ac4624cc58d7219da65fc6c71b6d0f761ee8490996b16f46a14c7389aa195236dc6890b7a0a5411482ef067a1b6c36b40e58b7a304c3b5879f01c909061c083870416090262ac6f70e8d31466f3831c983b131c4f740a588d60abc788408781c2038c04380a498331ac45e6414b829a052c1384c11996a19721cbc005072e1b9a603c01912c51e0617e87809633133c58c4b978586285259ac6110aae253466d8d4295bf13dc4be846b1216235425084f50c220aec504866b1be2257c01a844f0eb613bc59a80b9075e09640c2895f08d6264c7488ba118e60f1a3adc5510aa612243ad8ca10fc92b6e036806f06b929562358a5512be19ac0744a55921629ec24e83bd08d6253446a8c290f363a4452a470189ee25f2335c66b01a225ba335c46b04332c3425f8f1881030aec586402988963afc6ef8de3034602040ab819306ba358410c80290b5511de3ce879b0f0628c477f8d211a910e6e4bb875f12e50be600584f50a62) (ReplayFast.packedGroup 6 0x1ac4c68a8f1b6e0dc4530406b9342190448e805b133a169c1ae806f00d6379c78d45a79342190448e805b187e26721aec9a10c82247402d899d0c1a199c1ae80d513e6169c5a946679342190448e805b133a0a9405386c70ca118364d08641123a016c4ce81b9054a16d642e80648373016c4ce89a1091e241406989690c8224740b1879682b7063c1478bf50e3a06e2069c9a100b6267425a8641123a123c4ac8a650caa241413982af05560ac44758947119e019406989e7092a10ec2d3898d151e360c0c78bf502b61d3c3f28359126631b4559898308061a72247c05b133a2684320891d097e0ee42478de713e914d617e8b5f0983297c418448f80b62674320848f1b962472247c05b01d22672231c4f7073e16dc55c445781a20f5a21cc75d0ec21c9c378803f13ca150463342939b7a11f42408293075214d2213c4b514110f5e25a8bf70caa0dce16086c686cf266c4c989a71742391c369432195520dcc6f14233811612d40244199962a16aa086cf4d0332014423140bf855e02fa077cb09117a23cc145890e8093022c5a880251412195432782c10092043407786c6821b1834305810c83bb253448589c31381012632a82c1004a193c02481dd021a0edc2d581bf07be115c22c86c6821b019408687e483bb01240d082148093022c32a82af14122d4402480ef8a961444638408b9e4601360268f3f0016022c0b1804d004a27c46558eb31d3203bc73b4163855e2c3401a80bf99962aa40f88198809b01341b38065011602fc25d854b149a14ec38740bf804a1a7400586c7084e3acc7538e9916b239dc3f387e90cd22a6c7288163089e16bc30e878d15ca2ec444a8c24809b0194160832107ae01340e48d7b006a1f942a98c78809b0b040458199009a02fc5868035046607743f244238d7e28da1ebc36700ca15441dd8c790a7637d41eb432185820d9c0128a370d7e0dcc5bd832087af00946c3410d8aa601b40864367804a0be63428a371009022e045806482cf12ec504408b941212ec01288210576022c58688608117059c1b386670116377c32089b30d0a0aec4108b0d05f10d9e012882113661b1c34282bb06e2378c190cb0d1b0d059e15d8a091366208401280510326130418d81f30d8e0724047c4d10069009601286e306ce0c9404781930981052652a8988811f0f5c0a4808f00de0eec0d38f31087216aa047c12b138a01941eb8149011e009437183670a2a0c840b3800b02a2362c247808d1b66193442043d7829227141b3832102ce002c1528e210846217405c8adb1b15052604789c5004a0d9c19081670a2a13d4095800b0a7a154c2a887e502920a940d28da3084505263238cdb1ece1fd43fc86690f4239447968f170ace05244a3816d119d0d9e1908167004a145427a89c506ce0f5c095800b084e336c78f896f129a262446a866b12be242c748849b1d490f5e19080250a2a059c0958cdb138a002c75384270a3e16d4498892907ae1f422dac75b06ce0c84012851502ce04ac66d89c500163a9c213851f09ea16d41eb87a30fa2253c72488c512c621b46488a448fa317f476f88af15da281c79347a3930223344b38c7d12050f5e63c83b9097e2a842a883d68eb704ac4e28321004a145466d8c250fbe3d4a2dac335174e0abc5bd442799b6251c4d08ed712650d9e19080250a2a059c0958cdb138a002c753808f0c8e04ec2138a888643059c012851f0a2a1b8c09589c506421acc40b81f5146e05f415582b716b20ca4323417d870e0dfc0a6817c82cf059c53c42f985f2246a0b3c0250a2a059c06c89c5001604ac16182c505620af466d8ba706ce266c0a489a086cf190448e891b121a245c428891111b2243c2fe8bd9162232d2012c02506ce10d635887a286cf00941b3840f856229e21b3c9c5004a2ecc0958f2302ce3214769814986ce103c0a44367951e336c52487c31d2e174c1b38415929a26244788bd712bd103e66d8b2d06cf190417cc9191226247448b8e3f1221059e75d808f938a03a2012c167004a0aec586812b138a059c0128a090576023c20a800b00ca16d43588435174e09143428035194a1d6c27684ef09320f8c07c808d075e169c17c81c705ce086c20789a11266260c467891d02da2ddc62d8366881f2e9c095840f12de2624315cadf14a9103e20789cb0f1a369a207ce971b7e103c3a8836306ce09fc0b68916881f19a43b48e51106e3cea012c08f138a04ac03284150b6a1ac40b384350d0a002c315864d108237a405c84ef0a7a10dc1f8840f0cea0b9c07480248c57271409580e9091f191c72e86471e7619042498919121e236445e89170a7a22aa047c9c50256019420a85b50d62059c21a86850016023c04584f109de0cb46bc853d086e123c24583f100a2199c1738a090c5600963238f670fea1fec33486df0c82009448e8aa71221191e4b7899b14da268221ac00b054a10d44f4808f0fa6282221aca3d13e62d9453341678b6a1ac4342841500ca04ac4e2800b1d4e10d42788c5f09da023c3e889ed0aa2271c0b38ac3066a191c754842782763b7c7aa8dbf073e38ac2138681141d1f4629e812b138a002c5d38a1f13da1f4250fc96f14a226223e8cba70c8e3a9c7b387f50fee1fe43348a9b0f42394479681631e2e16bc5fd4435882a271400580650fa20fc421b843509de)) (q (ReplayFast.packedGroup 6 0x35aa351c35506ae1f9214bc2730d3a1bec477894b052e0a2435146fb84e61a7467087ff0df6250a3ffcce104e61a742ec89450df70a5c1448d6b08961e0214dc6fb19c2199c14a8e310df6199c670829b1ad609cc4fb869c8f033ce448046fb84e61a7447788d3051e0a6c351c909089635aa333c8cd0bb2232a32dc6c106360e041bf81770476014a313c4590c61187e184829f069e296c1348e1105c2083c30f86fa880312c452841e38ac6159c2008ae681ef196c07b86670d4624dc0f1817f1b0a19743f3873718d624343138d37117e24a42688ca70d7e372c532892511ea292c3c0465b8d4605fc635890d0cb6189a351c6271aca1a8c313892d161a03dc4948c6b121a189c69b88bf09b609cc15282af11ea292c53f80a11421199e3138c6b121a1a146538741125a27d4492465b897e2c6a313c92702fe24cc49785af01ee24a41cf8c6b121a189c25d8dcb1272078c65c8925140e017c49b86b114a6196a313cc6b121a103c4598927125e24b431388da8cb731ac48680f711ea103c5e1462782fe24cc2d88c6b121a03dc49481e3073e113c24e846f0f0a1dac6098aa6878f12fc5ac83b90d7e0f74019837b858219520bfc37b078e24944f7817f127222fc320837b102624321e3cb4306f712fc26184bb117e249c0958937125a3b2c0bf892506f61f9c07b8929125a04ac49b892f1b5224c21bdc0f7125227e447a80a103c61e0c3f1892e82ff24b4095893701ee24a44fa84eb112a23d207bc3c701ee131c6e58ea281ef0dec07b8627126e38641e388f502fe22fc49281e3125a27d470e87ed0dbe2e9432d8dcd174d196e49b8a1f125d189e06883c781ee292c0bf803311b60f1c3f687a50c4e393c095893306f624940bf88bf03c624b46148afd124d189e1bd892501ee23d40f189371ac624e21e3c0f711ea05fc45f837b124a0a2c39e83c7126e386412443c78e4a05fc45f837b124a04ac4998757124e132c65983c686f734741bd45e5898e28aa1bdc37b126615e635e8bf686f70dec2afc2c1144d0dee497893711b60dec344893886f716c407b88f5126e178c0f1824799be19720bfc40f1d4503de44c8ea281e70a9440e8b51099e2f3c05985a719de00dc07981f701ee2c5c065805306f605fc358832e83c7078c3ff8929098e3a8c53287ff1252078c2638ea31b96236c00b892513de24cc47a8247126e308c49744f9943a09c2123c7ff1252393c0f1c92d03c624cc095893709f624ac3ff892909ea2d547128b7283c724b449c855f03c6141c27c82468abf142427e82478d4624da0f1c1e3124a21d43ff8b391251078e3ff892903c6249c12383c711b6373443a43c78c2206a4183c03315f9091e3ff892914e220720f1c7ff1252078c267881310e9078e1e387ff1252299c49683bd0c2222fc3338457089e0ef434a8611101a222c42588db0af2271c5a2802d0c0a091c3d2876f0c4e0f2c2f281e31729091e14a802d045205b437c87250dbe038c3ab880f1146091c32d8306878f1ffc494892d089e0ef434a861109ea1f143e587cd0ed21e8436f855f150a22fc0b6856b0a7a14fc49584b516e631c46e7839114120ebc2bc83c68abf0ef41b0892d0d2a1ffc49486670abe2d4446d840f08ce08a44868ba71e260da2533c3bd0c2224b43018a670af2271c3e587a10c82243455c849b1026199a55cc641121a1a5444f816d154f103c45f4a858c82103c4864a678c22115a3ffc46b14ce155c27b8e0f0d47009449546278a8a3bea2f2c5af089e1ffc35186270c0a1bc42f24a71856221d2536cb230f61037e2398d3901bd299e49684bb080624e449b84ff125629346f3887494c70ee42a5849094c306143ab49f58d4a1ab44fa4109896a3c8c5048f3f01de27c40844a4589ae2e5a4fac9f5126d287e49387e700b624d43c18557046624ac27d8a1f16b6199c5a88928943f1f9c02d89350fd61e843c184fb16b624a45a888bf02da29142b344478d4a24bc49885d911b6111c54088f509d6287a52fc17905520e1252ec1a304e129461dd84909467341c4f6819f1465049e25f8a0900662d6458783b907ba15ec0934a458a7e24e251ec093012101fe2a2807e943f016c49a4a0786c23dac6cf869713eb04ac49944658b3616640c48396885f1194217854d092127b625e8bf08d471ab464940838d46020a008c46b0021272e3568f2a80533734014431386c20c4a340c6950d01271e3568f1c83631a940d849c58d163b1a08ac5fd0229267613a8c1a869304ac1a4478185161e020ddc10b150902b641081ba80cb02b4032410b82160192054c0a900c904460888064811b02340324085810a0192475c40f116737c40b146d7933e23bc4a586d712b921a65f5893e90bb149c679813119591d7646a88c311921d7460048379a6e23544d3896f09fe20dc402894d0cba0bf45dd483785562c32414cf2d1eaa258a3efca5d16d51f4e4c3894b02da234a3e8c6cd15e624ea3d1c86911822374141890e8ec3239429f88e28ebb232429f88c68baf175c4c4475b988e22cc47d470f8caa0dcc32746e38c82103c48b46679052249a306c0371a51169e0598c88891f0324538435d94c609220dccb211661034e02d806b933a2684320891d081e01aa015c85d005501ae0dc860d01a625a42478959119e12944d08641123a016c4ce82a51be2) (ReplayFast.packedGroup 6 0x1a8c4208551011908061738806827719642eb850311c2231447d828f0cb23d5c005868b091a2154663813a811b023427741bd8bfa30b20b1cc5d0665056e1e58391075e37b4241411f848a1904487816311ba063c20780330faa23044278811111e1844095894b10a21a1435d89411a4a24f425a86550c5a24ec2db802d17ea056c384871d0f3606f41008945023e33c4284850717a1047e255835d060605143368543023d18b64fe83b907be099431685aa90a32d645fb885082c7103c0b147f1801603da1e9c367097622245fb83d30ae6148c29389e708f332f449243d391122fdc35886bf0d0a0d9c01a84bb16e633cc0498c5d124e0eac0288f63081a380c4f384790a7a37841e98dcb034203bc34e81c31ac21fc417080f712063d9c3fa87f30e6e28c4627890917de252a481c9a719ee242a1e9c92719e60d9c4448e0308f237845fb86b10d7e0f4c406c80f12150f4e5b983910d7e0f4c47b89051202235c66e890287a71afc3ea89e708f233cc049880d058e0f4a406c6bf0d621a1450e8271066a0d6453780f7101a33da493ccf3097637b2407c9a7129a264c40789a08c93269c4c98923121619244d049258756120a47ac5731c0633ca444c889117f019467948898976148c1d580650905209e41389a090eb17f471c436794f60d9a424c4ff00bd209e4d3894d1326248c47888591aaa209a407cc2311e10d9e2018ec31e0612ec06c8a2d0806195476188051e461a744248a8f06ce1904407890e86cf20144a6890b11e20bf40c783669093264c320884890cb014c6d28587082211f242cc5e31d192146507893a90273a6c45d828311e5025e27f80968eb7240448285e3059e204c6cc875b0c823c32409c9010fce1e0c409849b00b6241c25a84bf097623ec47c88ff0a062bba409cd9915f61fb436f82cf120a235c2078b1b1972386447b87d516d919ee30286030cf61ba23adc40f1202178c07b8c4f10b20aac27a87b311fe13ec3ad88fd18e212d42a88a410d46389a3d9c4bb197117061558de714b501262bc820b121e289c02482c7183a245c35284ea8adf14f46e744c1949228c42cc865d04070e446304049944e09cc024890f041622f44238809110e246c48c8611021206a415d88f30406307448b420385fa1a940b68cf113821f9c3f487ed0cd21cdc2b787bb0dbe16646da8189174a291c1b5872d0e5e080c39389c908ca0e2c5708efc83631a344914049944e243c48c820b117a042413984c1057623cc0248911183a08cc48b89150d4a12ac0b684fb170a06c43f387eb078a1c2c3d080e10ace030429e89e68093082c48c84c10996248c3278109057623cc48789d90fda1b7c34683bd05fa22f430886bb122e2e941a283470352211c443891b1232190c2e080490f66245469786f107ce277a260c2c711b216dc48884cb0c9e1a14275420b821203643ff8919041634cc491890f114e0b1415e88d910a20bf426089d8901f036416282bd11b22a04428420b8ffe246406c81091222229c16182c5057a243c46c88510b6e2a04342820a8fff0ac4453478192aa237c49d8a8111f104962a681248df7153c6b44667854633b22d4caf10cc1111e25a8b4088631b0411e823f88c218ea084c659021221d2105c4cf0c9d05fe11683688213082c084817f01aa26ba0bfc109041628740b94109841619641dd817f0fca0d6c084417f8cb20d64084c865088e219432c805b1ad6228c0bf81090f01082e2d485ab0ba221942d4823f1bce082c409849509322d4c37d8e310cb2296421886310d8a103c45184b50cce1e0444a880e84172d4c24c84950a9a222410587e48c9b15342a787e4847f219432c823f088f204c4e189f1117d08fe43285a911b61bec71887ff077a174432c805b1ad6228c3c085ab0212379c1358447034a125411f864d0c65236e0d185aa8df7379c2d488650ba2196424c86fb0d4610c44e1863d1ad61af431846fb8cb209ac15586fa917f18f46b545a98cb21bec4328b1501aa103c45186670f0211e4409810901ee0d6c1358271055616a47188495112a12d4407480d8cb2219435d86fa8fff1ffc6f386590772125425f86fa87a3068c6e08b7b063a055c3f28b1504163cf465083d10c690a5e2a985510fc9042608488bf1c62203433388650d7a196414b82f313861a2c5fb880f0a0632ea406c80d10c922fe32c89c30c823da445f880f112a103c33348bf8cb2270c08486411ed20a5c17984b50caa0ac43338c6d138a1d4427a8737110904264328659059e270c34588db1c6222fc7b2808b096a372c08448db8cb2270c34588650ba208f435e8d9d181618ec5fb849b0886203c02685031eca14fc63f48bf9e4622fc1458666917f219432c82cf117e1ffc79186670956333c4078bf7096a195434289c3055e042245fc4fb05e60b3c25f88bf1c621a9456a88db101e028459d866691b7219432c8dcd0212270a45fc8651a661dcc333880f0942333a451c2a5089521d67b486411385212e3608b151a122c543f282370c6502f615680bc9027204c4bf45e18bc217647a148138bb2260214bc2970df50a6e2698ac8852f0a5c139844b0d390a5e14d8ce1052e09cc34e8781052227dc6b5480f92ce17644b247ff92ae17644aa429b852e0a6c34e88ef0ffe24241488d6b101b1af460547ff84e61a7422586fb80b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21c090cbf707a627f447a8b36810f01140ed8225060e0c8c46a838b09763c6407481db008a0894183832311aa0e2c25d8f1911e2257c2de896f134e2b3c4a68805116a20cc43b85ff0c020f3c407808709fe04ec090897c871720144d386c716b22fdc2eb8b2f163a0cca183c323044a076c0228403060e0e9c15282bb0f22257c54f83cf0716191a1d3c04506460c1c201822503b6242c4a688d50f220e941e74307880619ac18380e8874b174c4af8ba109563104478845712de0e360508d04864708940ed8045091e0b1415e832308061e44485894d12be23c4620899286470af4162804510190c86363864e844b01144cd41db808a2682055c0f90121011606985fd076617f40228981015630fc43a40ab83b61e342fe804513022ec419189991c6e180c3028ae5044a13fc4ba800b01ee17bc0558a2d184902ae050828b157a33dc39a874f015508960ed878d17622b9405085fd0646266471b8225051e0c8461282fd15a90c862fe804513021afc32785fd008a12ec4c0422583b61e345d885fd008a260419189991c6e089459f8c2506071afc32842258bfa0e9a0edc5fd008a26042638655074e17f41918999008a26042f28c2503b60e9457241db8bfa01144c084c70caa0a9471c4161868e05840ed40ab8c2e17a42f5841919ae05847a240458bfa0c8c4cc8e37071a30940228ae501561e6c5188225188e03dc32085c1123508962fe832302122662055c5fd064626640228ae51762155c71b86030c0a02ac3c68e790942028403f832111d6246c13c8ad5044a0c1418185e91e890c862fe8323133238dc5d880ab0f1a12840228ae5014223a41478109044b027c67b87f112e902ae0228ae51762155c2fe8323133238dc05588e900661a741e785b1031e156c181822515fa255a112c5fd114a2094433867a8157155c22b40458bfa0e3461280ab006a289415b804511d20c8471c40ab871a309415b8b0c808b06a41c68c25056e02ac3b38a31144e01120a1c5bd044a17ac0a140458aae17f419189991c6e39e402240ab8bfa0fbc1c68c25056e195424d80ab10820f3c032839f0f190e362ab85fd06460d84363838d15ca36dc71c438d8bfa0e34474832313320e966118c26871b0c8c2ab83610d8e17f40d483a70ca10c8e2fe8323074a0fb471c838d055e37340d18035038a071c13480bf032635821c6c02506460e94727879107da0e3429f803315fa17f46128995184d0fb61d285fd114e0ac471c43a5874a17f41d9c40f1c710e96012838d0f1a0c8c61286970bfa2ec41d286b10f223a0429f84f70942159c68187a515ca1b7c0538e391aba37c46e388e8874b2ec41d2878c874f190424b43a58c9e0c8c6128697004a0e3425d8b590f220fbc29f8af5184d0c8e012838d0bfa1acc6b380690e8228dc13982c315ca246c4748bb11a3a1e3451683c70646309a1cdc34f02690e364bb85fd12e90e2e4af844f0ba623c425a838b121632bc62087af129a1db45d988d509c200b42558c58871712d44af844f11e2119c46a84e1005a12ac1d783cb0ed21f140f78414871313ec67c853f180a1faa0f3c02d0d42113c27d8b2f0fce1fac3b487a10796304c5e48bff1ce60e240f383b28637131c68a4087805a0a541148777168e0e741cf87e70fd21fb4334870b15361b7c0398b4519ae06341df86eb0dce1bfc4dc8161010d079e2a087648277257c4d3899b13421ecc1e9896f15da13fc4e7897d0fd2002c7064121846623c4012800b1d22218407b86491a2e209a08ec0651c41040e25a84bf0cb22182072c2f319d502ae4748be112ae319446640458cb21a7432e4001800212fc4a884bb0cb212d41cd40018242023425a84bb098612fc24d800101ca02ac069849b096a12fc26184bb011a048400080e51d22113c29f8d190f3a1e6c3c1876914621c64330865d165e2a440f385e905ce004c27284e3023a0e2c0228897074d01162278ce91a8a024c403888311ae00fc01685bd0eea0f2c21283ec8003196429889591712257c46f894f11860004022879d0f361e0c5188ce91a8a198447c80930401011612f8567020605b45f14001929e256402280008207159c0b6893b0ac6110c449881510a60e44081878319d2351447c8093100e09641738309063606146a480f70fc21c4427183e3083a174409d85fd107104ee0818669027616c42cd41038f1e1f9c5978a9102750006072885312b22e2440a889312be253c461846f0efe282c3c18a050e221e6c3f38b6f09ca138c2b1807f0cc2197469584210c2a079c56c86830e261dc45e983ed0002040a072c38d118a39244b480e511c10e36237878514161dac3cd875d071a23c463789a0871b14fc5ff80d2866730ec4af413b8a7e138c68c8bff07fa0e2c21083a513b60fb2090c4bb130604842f18aa4824312ec25a808d0cba1f9c33484bf1ca1023632c84b50976130c25f8e550bae2e3c00580f702760e3470f8e2f0baa17f4199808d12c6232447285bd182a250420988ff02421232209c2ab082601b406a8df288270aac20986a31c4e1f92209c551077637aa1c6c4b509760e3425f84c3027619642eb8329096a12ec5c78109071a130c09d800b011a331c209413b8cb2175c459813a866719642eb813b8c823902046c659097612d45c784f5098622cc09d82a5114622cc6db86c714fa) (ReplayFast.packedGroup 6 0x1eac73142479e0e0f1a0eec6c716b105160c782890371040e47889930606242c0c68989048e2534081812b134e05142eb8534828b0c0c4858247129a040c09589a705fa063465588f1051205144c9818f0996270c0ee87e70cd21cdc128c59f15fe0942123c14511e2264c181890b031a0ddc6998a45163226844d384a90bae16c42f1824686ef23c44c983031216063c0a2818d13122354147810302561dcc4d38d2512dd0c0e0a28ebf16b2049c342812b09d6269a16fc5e3031e1ebc2cd4203844a1c8a0d6c203195505160a2840f0359080e0958cda835b080c0d689a68407051416f896f04062c644a64203828a0b7c4b784671216248c478818d13120bf44c98a99031e14d41018d1e85bf11ac0c681ad0bae26244af849d028a23c44c98a991d220c0c3428a8305bd0c0e4788a9908d606340d685d71d22264c4c4895f093a05142078c3711020b7e67f890a835b04ac0814145835a06340a282451d5107be0008654828b242c0d680ad028906b6478895f11aa00b40c68989095612d40d681ef092a373c060853d167225340b682190e121c2c518879d05be04ac655812b134e228c0ee42df9312268466d8a76843305b414a80e083df06b40f78391075e23c44af88d5005a06344c484ab0206228c48589931532063c1e48a170ecd07be08184b50906024c5b984f5035a23c44af88d5005a06344c484ab025615e445189a7129a1f54655890b02da038c67a8b30835b040c25a81ad144e2d0c16341ad8256269c0c68447195613aa0c6c18d13e226820c6c6110205061e75f812682930b741ad83590fc9040e16f87e70f0605144858103004a25f40c6895f1aca2624181814919d21a140c3418d820600944be814512160b7c3f48a9b0fce1e0c4d08087035a23c42de818d13120c0c0a48ce9166a1a1460588d4835b040c6968103004a063466d8148831b100c081c103028a0b7c3f38737031a0f4c0d681af8d7e329a0d6c90b091e23544a6828b13f62b2c0498b550ae62cda0c6c1031336051448582df0fce19a40c6897d035a257c0d78993097626846578d7c835f26844d385d51216329c77b883704321afc16341ad8b0a242a0c6c4bb1216298c2c2895e8207266c4d089a70baa0b7c3f48a9b010e06344af838d0b7a23c4081870e831b06344788457031a0864478418d828a242c4cd89a105be1f9c3348caf1325061e60f88d4828b0b7c3f587a10fc21c443f487bb15361f9c3858669116a20cc43b899b1342021c1bb88f11326174c4f18c2d0b6207bc4d3838b00e628fc15b8185030e06341fc8bab01ee07441d3898909520e34709861d12be06bc0d68449028a11ac6938439074505164c489a7116a20cc43b896f0bae026432a849b09ae051446a43a7863634542688e9083df266c4c989a105be1f9c33481ef074e257c5768e4f12dd0e9e6b281ef933626844c9802512fa0ddc47885d3048a2624181846309ee257c25f81ef14a90e364d0898909521b321c5c9a1129a2014579437785760b7c3f386691336268404389930466174c4be8b0d12be2e84576896f01a20f4c4d38613131105260a4830285bf0e3416f896f06ee131c68a8a090716269c4a689a11336128c4c985d305be25bc04388f10a2616c41d2c4c10f850e361c589a71336268416f896f06ee242c63b894d0d7e329c1e9438b85be25bc7278377871623544cd89a105be0c0c4d385d5095226244b788b51066021c4c98a91168e25f427a85090a0e08cc47885b106ee257c265847d072216643d38a490f6a1f0c4f089e31902384c30e8b790dda00fc224894d0e561dd41f5800313ca0b3c45b8b3286ef16c42ea83770d9a1f143e18669195e242c15b88908717021c4d082df0606269c4cd85d5071623c41c6895f0b7a0e9416182bd129a356c48543a585be229c4b7438d85be0c0c4b789fb16321b1a1c5c2df16a225ba181c96f1336021c68e845711e20c0c3ff88d500660e2a1bbc37712990e2e4a6898913422bf44af83778b7a2cd411287ca860723c466d894d131226845138303014e29ec6108ba711aa2bf46e3895f060f08943aa430391e2253448581ed13250b7e4cd846b060e2624181870106ee05243428cdb146e28946b3827305860b7c4c9414988d62624380899b1342021c4c98989115e257c33588f10292242c65781ed0f5e253450c8a4517fa23520a4c24500d205221bbc98913420ddc4d34303860e26244cd89a1004a0c0c1bbc4a919850c1e1838403134d0c8e252838c860f0c1c51684a2860f266c4d085d50cb211ac32e84ff12fa002c7068d1716650c0e01289a6844b0a5401685bd02da12ac2278a430eda1e840718c131852024c37a41e79996068c1578aa904d207c46b041db80ca2102043c1db008a021c112827305560b0c15b82c1078e2a3c181830717ee12d434286b306ee266c1e7895f0f22269c46a890b11e21a7430085ff098212ac220844f005a079c3b380f712fa0f2c1d78762860f0c0c043822505860f1c16080450c8d0c0e043822505860aac1e382c1056e01142f283cf12be23544b7892312162d344784225810e2c341818a27010e359c0228860810f021c32a84bf098612ec0ed80451336253446a83cf0f220e9426184bb010e289c0ed804512de2184323862b0f2104ee25a80b716a9021e1838323044a076c02288d50716)) (q (ReplayFast.packedGroup 6 0x3d141a08370802f036c441803b00b200f402b803900aa3d1403a8077051a0cdc447801704ee0cfc44e838b0d7a302c5fb8b5910f6225c41480a10a06038c67a865c87170cdc44780170076016401e8057007201547a2807900f622a4043862306831f143348caf11410cfe01d8059007a015c01c80551e8a0a3419b8a2d111d09de13b828f067e221a00bc685002e09cc147865710f613541e74017874622a41e7807500ee3ae46d78c1d10f6224c44b80a1094a038c3848a0b002e3514445800b11350cde17e82890522355c771428d80b2015c02a803d0072178206dc05b115a0d0406d825904b609cc15b82bd05ce223c43d8ee3051a1d4c4588a9b09d60dc445440db80b622b41a083fd10f6036c24d828d116e22c427588a906e21f3436f888f052a3b8c73482e70dba0e2a146c05b115a0d0409580a7083a22a4445888f06e20a543e686df1cd20e9c19b828c8683106445483a311620d0420ec31f1c89106609589f113f222c444e86a5111d036e02d88ad01b60dc4454812b09d622c21b8c03b00b200f402b803900aa3d1430880870831036e1fe887b0126016c456807500ee1f1438580e301b609cc141829501820954443888f14460dc4328441980f201ec31184078ba622821fec05b115a00ec02c803d00ae00e402a8f4500f201ec15e8c7b0166112c12a8893112e22a404382e70b7a101c458831f111e0ff431287c50cd22bb445043fd8d0a1ab41fe440780f617543e786850d420ff6329889c874f0b9c18f8ee3111d0e2e443834311690dde1398295074d0a4634688b48367063c03c8075036606dc1448291051e16dc44788ad10f634cc449436b8c82221a1a0c88f0d2e22d219fc40f10f50cce34a88b4851b1b74443426f8c42280c071418d8b2e11ca081c8ad0c7a22d2052c28d009b063408180a508ae013478f8102814b01340818f1f02062d44081804d1412242c1c5810311aa0294491812b134e01346ce894d05fa0a2c4c4816d133606b430881a9106621dc45a897d176a0ccc13783770b520d7404e87eb0fda0cfc1a086df06d62b8c241822d108a0e44396872f0de21b9c22285df080d0cce049826f82562ed4081804d1b3a06b44a689a704de242c05287bf124509be2138102809b3d7c02641c9815a043636389b2809b12fc261804d020634b401a804d12de269c4af89890206264c08685611341043616086bd047a26cc08681c8809b25bc24d8989020625340d6826f1216013415d879d0f361e0c51884c30666269c2eb8a3b1272002c23b897c866725bc081812b1d22268456f89a884df130c4af826f0b0a1e72026c4c312be040c46a804d1216262438080ad187509be081826f1166248a137c8d512de02841228989129a05b40d68eb1133a269c49c812b00161c0419941338972298a020c05b076628c4020826f188e19646b540418832034c02d83b30082061409988ed01e303c43ac4133831e263a078c23d054e068c0e040418766016c4d286a907660bcc39a8249049e024c1fe805b0cb216fc137804111da0a3c07888d080830ecc1798735049210741fe86590b7e09bc3428273048a0b3c11e8041026601b422d8b150c7104ce11e86a3070a04cc0b884310fca00d479e404187660ff4137841d047a0bcc39a82490cb216fc3428273084a05e467386a308b610cc31c87c9008218a2212c23d0d82297a211cde701210ff651883fc883b034c20cca31076619643088123048a0b3c02d87d682670dfc2368132882b259427f8972882721bc41589ba87f325c435089768767104c1fc827914620bcc32c899307663ca462383770bc630744d0441387f209e451882f30826040c4be896f1a921a1478c865688270fe413c8a0b093625f44b784bb09fe26245fe846f11aa135c74843f984f20e2a1d9cf5f04f30ecc13c85e507f20ecc13c84c70e6a28c417984a30cc213d453982f311090fe613c8c1d076509e61fc82790826250435e8bf70765104e518868b07fb042462343f994620bcc32c84a910790ece51883f907fa0ecc4bf85030d162c921d9c3f9076628c41f784150d7a28c41fc83ef082a0ecc39a82f30cb2104c3458f32882b196470f84a91649104e3288f3f04e6213447243fd87f228c417986591d923cca1fcca2d076709e439a8a3105e6196412282cf111a24f44a183ef128e1aec25d865704e6092c42680a111ba0ecc46043ef8d1237fa1f6c655090209cc5c64279946204244ec40e5896a372a00bc8b5002e223c072889700b622b403b873514620bcc3468d6309ea09e443f8b550126092c4ce828b110e21ec2678dca84f32ef4450401781ca225c02d88ad0af2005c04988a904f20e8e34488b484f3039444b805b115a28c4179866109ea2d5200bc0e5112e016c456873514620bcc12583a31152005c443827704f221fc5a8887a802f0bcc00b889d0d422e4445243a384e627da072ca3107462c9407288ad0d0e22d2072ca3107462c9407283cf913a1a2c45a40e594620e8c45a8d63111e1cd41798eb910f6320c072887f11d6221a1d1c7350a06227402d88ad0746028443d88a109aa1cd45188245076621fc4268bbd04ee223c65c888687673b147a88eb90d0a034c2f18c4e87470bcc125827307460e9e639887a87470bcc1478abd10fe0e36211888e871708cc0814377976a19844d343038bda) (ReplayFast.packedGroup 6 0x38a20cc1d1039e0dc21fec6a107f9105636b88d28827380c240440780ca12021fec44f0f8e1b321f6c901120a23dc45d88d711f223f429f88aa879f02fc6e6803487930c7c69143a78a5a17cc1d4845c8747207c33b852f047605f2132c26501210e5e1d48c8a80cf021c033438d871a1f9214bc2971c5a373a1c6c35b17150e2e084865c870f01b40ba84a680cf019c4cb437b93461b4c4c7437785f62e8a02cc6bf058605e415f805886e70adc00a818684ff09fc0db41e384ea06da00bc0170825007600e801703c50dc600b801d10890dae00b801d08c90cc600b83308683005c00e83968037005c00e801a812f007400b8096867f007400b8cfa81cf005c00e80e68457005c115402f802e00ba19bc01d002e39aa111c01d002e088a199c01d002e34ba04cc017003a026214dc01d002e20e2148c01d002e1ba2146c0170a010a0e00e844c800b0074002427f803a272213bc01d002e26e213ac017003a1bc2137c01d002e1b52120c01d002e1bba02ec01d002e0172103c0170dd507a600b86ec807f005c01f41e7802e1b9a0dbc01715b106ce00e8017156d065e039899112da39b42ce40df93222574469896d1cda12945a44079835a1a4203bc917121e1ab4352891d0256248203ac20703d101661c381f50481008e0bc829a8043305c2c7401f854e314200ec01d00b621ba00ec021003a007c011886300b22d644298075107601dc4278079107e16dc14a80df10ae12941cf83c90ede1be4392821915ee217c4f8886a81bf01645fb407980ee01d441d805916b2214c431801d003e26cc459884317ee03bc42b84a5073e028406f407780b228dc03a883b00b22d644298863003a008c41f85b700ee126c25d84b510be215c1cf80710792210c3b382b7089629244358aed10cd01de02c8b5910a6218c2db80751076293c421828f193e1c745248077108e0aac5148d3110ad01de02c8b5910a6218c2db807510760a3c64f871d031e2d345fa885680b301e402c802510b5016603c8877025601dc0cb805910a62c3432088471b96374457e80e880b321dc0d9883b081e01620d9c07910ee01dc42f853f0d66213c095886b0d0a218c4558af5107e034442b419780f221dc03b885f0a7e04ac435868510c612d426184bf10ae20ec57a885280f301dc42f886300f212d426184bf1076214c43988570d0a158443586bd09d6213c44a884280f321cc0cb886b10ee06cc03c883e83671af4342886309d606a40d985b710a60ee4586848f092a379c16341b38d7a213c342886309d6210c0d5c1091501065e03b8611032e20fc0d5885306e62c320d5c87300ee217c43186110ac20f5c42b41978c22218c2d88197109e091c0d5883b00eb103c03a41ab90a621cc43185e30c2201dc42f868509562f243b487c5010e1b320cbc61100ee01ee1b086c680ef1aec35886bf097621dc4358873109e01e403b883e80f3372c02c407790c6308c4218a6500b101d6423864110ed0166320884680af0a846ef8e0304ad015618f8670807b25dc0958978807300e4490403b807621a4400841480771f6c32e40399a962462006c017001a0074379401780b622b400b887f007200ec01e88b105220e3201ec0390d0a22d402d88ad002e21fc0958a3711521a5c447403b807222d400b887f00b622b444e81ad0d160b046b388b0807322d402d88ad002e21fc01c889d0976372c1b54039807222c400b887f00b622b401d888f0582289c44b803d097e224c79f88a90ac2228201ec05b115a005c43f803b06f6223a01dc8b5007222c400b887f00b622b403b803b1b9628244438883068609d403d82fd0ea216a439b84f50a060fb444b403b86c2155c458805b115a005c43f84c3096a21ec44b81c9112a220a01cc8b5002e21fc02d88ad00f2016402b8055007a01dc01c803b025622a40cb8d670caa223c24d81ab112e01d444180a711160cf45868df11e463d0c449888710f60e7c2d7827f1982344c1b4407580b622b409581971ace06ac44b8655111e01d414584c310f506ae45a801710fe016c4568b51103a00d432081e7110d01d60cb801710fe016c4568655093604ac454807500b2015c02a803d00ee00e401d8b0d1e463d0c449887b073e16bc0508cc11812038a0cbc8b5002e21fc02d88ad055e0daa081c5230879036e18f863e80f70bf47714017820600ec01e805500ae016401c8f43002e06147a280db00f616c42db88a9112604ac45885e116b204ac45886850d7a13ac4478337110501ee01d8059007a015c01c80551e8a01e403d8c2b0e3a1c7c52487c500e622c409588a9010e174c31040db84e600ec01e805500ae016401c8f43002e06147a286510caa1a1406d849b113a065c38e872314921e8470281ab00e622c4012889b0a7e22d20d5c273035216c42db88a91126112c35e8c7b0fa9065e139803b007a015402b805900723d0c0cb85b1035622a40d9844b1105065e1398017030a06a403c8075036e066c0cb88411d260f644f9887b0506221a06dc3770d7e223a00bc1030076016401e8057007201547a28017116204ac4548407002e22c409580871152036c441807900ea01dc03d8277113a1ac46598ca70e96393c21a849b112609cc44b887b0b7a02841374277802e22c409588a90666005c458812b1152036c441803b00b200f402b803900aa))) (q (q (ReplayFast.packedGroup 6 0x3c0a00dc159183a261c0e388d3132220bc0d480331ee2248466388a312961f4c4848b9d1a7e12d45fb8a270c5a257425582031a2216741c8839d0906024c54980850e121cd400d4203838e234c0ac8c1d130e3dc449084b5144e06a40198bf70c5a257425588a31212331c3e987af14862a4c049813a82b312d40ac83d717ee0f4c0d3cb3713fa380c2b9848082b3071c01981a703e2056478141f195fa2cdc2bb8b0e82b3252c4cf8a9711de12d40e388d3132225741e989870d8e05645298d3e83df00fc3be41c7934e103c6dd41c5934e372c6dd41a7944e0aac7814135841e069a040c72904ed01663e886cd11bd00f61db845907bd00a60e281f1038d0056001805b12f1000e0018977010210c2001c00301ee02044b8804d0c82245425d801511fa07bc4bd8bcb026a0ba449f4015809a190448a840f118e02044b884bb0c22005400180f70052238c68b8a530dba049c49f86b1030a254436d897a802b02044b880591a2e00f44bd808112e2016435f802911c625cc47e81ef12ee005439c89cf040625846988ca712a1080e0408c1d12e1005601e897b03de25dc00180f70052238c4b9818f00b20b9c040897113d6093c139828f0126005430688c683df000c07b804d0052238c4b98ac1037f178c66f83ee807b0164173808112e200a447189730c8600f418f88fd12ea063c65787b10e7a0924139828f142a13544634059809a0ce4173800300b204d6001804d0aca24fc04089710052238c4b98643007a04ac60c82290d2e231c14a83630ea62a6c4ba80871e290166195893f009a25ec34680030aca02044b8802911c625cc4f8897701e60a5402c88c681e7178c1148d5880b302044b886530d76061c1b3400380b202044b880291eca000c47e80f3127e0adc184831b1a2a095c1b9849b0126386a079c00311fa25cc4ba80591eca25ec0408971009a00a4471868d13e225dc0438ac116f21f0c44882a50671000e02c8f6512ea25ec0408971009a00a44718973000625dc07984af139e1fa409a89d9127d04d64b9805912f600a4471808112e2000c4bb80f3095e1ec439e802911c625cc0c78c1d12c23ae465488c681e700a447189730b6e36bc4a8400392e601644bd82cf009a00a4471881b15821a242fe8caf19e21e9c4e78a490f6a1fa43e189e3037a2cbc5c88e13196e0fec182821f084206dc393877103aa000c1f54059859e02044b8804d0052238c4b98643007a04ac35880a71c9e0c5c47e896112ea063c65787b10e7a03cc49f8539061e04d441a834f03ea245402c8f41118d03ce34b81be810303cc0008961010215e44bb41438d1639c2079c04d0c86020401e897b0d1625cc00089610052238c49f80f311fa063c14482fd12ea3d943698a810fce16dc3348737169e0942079c643010200f44bd8977009a1a2c2754081800225842ab802911c625cc308808112f603cc49f86c7184627ec0a188fc81e71844123804d010225ec000896101e625420a1c951009a02044bd800112c225cc2f1869500522b04471881b08ce231c26084ab005a113c34a87670f361f0c1e586cd02862f541d7842b0ade0a42079c9730bc61a540148ac10c22155c47183a507f10206308800112c202043598975010e03cc25a8a4e81e7013434a800112c200a4471897311fa10944fd89508103013434a800112c224fc0798081059e029c0dfc6110052238c4b98975010e07820acc2290406342a079c02911c60a5414488c708ce23f2040c07b122a01342b280f70052238c49f82290d2a25cc040882d11f9020600089610052238c07982a5118e20746e3830712a100060268339010225ec026868b00020aac4fb897b005207ba000c55708d602044bd840f118e1284026868b1eae00a417c88fd054a112c0008c3c810301340408a7b054a04ac321803d02b2359c49f4159918e00a4471897301ca049c4a840e589420e7c3404081805211ac47e808101d22542040c02911c625cc038840f118d00a6014808112a2039409584bf161a0ee424a83dd092205640df8555087e0852040c3bd1e4600d40408df1017d03962018029805225ec0468432805300a432882af0103245403dc641009900a604088fd00522584342807b02561af435d897b127e01344b882fd1ac61fb436f8b51118e2e940728e0680f700a44b0807b01a225ea03dc02912c201ec4b884c7086501ee014896100f6157c49f407b8aae196403d40818052109c4b0402980523c8c4634029844223f415d808112f600a43a589708053088447e808112f6029c321803d086a0aec4b98069127e013421c895100520ce221cc39f17be30a2040c22111fa10e404089508873088447e8439104225da21cc9730872196423584bb0ebd10e61108a0911f910d624d8a088443088424d8433809a19046e5891485f3028449f86d90fce10ca110c0a112e6190c11089510fc61e144e782f912f600f45768974844310d44bd8d2d086a25ec0508973127e0a2c568878914161cf436f879b1a3624fc1458643007a206c2018b590cd62c344b8868500fe0abc0b689151c0e08842b68377050510d6050847105f31e0c3f382f91e7e24fc219cd6300990be632c897312ee178c17c865c886327c44b843f992ea25c44bb83f9010e16f42ea86cc884b16f42e9860f195d107640b8cc4843305b414a82191bb6) (ReplayFast.packedGroup 6 0x14f40b48b0b00162d8a0d3c1590002244c2638c1d0c9e069c0ac800107a6244a0a8c001122504be0a884cf025e19520c3c91d1236021c0f64181921e01dc0d8815882df1a54491415194f2244c000892102560b140ac82c300ee0af44918919121e2364479864302dd04be16288d90586243c15e88f3099e193c0c08921025e054435d8186825f060449082c511b20b0c48782bd11e604bc0c3c91d184624620c0c4cf0c9e04ac32182bd11e60b0c48782c511b21a14491891902df247448d806703d90546267864f05860094490820b0d8d04ce0128b62825f04ac490800112262d4446c84cf122a2cac453864f121e09cc15e86850d7623cc48b84fb0372063c48c4049825624840008049122503d622782250f962d12077c6850619032e25c80978772379c24a4083853e117c22d86a30cb501165c38834807308f415f400582c6120424184170a6e04bc4e9400180020134002868913e2034a007c3d910810016000800509aa343c01c4005800212ec0008005000611ac0058083149a152c0a84005821200e4099800108d6010c3f387e90fda1e0c54d86df000a126c04b86aa800b000402680450212010c3f686df0fd22a6c3f3871f0f0613fc04280390266155c23780cb12aa232c0078aa507260012065c4ff0002042402187e70f0611bc3f686df0fd22a6c01c8557073e2a8c04bcd170195003e01c8d1700010016504898d1286255427f800f151e239c3ec8295005a1d5c57b8181012e00143d48d970e3618141a18be6819713fc022813301de24ec4a380cb167903be09980450072000402684ff14122a3c007855701de230c4ac88df0bc608a414a8b79168a335c302860310920e8422887790ef609d40f383471b2d03be27f8045073e03bc23784a5119d03be1cf84ff0aba0132065c8c1094a24ea05fc16f019603d2041c54d0a7500e601c804593e2000201dc39f0b6e166201cc0ef007204cc000804d08d6196405f8a8f0076002c07b80d30f661d6c3ea8109008a33dc04180a1118100ee09980bf151e03bc01c8001000600ec4ac822112aa178c3c0809f0d7e126c4ff403b800613fc05f80ef026611ac01d86ab094a22ec45c866301a500ee00184ff017e03bc01c81330002061c3d9803a830f13fc4808b3d120900ee23586590f2e00ec59e87e711961e0c56840bf826603bc01a80bf007103be099800100722f3435d83668073000401c86bf178a000401c86bf146e04cc2358329009900e600089f11b1a04cc000836708d6034c02680ef0072002c3208919117a178c05086d0807304cc32c804d000613fc3208911117a129401c4133839200040d7846b01d207140e680010266000c0c38e19009a1a7c6a487e70e6e1344026848f1b960d7c5d741cd800219642688187038a013434f80f70eb6372c57d41c99b5e00020e2c65908d600040e486e5020a13445ac83b9091e12544df8dcb199a15ec2a6854f173e1f941d6840d042104166d78186801f004c0078474815b108421485808003080c23580e9015a103c00081c50a060134345846b1e5a0e2c3f3878308e22efc1108aef1201000605688a30001022e2db8c3881132814341400184020004056840f08d6196404588291be20714026868b0a06021c1c58a8f02121fa43f580d307fa2a6c3d08879102a230c4ab807f01310006056840f08d61964045882904020714026868b0a0614fc000838b0fce1e0c51a846b001603dc2a285430a7e1a2c28184710126201c1738b4b0fc21b8433f82d505ae046c04481050e2a1c4c12081d1039a255c43e81b6840302b40e2804d0d16140c23586590406087c3f387eb0f061e84207808b0402002c07b875b015a103c2358659011607142818bbe844323e405088c284030804026421f838a013434585030715080e05688b3081e02b2100c00301a61d7429f8ce9160a23e2056c1c5009a02b428182010fce1e0c320891116b62462100c68b071502b605681c988d603a2056c46b015a09140e2804d0d16140c32c848f0116072479f87df131502b605682c1161902b6026865915f626cc363846b0159072612286411e6907160e2846b097e2c340e48dd10e85072674f804c838b071c0e2898312fe178c4a985af08d6196425481c911fe20a472889cf1a0a1fa40498ea10402197a0eece510f5a3db20e2c1c5039227e447f41c99192254c0268641122e23ac472801912fd071623586591282071447f81c71052275465581c900163c9c39d8a190b7211ca0e4c46b0cca000a0e3c6e30099071623585b912fe250432c804d015a07244c18e2911c9065e47f8905117623e447d890109ee29d45ad41598806006a06fc04d0c821ecc489408b848e077200dc08b097e0714045801b01d1022e04588ef1e06103c4598f0281173c0c4ae8991035216dc04581851a7e0a9412c8093003625b47818e6d12ba2644451840f0d3a234c2528ac6811726444ae85b7003626640cb87b10e4a06a40458f03081e3d3c06f88a31eae1ecc20a408b9e06257400d896d13220564484808b11de34fc2db8999032e1ec439e840f1952234a0acc01b0116056400d8f031146267c4b68e6d1322269c4778d17129633744cc41599e06006c45189a7095238f200dc1c7040600cc4c888ef003616dc4ae815909963c0c4fd862d1039083e19981b6840705640e38821079e)) (q (ReplayFast.packedGroup 6 0x25fa0b3c00501ee0cf4095801b05de1d143f382d513b217144c04163825613ac00d4135811e25fc00280f71282013419e81ad01e604844728295026a23fc174818f1baa08a44c1812b0036289c0008962826b0134004808f0896260c07980d9024e25fc026812111ca250444c85b91c510486026810591d60022079c08f038e2322047c1590cb200040478163100a307449e408f82b2000409080f3011e059c47d408f81e605640008121127a013404788c509aa065a047c159000a03dc02682790e9e0bbc19e80d905160d8c10d8641034e372c0478ad681e705640008121000a03dc49e88e101e623ec02682790e9e2f1c4f8896881e704840ac800111c2001407b893d05de013419e81050372231414a813512d203cc4b2413582420564000813483730d9c35d86528243307409041979b9600220b4c2a50011058e0ac868d0099020604081d4827723747438944826b13ac4f88e34824b2d6435e8246815f04d40ff82e080f7106c057400b80f6000a002c04d000a00263208002800b0014012800b0012049415582b1054a05a40b1813a82d30494152800500120ac40058359052e317409d4009824a002c2658005052637441c3811119c60d64131800901222afc23d8d50824b289c00540a796a20f3a002c0050016056425a8de713ce12540ba8c68800b002c59c80a7024a19640b4800b0ffe12d4002800b144e0d6c1ac826102de00220b4c659014e01345ee81250212005400586c7179e27ec0dc83cf0f02021c0e6861301a50496053865900160a94451861f0d8e28a2053c00b183a034c26386fb0c220f4c6e681251e1605a2005c8eb014e006c00088e1001601340cb81c903ba12ec4f780e90002253c4b389690f1a0d9c2ea85bd045223145798d5b16fe1f1447d82e70e3e0a94530825483bb013400d800112ce00547ab89630bce103c07488c5129e07740008963081e20a4462816d163e0bf427588fa8393029c00d8197009a00040058015127a1ecc6af80e9000223144b18967129e07240eec9690baa0e220e4c001198e24f20cbc04d00021a3476487b31279029e475839b014e04ac0058087009a0724353846b01d2065a0e6c983128225fc47f81ed130103a647580e8832f11ac000801b0256021c0e4839b014e056400a8ed911d6103c0cb8797039a077429f8b711712301c3b041dd8002006c09580150f2e05640438ed908d607747ac84f7132a07b60f688e483bb000400d812b02b211ac66881dc839b36fc46541c98cb205641cd81ac838b05941a383648373194432782af09962a3a0d8c0f7126906be02689a4830f0fa41f2827e8303180477c406183ce0182085c1bb1bce377413840eb819e2fc424c818b17d209c40758265021628720b7c3bb0331056e14f826882a3035424c41338c6615ec31a412f8d822e6c20e40f58d8203d440b852908be17cc2c683790c6d03d636080451b26207c31786ce808b1b04022867706de207a06bc35106a5015635c8055079207e44114049991e012203bc04f09622172038c23d06fe2884622814d16290126141856a800704cc03880d71226000c44489168007035c4898133122201dc46c8049123a16f40018181121e04bc07a88bc81af01c4024891d00ee236409788bd0266244401680030302243c06b813d10120004252892102b2029c48b890d02a21c343a9879f04322f94614870305d60a320a8c1331222012448e800102b2245c227812f117a1294001890f00ee236411485bd005a2a6c51c876b0d961d5c1e68597123101c603b88d9025e22f40998911000623cc1638a270caa244c25d891700e22462099c003030201dc0978b0d058e04cc09584eb124104ce097800300ee2c3409382c6800704bc0018dd3078d000e06b8a2d122e01dc46c812f117a244401684ab02661acc35e89211246247400085bd089e244c25a818711e6000c0ad83cc80071d9c3b583b30f3e03dc68c8387000504ce099812b12422fdc0a84133923228b448b891d122201dc46c812f117a04cc0c389130fba246a099c0d7145a245c488807711b204bc45e88f300e2244c409891d089e16f425581b108820b7c07b87a1070e245468c892281af012448e80d702661a24491413382b205bc48b40d78092247409788bd0266035c4898001124205643598025122e2d8c2508b591222248c22782430ac61e743c18a251cf5035e0998049025e0f1c02480d707a6245a06bc049026624440d781b100ee236409788f3123a24642de88bd005a12ac22782df0eda304c1e58391075e12d406b84948363347449041af8266061e15b8a268267012409981590002244c1e981590002244c097807702d300cc0f84133809201dc09780330266244c0f881331226012448e807711b224642d88917121e04bc45e891101eb3c3c07a41339232012448b890f123a01dc46c812f117a04cc48880e5124504ce024807711b224640978187024e23ca03bc133034e1a1451b8076826704cc024891c8267069c30884571226000449081331a5a243a099c1a70c22115c48980011242246448b812f117a12840b488f3024e2444099843882d3069c48b812f117a05b41b0861108ae244c48c84a1014205a4488844f073e295c5b1800b121a2e9c63e4169848a0d844898919034e245c0d4812f117a20241de84bf077200bc24887510f3a) (ReplayFast.packedGroup 6 0x19d40f380ff05a609dc0d98223083e001c053827b074d03f638c853f0c0e18242e180fd09fa0aaa07ec6070c12170c27380ff01fa078a157c7470dee319c155c4e903ce0a9607f8276845b1c6463342238bb617740f382d505ae171c0e881d301fe088c13b839507620e3a0d9c1af01ee06c419e80790bba176c2e981050202021c0d984fd03d206dc39882a50e6a1c5c5de82d5021207442e2822d0d061fec0c586df18a209cc1b142a5835e03dc0d8833d00f204143a787f318da064c341806917e60ccc589813d07760a420d9c33d03661fcc34185c50b860b5462a84e283671c5c38c81b305a90a0632080de84fb03a403585d300c5031e15180c7063a003a134c28101be09f4084415784da09a46e081571c061f94749825706b20f4415285f3065d0a9615083d11b5a014c2fc832700ad06860d0819882df068c0b742978c9a27b20f0c69703c10586346816085271534200429189b61552143c4db0a6509fe26d83f284f7136c1fa411789b6045a00ac4f1002909e6276801484cb13bc00a411182220052131c5190029098628e801484ab148400a4107820e0052087c10f0029094628d8014848f147c00a42458aa60052121c54b0029090628a80148467144400a42258aa20052038c2b300e108862d0836a83c317f40f041618516058210fc42f08d1086635a83748427176474541c58d320712009c01306810846009833e841701445b342098c16189a101c4f716b508063508cc283ff032c104417b8a5a0e5a0a6c05b020102fe0a6817a8063016c08440298062134c05f81a300620c740148f3d17b507e627980148053068c55480291ac22dea0b9c1a502e5013605a804c800300042d941f180020dea078c00101e107b60008b5c802f000400b41dd80021a4a0eac0010b59009e00080268177000405d41cd8002127a0e4c0011359071e0008eae837f00044de41b9800235aa0d6c0010a2d069e00089aa832f0004725419380021aa20c5c0010eb105a6000827a824700040914167800216fa0b1c00115b905660008a6a827700043474135800211fa095c0010b49049e0008d3c824b00042dd4121800231d208fc00110e1047600082cc82130004476410580022612080c001105503de000894881e7000436440e98002265a072c0010591037e000891e81b3000436140c980021b1205bc0011345029e000895a811f000426c408d800225aa043c001120d01a600088d080c700044c7405980ca02dc203404d890212142598c0c804b00b464e401b80020a1c48f8dd91291004600089a3132e2ca44c7400b800220ac49a8997020203f40c340098002095c12d81930192379c16540058622075c1714003800226144a480d91bce236c0c5893518da0ba43a88a6b0e6e03e451e824a800301a40318005000601640018005056e112c32181af000a000c012800119fa002c4b488c512c6002400a83890bc62592004c00119fa002c1de8e4912d2258c0018005056e08cc043896711c217542de8bf90b021f0c448848c8003056400080df000500160028003009a28040044005809a04140088069003600044b488fb009a002c00280f711c216f40df89648023000c35e804d0ca20044001406980060134513801185560022005c0110016253c000801b009a000c35983610c822f8c328405980020096034801a80230494001400b8016000c3b982470005002e0268a2700060d843208be28007002c04781ad00b211ac07488eb081e000c00880f3011e190c544802511ee23e446b8901117603940d74025800a03dc0088059081e23ac23580e90faa009446088cb11723a24461402580b2000400d808d004a0052046c08f0022000c02c840f11d611ac0748a8901e6190c27b8cd10a7e06ba02cc003002203cc047800501ee029c02c88fb191a24f4174840f11d61f5470487510e6e0c4a02cc0a7011e12d400183210006103c046803303e2023c0d6804d002203cc00280f7004a021c00a853f07da01643e287c10cd22814558813a814f000c069408d8022029a001c08f035a0134095801b0002004400280f70c82000c04688fb127a010419e840f0e9e21b2046c04d0c82000c090812b00360044079800501ee1ffc3ea808d11ee22ec068c1091b5502360088121009a1904001800501ee03cc095801b0ffe12d45fb8033144e18b404780410e9e3b74046811f12850236020874f18da22e446581091565004604680110256021a008c08d0256034c0088063881e002a008c0d1011a04ac3218127004a0054031811d035e02340958127002203ca08ec025002a04ac079808f000a03dc3428f53009a0cf429f86830fde0162031c8b300150046008853f00c50346002808d026a013434280d10256119c09380f3011e009400a853f00b21f04502811d1ecd016654780591426113c31287d90ba6084a09ac4b514a6002a086c5cb08321722046c135011e058c086808c82c704d40478cbe811b29ec09a87a300360004079808f000a03dc02686c70c9e2fdc046893d138a231209ac01b011e06b427540f3824204d404788ff11ca25040798983000a03dc0268bc7032e1d4209ac643035e05a409a40f3800a03dc0478941024204ac00d800112c6013419e81ad026a03cc47280d902c623fc16380410fe6059c341853d1bce279a0b3c00501ee059c0cbc737177a)))) (q (q (q (ReplayFast.packedGroup 6 0x3e00680e9035e09f40dc85dd0bb604142e8800f0a7a14fc2a285430112021c0d980a30cd21cdc127818a8147021c07481010e8a1ee405182d501560bc410740a3810e0b3c08280e90202074413b828d03ce046405182f102c603e413281f9048e014c1f88e83085a0eec5c389cd028230ca055c2db0b9e03e41f181f8811311ac030c1470315003e2e880e90bb617740dc827d001a11ac0c58061010e01c46f880f708d601e40d7808b020a04042e88109001e009c03482950112379c0f68139034a09b405584f50cea0b9c1298c5301221d3c07c8c4c81572c2c3ce879b0f321e0c38b8a050d06171423882db012602aa044c4f716161e6c3cc80fd011104e612282250fc9026e27b8aad1615003e151800e80e31adc18f80db15160554038867702720a1c028819481170cd419e8de313a203dc14f8a2e80c3062c0d7809b029e182430385fb0bba176c2e98105020217440b58061043a1adc0b48109031e310c0f38277027a022c3d38c03014e0824117c6a3027f05cc3f2408b8dc20b5455782e700d219dc27a817e80c3182430385fb02021ccc39d86e10f420b5416d867905ce0ba417880f703ce1adc0b482770cee042409f84f50ad2022c030414f8136062c0d785d102d606bc0a784f5045e1e9c399824f843a088c07880bd1862042460180a68447088c034422f940a1b8434182d50d0a12b20a7c10502fe01a45fe877f140a1b843418685029d088e55781b5803e04220b5c5dd020a04042e8834b069a06cc27b817f00d205ac67483710f1505ae27b816b0f1e319a0d9c33d033b03dc0bec6b702ab19c43378247102d026e0d7809b067a03dc168833503a607440c580f102aa0aa45f44155867a03dc12f846b0bba174c08281010ba201a40e680a11e921ce439d81b31472286427b828d08e6055438d872f0b2604240ce822f051e06d204dc1d30b8a062c2ee85db020a174404d82e705d203dc35b80f10cee13d40d9817f00d22abc583810904e608f40be41d99862029a04dc25f059e04040ec80f902c61d143348737043a0d840788c4304923d24127820700d2026c39f8c3104220a7405385b70b3907660d781d9043a03c47a4824f00d2024c0678090843b041403c80f718fa2ef40f1c069017a04220ecc1050e662814341868500f206cc27a84f70cee205c00a8265086e10241228b150d361f920d9c73b14322ff4034817f817a30c4084808b014d03c60c2818f01e204220b5c0a30f061cdc23a8597188505a635b8c4482cb0a3c03441558d6e0d24123866e829f0b541738670828f14f4096c0c70227379c0f6400d84fa06e4006805d90320232006c1b9011a09f42e8800d00ba03ee12880fb0236044c23e812d04ca12dc0328c5c825b06bc21b8245162a1f9425b848b0912064c0d288db04da019408e411b84f2375c00a4113981e2ea4089826481f706bc07b81b1067a094433a82e7090a120407d8279002a03e40aa8b15031612dc244806902b2236c14a810881f7303c2058c951bfa099473283d5025a2d5a02ec2510cea0b9c3a4805d00d209440548c8680bb01e407b805d066a069c036c10b02e60894088838c80bb021c0828ba50ea21cdc0c580c3106201b40b78108801b01e407b808d035e09f4082853f036606c4006805d068a1a0c3fd86df035e0d140c580c300da0eec0b78b13021201a410e8c9880bb02340d981b100ba107c061c18b035a05cc0dd87e480bb003404681b9036606c408281af0a7e01e407b80e90bba176c2e981010ba2030c0a3805d066a069c07d801d0f361c6427280f905ca338c0b981d881f7126c08d836d023d017607b810502d606bc29f807902021a0c3fa87f30ff21fec33487190f421b7c00e856901f6017413787310efa114c1de83bf0786047c2ce8185029e021c17d818f1dc103ee08281af0a7e03ec27241478ba2030c29f80f7020207a40f3873104ee0d1c0b286830fea1fe43fd86690f421b7c00e83370ad212ac1df83c300d216740c28147029f0c54562414781ee021c0a0818f02fd030e29f80f7020213d427e86750e92079c1738277068e059434181410df900360dc808d036606c408281af0a7e03a42ee85db0c0e18242e1800d02d213a4082853f00f203dc08085d10f261c6436f879b0c82037c6f3808513fa029c0a7820703ce1c1c13b8165028e030c255801d09ea19d43a482e702820d920a7cde713fa046427e801d0936047c05e80a9006e053a0b4c67d035d046e4d880cf135d003607485c3035e182430381b9011a06cc0d881050a7e01e407b85dd0bb6174c08080f9001a0cd41a387210666021c0a0872d036e13f40b582fb0236138c3c787930e6e1b7c57c8a46801b02342e8800c8283021c06ec27302d204846288108801b03e408281af0a7e01e407b818b1bce27f4048809300ca02a40438069023e0a2c00687350e32092c64d84e2801b05b414587090e9e03740718377028200320d9c105035e14fc03c80f701d217742ed8101067a06cc3f986830c0e18242e285c3055e0b5416d8331054906ce0d780f7067a041429f81b901d2174438b87190366171c32080df03c6139407c82d505d2021c032842283c713d426f867505ce0b620d9c1af01ee0cf4082853f00f2040407485db0bba03f434187f50f6e1c6438b82cf037209f42e885cf09c6074427a84fd09d2) (ReplayFast.packedGroup 6 0x2402d80c3096e0a045f989b108760a440d681ba818702a4004805b020a14fc0318007014e03dc034816d01c6062c00e80b51bce05d4148816f0185038e00e8067025d030e034808701ee0474084826d0b6e00b4574819b0f621c9422a40b582160d641ad8dee8153001c128806d044a016c0614091878a0f042cc407d8ace0ffc08c406d816a099413c84b718ba32542424009801212c410c404f8d6a14942628090801300240548d528013354c0c584b10df6366c003852508fa0e44049804f001201b429e805b01ee06bc035808700c601a40d8828b05d20cf412587390e661cd44e78a050e9e1a0c1b186170c321662036c07d09210026003818b1aa612c437d8d9b009e149423e8391012600240ea85890a7a016c07b81af00d6021c031806903620a2c174833d04961ce43998735139e28143a7868306c6185c2cc404f9aa61494258847d0df601b400483ab0b12013c3268cbd1bda0d6427c406d8a4a131465180a908fa0ea462e806c802b121464a8014816b325c13c409188c233542c88131090101b618c812119ca19d2026c04d0909001e00381dd01de001a026c015181e0992004c411043d001e02d809100da007400384f50a4a0944297832500c6199c7058109020a03dc034816d035e14fc0048069020a029c08f802d0b6e159c3ce86690e16038c0498b26800f22fc12e810501ee02440348007009a001c0798672809b0c540d781b105ce01ac0338c530e9a2814558853f0219001e02680b502f6001a05ac06d0cea17d440f80b504b6095c1508194809b03a40d7810501ee01a40b681010122029c08f804d05ce0c5400381b107ee17cc19e8c530e9e1d343aa8717140a1e8444f80fb0a7e08b434181590c120b5407f8275039e06da026c675009a207a004c00913f904be082806b014e075408f844f16fa1b32004c0650011024602d8090822f01e429286850cee207c0ee409181ee04bc048811702120a5403485a70166199c26681f7000e14bc546411784e604bc04881170a5e04dc05a817b00a504de12b84850752001a048c2730122076c128812f04e601942428c951bce09e4136819f0271045e1928e0a812304bc032827304b2095c0fb8315064e14bc24084850b6a379c0a98117012104be00d824d04d20a1407b410382f2132408141218bee014c2978481026e19d2086c2510aae14f413c8265021a03cc18f8817081612145f68c5c8233143c1038794821b19bc33981fb04f209944eb8e7c801706c4074801d0b920404086800b05da0b5a083c4ff1b1e3bfa066c4bd0c9a033207eccd303222baa07ac4f504f1007600e827c81db090413c40b99c4e3cdc135406f8222099200ec1b9000a174400e880b0119007603785d1000a1ad433b82e7031602e412f801d03ee0c940f9808700c602040848127047e07040e182ad006902060908b0303fe029a00ec5d100de001435a80b90cee062c0d782e70cb203dc040846108be029c0298319000e04640d88087067a007408481211606018a00ec0870c223144053846b020209cc15680690176028455e8c330e661cec20286e114320b5423981df073e007205fc0690032018a040c5d1000a1ad431d85d1000a1ad40378081031602fc11a87e5034619340a5858c817f174400280b90d6a0832040c45b01f901be002808108b606e412085290c1601bc326827f1731020600280810ae215cc2e8864d0a9e06e441a8231162a18da040c0bf031600142e881b9106a1ad403180cb038e02043f28b15046218ca040c0d50196029c04684f513da1bec24c808100d215fc1d7846f0f0a1dac0768109047218ea076c5b718c502fe0028525037102e60c580050ba202e404684b10df6212a05cc0ed000a1b040c585d1017e03d433b80b7025e16342c5808308be116c24d80870d460e0c1c0823b046e09cc15480530fca01a405c81b101aa333c083815c825f17440028171109503d605f80ed000a06e407a81710b062c5402240f5800a06e441a823b031602fc3608383027a1a8a05fc0bf000a1abc0dc40bf81da00142e881b9025e05c40bc80bf162a03d209ec00508b61b042e880fd8c1618c2076c005031617440dc86c10c9a0d5411b80ed0aea19da076c81708be192a05cc5d101fa06e2051c237042e18da040c49b1aea02ea036c193035d015e08280f700f22c2a002c00500c500fe10280808057062c1548b1301da00aa007c255001d007601f87bd0be1003e1238052801b0c5461787210172095c12d82a11ad900160dc800f001a11ac074827d020a0014051810509ee06bc29f81b10bba040402b877f14162814388879b09c613940c585c307ce03e43fe807901ee1a0c1a2801c80af13dc0d8820308e211bc053839103160ee40498c3100d2028404383151a9a015c6b6803317020522002c1b9001e06c4006846b04fa1744002813d066a01b40be81a6800b1d2412a824700a60444105800507b2380c09c81ec827b09f400681b9001e06c408285d1010e04f43a8879d02fa01e407b814f09ea03ac0348abb174903ae0c580eb02720d64036414f820a05040348b0b0a7a2ff469c8088828305fc0c5413d815617443c18737027a01a40ce80a105160634583413d8cd2123c053818b017a34c408440fd8d6e3982055c46b020a028e0e6849d091e029a044c46b020a01a40f680c10ab1)) (q (ReplayFast.packedGroup 6 0x2c2037c9fd0966104a030c6c102f23794066405d8d82008c2308c491b490156230806e807b27f46c88b14804713140118df700662c5401e8b83046e1f92022c08900010066022800300b603dc00c8105016e021c0468cab0a062cc43f3878300aa029c0e3849d08dd015600180f7020a02dc0468895091e01a2022c05b00320234043818b0006059c05b81050a06018c1c587e70e6e050411140378d8205e41da82968053142c181401980b6023404380630032123c0c58003097a02dc05e80cf021200dc0148b0109fe04940a280f68053090c2494007855a001c014401980b600740c5805b00d2023404380cb01760064145828f036a03da00cc0030196029c04380a100c60114092801f00320422022c003016e041c0e482430169005e12189be801f08f455540078d8208f40d182a703ca02142d181988007001c001818b15160194022805b001e001c0c580810006036c6b68017036206bc045813b00aa003c040800100b6018c00380030316036c0c281af003a019c534868280ab01840034045800e000c0c5805501b5001e02d800700d2018c043800f00d60204084818b035e0114082813b01d2019c21281d8808b062c02d800700d202040018b01186200da003c05b008a02340438063010204240d7818b001e01ac00381050276019c074842506da029a003c00f000e062a022c05b010e02040848063001e000400e8ab4801f000c0c5800f053e026c1ab8b15008a025c038400f8006016c02e802b011a018c0c5805d00b60294082808702fe13dc007405d80b601a4031805b0006017402d8087010204240c7828f014a0414401800e814b016c04380030316020408480a50196023401b80a7160202fa022c003063e026c04183550c9a0112052c8190005026e001829f01b60c7c35b808106fe08ec0ca409780060c7c35b82b517720e8a038c00301b602040f58070801f000c35b800e8113007c0c5408582e20d5c1c2400f82aa17d440f800f1529020602d81af000601de00f819280df13141f040578d4602e200bc003069e2f02003c4b10df6354c292800305261a8c3f281a502b6057c003817b13fa10745ba8cbc800f000c14986a309621bec3f281a502be056c6a986b900ee32f4138400594da166a001c0070006016c08281af011a00140e6849d014e30c40c94005800e016c0828003011a001427b81af0a7e018c07b80790316005c0438d03028201a200bc007020a06bc29f8079000600340638068801b041404684f701ee026c02b80930f361c6427280f908450016001805b011a001c055805b00c600340038003000a02340d7810501ee064c00b808700de1c243a78081186202f407580a702122acc0d84081810e041407b8069011231b41128139036206b40b9406f80c602345248a0b0e6a00bc382806905160284583808501cd005e031808d025a005c1128245018e296458a8de700d2286c0848215014e06fc047803b0b6e12543d783af0eda318a017c48f017a029c01d8108802f04b40b98138801b001c052805b01d2019c00e8003011a01ac08280f7020201e403188af014e00343fa87f30fee1fe43fd86690f6e2a6c3d086df0b923c541f18109002e123c03481cd005e021c6f880f700d205b400d81a706d2272c30d853d0a7e03d42b640178f6e17242e5808d020a22bc05385990b36089c0c0861d0732060c210848f010a073400b82110a8a1412006c05b00d6000c04680e9000e01e408280a500ce018c45780a701ee062c00681b1067a2ac4618806918fa051c043400d80b6001c082806b014a03a403c80670316000c0468063115e029c167806f015200340a3868280df0ee40d185ab016a379c721835914b9001e037805b000e000c046818b04be14ac0d880cb01760a6405e808702120204031406f80b6025c0d88007000602340c580c300c6032c05380f705d2097c040839f021202f403740c380b6001c14c8086810303dc1748080812f14ac003c0070972016c0d78097032502c61dc8ca10c9a26fa054c0d300b603dc074806303c2042203ec05b003900360018335001a069a037c06901420a2c3c34007800e013e02d80e8800f001c00181d501a6016c07b801d014e06bc0d8808d037e018c0338cdd0b3204243d387af140a1ed450c8193156230b41f180bd01762bbc26e804e800f016c0d78003011a01ac05380e9003a03dc0ea81bf00c633740848007010e0c8c03480bd0325013e12180ec800f016c074806b00c606bc033801d03aa000c04681bf0b321e9c3da89e3039606f43d78a19140a03dc66e810903ba001c61783350d06064c26e8a33017611ba006c9d10019001e121824100dd000e03e80030d0a001c0ee80790a5611840278525190e02c408b881f16ae18ea03ec00300f2077440584b10a4a099a036c23516c1000e052800300b619041b680de80070294054800700da016c07b808700c6000c0c5800985120a2c0f14003814e001c0048105031606c404380f700061fd43fd87370dbe2ef463681e28007001c00480f7036204140c5853f067a021c34185fb003a2acc0938109017a379c034800304e101b60548007001211ac32c825100da14f4061811f00b601a408080f7010e018c0d88105051605b41748c6d0ea21d5439b87a115c209240c8807c818709446438bed192a046a054c0a50152) (ReplayFast.packedGroup 6 0x184400e803f02120a5401685b7007600a43d789cf14861db43f480c500960ae40f7401580b600440d780230501004604b805b001e021407b8063000e02340828503003a0e2c3f387eb0cd21c2c3d08011015601a40b68b0b0ada14f40f680c1002a029c01d80910212038401f801a802b025c02d8105000e003c07b8085011a140c1c587eb0f4202ac008806902da15b42218b0b0a7a0ee400a803307b60cb45508278802b00640c54011812e016c0078007010a0234082850307161f9c334801d00c600bc0c5400f83160114004805b012e018c003808d020a026c00880a7038e004c01a800f021216dc10980e8802301140098007003e015c01c8dc1044a01ac6ee400783160db4008800703150016024800504c60984088805d00a5001e02d8097020a01540348007004203dc0b6809b035e0db400e811f002a2e1427d853f1895001e02d81af0326016c031803d021201940368007014e16dc04280f7036212c400e804107220014241406d831601b401ec065007a0042032c05b012e06c40d7805500d20414032810900de03dc14a80d080df062c032806d808a01b2032c09700b604140d881af00aa01a404480f7007e006c00e8daa80ab004c0c5404d812e0bbc19d80ff05ad010675b809680430154020834f0c8a00840124049800a04440264015800a044400a4025808200946b6806e804304a4024401580ba008400a400580ca0012037c63f000901b60ed800480d727a400240619082001202ec20b00090166448800480ab38cc00240519bc60012024c37d0009011614f800480830c24002403780820012004c005006e002400f804180ae15344f48030807f37c40024039877209140a84031800a0a7c1368a2309320d5c50e4011800a12c402c4007800a00642308007006601544db80111b4a11ec7478db10b4618d200cc00503460a840ab4007800a001c05982a31081004e063800480230014262840680131b0425880090d4615344da4009800a020c14f84b1176e056c32d805100f62194051864c800b016c043800901ba016c0d781930022001400c836d03a900460c9800500b601ac01c8009032e03dc04381dd0032004403184b10526178c61188010ab603f437d8ad302121f9c3f681890fca024c05e86690e6e1b7c0fe80690b3205845c98cc90722004c243827709ea08cc2a380ad18210026018818b001209cc00c802b8526015a004c05b035e00e4002806b00c6178c00c8105027600c40c58087007e029c0ea844f0056002408480470362019c17987ce807f00c40c5805b003e30c400481088063062c008801909620a4c37d822e8047090c4f640099cb605940434005800a062c011805b01ee0024043402380b600140c5801f0062021c147806900560062010c26104c6014a002c05b00c6021c01c80110032062c0d780cb014e001407b80230362010419e874f1a82086c0108109003a2aca010c01909621bec58a82930fca069406580bd006a379c0e184931e9a04ca002c18b0022016c0d7806300321b0400f80050d82042401085b7014d008e25882930df606b409f40058022016c0438063007200642588293009206c406b8023021200840c780a7007e007407484af0f621cf412482e700c201a4072802d06fe086c002403f81ae1bec09f402380320a4c06b84b1007a008c022803f0926148c2938478808b08f432680451539012602d808700c600e403b8109031e213439c89cf00e603a2022c45f0af900fe543858b0b0e05dc0b8845f0fca0c2c02981d705b900961a782dc8023016c082808700c600e40808019035e026c00880f7032e009403585e31002308c3f387eb0fda042439b87a10dbe07140c58ad3049202f4049819100d205b45d2809d0cfe0d141418049175a126c27a8480804b004402e805b0072065c07b809b035e0414043806302020064012818b003a03a44e08ad30fce1fa43f686690e6e1eec36f88310492071408485950322062405e806918ae2e94664809d036200fc0c3807100d90096308801100b600e40cb80f7013604140438063004a1d3c0c58045035202f400e80e900d227045698cf102da02543f3809d148e19a4110872e808b03dc031803903560422012ca31014a03a2008c011008a016c01c8063002201ac2f18081013606bc0828087004a06c40378109031e156c1738281069e357c32282dd025201d41c1406f80c6041401281b1008e062a012c03900d6110404481088023026c02d81af010e018c01c80190022007401281b1011204240c785b7014e0db44fe83b900de3644708819909ea02a4057402580b6021c0318039188e1f9c39b884d0212007c14040118136016c0d78105010e018c01c8101003200740748cf10022062c07880730ab61ec44e783050e4a1fa40a18b4703d213d4398806f014e18441b0805b003e357c084802500d1004604d805b010e018c01c81b105e60042054c2e706b90046078855a8007000c00840a5800607c2050c0030245026e0018166812f000c09a408b800604aa042c0030249020600180d880bb000c0644039800602da011c6c10072040c1854021898a1184011805d1b4a07ec0fa8639162a05c4010406d8346020458a816f00da1f92040c10f01aa09141ad814b02b901c659b83b913fa36440d08138807f27842cf85cd0c0e062401f403d807a))) (q (q (ReplayFast.packedGroup 4 0x1f9c3f487e10cd21eec14d8aed0b9630b42a4853f03a2073c1f2837104de007c17b877d000211443e7401180b6001c03e809700120114015836d020a029c0ea8612801f01f404b8007009e002402d81b1035e019c0508063001e004407b833d10b20bbc3f089dd140a1b841f182d7156203e429e81f88023016c03e8007012e0024027814d008a0d840468063035e019c0508057044a0eec0188491019e004405381d5011e071c576802900be1e9c4e78a490a1a1ed43f487c30b9600dc17a8e1303a206a4115401180b6001c0a68009009e025c0228057044a00c406780690776124424d8063035e019c0508017003e041400080990402140c58e807e801f025c027800900b6001c03181b1035e019c050800f01ee21643f48a9b1e2a00fc084400f80b6001c004804f012e011403181af00ce02840158057020a089459b80a703aa113c65b80590f85003602d81ad00a1002606980078316025c02d800700c6003c004807d001a029c04684ff010a00fc32e8c350211003602d8009001e001c61880cb00d2009c03c800d0a7a044a004c05b035e00440228008802301f4007809700b6001c0468013004e027c0498045003e0182004c0090115003e0c5805b012e05340038011002e071c0538015004e01a42ab800f010a03dc0d78063011a) (ReplayFast.packedGroup 2 0x16c03181af00ce028478a8cdd0f8606fc518801704020412005c003008e0092001c009012e001c027805b001e06c40d780670142018c00880f7067a216417787e90fc2000c3dd86e103a6073c026800a8023016c027814d000e01f404b80090362003c03181af00ce028402280570022107c04684ff0086)) (q (ReplayFast.packedGroup 1 0x284084800104523c5408a8a0d0f860d141a382ff06021edc1b88c2c8007016c0018005011a002c07b800f0212003411280b4801f001c0048097009e) (ReplayFast.packedGroup 0 0xc5805b001603dc001803f00b6001c04b814d009e002403181af00ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474016 : (runProg 6 (evenMask 217) (s2474016,get4 s2474016 0) p2474016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h58 h59 h107 h113 h115 h116 h122 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u49 := (R u113 Z2488 113)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u114 := (R u121 (R u115 (R u113 Z2516 113) 115) 121)
  have u117 := (R u121 (R u115 (R u113 Z2525 113) 115) 121)
  have u97 := (R u121 (R u115 (R u113 Z2528 113) 115) 121)
  have u81 := (R u121 (R u115 (R u113 Z2529 113) 115) 121)
  have good : Claims4 f s2474016 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3902,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1116 7),(R u6 Z1921 6),Z2810⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3982,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1382,(R (R Z2166 u105 105) u122 122),Z3231⟩,⟨⟨Z599,(R Z4056 u114 114),Z599,Z599⟩,Z1497,Z2340,Z3422⟩,⟨⟨(R u1 Z795 1),(R Z4142 u117 117),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1636,Z2473,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3925 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1172,(R u7 Z1962 7),Z2882⟩,⟨⟨Z437,(R Z4001 u114 114),Z437,Z437⟩,Z1403,Z2236,Z3278⟩,⟨⟨(R u6 Z650 6),Z4075,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1522,Z2365,Z3512⟩,⟨⟨(R u115 Z931 115),(R Z4164 u127 127),(R u115 Z931 115),(R u115 Z931 115)⟩,Z1710,(R Z2567 u58 58),Z3762⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3946,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1212,Z2005,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z474,Z4019,Z474,Z474⟩,Z1419,(R u107 Z2258 107),Z3310⟩,⟨⟨(R u7 Z697 7),Z4094,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1540,Z2386,Z3589⟩,⟨(R Z999 u116 116),Z1812,(R Z2672 u51 51),Z3826⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3964,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1353,Z2054,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z552,Z4037,Z552,Z552⟩,(R Z1478 u125 125),Z2291,Z3341⟩,⟨⟨Z745,Z4114,Z745,Z745⟩,Z1587,Z2450,Z3641⟩,⟨(R u6 Z1069 6),(R Z1851 u116 116),Z2762,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3909,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1142 71),(R u70 Z1935 70),Z2821⟩,⟨⟨(R u1 Z373 1),Z3986,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1386,(R u107 Z2201 107),Z3266⟩,⟨⟨Z612,Z4061,Z612,Z612⟩,Z1508,Z2345,Z3433⟩,⟨⟨Z854,(R Z4146 u127 127),Z854,Z854⟩,(R u1 Z1644 1),Z2483,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3932,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1181,(R u7 Z1974 7),Z2887⟩,⟨⟨Z451,Z4007,Z451,Z451⟩,Z1407,Z2240,Z3282⟩,⟨⟨(R u70 Z661 70),Z4079,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1528,Z2369,Z3519⟩,⟨Z951,Z1730,(R u115 Z2639 115),Z3776⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3950,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R Z1291 u25 25) u58 58),Z2019,(R u59 Z3059 59)⟩,⟨⟨(R u107 Z504 107),Z4024,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1425,Z2262,(R Z3315 u127 127)⟩,⟨⟨(R u71 Z714 71),Z4099,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1547,Z2398,Z3602⟩,⟨(R Z1003 u116 116),Z1823,(R (R Z2721 u49 49) u61 61),Z3830⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3970 u117 117),(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1370 u89 89) u123 123),Z2063,Z3198⟩,⟨⟨Z561,(R Z4043 u117 117),Z561,Z561⟩,Z1482,(R (R Z2302 u41 41) u61 61),Z3375⟩,⟨⟨Z752,Z4119,Z752,Z752⟩,Z1612,Z2459,Z3654⟩,⟨(R u70 Z1086 70),Z1869,Z2767,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3913,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1150 71),(R u70 Z1944 70),Z2859⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3990,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1390,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3270⟩,⟨⟨Z625,Z4065,Z625,Z625⟩,Z1512,Z2356,Z3439⟩,⟨⟨Z863,(R Z4151 u114 114),Z863,Z863⟩,Z1693,Z2487,Z3739⟩⟩,⟨⟨⟨Z187,Z3936,Z187,Z187⟩,Z1193,(R u71 Z1993 71),(R Z2906 u116 116)⟩,⟨⟨Z460,Z4011,Z460,Z460⟩,Z1411,(R u107 Z2250 107),Z3302⟩,⟨⟨(R u70 Z670 70),(R Z4085 u117 117),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1532,Z2376,Z3550⟩,⟨Z970,Z1747,Z2660,Z3783⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3954,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1295 u58 58),Z2033,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u107 Z513 107),Z4029,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1430,Z2266,Z3320⟩,⟨⟨(R u71 Z723 71),Z4104,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1562,(R u107 Z2419 107),Z3616⟩,⟨Z1019,Z1832,Z2753,Z3859⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3974,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2140 u41 41) u58 58),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z576,(R Z4047 u127 127),Z576,Z576⟩,Z1487,(R (R Z2327 u105 105) u125 125),Z3382⟩,⟨⟨Z775,Z4132,Z775,Z775⟩,Z1617,Z2463,Z3661⟩,⟨(R u70 Z1095 70),(R (R (R Z1901 u69 69) u97 97) u117 117),Z2779,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3918,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1156 71),(R u70 Z1950 70),Z2866⟩,⟨⟨Z428,Z3994,Z428,Z428⟩,Z1394,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3274⟩,⟨⟨Z633,(R Z4070 u114 114),Z633,Z633⟩,Z1517,Z2360,Z3467⟩,⟨⟨(R (R Z896 u81 81) u114 114),(R Z4160 u117 117),(R (R Z896 u81 81) u114 114),(R (R Z896 u81 81) u114 114)⟩,Z1701,(R (R Z2562 u49 49) u58 58),Z3758⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3942,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1202,(R u71 Z2000 71),(R Z2910 u116 116)⟩,⟨⟨Z469,Z4015,Z469,Z469⟩,Z1415,(R u107 Z2254 107),Z3306⟩,⟨⟨(R u70 Z677 70),(R Z4089 u127 127),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1536,Z2380,Z3568⟩,⟨Z975,(R u115 (R u107 Z1780 107) 115),Z2664,Z3805⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3958,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1319 u89 89) u122 122),Z2043,Z3158⟩,⟨⟨Z527,Z4033,Z527,Z527⟩,(R Z1452 u61 61),Z2275,Z3333⟩,⟨⟨(R u71 Z730 71),Z4109,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1571,Z2437,Z3620⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),Z1847,Z2758,Z3863⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3978 u127 127),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1378,Z2158,(R u59 Z3216 59)⟩,⟨⟨Z580,Z4051,Z580,Z580⟩,Z1492,Z2331,Z3388⟩,⟨⟨Z784,Z4137,Z784,Z784⟩,Z1627,Z2467,Z3689⟩,⟨(R u70 Z1102 70),(R u6 Z1912 6),(R (R Z2804 u114 114) u117 117),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3904,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1118 7),(R u6 Z1923 6),Z2814⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3983,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1383,(R (R Z2167 u105 105) u122 122),(R Z3235 u61 61)⟩,⟨⟨(R Z601 u5 5),(R Z4058 u117 117),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1499,Z2341,Z3424⟩,⟨⟨(R u1 Z798 1),Z4143,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1637,Z2476,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3926 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1174,(R u7 Z1965 7),Z2883⟩,⟨⟨Z440,(R Z4002 u114 114),Z440,Z440⟩,Z1404,Z2237,Z3279⟩,⟨⟨(R u6 Z651 6),(R Z4076 u127 127),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1523,Z2366,Z3514⟩,⟨⟨(R u115 Z933 115),Z4165,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1715,(R u115 (R u113 Z2632 113) 115),Z3763⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3947,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1213,Z2011,Z3052⟩,⟨⟨(R Z498 u43 43),Z4020,(R Z498 u43 43),(R Z498 u43 43)⟩,Z1420,(R u107 Z2259 107),(R Z3311 u127 127)⟩,⟨⟨(R u7 Z703 7),(R Z4095 u114 114),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1541,Z2390,Z3591⟩,⟨(R Z1000 u116 116),Z1816,Z2703,Z3827⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3965 u114 114),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1354,Z2059,(R Z3182 u61 61)⟩,⟨⟨Z553,Z4039,Z553,Z553⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2297 u41 41) u61 61),Z3352⟩,⟨⟨Z746,Z4115,Z746,Z746⟩,Z1609,Z2456,Z3644⟩,⟨(R u6 Z1073 6),Z1852,Z2764,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3910,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u71 Z1144 71),(R u70 Z1938 70),(R u115 Z2838 115)⟩,⟨⟨(R u65 Z396 65),Z3987,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1387,(R u107 Z2203 107),Z3267⟩,⟨⟨Z618,(R Z4062 u127 127),Z618,Z618⟩,Z1509,Z2346,Z3434⟩,⟨⟨Z856,(R (R Z4148 u114 114) u117 117),Z856,Z856⟩,(R u1 Z1647 1),Z2484,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3933,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1184,(R u7 Z1977 7),Z2888⟩,⟨⟨Z453,Z4008,Z453,Z453⟩,Z1408,Z2241,Z3283⟩,⟨⟨(R u70 Z664 70),Z4081,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1529,Z2371,Z3524⟩,⟨Z960,(R (R Z1742 u97 97) u114 114),(R (R (R u115 Z2645 115) u116 116) u123 123),Z3778⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3951,(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R Z1292 u25 25) u58 58),Z2022,(R Z3078 u58 58)⟩,⟨⟨Z506,(R Z4025 u114 114),Z506,Z506⟩,Z1426,Z2263,Z3317⟩,⟨⟨(R u71 Z717 71),Z4100,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1549,(R u107 Z2409 107),Z3613⟩,⟨Z1004,Z1824,(R (R Z2722 u49 49) u61 61),Z3831⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3971,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1371 u89 89) u123 123),Z2117,Z3200⟩,⟨⟨Z569,Z4044,Z569,Z569⟩,Z1483,Z2306,Z3376⟩,⟨⟨Z755,Z4120,Z755,Z755⟩,Z1613,Z2460,Z3656⟩,⟨(R u70 Z1089 70),(R Z1874 u5 5),Z2768,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3914,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1152 71),(R u70 Z1946 70),Z2861⟩,⟨⟨Z421,Z3991,Z421,Z421⟩,Z1391,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3271⟩,⟨⟨(R Z627 u69 69),Z4066,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1513,Z2357,Z3441⟩,⟨⟨Z882,(R (R Z4152 u114 114) u127 127),Z882,Z882⟩,Z1695,Z2553,Z3741⟩⟩,⟨⟨⟨Z188,(R Z3937 u127 127),Z188,Z188⟩,Z1194,(R u71 Z1994 71),(R Z2907 u116 116)⟩,⟨⟨Z463,Z4012,Z463,Z463⟩,Z1412,(R u107 Z2251 107),Z3303⟩,⟨⟨(R u70 Z673 70),Z4086,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1533,Z2377,Z3563⟩,⟨Z972,(R (R Z1772 u43 43) u51 51),Z2661,Z3793⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3955,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1307,Z2034,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u107 Z516 107),Z4030,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1436,Z2267,Z3322⟩,⟨⟨(R u71 Z726 71),Z4105,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1563,(R u107 Z2421 107),Z3617⟩,⟨Z1022,Z1834,Z2754,Z3860⟩⟩,⟨⟨⟨Z315,Z3975,Z315,Z315⟩,Z1375,(R (R Z2141 u41 41) u58 58),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z577,Z4048,Z577,Z577⟩,Z1488,(R (R Z2328 u105 105) u125 125),Z3384⟩,⟨⟨Z777,(R Z4133 u114 114),Z777,Z777⟩,Z1622,Z2464,Z3663⟩,⟨(R u70 Z1097 70),(R (R (R Z1903 u69 69) u97 97) u117 117),Z2793,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3921,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1163,(R u70 Z1951 70),Z2878⟩,⟨⟨Z431,Z3997,Z431,Z431⟩,Z1395,Z2223,Z3275⟩,⟨⟨(R u6 Z638 6),(R Z4072 u117 117),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1518,Z2361,Z3500⟩,⟨⟨Z898,(R (R Z4161 u117 117) u127 127),Z898,Z898⟩,Z1704,(R (R Z2563 u49 49) u58 58),Z3759⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3943,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1204,(R u71 Z2002 71),(R Z2911 u116 116)⟩,⟨⟨Z471,Z4016,Z471,Z471⟩,Z1416,(R u107 Z2255 107),Z3307⟩,⟨⟨(R u70 Z679 70),Z4090,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1537,Z2381,Z3569⟩,⟨Z976,(R u115 (R u107 Z1789 107) 115),Z2665,Z3806⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3961,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R Z1320 u89 89) u122 122),Z2045,Z3178⟩,⟨⟨Z549,Z4034,Z549,Z549⟩,(R (R Z1454 u25 25) u61 61),Z2276,Z3335⟩,⟨⟨(R u71 Z732 71),Z4110,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1572,Z2443,Z3625⟩,⟨(R u6 Z1060 6),(R Z1848 u116 116),Z2759,Z3864⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3979,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1379,Z2161,(R u59 Z3228 59)⟩,⟨⟨Z584,Z4052,Z584,Z584⟩,Z1493,Z2332,Z3390⟩,⟨⟨Z786,Z4138,Z786,Z786⟩,Z1629,Z2469,Z3690⟩,⟨(R u70 Z1103 70),(R u6 Z1914 6),Z2806,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3906,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1124 7),(R u6 Z1925 6),Z2815⟩,⟨⟨Z368,Z3984,Z368,Z368⟩,Z1384,(R (R Z2168 u105 105) u122 122),Z3264⟩,⟨⟨(R Z602 u5 5),Z4059,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1500,Z2342,Z3425⟩,⟨⟨Z845,Z4144,Z845,Z845⟩,Z1638,Z2479,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3929 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1176,(R u7 Z1971 7),Z2884⟩,⟨⟨Z446,(R Z4005 u117 117),Z446,Z446⟩,Z1405,Z2238,Z3280⟩,⟨⟨(R u6 Z653 6),Z4077,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1525,Z2367,Z3515⟩,⟨⟨(R u115 Z942 115),(R Z4166 u127 127),(R u115 Z942 115),(R u115 Z942 115)⟩,Z1716,(R u115 (R u113 Z2633 113) 115),Z3764⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3948,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1269,Z2013,(R u59 Z3057 59)⟩,⟨⟨(R Z500 u43 43),Z4021,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1421,Z2260,(R Z3313 u127 127)⟩,⟨⟨(R u7 Z704 7),(R Z4097 u117 117),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1543,Z2392,Z3593⟩,⟨(R Z1001 u116 116),Z1818,Z2704,Z3828⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3966 u114 114),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1356,Z2060,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z556,Z4040,Z556,Z556⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2299 u41 41) u61 61),Z3372⟩,⟨⟨Z749,(R Z4116 u114 114),Z749,Z749⟩,Z1610,Z2457,Z3645⟩,⟨(R u6 Z1074 6),Z1860,Z2765,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3911,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1146 71),(R u70 Z1940 70),(R u115 Z2839 115)⟩,⟨⟨(R u65 Z399 65),Z3988,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1388,(R u107 Z2205 107),Z3268⟩,⟨⟨Z619,Z4063,Z619,Z619⟩,Z1510,Z2348,Z3436⟩,⟨⟨Z858,(R Z4149 u114 114),Z858,Z858⟩,(R u1 Z1653 1),Z2485,Z3735⟩⟩,⟨⟨⟨Z161,Z3934,Z161,Z161⟩,Z1186,(R u71 Z1988 71),Z2893⟩,⟨⟨Z457,Z4009,Z457,Z457⟩,Z1409,Z2242,Z3284⟩,⟨⟨(R u70 Z667 70),Z4082,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1530,Z2372,Z3545⟩,⟨Z962,(R (R Z1744 u97 97) u114 114),Z2658,Z3780⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3952,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1293 u25 25) u58 58),Z2025,Z3097⟩,⟨⟨(R u107 Z507 107),(R Z4027 u117 117),(R u107 Z507 107),(R u107 Z507 107)⟩,Z1427,Z2264,Z3318⟩,⟨⟨(R u71 Z720 71),(R Z4101 u127 127),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1550,(R u107 Z2413 107),Z3614⟩,⟨Z1006,Z1825,(R (R Z2725 u49 49) u61 61),Z3832⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3972,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1372 u89 89) u123 123),Z2135,Z3204⟩,⟨⟨Z574,Z4045,Z574,Z574⟩,Z1484,(R (R Z2323 u105 105) u125 125),Z3378⟩,⟨⟨Z758,Z4121,Z758,Z758⟩,Z1614,Z2461,Z3658⟩,⟨(R u70 Z1091 70),(R Z1875 u5 5),Z2770,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3915,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1153 71),(R u70 Z1947 70),Z2862⟩,⟨⟨Z424,Z3992,Z424,Z424⟩,Z1392,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3272⟩,⟨⟨(R Z628 u69 69),Z4068,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1514,Z2358,Z3446⟩,⟨⟨(R (R Z894 u81 81) u114 114),(R Z4158 u117 117),(R (R Z894 u81 81) u114 114),(R (R Z894 u81 81) u114 114)⟩,Z1696,Z2557,Z3746⟩⟩,⟨⟨⟨Z189,(R Z3938 u127 127),Z189,Z189⟩,Z1196,(R u71 Z1997 71),(R Z2908 u116 116)⟩,⟨⟨Z466,(R Z4013 u127 127),Z466,Z466⟩,Z1413,(R u107 Z2252 107),Z3304⟩,⟨⟨(R u70 Z674 70),Z4087,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1534,Z2378,Z3564⟩,⟨Z973,(R u107 Z1777 107),Z2662,Z3801⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3956,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1317 u89 89) u122 122),Z2035,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u107 Z519 107),(R Z4031 u127 127),(R u107 Z519 107),(R u107 Z519 107)⟩,(R (R Z1450 u25 25) u61 61),Z2268,Z3328⟩,⟨⟨(R u71 Z727 71),(R Z4106 u114 114),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1565,(R Z2432 u127 127),Z3618⟩,⟨(R Z1025 u5 5),Z1836,Z2755,Z3861⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3976,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1376,(R (R Z2142 u41 41) u58 58),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z578,Z4049,Z578,Z578⟩,Z1490,Z2329,Z3385⟩,⟨⟨Z778,(R Z4135 u117 117),Z778,Z778⟩,Z1624,Z2465,Z3670⟩,⟨(R u70 Z1099 70),(R (R (R Z1904 u69 69) u97 97) u117 117),Z2794,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3922,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1168,Z1952,Z2880⟩,⟨⟨Z433,Z3999,Z433,Z433⟩,Z1400,Z2234,Z3276⟩,⟨⟨(R u6 Z641 6),Z4073,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1519,Z2362,Z3509⟩,⟨⟨(R Z924 u51 51),Z4162,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1705,(R (R Z2565 u49 49) u58 58),Z3760⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3944,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1207,(R u71 Z2003 71),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z472,Z4017,Z472,Z472⟩,Z1417,(R u107 Z2256 107),Z3308⟩,⟨⟨Z686,Z4091,Z686,Z686⟩,Z1538,Z2382,Z3570⟩,⟨Z977,Z1799,Z2666,Z3817⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3962,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1321 u122 122),Z2049,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨Z550,Z4035,Z550,Z550⟩,(R (R Z1476 u89 89) u125 125),Z2278,Z3337⟩,⟨⟨Z735,Z4111,Z735,Z735⟩,(R Z1584 u127 127),Z2444,Z3632⟩,⟨(R u6 Z1063 6),(R Z1849 u116 116),Z2760,Z3866⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3980,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1380,(R (R Z2164 u105 105) u122 122),(R u59 Z3229 59)⟩,⟨⟨Z590,Z4054,Z590,Z590⟩,Z1494,Z2333,Z3412⟩,⟨⟨Z787,(R Z4139 u127 127),Z787,Z787⟩,Z1634,Z2470,Z3696⟩,⟨Z1110,(R u6 Z1918 6),Z2808,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3908,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1139 71),Z1926,Z2820⟩,⟨⟨(R u1 Z370 1),Z3985,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1385,(R Z2169 u122 122),Z3265⟩,⟨⟨Z610,Z4060,Z610,Z610⟩,Z1506,Z2343,Z3427⟩,⟨⟨Z849,Z4145,Z849,Z849⟩,Z1639,Z2482,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3930 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1178,(R u7 Z1973 7),Z2885⟩,⟨⟨Z450,(R Z4006 u117 117),Z450,Z450⟩,Z1406,Z2239,Z3281⟩,⟨⟨Z656,Z4078,Z656,Z656⟩,Z1526,Z2368,Z3517⟩,⟨⟨(R Z945 u81 81),(R Z4167 u127 127),(R Z945 u81 81),(R Z945 u81 81)⟩,Z1718,(R u115 (R u113 Z2636 113) 115),Z3775⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3949,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1286,Z2016,(R u59 Z3058 59)⟩,⟨⟨Z503,Z4023,Z503,Z503⟩,Z1422,Z2261,(R Z3314 u127 127)⟩,⟨⟨Z709,Z4098,Z709,Z709⟩,Z1544,Z2396,Z3595⟩,⟨(R Z1002 u116 116),Z1820,Z2710,Z3829⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3969 u117 117),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1365,Z2061,(R Z3184 u58 58)⟩,⟨⟨Z560,(R Z4041 u114 114),Z560,Z560⟩,Z1481,(R Z2300 u61 61),Z3373⟩,⟨⟨Z751,(R Z4118 u117 117),Z751,Z751⟩,Z1611,Z2458,Z3653⟩,⟨(R u6 Z1077 6),Z1866,Z2766,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3912,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1148 71),(R u70 Z1941 70),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨(R u65 Z405 65),Z3989,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1389,(R u107 Z2214 107),Z3269⟩,⟨⟨Z622,Z4064,Z622,Z622⟩,Z1511,Z2354,Z3437⟩,⟨⟨Z860,(R Z4150 u114 114),Z860,Z860⟩,(R (R Z1661 u41 41) u49 49),Z2486,Z3737⟩⟩,⟨⟨⟨Z164,Z3935,Z164,Z164⟩,Z1187,(R u71 Z1991 71),Z2901⟩,⟨⟨Z459,Z4010,Z459,Z459⟩,Z1410,Z2243,Z3301⟩,⟨⟨(R u70 Z668 70),(R Z4083 u114 114),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1531,Z2374,Z3546⟩,⟨Z963,Z1746,Z2659,Z3782⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3953,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1294 u25 25) u58 58),Z2028,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u107 Z510 107),Z4028,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1428,Z2265,Z3319⟩,⟨⟨(R u71 Z721 71),Z4102,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1561,(R u107 Z2415 107),Z3615⟩,⟨Z1013,Z1826,(R (R Z2726 u49 49) u61 61),Z3854⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3973,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1373 u123 123),(R (R Z2138 u41 41) u58 58),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z575,Z4046,Z575,Z575⟩,Z1485,(R (R Z2325 u105 105) u125 125),Z3380⟩,⟨⟨Z772,(R Z4122 u127 127),Z772,Z772⟩,Z1616,Z2462,Z3660⟩,⟨(R u70 Z1093 70),Z1880,Z2771,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3916,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1155 71),(R u70 Z1949 70),Z2863⟩,⟨⟨Z425,Z3993,Z425,Z425⟩,Z1393,(R (R u107 Z2221 107) u123 123),Z3273⟩,⟨⟨(R Z630 u69 69),Z4069,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1516,Z2359,Z3456⟩,⟨⟨(R (R Z895 u81 81) u114 114),(R Z4159 u117 117),(R (R Z895 u81 81) u114 114),(R (R Z895 u81 81) u114 114)⟩,Z1699,Z2560,Z3756⟩⟩,⟨⟨⟨Z190,Z3940,Z190,Z190⟩,Z1198,(R u71 Z1999 71),Z2909⟩,⟨⟨Z468,(R Z4014 u127 127),Z468,Z468⟩,Z1414,(R u107 Z2253 107),Z3305⟩,⟨⟨(R u70 Z676 70),Z4088,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1535,Z2379,Z3566⟩,⟨Z974,(R u115 Z1778 115),Z2663,Z3803⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3957,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1318 u89 89) u122 122),Z2042,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z521,Z4032,Z521,Z521⟩,(R (R Z1451 u25 25) u61 61),Z2269,Z3331⟩,⟨⟨(R u71 Z729 71),(R Z4108 u117 117),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1566,Z2435,Z3619⟩,⟨Z1032,(R Z1846 u116 116),Z2757,Z3862⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3977 u127 127),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1377,(R Z2143 u58 58),(R Z3210 u122 122)⟩,⟨⟨Z579,Z4050,Z579,Z579⟩,Z1491,Z2330,Z3386⟩,⟨⟨Z781,Z4136,Z781,Z781⟩,Z1626,Z2466,Z3677⟩,⟨(R u70 Z1100 70),Z1905,(R (R Z2802 u114 114) u117 117),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3924,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1170,Z1958,Z2881⟩,⟨⟨Z434,Z4000,Z434,Z434⟩,Z1402,Z2235,Z3277⟩,⟨⟨(R u6 Z647 6),Z4074,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1520,Z2363,Z3510⟩,⟨⟨Z929,Z4163,Z929,Z929⟩,Z1707,(R (R Z2566 u49 49) u58 58),Z3761⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3945,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1210,(R u71 Z2004 71),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z473,Z4018,Z473,Z473⟩,Z1418,(R u107 Z2257 107),Z3309⟩,⟨⟨(R u7 Z688 7),Z4093,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1539,Z2385,Z3585⟩,⟨Z985,Z1810,Z2667,Z3823⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3963,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1322,Z2051,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z551,Z4036,Z551,Z551⟩,(R (R Z1477 u89 89) u125 125),Z2285,Z3339⟩,⟨⟨Z739,(R Z4112 u127 127),Z739,Z739⟩,(R Z1585 u127 127),Z2448,Z3635⟩,⟨(R u6 Z1067 6),(R Z1850 u116 116),Z2761,Z3868⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3981,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1381,(R Z2165 u105 105),(R u59 Z3230 59)⟩,⟨⟨Z596,Z4055,Z596,Z596⟩,Z1496,Z2335,Z3417⟩,⟨⟨Z789,(R Z4140 u114 114),Z789,Z789⟩,Z1635,Z2472,Z3707⟩,⟨(R u7 Z1113 7),(R u6 Z1920 6),Z2809,Z3900⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474016 ok2474016)
