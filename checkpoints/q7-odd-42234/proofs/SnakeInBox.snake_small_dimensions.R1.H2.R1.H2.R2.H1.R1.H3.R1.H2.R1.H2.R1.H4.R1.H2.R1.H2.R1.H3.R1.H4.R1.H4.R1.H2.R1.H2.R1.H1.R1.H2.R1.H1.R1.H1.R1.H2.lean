import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2223141 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8523849825) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 14362484822) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833775) (lf 53332555767885)) (node (node (lf 1433745) (lf 3260715) (lf 1433745) (lf 1433745)) (node (lf 4094042157) (lf 102266795671606) (lf 4094042157) (lf 4094042157)) (lf 127008023060679) (lf 13134568226422340206628)) (node (node (lf 118209782210711) (lf 3539301) (lf 118209782210711) (lf 118209782210711)) (node (lf 103915996995733) (lf 15435874400) (lf 103915996995733) (lf 103915996995733)) (lf 14966972615) (lf 128108608430249)) (node (node (lf 2214846487) (lf 15435874309) (lf 2214846487) (lf 2214846487)) (lf 33539064487963) (lf 118211661586583) (lf 7584211025))) (node (node (node (lf 73733) (lf 3326211) (lf 73733) (lf 73733)) (node (lf 127005875298467) (lf 16912621692) (lf 127005875298467) (lf 127005875298467)) (lf 5033730115) (lf 1826911)) (node (node (lf 1712273) (lf 3391803) (lf 1712273) (lf 1712273)) (node (lf 4228259887) (lf 119859250413626) (lf 4228259887) (lf 4228259887)) (lf 128106595131529) (lf 1892455)) (node (node (lf 84628054252200188107194376) (lf 3539315) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 93696104730989123407855654) (lf 139653412798566) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5839151123) (lf 131407411765419)) (node (node (lf 8191210140627843104918) (lf 10201653272) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 102816351084699) (lf 48934106505241) (lf 1859795))) (node (node (node (lf 1630343) (lf 3244303) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 136349643374616) (lf 97318121824421) (lf 97318121824421)) (lf 55530505183301) (lf 140202699579599)) (node (node (lf 46730922074131) (lf 3539273) (lf 46730922074131) (lf 46730922074131)) (node (lf 11215841098488869093392) (lf 13422690376) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129207314800843) (lf 131407143297191)) (node (node (lf 1269787) (lf 3408255) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 12544200349672429731860) (lf 130307900350637)) (node (node (lf 11476983971) (lf 14630838362) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 136903762043033) (lf 136904835801273))) (node (node (node (lf 1417361) (lf 3277083) (lf 1417361) (lf 1417361)) (node (lf 10994520702001000833058) (lf 138549740404776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8412670172895966150788) (lf 6913024067)) (node (node (lf 1237015) (lf 3490135) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 125358687682646) (lf 12550856883) (lf 12550856883)) (lf 1695823) (lf 57731273269289)) (node (node (lf 1946378261) (lf 12214255621) (lf 1946378261) (lf 1946378261)) (lf 12416639129) (lf 1761367) (lf 69826438291503)) (node (node (lf 99517413499043) (lf 17046757502) (lf 99517413499043) (lf 99517413499043)) (lf 11732696719070832476190) (lf 121510733439131) (lf 139104127525053)))) (node (node (node (node (lf 9518817198302440767492) (lf 8389599345) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88858040197222780681601030) (lf 1187936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12819341489) (lf 121510733455565)) (node (node (lf 1695879) (lf 3391797) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 119858981978166) (lf 11611234469) (lf 11611234469)) (lf 7896134315035445444742) (lf 130307766132963)) (node (node (lf 7896026205551489900678) (lf 3457383) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 846777897163571348) (lf 16912449632) (lf 846777897163571348) (lf 846777897163571348)) (lf 53331750412361) (lf 136904835670185)) (node (node (lf 6375596059) (lf 917509) (lf 6375596059) (lf 6375596059)) (lf 67623924883483) (lf 972895731106496662) (lf 111225344864161882050265136))) (node (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (node (lf 8486322024707362447494) (lf 98966247473176) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 15235326147) (lf 69825498701911)) (node (node (lf 10134659219) (lf 3277117) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 15704997946) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443769480) (lf 61029808365607)) (node (node (lf 119307817394327) (lf 3449251) (lf 119307817394327) (lf 119307817394327)) (node (lf 93696104730988573316399126) (lf 17047568510) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 14295916739) (lf 1071986469458493610)) (node (node (lf 10805829789) (lf 12080701492) (lf 10805829789) (lf 10805829789)) (lf 846779546229620890) (lf 53332287332377) (lf 8523817079))) (node (node (node (lf 110512261243017) (lf 3211543) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289447) (lf 100066832859176) (lf 128104984289447) (lf 128104984289447)) (lf 117111478853827) (lf 1144036915530088606)) (node (node (lf 46732801187861) (lf 3342667) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686313) (lf 117661971955796) (lf 11879686313) (lf 11879686313)) (lf 1053962173398221003) (lf 1071984270166769830)) (node (node (lf 10404224882845128286226) (lf 1089543) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772715033) (lf 119311307530437) (lf 139104127590573)) (node (node (lf 15235113123) (lf 15301927012) (lf 15235113123) (lf 15235113123)) (lf 139100906021021) (lf 136903761928345) (lf 136904768684216))) (node (node (node (lf 1679493) (lf 3162407) (lf 1679493) (lf 1679493)) (node (lf 102815948431523) (lf 109963242962996) (lf 102815948431523) (lf 102815948431523)) (lf 56629748359235) (lf 15772459235)) (node (node (lf 47832447000599) (lf 3490139) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824083) (lf 136353804124246) (lf 12550824083) (lf 12550824083)) (lf 6375989323) (lf 66527500738633)) (node (node (lf 10805813403) (lf 13422362629) (lf 10805813403) (lf 10805813403)) (lf 136901614297241) (lf 103367511432038939215151174) (lf 140203773485263)) (node (node (lf 125906229469349) (lf 11275477032) (lf 125906229469349) (lf 125906229469349)) (lf 12819325087) (lf 999920078253867162) (lf 139104060407996)))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 1204359) (lf 1204359)) (node (lf 96218610196643) (lf 15436226662) (lf 96218610196643) (lf 96218610196643)) (lf 12819243169) (lf 139103053766813)) (node (node (lf 927837191354318982) (lf 3522869) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685025453) (lf 15704965174) (lf 12685025453) (lf 12685025453)) (lf 1646665) (lf 130307766132933)) (node (node (lf 31338296188951) (lf 3441009) (lf 31338296188951) (lf 31338296188951)) (node (lf 1499191) (lf 15301738596) (lf 1499191) (lf 1499191)) (lf 114912791199888) (lf 1117020815994978472)) (node (node (lf 12819112095) (lf 16912449541) (lf 12819112095) (lf 12819112095)) (lf 105016045559979) (lf 53332287348821) (lf 974899))) (node (node (node (lf 1105927) (lf 3227913) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 116558433779736) (lf 22542605918217) (lf 22542605918217)) (lf 14161633475) (lf 52232909938719)) (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 139650460008506) (lf 16040468655) (lf 16040468655)) (lf 1486237360156401730) (lf 108203214755541699262988326)) (node (node (lf 101715094446217) (lf 3219847) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015777091735) (lf 138555109113976) (lf 105015777091735) (lf 105015777091735)) (lf 14430134419) (lf 68727060930661)) (node (node (lf 1335331) (lf 12483354682) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 66526963769417) (lf 8523800679))) (node (node (node (lf 237585) (lf 3408153) (lf 237585) (lf 237585)) (node (lf 128104984289417) (lf 117659019165736) (lf 128104984289417) (lf 128104984289417)) (lf 125908377182403) (lf 53332555735073)) (node (node (lf 117110136283283) (lf 3424597) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 126458065109076) (lf 3959857203) (lf 3959857203)) (lf 14832738507) (lf 66527500755045)) (node (node (lf 120409073885339) (lf 1089553) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 121510599237781) (lf 1135037413930401964)) (node (node (lf 55528088969251) (lf 1917063) (lf 55528088969251) (lf 55528088969251)) (lf 16980091053) (lf 1794139) (lf 8389615707))) (node (node (node (lf 918828892453732484) (lf 3375401) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167055019) (lf 12080382004) (lf 129205167055019) (lf 129205167055019)) (lf 56630687948871) (lf 15504007363)) (node (node (lf 84023517546408279781031942) (lf 3440993) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93089501971846011145191444) (lf 125358956118106) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 100949364644900102929465414) (lf 66528037642281)) (node (node (lf 10805813397) (lf 14362001413) (lf 10805813397) (lf 10805813397)) (lf 101716973658265) (lf 103367511432038939215052822) (lf 1144045712696983758)) (node (node (lf 8412526037914533249156) (lf 12215001142) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 17114325175) (lf 1810525) (lf 140203773386943)))) (node (node (node (node (lf 1597587) (lf 3227907) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 1187952) (lf 127005338443943) (lf 127005338443943)) (lf 104466222547104) (lf 995415378645057692)) (node (node (lf 663569) (lf 3473719) (lf 663569) (lf 663569)) (node (lf 15906349229) (lf 139650191573046) (lf 15906349229) (lf 15906349229)) (lf 99135754527527676485861384) (lf 1062977070778040484)) (node (node (lf 31338296188937) (lf 3391859) (lf 31338296188937) (lf 31338296188937)) (node (lf 34638307680279) (lf 15705358438) (lf 34638307680279) (lf 34638307680279)) (lf 5704933443) (lf 130307900334251)) (node (node (lf 14966579355) (lf 139271) (lf 14966579355) (lf 14966579355)) (lf 103916399583387) (lf 53332287348809) (lf 811091))) (node (node (node (lf 581639) (lf 3260685) (lf 581639) (lf 581639)) (node (lf 89464347790445215167578120) (lf 125354526933016) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 46734143692867) (lf 140202699612375)) (node (node (lf 14161240211) (lf 3375433) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 13422559304) (lf 12819226791) (lf 12819226791)) (lf 129206375243971) (lf 131407277777095)) (node (node (lf 7969714099905612644488) (lf 3441021) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096552530070) (lf 1744981) (lf 68727060930605)) (node (node (lf 11208532131) (lf 14228185172) (lf 11208532131) (lf 11208532131)) (lf 12685107381) (lf 136903762043093) (lf 7986798647))) (node (node (node (lf 368645) (lf 3522841) (lf 368645) (lf 368645)) (node (lf 8560118005452542083208) (lf 126455112319016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377247941) (lf 1859683)) (node (node (lf 117110136348821) (lf 3359063) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 138552693194836) (lf 12282405043) (lf 12282405043)) (lf 15906513101) (lf 62129454243913)) (node (node (lf 837756402579759250) (lf 11274616837) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974313) (lf 990910679573217428) (lf 69826572574823)) (node (node (lf 55528894308389) (lf 16644104312) (lf 55528894308389) (lf 55528894308389)) (lf 9298010295745849426076) (lf 122610379350227) (lf 8255135803))) (node (node (node (lf 647199) (lf 3506473) (lf 647199) (lf 647199)) (node (lf 1053944579064430763) (lf 12080513076) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 118210990497987) (lf 8634112179769926238370)) (node (node (lf 100615985504407) (lf 3391845) (lf 100615985504407) (lf 100615985504407)) (node (lf 11363464594523139899412) (lf 136354072559706) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040730831) (lf 128108608659657)) (node (node (lf 14832345237) (lf 786437) (lf 14832345237) (lf 14832345237)) (lf 16711622825) (lf 119311441748119) (lf 1144045712428351662)) (node (node (lf 30239321546787) (lf 13422960712) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309471) (lf 51133398294605) (lf 140203706269886))))) (node (node (node (node (node (lf 286725) (lf 8523817073) (lf 286725) (lf 286725)) (node (lf 56628003266595) (lf 14630469649) (lf 56628003266595) (lf 56628003266595)) (lf 140200551833759) (lf 68725987057749)) (node (node (lf 1695889) (lf 3178801) (lf 1695889) (lf 1695889)) (node (lf 7315267629) (lf 109963377180726) (lf 7315267629) (lf 7315267629)) (lf 118211393151171) (lf 13134550210374361710628)) (node (node (lf 6715326495144419672198) (lf 3359079) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 99517816152213) (lf 1917024) (lf 99517816152213) (lf 99517816152213)) (lf 16040714439) (lf 136904835899593)) (node (node (lf 4228128799) (lf 15436128358) (lf 4228128799) (lf 4228128799)) (lf 33539064422427) (lf 122609976533143) (lf 7584210993))) (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (node (lf 127005875364007) (lf 17046683665) (lf 127005875364007) (lf 127005875364007)) (lf 13356277955) (lf 53332690034775)) (node (node (lf 1812111379) (lf 3440955) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 12483035194) (lf 7449485359) (lf 7449485359)) (lf 7969930299079227113608) (lf 57731273482279)) (node (node (lf 88520954929301) (lf 3252619) (lf 88520954929301) (lf 88520954929301)) (node (lf 93696104730989123407855638) (lf 1917040) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6107586627) (lf 129207851638955)) (node (node (lf 1318945) (lf 11274616839) (lf 1318945) (lf 1318945)) (lf 855787295844221098) (lf 66526426882073) (lf 1859763))) (node (node (node (lf 40134926082057) (lf 3260687) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 138548666662936) (lf 101716168335525) (lf 101716168335525)) (lf 55531042054213) (lf 140202699579551)) (node (node (lf 46732801122323) (lf 3195211) (lf 46732801122323) (lf 46732801122323)) (node (lf 11216124826914795126800) (lf 136352864600136) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 129207314768067) (lf 1071984270166999238)) (node (node (lf 50031738724379) (lf 3441023) (lf 50031738724379) (lf 50031738724379)) (lf 31339772813353) (lf 12544182333624451366932) (lf 139104127639757)) (node (node (lf 12013854883) (lf 786439) (lf 12013854883) (lf 12013854883)) (lf 103916399665309) (lf 136903762026697) (lf 16712007896))) (node (node (node (lf 1679505) (lf 3440925) (lf 1679505) (lf 1679505)) (node (lf 1342097980676988962) (lf 139649252048936) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 8412670172896167501956) (lf 6913024035)) (node (node (lf 30238247673875) (lf 3539287) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282388643) (lf 126458199326806) (lf 12282388643) (lf 12282388643)) (lf 5436465227) (lf 66528037642341)) (node (node (lf 4093878293) (lf 12214902838) (lf 4093878293) (lf 4093878293)) (lf 16711622839) (lf 48934106488855) (lf 140203773485287)) (node (node (lf 125905692565667) (lf 10200743953) (lf 125905692565667) (lf 125905692565667)) (lf 11732696719070564040734) (lf 122610245066955) (lf 16980476124)))) (node (node (node (node (lf 1204357) (lf 8389599329) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 15301640209) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12819341473) (lf 139103053766869)) (node (node (lf 1433759) (lf 3424565) (lf 1433759) (lf 1433759)) (node (lf 12684992683) (lf 12214599734) (lf 12684992683) (lf 12684992683)) (lf 8486430125394151096454) (lf 128108474425541)) (node (node (lf 7896026205551422750854) (lf 3506535) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 828761849185206420) (lf 17046683744) (lf 828761849185206420) (lf 828761849185206420)) (lf 62128917192783) (lf 1117020816129425576)) (node (node (lf 4228112407) (lf 1089648) (lf 4228112407) (lf 4228112407)) (lf 94905178124558541550665770) (lf 999917878962077846) (lf 1007735))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 8486322024707295297670) (lf 100065759117336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13624729795) (lf 53332690001951)) (node (node (lf 10403094675) (lf 3244351) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 12483166266) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443753096) (lf 108203214782563847118798918)) (node (node (lf 88520954912905) (lf 3473785) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107957927) (lf 16643981424) (lf 101717107957927) (lf 101717107957927)) (lf 14295916691) (lf 1062978719843958954)) (node (node (lf 10805829785) (lf 12214255623) (lf 10805829785) (lf 10805829785)) (lf 855786745484361882) (lf 66526426865737) (lf 8121147495))) (node (node (node (lf 6198790635083801870468) (lf 3227927) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 102265856147496) (lf 128105521160359) (lf 128105521160359)) (lf 125907571876035) (lf 1144036915530023070)) (node (node (lf 99516071190675) (lf 3359055) (lf 99516071190675) (lf 99516071190675)) (node (lf 797232803100295312) (lf 119860995244116) (lf 797232803100295312) (lf 797232803100295312)) (lf 7315497035) (lf 1071983720075411622)) (node (node (lf 10404368998033204142098) (lf 1106053) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136297) (lf 119311307530389) (lf 1135037413930598604)) (node (node (lf 8338730055520019054755) (lf 15435874311) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12685058221) (lf 977398781112287384) (lf 136904768684216))) (node (node (node (lf 1417373) (lf 3211559) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 116560312827956) (lf 129204227498147) (lf 129204227498147)) (lf 56630151028807) (lf 15369789635)) (node (node (lf 47832446984211) (lf 3342685) (lf 47832446984211) (lf 47832446984211)) (node (lf 6863008549520194945170) (lf 138552827412566) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7449731147) (lf 66527500738601)) (node (node (lf 10537361557) (lf 13422862408) (lf 10537361557) (lf 10537361557)) (lf 12416622761) (lf 103366625961301253300994070) (lf 140203773485231)) (node (node (lf 125906229502117) (lf 12080021521) (lf 125906229502117) (lf 125906229502117)) (lf 17114325179) (lf 999920078253801626) (lf 139104060407996)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 100616656707747) (lf 1916945) (lf 100616656707747) (lf 100616656707747)) (lf 855787295642878112) (lf 139103053717709)) (node (node (lf 139273) (lf 3359031) (lf 139273) (lf 139273)) (node (lf 15906250925) (lf 12214730806) (lf 15906250925) (lf 15906250925)) (lf 99135754527527676485877828) (lf 130307766132901)) (node (node (lf 48930482233367) (lf 3457393) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638441930775) (lf 136354743648356) (lf 34638441930775) (lf 34638441930775)) (lf 1728595) (lf 131407546245347)) (node (node (lf 14966595743) (lf 16912523388) (lf 14966595743) (lf 14966595743)) (lf 105016045559963) (lf 48934106603593) (lf 1007715))) (node (node (node (lf 73735) (lf 3178765) (lf 73735) (lf 73735)) (node (lf 57727649128487) (lf 117657945423896) (lf 57727649128487) (lf 57727649128487)) (lf 15235375299) (lf 69825364451407)) (node (node (lf 12013723795) (lf 3227975) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 116561655005256) (lf 11745452199) (lf 11745452199)) (lf 120410416455883) (lf 108203214782563847118569510)) (node (node (lf 119307280490633) (lf 3375485) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107859607) (lf 139654620758136) (lf 101717107859607) (lf 101717107859607)) (lf 14698569923) (lf 62129722662989)) (node (node (lf 2617548835) (lf 13422362631) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 53332287234073) (lf 8523800663))) (node (node (node (lf 368657) (lf 3424537) (lf 368657) (lf 368657)) (node (lf 6789194545579406164104) (lf 119858042454056) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747322053) (lf 6510321697)) (node (node (lf 99516339658901) (lf 3473749) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187619) (lf 15705210964) (lf 3557187619) (lf 3557187619)) (lf 15906480331) (lf 57731273498697)) (node (node (lf 102815008776339) (lf 1187973) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 119311307415701) (lf 9298226494919463764140)) (node (node (lf 55528894275619) (lf 917511) (lf 55528894275619) (lf 55528894275619)) (lf 16980091037) (lf 104576584825608357357961290) (lf 8389615675))) (node (node (node (lf 253969) (lf 3408169) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 125356405981236) (lf 129205167022243) (lf 129205167022243)) (lf 98531217785703672605851654) (lf 15504007331)) (node (node (lf 87421443301523) (lf 3514795) (lf 87421443301523) (lf 87421443301523)) (node (lf 11363464596172608782372) (lf 126458467762266) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027448523) (lf 62129453998121)) (node (node (lf 12684894365) (lf 14362386518) (lf 12684894365) (lf 12684894365)) (lf 136901614280873) (lf 103367511432038389123694614) (lf 1144045712696983726)) (node (node (lf 8412526040113556504708) (lf 12482723857) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17114325167) (lf 53332555817045) (lf 17114710238)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 127005875314855) (lf 16643981329) (lf 127005875314855) (lf 127005875314855)) (lf 104465954111648) (lf 1135028616763703452)) (node (node (lf 1187977) (lf 3506487) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488486564) (lf 109963645616186) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128106595147973) (lf 1044961022799544484)) (node (node (lf 84628054252200188107210772) (lf 3424627) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 30239992635415) (lf 15435956326) (lf 30239992635415) (lf 30239992635415)) (lf 5704933395) (lf 130307900137643)) (node (node (lf 12819095703) (lf 1105937) (lf 12819095703) (lf 12819095703)) (lf 105015911276715) (lf 66526963769431) (lf 811059))) (node (node (node (lf 1122439) (lf 3326221) (lf 1122439) (lf 1122439)) (node (lf 89464347826474012186542088) (lf 126454038577176) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55530236715075) (lf 122610245099679)) (node (node (lf 7748434236364146507923) (lf 3408201) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 125357748158536) (lf 16040452263) (lf 16040452263)) (lf 129207314784459) (lf 131407277777063)) (node (node (lf 7969822186296669536392) (lf 3539325) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 828762948696850582) (lf 46734814781461) (lf 68726792429645)) (node (node (lf 11476967587) (lf 14362001415) (lf 11476967587) (lf 11476967587)) (lf 12685107373) (lf 119311441764505) (lf 7986667575))) (node (node (node (lf 630789) (lf 3162395) (lf 630789) (lf 630789)) (node (lf 8560118009301034123400) (lf 15704850472) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7822338331541218279556) (lf 6913040483)) (node (node (lf 6641530511650192507012) (lf 3408215) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550840499) (lf 139652204838996) (lf 12550840499) (lf 12550840499)) (lf 14832738501) (lf 62129454243881)) (node (node (lf 981871590655615122) (lf 11275378728) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107974297) (lf 972894631594852500) (lf 62129856897103)) (node (node (lf 55528894341157) (lf 16912449543) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 122610379350219) (lf 2072701))) (node (node (node (lf 647215) (lf 3522857) (lf 647215) (lf 647215)) (node (lf 1053944579064422562) (lf 136351522422836) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007083520195) (lf 1876069)) (node (node (lf 118208171548823) (lf 3424613) (lf 118208171548823) (lf 118208171548823)) (node (lf 11363464596172608667668) (lf 138553095848026) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13893198023) (lf 128108608659625)) (node (node (lf 14832607389) (lf 1089632) (lf 14832607389) (lf 14832607389)) (lf 16711622809) (lf 122610110881991) (lf 7584211053)) (node (node (lf 56627600613411) (lf 14227767313) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866551) (lf 68725718605909) (lf 140203706269886))))) (node (node (node (node (node (lf 548869) (lf 8523817057) (lf 548869) (lf 548869)) (node (lf 56628540137507) (lf 14630920282) (lf 56628540137507) (lf 56628540137507)) (lf 9371806279240076607646) (lf 53332555767837)) (node (node (lf 1302663) (lf 3244337) (lf 1302663) (lf 1302663)) (node (lf 7315234853) (lf 116560447045686) (lf 7315234853) (lf 7315234853)) (lf 127008023044291) (lf 13134568224772871192612)) (node (node (lf 7895918115861830975622) (lf 3408231) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103915996881045) (lf 917600) (lf 103915996881045) (lf 103915996881045)) (lf 16040845519) (lf 136904835899561)) (node (node (lf 6375612447) (lf 1916933) (lf 6375612447) (lf 6375612447)) (lf 67624193450011) (lf 999917878962176198) (lf 7584194641))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 6715398561535624495238) (lf 17046839422) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13624713411) (lf 69825498701915)) (node (node (lf 1812127763) (lf 3522875) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 125356808634426) (lf 3154468903) (lf 3154468903)) (lf 8560226109437932765320) (lf 65427989127207)) (node (node (lf 101715094462613) (lf 3375481) (lf 101715094462613) (lf 101715094462613)) (node (lf 93696104703966975552176150) (lf 16644915320) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14430150867) (lf 1071986469458690250)) (node (node (lf 10625473221738958618640) (lf 11275395112) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855787295844221082) (lf 53332287332425) (lf 1728691))) (node (node (node (lf 79791760533807327459983364) (lf 3358995) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 92919941079177) (lf 139648178307096) (lf 92919941079177) (lf 92919941079177)) (lf 55531042086981) (lf 1144036915530088654)) (node (node (lf 29139004497941) (lf 3244363) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702701) (lf 138551887888456) (lf 11879702701) (lf 11879702701)) (lf 981897982156300482) (lf 1071984270166999206)) (node (node (lf 50031738740763) (lf 57349) (lf 50031738740763) (lf 50031738740763)) (lf 31339772813337) (lf 12544200349672429617172) (lf 139104127639725)) (node (node (lf 15235080355) (lf 1106016) (lf 15235080355) (lf 15235080355)) (lf 139100906021045) (lf 119311307448473) (lf 16712007864))) (node (node (node (lf 1286277) (lf 3178785) (lf 1286277) (lf 1286277)) (node (lf 102816082665643) (lf 100067638165556) (lf 102816082665643) (lf 102816082665643)) (lf 1630279) (lf 13060754226330580041762)) (node (node (lf 30238650343447) (lf 3359067) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388627) (lf 15705227350) (lf 12282388627) (lf 12282388627)) (lf 5436465223) (lf 62129454227529)) (node (node (lf 6241361941) (lf 12482723845) (lf 6241361941) (lf 6241361941)) (lf 101717107875993) (lf 52232641470487) (lf 131407411994831)) (node (node (lf 125906229436579) (lf 10201735192) (lf 125906229436579) (lf 125906229436579)) (lf 12819325111) (lf 122610245001371) (lf 16980476092)))) (node (node (node (node (lf 1335429) (lf 8389533793) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 15302008932) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 12819308721) (lf 121510733455517)) (node (node (lf 1695903) (lf 3473717) (lf 1695903) (lf 1695903)) (node (lf 15906218155) (lf 125356540198966) (lf 15906218155) (lf 15906218155)) (lf 8486466157489772093574) (lf 128108474425509)) (node (node (lf 1253401) (lf 3539303) (lf 1253401) (lf 1253401)) (node (lf 846776247694688404) (lf 126459138850916) (lf 846776247694688404) (lf 846776247694688404)) (lf 62128917192777) (lf 1049465172316979368)) (node (node (lf 10805829787) (lf 16643981317) (lf 10805829787) (lf 10805829787)) (lf 94905178124558541550665754) (lf 999917328870719638) (lf 974947))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 102264782405656) (lf 1384489) (lf 1384489)) (lf 14161600707) (lf 52232909938767)) (node (node (lf 12013707411) (lf 3277119) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 136351925076026) (lf 11879702695) (lf 11879702695)) (lf 1663051) (lf 108203214782563847118798886)) (node (node (lf 101715631349909) (lf 3506553) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107957911) (lf 16912449648) (lf 101717107957911) (lf 101717107957911)) (lf 14698602707) (lf 1071985919098699946)) (node (node (lf 10805813401) (lf 12214919222) (lf 10805813401) (lf 10805813401)) (lf 1548349) (lf 48933972287513) (lf 8121147479))) (node (node (node (lf 7379382255801213173892) (lf 3277079) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121808009) (lf 109962437656616) (lf 97318121808009) (lf 97318121808009)) (lf 117111747289283) (lf 1144036915261587614)) (node (node (lf 117108257235091) (lf 3375445) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466419) (lf 14227865684) (lf 1466419) (lf 1466419)) (lf 14027432139) (lf 1908841)) (node (node (lf 120407194837147) (lf 139269) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136281) (lf 121510330785941) (lf 1135037413930598572)) (node (node (lf 1351717) (lf 15436144742) (lf 1351717) (lf 1351717)) (lf 12685058205) (lf 1117012018962530456) (lf 136904768684216))) (node (node (node (lf 1679517) (lf 3227943) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 117659824472116) (lf 129205167038635) (lf 129205167038635)) (lf 56630687899719) (lf 15369789603)) (node (node (lf 47832447049751) (lf 3375457) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482805) (lf 139652339056726) (lf 1482805) (lf 1482805)) (lf 6375989319) (lf 57731139051561)) (node (node (lf 12684861595) (lf 14227767301) (lf 12684861595) (lf 12684861595)) (lf 12416622745) (lf 103367511432038939215151126) (lf 140203773452495)) (node (node (lf 6641602578041397330052) (lf 12080783412) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819292335) (lf 990912328639266970) (lf 2089087)))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 1597575) (lf 1597575)) (node (lf 127004935774371) (lf 1917073) (lf 127004935774371) (lf 127004935774371)) (lf 104466222612656) (lf 139103053717661)) (node (node (lf 270353) (lf 3408183) (lf 270353) (lf 270353)) (node (lf 12684992677) (lf 136351656640566) (lf 12684992677) (lf 12684992677)) (lf 99135754527523827993837576) (lf 128108474179749)) (node (node (lf 31337759301641) (lf 3482023) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772698647) (lf 138553766936676) (lf 31339772698647) (lf 31339772698647)) (lf 5839167571) (lf 131407546245323)) (node (node (lf 10671579287) (lf 17046683653) (lf 10671579287) (lf 10671579287)) (lf 103916399648939) (lf 66526426882133) (lf 1007699))) (node (node (node (lf 188423) (lf 3195149) (lf 188423) (lf 188423)) (node (lf 89462576903014139050622984) (lf 119856968712216) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8338874188302428700867) (lf 69825364451359)) (node (node (lf 14161207443) (lf 3260743) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 117661166649416) (lf 12819226795) (lf 12819226795)) (lf 129206509478091) (lf 131407277777123)) (node (node (lf 119309428007061) (lf 3391869) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015642742935) (lf 139654889193596) (lf 105015642742935) (lf 105015642742935)) (lf 14698569875) (lf 62129722662957)) (node (node (lf 6644080675) (lf 13422878792) (lf 6644080675) (lf 6644080675)) (lf 11658900734477227884572) (lf 66526963769369) (lf 8523800631))) (node (node (node (lf 630801) (lf 3473689) (lf 630801) (lf 630801)) (node (lf 8560118009301034123428) (lf 11275075624) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907840344261) (lf 6510223393)) (node (node (lf 117108525703317) (lf 3490133) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187603) (lf 14227996756) (lf 3557187603) (lf 3557187603)) (lf 14027432133) (lf 57731273498665)) (node (node (lf 120409073901723) (lf 10200743941) (lf 120409073901723) (lf 120409073901723)) (lf 66524279021593) (lf 121510330671253) (lf 1135037413527748780)) (node (node (lf 29140078370853) (lf 1106032) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 104576584825608357357961242) (lf 8523833435))) (node (node (node (lf 385041) (lf 3424553) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 126455917625396) (lf 837765199746654370) (lf 837765199746654370)) (lf 98531217821735768159698950) (lf 15772442819)) (node (node (lf 100615582834835) (lf 3342691) (lf 100615582834835) (lf 100615582834835)) (node (lf 11363464596172608782356) (lf 15705260122) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027448519) (lf 66527500509225)) (node (node (lf 14832378013) (lf 14630469637) (lf 14832378013) (lf 14832378013)) (lf 136901614280857) (lf 122610110882003) (lf 1076488969238724782)) (node (node (lf 8412526040113757855876) (lf 12483436602) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 17114325151) (lf 68725987057755) (lf 17114710206)))) (node (node (node (node (lf 873787397950718084) (lf 3260675) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059360931) (lf 16644186232) (lf 100617059360931) (lf 100617059360931)) (lf 103366442483872) (lf 1135028616763637916)) (node (node (lf 1319057) (lf 3522871) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 116560715481146) (lf 1433647) (lf 1433647)) (lf 128107668906183) (lf 1062975421309026468)) (node (node (lf 84628054252196339615170568) (lf 3473779) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638307581975) (lf 136354877866086) (lf 34638307581975) (lf 34638307581975)) (lf 6107619411) (lf 131407411962059)) (node (node (lf 14966579351) (lf 1187975) (lf 14966579351) (lf 14966579351)) (lf 105015911276699) (lf 53332287348761) (lf 679987))) (node (node (node (lf 1237127) (lf 3162383) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582280) (lf 15704719384) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55531042021443) (lf 140202699612367)) (node (node (lf 1220629) (lf 3457353) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 126457259802696) (lf 16040583343) (lf 16040583343)) (lf 120410416439491) (lf 128108608413863)) (node (node (lf 7969822190145161576584) (lf 3359103) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552431766) (lf 51132995510293) (lf 139104127639781)) (node (node (lf 12013838499) (lf 14362402902) (lf 12013838499) (lf 12013838499)) (lf 12685107357) (lf 136903762043081) (lf 2039929))) (node (node (node (lf 9887797121271134814212) (lf 3195163) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034107016) (lf 11275206696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8412634141899923931268) (lf 6778806339)) (node (node (lf 7822122132367603810436) (lf 3424599) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170915) (lf 119861129461846) (lf 12148170915) (lf 12148170915)) (lf 15906480325) (lf 66527500755017)) (node (node (lf 981886983952621714) (lf 12080021509) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614297269) (lf 990909030104334484) (lf 62129856897071)) (node (node (lf 99517145063587) (lf 16912539772) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705591) (lf 122610379350171) (lf 8389500989))) (node (node (node (lf 9961593105864873607174) (lf 3162411) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417261) (lf 138550545711156) (lf 1417261) (lf 1417261)) (lf 118211393167559) (lf 59930162274341)) (node (node (lf 118209782161559) (lf 3457381) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973740197) (lf 139652607492186) (lf 101716973740197) (lf 101716973740197)) (lf 14966972619) (lf 136904835915977)) (node (node (lf 8117414157133615939732) (lf 15301640197) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614182553) (lf 122610110881943) (lf 62129856946225)) (node (node (lf 30239724216359) (lf 14228267092) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866543) (lf 51133398294557) (lf 8523849849))))) (node (node (node (node (node (lf 548883) (lf 8523751521) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 786449) (lf 56628540203047) (lf 56628540203047)) (lf 12819341497) (lf 105181121531399715726917660)) (node (node (lf 1433735) (lf 3375413) (lf 1433735) (lf 1433735)) (node (lf 11879686315) (lf 117659958689846) (lf 11879686315) (lf 11879686315)) (lf 127008023109831) (lf 13134568226422339960868)) (node (node (lf 7896026202252887867526) (lf 3424615) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 846777897163571364) (lf 16643981408) (lf 846777897163571364) (lf 846777897163571364)) (lf 8781650092566125297862) (lf 128108474212521)) (node (node (lf 2080595991) (lf 1917061) (lf 2080595991) (lf 2080595991)) (lf 32439015923739) (lf 999917878962176150) (lf 62129722499121))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 8486285992611741450374) (lf 92369177608216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14161584323) (lf 53332690001999)) (node (node (lf 82814444134824463330082835) (lf 3178813) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243495) (lf 126456320278586) (lf 4228243495) (lf 4228243495)) (lf 8560262138234951729288) (lf 57731273252903)) (node (node (lf 119307280507029) (lf 3408249) (lf 119307280507029) (lf 119307280507029)) (node (lf 93696104730989123407757334) (lf 16913350780) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14698586323) (lf 1071986469458690218)) (node (node (lf 10625756950164884652048) (lf 12080021511) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 855787295844155546) (lf 66526963769429) (lf 15168323762))) (node (node (node (lf 79791760605864921497911300) (lf 3162391) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402149) (lf 98967321215016) (lf 128104447402149) (lf 128104447402149)) (lf 112713432342723) (lf 1004422578034032798)) (node (node (lf 46732801155093) (lf 3260747) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702697) (lf 139651399532616) (lf 11879702697) (lf 11879702697)) (lf 1053955576194228418) (lf 1044962122311188646)) (node (node (lf 50031738707987) (lf 1105925) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136309) (lf 121510599237843) (lf 139104127590605)) (node (node (lf 12013887651) (lf 15301640199) (lf 12013887651) (lf 12013887651)) (lf 139100906021037) (lf 136903762026649) (lf 16711876792))) (node (node (node (lf 1417349) (lf 3277089) (lf 1417349) (lf 1417349)) (node (lf 129204361732267) (lf 102266661453876) (lf 129204361732267) (lf 129204361732267)) (lf 47833655337027) (lf 15504023779)) (node (node (lf 47830836387863) (lf 3391835) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550824099) (lf 14362214486) (lf 12550824099) (lf 12550824099)) (lf 5302214727) (lf 62129454227497)) (node (node (lf 85837127663781805736280084) (lf 12483338298) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614297257) (lf 47834326425623) (lf 131407411994799)) (node (node (lf 99517413531813) (lf 11274616849) (lf 99517413531813) (lf 99517413531813)) (lf 12819325103) (lf 999920078253867210) (lf 16980345020)))) (node (node (node (node (lf 1597573) (lf 8121098337) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 15435874321) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12819308705) (lf 139103053766861)) (node (node (lf 1695919) (lf 3506485) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 126456051843126) (lf 11879686309) (lf 11879686309)) (lf 8486466157489704943750) (lf 130307497681093)) (node (node (lf 13745439023113) (lf 3285391) (lf 13745439023113) (lf 13745439023113)) (node (lf 846777897163456660) (lf 15705342052) (lf 846777897163456660) (lf 846777897163456660)) (lf 114912858317001) (lf 1117020816129196200)) (node (node (lf 10805829783) (lf 16644087928) (lf 10805829783) (lf 10805829783)) (lf 94905178115550791936065562) (lf 1777753) (lf 974931))) (node (node (node (lf 1613957) (lf 3178761) (lf 1613957) (lf 1613957)) (node (lf 26940786663461) (lf 109961363914776) (lf 26940786663461) (lf 26940786663461)) (lf 15235342531) (lf 69825364451415)) (node (node (lf 14161191059) (lf 3350935) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 138550948364346) (lf 12819243183) (lf 12819243183)) (lf 1486230763086635074) (lf 108202919607636519910162470)) (node (node (lf 119307817394325) (lf 3187075) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015777091751) (lf 17046683760) (lf 105015777091751) (lf 105015777091751)) (lf 14430134467) (lf 1941613)) (node (node (lf 725166411895472272) (lf 12482723847) (lf 725166411895472272) (lf 725166411895472272)) (lf 33539064504365) (lf 66526426865689) (lf 8121147447))) (node (node (node (lf 7379454313395251101828) (lf 3375385) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289445) (lf 116559507521576) (lf 128104984289445) (lf 128104984289445)) (lf 125907840311491) (lf 6510338081)) (node (node (lf 99516339626131) (lf 3391829) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 125358553464916) (lf 3691421747) (lf 3691421747)) (lf 13758980293) (lf 62129454243941)) (node (node (lf 102814874558611) (lf 1187845) (lf 102814874558611) (lf 102814874558611)) (lf 31339638497305) (lf 121510599237829) (lf 1067481769849749676)) (node (node (lf 29139809902627) (lf 1916935) (lf 29139809902627) (lf 29139809902627)) (lf 16980091061) (lf 1117012018962432152) (lf 8523849851))) (node (node (node (lf 1679533) (lf 3260711) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 119858847760436) (lf 102816082649251) (lf 102816082649251)) (lf 56630687883331) (lf 15772475619)) (node (node (lf 84022336846697872777953286) (lf 3408225) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538661834789) (lf 14630518874) (lf 33538661834789) (lf 33538661834789)) (lf 7449731143) (lf 66528037642313)) (node (node (lf 14832345243) (lf 14228168788) (lf 14832345243) (lf 14832345243)) (lf 16711622837) (lf 103367511405016791359471638) (lf 140203773452463)) (node (node (lf 8412490009117514285188) (lf 12214255633) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12819292319) (lf 999919527894007962) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 917521) (lf 100617059377319) (lf 100617059377319)) (lf 104466222612640) (lf 1135028616763703500)) (node (node (lf 401425) (lf 3424567) (lf 401425) (lf 401425)) (node (lf 15906218149) (lf 138550679928886) (lf 15906218149) (lf 15906218149)) (lf 99135754527527676485877768) (lf 1062977070778040516)) (node (node (lf 48932092846103) (lf 3359091) (lf 48932092846103) (lf 48932092846103)) (node (lf 65424767508503) (lf 139653278580836) (lf 65424767508503) (lf 65424767508503)) (lf 6107603027) (lf 131407546245291)) (node (node (lf 12819095707) (lf 17046741118) (lf 12819095707) (lf 12819095707)) (lf 103916399648923) (lf 48934106603545) (lf 1007667))) (node (node (node (lf 319495) (lf 3244301) (lf 319495) (lf 319495)) (node (lf 89464347826477860678582308) (lf 10201333784) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1613893) (lf 122610245099727)) (node (node (lf 12013756563) (lf 3342663) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 119860189937736) (lf 16040452267) (lf 16040452267)) (lf 120410282221763) (lf 128108608643239)) (node (node (lf 6789122479188201341064) (lf 3416479) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552530086) (lf 8043744303020015894674) (lf 68727060930637)) (node (node (lf 3422871587) (lf 14227767303) (lf 3422871587) (lf 3422871587)) (lf 11658900734476825231388) (lf 119311441764553) (lf 7986798679))) (node (node (node (lf 237573) (lf 3490073) (lf 237573) (lf 237573)) (node (lf 8560081976655523119240) (lf 125355600674856) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377215173) (lf 106389051217826615441096736)) (node (node (lf 117110136316053) (lf 3539285) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959873587) (lf 136353669906516) (lf 3959873587) (lf 3959873587)) (lf 14832771277) (lf 66528037642343)) (node (node (lf 120409073868947) (lf 10201636888) (lf 120409073868947) (lf 120409073868947)) (lf 12416639157) (lf 990910679573217476) (lf 1957999)) (node (node (lf 55528357437477) (lf 16643981319) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971869) (lf 104576584816600607743361050) (lf 8523833403))) (node (node (node (lf 647185) (lf 3457321) (lf 647185) (lf 647185)) (node (lf 1053937981860438178) (lf 15704948788) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 113812943986883) (lf 15772442787)) (node (node (lf 118207768879251) (lf 3375461) (lf 118207768879251) (lf 118207768879251)) (node (lf 11363446580124630417428) (lf 14630649946) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14966989007) (lf 136904835916005)) (node (node (lf 12684861589) (lf 14630821978) (lf 12684861589) (lf 12684861589)) (lf 12416524441) (lf 119311441748167) (lf 1144045712696787118)) (node (node (lf 1368103) (lf 13422362641) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 53332555816989) (lf 17114579134)))) (node (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 127005338427555) (lf 16912449553) (lf 127005338427555) (lf 127005338427555)) (lf 1597507) (lf 1135028616360984732)) (node (node (lf 1450129) (lf 3359035) (lf 1450129) (lf 1450129)) (node (lf 3288719399) (lf 117660227125306) (lf 3288719399) (lf 3288719399)) (lf 128107668906181) (lf 1062977070777794724)) (node (node (lf 84628054252200188107210760) (lf 3506547) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 65424633159703) (lf 138553901154406) (lf 65424633159703) (lf 65424633159703)) (lf 5839151171) (lf 131407411962027)) (node (node (lf 14966841503) (lf 10200743943) (lf 14966841503) (lf 14966841503)) (lf 105015911211163) (lf 66526426882121) (lf 13651140118577370775602))) (node (node (node (lf 1368199) (lf 3211535) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678565896) (lf 10201464856) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 46734412161093) (lf 140202699612319)) (node (node (lf 29138736029715) (lf 3490121) (lf 29138736029715) (lf 29138736029715)) (node (lf 1450033) (lf 15705112648) (lf 1450033) (lf 1450033)) (lf 129206509461699) (lf 127008828350631)) (node (node (lf 7969822190145161560200) (lf 3383707) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855784546461073558) (lf 12544200349672429731908) (lf 130307900350669)) (node (node (lf 15235063971) (lf 14630469639) (lf 15235063971) (lf 15235063971)) (lf 16980091067) (lf 119311441666201) (lf 13872496543862660726840))) (node (node (node (lf 1286289) (lf 3244315) (lf 1286289) (lf 1286289)) (node (lf 1400875) (lf 136350717116456) (lf 1400875) (lf 1400875)) (lf 8412670170696942895236) (lf 6778806307)) (node (node (lf 7822230220957683957892) (lf 3473751) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 14362083414) (lf 12148170899) (lf 12148170899)) (lf 15906611405) (lf 66527500754985)) (node (node (lf 1286173) (lf 12080685108) (lf 1286173) (lf 1286173)) (lf 12416639145) (lf 990910679573102740) (lf 69826438291535)) (node (node (lf 125905424130211) (lf 17046683655) (lf 125905424130211) (lf 125905424130211)) (lf 69823216672815) (lf 121510733439179) (lf 14020088513050138345532))) (node (node (node (lf 1302673) (lf 3195179) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 139650057355316) (lf 3288703013) (lf 3288703013)) (lf 127007486189767) (lf 13134568226422340206660)) (node (node (lf 118209782145171) (lf 3506533) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996995749) (lf 15301640288) (lf 103915996995749) (lf 103915996995749)) (lf 16040714443) (lf 136904835915945)) (node (node (lf 1302559) (lf 15301910628) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 119311441649815) (lf 62129856913457)) (node (node (lf 56628003282983) (lf 14362001425) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 68725718605901) (lf 8523849841))))))
set_option maxRecDepth 524288 in
private def p2223141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa9402c8003000225142b080f1109221fe40b887f04c52ede0c382a5046607dc089811101c203a41008bb7178226325e3c07d177e20f25e2c5170a852f0e29285b70b112f0615280590006098c43e8bbf90262eca5dec97d0cce1be43634b81804a008c17887bf170222225dbc97113020afc1308383070e068c02c8057129a009c0128023004200144a28bb112d22ef403e883d1082204c40d8865110622cc23a84951176208c44482f112ba069c161836f176d2ef615f81a300b2015c4a680250046000c27288bb10462224178895d04c621f41b7881310ca220c0d38bb705851396013802109c92eee1e7841c91030a9402c800310c2207c440826297730b641ae833a976f203420e83cf13212ed61e787e49767220c432805900ae25340d3880f0585139624a84e509312ec624086fd0b7a1b1c3d08588968b120437e85bd1689098602c8057000600040a4826110c2243c4404baf85a20ecc1794bad859e0d0c10082f70d622eae4438ba9927e240a5d3c4db00e12e9622186829747196c3404b9589a22e525d0c5250b72161a5cfc69b0d32137422d4b998a062e625cec2730e592e6e10a86ff0d8d2e6615e8090972f130c139801c87330e645814b9589a61f8a5c9c265074d2e4633687a6970723e45c0c937124d2d9e07680eb04092d8651b80c714e1226644c871b922a24221cccb6716122d841cc871b04da28244bd8b81079201c426887e297032d841cc871b17062d9e1cc8b6104e209cc1368a09138a25ec3e787d116162bbc26184c109762d9c00e809100e22e040ab82e907fe05ec1d24b8187322d841388273141227144bd87cf0fa22c2c57784c316fe00745b4c1570bd10e665b08273138a25ec1cc8b690f4a2d9c57787d516162e041f583a4971f209c47e4b8d81d20c8a5c5c20106412e262368a370b922ae25c3c56d0a822dee5bd88d8970325ec4e28b6104e62da45b38aef17021f54585839f0fe92e064bd89c516c209cc5b48b6715de1f44584839917092da65b0827104da28244e2897b16d22e0458587cf0faa2c24577815502ae05440488b5d16aa01c4392860f0a0a179a5c0cb6916c209c41368a09138a25ec5c08b090fa22bbc0aa815702a22dfc5b28b5d00e2179c26f872497030e643f38b69141225ec0b78b5507321f925b4cb8116d217bc57787d50fe62c2a5c1c7e516112e065b0839916d217bc57787d1170a2c225b4c39916c209c4139826d16d22bbc3ea87d116162c245c18b81170b1c5c3f24b838e321f925c0c7f516e30e6c3d34b69941227144bd85ed16fe2c2c3e78b0916d21844038439996c209c41398a09138a25ec1cc8b7116160efc58487d115de2d9c2f78b7f8c7e18f40484b7d8cde1e9a5bdc82d11992de634e86970e0a07b25bac6cd0f852d6600481db16b12dc65b0839904e609b450489c512f61f3c3ea8b0915de0f240388b698c1e17b45b3c5350a6600725b0ca0912f62d845b387a10f460ea45b48b7116161f3c3ea8b0915de0f241e385ed16e7183c0384b7196d22d845b387a307520eac3d08a09138a25ec1ff83fd16ca02443948b7716121f44577863d0bdd2da65b08b670f460ea41d58a09138a25ec5b48b0b07fe0ff404884b509822dca5b3cb61141227144bd8b6716162de45b2872d16ea0ea41d382e705d22dc400e4b75938a28245b38b0b16f22d94396872716c225ec5bb8b7516121f4457784c101220ff45b583aa96f32d9c5858b61141227144bd83ff074e0eac3d282e705d200745ba872b16ee2c243e88aef0c7e17ba5bbc3c916a92dd6504897b098612e45b9caef0fa22c241e483c700e12d9e5b08a09138a25ec3e787d516122bbc5b384c316d20ea45b5c2e705d200725b4c7cf16120f245b54b678e562d541e4861107521e942f64b61941227144bd8b6702da2d840aa815716ba2db45b28b0b0f9e2dac5848b5516d12db6393872d0532134c0384b6196ce05b4504897b15de2db43e88b6096cf28244bd8b6702ae053c57787d116122dbe5aa87e496cf25ec4e28b5d16de0b9c1ce801d16ce2bbc5b987d503321fdc5854b67941227144bd815502a22d7c2618b550e5a2c243e78b6696df25ec4e28b5d14120e8c0cb8b6f0e4e1cb42698b71003a2dcc0a884c100e2024414b82b903952dce577815b0fa205bc3f38b0896e328244e284c3097e2bbc04887d507fa2c2a5b7c197141227144bd82bd01221da427f8b0b16d21f3c3ea8b0915de05445aa4b6d95de1f445848b69141225ec0b683c700e2134457787d10fc62c225b5ca0912f61f3c3ea8b0915de0f1c25d807096d328244e2897b0e561ca433a8677003a055c0a98aef0faa2d9e5858b658ed61da40484b63907e20d602e881710692d865aa8b08902320440044b5f8cea130c3954b5d8cea19dc00e4b5b80122d6602e8811125e20ca5abc93f11252d563a2874300e12d4e260863d0bcd2d4616d83b907492cf63d18b3c969f12042c24b4d88862ae2102c205040e2d2e004807d102a24c441f4b49907e01f25a3c429084a1c925a2c4a9094e13542884b438a5e14c400e4b41842a1b1a59fc0fd0b112cf610d86c6967711442ad450b81ae156a278c4710c4e142c2784b3996722c4c58e86cf16552ce659c8b0d0dae2c4259cc6d10dc62c6a59bcb3716722b242cd8acc9673169c2ca8ade966f2b5c5748591160d) (ReplayFast.packedGroup 6 0x7a4086894f128e007c1b5825904aa013416385b71786115c23e8bd10122161c2ab869f079e0f3431d84df0c39083e086820e84c324fc49e420f92e225640fb8057129a00940118001128a083c4b2814910ba205c41f83b704c226043df820717a6249c495807d12fa208c4138889117a0bdc272895d12d20dac1dc8bd0876f07dc4a689450aca2f2c03e82071301083e4b8895903ee253c4a380250046007c10783b704c226043df8925124e20b4411889f11120e2c17b83ad12ba0dac5e9897d03d22f44026825897a7196c5c14bd1928e007c0f483070f460b7c16e869b08960072130c027004209844b487bf1256209c45e849508ca1b1c32c8667170625f21dbc95903ee016402b894d004a008c4a2856517962604103807d107a204c43288a7034e1efc4928927105a208c44f888907160bdc40583b69797009c010826112d226243df892b104e22f41c1c4990a1a25e2107c383041d2e0e01380250d062e0c3df4bc7925224425c0c6390b19083e5c0895d054a015c4a68bc7041e204c43281a70f7e249c41188f9130a2f2c4058990979700941e787e50e5e1cf45d1897c978f015c4a68003128a082c4348bc1902621940d38bbf901e26222b2c5651302009c01287bf124e24ac411882711f222f427289690e0e25f443ec65b0d05083e02c8003041d1596130856512d1098e45e89151255083e43e826280f701ec366820f01d2258446588b51319232e3788988918f251c00f82e505c60072178c92310d9083e03d86cd03ee25c4107898d05e2258445ac3630f8922ce3708bdf12d10bc60fb820f131a03841008bd1130108ce5de87c4841f1b7c5e0898080f708cc0fb81130222061c0708025004201ec074896105e22634107823f10e6208c44488b312ca0b841b1833a91672ee4455cbe712b90f8e16882f6841f25840fb8057129a00044a2829f041e0f8c03e883f102e2174278c1490fb2052a107c1f712c22f7414f8bb912ba015c0128023000600044a284f10f221edc17b820f110e21ac4168817113e21740a48475071513c60fb896117ba0a7c5dc895d00ae2534000894507c601f441f881710ba0524168847517a60e2c258c82d113d0f8e270894f128e0d8c19e83ef07da0242178c07b0226044401280210f5a2f2c14f807b01d2044c0888187129a25145e3818705e21eb41f1882d124a1efa1f1c29f030e016c02c8057129a001400088cb11b22f540a5885b10c2204c40f88651106231c0d382c30eb612c427842f1853e000c4a2820f177e21a203dc23303ee044c088818701c2015c0128021000600044a282f112c203c442388491096213440988171036207c42e88ab10de22d40a4814b0fb201ec4c68bb912ba0b445f38887111220b4411889f10e608fc14f84751166083c1c587b107c52f9e1688be5804a008c17b4be386c61f1a459c1f717722574168847517a620b44598bdd87b60d8c19e4475857e068c23a48b3857e068c44f838b08eb0eb41b1841c80f725c40138025004600840028003128a22cc3c787ab1302083c03d829f08ea08fc4398879104620a446788bf0a8612545d9c96d12d212045e148b3804a008445981ff17662f2e11f8389871221da5dbc457095522ce4b881f7004e00940108005000625144c0820f04c201ec14f896908ea08fc440c4950d471a9443c42f192e208cc0fb81130222061c070894d004e0084002894506360c7c18e820103fa26045db86a3131a2ec44b482f10f261e54459882311762202459c027004a008c44488cf11f20bdc2a1868312ba25b44be85b90dee0dbc3e442f1857e068c02b894d004e00940118021000a00044a282f100fa20fc420881710362174459814908ea125445c88bb105a208c44f888917960e2a178c2bf0346009401184e5117222ec4168823113e22245ee838b05e225944ae83b906de10725eec2bf034600940118bcb875a10745dec36f05ee257243fc6f70f851a8e07081870222044c0fb81fd063e08045db898112e209844b486a3129a25145e346a5905222fa351c31f022604442b2c4e5117a0e26413892b0f7d0e1e39e87e484c3009c012802310fe12044938bc3104625b446788f90a861e643418bbc846707dc0898111030e03840128023054a09841c38383071208cc5e5820112c22f7436686a30dc21b7c35386a512d226345dc895d05e2221c41688d9122e2f7c4b88be30aca1e7a5f1c5690a2a25b45f0c5c30f852f7e2de87c297bb25840c3826107060e1c089811101c200940118021047e21cc43b8823104e222449582f112ba2ee44c68bdb8f561efa5ecc3f113292f2e1198187054a01640018945179626040fb811302220384074831f12e22edc5e0898d17a32ec44b486f313112f361b787c48c9f193c4bc4bc18d9a1bac37a897d12d2199c24086c6976f25c44c0894d004e00940108005128a08fc43b8879104e20a449588bf10fe25a4440c4e5092a01f423a8841124622ca43fcbb117a108ce0c382a504c20e0c1c381f702260444070805900ae25340018001128a08cc440814b176e25845e08971179a1edc5e9882d11b22f5403e887f107d2f5e4b4846d09292f563db851d0c5a11c42b44bd3804a008c443892505e225745dc8bd18f7e26325e7c35717752f361528059000625145e5c20f10fe21aa5e4c56908ca1b1c32c879e9783)) (q (ReplayFast.packedGroup 6 0x22244478823105221cc46a823b178a1b344b685b90f911d861b38bfa8ebf1a843d889951782300a152c05900ae2534012802300421d7c4ac87611302069c15289950c4a2d0c4ae82d105ee221c444882d104624f443987ef046a08ec3bf82a305852d0e1528995129e251c4a680250042007c4a28bb910da088c11083ef16860244270848700fa16242dc896d178a2334467882d104624f443987ef054608d2152c36307e20ce419e87a504460a923b0c959021a01644a68025004600843508c03132a25e43128c0b12ba0b4417b8887111220b4411893d10e61fbc11a87590ec20b0a605c363128e007c16c8bb910da0ae4113801703720c1c18583cd01ba30262dc87c6980b0d743e34c038346251c1b183f106720cf420d82e3055a089a3afc3670ebe26045fdc21b0dfe0cec463848516791d7e02b894d004a008c4a28bc1132a069c3128c0312ba0b4417b8887105a24f43f7875f17f5300e4a78947129a007c4a28bb910da085c10983ef16860244270807d0ec21fbc49e882d119a2f144b68ba10b7214042c44bc5804e008c5e24bc186ce068c1f8833d083609243e24389804e0094011802107121e343c787910f7226045e0895917da257417b8889111e208c414887311aa08ec2a18bfd8d9a25b45e4c5b90f852f06013802500461bfc437895d05ee223c41488d50a8625b42dc83790f910e26465895d071225645e0898117920c843cd879d17db0dbc5f686cd0f892fb601380250046008411d88731046233c47c85430d0625b44be85b90dee1f225e4c0250042224c416887117912f660128021179308ec3668bcc978322cc01380250046008411d887110e620b441188931206233c190879b0f3a1ac42a1846512da16e4292858891671b344594389919625741c4898117671bfc43748cb804a008c16782f7064222465ab888690df0dcc3e2438992f20de41c482cd0f360b3c16b895d12ca0ee460183070f8a07a4384897d12d22fcc4c4438992f2009c01183210712224c2dc882d12da2334329854490d70fac5a8484d904624121c4c02500460c84449882d110e0bdc4ae84e518061c24382896912fa196c5f6407b92e2000c0898111030e038402b8001128a01ec4b080f1108e2124409881710ca21740a4838913020094011884d12b221ac3c787a9132a0fc4436895d10de1e4417b486f804e009401180211112223c411882910e6235411d85430dea2eca436c2d906ae0ce2426c21b00ae25340d3835f100a1bbe5ec833c87131eac377838912b11bbe02b894d109a0b34168895d06b20ce40d383f10ddd213602b894d034e0d7c402899507e20ce416c895d109a2ff21c4c6df071101ee03d89590f5e21ae46583888ddf20144ca4389804a00841c4823a80f7015c4a6800100f60b5c0a48bc110b5083e1e287e480f71ebc1908893105a2494107807b1302007c4a3821516860864152864f932a0c7e4018988854b253c4a382a50c82190c04842a5929e251c2c684870d8202441fa87f8841f1efc03d89810dde25f4371898880f721343df4003822604440c380e100f6083c07482a500061e5c3ca878b0d9a25844ac81f7004a008c18f895d05ee221c41688d90c9e15a423286a710de2602434c35f0679000e07081870222044c03d820f01d20a94366896112b2000c4c6820d86ce1f12001c0e100f6083c074896112b2000c16681f71809000e07081870222044c03d820f01d20a943d686cd12c225640fb818701c2015c4a680250046000c0008945063e257417b8887105a236448b884d041a2604434886b1026205c432885d029614745e48623034d0a964b0856112b207dc0d18141021a253c4a38025004622444c6836717720cec19e895d059a1e9417088c707b6259443682fb1112208c45d8c0913020a943eb87d9132a26144ba840116fe130c2f74c09918e009c01086ff167a119423d8c07892a25a2436c94f003e0eb41d989910f8e1f143f287e7083a1c2426f82c900e218542e542a580ae25340128023000600044a282fb110e20b444f88d907160a94104886b10da205c40d885d1082052c5ea807c912325844ac81f70f5a22441668c0586be0cea5fdc76100f922460128023063e2fec4ae46e990562242107c20f12e201ec4ac86e9131a300e3668b828dd31b340fb884d13021bbc4be86e912d21204437c6c70cde2612377c6cd0cce1b1c24089690dde2622426c6d71311207e1e88070841f01ec4ac81f7022604440c380e100ae25340018001128a083c4b080f1108e21244268813102e207c432885d10de0524106831f12ba0b445fe898d06ce0cf40d38c0187e226545ffc80713112ff601280230f562fee3df892717f324dc44482f6863f0b641ac833a841f01ec4ac81130222061c070831b063e0c74107898d17061c2438286ff12d225f44c489810cb62fcc4bc4bf78a862fd641488d497e7009c01280210a1a2fc624c88bb10462fbe47c868297db009c01280210d0623dc47c882d1046245c45d879f092a144c5f5c4650b112fa62a18bdd91fa24544694bd385ee2f4646a8bcb91e6223a5c1c3790f891a7e45d8565926e233a272c3730f910ede5c7888c841f25c44ac81f7004e00940118021041e1e4c3ca87bf1706249c495897d1046209c44488cf117a0bdc2a1895d12da0edc383838392d20e0c4c443b78a4a) (q (ReplayFast.packedGroup 6 0x9c012802117720d740fb87c50d9a232c11d88c712d10c4e17083fb074901ee02d895c80af03a44b0858f0b462f8c4c640058006061c070805700022514189831101e2212440b885d0292001403d8bf90c9f0d4c3274bf9804600840908851104622245f3864f92ba138e43683f10c9d0f8e32083838eda1fca18cc4810d8501ee03d800482970f8c4ae405b804a008c010812105f60c6c4284005931a015c0c38001128a0c4c18880f11092205c42e814b0292230c4b8800301c2009c012802306320e0c1a087c70b7225e44b685f30a2e151446688cf11aa20b4411882911ca23bc4478005132a0fc41ef8339067a2574166834f05f21f144ac83ad04921052002c05b000a18942e9865709c612ba42dc2b901210e0e01380230042048442888231112233c5f3895d180a16e44bc896d0be6151218cc98d062b0c4c2c78be2862725c40018961062a0c4c18e83190ec2009c011802110b6048442888551046209c4448877117a08cc36688cb0705216e01280230b1e2eb44ae84e517f221ca02cc05900ae00040a4885b1026229e45383b489cb163c2728c018f86232e01280210d9a1c244654bad86de1f1a18fc02500462f0c3e187c708ca120436687090e060dbc4c0895912fa257432d8bac863724dc4444315800603840118021062e0c7c18a831b1762048442888551046209c44488bd0ec208d44b4823317fe25e2119c025004608ca5ffc02700421b345f8c4990a1a26225eccbff12f12ef60128023177a1f1a11ac5bd04692ec603d8bb1131924f6013802500462e8431087c70f860dbc1bc86cd12ba25644c4820113021bdc4be82f7110e22344168827127a23f43f7877b0d0d0c5e0708027004a008c010878f0f221ee418b87af130226345ec812110a2208c44488cf05ee150c4ae896d17db0dbc6044bd997da163c292858912f212045ec431f8006050401380250042300418f834106920d344ac898d0f8a1dfc36687090e0a26044b4897d131225e4286865b17e1300e45d88f9926e23e218fc02700460084090884f10a220b44118893119e0c843ce82cf05ae150c4ae896512da300c4c6831f10d62652601c5b917f530062c7811717f62ff603d898c97f7009401087c70f860dbc1bc86cd12ba2564167823b06422fce5ab887090af23cc42b4bed92da16a44bc4bb18b1e2ec211ac2350f852f662d9896897631f0c11a84e592d216cc4bc423583ee2ec44c0870904022562088c70909c901ee2da897880070384088800300f603a411a4b7f96fe0fc41f28bc1932a2efe3eb896496ff253c4a38bbf13221f443e987cf12ea25944ca82e107561fdc19f82b316fd2efe4a78947172e25943eb87d9132a26144ba87f50fee1dac5bf4b9785c20efc1d244f180ae0004278423592c2068c4bc8c0104692d960138025004220fc3e287c712da1b342e1823b12d2256424a846d0efe26025a2c7310d9e2e8a3afc3630f8a253c1e782d917720c1c20e8247051e0b2a11ac961004a008c010875f131a0d8c1ef8339067a257416682f71112208c439841b0f8a0afc124823496871ff44ca494d879e0d5c20b4235846a256249ac2e10671232e11d8958907f009c011883e918f12544ac846d04362602459c45900e120fe28a854287bf0b641ae83388713223411d8385904e21da161c79f110e24fc48b407b8346061c0a080e1129e251c02b894d003e00044a2897100f60e241ed838512ca052442e8817107e212407882c3132a1f3c3ea83df132225d44c2807d077e14b427083a5074e0ba41388b97012218ec2f7438980f625c4001811103460504070894f128e0e2440d89950fae1f544b28975130a0fa41f3852d0122220e31b884b898217ba40dc94f128e0fcc1fa80910c8226145b287f287131e2c16189950fae1f3c4b2899116a20efc4ae83a511960b844b042c3871225d43ec87d112ca26444c283bf074e2e143fa41a78e9201c203dc07b07b625c40898111030e038402b8027004a008c0108001128a1d840d3896101e20d8c43688490672257440b82cd0f4a231c17b885d1112223c0a58823105222ec46a8bc512da16e43e485890d9a119423c8c06834f0f6c00181130222061c0a0810d01c2253c4a3805900ae253401280230042007c00089450632069c4c0881b132a0f741ef896502922d4442d885d12ba204c40b82f7110620fc444807d10461384439877f12b2012c11a823b05861bcc5a289689037068c012802300420e244ba877f12b2206c4ae82f71112223c411882910e6235411d8bc517f9206e5ec836f0f8e21cc2dc882312da233c5e2477f8dfe2e0a0d3c3db0282016402b894d004a008c0108001103626541ee83df12ca052442d881310ca220c0d3877f12b22d444ae82f71112208c4398235100e0b0a40dc1a3004a008c010838912f225d43bf89591036257417b8889104621cc459823a90370094010836f0f8e22cc2dc823b12da21ec5e2882b11ad1dfe1bc89890f8a1b34384870512d225f432d8bf28ec326343afcbbf12f10e264a789470a5a18e42f485ef0b1a06843fd842b09a213ec5b284c6854b24dc49a407b92e201ec4c68003022604440c380e100ae00940118021000225141c4896101e2211c424884b1026205c40d886511062174420814902960a943c6878f0f221d7c4c0876112b20d8c5f6895d05ee) (ReplayFast.packedGroup 6 0x96a40fc3d3103d25c626c84d50d2d25b65ca84c492d31fcc3fb83f51731257626d845a92b32ae44a7c5bd15bd251626d846090ef21dc49e8a4d0dce2aea49ec6f30dca295a43bc877162122ae44087470e9222aa46eca19100e2892465c6cd005a00bc4b586e10dda260c4bf88ad8cce1a6a455c86d00e2227e1e987e691031f8c3f283d110d921ee1a78043024121de56086ed14b921d629685ef0bce1634058861102b121b63088b7290bb0fc43fb4855879e0c22428c47f0d85211e164825c90870774108c21104b120ae109833a904b245445e481b84420cea40bc565124d1e1e14a80708c9f20a447f402786ea1f12000c98d000225543c3897106f6009c01087c50d9a1f1c2c785c9102e25a43278978902f163c2e38bf88f0f00044aa85c10f8e00041bd89548ec324fc47b475f92522372377cb7b0ad11a1649f88d88cab0dd43e3465386ea168e2e087c689e32ea447b44e59086243c456447583ee1aca1c6c3d50fc90c7e23686aa846b19a43d3407b908e24bc432400180021d82002c2db07720c1a000c00501c201ec0748961000208d44ae838d06820c7a1c6c961046a25743cb802500460bdc444888f104620a443988bb11aa0d8c49a8b6512ca07dc3eb86ee846b0f7c1ae893507e22f02000c07b000a00041a0823512ba0c7e1a7895905f7009c01287c5180e1dfc3668705117626044be88230cb62fba11ac0e100f603a44b08001068204344bc83df07e226541f783ed05b2253c4008991079e1d7c1848171035d08ce1d9838c8297240c49f88b880030084011800501c201ec074896100020d8c49a896502960484119895d06c624d44b282d10f8a1b34012802300420bdc4438889111e20b44118829113e21cc45d88d516ca1e1c0fb8959067a08fc1ed8475071908ce03d80e912c2038400283630042008c49a8965029604840d1886d07e20fb44ca875f1815052e012802310a221544118827111221dc45e85a3029501ee00280e112e201ec27289790f2e1e540138025004608d42dc85bd12da25a42a188cf11aa208c414888f05ee25741b7831f0466206c4b08995126a2efa11ac797177a22344478827105208d446a82fb12d901ee4b8800500f6139618b85bd12d225e41a0802700421f1436684f112ba0d3c4ac877f0e0a13944c044f186821f1436683170b7a25a42dc896d12f2009c011802109e21514327c8cf104622ec5f844f18be2180c089899089cb26244be850d0626300c24c431786821f1a03dc971000a000407083170b7216f44bc896d12d201ec1ed831f85f6233c46a88231052223c119896106c624d41ef88ab12c90bee4a78027004a008c00f85450be2180c4c887e70fc60eb41e783d307a21cbc4ae807105f61d1c2a1888d12fa1e6441388fd0d0908ce18f87c504660dbc272431f91762ffa03dc9790b7225b42de8969004e008c010807b063e19542a288cf11aa208c41488bb111e126436687c504660d8c1b7896109cb0b3c4ae431f804a008c2f8860313221f9c1d683cf077e25744b282fb05a2222c1c68825114501ee0138023004204844288823119e15142f8860313221f9c1d683cf00f50c5e4b8800501c2009c012802300422eb45f1895d12c20b3c27289950f6a0c5c18e831f12da0bdc444888f104620a44288873117623540908c010a8a25a44bc865116ea126218fcbe312c2009c01280210a4a0c7c2c487c70f8625a423283790d9a2564440823a89cb2eb44ae8be312c20b3c0138025004613944b682f7111e20a446a8bc50a8625d428986390b0d13965d6895d17c625841678235104e22345de4317975a25745f18961059e009c01180210f6a2fec49e8bbd12da222444788231052214446a81210a8a194c4bc42358f861b34292858908ca009c0108877117a12544b48be3119608d44b043158846122a02bc35d0f91001602b800484730f143f4411782ae0eaa089c3cf0fcd00160028bfc81e320ac43d400592e2045c2c78bad12ba2f8c4b082cf000a0c742728873104622245de40058b1e038408b8113062e2ec45fd4003925221d2000c0e10282001400080e916fe2582000c7610472061c00284f110ba205c4248945000203c44b88003062a1e543c98027004a008c1a08349068a25644ae8bad0f8a16e42de86cd0e0a25b44b4897d09c72fa45d243158f2e1e5401380230042048442888231112233c2a1896d0b722ef211cc31517f901662c787c2800b000c0c380e1000a03a44b08057047201644c64313804e009443e405b88ae1a5a02cc64f0282008c010812110a2208c44484e312ba2f9c02d8965075a01641898b4287030fc44364239800a03a44b0800300ae03841c0834117b226541f8823907be0cf4416895d12060d3c3e289590dfe2f5c3db898098172644400897897af1b340fb821b0e121c144c0896912fa11b44a3c65b0d6108e61a0810d117208e44ae834f12b21e1e60387c4847323dc45c8871004e009401082d917720f7c60281f707da1f143668c0712b208e44a389810dfa1bdc4b4897d131212643c38686928f251c0138021003e1a84113801703720c1c18583cd01ba170c5eb4c078d9a009c010877f0e122f5c4c04bf9907e25b21c0c0210046048442a882710ee22f42d1895d00b621444118889004a0d8c49a896507020bda49ac3e51269231e10d86c48b47)))) (q (q (ReplayFast.packedGroup 6 0x27a41be87090e0a0dcc1b386ff1052162418a848b0ab6006406d482980fe2674031895302060064054845d0ab5209e2dc87c30d9a1f1c1a08a191412149402f8953104628444138a0d0e062eb44fc89ed0a1a0d8c1bd89f113ca080416785b3008620a411d81cd112620b445c8c4e91272844041899d11263134192865901c228542c4873d062a1a72414c87110f220b44148893117e0c9424b80e117d5209e508822d0f861b343e3867b0e1a209c5d689ed03b2240c3fa87618cb60d041b1840713e21f9410082cf0e5e31343b08c44920727b41a0809f013a1fc41b1841913e20eb416782f291fb0eb439787e4904f1b344138bad13d922261ed87f4904f223441388fd110e20b4481865b0142026c0ec8c450d061cbc21b8a150946307c2328c16904716e43e186cd0f8e0d0450c8a090a4a017c4a98c3b0dee27e4506850d06c62eb41bd89f113da27940ec82cf0b66010c61f8889104622ec627c499092e10dc232855b0b1202a406d4c3f813e0274031806112a60bcc17b83ad017a1f9420c855b0e9e1fc422e842516fa006c61f4c49817a3122626c89312060c8435683db18971d5c3fa4c49886e156a623cc390f4d31160ec8ba298871d84449410980c6017c0848c410c721862620cc4114311c7e38f83aa988328944038a08987b1bdc3bc4c3b8142026c24086fd0b7a12a2614c0c705ed2f3e10086ac909b08043cf86ad109a246244bc929112d241e49489069783076417983b7174924b62d780c7125a1efa46cc66f0e4910c604f809d179d0426041807f0c9a018c02f861f00fe020c32385db141204246148621086223645c3cbc1143923664fe8a011412164428a85f1013a026c03f899d00be254c5c388d9002e0b7417180df13da27c4085813713ca30ec2e548d98f8a1e8c50085910a2a17c44ce895311b2283450a8c3f0ec6284461989f9093a172424f843513ca30f400e4c3f8f46020403087f50e5a0e6c13a48d98d9a1e8c500809f013a020c4ce806112a61bdc3818a11091a27e450c87b708da14342b488d9105a22e42498437086a007420e82df0fc22de25c3c37b170d2f9e0308953037a07b25c3c9fd140228242c889e50b962e1c1b789ec970f14545c38be6987b145416f82e513da27c461dcc1317cd30d64708c2f91e6226a218cc290f4e30d42188669142910c650889fd140228242c881090c4217c404f809d141a30cc4fc8c2f1876287450a87c1086130ee2f8862113fa280450485911422283461989f9185e042404f809d0f7a173450a870b06ee10c620d841d0fe20fac3f084309873005c00c8678986f236c49b8918986b2df450a4c338f6e145423684430ad22dec29f4c2f8142026c6178c31885e10a42524c2f8142026c041899d00c6254c2478461094930b616c8c2b8cce1e9a084c10918432874606ca091783203c50c41098f8e042450089fd0c4217c404e809b00be254c1a0836f13da2f044f2813906d20df405e80df13e227a400c87bb059e1f0c4fe8a010142026c041899d00c6254c6068a0d08c2076417b888f10522354603859313f21bf424784a2981b145438186f713f228442c9846d0ddf1bbc6034bc186de27b428a8597018e301c5c3c8cd105a236437a8c0c90fb1b3423280a1013611b44fc87030946283421b81d910f91bd63dd8c20821327f431085f100fe267450486f5143a30ac3e38c2d06c6042237aca010b22038428a80a1013a026c3d68b870ada02f446c8bc1105a27b44668925018e14fc4f28437027e0ddc1a086f4985b027404d805f12a630b407a836901be04fa616c09d013601fc4ce810b01520dec09f4c2b813a026c03f899d18562f0450e8c0502120dd409f4bc181c2280428a80a1013a026c03f899d0f5a16542b688d9105a2334492853f086e2f04084813f06820dc437a4bc1886e28042ca87ad185a0b7c00c80f513ca30bc5e089f90886283418581e913d20d546124bc194021eb4050809b0106267425584a30d9a123c5e087be985f028404d834106b21bd63df89e90d9a1bd425589f8985b027404d807f133a0414085835b027d30ae0708a0100fe267405e80a90216301450e8595170f14543d68b869853018c02f85d90c31309e3428924984b1bd43df4c238e562852610c0e90ad902be02f8953015e037a609c8cd0f7603a441688d90ad910ce60982f488631f8c041808100c210c42194c1f8106020403087f50fe61f943f18433072210c613a81c7039210c439244338106018c39487270bb610cc2624c1d888614fa60dc5150a7d30660df87a6982f1d5c3554c15813e026c1b3897498271a144434c118a6a0562607c7570fe530361b189f098170d9c19d4c078a2a1502601c2210d95300611086c697ff131c2f74bfd8cf21e9a5fdc0e913c92fe616e82df00392f1e449893f109d214e5e3885297e316f42dc89f9088627f240ac93110292d8e5b1807c8297052c24940c5818a0bd2419c83300b92fbe1f5841897cf163c2de85c9140227945ecc51517af031c2a04bc18e020d544f4481397d219fa408c81310212efe2368568925b24b45fa8540977b031c17a4bb1888619fc5ee853e910714b444144318f4e10c44b685df0fc52dfe3c681d916fe0edc3404b7f8f22031c0ec834f05ed2dd621284cf08c12dce0dc833306152d9629385e8968702cc08149758436) (ReplayFast.packedGroup 6 0x2b5266ec28d04ed336e0b282f499b31e6433f4cd78bea2b2a66acadb19a720045664ccd86f22b544b789fd199a2b644068acc99a30b3c3dd80e9068a0c9461a8570999f0a9446d4ccd877e1f943f38415082e0a4c26f817500e1332e32d8ace902b20540044cc9900e2b32663c3bf0fc9331638487c48eb71c243ad4cc3809204da660c0490b9204f23adc5c90f91139614483a287c31d6c3ae807d09ca0f8265fc273074532f623c8588997718e43fd4cb98a5a1e9a65bc18d02d206ba5b6cb6d0d5532d638287c499671ffc56c4cb1900e2b523e5c7090b7a1f2a657c2490835311e28e8aca96db1e642b7474d87560e8c0b68b6c8e971d2c037874c817302e46234cad84360cda655ccab0f6a1eec5764cab950e1ecc54c4ca995021eec54f4ca78f5a1ebc5434ca596421ecc5714ca384420cfa650c06d00d61d3a64fc5270c161f9c5b28c9d8bce0a640b68b9500e1326e0cd819f174130063398c00993303a42d0856e992f18543098070992b164460d4c9386160c1c0bb80dc99230fbc07c8338973f2e7c647c02f0d352ec632d8bb0923324643cf4c8d8d3e125242dc03f10b5322e1fe87f499130fcc3fa4c7d805600bc2ad4c1d8b4a145c60e4c6b85a20b3c5404c678a4a16e42ac4c5b8806190c3fb491583b224546224c4f8336163261bc65b16312dae0b685ec925f188c581483d925e20f248ac3b705e5242621284c689e31aac278867e91ab1e7c61b8568919f00ac017855c90fb0424610471d85a20bca327c53f17ba1a0a107c3fb067d042650c8b6b1422319c62d871d041e208c3058a09021217c43278bbb13d9193e50686cf0cb627f428a85910f6e027404d807f00be254c031864f144a1fdc63e887d189e1aac4828909126e245446788df0a8215bc05e80c718d521f62308b75003210a429985ef0f4e0e740ac464f8d9e196c28a85910142026c3148759186627e445e8465189e12a421b87090a7e27a446a864f10f922f63db88bc98d31d842b44c679412237462d882302121fcc6338c6898b7286438e820f1046182c4fe8515141216445b58a110f6e04242f88c410fee31f41ed8bbb182e0fac4f689f113ea0b4462d89e50b920dec4fc87c50a1a11b464386d9141a1c144f4820106861acc44c8320990f1b3c22184930d3e14fa642c9390fbd320e1678b8c99032ffc5044c4f8142026c232846d189d31fe367867e98fb1d5c3ac87f314492fe64a9899d17f1209e4138a20976f170c5db48d1925223425ffc80d14412dae50a8109190628225aecbdd0cfd23ee17087a690eb24a447d471d841e208c5008c0d143a2ffc2e0852d0e3a1e9c4ce810916d6163403f8b4312a621d238eca150212083c500852d16d616344a9899d16ba02c42f7871d021228243f988dc96d728046068a1d17fe16f44ce808316d610bc640848a96d7083c500852d021202044a9899d01061e9c64285ef18fa0e741d08b6b18fe121450a87790e5932160848a01181a28745ff85bd1412267404180630856131c2458c8398f223725ffc109041e28046068a1d1046282446e87c70a5a161c03f899d0106018c3fb87f306620dec203810316861f945ff87130f4d2276458889c97ff00640588bfe8e471c8c1d54c818cde285263fc1090fed31f603f805f18f702dc0ac4875942a14b42c680ff05c20b8c43a84c3003931e63b187f298ef0b643d34c7588861512638c3770825083e504820f170d22f62b486ab0ec31c6c46f420f98e2083c45e810918e628943e186cd0fe61f1c3fb8a0d18a6284460b8bbb06f227c44f689e90f721d82639ca09100e2862638c05f00c61872635c0e102722792107c05f00c6083c30e4bb78e062eda107c20f18412ede050809b176d083e635820f1429244e48a891298df11b4636c50d0925083e040806112a6020c031873d0cd21c9c39284c50036109413a820f16f131ae45e81090102020c6068a1d18ce31a443f877898d31f943e384070fed319e04080830e7a21fc3ba4c65901e2822631c5250b09318633381e90df61a6a5e5c8d517960bd262fcc350645316e1a28c5a9777027c04e836f1775317600b801b0a6d316e07487bb018e0b3c603832318b32d5c466431d863a1aca62bc32316ce0c82420c84100f930be236856e88630d341a989f1086227b245eca0500be018c5048619117a171c5c348bd941204244f28c0d143a16e4500851d0c4622f446e4bfb8f82106a45ec5b91402170c4fc858f0fe61fdc3ab8a190a1a315c5fd87c518a628443db846d0ad2237c48a88bd1212125c35580430cb627a43828a0c97f70f6c2dc8a010b1e305c1f589f113ea1bd416b88e1185e2fea62bc5c313f21b643798a110efe27a262ac0e91401314e3b18a1498a300640ab8bfe989f128c4fc4c4d8f4a130c5af83a10bdd30fe04e809b06ea171c45f4bfb8f760d041bd8bfb0645305e04f809d07e22fae1b1841a82130424411c893144104264118109010601fc305864691272824413c80d1431208e4118a25104e224c510490385b60e9245fc0d7027d224e4008a08904f0424041807f0c16192a411c10900c6017c31c861d104e208c4f88a19141220a4416c5b917c5208e3d787b9143a28442dc88230f861bfc4f448279432017c03186390c3a282408488271053203c50e48278a4a020c4ce805f12a616e43e387c3104e)) (q (ReplayFast.packedGroup 6 0xbda6c5c5250b76362607e85868a47148c4734d8783fe07ec5a54d858d361a5c14b81ec9b0703f419c41d5875e07541794d7f8e7a35fc64b87e29b030d8c5414d7f8e9219a43f2829505161a74393872b08a213fc4b64d7d8cd21cf43f187e50d2e136c6bdc17b0c3135e6112801b03722e7a6bbcd75159a164c55c4d758b2216645594d7388da22f26b8c37b0f9935be1ee83229adb140c2444d6b8dea2a4a6b4cabf12d627e46ab4d678cce1bdc3614d658a52114421a4d63931e28746ab8b249ac3171c6afc3690f8d35160a38b5a888335142204d5d8b8e353a6adc50d092d356637e87c29aaf352c30a861316aa355640f87e49aa72bfc570862315e1281650280150022004c47a4d518cb62bcc3b18af49a9f0dec3e34d4d86d21f12239c7d70fb22bf2220c4e708e612bc376844109961a1a6a5c7e30fce0f4c5aa4d4985c6089a45bcb95086a137426d87e2830317c439787e280f706040a18147034a01ec07744738072139c2398009116d351e2578d45903223126a1ca6f0c4629b26a0cacd1596188c5644d3f9a7e0d2c1a88a649a7f291c1a38a489a7b1f5c3ea8aa09a7734ec69e8aef0c5e2b7a69ec6250c522b7269dcb0b15da188c57e4d3985ae0c82133c2670e5134de3208643002913de27b850109511d36139874c9a6b03641e683088ae303a42b84d33832606ba698c2b70576072a697c21f0d9534b604784fd1a571cb44d482749a531f4c5544d278a0213f421a4d25808200f42c44d238b421bd2690c7d115e9347e58185f515e934760cc81589a07340c5914c8f805a323a68dc50d0086125a68cc08b0c99345e016802b0615345633b864985ba1e9a322c649011a1912689c089010a1932688c7d30f9e2ac2687c5290cea1e9a686c19d02091e5e3ca87970ada342e61a83249a1306740854d078ce21b0a378c6e70de22c4a682c309061e0b740f7404f8136013a681c731161d3406005800d05d533fe33a8677003933f62ad81790aad33ee16f852b0f4d33e607f833898671f443e98aa0972f24dc2cd899a93c323d42fa8936939b109422689cc938b005c16f89c493bb01b40ac49d9805a00ac18749d5808200fc36549d191ce1ac42b3c5670649273639289a90ea926960dd89a4939307645d749c581a227061858309052a07ba4dec45d0aad26e637e87c8936b130c21a49b18b8626b638187c893531c94146872c934b0a240f649a183ae2e8a48ac6d5122926762c98c32803b262c00e499b92e626824c9c96f133925de4b1899a927f264c49f493792f624da498c98f126124a64cb89289247261c491492192d6248248fc95f123d24764ab891c9237260c48d491992fe246248bc95b122d243e4b3890e91eb25dc47a494b87ca2e5a048c953012123ce4a988f2915f2544457403b805200ea018c9490061013e014804e809700a4025404d80520132022c0930089011e0498046808b00cc02240478066011a048c94b0121005600a80908027004c04840118022024200ec9d5003926864de801c933b26e400e499b935a007249fc9dd003924de4e2801c9263276400e492993c20072491c9d1003924864da801c923f26a400e491d9342007248dc9cd003924664e4801c922f269400e490f9362007247ac9c1003923ce4ce801c915f266c00e4087810e0072042c08500390106020801c807f00fc00e403b80760072018c03100390226044801c807b00f400e405d915e0172004c8af001120864878820903b243c40e481992462062418c9231061230e49888c2908b24a442248e7926e2462472c93711cd228649b88a0907724fc41d40a7927e029a458c93f11c9229645888a490b322c442c48e991e623a2470c8f311c11e7e490879e90c7247c3cf484592361e7a41dc9170f3d20e648e879e8ccb23d4332416790c6059a053c845014d017641d805c906f20dc02e482190720172004c8210011207640e8008903320640044b9d8cee2e7262bc7b918ad0bee1bc82fa87c31d641f04b6d8f6e2db25e0c6ed178113c632d84f097631b4c5d84b67806a2d9a102c037040902e605b80b8925b0d4c4964c518a6a31424b4c04112d132663dd8c9896e70b8c5b9475b86fa1d6a651c2e3194533061be8cc099230d846484c458daa31120d2c09503490b0604b82c081df00d4077420b806e082a104c037041111ce01c8472973719cc5cd404580420112023c021008d25761b78004862b010418a402f805e257260ac6ff182925160178944968700f45a1448f8082123a244c04109111236020848c89170104245445f805e117a027c03b009d1446050851081b700ac06d40dd8056037206fc02b01bd0b2e04f82ca809700ec025404d807601320d7c09d035d2e660208b98820700f40814105807a0412083c03d020d08a601f8228844b00fc112410b807a042a22dc02f08b507d601681f4845700fc1154227807e089a230c02f08c11176017845c88c700bc23141f3805a07ca0f7c02d03dd07c601681f083db00b40f64cb7813a32da484c4cf12112dd60178b7499ef1c143e44cf5809204f2679c4c10bcd33c6260872a99df143c2514ced890e1b2a666cccd07d633ae56d8ce999922b52673c4c10cde1d943924ce586f232d2671c1930fed3386024813e911724a44454cdf82d2105a41ec16f074901f641e807c999b2b346668ad7101e) (q (ReplayFast.packedGroup 6 0x186428e8c7d0b86163c2e3896b123a2efc471889d08ea258c6808e6d01d20d041b983251d1b080448b44758b1e25ac5df88df0e3611b43db8e8d0f8a0cf436684749d1b25ac236858f0f46003c006800b06ce1f0448b8c8f119625fc32d88bc9ccf003c005800d1cfe24fc73d8e650fea141404889878ed6261a732c973119e002c006800f1cfe24fc73d897b1d120b3403383db033e3a3404886470802182c4b18d011ce225bc7338e650b2224741a08e6a9d1b1fc43d1800d1a5a261a745c0910ed2261a744c6210c52265c73dc7f707d60fc46808e711cf53a1e1f587f69d0b1cc400e4e838e121f22467c00b001a003c467893f1cff39fc4bd4e818d9a1eec28a800f001a002c468875f120e14fc221897f0dee1c1448d891708da2efc1008621181e1aca73fc00f001a002c73ec80d003939ee1b789d89cf3164428a86f516f62f5a467c00d0016003c467899712f639de403801c9ceb1d946954e7389fa17b2467c7a5119e39cc42e836307e222d45f187f50a0a39d473b80f902520244158841a9cef00ac014833d026e0aec0d580909ceb0d8c03380650016343469985cb067a106c38482bb059539ce3f38e71801a002c1e783bf05d539be3d285b918f939b668083cf13b139ae4a9800f001a002c3dd80e90646226c47086f51b4214744c98b6b11e939a64c18763130d399e1ba83cf1ccb27643f3810910d92efe3db8bbe9cc71d0439f80709cc3035c184475380da01ac3a94e5f8f6e15bc72ec7610d61380e23685a10086326470184969cb710b427a848e969711bc2388b4a9cb30f541eb8070974f1f943f183d507ae2e9a3c3c7e50fc61a640bd87869caf2dac30587e70fc60f1c1e484dd00e1395628b8e538be62f5a728c5150b2e031c5e585429c9f24143564e4d8b2e2f62725c3a505160eaa724c2cf0d9e196c622820111ee2ea45ab86ad064a0c840c583e09c8f240c1d482b519b938ae32c87a11c5619fa722c79b05e50e661cc87d91545390e22185171c37386c33f4e418fa638fe1cc8aa29c7b28240098011126d2d660e98b5885a7197c16988e69c770d7419b4e39876617ec5e8c2f517a21502002c36d000938de0ca81029c6b19c43398922854f0c8c15383249c67147c233856e9c63086c1b38258817f02fc16a82f4916715642ad817b116534ae3d18d2a9c5f004c00a803c9c5b07345d743158b12140418a4e2b886e155a714c099012612644fb4e278a2e175252bc5951b41223e3718a568003008c010800117ca223c4aa4e2590b2238a711c291059538865fa88629c3f126c211845c9c3b2f442a14e1b971e20e270cc033006e271c0ec823a834f1d1c0d34e17847e0764505482f807200d42b74045905e0112332c4450e66365a004c0090cc937a63338de88bf317e429f4e15840234e20fdc66303f61ab2709c4251c23133c22e4831906220da707ce030925383628b853e9c0b119c70245b78a4a16dc2ab42a1854208f2705c5270c1615624d6c5c91359382626785ec9c0f1a6434e870308b52ef61a78bbc9bb32a4c51f8af71bb22b9a702c51f0ad1380e34288b89c0314542b449b98b9226e25a7c5bd169d37fe27a85109bfb34742f64def9bde179a6fdc69d1bf326943954df18a6a0b943d345f78bee37c26fbc5010c9537d61718df38cee1e9a6f8c1430ba9125602184949bdf06642f64ded82d602ac06d4deb82d615726adc0390066356c4d94cdb85a2336a6f4c6f90631379e39e87e899b70ec466d4d8f9b1e2d226f2c465092d378e39e869c818b0b441d880c49bc31c6c3594d6f85ae35ba66bc9ed00220054009891e9333180c66b48c9895e232402e89990011060e0c58183023d377e00989169bbb004c498488f911e215c08e41d588ae155a0e7c71d03aa073c5ad45218a4202942b64ddb88a2155a6ecc52d0b8236226ebc51b018615026eac71b10712f0632d8bc0993f182c3f187e70a4e327c64e4dd394f21d6453a4dd18be2373e1d687e69b9b1f9c3f2874910d9372e22184949b6f197c32e881490f718a46d04651911e215c5fa888d104a2e3c06385a90086110c6db887b0ca212626e4c6690d31371e3338d67090a2e7a6e2c1c104e9370e44f8b55110136b62e48dac9b8314545764dbf907623dc3404dbd8b82357a6ddc221090e36726dcca1d131e227c4408b55164908fe0498097047d36de22186ed0a7e1e645d242a385460aa411b4db58b922f8a6d9cae50b4628f26d8c4430d0d36be2de8d589b571f943f18dab07a217c4447886d17ea002c006800f12e6258c1b187c70b1e17042de89571242031c63a4dad8e061f0a44fc611113d36ae3f287e3075a0f4408482f510da36a60638da792e6255c2d1c37b0b4536964bf873d130d368e2e48d589b4314542b64d9f832610626cec015002200fa6cdc0430931365e0ec8686993f0f4c40f8b9509ba17b46cb855c993b1f9c3f18c9d0bd12dae30587e70fc60a6429388cf193e2dac39e874700e205b40bb85ed0aba366627e890896d7182c3f387e30532149c4678c9f16d605dc0388b950bda365e0558d1c96d70a64293860b119e15642ae85c309ba1174038842516d536563318b4a9b270e1c5944d918e7a2ca26c7c6050c0220d20eac2d103a914ee17b87990a761a0a5e9c0c717a62f5e2d48bd69b1b283c4e58b62989323e418d86831892) (ReplayFast.packedGroup 6 0x412034c1d900d21e6c5d2443b887619743414bd98c5e15b25e5c7690fe5278628e86230ad90246282809093b3180c60d487b8f6621ea4c3c6ff1c61260e404801c92ff179c282872492e71da44b7c63d0ff525ae15c82268bc7178c262496787e21fd24b1c6691bc52216178888492bf165c37a495b8a2e17ec2a0495785e2082a454c27107fa0eaa444c6ff0f912086063859717962f62353c5ad18e9194628b859717b218bc60942f9818e0be2207c11d178e0c92205c2011c9d0ed6100846d19a101a60ec86ed1c39019e11286ca805b028c0a4402b8a4e1572014c3b5104222a2007c65b11a9002e0058d00801b04ec0d5810a8017258c00f80670056003c006800b005a19444b58029127e01a41f583f307ea09d4048840b12be0c2c203830c8817002c007800d0c7a23d432089730a3a1eec4f084fd12ce1f4c16b83b3124634b439486590e5e211464240698ca21fd2032c89d064900a632887f512d6002c3288e771a12258c032896f131e00340078c7d123e0d144ab8da713b2256c3bf8341005200b41f9822b0822094a032c9630ca225ac73b89730f76002c6848621001e003463e891f059e019449886a70a261fd41ed83f307ea024431e8537172e01a448e80e918be1bd2034c02b005201a43f385470276103c09c4069805600a42058407026d0196006800b001e31f448f82cf1cee25cc310806500d21fd41ed83eb07e60fd4048863d12f622244ab8d5d1b4e186420587e69113167473546a792c625ac3288889001a002c0078c7d123e1ebc1678621003e1e9c3fa865907d60fcc1fa896701221904280863d12e623d45cb87d90a3a1e7c47388d5113a249c19087bf03ee1b3435386c9130525ae32887f292a3145c68b494981da15b2328c963130e2544007800d001619444a44953901e0072328c3f5001e003400587f70c42190c0ce819312f625cc6d3891d0b3a1bd446f88e30e36227407487bb0eae00a4007800d001600b44a9891f059e0d1419281f71b52256c3bf8ce506f2096448d897f0d9a1c2432886ab08da25aa6d4c2011cd1369e015802906f604da68bc0c71c71254e00f802b005a254a4a8c98712a2323e1fa87f692a3003c006800b0c7e190c4a84987930e3a2a63ec01f005600b41e7830c92df007c1a0834712dd276600f8341068625be68b895e92a70dbc185495191ea14744b9401f801a003c005801f129324c400e880f12f5232e15882ca8ca3003c006800b0cb6248c3b189828a8b0e5413a451b842e0fb419e4519833e06641d3432b833604da00fc01f12be0cac4ec800f001a002c00e83cf127e20344bd432b803e0dbc4af42f983b2194417b401f8656007c3e1800f001600342e0891d0f8a39bc4b787a3191e25fc2c785bd0682031c73f893f12d6110c74482f906f2256a17cc96b059a07644658e1c803f002c006800f1cfe24fc1958e6f0f4601a40168c7d1b5225ac366800b001a003c73f893f065639bc4b78561059a25444a4801f0886369c06385ad12a60d141a7897712b61bfc4bd801d1236196c2a285f10c0a18043f187e70e5e0eb433f88ff12022fd4374854305f2146c28c8b588a8b14342d6854511a6159441288ef0932046432b88070c4221744cb49539b5225ac1958e6f12de15846d385ad018e110c366800b001a003c73f893f059a254c03280691d1238740ec895b0dfe246c32d867f0e5e1f8c3f286191ce20c446d54e1d88862e9417b87991c393a2616688ff12022fd437482f51ba21512740c5c11cf70df43e34da9801600340078e7f127e0cac2de87030e121bf43e3897f122e246c0ec8da91202311439787e506c639c26d4c341065639bc4b78561059a1ba46d482f69cef1fd4321864107e60242736c7ff0039399e2e08d709c4b389408e44338a2a165c06384330de92e363dd8b8c98fb31f44bf432b8656340668089969b4b129c6ff84aa9a0325ec007800d001639da63ec67b1b4a381a467c44303b2193a195c97312f6002c006800f1cfe24fc74488cf0be20cac16d82e1123e258c6808c7d12de39e41bd895698fb34041a0897306560b844b187bb119e002c006800f1cfe24fc73d897b1d120b343d287a30c1631f42e185c711ea163c3e0896b123a147464780e90dea25fc471889d064a0c8c0fb83db0fea1d5c28284890d8e246c236865b0da622f2680c97306560b844b187bb119e002c006800f1cfe24fc73d82db123e25ec74482cd0f8a1f1c366858f1a02246c733860b0b86171c47a896b123a14742368bbf068a03a466888e3040222744ad8323196a0f6c4bf87f50cb61d5c45e4e6780ca01a430c863d0c7e177404883fd0fea0efc732c2b7074d3406005800d001e39fc49f87c70b1e1f144b988cf1cf60cac1708d0912c60b6c48f897b1d1217c4166802b00521bf437f801d12d6245c2868d0112de172c740813711e2068c32b4d018686163c3dd800f001a002c30585c711ea247428e80e90dea238c44e832312460f6c23ac7630fe90cae467800b001a003c73f893f1cf61e9403280691cca1fd428284750ec61dbc048863f033a186463e85c30912340419587c50d760cf2195c7a306561f043634d018f46019c0348e711cda1f943e08c8f0e9d11d6005800d001e39fc49f8e650fea1d5c4b988cf1cf625ec74482cd0f4a0194034891b0f6e399c31f819d11ea))))) (q (q (q (ReplayFast.packedGroup 6 0x14545bf89e9182a27c47768eef01d20b3c1928c350add2dfe6398a25142a1d8c4498bff13f2303450e86fd0d86119450c8c3b1402307c6e789fd069e07643738b7f1dea0b3c60b89f09deb14540638a090b520bdc44386850ad218843f94eeb859e0c926e7cc2117fe3b844fc4bff97fe31cc512847514292ffe6398a25143228241f589f517fe31cc5128c0d143a305c4f88eef1dea20a443e808100fe020c5dd877f19ae27a402181d90712373a414ceeb13f220a477ac6e5143120a65048a19105228645048eeb13f214340fb889318e6289477a86cb08ca1b1477889f11dde16cc43e808100fe020c37f89e90086125c45d831b142a203423a8a2107d62eec4fa8dcf19ad307e6398a250e5e3b1460f8a209deb31cc6298a249de7282440687e314413bc66068a1d18e6305c5124dcf83b2272438e8dcf144115be23284810ade2802777c349069a27a43bf8a1c9dd707dc7754eed8f761ebc5008c3b14393bae4498c73144a303450e86fd18a61b12774c1bd03e53b9e2af85590a5211725f9c32517e608ea772cd5d175a036a4dec0190a5626f2771c01901b53b862e18d589dbf14942dc8c489dbb196c3564e3b85b238ea43dc59110f53b6e215848a9db31bfc1158252939b11444e64b6d88da2db276bc7790e4d3b5604e809b00be04fc09e80a901bd352619c8d4906793b4e37b87c49da314cc3d34b698a6a2da2767c4c30bcd3b3613a872c9d970c2c0548c929d9310bc2474ec782ae0ea2762c73114313b0e3d1835f067135ce28a8d729d8310a42304ebf82ae17b275ec42908b92fbe04f809d17dd25b63dc896c912728543348a0d112628846068a1d02121f8c3378a110e2619dc39787e7075a027c04d808100fe01840418c410fea2eec60b83bf080e335c0f989f1045631ac12989e91d770d0c48a4e69885239a275cc41b07d60f6275bc8db0de93ad605a80b30f4d3ace09f813d0152042a758c0d70ab13abe1ab83089d5b1bec3aa4eab87a62d52754c3c505b60e8a2b3c7bb0f3a159a708cb471c213a9e19d896b06713a960bc802f1d47006406e4ea184e61caa74ec30b060e05dc74e43c385b60c1c1e0c3c1078601c274fc2dd0cda0c2c18386990d3605dc26e8e9d853201c274dc2e705d225da74cc5cb0096129274bc5a11ae53a5629285b90aad3a4e29a853312ed3a4626f817b00e13a3e16d8e609d1b0f1c3f24e8b96aa0f5c3f34e8984321b1273fc3e31ce239de7378e738c86323a738c76f191139be4f88013002200544bb4e6b85be19bc16e89d505b20b6c69584d3084a10ac365822518c21d52731c5271ce62d9272dc9e500260054008891c801f0b3c3dd800e98271e946094e598956396c2534e5782ee036a70ace150f760c84191820101d228ea70acae3153e1ee470a4e4f893e00ba2f1c1f70e0a283437f8a110cb61f043668109013e0274040807f00c2017c04180630eaa1d3c3f385e30eae1c543898bbb182e0efc20d89ed13e208ac4fa8c6b0fe21ee400b81c30d5a05643d389050bd6144c5028e498fb2239a2f1c06100c61c143a786ff0102020c3f987f507e208ac00d81c30cee070439685e30f4d2e9e04f809b04ae1f04129400b80162e9a717c00b1cad37360058e589b87002c71741a78016069a6ddc00b1cc52dbe0058b6e9aaf002c6ab478780161e1a459c00b116532760058c9c9b4f002c6e64d9d8016370a440c00b110135fe0058dba9aab002c6ce4c9f8016327a6a5c00b1a9534960058d7e8e9b002c3a640878016021a689c00b1a2502160058084807b002c01e40898016022201fc00b007d34060058d248083002c02049d58016275264bc00b192d324e0058c929157002c455481f8016207a436c00b10d92de60058b7880e3002c0384b5580162d525bbc00b16ed263e0bd816f074d25b61a18e4891e71e8c68044ed803a393c27685c312da24c2276cda70fce002c3d28da71aaa263c734855d11e605dc2764e6989ba1172727c00b1aaa23cc27687a51b4e15640bb87e6931f263c6aa4e4389a6131a6d3c00b1aaa23cc3f086151b4d35563f1861311e63552718c00b0f4a38c26aac00b1aa938e626784c48a8b0a2c2a24e318b72349270ec16d02b109ee13d829a9bc70a2413a4dab89be1f926d4c3cf02ea1f9a6d3cb6f1245361e0b884189a2f05d40d748f5879e23d2684c16f02b523d63f288f5124534063b186ca990b19bc36548f591ea2fa649889a1803a25b6407893691eb002c4798b5507ae007439e89190e861d14397803f007a0104043803b01122ee44bb89a10fce185443681791326118428888f512da145c5ac82cd05b634ac48787570ec61f6448d87b90cb61b3c72188e71242241425286ad0e123a325acc309061a0dcc0f749a1803a24a44038936931f1cf449144ed96aa248a141c445087a2d620c2c65b132e0a0c08d8184854715bc276856c85072e8c4d0898e830b361c5a48237050620d208dc1ff05461ab2073c0e70ada061408d499783ae263e0e88b5a9317002c01f803d059a0b3c1688977041e243a4bdc6fd1169007e0638be88017262c4bd800b101e201c4c7899706c6007a5f4c6ed08862fa40344c7d8a3a188c2b44c758c76161a048c48b0b19007e005801f07e22174048819d06710246005801f07e2217419b87f5057602425ecc51d17b1304e19b833b07de) (ReplayFast.packedGroup 6 0x1fca636c6e5088616946364cd98da61b3c5604c8580be00446e14c838cb61aac36a86cf14b926664cc8acd0bf62bba640c217066d31ce37a8a4298cb14542c888d50f3e11c4237889d18ad31560ce8bb698a7100461f4c418c822f2a61fc76b0fe9308e2c885150d9e11b4221850d1c1e2efa610c2bd0ee9305e3b58b26981b017c0098015002224fa5ffc48f17f3129c25484d508c12fc64068b1a97df066c5cc4be783b22f4a5ecc04904b92ede15d809b80be026a52bc76b163125b6398896c85f30d3c17c4433859e10ca510c6f714ad265e1a28a208ee70b9467c477180be05ac038461b8ee2023c3b946178c2e01b430d40698dda01a217cc6ed05f100960128996850700941414b4b80722d2a4a8c2d112a110ce1a2843294af37a46e349cd885227323cbc7bb0f2d26064c08d8c94431eec64146658dce19922fbc7d90bed28762828d2c8ae31eec2b84a198f662f6250ac7ad14ad28463398d2e941b19dc7504a098ec6321228dc35f0a3528063358d6493fb0acc6e249f989f63b6a347c68f1cd115160e3854493e306ec6f149e5816238da479c66f1c69216e02f80130022005448d48518ec62a42413c8511047017c008801500262752084c05f10b5026e0098d54810707b434e408190b2235a03fc3691359017e041808100fe209c66b805f13f2026c5068c0d143a1c0c084882313ca0d1445a89f0904704241a0809b141a017c4fc8c0d135a2872084c8230106020403f882719ae303450e88f306c627c4167837b13ca026c506805f13f22edc4fe870302120eb42038c410fee1f0c31085bd08662802084cc0d143a04243f349e9877e1f9a479c09b141a017c4fc8c0d143a237638187c49127115c2ae4827944230822f1c35711e5109e1ee8d3880c7005c0f28c9280c30b9c3d3405f941223746108bff1126017c00c801b084e10943d38c1702120184031882713d22fc43a881130bc60baa4f4c8931845209e040806104ea15145f7405f9842026c5068ce502122ffc248805f00c6116c5fc89e90f4a2f9c50886910fc6209c3e08559015a3b92508c09b141a224c50a869893d32ffc031849108b6308444989e90f8615243d349e99842305c4f88083010201fc5ff80630922116c5fc8cd7059e026c5068ce513d235744f28349141216cc21b88930d9a1bdc50c8a110a1a1ee41008d9b11722d5c1928c3b18a92fe604d8a0d06de2eb45fc87c50aa61a541854c3b8a4a1e9a60ac5770f852ffe5ff809b141a224c50a869697ff303450e809b141a224c5ff809b141a286434981091de52ffe34e8a15942a2fc604d8a0d0e7a208a5edc2e107f60cda5ddc2d901fa0d6c19d4ba7802e036a1c4c043071230a25c3c75d1b1d289616c8c931d96005c7534a219776208a2f1c3bf17dd159e62e87a68603031c1a282f4815f035c1b8830a8143070c112409f8ace1bd204ec0651219026e4118c21013e224c3d380a113ca0c0404d8d5d015d026e61080a113ca0dec2f1806118e6289461081090fc6018c33d874f013e224c3d380a113ca027404d807f0f8e1f1409b85c10b9202d4386810b13eb0fc423a45e398e6289461081090fc6027c44987a70142279404e809b00fe0df43e387c5026e17042f180b5021623ce1f8833686032eec610409f984204244fa8b870602027c39787e91d8a288204fc9f5184202844f2865513ea0b740408ef1170e0c0c04f822513d202f405089e5184230fc4fe8bf905b631cc512858f0b82172450a8a0113f2145437684430a86234c5c7867f0cb628443b188f3085634aa5c3c0a113ca30844fa837505be3bc404e809b00fe04dc09f85c1021527d677889f118e6289461081090142279433d808100fe01840418cd7170e1f8c3f3872f075a35741bd83bf13fa3b543e289f50b921b344fc84430e3a27a47748bfe8e3b0d0c0ec8d97076e1c725c3cc21014227946398a2506f6209a04fcc210142279404f809b01020df476c825c970306ec0f749ed8b8a15624dec0bd061d21f62968b80904f027c04e806100be3ae420e46d18aca23e44f6456f84260cda218c01701bd095e1b885c501ae3382050ca09104e02845c7892b0ade28445048257143a16d4368843117b5095e6398a2510fa1f8c3f38b87075a1cbc05089010dd215bc508808100fe020c1e783bf182e335c4fa8c6b0e3a24540e689e906f22ffa050c0a11431092e1f587f4814332042b78a110d9e21f46328a1d0fc6044c397856f1422196c0868c73144a020403f808319ae31145d1867f13d207345ff824b06ce0282125c67b013e026c02f806304ae2e9c38489f9088627f477389bd01b502864f884370ade284432d88930142026c040808303ee08ac125801b03861f0c3d3858f17e2144c500848f01d2129472f846d13f12ffe04f809b0f8a1f1c2f1825296ff005c5bf4b87810201fc0418c17079e27c41a28cd68adf28242b78b8696ff06e464949ed99b214fa2b7cc73144a314c2b74829803611822b7cdcf13fa2ffc4fc8c3b1402145437e8b7f13da28242d4882918e6289444986c31dea27c477680e90ade2384777889b182a0c9277ac6fd183f0d743e24c158f221bf444986c313fa30ec5008515141216a44f880e90ade238c44e87f507b60c9a5bfca091b9e27f42d48bff13f220a46398a25112628543b18c0d143a30ec37e8a010d86)) (q (ReplayFast.packedGroup 6 0x3dee7bd8b2e9efb1e346244f7b901e2c2a7bcc80b16693dde25685d29eeb067c28282bd1ee7004400a89289ee314140cf82bd00253dbe1f7810905b20d5c1f68c8506753d960098f649edb1d9c3b28c849ed7130c77f4f6985b20d646564f678ec6248a7b2c485090e00440204ced844219cc009876d19d93d8e00a80110026266a7a4c2d906b23d226bfc2231afe16327b0c17901b93d7e33986710079324e64980dd00d607ba7aec28f05953d6e28087f29eb3079418540299cf230a421986030c0a18040ed80289eaf14543d988d49eab0ab41654f5389be3d4c20c841502ea0dec038828d196e0e9a7a9c4df052601c44c782ab05953d461bc8415082e0b240ba80709e9f1ca439281c904e93d361fa87f49e97034c1844f4984360cea7a3c5fb0bad3d161e683cb00e13a566338e9502ee13740384f438a4e2d942f38151097601c262bc897108a198462b4f418f423cfe39689a913f93cf6299853512353cee01386550b921c32631c5b918c53ce63d587af151d3cde3f287e31e6b184c6e64f338dfa1f12798c1df0d3535b63628d6d0d8d3ca67948aea9e5b14947968aeb10162b7a797c76b15c93cb66ab852515c93cae32387fa9e53355c57241e18f4a07841ea830c9e4f1dbc3fa4f258442084c3874f238752065c0ad43bb877a0eec03848278df2209a790c3c9078e01c278fc7e70fc60f240d34f1d87ca0cda755c7f50fee0adc282801093db03344f6405f80be3aaa748c05f1d213a7602f8e9c8787017c1e14e9980be3a6274fc05f1d3d002e02f800a9c5f017c7174dcd80be37320d3c05f034d36ee02f8dba96df017c5b74d5780be355a3c3c05f0f0d22ce02f88b2993b017c64e4da780be369a5b5c05f16d5367602f8d9c9103017c4404d7f80be35fa64fc05f193d352e02f8d4a9a4b017c692474d80be1d32009c05f0025004602f8010802b017c00a4d3780be34da64bc05f192d22ae02f88aa92d3017c4b4481f80be207a436c05f10d9012e02f804a809b017c0264b9980be2e62038c05f00e12d5602f8b5496ef017c5bb4d0987520e8c0cb8d089e3711fc3644f1980be026c0088015002601043644f1780be183430480709e2b14743118bbe8b7714942dd855a9e271e94294852b0616077401e4f1181ae05cc0ba8e610f4a1562617c59f185d3c3e1b28d829e1b017c6e687e5052e0c326eec05f002a3772785c7f5176e0cfa784c05f192e1d42783c4dd09be1572782c7b917522d5c774879b06493c0e545820116013c0629881028783017c1e04efd85320a5c1874efb81a60db46824ef580be2d543934eef80be0f241e3839300e221b425d85ea9bbf017c00a8dde97df017c19d86c717de1b12696cc531631229e27f852d0bde21f42f384ef82de34b2140c2811012202c5824281960e203459541638152040a08dc34304021ee436a865b03b21a0c47b890117522d5c07886e91dba1ac41908325023608dc17982f709de062c140816300fa229a683c7a30d8e341c739c2bb044934f6172801717720d7405489c09913201c58449658b322efa3c9c6090bd91e2e3c58b350fa22bf23c5c7cf0faa2bea121cb2d0f9e2cba0bfc05f1d162ed439e87e116aa1d140b7817902fe0b6c77783a9061a09cc1b581ee82ff017c77a8e8b1de234f45588bb51de61cf45528b550c2a05e43f084df0e5e1e4c3c5817f003619dc16e8d15061a31740e681bb03ba310452584c50dce1cb434087570ed61d8c47b890f154e2ea477e84030d5a0804540417f9dea3a2c7788d3d156205fc102c76b191105fe02f8ef51d162ed45aa8aa31de234f45588ef30e7a05e43a287e102fe1fd43f9819f121e13f46958b59101e2ab20bfc05f1dea3a2c5da8b550c2a2a745518ef11a7a2ac477d8ef30e7a2a94550817502f21d143f0872f0be21e543ab87690ec6243c5538bb1153605fc7398a9e82ff2a9455386cf02fe3bec4b289f30c46090c201819b0409090e5528aa70d9e05fc77d896513e61fdc0ce8243040b2a041028a2d06da330c682424385b20cfc18683090486089a102c7930f2a22f423784710f161bd446d88df0aca1c6c2a086ad0182081277fc72b0e4a0adc13a4efd8fee34543218c5c9df7163c2d385a9155a1954516490f80be004c0088015121d3bd61e78ef49df31c9439486771def0ad413a4ef580be1f647458ef106fe1f941c38b6f0e8a05e40ba8ef315de203c57c836f083a0c3c682824f0f893bce55587d915ed3bc602f860f0c2237345b74e8b80be3a2c3f14eef80be0f145b787e702f20c220eac05f08ae075434b869b19fa137c14b80709ddb0de43e34ee984021b843584ee789f610ac2624edb8dfe1b1276cc0ff067d3b563b787fa9a5b06546964ecb8df21b121a6c34d14c90626201840119ad00b62eb85d3031200b2762c3f507e6335a40bc8170f7d3ae64068a708ec3196c1bc8a470dce1d82750c80114fd32360218c8c9cd3203453c4e37842a09626e3c4431b8d38d647389410fdd383e1b183369bd31dac53b47618f6e14541b1837b06f229945148a470402165c37a87610d59378e26184889b9f110c2368dc78da613c26e2c5150b262ec26e1ca6705ae29926c7c4d1098d36365558aa514962a9c4f98a81135e25b26b2caa503b2292a6aac5ef0bce05bc0ac4d2f80d6187a696c0b102b133e602f87f717de) (q (ReplayFast.packedGroup 6 0x4f47bd81971f7a18f41f98ffc9f7b3eec7bd81971fa6149c2f384cf084a3ef27ddc7e31f7604f47f88c8880cf1bfc033500b80220072804c5a515bd39b649f89299cda24a2803c53312453fc65ba8fdf20023ff27ddc3e7027a3fc43f18fbaa00b0b6442a4805900a2c12801cb2f1616203c5994fbb96ea3f7c6448b75200227747dd50018c7a179c7ffc5330a6a02227ddcfbb1ff9277600a801113ba11827fec0151ff700444914ff18fc63fc27fccb290fae2aa27d7c7a91f5e2cca7fbc7a9163a1ec45994ff187e63f1a7e9c0ab1fa53ebe3d98ae89a5334a45934dfd8a6614d40434c899f8a2cd46448b2c8d07126c211845e827b3ebc09e86831fe637f27f6c7fd15321ee45904faf827a1a0c7f98013055e0ad415e8fed0cda1a543938ff112123dec7d7816d02d21fa47d387c108393fd658d8a5d15822a4c51f83b515cd3fce0cf819716c90cc619887c69fe3149c00b85591fa63dea7f7c7a90f6a2a527f6cfed0cee3f2a7f6c08b0d06149c00d80171ef605647e9806d1f7b1c7422e4683827a006c3418fbd0cda1a547f58fed002605540cf85eb121212ec139845b0e4e1be43bc4fed85ce0ae413781ca9fd70ff41ff80129f7b1a0c09e8b751f7a067c6fe4fe99a062c9a7f2c7a10fd20e4c2f64fbd8bd605546fec3e7002530667de8c188d07006c00b86830f421a2c2308b7500da37f42f34683827a3f9434187031f693f9e68887d7155d3f2e15e82b50e4d1a0e09e8fe50936127c00d843708c22dd47ef806d1f5e01bc00b801302b20af43928fe70bda14b450886830e122eb40fa46838fc630dc0e686cd1f960fb43414fcb9a2230667e58b348ffb1ec43da8a8e8d071c2c56981dd0d062c5458b87fd16251a0e652868311ee306453b8c6b10763f2428a880315d13f9e1f980129fcb006c22f845b0cda1a5403684cf1f5f3ebc7efc19f032e17aa7d7c017002604240ac82b50bda1e940e544a188061004009413d894204f47d7849f011a149c00b8e630ab23f4e0b581589f5f3ebc09e8fd30cda11647f28fdf09fa14143928fc69fbf149c6798fc69fa70234250813d0036005c22e806d02b2398a750cea114e13ebe09e85270c7a3eba38ec49f0ab108ce168823289670ecc38e42798d96070c3d3413d80363f4c336869504f212cc7038fb481bf04ec09e817101bd3f6e3d48fdb15d13f2656a851515cd3c0e7818a549f6f14b42c242799fa61a5433684a1011a006c00b8fdf04f2381c03681590bd614143928fc884f312847e9808d011e3f7c20286950cda3edc282872504f211547d38fe5903e1fa27f1cf451fc30d5c1834f25953e145454e427985c6006c22d8f2504f13ede04680170bd605640b68fb684f3072c03782789fbf3f4c34a866d0942023400d80171f760564036816d0fd23f767038fa69fb71ea43db8b1c9fa71284047808d0036005c2308b7508be01b424f81591f7610145f18fb49f7718f42f54ca59f7632945764fcb8f9e2c9a7bcc36d1cc12e4660c8b91166220145844c1996163de45994b918ffa20045834005861a001406e44a185ce3f2c2938b911f96398c1c987e907d6128427e8a0d1f8d12861738fb51f96149c731839302a20e7c00d80170bce12cc27d845d00e2318c24f84a10ab230647e94fd9962a276c50f8b1f14c22a5c53e811b859e046a7ebcb3515d618a45844fd5965e2b9c3148b049fa7023414d840d08220f944ae8eb301b53f3633987a69f973ed41f5801b1f9a1c0c22d84cf1f953f462368abe9f9f2c6c2368ac09f9b0fac5ba8fcb941a3f267e287e3164d32963d88ca4986f30dc5874fc7964e3f167e08b2f1f8720045824fc18ffe3efe4068b0a9f7b1f3c5944fbb8f6e32927dccae90c522c1a7dbc7e91f4d3ed63f18fa69f670c1c186837101b93ec611c8fa69f5f179c7d6c4ff0fe53eae7d58fad146216745664fad8b22165c51b4fab95be2b242d48a329f533ea43dd87b915c53ea654387b7151d3e9e1408b2d1662203c5844fa58f522a543dd8ae89f470d041a3833b1cdd17ee58f85fb15e53e86036806f07b1132e26581ce9d9f14cc7674f9f83d20dac1874f7380263dca7cec2c707da106a4a5c86d07a218444a583e502aa3e6e20a841906c206ba04fc8db112a027a7bdc5271cc624242f64da78c16149c6d387e30e7a069c0b681771cc617b4484855c9e97306c29f851715b9133622384a5099a10d279cc0711e8a3d2a71bc1dd1c6d3c2e26d8f449a8b1e9c16e82df0081329e3d1830a8f5f079c18745bb81ae16ea3d5c6670df61b120a1c1431a891ea63d787ab0f522a6479c8f0b0f5e1eac65387a915323ce432186411cde0fcc23a87ab1ef53e1e15c82248f5b190c3d64f7b8f5e2a42785cc7915211eb6320809a8f571eb43d58d2c904f199c4134d2d9f0e2b9a3d5c7ab1ef633b642e86410c8633b407f82e5002210047854ced92ce2174321876f0ec634dc67689228f571eac42e8f7a8f573dec3d587ad15c619043218d2d10b53e663f18f978fce0f4c0d34f9581fa3e4e1b0833c9f2306bc20d4f8f809a094a7c6c401080600527c5c55b19fa036a7c4c21706792cf6380847b16793c6e3b68f1a9f0f203c56f4f85880603e419e4f83890a01027bac01512453dc67b88f749ecb121c1f783ed1ec93dee3d48f7a9f030f941d24f7f81fe3d7a0efc1df173d) (ReplayFast.packedGroup 6 0xf24059c27b04ce1a2c7e58695027a136c48381890166381c293860d0a9e3c5c3d383f1175a0fd45b88494920f176c3f88724902f0c1c18782df01b902ce09e827b03123dc4059449585d631ec4258010831314cc24a40b381662cdc13d82670d163f2c34a813d09b617c421b86cd005e1be43838fdb120e2fa43d285350bbe1c943b4818904520fd47628013102d0626201818909422edc40bcc851ec637747d1881713252fa67e584db07ea22ac30f816f0bde13047084907920e1e942ef8fbb0e56187c038828b070d241e3d38d1505be2fa2206c7a71a2a0b7c04240b384f6099c3458fcb027a14b43d38495081a153c78b8587033602cc5b8803c892b00642618906881b00bc727849b1f6d09ee133827b11563f1a1e4c26711562e421c8cb2b100e2c1a13dc26704f611442258423003600641c8819f027a176434a868b09b617c421b86cd0c721fc431e87a71f1a042417586cb0016187c0bc817b061e3e9c382837515a63eac5728c1b092a234a13dc13d0792182c7e3813d07923c5c305854f04ce0e440cf86950c7a3e9c3e383f3080e1034009827a9fc718dc0094fdd85ba0b7c680493191563e9a1c8c13d07220064299893086b70c34183835b01b93eee0bc817b06190e4609e83c907223822679c08d19e50e4609e83c90c1a099c293868b10121e9c63d83909f5b2a7c0748a2c9d833d147cf43c984ce1a5434583c9027933c616c8fe2879322ac1e44817902e306a1e4c4db1fb90e462f78fad1211099e09e83c90722067c2ed826719e22d1c75ec505002933c61e4813d0722176c133819f19e23c5c5b8860b1912182c0cf863d1f7533c626d89451d82006c50e8014872304f475e860b072232225b8c26b002619dc6784391827a0f241c88ebd0892182c1fa83f30fe61da45b84fbba05630327b8c60b1f4d3af65ba8945003214cc4834e11981a004471e880b1bb90e4626d84631c261174293860d0bde00641c849299e8a0c221e4c13d079224a4704c60b191133ce0478404925304f41e4860b1252067c31e83f3187b00545b8c011181a004c77c4b53802a004c7fd49ed8cb21b2c61b49298792149c09e8929003224c6212890692530f242938809027a182c30684db08ba1c744948fa70dfa1fcc27f85ef01720562494c80912120044483c3930bdd20260468197121217ba38ec2bd0fe50f26440813d16ea25147e38019072614cc2f7819f0c7a0fcc00a439382de0e460cb8158827b04f47dd871d07261a2c7e58391101211442938ff312520f24811808917221bdc3bc89070e4d24a629383c90fe22dc439343c98a4e2d941ce82348723379c1e383c9072201c4267872a90130e4c70888090e062e42404c8090e3a3eec1c9868b1f9638447de8b530a0a30f45c848099c223eec1c9868b0d2a1c7476788090976381c5c84907873608d23e7c3c106190e4e38e8cf30a4e1f3c3f483c707920e4c70480708f9f38446798ff30e3a24a449890231f7604f436687cf089239b23e7cff32046188429383db1c262d4c2f687570a0a3dc41cf8015181a1f3c395892117221964337885b0f621fbc4a18907063e405c7b14931925233cc7f985270e3a3eec09e808f057a0ff41fb893116a6384c24f849b13da15640b18bc30c9924a66798ff30e3a3eec09e8ecf16d22d94043808907261fa460689291c230fac38e4cf38e3a3eec09e8b751fbe3afc404893116a61fc4282801519e63f9439583910fd133ce22f808917221bf43bc4b538e4a1ca43d0839f0bd924c615e8b47010d20262f385eb0f420e7c395471d8fc61c744048451027a3fcc7dd868b1f9624c450e8011127e20247f98fbb0e3a1a2c7e5813d08a224c450e902a9263149c7e58b6516a605640b687e9127e2d4c2f384c11df120267dd871d0d163f2c09e8931033e287400a801113ba1c0c00e88090fc63032404c19f002220246ee49838a5a4032498cfbb0e3a1a2c7e5813d1d9e2774381898316a61f8c4984b538a6a33cc0084983832e021429a85e8926324fc4c1893093bb3ef4812845a8e3b1f8c813813d1f7627747f9852720522d4c00c80111cc614147e9871d1c212d4e813813d1f7627747f98b530a4e3af424f8449201a344a75ece130bda0564036806b1d7a3bfa5a9d027027a3eec4ee8ff30a4e2d4c606813d1f7627747f990270a4e2d4c816c0152057004477cce7d1c7938467088ef908b940a629385e70bd2384c7e9871ca04f04f47dd89dd1fe6149c04782bd04ce2d1c7088087093e126c2ac8fd301522d945e183f30c9927765ba8fdf04ce27747ff85e7143a14147608ef980de3be24eecb7513ba00542f684610f4240960378efe84cf0af41338ef8a00f2da48038b69202a179a811c01109fa3afe29a8ebe9f771f8c7dd502196321d645914495904a2afc52d8b1915ca125451e4fbb9f763f1a80fc58d0b0a17044f2501d861e3f4c2f64fef8f523fbc59950198eee208a7dec4cf084a116a7ddcfbb027a0fcc345901d1f793ff67a2830c9f7b40647de863d1ff912562368494a03b14cc80dc5351245406604689091fbd3ef63d385e90bce02dc80a4fbb9f763ef47bd83930fd20fac7e350178b72340280ac909084a02227dec7e31f7a32226b2cd6514cd404e54c834714fd404623684f0a01f0d1c548500d8c6e00540088d009fe3108c2444fbd9f76)))) (q (q (ReplayFast.packedGroup 6 0x1405984370f421e9429385351f6a13c40a5845f16ea1c242b88a0d2056247c01f803d123200c44578089010a3cf400e8917067e39bc4b6811a8ae31f8c6448fb50a4e052c22f870908c201bc2788005016610dc3f181f50a4e14d429687a50f421b342b889d88297149c7da84f10a6a14b43d287a1013e02cc21b86cd0e0a1c0c7de8683141a1c944c9803f124200f479e899b003a245c3ab8593067e11b43db89371d261434100814a8d071f8c7da852709e202cc80d8fc70d2a1e943d085718fee1fd431e8d310ee913c637b86fd08bd139647f8bf5202d133e5a38a608967021c044808520310f068298ad484cf40f4543423984e60eaa002c09f01660b6c002823909b6155478b83c109ca099a11cc0050a4e027c16d80b3086e1b3411c84cf096615c424f85530b721f04709845d1c120c2c3d38ebf1bde01bc0df81ef1242021c48c893f0112266c68986ff10b61edc3fa801d08da1d5c39884f08ae3027c002852705b6156406885710f4e3f3433789228ae3133c04f80050472149c25980b30ab21a0c7048e1319121884293855901a23ac411c82db0d9a32ec31e87a71b1a2d744908919127e24dc48d891d133625dc2d9846d0ae2236c47c8e2b00392d760df895c8d07036425982db08a60f0403883a30f4e09a4136867889670b6c13dc68b0f4d062616d87a6800b027c059800509b6251401783c11206055c0c44005813e02cc259827b093e117c75f845b00da1a54002427b813e02cc2598ebf047210dc3668dc108c2117c341806d099e1bf45ae8e6d04f627625aec3b905b60e8c0dd903093b3264c48d8919003a24fc49b899b0cb61cc42c88b5d13b13e8e23a8b909b83027c34a895d099d36361ef835d1b823f92002c2db07720012267cfb1013d062634a82db08aa0f0413383a312061dc4136818889670b6c2678b7507821a541d1890304ce055c3b8826d04d2405204fc4b31f46027a68cc3dd151531260478d1893bb088c19b4931971a312444a46b5a06a3a9a259c09f1b4e027c4988703005e1f8a04fc09f191112565238bcf14c9027e49880b3092a027c37b86fd1c26117422f806d09b6149c63d87a70d6a1fd224ac93116d61f8c3f284db128a21b414a868b1c0d027e0598931086e1b344ee8527092a415424f849b0e1209ec3e38d5d06820dbc1b187f718d618842598b1516122c7c5308aeb14fa2a5c04f8a42896731ac2598cd19b1a299a259ccd109662c6a668c4b3162229745828ae714f22a4c51f809f8cb60764100859d19a2312404f44b3901a2bfc52a8a7115161cc425950558a4e384c22e8e0900da1e4c31f863d1a3a1f3c61f80b8892b24c44ee852701661a2c34a87050e0611643d38d5d0fee1fd4310863f0c7218f482a849517c6415c78b85db20b22c9c82dcff51f4320345814495892a1f047d08c7b19be17b27facac1160a2b9c53c85991fe94166815826b00220baa82bc5270ab23edc056896f05d61dac0095055975a0dbc7a28553061d3e863e087f70fea25bc31f863d0ed6412c008801305d52776059893113ba118422f806d00de127c3848bad0fee1fd47d0863f1196105420c837b035d402628a85910c9d277649880b30d161a543818e07005e3ef40368c7b0f4e1fdc3fa863f0c7a37f44ee87749aef35dc55a90091591414e5968603160940c6186830706ea037263dc7a50bda37bc63d4931926240c2828c565183532ee13d8cbb0a06122a637cb1f15d62cb45848c6f1589413e07c8c84a09b14546ea504b8136321419e50498a02122a058c0b10079411e5578aa30c062a726e0c19d1b813ee67dc8b329b8306542f5497f9b822b6a162c4c112fd0a6e162829a90d300f401f886886b30b641ac8306a08b2edc19e49098bd217b431e8908a0872c0418f8ab8a0832b8c37a8a3aa07340e4572503f8cc2073a0a5c14b0d65337e0b68cdea07b2a0c5df8a8ea02f2c9c5728b0313b22b4a10ec7a5043a0cfa6fec7a51a6237f26c3c1771b0d27767de89dd2056004a4b7c909202e25ba81dc2d7152940e637a8a3ca06f208c50889d4a06b02a401e5033901e2c0a818cfa31f4d40be1b5830aa0571c9415b872a86a70d1c1a98a2a9c571cc4715502783ce0c1a812c2c70829405e27f8908827b04f47bd85590c7e3f4a806c419082a0db468b426b8cee09ac3954fb78bce3edc2f64dc395d62c7c5df8ac498d731ac6e14fe586720cdc01e821d19093ede0cc8fd29f4720243f14ebd960e29042d48ad6938b2abc1ee8a96801b04fc4e2800c9c13384c22e84db0bcd2d1e0ec8a7c9013182c4a247cf802205621e4ccb7083104f62f39029011a2422059c0b307922d1c29987cf0852109409e8e090c1620246444e1186de0c22704c0b307922d1c29987cf0852109409e84db101238240358e8d0c3d38264368c88879304f426d83c90166384434586951c12381a727c0131245384609e84db01661184704c60b07d63222404c5331c1220225a3c429084a14cc3958fcb168e0e7c2f7819f1d790f2609e80b3120e0f22704c3fd0c7a00525f4ca8d068e29ca5b8c26d0e55241e746886c901317bc1ce87a687930f245c847cf833e20221e4c3eb016509ee31c8fb684cf0b6c3e7418984d2248a059c13d09b6099c345869504f63f2c05981890792382470341898036062450e819f002912562a78e4e8793) (ReplayFast.packedGroup 6 0x229a767cecf1726130c767900f1ed5422e6dd907c9d0b00440098e85123142261b581dd061d24a61b58928a0a73f248298a92a10f0fcc1fa8c0ca0530b242095003a052400a842caaf15b22bac54b851505ae20ea841c06d09be304276bc3ff010a14d476b508180263dd283fccd70766243a150c7d3054100ae5b2802b032e3f4a83ec6691f961c9c4f8869c9d770b5c1d98ebaa0a70b5c47349d1924a2d5c495871b124e1ea41a5820105ae2742507ca0f20a627da83dc013002a246283cc3fb0fed41de83b8aba9a3b177468e5077961a2b3c1628ae0a0eb10043fa50738c72066c0cb85ef16da39f2838c37708351d361fe874d010d400e29385e91fa6157208dc6750986046a772c06b1dc93ede31c87f2936b0fd431f87f8900b14cc4da4391a00620141c84dcd8c16149c3f387e3078a373426e84d31f6e00aa141c65b050541be5aa86110b6b2ddc3f3428397460a0c33f45af8b6a16bc566506790da0b2420a4fdd868e2a4a7bcc36b079e183c43681e70592417c678830705ba08ac785c2b90829205e1b583cf0c1621b430881e7102d3bc67788e8a8a17149c75880d70a16419c78b46078b7e16ec30384491fb923ae3ff8b048c0f16ec7588f0b1ef1017602e88eb0c0d41b613981caa0d705c40b98308996732cc56a506995ce1ffc5754eb18b8a3ac2833cefd0009419617383a89b3f067c6cf4c118bce30442f54327913a0c9a831c5151509418600a8e3c8a7723e418d853b11cd417e1b581e704a5417661c84f0a0b3149c2ab505795460b44538456f85c615ba82ac25f071d414e04c809313fe11b424b49bd839a26f27b5c01b0cea3daa811c9930c0624da3a6c67705ce1d3276bc2e91dad3d0e78b8f42a03b00446ef4e3f8fae38fa4dac6751369406e01c80370d612e061448b808e77111439d867ea02f3dbc19c501581a200aa807c5ef02de36ea285c5c50a151ad616c869d061619ac33686b49d3b1a4c39f8e9c9fcb034c187450b8a4e142a5b6c58d093a161a18ec59f08da0c745b64fd994d60d1c5424ee58a4e036477242a187660b441c541ff83fe0a827e8c69100093ed61a7811c9f630ecc5544f8185c23e027c9cf1716c93e3e562846d15d53cf61ce84bd0bdd3b1e1748ec69dcb3c5c2ae4ed782ae2da472583a50bde3c5c0bd84d10c3d3a6e1b68f389bbb00446ee4e9385c23a6a73ec9f90b19024600a8c85012138ae1f28f929a5f155c2ae80d70b9d34767258f16972701bc697490392060ea415a827687130d0c167820107112d1e1b789c0933714cc00a81550bdd246e3d48b1d0f722a5209ed021165102ce7e886b2800b001405987f7027924260f3830a83e3196c18f409f8dee1bf42314005800a136c5a3809f016604f448484630e1207c2484c13d016600145a384db013e1c140f8c88103e1179656f8a711ca228da0f8c61f00d605d40bd85e4827b2204644409f968e001426d80b30c1604f404f8639191104f637b86fd08ba2424644409f800a3c5c306854f168e177426d80b30f8e04f46ae83791a661c34224809f09260eec0f845d985161caa249c3bb074d04f60028f1701662d1c2ee85d90c421bdc13d8451013e04f41748937003a266c48d849312452d1e4408fa6921318f431f8f270029201640188048d070f1c5c9435b85b20d6a0f8c287083104f61738269075500160028533084a1f8c09e85e682d32d1c53e413d800a1094214811b1f6a14cc00c80b303e238ac484863f1a3a387403581690d0604f438485e58832232c3fa413d921234740368463027a1f042f246838c7e14cc48480191a3a01b4212801b0d2a09ec34183630bc91a0e34182ea9c570014212842902363f1a341c36f1e8a4072272c6370c76005214dc5050eed07c600284250852046c7da8533016610dc36685ed1bde0544644863d0c72005434188ff1e4e3fa461b829b03e21c246bb8b271976139433f4cbb95fe20345884b47958a2b645308b1516120be452142659fa222f20f8c683003607c4386844704c90a6e224844d1aba1c341dd8cb7053523fe16d83b906de0aae1d182ab08291a0e34a844f04cb0eec13280708bcb337c68e445f9b0e3b9214dc2c708310996132829a858b14545df41bfa01e29da08dc5331bde0b148158014800b02cc3f180050fee3222002c09f1f6a1f8c08d837f000a02cc21b86210bca366475f8def0d0618f431c87f5176e248c1738fcd002609ec13783a30f4e0eec0df845f093e1c2422987c717c60dec7ec8723101a270c5038a7114aa2a2c580896d15fd1c8e53c8b0515ce2b541e08a931cf228fa22fccbb08bd1a0e3f18c888bcb02cc04f8b470bca1a0c49b8e7d127d1796059809f168e1c8c2f288fe9b832ca46c6cb03197f201c5914cbb8e1a357416383791f1d2dd6572843314791c8e059809f168e1c8c47fcebf1cd91c8e5ba80b3013e2d1c7da811b09fa1c8c70986fd11fe1e9a5bac0b3013e2d1c7da811b0d161bdc16288ff04692d761d0872a89271edc21b86cd0d161c14381823511f6245c4908e9b0a1a16642368201092622e45d486850d621e644b245e58bca0e941748e6c968f28342f282388e471e8c2f2872293b30b9c65f48ff85d20e540438ed684730b9c11c46838c7e0ba40ab88a9204515c60aa83aa89e30ba43d3433f85ce3f320a5c5010a0a1b2a08dc09f06fe)) (q (ReplayFast.packedGroup 6 0x37543848fdf19f238f66358fdf00ba38f27efcaab165e2c6c56a8b110fae196c7ab4dd5805637646ea8b1a9ef321b4308860f06ce207c1649067083a0fbc0d7405d8cb632943ed85d11b3a3fe453b813d00ba2ac45768ac712fe0b440f8405d9992201c4bc8a071572017456f46a78d4e37640154e3d962e201c57f4dd99b3a373e581880716511a9e5f890991c7a1c2456a8b1114f22c6c32d8aab165e1f5c1688ac108864264188802b0d9a17447ab85610a5a37640638c9d0be21a9c4698b8f1b9e19fa7abcac1160a16945978ae71faa3f3c7ab4e3d963642646ea870d1c2b16f45f14e099c4214fa6eacbf1005632945558b2f162229e452e8fc90fae196c168883b11ee31146e7c72f11013716221864e97e300ac84c813317e133e65908817900e2c02099c3731102044c40b8f7910da19540998efc98ef3f7c6084bf1a13200ac498c88106de227c1e7811310da3cec14b8efd12620c1a344c70506ba1a2463b4931815a037248ac80d160100ae0158899963e102e5f88b00863f0d0c1a78a2a8057322485a802b19123f446a29011101a1fdc3f9896907e60fd43b488051c7907c66ea831e80574264205802b1742318c67c8c888057322485a8cbb005642640f88709081632242e189310e6242b466887d3208631ac32d90990d9a35743e387f70fe60d041ed8dcf0eae17c424a83b3122a1f7c5248a271272225c4cb44959f5231ac5238a65092a226470a49318cb6149c3668aab15ce297453c81d905a221746ae87c70fee2a4c51f834107b624c20f8cc89216a32ec6e290990816322401590ad1f52405436681f09b9f3fcc80141f1901a1fdc3f98d5d15162ae453883db0eae07c451b4dc5a132102c644802b0d9a2b9c5888ac114f2217454987b71aba1fdc3f98a3f07b61d5c0f8c997113207c2205d0991912102c2968dc5181f14b4839440b805642b46448dcf216a382484c870919a23ea463586cd08161cc460787f30eae1cc432d87091f521b343e9901f208729b45288ebb150d407e28a88e7120a1ab4772c80d1e05303e54e8a6b149e3aec542440b8cb62aac3e98c0f0815373e3668dcf162a0a1456c4dcf9912373c704d0b1161d373e8568fa9191200ac36687f30eae38243988ee5153e2a746e78a9a9dcb1b340158c89215a3ea463587d30fe61d5c704865b215e2b4c7729015901a2b7a772c51511ce241440690429cdb004448c4e098cb62aac5738fc9158229e43e987b703e20b446ea49f98a5a17a42f389f9203d329e15c822a92132c443ac8b168d1b137c3aa462795b62bb44108a448057189c3468fd1191200ac84c836f0c4e3c5c346909903d6182470446498cda192235ac1eb194e3bf434e468d8c4e426435a870906e61a344848e6d005700ac3fb4e6d8c4e1ad484c83730c123c5c0f38e098f8e3d142a8830e9213149c484468d8d6a189c6e0909906e61c24293868d1213384c70480050bce11343aa85551df91a3684c8709214a0dcc2938ee51cda1a3480a82df01a2242478b4e6d900a056424646b58c4e426438685c317591a3668a8e6c8d131a3434486b48c4f322431390b59bbe2c9a313c6271a8b3e8459146278c4e19a48568c8921321c0c85a852d21363b3c3d385c11a8a10345a1887ca16b322484c86270e063f4480887f30ed61da42468805101a1fdc1fa8e3ca02325a43fb87f3100a0fd41f987692017004c805406385ba018a79cc0711e72034c0d687a505be04dc206810a8c4f189c644852d2132404438490738fee05943f9907318820af404850118a5a42643868dc58b7a2db4637ccf90b092e1e2218ac680bb14543db84430b2607c480889050e6a1ccc02e46279b8a42d4593428596122bac2c885150f6e196c5968a1f13b62644562844308da14346118c6f190e189c31588bb117223e45d48ba50cfe07c41428b86a16b37146448ddf8fee1fcc3b490869b8b377c5548ddf161e426485a87091912377c7f48dc510ba1fcc7d4875715a6203455c8dcf15bd37165738ad515820f046e250b59912377c69486cd186e21743f98fa90eae3e84205ca5d1526414c20550b3959a203456a4ddfa132377c3848c89215e32ea858c7f70fe60fcc1fa876920f7004483d50af8fee1fcc1f983f50ed200440098f63002a3a1481189211b8a264a6efcddf209b2aac4068aa29bbf32ec3e9870d2132196c64490ad1f521b341b789690f8e1fdc3f9849f07e60fd43ab8769100a004473780131ec6377c16b8bcf209a264a856c85d191142ae3f68c88a1532c844008b00a14f2004590400d81ae0dd42e3800ca14b16e484d4327993203a41a4832711c5428e4708862a143066c20b49bd8886138c166883b11ee23345d289bd0a85138e2218309060e02f40e684e2a13f06e401f509594aa2b7c5668a8b08da145484a509b8a5a426c2c3405d8aca017460d509d8032040a02ec05d0a85426e2c289f909dd426684c8d9d1f4d26861fa8013002200544d05099964a424e8198b2282cb1fcc84987f680bb059402e49b59ed626d284bc34314f5425616b8dd51dd1424e4538c2089df179c27785ee8bbf0d24192426b90da177c3a2826aa1230fcc1fa8ddc83c71d240f1869c898f13fc263508f95ca2e3451e4159811a006425e81590bdd42365458a8514ca2f5c515500f94e6196c53a4f6b811a022c3ba48a78a06) (q (ReplayFast.packedGroup 6 0x3c567d58f151e5f2b7c575880d15cd3c5678a8c17981a421c60b87f49e2b145416883b30fa6239c3cf88db0dd236840708f15146e418437a8bbd1516146c52a4f1585a214543e9883b119a180c726880d147d3c3676783f30fea1dac5694f099c9a2912782ca450dea2a62767c011002a3b3a660c5c900921c2427b864d033a064c6604efb80220054009892083032c445608443058a26740c088da9dd33cbc3fa4dd18866374473c4ed986fa32d2767c013132519fe1b3820d0b961f1a106c7090419060647c81810cfd3b2e00c801b05d53a9626c8510843b004c17184a1043a1e9a28fc51f08de23526dcc0270c0b36e47d340c9819218142a04e958192150236ec73503b62e8a18ec6dd063913be28a84ee930718ec4c147e18fc2331a1e6c3cd1d2930963d48c249d23145c7484e3d901238f26d3c2e51db134966d38d2498af1d8c7db866f08ea0f8c3f9864302121b2c41182b50e5a3f2c2698ee6830b1b540c24029868a00a2616c7bb18ad1d861b7876083e31edc0f849d18dbe274218ec7bb063913be2d284ee8d1330b434443278f760c9a750c80920cd02ce3db80b285570f9c155490385b6240a13cc67304f11f863f08f529d3f01bc7864e9984023c1274ac06b1df5380e3708e029c8f0b6c7234e85802a3a1247fc3e711fd2f3e3dc8bce803f16b400f4c258b563092748c7d11e8d39f63dc8ee89a0f006c6834c2f8f5230ba6becd251af924b63d4892c8c0f149430342c58b260b123a6c76b0e993946164905e827b1a8409e42338fa608ca71ec2991d29300e3398c029c73199c7654dfd86be3e726efc4df1e1137262cc8f148f27149c3c94d6f8f6a35ba3dfc7a90f7d078e33681e29ad7182c82c4cf98f4237f264ec3572009304616e8f5897b315547524835884a38e2404c2991d21056641a88331692056440846a786ee2f62101c73d1b9105663ae82030d59009e0ac8d9d004d0176404805d0d4e38f2404c80914f12246334873d0d2e224434c4b6d9f563f245738a3f1faa35aa4fcd041151d2716269874e90132aac1688fde87272b6c4048b2e812317043e44027805622d40ac8027115605640158c9d0f861f143f187e7053214cc2968ca10e9e2e5426e84d918220234247837b06f23a62013c159115602440158393004e31ac1bd85a30f9a2ca458185c9100e3f7a02eccd900b9202658b8aed16422c2c4bf84ef158d0e4e0ac802b072621bc49843938be202440ac802b18d6202458183930f8616f4475cceb11d6201c4a2cb1114f228fc56082f914b923ae67c8b16901321b44408293052e183c40f837920ce2db412a439396522c0c53b880715aa2b9c51f8a931faa39e2048c1591b3a056401587c301221f143fb87f318423dac455888106f20dec4b4840709f213fc841804b0b961f9c25289450726202429985ee82b300ac3e189c506c60564475816506f20dbc296802b0b7a3f1c3348ecf13f21e9c5cf8b93037a07b20b2c02b0f8602463f981650fee31043b580909ae335c437086d914b935c656086db149933465d581e9181f097412c82c704552eae0f28e9e91d700ac5e6802b116a23ac85a8c8891d73224635815900561fdc3f987c30f8a33944b483f307ea0d041bd85cb17561da44754bab86f6012c635877514ee13e4252843715ca3ec41bd83412166394451e49918b9235c2475d07f002a3b147b180130022396c8118821132522467de8887a05627c43954495916a2a5a00fc34f003d0566015815910ba1fdc3f983db0eae22445578b1f15b22c546ef8b2d152e196c36787c50f860a1469481650f720b5c1a0836f06f2290c8428495099e221c614489182b21fcc3ab885d138a0d041b7837919a232ec475880d0e622c045388891151523ae58d8a791526297432d87b913921b545d58bce91233aec52a4285963e2cb436785c10b920a12353c6d91575024629685bd0122065c0cd8e7d0bdd189e58488eb161505a614a807082b300ac60789c506820de41b1837b1fda1a9c0ac8b0915fe2a8c5858a7114aa2a2c78189c907ba224469c415998d605643e185bd02d105660ac89910c06189a06ec0ab02d603726b2c37d0f91319632d8bc1888638224e2c02b0f8905a60b48159138a200455849c590023fcc7508b1714c62f04563462798d605644c886271e4a299c6b28bd31459264659a8aeb138a2642313cea110023fcc54c8a630686189a4c8cc6b1322276c50f8b15166a2a5c5308fd714fa196c7f3834318c93fce1d98ea082b3056456c4e438f8a0dec2e587c2981f00ac5e646a7a1522c7a0acc80115b500ae84c802b16d60564455802a89df11b42868c8682b342640ac84ef0e12303c6bb802b0fee1fcc4408d9d07ea1cbc61084ff0d4e420c2f88945072617bc2898b19161e2b4c5d88abe928b02e426341598e1a13bc01590990fee1fcc4408969113e36741fa8c2109fe13e4353886d0fc20a4c63b87c106f6012c25189450a66056263bc7c7083a17240d74bf18f8e04dc2e544c7803214d426385ee8d4f1fdc3f18ca118ed13be01588ab0d4e00ac84c8bf109de1c244fc909b0f821704026886d0c1e220440f82c9052e419c1298b6d883a33cc0c8810889df2fc4296909900561c345b685bd09de161421584fb1bab22046ce8e4299f329fc5638a6305f229125f8c6a717e231ac01590990d9a) (ReplayFast.packedGroup 6 0x135428849838e0a0dcc66849739ae22c6c52c86f31579252e1b38cb4920f17bc6c785e891ff0d9c3e548a98c6e18ec2be809b181520ae29685871056279408185ef0bd202346c74429894e10a45fc48998c6e18ec009898287ef0b841fb8c80881f031c207482b8a5a16142c3842b13ca17ba3b0c0fd1055118e26e84628e9b41bc483431382120cea132c03d007e0cea014c7bd00ba00a418983eb0fee20fc31e8264877b05cc0d7431380522bb48348d9d15c907d620e83e91a2d00ee7108bd680531ef402e802912ba0ee41b7803b07d61f1447f8415049e3d7201dc02902663222014c9730f7a017401d81f507d61fdc4da87f50c7a2edc3ba8bdb05620e7c189802916050c4e1bf8ad113f626dc6668a6b159e2b5456c8a4f12da2a12014c3eb0fee188458c83eb0fea1d5c1bf83bd06f61c8c1bd8591161e1d8436783130052180c7364029943e2a5c0148a42877b16441f587f50eae30dc3e287c7082a106c36683bd035e35cc2e48abe873f0fac1df89e90c1e0e4e7a887e083eb322401d8b0300762b4c3de805d13d222044368293129617c401d89730a2a164465f8a7f162e2a641c982cf03ea0d041bc837b041f298c5f38a4483eb27a4440886d05260efc44f841507d231da01dc9730f7a01746ce8ec507d61fdc1cf874d173a20fc4548d190c4207d444c801520c23b3c642820f0c0600444ce8e7900763bec72d837b0b92037a762cd9d191100a6167851512be236c18d802899f30dec2e549738f7a01747348973136a0fac3fb863d19f225cc4558b271d2720345914bdb86c62f6a736ca3d1cf22a424b9c8ab0f7a017473483eb0e9a20fc4b98899205a3032734c8ab19111bbe28a86ee91331d340098feb113137a61b98cb49acb01b403587509a5319a416d81e520d9346e34e80050d3134663a689731132216a107c09b002a32147378e93041d2f2e31e8bca9a17392c13b4cb385c20cda61fc46d1a3520fe31f83ff0fed0c4e41f8bdd0625302e1708c0a982f00e401a80371cbd241e48387e2973b0e7c3a68c0d07fe2262454c39f173a226483d874d8e9a0ba40ab88a89133055411c8898973b0ff47f583ff002a39b244cc08b0c7e226476b499b8e12359244cc4c313351d363b582710e9a19d4261872c873f18f44b984c10ed22e747ff90010bde2e4c346839f0e511ad633a8ed08c0b32cc56d42859e8a10720c0c7d30fae2cd202ec60500ba060468c889900ba060414286b51a3232225c4c0e91a151ad632d8d190f1a1964013863d0c7e3c3460b8bad004e18f431f836f0f8a1b3469482650b1e188465d8cb50e063f4402785cb091a33e4301880d16462a4c52e8ac11f9e201410082c511b6237c2b2871b180e1acc05e87570d6a1fd4845806d1e7124c683e87f4850b060468c8a711cd229f20fac63d0c7e3b1461f8cd68303009c0fa8b0114ea04cc58f8181214d07d66f48133191204cc01386210c7a18fc14281f4826722ac0998930850b34a41b787c5175a3c341328fa90d9a163c28a8285196a1c0c7a387d31f522e2484a8ab897131f4c4068b889e8f421c54b8a611b862b143fa820111be11b43ab871b0d5d2e267d49053152629745608fcf120a39f2142c5150b1e0a143e98f4715160b5c70e8b8911a90a1628a858f05093d1e3e98603101a3d1a694c36f07e238ec6ec904a850b421c6068a97162a1fd4142876b148634a470e4f478a2a1edc2c78b111526267470e8ac10b9228fa6f4ca7114f237a44038a7e9bd3009c31e863f1d8a335c6f487f49e2b0b347078c6a9dd30dcc6624e1d85ae428c37a4dd985761fd202ec05d0c090d961b28f889b23364458b4db98e121f0a660c7590fdd01766dc805d1a3233046444dcf986a265a660c63d0c7e330468cc8ab1b3a30da660cc3d07e61fd43b58a579a8a2c9a02ecdb900ba2c040c08b2114ae200458f4a579b3a2c620c0c63d0c7e216c1f98a570fe901766dc818100ba2bb4487cadf117b201c573405d8302017433fcaab154610164038ab080bb22f428a8181194a312431082d100ba101464488ab1b3a22047fc872f10722e3c6e78f571622330468c440585a214546528fab191222ac6ce88811ff21cbc473883911b62e3c6d080e1121e101433f8dd9162234666228a5c80bb22f40c08c490c420bb40cf819d0326243c1bd8c8911563674440889f0836105c1498809138a0b2c63d8cc119220172487c2d10a2a32947d58c891b3a3fe442288e71286236c4878b6d027a3c143f788071a31243e1b1867f1a9122f667581818c7a18fc0c08fa90f6e0d8c1f88be31ec61fd45db82b1066e0cf420d82e5025234320c0c63f0c7a06040fac90f07e61fd43b58aa8830318f431f8f0d0c4207d40c082659ec60fcc774418186f6145445e88ab0f8a1f1c36685c90302099470e906084cb0dec3e385c90b1e1f143668d9d07e61fd43ab82649c3b004400a80131df6308c48c48bd917a33e6830893387e61fd43b58b02917b14541bd85911266421c3e287c70fea1b342e48757117a11b456249338b2214541bd82d107661f4c301883b11aa20344998fcf0fbe26b474282051a0507d631f863d0c420bb478a8d9d113e34cc0fa90610eea1fd41f88f471ec507d64408d9d11560fcc3fa82b1083610641bc881f07a220240fa84d319f202e62f680b91c393d1e72d8dd11cdd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x248c25e8a5921020fcc3fb86391d921fd4158875706020e7c293866b12fa176c425cbcd13890e7e1cf8c9e897b02dc67f86750cee355c49f8089040a248c5c940b79246149c3d380b7002e0b9c25e80130c7a131e3f984ff1aa912f649180b7097a149c3d382e716d606f416e82e3002e35741f987f506021d5c15884c7000a1f0c2e189c50d321a6c6b2896f0a9e31ea263cd8701b512f61028bcb002502de29387a7124612f405b884b142218f473187f30c12131a508c527124612f43d380b710960ba45b580ad1be233ec6ae801107e61fd41808757056200143e185c3138a36142a78f7a800b149c5088fd10e960012508c55d0ab6345c5fd484b840a004431e884a897b248c2938a110c7a022425e8e871aa928464918d5d14b228446ab8205002a3be46064b93901a41825b4c09d08da1e6464c4b638b3a1b6c61f4a59924621741f883630c721fd468690449423248c6ae8a111eea0c061bc83f306020b1c3fb841b02e634ca508c5270f4e248c6ae8f7507e6021c3fb87f50c721d5c158897d091a176c5e682eb073e27142288d84938b25cc61b8b0f1fd2296c58c8a91179e29dc48288f91889176e293870d14023f442ed855d0aae361c3e08f9092fb357422485c3175a3e2a4a0c3f106c6352204ec46d0f6e08041a480e9013a39f2491c63f191d24763b38e8891d71224402445b973e36140f6806f08b5220610d836717de32b241fca9b15561bcc525476f8fc210ac402409f804e027c002457199262702134c151107e054401382690c7218f42b886fd0ede23ac440476f8036004c244876f142122060a88269004e18f4440801510d3026c0208a09124515c60a882690c7a009c2b8886911d7220400845718ce60b9c0098feb0ede15c2434c15104d218f4013886911031dbc6454869802a23cc4a2426982a2009c43482690706004a134c027110223cc440802702a221a413480151ece208a440c02702a221a41c1801090d30ff476a4269804e0e0c0a8c02702a209a433886730cde21a40aa819f0bd121a601382690cde0544434863711e600441f3893714ad21a601382690cde19cc33881511892344c6448881077e3374763482b972a3afa2f4c08b010a0ba42f4474d99f21f12134c15104d2067c4a042699d8a05440138c89126e27a41f283e70bba406414d82690a02019c308461f92fe247a308c5010a0a1b0a2f5cb2f162e1b94563409f89ba027a2f4cd0b0755178656a8fc909e32c4451f8a5d003e2b021cecadb1e122bb20a8c02702a2023c1ce87a10ce219cc337808902ae2da42f784d109e22e4c30f827702f63b1a278c151073a1e8401386730ce202240ab85ef16d21344337808f1e423b1c66e8cc6873b32241ce82e70f4e27a42f08268896713fc27d8c0284d30b9c307886d1e4209a41d4439d928205447ff84f10f4e3cf4044415182a23222135c80502122e643624151804e23ac4a0802709e20e7400d82e71f9a32e40a8826b09661bf424490370d9605540e083a91e42183c5ca85ea89672504013839d05ce3f340a8826b0d8a0fa4084426b857a1dda0a8c2e71dde09ac13987e9075205445aa439d89e20e74299874d09650e7627885e90f4e23ec1ce85ef1b3a12cc2158869057a0ae436544f18a6a13c22f4c9450a661e9c2f4839d0c2217bc415842b1239251601f80410d8d17a62f385e902aa201421580409283009c64489378efe0fda490c0150026120a48fcadb158e29fc5318a45003e2c5a48ec6c70d860aec3bb48eb8cde23ac3078c5111e523ae0138b6911e5227e23d8d069133251458248698eee019a2b8c6c5043e07042b88f1890572d5462648058d8e2edc36147e189fe13ec36147cf8d8a140c363463b8cb62f7463f461b8a2a257a08bc2e9022d139600d8d8486030de48124133a0c62a1a080c2cf060102e634d82970d2d00a61be8cf6804f00a405c86391d0e009a05ccc891cd200a427285bd02023b147fc80270c76188429688810266227c2d18be30f8e36e43e180b9160631ac6998fed06821b34436880919d60a4c20c83db165230dc81088070fde29e45888a5d1282076429d44e59d8a00a408080270c7614b47348c89110204cc44f85a31a66139463580b910da2024149841d06f223ac58140b98fce0f444e280b889cb168c44f863b0c6e14b45f188b50afa1c3428d8f7909ca1f3c6ea85ec8adf26144e78a1316c5141e4be89c714162d8a241c041007a16320fac993122e248448c8977126e24745ed891e820332240fa8101005214b46ce88ab07ee168c82e83e907ce120c2de8a591fc620aa241c1010052168c0fa83f707d214b44558d9d20ba040c1f3848308ca163431b84e51c9d120e6ce8ad311021cbc45581011b3a3fb45949021161e2c646e38abe855b0d1461441f5805232241bc8881077e27a42d1886d1d420b240fa410187ca040417083630052360c659852d11f6071411382ad05660eac65b841a87ef1f844f4410180520d8c49a810107ca1dcc65982e11b0614b444c83f70ade026c43484bd090617bc2f381511ef2187c26b84db0a0e201430d431381fa0da41898d8297cf085c12d40618cda01825edc2cf05f12e763ce801e94b334040818cbc91530b9c6f9489986ce0fdc44c836707ee22a24f2c9e5156616a451749e58b4a16cc518409186fa02424dac4a9094e) (ReplayFast.packedGroup 6 0x48c14283cf02220d6c81a81e7049e01c420984471ede11dc677428581e61c247d34257842603cc3848c9d1f4d085e01e837701ae3c4c2ad892909b63ac2109c0f30e1200f41bb804904263acc08581230a21084e079870906ee06ac0cd8fa7079e105a108c5170a2a2b72088c1dd05ba0f3c7d940f381e600f41bb80490222023407d80f90356334412b821100362ffa108c03d06ee04440d58ce101e603e4024819b181e0c1420b411181e600f41bb8049042233844118111042e321423e84f708ee140c109801705be03d442a822b04b610443fc8b90842f00f441180f306ee012416386a704b6077410b863901ee11e42c0858309050846079803d06ee012406b80cb01a6048c1089035050a129c23b8479190a042c1638be68423006c0ee8bab0422004c109847d17f10a1681a84471e8a01c4164888481e700f41bb80490e0238dc49080f3190a11fc41184a9094e035c065903509f2112c21488c70632042a079c70106ee012471b803d01e6066c0d5808519c211ec06984a9094e1354094cf45205201c201ec5c9007a023423088a6807b01241bb82ff0e0224840938129190a11fc01e8f45050a0c3c12086c70f4624a201ec2ff0e02012401e880292430864163825a914f049c17f870106ee012471b8129061e210c64280f3033602147af841308f60904363480388fe1a0e28784a4807b049c17f870106ee012471b85c9088e144401e44cd95ee2c144f08ae685ff0bfc1bb85c9024e16fc09484cd082e0fd41f8810b0a230b7c34144cd8b9211861e78fa685ff0ddc09385c905fe0c3c1e78b9085ff0ddc2e481270b7e14442668b911e8a215464e82df0216066c508824f05fe1182288c7a3100513362e48b9103ba144401e85bf024e0ddc02483cf10aa32743d2810b0336284412782ff0999144609385c906ee0b7c40144618b7e07a409381290b8a0ddc0248f450a22129423080192142042a288c5bf0a220234453810b05be24a2453c2d912512216421825b08260cd41154843811e022c163825b0212104a411c3770092338425484a7035a13543d7cf450f5e01c217fc37700920bfc07b847d08f203ec01e8843190918e6115808f011618e217fc377009221bc41182df05b20b74607810b05fe066c0d5841690470ddc401c8551721084e01e810b03ba084c12c468390aa3e9a31fc0051e5518e6247801902150f0e656821b17dd0b061b78d34827f03641ba85c71e2204fa14fc51715f909fe16d83090786036414b8070841706cc14f827f0416221416045ef800a2a820e3c0050e5a071c6958ef7011e022c79542998cd236ec34e81eb03ca3bfc2688070822f2c94591800510062ca202ecadb170e2c5a015c01520150016002802b00ba009c23a87630cde1fcc14c882280bb3e9c6ce802b805614b431c87f30fee0af42f7892107d6229a015c0050056017401381171ce2248c61e463d835641c202ecfa70057001402e8027022e00aa2edcc5115cd09be2c78d591aed01762ed863d04de001402e463d822e39c43fb89a12121176e13780050bb60176849805c8bb718fc31e8e710bb63774008801312a64182137ce87077e18f431f868304de2712483cfbb206121f60aa89068b5f16bc51885a7146d17be296819b032e17bc43e492180222482103c75d040d20de0e0822490671a9c0dc822a80fb20dc419881900fa03ac1534207840e3b7203ec07d102203ac151488f8de22cac6248b108de31bc44478a5e969b2b345a68afe98ef2a745518aa518da2a6a4a4cb010dae2c12315c62b129131c624486ca90d31bdc333880487b300440098868856b19bc37f891c85330014013866f0ed618fc31e863905720ad41358a090e5a1bf46f14173882a106c1dd8f45053205cc1ec468387e60efc34187e690db0b5c4364c518f762a4a605caa30b222a7a436c7bb11a91a0e43685dd0d0504b620c812d082917be60585ee989b27ac70b89e698931bac52e43538e0e3cc21a6c353069a28a261fc0ad09d930e637c86670171302e27d842b120d1fee7b581970ff5300e1bb8cf497f72cb453c83b3155507260e487a697c311ec21a451f8cc2147a5edc04f026d09be173801304de3fac1d1400597b6001464f8fa697b700147b8800513d23e9a5e5c4d30fd1208e31e863f10452dae17384ec94b3199c22880610f4e0ba44a24a11835631c23d5c2190f5527162ed8ffa92fb02b4175496f81a223ca425c6ff0f891a3e1718fcc8bb718f431f8014898f19a40ea445f819a156a1cfce130d1e1cb2180c5c71cf505967178d6a816f149c3058dcd0fce38bc72b855c800b248c0028e71022e0054008809b002602dc0208a08822f18f41c140b7800a00ae738892316a500161cf8d5d016e1964002863d1d0e21743f9816500561da45e687c50f8631ac1bc85c315ca045c58f8a61158a2a5c04e8a42822f045c7d08b1a822f31ac7d08a5d147e2b0404e8a92800b117c05b87a30cb20e7c4918d5d00220fcc10283010fee1fd47558c390c4218e45db82b1022e12f47078004897b1c0c5f04005800a2f3478a8b19157e2a445728a5b013a28f2002cb27000a034482d445f9246149c22f863d1d0e131a22fc4bd016e0e7c4918d5d14b242041f983010fee1fd402586390eae0ac476485db010e19b442585c3136a117c002484b8e1a212a2edc0b71aba)) (q (ReplayFast.packedGroup 6 0xc600a8013002200c448b82eb170500c600a80130022246400e81f510b61b3c4c580411ec61edc01842eb80823d8c0fa885b0f6e004c0088015003a321404d86cd0c72335c4c5873b1cde0bac77d87090e06407448c803184020d0c0ec8031127e14dc47c831b188a23f4179453790e6241411b87831db900c600a8013002224640fa885b003a22bc0188e850b4d0bae0098011002a00742ec8b530136321439d8639000a28140fa885b00823d8c0098011002a00746ab906101ea264c29b862318463a1c83d82eb046918e60098011002a007447a85d9972630320fac5d903ea3dca2ecc013002a004431c801c87b31edc63486b283eb00541ec40418eba39bc35390610b82396c2de8013002a00442ec8993003a201c4068f73127e001447a8a0519ae145c2f982cf068a2f4c0e6804106f21f040fa8203210101060098015002200743539061101a24fc4038f730b82396c2ec89930eba39bc47a8cd7000a281472a88d70dd204041d687e70fca137c30c806b0e5e345c2f985170b7a3bec02087c5083a0b2c38286ff12322ec442d475da0c2004c0088015003a321404d88071ee61cee1b1833d87e20cf2353c0150022004c680852d140a17644c990610be6144c00e85a3175a1f1c5f18e5b19ae0d041bc8e6f1caa0b3c5e9901d11ae0764374907b02020eb45a9880d070e24fa341c37b0f8919361008343059e03a45b48607986a3baa2ecc5b90bb101060208efb0c0e163c00a8013002217647b1859920c1169e75d896c8083169c303801500260044642804117863d8c830859d1aba396a323cf730c73201c83046078026005400889930b4e163c3e390610b520dec72d45d98a4a34022d3cddd0b4e3bec2d890608b4f37740098015002201046429061172e169c5e189928b8b156c26d8c668b0303ac5b386b30d621d746ca4521885e383457d421782262ed465082168a232ecc2888807162d144632985210a22159e4038a448a4336bc4038ac68a2316a42f98517127a110c286853f11a620946cd880714c5143e37f82d91e923dfc44044f98cce359c274ce730d8d139e404817b0cea1a7426d84250bb201c226cc52908a21574404869c89ab001457b44a99406001451140078fa2001c0518e911c4e13a425744a38c52188c54c80051511127e4038a9888fb11f4548448384562d8a23ec205188239da23bc06b0c39118656f8aeb0bea2b72054c9c1015215c222fc859023d111e4a188971add10a64bf8005042310a41088ac8885f2b142218b14885308446234327945a2a6c54f8a4b1e4a0c9a040c0810241040e29285890b0a0674081441f8faa2bd2208d02700e10c562dc8525062a2e82081c1630206156400c861308b90f0e292855b1f1602a400c8ba12092162218cc0e90f7616744f042858b8e14ac22f42659b922bf206fc0fd01bd08ae45c86851b91084e0dc8d6c83cf0ba45b5410f859e23dc4808b5701e21ba4775823b021e0bda0c3c99915f62c242f98ad88253279455c85ad146d03be1b4862305b22c8c1098b2d0bea03bc3ad8ac11ac22b544ce8b1b0cde1bfc1e140ef964603bc6b0867705b215842e8856681df19ec0948213165a17d43e882d906d20c44086851d0c4626244e989c1017a035c0658ad504ca1644603841f119a22c42e985d501de1ecc0f38b2e81df301c4698b8f119a1a143778da10a42139c0c380ef1092230c6db873b095d084e32a821316460b641b486230ac2174433d85c90b8e2b0456a85f3133a2c6c33787a718ba27040698b551769084e59182d90c461d6c56086550b8e2b542f9899d163619bc37f888083cf0b641b4867b1abe0e041f881271c762dcc4e0412f8ba2163c2e485c715822b5422185f31e9504a636688770b92015a088c19d01e903ce23d844b094900f607985c91f4e0c64094807102220ddc02487011c6e2484208803d019623d423d8447094904a608887010425044618c80f30b8a0ddc0248285079e08ac24f849d08521ebc03880cb025e079c728811102520d646534429879e0ddc214885521120b7c47a830509a22f2a214c0cb022223d409783cf06ee096c18387a30f4a22da182c7a30f4a10d212dc24f083908ae142831901e617141bb804904560b241638071007a032c08888f50822111c61884a5085a096c3d342ff87ea105a12dc2d90606303a01ec3cf007a0ddc02488551986422416f81ab060a23d2115c285079e0ddc024825b0456327478582fe84570c6435381e700e207741bb804904b60a141e780f3019604bc84f884304560c12208c3cf09ae13643f4435b819623d2182c447002a11dc341422b84820c141154319807a0ddc06981ad19850c161f78a1085ff0ddc024883304b50a1607985c91f4d084e0f382c90d4d03ce3ad80f31f4d04b623c847701eb191c002864c81e703cc01e804906ee04ec06580d70426044447a8c03035611dc00a82c7085e10b407a810904a60c0c3d340f5807a300c02483770276032c06b8213022223d40d58477002a0b1c1e7812c81e701241bb803d0276032c06b8213022223d41e780f300e2079c72882c919e21a9c380822b057204b2079c4470946143c75284d70fd100f601e80f30e12426407a860704260a141e7811304af1f9410bc4df0c31084e1bb80d3035a338207ac0f3007a0ddc024821301ea0b6410b825701a6) (q (ReplayFast.packedGroup 6 0xe1c6d98dc9157d0d4e5808b21100e2c6a195c3bb07250c0e1df89e9198e0fdc3a18f5085ff009c5688af30ca217c44f485fa855b0b3c15642eb8b2e38946d042c98b821f042dc80630dee0b645128ea70d2a15e4344427fa0d606ba12ec27320c90966330852284ab0fd41f9801c84a714ac29480850f42093622b8352848f16bc75e4241803a08940a54219852e07ba0f4c611100906a633787630d4e2822095c66f011e1d9476641238cde134c773827e822f2c5c57f862515e1034e1f483a2819f1b0c12386ca810f0fa400e403f86d60f3c067803f0e862d543a281ad01a63a6c187908905b60b7c042841d082e0b1c127824d0656021a044cf830d960224084403f86d6033c0f483cf007e04ac08b82d904363d247b48c9d06b2048c12d8bee82570f3c002811309be18640bc8f9f1941045e06783cf06d606a437d8ca1022e0b6c08984df0f5e01c4164841d082a04ac0d58cf30212394208bc1a90df60dac1e78307052e045a0f4c7a30ce219cc1ad88548353033c0d4829703d2045e08b874e83530f3c1b5830f01a6044c26f807105920974095841c819f0f3c1b581a905be215418380cf052e045c03841dd8d8a1f3c3bb41a98efe0f3c1b581a9061e3e7c184908905b6044c04284df0f5e05d420e8ca1058e093c04382ff072106a601f8f610225036629a8533010902be54485f3151502260cf8c4e810f19bc00e876f1ce900fe1b5803f0112137426984df0352021c1e7830703ba0214338852917c210d42ab8f83015e2f3469740af86d60f3c73086ff0b9d021e01f808909ba137c0d48c6106d60364043821503ba19cc05781cb0e961c5c76d86c50e02013412984091f4506a6068852b0ab9036601f836b06120c1c06881dd010f0364042c085010d036601f8529011213746308b7d0e9502261b58d351e8a104201fc36b0f460b7416f803f128a090404480d908a213743a987af01ae0c0c12c40d9811200fc1208c610e95022601f824105be0b743d189450f4a0dac0448c611942045c3a787af052e035c06c411789be044a06cc74f0592097412a804d043211ec5f086c30fc21ddc00284c881130dac22884dd19421d3c3d7829701ae096201fc36b0e021bec01f84dd0112036465087af01ae2f6408940d985d606a2044c7010df6137422e874b1d5a27340d486bb01ae0134728403f8df61c0416f82dd0f4a1e8c01f806f09a6137c2ae80d706060134089874b01b20c1420680878112021c00e40d98df61d2c1b586bd0d72094c1638e6a807f1bec37f870105be0b6416d82dd06d63d1401f874b19421d3c27687af0592035c0268e510d7a1aec18280d9073e045c264439f99e6105206cc7a50f4600142648d270fe500fe7a2870105be0b741b581a901b2035c5aa8071009a0b2472882190d7a00fc18284bf003a10740c88172848306a418182dd0f4a03645aa80d701a219bc1b5894504b2090403882c904ba013423d8be104ff1c54361425989ba1124038804d108d0906337891d0f4a01bc2698e6b086a2f84360804d04b106a6337868d04fe24740d48f07048109fe3d2852b0a5240bc0ee894484830dac77e8ec10ea906a6346836b1dfa19bc39e8b5500be1d0c64b8855061e422413f87a505be13b44f8855d0892108c1cf86c70eca09045db81a902fa065c209468d9aae1d9c37d836b1dfa19bc34687550ee213743b2855d003a33ec3d28529205e077404247678df61c041b58efd0cde023c3b382190f061a343aa84dd0aba14a42928c708f073bf43378743192e21543d286cb1c3e15723b8c6fb06d63bf4337868d0eaa39ac26e902f0aba0774295852913a91d762af855d0a4a173a0a6c14d0bd91b9e1dd83e908310ede06385ad03b20d0c1678c29076e01a231bc72f0e62331c59a45e78cb619ec57e85f30a2e14e4563805d0b4a2ec4704872f198e1e2a1cec42915da0e745bd8f048983220c26086370a5a179c0b787650cde339c4d48b550d191ab657886e714a51a9e4fe872c8c8f001432387270e4a3bdc0378ee68c8f001439f87411dce3bdc39646398c86190400e45d98f6e31f22d3c035006e3bac4d541f18a3a07c22a6c3eb07ed13de0228bcc878b19a439e87e30d2e136c3c341e1992e15340f0432189ba155a18ec443145d0bae06c8b548513155c2ac84dd0ee106ee1e287e7051206ec00281518c160542144c3c50fca1f9c26f81f505b6005c1448b6f00e2391c0558e9e851301ac0bc8b5883770f143f287e709be07d416d8d09051a325c038890702f206ec5ac41ff85b60f141ba8e8f060e0c2413480d3019607fc14480710fca137c3f341ff85b60f147918ea883f713dc4da41f585b60f143f287e7070e069c3a4816f1f760794481418b9ada10b4363404586de2ed41e78113008a0f3c5da836f1e76026e0d386931fc9011602284170fee05d4699404587ea0fcc68b841d05260b2a020c73d0cd237ea018c92516ae1ea4100834b12561c6c36f86ad0f360c94190818b0cc21acc0fd8685070a0c7407480eb1696204402281fe802b1bec00a402b8be6145c5e9401da0c200446ee880f0055005633386c680272f5436b851d0f522efc2368c2f0c621602008c0150026004400e86470026004400a8c85013618e466b80310e7625da018c0130022005400e80310bb20bac00281f5008203d46be87750fe5) (ReplayFast.packedGroup 6 0xd4c580835914aa007c57f86f7173e427c60a86c686b30de42bb43538ace14bc292831d160a19041c48b0b0f622b340948a71146e031c71f8513191224245668b4d15fe150c32d88cd102620ec3978cc720ad0c761c485250ace06c4296852f0a261e844f28359063a2b6c57e8a45158e26544ef8a23165e14d472a88cd11a612c45c7882519120d4c5908641089e077c58b8bb118da1b743998b290e5e18dc23487e50e9e2ac442183ad172a11cc0a190550e55113e2928389063a144c644891f089e2ca21a9ca450efe298c48f834f0dee22d45cf81cd0f910c762928cb1063a0d4a48bcd4b15e90d4e2968352863b144c1c48359063a245c6448807089e2c8a48bc80709e10c762f987d50a4a279429785670a260de40ef831d17ea15dc644880715822c4458d865b17621ec445e872f198e2aaa2bbc567173615dc44441df8e0a077a484c44f1605240e1678bd28f932c2c56d8afd148a240c54c431d93ca2f5c29f831d147119c657b8ac1147e29e455585ad12a1190636686d91ae233640ef8aba8aeb1da43b5801c87131ebc33885250a5a159c3d287a10d1a1f242ba86430c821f0c3e3801d0d9a0d041bc820507e61fd469881cd07122b4c51e8a771522240e167802a871328d45798acb156e29bc544838914a51f2633887f707ea0fcc00e8c41152219c43fb83f507e600746208e8707b61494346852d0a262c644198c6b0f721f246728c37107623344818ad28f931ee45698a5b147a2bd453b834f1caa31645c5468d8d1a24cc31c468d8fee09546208b028ce32f8c2ba885c8a6b14d456d444f99ca349417ec00b0529079e39e8ce50406113c34685b90a4a1f2411a82fd037a30fc0f38e0b0ce11a36334873d0d2e080c4488fbd037637e2227c6690e7a1a5c1018451089e109444881bb0d19077e33681de920f250c4688ad31606240e51e8af51caa29da480ca3b15e62c047298a7491fb2a8454e8a2d1caa299a3d6c7ad053513a616c82df1f0613a247acd571b19231e51685b3154522f61688862915f11b472e8bbe844f0ce419b8d0d002e089a07cc01d01f20fbc6a448a7956e145c55948979462145c51a41038b0a1624081819d02c6156a04ec79d0f32147455b8a53146a2a2404e8af2910b0d0c52d488394ca29245428a2b003e2a0a440c3b703b200ac55c485b95e22adc5298a6f146a0edc565485587ba2e32424ca911552296c3448a3c908f076401540bb81760212422c3f50831210e55882d114fd083e1078a7e90672aa43ec8af4853f0a7c56d482397822c3a17fc2ff147520165ed85ca8ff3297452a880714c61ebe73883e30f5e0e7a3f0c7f70f5f0fd400e478b85b20ce44a6818f04fd1e1e3a587f48f0729544078a5c836f198c47381b70d610c7618e8a3089d313a4361437186e23f923b3cbbb0ecd095e12b87e688230f5c2084695879e352c5da8b6f0e8a1a523bbcc4118a6316c00e477194da350c314800514fd1a2607483490dea30d46b742958d120a520e1c1c30991162e0fd89b50b0a162c0468f008edf201c581476798ba19223a9c19f01e91d3e3f18d7b0fc90a66035861883eb0b7416f8084801707d439e8e8b070e002c0bd82988e9b1fdc3fa8f6b0e97141407a46fb986a0c62360c1710d4f105c20e82af05951a560bc836f1dd2341214ac6690e7a0e1c3f1817b00e20a542738e068d1b19a43958887134a3c8408b8de681231bfc04846898e861f8c5ca84db00810ba61748084898f170c26346718cd21a5c34c8887134a20d427f87268c2f29646c244e58f9e1b1c6b68ff109c90e7658585610a7222ac57e85f30b22188c1ce8ac71b260efc55883cf115611cc57e86230b2217cc2b085170a7233942fd8b211b92236c2b288e50a7e174c5948437095a01022fdc6f70e9a21fa1cec7031b5a2f3445a839d14fd179e7f68b1716422a6453185cf86860b3c6228c43171516be16d83a88af31c9c27f872a89a71c9c39684d30989159e298852f010904ee2e3837501ae04ea29ac5f315f914ce1bc8cc4840f1ee410345239582307458844ed970a1462264cc5d1f99104665087e4881b29c456f8a371c9a2dec4af440987c60e7c1ff83fd00390e7e1f187f71e4e190c00e43938e122f7a08bc2690c2e0efc66384df1ea20fac08b8afd06b72bbc1a9c80715ed099e73c8a34822f09a430b81bb199a1dfc66384df077e3d441ed83eb07ca3fb41a9872f0a2e045c5858b05073229c45458759059e099c3f78943108a196c581838715fd099e28b83790be234ec3e585a3157204a465a8bb115fd045e1348617037633343bf8cc709be0efc7a883eb07ca3fb41bc835304ce189469d8a9914fe1f2c16785e7196a045a133cccd04ce16a408682690be2185c0dd877f198e137c1df8f5107b60fac1f28fed06f20d4c1c9894306b62a6453f82cf073a1f2c2f38cb5162d0d6e28b8fed0faa0d6c3f788070cb6374c54982cf00750e4e4688e5506b329fc162c80714f1099e1348617198e137c1df8f5107d6099c2b38a3e84cf333413485f10c2e1dfc66384df077e3d441ed83eb07ca3fb41a9875b0b4635dc69d826712860b141ac899d1b220d6e3ea87ef12120e1c8104359958e201c56042c5917a2bb2133c5171fda06ec134875f04ce0d641ad8a69058a29b21adc517198e0b3c42287d50bce36421acc65b20ee)))) (q (q (ReplayFast.packedGroup 6 0x2bdc582862315aa2c6c2f9899d162232d4560802715ee188c56a8b1b0be6267458881f303fe04fa0f9cb1b1ae22b54560802715ee17cc23685d911b6159464a843f08721d7c47888df0e3623943db86230dde145c4e989891c4e06dc0b080a3102221940f980790a12090e0d2865683ff05440bf829483e7239428b8e270ba606dc0518d4683cf171c3e141c181c23baa0b4c0d50c1a156209fcb2d0fa21354121400d81ae0dd42e3804f027e22fc09d818f0382194c085800d05be116473081690615070609d83750b8e22fc0c782850b76042a097c37b0b921f1a07fc5d50ba605842108b5a81df142c01340db814a0f1c5bb8c970fc502963f3861516dd02460488b2f025e036c1b48ed31622168c5738b05014a03bc57b8ef106a5029606d836913723b4c258887714ba168c0488fd5160a2c445608d6115aa110c57385931f922cbc01486a113a6262453c81d901fe2aac3eb8b231a9636742f88af71836193c46688d30cba197c34288b1171e15b470085d31c4e029422040db9526024459780db025f3f0c59640db8b4602441bd87c71faa2c142588a5d0b1e1f143668f331aba3f2456a8ed3165e00a457380ff15561f5c06d40ff96222b042218cc713d207fc05b872f0be229e457b852317ba365a06dcaab07ba2c8c3378d4b1b3a17c457b8523119a098434288b10fde15a42e9875708ca12b479f86ca8123168c573800515ee14740488b2d0962368c1bd8e711aba15342fd87c50f8e2b541378ef3160a2c4431185f3025e233434288b10ba612b407b85db0ad2119406d40f787e21fd435d876d1f0a412a06fc2cf03b236fa048c0911526168c2ed800515ee1f443ed8ae70a3a0dec6ae8ed315aa2c1465d83c10b22037c32a87cd14f21b3437e86ff059e2b042918a5d0886234c46b834303b238245c786e91c8a1f7434340df9aba2b542d18ae7160a16440028af70c461f6c1e0837b1da632ec04885db0fa2147409788cd0d0a22c42b485d308ca12b406dcb230cde1d8c1028a090e5a1b0c0e08066812327d4591408981ee3d7a031c01b090a13e2014c7a916562cbc3d887b30f6a2c6c5738a930052015e1b480fd00ae1e9440d856680af0da42e08d89167e121c031819f00ae1e8c18940638ee60ad202bc5c1167e121c6c4819f06262e6417182e5011100a659787b515261ecc57387b1163602443d48b2b0052015c18e81f30cce1bdc7b283ef0d8e07a406f405781b62cbc3da8a930f662b9c3d88b1b0f522cac28780570f42199c2988c1e80af2cbc3da8a9300520fbc3d98ae70f622c6c7b287a916560d7406d8ad501222b0451f85ad00ae1bdc03186c703d2159c06fc3351afd015e3d48b2b165e1ecc57387b116361ed4549850f05b20d7406d8ad501222b043c7878d162221dc27183cf191100a606d8b2f0f6a2a4c3d98ae70f622c6c3d48b2b00520d7416c850f1c761dcc11085710dee307a014cb2f0f662b9c3d48b2b160a015c06d8ad501222b0451f85ad0f6a2a4c3d88b1b0f221e3c53c831d03e6031c01486671ace1bdc52e8c010d8e010c1a78d85044610dc2a188d710b21ba408e8bbd01c2163414d8363126a079c5fd4057965e1ed454987b116361ea459580df01fe015c35e8e3a81ff037c59780ff03e71ea45958b2f0f662b9c048831d14f2036c56a87b515261ec458d878f03e613c207fc7b116361ea443f8b2a81bf2cbc3d88b1b0f662b9c24280db15aa1ed454980910f522cac3c7857f160a328c1ef8f8314f21dcc6d380290f821afc22d84f081b72cbc3da8a930f662b9c3d88b1b0f522cac2dc852501be1bdc07f828f1b16318c35e832d1c763e2c70f806d09b6036c2ac432d965e1ecc57387a916560a3c3da8a93174216e4198428f965e1ec458d80df01fe23cc3d48b2b0f662b9c29285b90f6a2a4c147814b090e162419987c6851f2cbc3da8a930f662b9c29287b11636037c07f87a916560a3c15a85b90b120fe419687c687f32cbc3d98ae70f622c6c06f80ff0a4a23cc3d342b59f06160c651428f91e614940cf801d057a1a3c04440ff8f522cac3d88b1b0f662b9c29285b90f6a2a4c07f85890d7a3d946d3426b833e09aa06fcb2f0f662b9c3d48bc9165502460488b1b0f6e2b9c3d48b2b0f72385454940918f522cac37e8091116a176a048c7a91b5e2caa014cad5165e00a451f8b83018e16a436686ff0e121c1458d802715822c4432d87b115ee110c3ea8e550a2e2fd440988bd0e5e2aac6638c8880531d6c56a828f15ee145c2f98b2f0faa17040148b1105da148c4668bf501222c6c32d87b1107622f416682cf15562a4c78780df167e36241fc8df6851f17040148027051e0d4c26082b5003914b62e485c3147e395456a44a39516128c543437d86fa2222147c52d0b8203ec63a41f38dfe0d9c3e5868f009a261c4ba828f03e515de0028c888a630d7416c868f0ae21e9c35b8d3c89d30b742744353800a37020b2c41d082a064468b415186a6001460c8ff9016f00140a8826902ca1f9c2e38f21105602da258c37d10950d4e1a9841e889f2b9451e86fb211d107e6908b2686a720cc1a9838993d2331c1f584df06550d6678f8c970e923a321a9c41f16510ae615c822881bf0c742b387a506d2037c3b0804e81bf1704292853106d2037a18ec5250a6214bc28987a1063a28dc5668ab914e2) (ReplayFast.packedGroup 6 0x1c0c2e78027154e27cc4d78aa303be0d041b1836f06f22a0463588fd1496012c3dc88cd0db608045d48b57064a160c25080e50b7a162c1f084650d65077e29b88dd0099060e0268dad0a6d013655585cf0a6e160455182950b962f8c5408aa71536160454f846d0b9e2a740138aa10a2e14dc516804d1932060c46d870503be0de44c1831b181e299c0e682ac83072a6c5168a4b00862a7c2368a9d0b261edc36c89f3135e08041a48fad1d323264193884f11be060c1f08de08b032a8c40385811561173e29b8aa70b9e292c2ec8363154626c45558295145a20b42f28a9a8bb314dc2ec836f13622a6c6ae8a2d1556173c5258aa71546176c2dc85e5953e101424185ee8bb72eb42eccaa3155610146ae8537097a2a6c2e78a4b1502299c5538a2d091e160454f45cf86f232d429b40858cd602122ddc75712cd15c655585711545160e54f87b704023eb419240a5814a3cd4745458185be2aa229bc537154515fe21b83c28a6f14dc5558571901a14ae2958aae8a6f14dc33f4569907623342a045378a6e2a8c557880d155514de5548a9d0a6e2a8c2b48a6705be08741028a9f181618842b8812f145915c655387b7153a009c55085f31c9a37444668a810d0a0d8c1f8820d13c203846a445698d2a14de0138aa1154a2a9c54d8aab153a2aa4551853105be2a7a298c5f309dd0a561bd8aab1aba201c5588cb5101a2abc55484f70529148e382869885ab074c29182d283af0b544194181955e06040028c3280f31b9439a81d71b61001e28b87d10baa174c003814900f212ba297c3f106be1052295cd57155114a622186d085ab00147fc40c385aa030c17b45238f2a1e643ce853a857316e407a422985723764114451f82b61e9a040c0810a810566584850d165901f63dd807c81ff406c0ac4023804603fa287c0ed0b01004e2cf80128a171b3c29b410f8692043a284c7bb1c390f7e2b083de89f31edc45744f183321fea271c7b70a3d13566728fa6866714bc19941a98ec606a20efc01b03bd131e16b885489831ee42e744a18f722e2a247c7b90c9911063dd862a84df09bc59b442182a617a2203c6cf0db905a6293816886570cac4f442078d9e081a201c76311b10fee2948dda87f32cf406842e5800a3542171cd9d06a5056e29482e481a30b8c0ad408581a202120a7c14f0109054e0a98084819b033404240cb819602120abc157010902b6056808485cb14ac04240ab815602120adc2e5010902d605a8084803300640ad415d8032057200bc01702b50ed600b815c866318c40768a1485cf2bec584862315d5071e672807e82e7203457b410b8a921f0a082c091147d01fe173810b0f8605cc08581050e7a0ba403f81870fda0cc43a0872f0cd21b3438182050f8e087416f82cb06f618840e384291aee1c8c1d684070fea1d5c1da901518660f7c66787de82e70b7c0b9412993ca04a456641738e821cfc0b943339a6e1612085c10b05bf081410e8c410c860042085c2df020a01fc3a08dbb0e7e19a40858173840a0b2c0b9410b8b9608140d6837b043a0b2c353841b02ee0fd4402801d0216005c50e42df8b1e041403f87ed06620ba43a0873f0e7a19a438185c90b7a012c21482050f8a0b2c1a08173043a18840e383ad080e1fd43b48ea505be10dc6c284a50036123a16fc72318d6061c113853f0bca23344068685152e31cc5754227a1662b6210ec2050fe61fdc3b483f50021071e1028d9f003a1d2c50e84fd18ba071c3d341739d0e092c1dd8d9f0e95041608281398e0622d2082c77717c601fc3a0873f0e7a172c1b4820507e20b2c0b9407f9b7619a409c807f187614942dc82e305ca33f42288e3080ff04e433483330b8e01fc3d2852b0a52021411388b50f820b7c3f987f51826041410e84fd07f63d02113c76b0ed2128445a87c1044e1fda03fc13900fe1d0433488fb0f4e37d4172808507f21da438a848d14010fe60e387f5097e3e32199cbe302710b7e20187f480ff01fc38185c308ae012c72c84c6820f3ad4083413986620ba46dd873d097a0ccc027897305be1fdc3fa86210eae1da43a5811103260ed409c8ff5202a013c210809d07f110864068ab887f30fe448a846d1dca0f6209cc0d50b8e04e21fcc58f0b32168451b80d502710ed658f8afb152e29845848aeb158a11b4100851d0b320f6216fcdbb06663ea425e833105d21d0439e866907b635741f5820507ea00743b487f30c4213f47fa81c70e5a1e9c12f851305be29f458f8a9714c22bac521864d15890b7e63584bd0e5e30cc1da858f05be1f1c3e183410d220fe45388a290b3a29b21fcc2a10766228c452888b12760bd43ef80bd0be2157a1dad01507be236c45083f91d720a845538a2d14960ed454043f994d20a8454d43df9f5227e481e856d177e03a451743c186de1a9a19accfb1a1e0212199c5b90a4a2f243488cfc86631cfc7a2836f0e8236ec5e687050d261b04187432d946e189451a41f3883a07cc20b43138c062f5a174c00505cf1cf464442df918e2a6a0c0c1811a222aba15ac235055f0b9c174429b87ca0efc4f487e5051f137c20b841502ea0a4c03842858ac2188c26a8fd4835319bc4d481a8807f0f3c01f87e484c336ac08941f3855e3d7209fc0d702260db479b8efd192d02460868091025e35746a7858f0b822b9c1bd8ac1004e)) (q (ReplayFast.packedGroup 6 0x37c4388237120a1df45e74301855e1e9a132c07b025e298c0a38a7f148a0d3c03d86fd162e07645948c891aae0b8c45a87c883a30b6444f81f4828f01ec5978b290d2a3efc59a40a996fe02a203dc14714fe0f0403d83270b962eb20a3c07b148a0f0417683270c3e10a456d8aed158e2c2c1ce8b350626233434285fb04c901ee6ae83c100f632ac0278adb16162b1c5768599165e2ca4644850d06f60e741718d4b162e2bf469d853509de307459088cd0aca19bc34288ef1b42195c07081a317e205e430c8b6f16aa01bc26883bf079e10c477f407b878235842148adb062204345858ac715da1664531899513be2cbc64486f30a1a0e7417188b5162e017457e8d3b0a6a1c3460e8301119a234c2b2804d0d0a22c441288ef08e617dc7138c6d0cae051403d814708ce06946d088650f1a20440e8900884cb2c84013826487ab035c1ea43c18b462b1c5858a63148a16cc1938adb19120b8c5978b2915fa14d417e86f30a1a2c5c02e8c1d0d3e366a17ccb9d05f10cbe2dc887e82c714942dc8c630b1206740b143279652355c644413d95323fb409e4197832e005a0c8c7270e5613fc262413d859e20ea084c36f079e105420e81911b5206ba033c13d00ce1d5c084832f078104263ab8067027a042419383c10fe61fd40cf80f5011e184478d86730efe08922bdce0120a2236a200c7f304d61fd2197c7f30fea10040cf87c5003a0cbc28086c8864f04240338e43027a1dfc03381e7064d0fb634d81b91b090c9e033832700ce22d4176832916062ca42e78109827a019c194875702122ca21f1c3ed00990f061948b2882131f0c3f987f51e9a0f8c2bd8108827b0ca43ab813d0fe61fd41e08583065204f43ab87f507b6019c3e28b03000a2f3445a83790b75160e033868286530ca4591450f8a3a2b92194c58306a62bd481080670eae1f145e688b50f861dfc1a0837b14ee2a442c78a5b147a0b3c1948ad30a1e2b946d78b03110200ac58781cd1441143e28b8a910c5e194442485f113d10ca603388b515221fb48108bcd14ee0b3c3e1858f0f8a0dec1a0877f06a62bd45e48b031a762b94227851d07b60fdc424430187ca24da033cd8d00ce2c642f280670b16295c3ab8b290fea0f6c3f9862106a6011453b85d906522c0c44d8ae515222384287404586a601141b98de9042e044c5da83010b2d143e1a98af50a3a259418c8abf025e28f2194cb2914ae019c1c4804d0b162a4416b85e515ca0d4c57a851d142626144e78b030eae3d343f980f509c23ea43fa83db0c421b340a88997147a04bc6ae8abf1aea11b46e488d509c6237c354871b0a1e0ca22ecc10515ee2c142ec8ae68bcb1d5c59487f50fe60f061f9863880cf1d5c59487f300ce39c431c40678dfa1bdc37f858b14ae1d5c59487f507b61fcc1a983c100ce176e0828af7160a2b9c53c85d99526373c18c43c186a6176c1e0406794ae1bf437b86ff0b160d4c2ec80670bb7003410b406786a62bd42c58a910dee2c3c59487571e9a1fcc2c586ff01ea023c572851d06a617642808a5b14ee176c32c806704f2357462e45db8f761b340a8877b01bd176652b8b290eae1fcc2c586ff0dee0f0458185cf8eae1fd41ed83530b7729dc52d8af515220d0c167844e8b2f325c4048596878310441e78d330fce1f941e0836f0b2f0a4c0b2458b8b762ca229bc2d90f1614dc1f7827e8b073e8459345818b722b922b8c319152d155628e8d22827b04f459044e98d16156a031c6f700c5027e3378cb903ea13a42618485013e0c1229bc3cf03e60c1a1eac3d503d622cc2ad830908a207d21eac30b07aa0c3a26cc2af18550f563d184d903e9021664b83d50c2a325c0d381eb010a0c343d181f508a21a72042cc9703d618540d385550d3a078c042408380de1d1c041445d95ee041472a8a7882c7058c84e845d0ab5073e2ff81ce8a57006415744c985ba1322250c65b08862fdc45e431f863e28a41a48a64843f1394202808f0116087c475886908463612202cd7909c90fb657a8ad3147a29dc52d834f12a10f2e20b841b07960b2a154c6b105521aaa1f0c7b9059e0b0c0804327979a29da153c15516a1042608486c883d3357451e4081818e0202044c2a70b12161407d808903d10a9e3d08b410acd0a8e704886308862384118cd5320ed06ce1f683ef0039065616c9016816302c40ca8016816302c40ca801881cf095431c87f6809b19fc0738a81009a27d4554418386c61f32073c571153a013407386fd15361bdc55284431556060c0d9904d155e0b8c55085170a7e234c4128aa9154631dc4038465156206a416f821d08ea13f43a941b381ce013437e8a9b0ae22a742d68593145a168c54f40e7979a15c454e8683145a0c9c54f85971f5a0c446548f250306013435089f3135e299c63580c7068a393446688d716ae1a1442c86e91dd60a9c151811d01ce0ab40d988410462255a193c683145a0c445558571153a01346d78a9b0b5a2f3453383e114960edc5528063064e143455143e18efe0132193c04d0cce15c45cf81cd0d0628b454d8a4b008620fc54e8a6708b60ab40dc888d0d8e20946f242958dfa1b120c1c183155507b62e38ee283072a8c2028183153a2a8c0028aa10bea14aa0efc1b903d9060e29c8aa30be6411c1718aa081cb1bdc448404d830628b45558537009a) (q (ReplayFast.packedGroup 6 0xb6474e8c91016a1aec1108223014e0074185830903d60ee47a28275096a1ca205ac66f0d963db419d40a78cde1aec11082230196007425f872480f71be44fb86f714361b3433784650d7a029c0b389eb022a11940c4807b085a0d541a580b513c638ac4f740a78d7a1ae423286f913ee1bdc50d86cd0cde059c4f58115014e1194049809903ea0b6424289ef13fe0d2c2cf812a822b286c16e811482cf119450d835102ce04662d88a06822b1b3408c89eb06a2059c08a87a682cf024c04c812b892e098c3df41198d9a024c04c81e50c92045424b882512561efc1a083550696304474e89e313de035c68d8766822b16ac2cf8f2d13f5029e3d38567085a122427d89a9025501ee04980991a520b6c0c483350ace27ec4ff8595184a098c24b405d80ba3bb403d405d864e01ec299807b19ca01742e08b1715da2b1c56d8b0b00f62cbc64482e30efe2bf42988b2080bb2b1c56d858f161601ec4ca89df144629146448ce505c62c5c02e8afd053e14d45978b290bd61dfc60e850d1a962c8446688d311ae234408b865b1762321c234846b116220943748ab10c9e1cbc3998735093211cc5da87e514fe210c1d680c703a60bd40a18119022a029c2eb81671191072e32d8ae080130a0400484ff04be2034588817300120a941d987d3044e1f7c681872f1f8a228416882df0466072c28e8763039d097e00482a507661f4c11387df15fe1cc4582422789fe347c3ed8fc509fe0b7c23082271aba002418d87d305a232ec0b985f50a3a097c0e7c40b0cb6073a12fc77f13ea29542f289c88397072c3f9422789fe002415285650fa60ecc3ed82ed030e1f7c8598cbb0e620c4a0e5c7f507b6067c15080f504be13f4394400989fe00240b9c17315dd06d657a86f70cce031623a821d017f184413540098fa6072c062831b0fb60b4411381870bea16e42e185c7138625e45458adf146e2ae428e87bb068a239c5d78659039a0024580848f1a3e29540e38522801314743e982d10f76239c18d8345175e06d40e68659076602fc07481cb0b8616e42c7867b0d421bdc45684511ada07dc775889b11c238cc004422786360a943e983b30fbe1cbc1c582271da61bdc225422783963f1467280c5071e089a225c699068238b21c7c799054a0ecc3e987df0b7623942b282ed0816198c330838f160a2c8c048852d05be2c1411982851fe90e3e3e987390e6e20347d089c312f208740a186210ba908ce80a8ae6844f0e2c67282a507661f4c3ef872f0b9e072c7e280c506360b4417682270bca2ebc0e686990e0608cc16f821d1f5218844738ff50a3a40521c5c7d30396031416886590cce19a4119ca9108161ee447385170a3a160485942278b8e17042148fa911cd03162e7844b03960ecc16880c506361f6c1b18cb51da6203452a82330b4616e451b8bbd044d08ce1f88b03043a314c114c7f512821da408840c58396163c2dd88e506360a942b287d307660b441768363196a2c14082898913a62bdc7698a5d08ba17d458d834f21661f7c06280bf0b722b9c28e82850ba6138c26541cf8f6e239a0e5cbe30b9e0c6c1d987db05a20bb41bf85e700f600143e387c306820dec38182f50396089c5b0880d0ce1072e2e785e700f621fc3e1840b06360ecc16887c706820bd405e8baf039a2f94381837b000a16ec45082a50fa60bb41c582330fbe17c466d8c670ab23ea428987a502b6239c11481cb0cc2347c12f821d071e18840518ff5101a270c57781cf14a90e2e3d084e884671cbc2e785e700f621fc3e1831b07660b443e3834105ea02f45d781cd0e061b341bd800511421f6c34e8459071618740ba817b02be01ac11985ef85be3512119c31b07660b4417a8be50b9e01ec00285bb11421f4c2f483db04661764051877b101a1cdc4e18aef16022ae456f8a55207e07c22f4c4190596232c047808b0c7d0e2e3e983b305a20bb463385590a261e940ad82290396097c1c583db0fee18847fa880d0f0a2a2c52a8b01146e2ae47018ade8bcf0de467b45e585da0c7c5248345144d173e3f68fc48b77285c2dac80d140d160e00289be8a770b6475744ff800a139e1718c8888cf1124771855a8897252c03d4431800a426403d87052131105606c90071b3217b2017c73d070e0f144b187e309ce1c1c017414d8b6a1f8a05dc0d902f605dc0a684c3017510464ee904f0671064600d867703210f0606887a6873b0c0c5e686fd004e3224194c3cf0d2a104412b431388ba2c12181c1ff191108de33486990d2e269422a844b032107fe11b88ab028e1c0c03d8cc707ee0efc4f483c503fe22d41018749034e0f6c2f881750652084469d8cab0fde1a9c4a1837b11a21d7c8468b6d0537201c132c40d159908de455870300f601346d688b50406084469d8fab041e201c5458a55146e1a2456f420f94ba28fc549868915cd080e3818bde827b19a4101873d110e1a5c41a84550896023c4f8819080f701ec09e870316520f1464441478e062f3209ec32719120994013829f15b6298c58b814714fe076403d8237165e083c3e4813d0b9211cc181804c841f298c03d814714fe08dc1328027053e2c2c29a8adb162e36d41b1820f0536210a181cb29165e09940a38a7f162e2f8c181863707b6179a11bc34f025e291209ecb210cb61b540ec8a991fda04f416782010a76) (ReplayFast.packedGroup 6 0x4544d38de91346047c11d81cd024226ac19282d7024f257402641218ca60d746048a24823f002c4dd80b50ca6267c6f489a306820d243e287c7059226aa08ac90d113a242c42b80b5022a26dc08f89ab0b4e0d041a18cb51345047e05a800b1376080c4d98033006a36f44a5899f1346031c2d68fb4822b227405a800b137630241a083630b4d02d608a89d680b30ee416d8e87055618e2005c0590016271c36789d2801702d44df851d0f6e00d401c811f023215cc471889d00b2002c09089a30db6274a090c7c50682252c43785a7134d047e02c89d70dae274a02cc0b5137e14743db86a1006e00d401c811513ae01644ed81190ae6236c46f88e50e36251c35886b3138e19643ab89cf038e1f444e187250bea3dda08cc623138501664e7811513ae02d44df851d001600dc01a8039078a271c32d80591cbd04564e180ef901e274a05ac0050127277c4e18077900e274a005c9d3138600e401b86cd0f6e02d44e38947121623843528093134e196c00589d70d4200d403b8115182e15cc2ce8623133e26fc1ba80ee822b14744df8005100e277a05ac00b13ae1b343db803700721c0c4e989b31386166403b88b917521a143588799105d024e00589d70d9a1edc01b8039138e251c485890d0d4a03c44e980750e12270c03bc9b30b32356a03ac6cd0d42268c3868e19069e04bc4cf400b80ee002c4d387bd213226fc28e86cd0f6e00dc0198035007220bc72f807511be196c1a888250e36271c4d186b30e0e274c4d98781092d002e00580778b36270a005c7bd213226fc28e86cd006e00d401c8e5f0cb6273c4e3800b13b6202c4e140758f7e309c4174073959217cc56f405598661f6457d40538ee229c2028c6ff008f19bc3b186c31eb61002010c003004220c40234003942e000c0498a228007000c4f38119143616ec50f8379016a01dc03a807300aa01440298cb50f8a1f1c28386cd0e12163c4fb811513d60f3c02282df02ce22ec50741158006279c08c8a1b0b76287c1bc87c50e1201cc03a805300ee014402a8cb50a0e0e244f987c70b1e1b341718a03022a0b7c2b741158fb201cc03a805300ee014402a80b51302196c4ff8a0f0f6e147435288bc816b046450d80030efe279a053c7a1031502961f8885d0fea18f4282874b176e3e5204ac2e11e39020616c83cf1fc1000e0018a16801b0b642f14003814a000c08a8a22800716ec50f800d13f6000c0138a030a2e02044fb807300ea014c03b805100aa08b427b8a0713d617cc0538a0b05fa15ba049c807140d00365038a17001a201c254400d810227dc039807500a601dc02880550006260450b822d012600344f1848317da27fa006c5c7180a0032049c9eb012a278c1a78092812b02044fb80950b32168c4ff4095810227dc039807500a601dc02880550006260450b86db0b4627fc1158a0e812702044fb807300ea014c03b805100aa000c4c08a170db6024c04a89e30b66120c4ff85b9078602d418a88c101c2117a040c07300ea014c03b805100aa000c2dd8a1f045a281c08a8a23095204bc27b89e313d60d3c0408d570add0206049809513f6145c2f985a9010104565038807142d02d6714857f141d029e039807500a601dc02880550006260432d86d5119e1694503400380ee01d4039805500a2014c001856e812f1bac3df40038006025a03dccdf0161000e001807b078a282a03dca1700f6029608a8a1a80f7000c3e28d5705c622d45e6834106f627ec5038a0313de27ac4f182cf108d000e00180a51435000e04b8003068201ec337822d06aa0d2c1a889e313de27ac1e78c9d079a0b641838b5519222e0405380b50d723bd2052c097045a285c08f89eb140e19bc40380a51de2288c10e82df040a1d8c4fa8f4d0992090208fca17140e000c1a189ef13ea0266403805c812f16ec50f40038006046450d86fd13ee285c2da8a1f140e16946ab89fa8007046450d86fd13ee285c029805500e601d403b805100f6141c366822d0006313443c86a51c52110c4fd85b51aae287a001c11914361bf44fb8a1700a60154039807500ee014403d85070d9a025c049800303ee08f443c86a51c52110c4fd80a50241000e08c8a1b0dfa27dc50b805300aa01cc03a807700a201ec28386cd0cde025c0498099023e21e400186a5122238a424b844308ca27ec36587570f121cc40528a1e823f046450d86fd142e014c02a807300ea01dc028807b0a0e1b34116823f024e04ac0e6811f061904ae37e89f7142e1b3409588bb0b6a287c0b3c7e5014a1f9c39789fb0be214a2095c1f50f4a27dc3378093013238a424b843708ca1b2c504843500ba1c543ff87e5143d049e50b83cf024316d450f411f93ee073408f866f012e024c04a8099017a049c7148497088619f423289fb0d9600343ab89e30f12214c0904127817a024c04a88bb1182159442c812113c6035c4fd84430255047e049809501320b6471d835d1772066c18580e1016a119424b88c110b2047c4f1812717c504ae2a185130f4d046650b8115901e281a03dc07b0df227dc37b8a1b0d9a04544f58351025627dc08c8a1a822b01ec37b8a1b0df227dc3668115023204aa08ac6f714360d5408a89e28257286c04b809301321efc4958385104a08f411f849903ee073421b8a0912c62e4208ac07b0dee286c1a0834b13de))))) (q (q (q (ReplayFast.packedGroup 6 0x375c0c040c198f211d41f59091007f13f428081a8804b001457c8d5715ae145c3f38b6f02de05e40af8387162617c43f2872f165605fc29d886b040a009458e866f007e1d8c62b8c791e9a090462e8d14804b027c54a8ad70d42196c36787b9047e386c47b88cd087a11145d181cd061e0db41b582471482297c2a080c1004908260bc83d7061103c607882f1041102ce0598ae48427199c109869883fb063c19c410986ba0204084824f0a6d07e60fc81fd04410c2e22b84a7095613d47648e5903a9035e0e38a0d04c5033606b80cd0cd62de206bc5c706ea035a13bc277095d0be655b862315710aae6ae82aa85eb146432542e18e9a0a0c6108f4c83c307840ad42dd80de11da155c10902260a4c64b42a785ba3f32152c66f0549035e06b83d51822056a152c7650e590a86047808b11d50a161428ae6853f023c3d380a10f9d0a1e074860706310a0e07a801d0e3a1fda0f1c55f0ab6325c0f1815a84ef230c08a4275957229543798b0484d7014459342638cd2221c34e41c98fc61f94309881e837f114c2db415584a6224a05dc155000a072405d8b650c163f1a09ac1bf164902ee0e483e9054e02ec00d81550a4e064c1358def082a12dc2ae855704c60eec249806b050e3b8c09a841284d7064c1f481551e2e182424982870dcd07261f480bb02aa149c2618def0f263c5c13684928177055415780bb1f260fa472540bb83920abc293819f033a347405d8dee83930abc0aa808d0a4e21f40cf83ab0392108205dc155074a392c25d8239017601c2131c01b0116149c78b82771bde146425b83ba84bf018415a842081b303640ab85ec847f027c48d883a847b2c1c5748fb90c46001457c42379a7e297c84b8a9484570b3c16b8a7d10d62aba113c1c7046d088e400805c844304640784217824221820f7ca6d0a3a29ba0f5cb1b0cb62c420e9c759102d073e6be870505f9072e6658ad08337184c64b881f0e921f920c8c80715bd062e0e58ae2830b293c5188ac91566008e370846d040203a42d083491932397c471879b00c9002e100846d07be28bc2b185de8007002c00180228063002c00180308027000c005801280fb002c001807c81ff000c07f41818006002c14141438016000c0a141678016000c61640258016000c012412b8006002c0c241278016000c4b641218016207208fc00b102904660058818822b002c0018b4881e3002c001884081df11b42c986ee81a70ee406940b5941a13440c840b183321d2a04fd03b1559024e3e287c70b7a1c32044c005042d015602a818080ef20a40f7407581621622034c3cf0d4e00d41c64039879e0db412b87e5035a00d201bc7bd0f7e1bc452e8097162100d620e82930d4d00ce38084810b7e0222005c9c3001603bc4eb400b806a00e401989bb00161a144e18075136e14542c880368017233400589cb00d226cc37e89c3012600145e689bf134e3b844db8e551b46267a03ac00b139601a477089b280d3270c034807713bd01a64e98491006626ec00589cb006a00e400289bf1386147408c85990ad6237c4128d5b0de61dfc4d140378ad621ec08c858313bd00ce00589cb0efe00cc4cf800b139636bc4d98075138e268c01b85b9138626dc17c89a713a6273c62b809f0a2226fa01bc00b139636bc4d98075138e1bb4019899f175a269c18e834f1c3221cc47c803713560d8c60489b70b5a031c034403780ea002c4e58daf1366271c3768033133e0d3c70c887116ae21cc0ec8037006a0b3c1db83251efa26da019c00b139636bc4d98075138e00dc019803500ae170432989ab134e0b3c1be89a306861bb470c81d910e62fcc6ae88f90f1a2e944db407580ea0d8c03a83410016272c37b8667006e00cc67289d31346018c4e18daf10fe2f244d9858f173e1bcc0e68d5b0d4608ea03ac00b1da6272a005c0370072002c4dd80b500ea1e343d887b913be26ac6de89c3133e03c4101894b1366268c2d986e113a6356c45c8ba905be162c35740f1816a002c4dd80750f62277c3dc89ab1b7a267c4e18005137e1e443c689c701e2268c36a811506820d744d381d91c3200ac4398edf136d045607889a30daa02d403a87b113be270c00289bf001626ec60487c7136e16f42f989b3183a1a7c09040f1816a01d43d889df138600144df800b13761ee44d58dbd0f1e00e41b388ff13a6302409489b30a1a26dc2f98c8680eb02d400589bb00ea03c44e386d30daa26cc1c989a281e3002c4dd80b500ea1b345e489b7006e00cc01a82030f8a1f0c4d983410b1e1704370899f1346252c6f489ab134e0b3c2074075801626ec05a86a1006e00e403a86590cb6273c4e381c7022a1acc3ab80f113be1d644e940f18fea1fcc7e5863880eb02d400589bb203624340788115023e049c4d180751c320d3c733899e824f047c80d8115138e243444e890b0d4a02d400589bb024e1f2c09089b2824f0d041b385a68243002c4dd80b5006600e4090411fa03604544e3890b0d4a002c4dd80b5006600e44d3811f07260dcc4d9812198121f1c4db858f1b95047e05a89a7203604544e3890511f2243400589bb0d42268c08f89ab06ba30140908c090b7a07344db8ba51365047e00589bb016a194c4cf889d01e200dc019803506920c9411d82d7039a049a08ac90d113a03c400589bb016a1a8401b8033006a) (ReplayFast.packedGroup 6 0x1fa003cadf04ce2672001cdad15720dec72089790a7200142d187c500fe26647698d7704222b7c13386cd16022efc3db846d01de236c46f857b11ca1c6c21b8439087e17542e981b7014605842568b030242046400180d70cd2071c43088c504fa3bfc1bf800686ab0b7c581433f9d4601ac360432f8f72319205bc129145e28c451c8897146e17cc632407b816e0efc03d411d86462f1c08e42e78cb62132159c65b04020c5c16788e70a150a1e2e18e82845716b4646854280ab01546444187800a19bc3b186c50d8611fc23d84d301170acc41b405581161254002808b00aa2c243e185bd0b8617241738aeb030e2b645218e79179a29f2045cb2700aa1c2453086fd163e0cbc54b82010f722c24002807f05be0b9c575808b0f8e2eb418b837b14fa0a1c521408b800a01fc28e80550e12298437e8b1f065e2a5c10087b90e062c5432d8b090b1e170c2e4818715b2290c73c861b01d20d2453e88db0f2e022c11588e6865f0154114c6fd0e121c0c1b18093016302c40acc229043902c61f8874c80ab2b14584800500fe02c4521832f0b662c540ac86a100aa0b7c7f48335030e2b6428b8bb0866b30245e4826b86f21c3202ac05501620cbc58a81590cb62cb456286e51612290c2d9800500fe0b9c5758f8f0a3a3a5c3ab8c4b04960fc4026886d152d0156058832f162a056432d8b2d158a1b94521800500aa107c3ca82df07d60b9c5758c4b1d2d056658f8159164d08ee711841682b309ac058832f14862b14584800500fe056446f82df15d627d42b8415980a229840218b2d162a1b9458485b302b20e14412849708ca28240fb815d14c229f4267834f047509ae5968ac501620cbc58a86e51612290c2d98159000a061c56c8521085e234c4128d9b04d502c65968ac5161200146ae837b030e2b642d28335163e3b4c58a852111a620946368b2708ca08743b18475049602c48434335800a01fc6ae8ad90a2e2b1458485a5030e0dec0ac8b2d0d42168c3e382e715d6370c61187b70ebe2c5407784d511e202f45938657043a071c33481a301ea1414088880484d709ac530432f94862cb46728a61158a2c24002807f065e29f419a833e865f2c245628a4319ca2984596800500fe0cbc19fcb1f09062bac16f8b26865f3394530834f05da2c24002807f0cce1bdc19780a1116a2b642fd8e8700c631ac5cf81cd00550cbe6728a61158a2cb43798159066a1bdc3338b09000a01fc1978aeb09ca16641f684371aba290c6cd88b90d0a0c6424a43358dee2f32195ca3f160a2b9c5498a7906320c9e00488da86130cfc33386f70c2d0a161428b0485e32c0413c8ae285cb295413c8a50852b2c0c57282798c52188c02e800500fd099e3ed8c890502188410e8ae50502188410e8005125e01fa0dac3f50c7900c636f80310f7d0606696859b0f7a2cdc3de8fa702e7355c58140bf9b6a1c346a6407f861205cc57d829515de02fc529807f15e209e40c68a6f15ea355c6a582df043a081456585f115ba0844310818110120f4440f8b951e9e100c1728229036a2a2455b8e79025e28d20c0c30915ea087431082df15ba05cc57d8d4b0be2355c565807f017e06345378aef0fca095c3a28175030200d4544837b04cd0ae63f28ca104ad06365da82ab027602220aec21d179a2eb402c85c30e1a11d41fa803f057102c627e81a8811701641b780b101160fd40c683ca81633f4c1da815d03ea2d1a02cc36f10d63a1c02c80b104950a5603f80bf0d5a2bda03dc363126a0f9403d8f80836b1694467413b86de0f3c0348e8b02ea095a05fc13b017e17c448b413b8276061c05fc0bf159604ee0b98afb1aae2bd205fc0bf146a1d6c55b8af715de01fc57884b11d022bcc2778adc817f14cc57b8af506f2043429c87c70b962bbc05cc2df0131027605c8697095602744b88750813b1a5c25584a70e7e37fa03fcce514a60c245778327156e02fc57986e1036a2bd4334807f05be2b742cc846d04522a24178820114de027407acf4d0e4a13f407a409d8c42013c3ab876907b2044404e813b042108a616f820507e208a20dac309043a2bd205fc1b50611028637b8667017e1bdc45a8bcd10fe199c6728e71073e0a54202822501420fb42a48fcc85e30bc41938ab706122bbc6728a5315e608043dc86e115ea01fc10e82df0c422b742cc848f08da28d46ae8acb030e08442bd83d9086e1d5c1258930864f0c2467284bd1b5a080c3818a3515ba2f3445a8a6f1512179419382cf15962bbc57d8187104239e41d986211d0e0132193c3c515e90c261ad805c85e3073c57a42cb87e221745f187f50e9a18e42be82bb0e750a5633386f709ca1b1c31c896884f32bd44f48cc709be0cac1f383e9003a0f9454483db0e5e06ec53783bf039e355c5b7874515e2045c0b7817514a61a9c12e84c106f60894579885b0cde1d9414a41cf9a4a073a12ac305055d023e047808b01e9088662e827883030fc4147835f0bd100960128b2482bf001424983a309e214aa012c7e70be21f943978d57070e2dbc3a28b1302be05d40128a7b01822ce40c083eb131e1c5c3fa4181963a196c0028af915ae145c5838aad0fb208841f88255047e31040c0422185a2001457c87d90a2e105c20c822118a60d7c1654221963a196c54a891b01be00ec52f83771481060659b88f7119a)) (q (ReplayFast.packedGroup 6 0xfac74387f509da1d2a098c3bf1aae0fac4f487e5192e184c30a828d02bd039e620820501cd04ae39e8387103e2e5422a82628247066c7cc407f95de01fc57c880f15ed005e4ec8239033205b400b411b87e20cf40ce814881e70af40cf85050039021e1f38086819f0d5c16c81b3082609fc0c78194813b0484433405b8006015200ac6f90cce016c22b88ad013a07542e18131023603cc39e801502462e443b184d90c8e033a091c6f90cce016c079873d013a07542e18b910df2199c02d80f3013a07542e190990262046c5be876302461eac413813304be34aa079c09d0256136400ac6f908ae04c4456847b01e6091400a413382621be422b88ad08f603cc12286c8825704c422b8c6102361be4333805b1872377c0aa812b07f225f2098c6f90cce027409881d10f4d03ce04e84570df2199c02d80f317c213cc75241318df2199c22b88ad1b0a06f4095c6670f4e027622b8c390df222b4333805b04a604ac0ef8e39013a04c40f1855f097a377c3b18b908263151c37c866700b63e5c2e18fa6813b152c12984570df2199c02d809d028e1d1c0258da4813b152c12986f908ae199c04e804b026226b47d3412b88ae056c0f288ac823719b412640af8176046c15781570756398c138801c807300e454b812b151500e60a1803902662a140018161152d00e60c18a8f151a2a140018a9715262a2c01c8027151206a44038a991f52061c32d80af0a2e0ca41c48a65211a2a045fa87d9117906a65488a9315160b7c24f4187951a2a140c180271512145c09980390e1a2f34441418395262a2c4038a99030621447a641839526061c54b81831516201c54c828307120e0c27e850103522a420c3c80d1515060e5498e7f093e2a2a099ca8b026604ac54b41338266050e6ab8a90826700e454583790f8e1f14384813308fa172a099c49f152500e66ae8961150a000c54b8a8b15260dec0c18a8d0f8e1f142c785c90b821b3454184a3150e04cc2218c23151e12c4524880715320b8c01c8389151202bc7a58a651502233446981d9119e1f644588b8f0876197c2ea807980f219940a14183950a000c54b8ed902c30bf454841498f0e21720a3c1a701aa078a0a0cb3b056904e61878307067e07d2080c31f0bca291a05fc6670dee087a028c2cf1636024451f8b1114ba076432d82c30559000e05f800300a202c616f8b22805b12bc01640a9832e0ea2001c0a9020202c4028800500fe1f440018267027220340a040f5843a071c33480f50e961fc40d580f682830134002807f0a2e14e458d8ae71526024451f85910a122f345d6865b0b961c0c588413980a20164054c0a900a2000c16f8e928257203454940df8b220d0c09540a981be02c429c82670271002e002807f0a2e28ac51d89551452289c2f2812b14720b3c47388d5112a236c054800a82570b3c271865b001e076447388390f3e20ec704847110e6236c4828b8f0dd2233422284410186032409541018282037c29c810104ce02c409cc0030fb604e20a0c10101be14e45e68bad0dfa172a09cc80d0e4504063d7805081ef0dec20d84170522232a06bc1c31f0d02c606f80b080af015c1b4874b1a9a1aec7c240b18162014467680b10a720d8c5f18f330b9502fe40680028163000c06b805117c602fc29c85cb041a02c206fc00301af203404840bf97c602fc02885bd116a217438686390afa146a05fc5a3027201443bb8ce5000614e44f28051000a22d404a8be305920f8a054c0931479028e0518161029101461118002800f0d240ec890280071f6c64480510fb61354054800300a2001c5818093800a1c0c1134007800601443818093000d02a6001814700a1024e02881390005014600185390fb6014438486fd0c4e035c0498a8b06ba0b641c0800d017e02a2049c0d70a72000c02886fd004e01fc28b8aff1602196c3ed86270e1239045d6836f00b2024c79d858f129e01341338509146d035e29c800300a21bf4013807f0a2e2bfc580865b13321f6c313870914aa1b3458287311c8229c407b8a8b0f72037a028cb0515fe1cc40018e410a7201440138b0100fe266432d86cf0a2e22d454587b9179a29c406f80d714aa1d6c6dc8a371c9a253a07bcb050e62000c7208a7101ee050449c87df076604020a0ca7110ea311447f8a5481ef145c58280031c822b7c3db80d71c9a04bc51b40d78cb61cc446688d311a220ec5c78939168a0bbc3ef4051960a2bfc39880031c8214e4077807f1332145c02885bd129e172451b80d7151603dc5388e4d11a224e43ef83b31f82040604a804c81ef14e4077899900fe145c00180510b7a172406b8c1f1515035e1338bcd081901463ed8c890306000c003cb0300a2061a001cb03160a03bc3ff8b0b040a087429c899900062bfc3988ab90dca2d3406b837b0b461f146bb8adf04ce001c37f80f70da21d8c3378a8b11b63d343dd8e0104821194110400381ae1f6c0018c88800f14e40138b011332001a077c7db0aed035e58280d714e214e43ff8b0b175a0d542e540d7946e031c17685390252390406b8fc5000a01fc4cc895b119a235c46888b10dd224e4077804d049602541f58e8715161884080840d0baa0eb431c81411cc90256125836320f2025449a850518a903be5828e410fb60ecc16887df177a1cc452a84d515fd035e3ed85170aee) (q (ReplayFast.packedGroup 6 0x119c054816080b30044030801500f600e41bf8055000601b456a860515a2293c5678059024e29aa036c06d1911024e292801500f60b6c1578b430b1211e421183c280db1494030801500f63a1c6ae83350c8601b41578b43025a1622036c24b1d0e18e415b8d5d07d6016429283ab074637b40cd83ba802300442dc8eec80230044134807f002a00040308c3702a201ec01c8517000601540dd8b19161e29dc58187b9059e17cc01d8863147a2fd42e0899b183a2afa030cce50b460184134807f002a00040a8807b00ce01b40018055037615341fb8b0300ba3fb41ed8625010f241c3f7406d8022018629285b900c2006c22883fb19fa01b40498359010d024e2ad806f038e0332043c00106a61872036c5b900c21494228855b19fa19ac0c48ee280c31494030852500da40d42dc855b055e09ec5e4406d8b72149400a8ba10b12140425e848a802f199c10984e50542089200ac0870dee005c00a866700da1dfc1848525014e042c1f64019946e2ae456f80e90c0e0062043c77f002e000403d8ee106a6024c29285b90812168c64483f70206121c04340938efe00043de809302aa15346a28054812701b4000807b0fda322449b83db011b1dbc2ed406d8376015402c8fc48033099c2aa8ade802f00440018055071200440018055037609a4000807b0efe24dc1df80870572199c37b81ff0bf60a7c733831c80232b4c000c01100f600e41bf800100aa000c6668a4f003201b4567801714d6049c56a406d811a01b402e408d80f600e400c87b90d42000402a800300223334134805905be024c10880f5030901b6000805500060044669401980020154001801115a233543b1824a802f000402a80030022333413482db077225747088b810b5e0e8c06980dd02d600640cb80ca8003331c00b81bb002209a45bb8b550e8a02540a685f1022e05d40b780010f4e06541d485130ace1c5c125826900f6017469d83db0bb600e4353837b053500065aa814d02de1cf45bb807b0f4a02bc38b83a7057a02d400080ab011a1414281806c81571c5c38a82af002209a43bc82f50155000600880af16aa05340b78b770e2e0e9c05a82bd07b60b340ba81170e8a1cf40008765010d00061348d3b042201fc02e87d50eae06ec03d80390f7a3ea43bc86a706f6138471a87ef06823eac0c5900f128600040b382fe816b1da40cf40af96aa05340088117002e2ddc04a82af07ee0e6c04384bf0e5902ae3d28485169e118c18240958f46060a036c5850b1a17045a14017802e2ddc5aa825d02de053200bc01104d209cc05a87e28023036c0ce801102b6149c00b8055043a3f12008c8a900da004406c81530aea036c644406d802206746878675074201b43958425012a263c6f540958022343c1d0867500da1cac21284b91152025416d816d01b61872036c0111a1e0e840ce806d131e137c5aa805501de1872036cd0f05b60044036855d0aae05ac0f6406d889a11440368071052602bc0558558815f343c0088397033a171c1e4406d80d6036c3aa401181b206740e88d0f05b6004438b83a7101201b4226849280db15742ab817703d900460ce80d903a2343c4548011015e02ec2ad855d01b601b205dc44d02ae01c2036c5c3012a01540368d0f01b2153c30e84b904aa140c24687631f8902be0ce80d903a20044055cd0f05b63574771409581762d7a03ac80100a900460ce80d903a219d4454806d00f600440bb817901aa05c41d380af0fd2041c1388721012a1124228855300e902560ce80d903a2343c036825519fa140c2e1848d003a1d8c0e14011833a03640e88011084a1c844c7855c8023067406c81d11a1e19d4036872b072a02ac2e18011080615d43b4848d060a153c671817c802301b403d819d01b2074433a80ab0b8e041c454872b0176343c1ca902b0c8a00443f480948023153c0ba82550342140c00840ab833a03640e8806b19fa15640a08449192e01d602a8fc508061f1c13587c280db03640ce807b0a4a22a4092807500da053c0e8406d8a4a16e467e806d0cea112422884250846058c81585890b0a05a419980fb0a0a192a03ac1250a4a22a406c819d00ea01c40cd80ab03520746157871f060106a6292807500e2066c68782db0b463b8a055c0ab1a1e19d425c8b5c80eb049429288a90b72067413680750aae319c0d481578f460abc2128b7080eb067429285b9024a01d41e3826d00de055c72582af16be18720abc19d0a4a16e40928075078e09b403788a9072e055c30e407584da0e8c1d387a3055e2dc45af842b00e9049629285b901b2067438981c70e2e38f40c48301074e07440388b55024a07542ad85a31bd907562dc8525084616142ee82dc824b16e4292855718ce108c6f68589024a1f1a0e8c06b131e0a220e3c4df0641070e32281a081b3036c06c41bd8a3a428c2b640d980aa092c7e240bb84e209b405d8f431e2e007427e8e6301b20e8435a41579a1e055c1d541a99a1e02ac1d5419f87fe0ff4008419d87d6355c04a419b8b72171204acfc500a901ee04a8fc500f5063e0c781ae8333000c66a401f94e22b3452a8ab9003e28da0cac83d04ad061e1898ad4830719d438c814f075101ee03d8054815302a41d1416d8aae07b42ae41618cf2147a0afc04d1559055602e8b32828f07344b141439ce20e0c3f04133877e) (ReplayFast.packedGroup 6 0x2ad42e582f91ba22eb45344021800e00042d1802107ea0a0c0288143007e2afa028c059000e2acc00180550b4600841fa828309c20b8c55a82f91aee0004026800b05ae229c03f8ac11572034c55e80271576339407a8abe804f138c3dd85f30cb606f447388631c1203b448288e9088a081c13b85d28043002c00380591566000c02a85a3156a1eec6bb837b0d06000402682d705c601fc55c85f3114e034c3fa87f70a0a1d2c08881ab083603dc12886ff19ca04dc55e8abb017a196c2b4400b800e00e46c083f1116a21743fa85050016168c02b81490222023c08d81ab195e3522005c059000e00e45f183f11b0202a42e5839f0595001e013800700720d8c11487c4800f01bc013805900a21c2437e80af000e13dc5d68f3b00aa163c001826701b1001e02c80270fda02bc214806f00a21bf438480d30002013405a806d025e3eac01080a7000e29b4514900f0a11001e7d587ed0852029c06c83111f52000402682d7000a01fc0038a37146617cc005400786223ea40328ae115be01cc00340658622186c0748dd111c63c0c032402180b200040268a5514a20b945138a470042293a05ac3110202172418b40af825e0164013806f00a20b7c03386fd186e16f45d687090d9a000402682d7000a01fc0698b1900da0ae41d68ad30a2e29dc1f080ae80a326445ef8051014f188410e829480a3029c3f68429179a00140288055016a0ae41d68b7515a502d63f68429179a014402a87c506f23eac0538311008e352c7d480d90be210340058ae11466001c528400b8622034c6e8800b01b628e2053c7ed08522f340698001009a29b40298a6b14e21a0c2c88a290a12196453b80c5201d01be01380050fda01646d68703040622d45e684290072014402a80a7052a29dc5728bcd0fda10a445a803900a201547cc85f104ca2b4c6e88a3c80a33eac000804d0006099c5648a3114d60c9c37a402780b2009c6728302804f016407d820d116a01444bd8ca5020e009c02e80b5025e2f8c24e8d3b01a2042c03783d107a63d54087896b003631740e283c0822f000402682d1058a415a087c3630672063c5f5406f86c601bc6a587eb006a32840d783ef03f901be0b28f5500de0a62068c3630f461e9406888b7103e1d3c12b87e702ea00d2085cfab004e084403f8363066e0cec1ed80e10216043c50c81910999043e01380d311b61d7c2b28943120233040c3410b804e01fc0698001009a2b240e58a6b05a206f2083c20d073903ee02c805101f6041c02a80590331041e37e803900ba0164000804d05c604bc3bf826f0f86084469d820f100e256451b868914a903ee01c805100ba009c10880b5025e3eac69d80d901f607ac61b86951a9617c4403840c81f7009c69d821100ba0004026803907ba0b5c65580d311ce38d446d81d316d90366013821101a600040268ac91462072c28440519c2a36bc013807f00ba1ff401c85bd1dda2eb467480d30a2e01444038a7114aa2bfc0ec82b316010146069805114f102d602a80030c09016602c80b501f60174081805510020362081c8f500b903ee07d8adf15ce203479440fb8b8636e416f8a5b0b862f8c01c8d5d175a000463584bd1dc21f1c1a082df16321ee461b80670a4a1f0c3668bcf0402243444e832501c22f0c23c849b19fa156c5d380ad02c102d602c8ab5016a0b7c55f40b580ba2ae44008d6900a9016605a8ab91dc2170c2b087c706c60de41b7837b00723ea402580590f861b345828b0114aa2bfc7818a71146e2c0c0ec810f1aae2d1402a40d982e6189a05ac0b501b2170c5f140d99ad201544068ac0816b357401c8561000201343de80b50b8603ec1718d570f8e3b841a0810307b60f7406c410380fe00e4000804d05ae158422740fb8b860004026856100aa3224002807f175a03be406832a81b7196c51d40b58072036c3dd8001009a0b5c13c87bd149a02d451780e9069203bc03f851d13c21a244718155113a2e3419283db04022af423a8abe81df0014171807500b9036e1bc8287145e036c5348379050e2b0404c8379050e2b043bf87c5101a0154022cd570089036e06d831901bb13fc03f40db868a1584000804d0f7a236c4718009113a01544cb84c71aae1dfc1ed80d98e9a0552010c0e90f7610cc73c80c70c020ebc1d8802105d5034e000804d0f7a1f643eb80d281ab1fcc83a863881a701fc0028154819702d40658a32816b166405a40cd901a0152065c5b3156902ee002807e816b167451740af8f7228e41738a26815701fc51d87b9016d02a63e387770b95029e00087030279024e17e8b0280f7073c02a405b80b6004457285b90f8e0de452d40118022016e6ab82df002b08cc02a401180220154572822d1792048c386401195ca07a42dc82010f720004026810d06922eb453b83c300120c5444a81c08003005402d807b01260044000835307120fdc02e83db0ede176202dc0a7022e33344f4805a814f029c00ac0151911029e77685c706f227a42cb8cc6812b096c0f940158022005400080948127004400a80010126322404ac3eb0e99024e0dd838914e2026453c406191b6372202cc5c30e060c2a008c061002216e402c806d80aa000c859405984d200041df82b8802300440308015000201641a981bb0b460efc4f483f7198e0ae464b8c9b1942149419a828d0126)))) (q (q (ReplayFast.packedGroup 6 0xe41ee85db1992201c01a4015804200643bf8007092200242fd887705c6084400b8d3b1aee01745f185cb0122332400a803595fe29545a68a7112f20b8c03f800701a6000402681d91606352c2f88dc51e96197c32e88cd11a622c45c780791c4d00666448017801201b400b803900421dfc0028009000e12443d78143017e188400c837b006a0ae456983ad16ea29da01ac02102861ebc00b877f000a0024337876308ea3d3406b814b0505006601081431ce21ebc00b877f000a002400384910f8e172c00c83f501ae0a0c2808a090042050c3d7877f1ce2002400384910f8e172c00c83f5050614040798017000a035c05f821104de0004635803900fe034c58189ed15a617cc57287bb104500663fa802903561d2a00bc02106c61ebc00c400989fe008400480351646005c0108015160500d66ab89f5191100561b187bd100e00640aa400980fe005c000804d007200246ab801500ba0f74046401580fe00246ab800118d60054010877f1aba005c3508143039218843978ca1164634cc5818a77000e1244033887700fe143c2f280070a1a00e403f803506362b9451e87bb063203a446f88e3122622743c48b8d1dd60afc1ed8419075a0bcc117820a806b001c24880cb0072236c81c40098072357400b80070002013402a823304ce0cac28e880d14e228dc00485a11d6d00a611d841a803322d41f881430fea1aec08d4017802e015401087af0205005e2f78fc4802b008437b8bc9116a00e400b87bb0246005200bc0070922008437b81e7179221fc2c78ed3068222d401c800118d6339433384e503ee005c014807f009a048c02a80ef003100a6536805303de28a43dd8b890de9005e01086f7116a339400384911792199c27283ed08a2005c0fb80391da60d04000804d000a0b8c02e82e9195601542138895001229da010c4ff004200a401a803f14d5013e16f8ad2807f00fc56a80b915a500fe000804d05a22b44003849101a608445648d771a822efc3db88db11ce0024569807b039500d603f80070922034c00087bd006a013c0aa803f1aae048c3a682cb00ce30dc1ed803918d6176c028805b0db207c2028c7bd009e055401f8d57059600e40918c37005200d400384911aba032c03f80d3000201341788ae314761474284403f806a0154014880d00fe00fc205404f8052013c6ab8cbe809f01d4014403f800e00040268a7915ce002403040358b722f8c2d18029006a01743fe803900fe18942dc800709220f0c18a80e100ea000402683dd01a6355c3e380670682111c3f7403b80aa355c58c40358b721584003849105be2f8c01c805b163100a6010800709221ef40148561159a2c042dc803502aa016c5f18038806b16e46ae8be30002013401c83dd16021ec42dc905714e2001c2488a3707860d1418a80e106462254004817300a900a6581802100fe001c000804d159a29c45808adf1aae357428e8055146e099c00485a111b62efa010c07f000e124406980010a72000c28b805500422c0482b80291aee2b7c3db8b03039e352c57f85f118c900a6003800300aa0084580800114e214e403f85170922034c02685a302522d841aa805d0f62128457f8ce50125008629c807f000e00840148b1b030e23343428dc901622b9a014c00300aa008400385a500fe17cc29c85170922034c01480350f2200ec16f85a305960ae401c83ad0f7202ac53a80c7068a2f4201dc539000e12447d4836307e222d442e82cb0152046c0a4870d049206d201ac029000e1434010807f0be600d401d821d05be188401f8a6d14e6267453a403f8a723bb400384910b9604341bc87c50b4a01fc000804d05a200fc0c582fb00a2368402780e100720cf412480a480a3001c2d285f30a2e034c000804d11b61d7c2b288e511e214fc60e8dd70192389c32b8439161a05140d286630139013e0c580070b4a01fc2f985170a721244000804d046238146d08441183a197c07588cd0aca048445888ef10ce17dc121403f800e169403f85f30a72145c24880d3054500ee01080070b4a01fc2f985390a2e12440698001059630dc63588e710c6382446d8bf5088608c42a08b0d14e6168c06380b6806b00a4010807f0be614e428b80070922034c000870d116a1f0c341803918d6172c05582df14ee30dc01d4029800e14340018055004214e403f800119ca0bf4165803918d629dc014803505c2029c3a684e107b600fc442837b0a2e0004635803914ee001c248804f0b4a17cc0268ae500a22f142a0853f1bae02f421c805711da195c0d1813701c2317c6d0405796ae1a1452d8d39088207e2028c0070002013446688d716ae1a1452d86e9064634e4702844117ca03ac0fc403f8072000c02a85e5147a019457240358052000c02a85390042339417e807f0a2e00041658c6b01a629dc0338007092225cc7cc850d0b4a17cc2d1831d0bca28f45e980c717ae00ec0e68bd111a619641d689130f4e095c3f28ecb02ea1cbc01a8b9f0f121f0415f8419108a0fcc5a186390b0d00a600180550a72008467282fd059600e43dc8b18804301fc00180550a720174010800b19ca0bf465f402180ba001c2d2851701a6000402688071636041453c80c700521282005c8071621001e0038ab91582026400582df000e2afa005c007004228bc00580591566000c02a8ab905c6) (q (ReplayFast.packedGroup 6 0xe6456f86e3001101266ab9032808b0d5c16c8045009101a61d6881f05e611540a34045808a06cc208404986ae0b6402281b3019e27747ae40458cde2e042bc8045043100b61b6806880131efc49286850662249c2b2805b00922d5c472831b11f20b3c3d488e705aa197400481db0e6a0bcc17b80c30d0e0ebc29e811900e2217c462862d005901fe39984450c76012203cc1cb1c922a72038c5651bae159428b853f087a0b4c10b85170aca23942a080a31c4d017e39e87e3070e05ec33487270e4a0a2c5ca807080b7145c2fe8e948093145c22285f8802328243b1821500221b0a022c4b3054900ce55d8ae11b922c32013cc6f0b0d003e0568bfc8003001400080bf00c6207c0124001817e022405a804500920d0402d85f10c26135c26d809500021c040198921094a200c01f8061010a00ec232801d0dde06ac05e8cc30222050c031400180b6184c04a807f0a2e02fc0228055009a02dc01a82cf0032000402f815f0fb2018c09580e7013200fc042803b001e11c4013405f80be331a02dcd4b0001011605f8055008a024c05f88070099011602280bf00be01e400c8cc700b501e605f80790001016e05d80bf02be1f64022805f0392025402a85f30086169428b80b7006a0b3c19780151f32009440f8b9509b6098c0004045817e016c02240b5816e0d3405a803480bf018c00280bf0006017c01240c181ce000a05fc0b7068e02c205cc1a707a6009205bc04f151602c44078fdc81230d4404840b5868a008a04fc85d07e2035404f8f94815706cc7cd408b88de10f42bd401b81160894393872d00361d0c27e80aa816302c453c40b38eee04cc09540b194e2203c01a40098f320022057c5d10c3102ae2e884c480ff183c03f40098f360022018c34b006102a61f88148814f0d8407c40a5879e0982050c809051d027e15d87ac813b184c0df409b9292015204ccbe9002902567ec80388127404c0aa40918f06015a047c17f0009023607e83648003000409a4089800208da043c001111d0216000823c804b0004012407d800208fa03dc0010eb901e600080c080eb000404f40738002091a037c001123501b60008fee80cf00047fb406580023eba031c001072101860008fa480bb00047ed405b80020a0202cc0011ac5015e0008a5e80ab0004583405380022632028c0010b99013e0008a94809b0004595404580022cc2021c001158500fe0008ae88077000459b403980022b5a01ac00114f5008e0008a4080430004387401980022c7200ac001162500460008710801b0004385400b80022ce2004c65d0cbe01f2003c001152a2ba45568509148100160008fa680072c94000c7bd000e12440048003000200140058155043a1dfc050815c800b2c0c0028e9300a90016004800305562ed2000c003000200ec2058001800e12443508001045a00543868019215600140038491000208b4350800900060dbc3de81550022302401c815915c900160038491000208b435080150e1a006402a80050dc200243de85610b421edc133802102aa10c403f851d00462efc01c88df001a0fc40ac871b03ee312c0594021800e1244000822d0d42005438690ab0033000c0048017879e02143f34015979a0022000c001000b001402e8105000635744038a36800b041435080031aba00540668a36800300043508005002e1a84002851d09ce01fa002c00900060dbc002807f002a14746048f2e80030434350800900060dbc0038491000200645e6805b181200e4528800d05b20fc412482c1021d0066000801780ba0024001836f1812243a000c00100160172000c6a10012005402a80170002196c65d8de9101a2972000c00708da168400485610d42005402a8267177e237c38d80d30f6e236c5e686cd000a01fc47280170bea174c0db8001009a17540a28e9710da13e415484eb01e1005e00485610d42005402a8267179a1b34003846d0b42034c000804d14aa339457f865b1d2e21b462583f1007100560048bcd008a000a005c7ed000623d46444003800600241b7800701a6024403682e3179a2eb41e785a304221b342c7801700ba006401086ff194a002c4de865b102d002e00b805d002a002a010c00900da0f3c171801502760ae200cc01719d2017200bc00900da0f3c5e682e3002a000c1b7818d04ae06b404a8370802b000c036800906de2f341e7809b1769000e004836f002a000c02a8bcd079e005c67281390d262ed200bc0070922002400a800300aa2eb42e5801705be022200bc05d002e002e0058afe802f002400a800300aa2f34084803900ba1ed4171807f0a2e001c24886cd079e04a41b780d3137a196c00c880705c6002458d801716450066171800916022c0c00bc77f02750056004800709221ef46748155175a013c2e54009800e12440048019002a168c09482e300fe00843bf801700ba000402681170ff233a428b803501ca1bdc3338ed3116a0d0401c806307ba1ed45cf845b036206e40ee86c7053a119401f86250c6618d4196827512f22d8408a80430456047421c80e3023d00fe01080070922002400b805d00321dfc171807f002a168c08b8ce9006a1bdc45a80390f6a000402683dd01ca019c0698086806b145c44c8807003f007c57f4015804200643bf82e3002e01740048007092200040268d771a7608442fd8877002a) (ReplayFast.packedGroup 5 0x1ea439e801b011e021c01b800d124e249447c868500260b343cd8fbb039a01dc6d2868100662bfa009c56500a201cc03c88e70a7e062c21b8da507be188c5a64009801e018c00080171aae00241a083570026060400e8131186e075c8198b1114ba2c6c5738a931556274404b401d80120d5c5da8113192e0a5c14981e1079e39c40a182a71b3e09043d1896f0619004e000806300120d5c5da8113192e0a5c14981e1027e355c05283cf0f5e004c3f98969004e16347b5855116863ff2009c6390c860fcc806400f80c60004052811301760dac00480af00c600040898bb506d602841f983f5003a0fac1e7820902f21e8c7cf9089194228742ba87f280132ed4089813f0b2d00060318009001e000400f8181005e004c4c48a5d16362b9c549803116461d5c02f402f87e202a43fa8f6b078a02cc010401380c602c4004800f0002024400f81810025000603180091f3217c409180b1011a007c0008a93160a2b9c56a82851cf228fc5918123078a017c2ba802f049e06d2000c0630012023400f81810002003c05880138176011c493892b124a1c6c342880f06361ea4545897916020e6456f82cf04b22c0c009838700d22ae200fc06301ce007c59140478f7e203c04d401f80c6039c819400f80c600240078b2300c60024819800f8ec6017a004c01f00c6011c00483f10fea3dac42e8049016202ec3a5809f001e021c5818ad30a2e17cc4968a3c801f0fc43fa8f6b10ba1d2c04f85050eea0ac40e48525194202ac40f8809013a137403d8ba71dc6003a00fc049008e0034031800910ba0fc43fa85050eae02c4048808701761fb43d487771aae314c0c08429014e00dc025805112561c6c04980711906007c23281fb0bc101c657f8acf00e228e200fc08701260144025800d0f52320c23281fb101e007a049cb0115a228ec038c5f31259011e031800907e211d4591806300120fc423a9032801300240238b228013024c03180b1009202440438d5701ce04cc0048c6b162201c432d8b1a8127018c02490930037050c73880bb0ec619bc7a6801b02960072024c0630092023642e83f10fea141404480931ed61dd43a5808d058e37f41de852e81270d7c1f8885d0fea14143bb8c530aea352c088819301420ce476184170a8a1cac268881e81130d7c42e87af0436046a024c0b10002011c5888a93059e01240058b1b0cb62c8c038c06301761fb43d48d5701ce10a40c081330f7e2aac72489268093018c02380111645011e0248009901e000403180b101762b3428b868d001100460a187af1ce21d8c023866f02663d34380801d0a02004450e400983022bfc5458979159a))) (q (ReplayFast.packedGroup 4 0xac06e4001801200041e7802500c5003e0048002800300046ab8012800300040078007002e018c00c800300360f14095802080330efc0124017800200e401a8055000e015c007804f00a6005403180bb0be6145c009801b01ce04cc00c803f010a057c3ec80de80270004001400f801e002c031400f801e002400380631f32009440f8b9509b6010400140119f320024012881f09b621741f887f50a0a001c01781110cce328c041400f8012001c02b801500c6002c01a81d90006003642e83f10fea141405d87ed00aa001c02b8c531aae11d407380a7085200e409980230be6057c1a782d117a5001e006800700c20194044805c800f0024003801302aa3e6405c8025103e0efc26884db04c6000a003c009000e004c0468154800f00240038002801700241e78024800f00240278015001e006432d800b001a00fc029804d0022004c0aa80bb1aae04cc28e8055010a00ec01c815f00ea01fc2f987d910da022c003807d11ce06f4238803d11ee233448280ed01d600d4203805b01fd004e3f680628023002400c803f009a010c6ab803900aa0214611400f8012000c0088062801b002406080628013424c000800f00c6044c05280bb001202bc0ba802d003e01443f6842900e6012c1e7806b0d4e0d040b7886b02f232745da872f0be2) (q (ReplayFast.packedGroup 2 0x26031800900021ebc0088060801300043d48035000e015c00a81d90012008c00980010f52019c037805d001a027a009c0010f520024011800700c61ebc738806106c20fc405481ab0051002600087a9001200e400087a900b1002600087a9006a001c02b801503b200043d48035000e015c1a7879100aa) (ReplayFast.packedGroup 1 0x1400087a90012002c036806505b2020400381e50ace08d4001400780020024005806d000e020403383cf008a003a004c0010f52002403380c100b9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223141 : (runProg 6 (evenMask 217) (s2223141,get4 s2223141 0) p2223141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  intro h53 h58 h64 h96 h112 h120 h122 h123 h125
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223141 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3267 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z907,Z3996,Z907,Z907⟩,Z1578,Z2340⟩,⟨⟨(R u71 Z302 71),Z3522,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1071 6),Z4063,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1780,(R Z2563 u58 58)⟩,⟨⟨Z519,Z3783,Z519,Z519⟩,⟨Z1301,(R Z4141 u112 112),Z1301,Z1301⟩,(R u71 Z2002 71),Z2683⟩,⟨⟨(R u7 Z691 7),Z3927,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1434,Z2211,(R u64 Z2867 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3327,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z939,Z4012,Z939,Z939⟩,(R u1 Z1647 1),Z2382⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3591,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1118 7),Z4081,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1841,Z2594⟩,⟨⟨Z553,Z3841,Z553,Z553⟩,⟨Z1344,Z4157,Z1344,Z1344⟩,(R u57 Z2080 57),Z2742⟩,⟨⟨Z735,Z3944,Z735,Z735⟩,Z1471,Z2232,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3385,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z4029,Z978,Z978⟩,Z1705,Z2425⟩,⟨⟨Z425,Z3660,Z425,Z425⟩,⟨(R Z1184 u32 32),(R Z4109 u120 120),(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1892,Z2639⟩,⟨⟨Z580,Z3882,Z580,Z580⟩,Z1375,(R Z2140 u58 58),Z2786⟩,⟨⟨(R u65 Z830 65),Z3962,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1512,Z2259,Z3098⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3446,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1025 u5 5),Z4046,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1744,(R u57 Z2502 57)⟩,⟨⟨Z474,Z3722,Z474,Z474⟩,⟨(R u121 Z1255 121),Z4125,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1958,Z2657⟩,⟨⟨(R u6 Z638 6),Z3909,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1407 96),Z2170,Z2824⟩,⟨⟨Z876,Z3978,Z876,Z876⟩,(R Z1558 u32 32),Z2309,Z3204⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u64 Z3275 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z919,(R Z4000 u112 112),Z919,Z919⟩,(R u96 Z1615 96),Z2360⟩,⟨⟨(R u71 Z310 71),Z3564,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1089 70),Z4068,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1794,Z2568⟩,⟨⟨Z525,Z3789,Z525,Z525⟩,⟨(R Z1318 u122 122),(R Z4145 u112 112),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2016,Z2693⟩,⟨⟨(R u7 Z701 7),(R Z3931 u120 120),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1448,(R Z2220 u123 123),Z2882⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3337,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z949,Z4016,Z949,Z949⟩,(R u65 Z1676 65),Z2388⟩,⟨⟨(R u65 Z396 65),Z3602,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1129 7),(R Z4085 u53 53),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1850,Z2607⟩,⟨⟨Z560,Z3861,Z560,Z560⟩,⟨Z1348,(R Z4161 u53 53),Z1348,Z1348⟩,(R u121 Z2098 121),(R Z2750 u125 125)⟩,⟨⟨(R u96 Z768 96),Z3948,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1479 u125 125),Z2236,(R u57 Z3000 57)⟩⟩,⟨⟨⟨Z187,Z3424,Z187,Z187⟩,⟨Z984,Z4033,Z984,Z984⟩,Z1721,(R Z2431 u112 112)⟩,⟨⟨Z440,Z3670,Z440,Z440⟩,⟨(R u96 Z1200 96),Z4113,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R Z1902 u69 69),(R Z2645 u123 123)⟩,⟨⟨(R Z601 u5 5),Z3897,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1383,Z2145,Z2797⟩,⟨⟨(R u65 Z837 65),Z3966,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1517,Z2269,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3498,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1035,Z4051,Z1035,Z1035⟩,Z1749,(R u121 Z2519 121)⟩,⟨⟨Z484,Z3739,Z484,Z484⟩,⟨(R u121 Z1261 121),Z4129,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1973 7),Z2661⟩,⟨⟨(R u70 Z661 70),Z3915,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1411,Z2191,Z2846⟩,⟨⟨Z886,Z3982,Z886,Z886⟩,(R u96 Z1563 96),(R Z2325 u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z925,Z4004,Z925,Z925⟩,(R u96 Z1621 96),Z2365⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3570,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1097 70),(R Z4072 u53 53),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1799,Z2579⟩,⟨⟨Z533,Z3828,Z533,Z533⟩,⟨Z1322,(R Z4149 u120 120),Z1322,Z1322⟩,(R (R Z2061 u112 112) u120 120),(R Z2699 u120 120)⟩,⟨⟨(R u71 Z720 71),Z3935,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1456,Z2224,(R u57 Z2922 57)⟩⟩,⟨⟨⟨Z88,Z3353,Z88,Z88⟩,⟨Z954,Z4021,Z954,Z954⟩,(R u65 Z1684 65),Z2395⟩,⟨⟨(R u65 Z405 65),Z3620,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1146 71),Z4089,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1877 u5 5) u53 53),Z2618⟩,⟨⟨Z567,Z3868,Z567,Z567⟩,⟨Z1354,Z4165,Z1354,Z1354⟩,(R u121 Z2106 121),Z2764⟩,⟨⟨Z792,Z3952,Z792,Z792⟩,Z1487,Z2240,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3433,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z996,Z4038,Z996,Z996⟩,Z1727,Z2450⟩,⟨⟨Z457,Z3710,Z457,Z457⟩,⟨(R u57 Z1223 57),Z4117,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1940 70),Z2649⟩,⟨⟨Z616,Z3901,Z616,Z616⟩,Z1390,Z2156,(R Z2803 u120 120)⟩,⟨⟨Z849,(R Z3970 u53 53),Z849,Z849⟩,(R u96 Z1522 96),Z2276,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3508,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1045,(R Z4055 u112 112),Z1045,Z1045⟩,Z1763,(R u121 Z2528 121)⟩,⟨⟨Z500,Z3760,Z500,Z500⟩,⟨Z1290,Z4133,Z1290,Z1290⟩,Z1979,Z2665⟩,⟨⟨(R u70 Z670 70),Z3919,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1415,Z2195,(R Z2853 u120 120)⟩,⟨⟨Z895,Z3986,Z895,Z895⟩,(R u96 Z1567 96),Z2329,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3321,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z931,(R Z4008 u120 120),Z931,Z931⟩,(R (R u96 Z1637 96) u128 128),(R Z2377 u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3577,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1103 70),Z4076,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1825,(R Z2589 u122 122)⟩,⟨⟨Z544,Z3835,Z544,Z544⟩,⟨Z1334,(R Z4153 u53 53),Z1334,Z1334⟩,(R u57 Z2072 57),Z2733⟩,⟨⟨(R u71 Z727 71),Z3939,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1462,Z2228,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3376,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z974,Z4025,Z974,Z974⟩,Z1695,Z2420⟩,⟨⟨(R u65 Z412 65),Z3652,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1153 71),(R Z4105 u112 112),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1884,Z2626⟩,⟨⟨Z575,Z3876,Z575,Z575⟩,(R Z1371 u123 123),Z2117,Z2768⟩,⟨⟨(R u65 Z821 65),Z3958,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1508 96),Z2252,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3439,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1001,Z4042,Z1001,Z1001⟩,Z1736,Z2488⟩,⟨⟨Z466,Z3716,Z466,Z466⟩,⟨(R u121 Z1246 121),Z4121,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1947 70),Z2653⟩,⟨⟨(R Z627 u69 69),Z3905,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1403,(R Z2166 u122 122),Z2811⟩,⟨⟨Z860,Z3974,Z860,Z860⟩,Z1532,Z2303,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3514,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1054 u69 69),(R Z4059 u120 120),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1774,Z2537⟩,⟨⟨Z506,Z3776,Z506,Z506⟩,⟨(R Z1294 u58 58),Z4137,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1994 71),Z2676⟩,⟨⟨(R u70 Z677 70),(R Z3923 u112 112),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1419 96),Z2200,(R Z2857 u120 120)⟩,⟨⟨Z900,Z3992,Z900,Z900⟩,Z1572,Z2334,(R (R Z3262 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3269 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z911,Z3997,Z911,Z911⟩,Z1579,Z2341⟩,⟨⟨(R u71 Z303 71),Z3545,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1073 6),Z4065,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1783,(R Z2565 u58 58)⟩,⟨⟨Z521,Z3784,Z521,Z521⟩,⟨Z1303,(R (R Z4142 u53 53) u112 112),Z1303,Z1303⟩,(R u71 Z2003 71),Z2687⟩,⟨⟨(R u7 Z694 7),Z3928,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1436,Z2214,(R u64 Z2868 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3331,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z942,Z4013,Z942,Z942⟩,(R u65 Z1670 65),Z2383⟩,⟨⟨(R u1 Z373 1),Z3593,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1120 7),(R Z4082 u112 112),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1847,Z2598⟩,⟨⟨Z554,Z3854,Z554,Z554⟩,⟨Z1345,(R (R Z4158 u53 53) u120 120),Z1345,Z1345⟩,(R u57 Z2081 57),Z2745⟩,⟨⟨Z739,Z3945,Z739,Z739⟩,(R Z1476 u125 125),Z2233,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z161,Z3386,Z161,Z161⟩,⟨Z979,Z4030,Z979,Z979⟩,Z1707,Z2427⟩,⟨⟨Z431,Z3663,Z431,Z431⟩,⟨(R Z1187 u32 32),Z4110,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1895,(R Z2641 u123 123)⟩,⟨⟨Z590,Z3883,Z590,Z590⟩,Z1377,(R Z2141 u58 58),Z2787⟩,⟨⟨(R u65 Z832 65),(R Z3963 u112 112),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1513,Z2263,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3454,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4047,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1745,(R u57 Z2503 57)⟩,⟨⟨Z477,Z3724,Z477,Z477⟩,⟨(R u121 Z1257 121),Z4126,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u7 Z1962 7),Z2658⟩,⟨⟨(R u6 Z650 6),Z3910,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1408 96),Z2179,Z2843⟩,⟨⟨Z878,Z3979,Z878,Z878⟩,(R Z1559 u32 32),Z2313,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3276 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z4001,Z921,Z921⟩,(R u96 Z1616 96),Z2361⟩,⟨⟨(R u71 Z311 71),Z3566,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1091 70),(R Z4069 u112 112),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1795,Z2570⟩,⟨⟨Z526,Z3791,Z526,Z526⟩,⟨(R Z1319 u122 122),(R Z4146 u112 112),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2019,(R Z2695 u120 120)⟩,⟨⟨(R u7 Z703 7),(R Z3932 u120 120),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1450,(R Z2221 u123 123),(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3339,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z950,Z4017,Z950,Z950⟩,(R u65 Z1679 65),Z2389⟩,⟨⟨(R u65 Z399 65),Z3609,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1139 71),(R Z4086 u120 120),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1851,Z2615⟩,⟨⟨Z564,Z3862,Z564,Z564⟩,⟨Z1350,(R Z4162 u120 120),Z1350,Z1350⟩,(R u121 Z2100 121),(R Z2751 u125 125)⟩,⟨⟨(R u96 Z771 96),Z3949,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1480 u125 125),Z2237,(R u57 Z3001 57)⟩⟩,⟨⟨⟨Z188,Z3425,Z188,Z188⟩,⟨Z986,Z4034,Z986,Z986⟩,Z1722,(R Z2432 u112 112)⟩,⟨⟨Z450,Z3680,Z450,Z450⟩,⟨(R Z1212 u120 120),Z4114,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u6 Z1915 6),(R Z2646 u123 123)⟩,⟨⟨(R Z602 u5 5),Z3898,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1384,Z2147,(R Z2800 u120 120)⟩,⟨⟨Z840,Z3967,Z840,Z840⟩,(R u96 Z1518 96),(R Z2271 u112 112),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3500,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,Z4052,Z1037,Z1037⟩,Z1752,(R u121 Z2522 121)⟩,⟨⟨Z490,Z3749,Z490,Z490⟩,⟨Z1263,Z4130,Z1263,Z1263⟩,(R u7 Z1974 7),Z2662⟩,⟨⟨(R u70 Z664 70),Z3916,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1412 96),Z2192,Z2847⟩,⟨⟨Z889,Z3983,Z889,Z889⟩,(R u96 Z1564 96),(R Z2326 u125 125),(R (R Z3210 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,(R Z4005 u53 53),Z926,Z926⟩,(R u96 Z1634 96),Z2372⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3572,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1099 70),(R Z4073 u120 120),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1820,Z2580⟩,⟨⟨Z534,Z3829,Z534,Z534⟩,⟨Z1328,Z4150,Z1328,Z1328⟩,Z2064,Z2727⟩,⟨⟨(R u71 Z721 71),Z3936,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1457,Z2225,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3372,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z4022,Z958,Z958⟩,(R u65 Z1685 65),Z2396⟩,⟨⟨(R u65 Z408 65),Z3645,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1148 71),Z4102,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1880,Z2619⟩,⟨⟨Z568,Z3873,Z568,Z568⟩,⟨Z1356,Z4166,Z1356,Z1356⟩,(R u121 Z2107 121),Z2765⟩,⟨⟨(R u1 Z795 1),Z3955,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,Z2241,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3434,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z998,Z4039,Z998,Z998⟩,Z1730,(R u64 Z2451 64)⟩,⟨⟨Z459,Z3712,Z459,Z459⟩,⟨(R u57 Z1225 57),(R Z4118 u53 53),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1941 70),Z2650⟩,⟨⟨Z618,Z3902,Z618,Z618⟩,Z1391,Z2158,Z2804⟩,⟨⟨Z854,(R Z3971 u120 120),Z854,Z854⟩,(R u96 Z1523 96),Z2297,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3509,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1048,Z4056,Z1048,Z1048⟩,Z1769,(R u121 Z2529 121)⟩,⟨⟨Z501,Z3763,Z501,Z501⟩,⟨(R Z1291 u58 58),Z4134,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1988 71),Z2666⟩,⟨⟨(R u70 Z673 70),Z3920,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1416,Z2196,(R Z2854 u120 120)⟩,⟨⟨Z896,Z3987,Z896,Z896⟩,(R u96 Z1569 96),Z2330,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3322,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z933,Z4009,Z933,Z933⟩,(R (R u96 Z1638 96) u128 128),(R Z2378 u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3578,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1105,Z4078,Z1105,Z1105⟩,Z1828,(R Z2591 u122 122)⟩,⟨⟨Z550,Z3837,Z550,Z550⟩,⟨Z1336,(R Z4154 u120 120),Z1336,Z1336⟩,(R u57 Z2074 57),Z2736⟩,⟨⟨(R u71 Z729 71),Z3941,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1465,Z2229,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3380,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z975,Z4026,Z975,Z975⟩,Z1696,Z2421⟩,⟨⟨Z417,Z3653,Z417,Z417⟩,⟨(R u71 Z1155 71),Z4106,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1886,Z2627⟩,⟨⟨Z577,Z3879,Z577,Z577⟩,(R Z1372 u123 123),Z2126,Z2770⟩,⟨⟨(R u65 Z824 65),Z3959,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1509 96),Z2253,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3441,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1002,(R Z4043 u53 53),Z1002,Z1002⟩,Z1741,(R u57 Z2490 57)⟩,⟨⟨Z468,Z3718,Z468,Z468⟩,⟨(R u121 Z1249 121),Z4122,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1949 70),Z2654⟩,⟨⟨(R Z628 u69 69),Z3906,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1404,(R Z2167 u122 122),Z2812⟩,⟨⟨Z863,Z3975,Z863,Z863⟩,Z1534,Z2304,Z3158⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3515,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1056 u69 69),Z4060,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1775,Z2541⟩,⟨⟨Z507,Z3778,Z507,Z507⟩,⟨(R Z1295 u58 58),Z4138,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1997 71),Z2677⟩,⟨⟨(R u70 Z679 70),(R Z3924 u112 112),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1420 96),Z2201,(R u64 Z2861 64)⟩,⟨⟨Z902,Z3993,Z902,Z902⟩,Z1573,Z2335,(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3270 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z913,Z3998,Z913,Z913⟩,Z1586,Z2342⟩,⟨⟨(R u71 Z308 71),Z3547,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1076 6),Z4066,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1786,(R Z2566 u58 58)⟩,⟨⟨Z522,Z3786,Z522,Z522⟩,⟨Z1312,(R (R Z4143 u112 112) u120 120),Z1312,Z1312⟩,(R u71 Z2004 71),Z2688⟩,⟨⟨(R u7 Z695 7),(R Z3929 u53 53),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1444,(R Z2217 u123 123),(R u64 Z2873 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3333,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z945,Z4014,Z945,Z945⟩,(R u65 Z1673 65),Z2385⟩,⟨⟨(R u1 Z379 1),Z3596,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1122 7),Z4083,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1848,Z2603⟩,⟨⟨Z556,Z3858,Z556,Z556⟩,⟨Z1346,(R Z4159 u53 53),Z1346,Z1346⟩,(R u121 Z2093 121),(R Z2747 u125 125)⟩,⟨⟨(R Z760 u32 32),Z3946,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1477 u125 125),Z2234,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z163,Z3401,Z163,Z163⟩,⟨Z980,Z4031,Z980,Z980⟩,Z1710,(R Z2429 u112 112)⟩,⟨⟨Z433,Z3665,Z433,Z433⟩,⟨(R u96 Z1191 96),Z4111,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R Z1900 u69 69),(R Z2642 u123 123)⟩,⟨⟨Z596,Z3895,Z596,Z596⟩,Z1378,(R Z2143 u58 58),Z2788⟩,⟨⟨(R u65 Z834 65),(R Z3964 u112 112),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1514,Z2264,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3469,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1032,Z4048,Z1032,Z1032⟩,Z1746,(R Z2511 u53 53)⟩,⟨⟨Z480,Z3733,Z480,Z480⟩,⟨(R u121 Z1258 121),(R Z4127 u53 53),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u7 Z1965 7),Z2659⟩,⟨⟨(R u6 Z651 6),Z3911,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1409,Z2183,Z2844⟩,⟨⟨Z880,Z3980,Z880,Z880⟩,(R u96 Z1561 96),Z2317,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3278 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,Z4002,Z922,Z922⟩,(R u96 Z1618 96),Z2362⟩,⟨⟨(R u71 Z312 71),Z3568,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1093 70),Z4070,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1797,Z2571⟩,⟨⟨Z527,Z3792,Z527,Z527⟩,⟨(R Z1320 u122 122),Z4147,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2028,(R Z2696 u120 120)⟩,⟨⟨(R u71 Z714 71),Z3933,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1451,(R Z2222 u123 123),(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3341,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z951,Z4018,Z951,Z951⟩,(R u65 Z1681 65),Z2393⟩,⟨⟨(R u65 Z402 65),Z3610,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1142 71),Z4087,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1852,Z2616⟩,⟨⟨Z565,Z3863,Z565,Z565⟩,⟨Z1351,(R Z4163 u120 120),Z1351,Z1351⟩,(R u121 Z2102 121),(R Z2752 u125 125)⟩,⟨⟨(R u96 Z777 96),Z3950,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1481,Z2238,(R u57 Z3002 57)⟩⟩,⟨⟨⟨Z189,Z3427,Z189,Z189⟩,⟨Z989,Z4036,Z989,Z989⟩,Z1724,(R Z2433 u112 112)⟩,⟨⟨Z451,Z3707,Z451,Z451⟩,⟨Z1216,(R Z4115 u112 112),Z1216,Z1216⟩,(R u70 Z1935 70),Z2647⟩,⟨⟨Z610,Z3899,Z610,Z610⟩,Z1385,Z2150,(R Z2801 u120 120)⟩,⟨⟨Z845,Z3968,Z845,Z845⟩,(R u96 Z1519 96),(R Z2272 u112 112),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3501,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z4053,Z1039,Z1039⟩,Z1754,(R u121 Z2523 121)⟩,⟨⟨Z493,Z3758,Z493,Z493⟩,⟨Z1269,Z4131,Z1269,Z1269⟩,(R u7 Z1976 7),Z2663⟩,⟨⟨(R u70 Z667 70),Z3917,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1413 96),Z2193,Z2849⟩,⟨⟨Z892,Z3984,Z892,Z892⟩,(R u96 Z1565 96),(R Z2327 u125 125),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z928,(R Z4006 u53 53),Z928,Z928⟩,(R (R u96 Z1635 96) u128 128),Z2374⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3574,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1100 70),Z4074,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1823,Z2583⟩,⟨⟨Z535,Z3830,Z535,Z535⟩,⟨Z1330,Z4151,Z1330,Z1330⟩,(R u57 Z2067 57),Z2729⟩,⟨⟨(R u71 Z723 71),Z3937,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1459,Z2226,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3373,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,Z4023,Z972,Z972⟩,Z1687,Z2398⟩,⟨⟨(R u65 Z409 65),Z3647,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1150 71),Z4103,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1881,Z2621⟩,⟨⟨Z569,Z3874,Z569,Z569⟩,⟨Z1365,Z4167,Z1365,Z1365⟩,(R u121 Z2109 121),Z2766⟩,⟨⟨(R u1 Z802 1),Z3956,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1505 u32 32),Z2242,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3436,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z999,(R Z4040 u112 112),Z999,Z999⟩,Z1731,(R u64 Z2455 64)⟩,⟨⟨Z460,Z3713,Z460,Z460⟩,⟨(R u57 Z1226 57),(R Z4119 u120 120),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1944 70),Z2651⟩,⟨⟨Z622,Z3903,Z622,Z622⟩,Z1395,Z2161,(R Z2805 u120 120)⟩,⟨⟨Z856,(R Z3972 u120 120),Z856,Z856⟩,Z1525,Z2299,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3510,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1051 u69 69),Z4057,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1772,(R u121 Z2531 121)⟩,⟨⟨Z503,Z3774,Z503,Z503⟩,⟨(R Z1292 u58 58),(R Z4135 u53 53),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1991 71),Z2667⟩,⟨⟨(R u70 Z674 70),Z3921,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1417,Z2197,(R Z2855 u120 120)⟩,⟨⟨Z897,Z3988,Z897,Z897⟩,(R u96 Z1570 96),Z2332,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3323,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z935,Z4010,Z935,Z935⟩,(R (R u96 Z1639 96) u128 128),(R Z2379 u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3579,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1110,Z4079,Z1110,Z1110⟩,Z1833,(R Z2592 u122 122)⟩,⟨⟨Z551,Z3839,Z551,Z551⟩,⟨Z1339,Z4155,Z1339,Z1339⟩,(R u57 Z2076 57),Z2738⟩,⟨⟨(R u71 Z730 71),Z3942,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1466,Z2230,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3382,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R Z4027 u53 53),Z976,Z976⟩,Z1701,Z2422⟩,⟨⟨Z421,Z3656,Z421,Z421⟩,⟨(R u71 Z1156 71),Z4107,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1889,Z2630⟩,⟨⟨Z578,Z3880,Z578,Z578⟩,(R Z1373 u123 123),Z2135,Z2784⟩,⟨⟨(R u65 Z826 65),Z3960,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1510 96),Z2257,Z3052⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3443,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1003,(R Z4044 u120 120),Z1003,Z1003⟩,Z1742,(R u57 Z2496 57)⟩,⟨⟨Z469,Z3719,Z469,Z469⟩,⟨(R u121 Z1251 121),Z4123,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1950 70),Z2655⟩,⟨⟨(R Z632 u69 69),Z3907,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1405,(R Z2168 u122 122),Z2813⟩,⟨⟨Z873,Z3976,Z873,Z873⟩,Z1547,Z2306,(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3517,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1057,Z4061,Z1057,Z1057⟩,Z1777,Z2560⟩,⟨⟨Z510,Z3780,Z510,Z510⟩,⟨Z1297,Z4139,Z1297,Z1297⟩,(R u71 Z1999 71),Z2681⟩,⟨⟨Z682,Z3925,Z682,Z682⟩,Z1421,Z2203,Z2863⟩,⟨⟨Z903,Z3994,Z903,Z903⟩,Z1575,Z2336,(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3272 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z916,(R Z3999 u112 112),Z916,Z916⟩,(R u96 Z1614 96),Z2353⟩,⟨⟨(R u71 Z309 71),Z3563,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1086 70),Z4067,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1789,(R Z2567 u58 58)⟩,⟨⟨Z524,Z3787,Z524,Z524⟩,⟨(R Z1317 u122 122),(R Z4144 u112 112),(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2005,Z2689⟩,⟨⟨(R u7 Z697 7),(R Z3930 u53 53),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1445,(R Z2219 u123 123),Z2875⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3335,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z947,Z4015,Z947,Z947⟩,(R u65 Z1675 65),Z2387⟩,⟨⟨Z391,Z3598,Z391,Z391⟩,⟨(R u7 Z1127 7),Z4084,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1849,Z2604⟩,⟨⟨Z557,Z3859,Z557,Z557⟩,⟨Z1347,(R Z4160 u53 53),Z1347,Z1347⟩,(R u121 Z2096 121),(R Z2748 u125 125)⟩,⟨⟨(R Z763 u32 32),Z3947,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1478 u125 125),Z2235,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z164,Z3422,Z164,Z164⟩,⟨Z981,Z4032,Z981,Z981⟩,Z1720,(R Z2430 u112 112)⟩,⟨⟨Z437,Z3666,Z437,Z437⟩,⟨(R u96 Z1194 96),Z4112,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R Z1901 u69 69),(R Z2644 u123 123)⟩,⟨⟨Z599,Z3896,Z599,Z599⟩,Z1379,Z2144,Z2796⟩,⟨⟨(R u65 Z835 65),Z3965,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1516,Z2265,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3472,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1034,Z4049,Z1034,Z1034⟩,Z1748,(R u121 Z2516 121)⟩,⟨⟨Z481,Z3735,Z481,Z481⟩,⟨(R u121 Z1260 121),(R Z4128 u120 120),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1971 7),Z2660⟩,⟨⟨Z656,Z3912,Z656,Z656⟩,Z1410,Z2185,Z2845⟩,⟨⟨Z882,Z3981,Z882,Z882⟩,(R u96 Z1562 96),(R Z2323 u125 125),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3281 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,Z4003,Z924,Z924⟩,(R u96 Z1619 96),Z2363⟩,⟨⟨(R u71 Z313 71),Z3569,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1095 70),Z4071,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1798,Z2573⟩,⟨⟨Z529,Z3823,Z529,Z529⟩,⟨(R Z1321 u122 122),(R Z4148 u53 53),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2038,(R Z2698 u120 120)⟩,⟨⟨(R u71 Z717 71),Z3934,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1453,Z2223,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3351,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z952,Z4020,Z952,Z952⟩,(R u65 Z1682 65),Z2394⟩,⟨⟨(R u65 Z403 65),Z3613,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1144 71),Z4088,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1875 u5 5) u53 53),Z2617⟩,⟨⟨Z566,Z3866,Z566,Z566⟩,⟨Z1353,(R Z4164 u120 120),Z1353,Z1353⟩,(R u121 Z2104 121),Z2753⟩,⟨⟨(R Z787 u112 112),Z3951,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1486,Z2239,(R u57 Z3003 57)⟩⟩,⟨⟨⟨Z190,Z3432,Z190,Z190⟩,⟨Z990,Z4037,Z990,Z990⟩,Z1725,(R u64 Z2445 64)⟩,⟨⟨Z453,Z3708,Z453,Z453⟩,⟨(R u57 Z1220 57),Z4116,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1938 70),Z2648⟩,⟨⟨Z612,Z3900,Z612,Z612⟩,Z1389,Z2154,(R Z2802 u120 120)⟩,⟨⟨Z847,(R Z3969 u53 53),Z847,Z847⟩,(R u96 Z1520 96),(R Z2274 u112 112),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3503,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4054,Z1041,Z1041⟩,Z1760,(R u121 Z2525 121)⟩,⟨⟨Z495,Z3759,Z495,Z495⟩,⟨Z1274,(R Z4132 u112 112),Z1274,Z1274⟩,(R u7 Z1977 7),Z2664⟩,⟨⟨(R u70 Z668 70),Z3918,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1414 96),Z2194,Z2850⟩,⟨⟨Z894,Z3985,Z894,Z894⟩,(R u96 Z1566 96),(R Z2328 u125 125),Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3320,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z929,(R Z4007 u120 120),Z929,Z929⟩,(R (R u96 Z1636 96) u128 128),(R Z2376 u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3575,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1102 70),Z4075,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1824,(R Z2588 u122 122)⟩,⟨⟨Z537,Z3833,Z537,Z537⟩,⟨Z1332,Z4152,Z1332,Z1332⟩,(R u57 Z2070 57),Z2730⟩,⟨⟨(R u71 Z726 71),Z3938,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1460,Z2227,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3375,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R Z4024 u112 112),Z973,Z973⟩,Z1693,Z2419⟩,⟨⟨(R u65 Z411 65),Z3651,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1152 71),Z4104,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1883,Z2624⟩,⟨⟨Z574,Z3875,Z574,Z574⟩,(R Z1370 u123 123),Z2112,Z2767⟩,⟨⟨(R u1 Z806 1),Z3957,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1507 u32 32),Z2251,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3437,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1000,Z4041,Z1000,Z1000⟩,Z1733,Z2457⟩,⟨⟨Z463,Z3715,Z463,Z463⟩,⟨(R u57 Z1229 57),Z4120,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1946 70),Z2652⟩,⟨⟨Z625,Z3904,Z625,Z625⟩,(R u96 Z1402 96),(R Z2164 u122 122),Z2806⟩,⟨⟨Z858,Z3973,Z858,Z858⟩,Z1526,Z2301,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3512,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1053 u69 69),(R Z4058 u53 53),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1773,(R u121 Z2532 121)⟩,⟨⟨Z504,Z3775,Z504,Z504⟩,⟨(R Z1293 u58 58),(R Z4136 u120 120),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1993 71),Z2675⟩,⟨⟨(R u70 Z676 70),Z3922,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1418 96),Z2198,(R Z2856 u120 120)⟩,⟨⟨Z898,Z3991,Z898,Z898⟩,Z1571,Z2333,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3324,Z35,Z35⟩,⟨Z937,Z4011,Z937,Z937⟩,Z1640,(R Z2381 u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3589,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1116 7),Z4080,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1839,(R Z2593 u122 122)⟩,⟨⟨Z552,Z3840,Z552,Z552⟩,⟨Z1342,Z4156,Z1342,Z1342⟩,(R u57 Z2078 57),Z2739⟩,⟨⟨(R u71 Z732 71),Z3943,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1468,Z2231,(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3384,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,(R Z4028 u120 120),Z977,Z977⟩,Z1704,Z2424⟩,⟨⟨Z424,Z3658,Z424,Z424⟩,⟨Z1163,(R Z4108 u53 53),Z1163,Z1163⟩,Z1890,Z2636⟩,⟨⟨Z579,Z3881,Z579,Z579⟩,(R Z1374 u123 123),(R Z2138 u58 58),Z2785⟩,⟨⟨(R u65 Z828 65),Z3961,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1511 96),Z2258,(R Z3076 u58 58)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3445,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1004,Z4045,Z1004,Z1004⟩,Z1743,(R u57 Z2497 57)⟩,⟨⟨Z472,Z3721,Z472,Z472⟩,⟨(R u121 Z1252 121),(R Z4124 u112 112),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1951 70),Z2656⟩,⟨⟨Z633,Z3908,Z633,Z633⟩,(R u96 Z1406 96),(R Z2169 u122 122),Z2823⟩,⟨⟨Z875,Z3977,Z875,Z875⟩,Z1552,Z2307,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3519,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),Z4062,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1778,(R Z2562 u58 58)⟩,⟨⟨Z516,Z3782,Z516,Z516⟩,⟨Z1300,(R Z4140 u112 112),Z1300,Z1300⟩,(R u71 Z2000 71),Z2682⟩,⟨⟨Z686,Z3926,Z686,Z686⟩,Z1428,Z2205,Z2866⟩,⟨⟨Z905,Z3995,Z905,Z905⟩,Z1576,Z2337,(R u64 Z3266 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223141 ok2223141)
