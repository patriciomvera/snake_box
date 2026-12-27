import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2436973 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 140203773386943) (lf 155655) (lf 155655)) (node (lf 125905692565667) (lf 589841) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866551) (lf 53332690001999)) (node (node (lf 1695879) (lf 3277089) (lf 1695879) (lf 1695879)) (node (lf 3020251173) (lf 131953475846196) (lf 3020251173) (lf 3020251173)) (lf 127007486173379) (lf 7181459523)) (node (node (lf 118209782210711) (lf 3490133) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363464594523139899412) (lf 138552827412566) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 53331750412365) (lf 68727060930667)) (node (node (lf 1302559) (lf 12885426181) (lf 1302559) (lf 1302559)) (lf 855787295844155546) (lf 6510288981) (lf 141303419347121))) (node (node (node (lf 73733) (lf 3195139) (lf 73733) (lf 73733)) (node (lf 100616656707747) (lf 16107044881) (lf 100616656707747) (lf 100616656707747)) (lf 11806208975238511067168) (lf 140202833862871)) (node (node (lf 3422724115) (lf 3211569) (lf 3422724115) (lf 3422724115)) (node (lf 8707709976289488486564) (lf 105565599039546) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829979639883) (lf 15369535652)) (node (node (lf 88520954912905) (lf 3440993) (lf 88520954912905) (lf 88520954912905)) (node (lf 93696104730988573316399126) (lf 128658162139236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 5839151171) (lf 139104127639725)) (node (node (lf 12819095707) (lf 16107044869) (lf 12819095707) (lf 12819095707)) (lf 106115557187765) (lf 1794139) (lf 974935))) (node (node (node (lf 40134926082057) (lf 3244301) (lf 40134926082057) (lf 40134926082057)) (node (lf 89462576903014139050622984) (lf 125354526933016) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9445602264933595545760) (lf 53332690018337)) (node (node (lf 83417800140907063963435012) (lf 3440955) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452267) (lf 123158187999296) (lf 16040452267) (lf 16040452267)) (lf 7315628109) (lf 6913040457)) (node (node (lf 120407194837147) (lf 3424627) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542169) (lf 120960776315076) (lf 69826438324327)) (node (node (lf 106113677910169) (lf 12886007872) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808194401697948) (lf 51133398294557) (lf 2089195))) (node (node (node (lf 1417373) (lf 3162391) (lf 1417373) (lf 1417373)) (node (lf 58827831894059) (lf 126455112319016) (lf 58827831894059) (lf 58827831894059)) (lf 97926681115941660810297348) (lf 141302345474265)) (node (node (lf 30238247673875) (lf 3342661) (lf 30238247673875) (lf 30238247673875)) (node (lf 8855234388183685070992) (lf 17046683720) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7449731147) (lf 1925227)) (node (node (lf 4093911069) (lf 3383707) (lf 4093911069) (lf 4093911069)) (lf 106115288703129) (lf 122060287959238) (lf 131407411994799)) (node (node (lf 87650737709102135901454371) (lf 16107233392) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823216705583) (lf 123709890928845) (lf 16980353213)))) (node (node (node (node (lf 548899) (lf 141304358904001) (lf 548899) (lf 548899)) (node (lf 125906229469349) (lf 14362001425) (lf 125906229469349) (lf 125906229469349)) (lf 9371810785588751548590) (lf 69825498701855)) (node (node (lf 927837191354318982) (lf 3227941) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009381) (lf 105565330604086) (lf 4094009381) (lf 4094009381)) (lf 1035941177349128326) (lf 7315693667)) (node (node (lf 1253401) (lf 3424599) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 126458467762266) (lf 103915996881045) (lf 103915996881045)) (lf 101553901283135817486237712) (lf 68727060930661)) (node (node (lf 6375612447) (lf 14227767301) (lf 6375612447) (lf 6375612447)) (lf 33539064504365) (lf 6510288969) (lf 1085498367919390896))) (node (node (node (lf 1122437) (lf 3293443) (lf 1122437) (lf 1122437)) (node (lf 127005875314855) (lf 17046683665) (lf 127005875314855) (lf 127005875314855)) (lf 141300197744829) (lf 122610245099727)) (node (node (lf 5570256915) (lf 3391797) (lf 5570256915) (lf 5570256915)) (node (lf 4228259887) (lf 119859250413626) (lf 4228259887) (lf 4228259887)) (lf 120410416455883) (lf 6913024039)) (node (node (lf 7969714099905612644488) (lf 3342691) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 104465954168982) (lf 128658296356966) (lf 104465954168982) (lf 104465954168982)) (lf 102157552558725185994768402) (lf 139104396091597)) (node (node (lf 14966841503) (lf 17046741118) (lf 14966841503) (lf 14966841503)) (lf 103916399665325) (lf 51133398278171) (lf 8523800631))) (node (node (node (lf 684626317392527492) (lf 3162383) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 101716705222823) (lf 138548666662936) (lf 101716705222823) (lf 101716705222823)) (lf 5033730115) (lf 12986944728738600517664)) (node (node (lf 117108257235091) (lf 3162431) (lf 117108257235091) (lf 117108257235091)) (node (lf 8781505959783715651750) (lf 131954281152576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906480331) (lf 843817)) (node (node (lf 102815008776339) (lf 3252619) (lf 102815008776339) (lf 102815008776339)) (lf 3825639449) (lf 120960574849172) (lf 69826438291503)) (node (node (lf 123705863938201) (lf 14228185172) (lf 123705863938201) (lf 123705863938201)) (lf 1564735) (lf 68725987057741) (lf 1925307))) (node (node (node (lf 253969) (lf 3293463) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 139649252048936) (lf 102816082665643) (lf 102816082665643)) (lf 125908377182403) (lf 8302034753247350751392)) (node (node (lf 84022336846697872777953286) (lf 3424585) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187619) (lf 125358553464916) (lf 3557187619) (lf 3557187619)) (lf 100949364644900102929465414) (lf 59930565173323)) (node (node (lf 6241624093) (lf 3539327) (lf 6241624093) (lf 6241624093)) (lf 864792845495992472) (lf 122060220711062) (lf 9372026984762366017710)) (node (node (lf 93469629776035) (lf 10200743953) (lf 93469629776035) (lf 93469629776035)) (lf 96111964126363120197550110) (lf 139103322218653) (lf 1720444884563640414)))) (node (node (node (node (lf 1597573) (lf 141304224555201) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 15033171985) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9371806279240076607646) (lf 69825364451359)) (node (node (lf 663569) (lf 3326247) (lf 663569) (lf 663569)) (node (lf 11611234469) (lf 119858981978166) (lf 11611234469) (lf 11611234469)) (lf 5436416071) (lf 59930162520101)) (node (node (lf 48930482233365) (lf 3391835) (lf 48930482233365) (lf 48930482233365)) (node (lf 103366241058964) (lf 139652607492186) (lf 103366241058964) (lf 103366241058964)) (lf 1008921229322190992) (lf 132507057873125)) (node (node (lf 4228112407) (lf 14630469637) (lf 4228112407) (lf 4228112407)) (lf 68723570860061) (lf 123709622509781) (lf 974931))) (node (node (node (lf 73735) (lf 3514795) (lf 73735) (lf 73735)) (node (lf 127005875364007) (lf 100065759117336) (lf 127005875364007) (lf 127005875364007)) (lf 106115557171377) (lf 140202699579551)) (node (node (lf 84672462880915) (lf 3522869) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228243495) (lf 128655343566906) (lf 4228243495) (lf 4228243495)) (lf 1053962173398221003) (lf 61029808365607)) (node (node (lf 7969822190145161560200) (lf 3457387) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515577) (lf 131957099724906) (lf 1515577) (lf 1515577)) (lf 51133264076821) (lf 8855504637150434525356)) (node (node (lf 35736342732825) (lf 11274616839) (lf 35736342732825) (lf 35736342732825)) (lf 106115557138589) (lf 14967087323) (lf 974937))) (node (node (node (lf 630801) (lf 3293455) (lf 630801) (lf 630801)) (node (lf 828759099802173604) (lf 102265856147496) (lf 828759099802173604) (lf 828759099802173604)) (lf 13624729795) (lf 123710025212121)) (node (node (lf 99516339658901) (lf 3408193) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783081) (lf 14362001480) (lf 106114751783081) (lf 106114751783081)) (lf 14832738501) (lf 7584129065)) (node (node (lf 837756402579759250) (lf 3375485) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825541145) (lf 103367511432038939215151174) (lf 132507192090799)) (node (node (lf 8264866511433774596240) (lf 14630838362) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823350956091) (lf 105180088500219139439820828) (lf 208915598770268))) (node (node (node (lf 385055) (lf 3522841) (lf 385055) (lf 385055)) (node (lf 129205167022243) (lf 12080185396) (lf 129205167022243) (lf 129205167022243)) (lf 1026937276964839556) (lf 9445746396616225063072)) (node (node (lf 100615582834835) (lf 3178833) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 138552693194836) (lf 1482805) (lf 1482805)) (lf 16040730831) (lf 58830516477995)) (node (node (lf 14832345243) (lf 10201636888) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 5973401685) (lf 7584211025)) (node (node (lf 55528894275619) (lf 12080021521) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117051) (lf 9298167940976811278492) (lf 14093884494345342271550)))) (node (node (node (node (lf 1335443) (lf 1157564759124213952) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 15435874321) (lf 56628540203047) (lf 56628540203047)) (lf 35738222010401) (lf 123710025195735)) (node (node (lf 1712273) (lf 3244331) (lf 1712273) (lf 1712273)) (node (lf 15906250925) (lf 128655075131446) (lf 15906250925) (lf 15906250925)) (lf 5436416009) (lf 130307497435301)) (node (node (lf 88520954929301) (lf 3318163) (lf 88520954929301) (lf 88520954929301)) (node (lf 93696104730989123407855654) (lf 131956428636256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6107603027) (lf 139104127639781)) (node (node (lf 10805829783) (lf 15301910628) (lf 10805829783) (lf 10805829783)) (lf 68723839311901) (lf 123159866687700) (lf 679987))) (node (node (node (lf 1122439) (lf 3227913) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 116558433779736) (lf 1384489) (lf 1384489)) (lf 141300197728417) (lf 9371950412022486253726)) (node (node (lf 29139004497941) (lf 3506487) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 12885491776) (lf 11879702695) (lf 11879702695)) (lf 6241787981) (lf 130857387475110)) (node (node (lf 50031738707987) (lf 3309935) (lf 50031738707987) (lf 50031738707987)) (node (lf 35737953558569) (lf 139654083887216) (lf 35737953558569) (lf 35737953558569)) (lf 12544200349672429617172) (lf 69826572574827)) (node (node (lf 87046200935750735069642768) (lf 12214255623) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100905971885) (lf 53332555817037) (lf 2089213))) (node (node (node (lf 9887797121271134814212) (lf 3227925) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 828759099802157192) (lf 117659019165736) (lf 828759099802157192) (lf 828759099802157192)) (lf 46734412161093) (lf 123710025179297)) (node (node (lf 6641530511650192507012) (lf 3547567) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030833321) (lf 15435874376) (lf 132503030833321) (lf 132503030833321)) (lf 1695823) (lf 925769)) (node (node (lf 1946378261) (lf 3473789) (lf 1946378261) (lf 1946378261)) (lf 106115288719529) (lf 122610110881991) (lf 140203907735759)) (node (node (lf 6644080675) (lf 15435874311) (lf 6644080675) (lf 6644080675)) (lf 69823350956063) (lf 123709890977949) (lf 17249050861))) (node (node (node (lf 1433745) (lf 3277083) (lf 1433745) (lf 1433745)) (node (lf 1053944578930204834) (lf 123157382692916) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630687948871) (lf 6778806307)) (node (node (lf 118209782161559) (lf 3277139) (lf 118209782161559) (lf 118209782161559)) (node (lf 33538930286629) (lf 125358687682646) (lf 33538930286629) (lf 33538930286629)) (lf 16040714439) (lf 13355938164155175485482)) (node (node (lf 12684861589) (lf 12080685108) (lf 12684861589) (lf 12684861589)) (lf 11584834534455803985946) (lf 5973401673) (lf 132507192107185)) (node (node (lf 88255274378863047984037892) (lf 12482723857) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117039) (lf 53332690034775) (lf 17249067199))))) (node (node (node (node (node (lf 286727) (lf 1153061708313116862) (lf 286727) (lf 286727)) (node (lf 125906229436579) (lf 1187912) (lf 125906229436579) (lf 125906229436579)) (lf 140200551833775) (lf 69825498701911)) (node (node (lf 1433759) (lf 3506467) (lf 1433759) (lf 1433759)) (node (lf 7315234859) (lf 138550545711156) (lf 7315234859) (lf 7315234859)) (lf 127008023044291) (lf 7181459491)) (node (node (lf 6715326495144419672198) (lf 3539285) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11363464596172608667668) (lf 139652339056726) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 53331750412361) (lf 68726792478821)) (node (node (lf 2214846491) (lf 12885991488) (lf 2214846491) (lf 2214846491)) (lf 1548349) (lf 53332287332377) (lf 132507057660081))) (node (node (node (lf 172037) (lf 3219847) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 16107315312) (lf 127004935774371) (lf 127004935774371)) (lf 11806208974138999439392) (lf 123710025162911)) (node (node (lf 5570207763) (lf 3260721) (lf 5570207763) (lf 5570207763)) (node (lf 1433647) (lf 12482838586) (lf 1433647) (lf 1433647)) (lf 58829979607107) (lf 129757741613220)) (node (node (lf 101715631349909) (lf 3490145) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015777091735) (lf 131956697071716) (lf 105015777091735) (lf 105015777091735)) (lf 5839151123) (lf 139104396091621)) (node (node (lf 14966579355) (lf 16107217008) (lf 14966579355) (lf 14966579355)) (lf 106115557187757) (lf 52233044189267) (lf 974903))) (node (node (node (lf 79790579942186610048679940) (lf 3260685) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121824421) (lf 126454038577176) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595480224) (lf 53332555800657)) (node (node (lf 83418980732527781374738436) (lf 3506491) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226791) (lf 125357211287616) (lf 12819226791) (lf 12819226791)) (lf 100344827939109294114947140) (lf 6913040425)) (node (node (lf 102814874558611) (lf 3473779) (lf 102814874558611) (lf 102814874558611)) (lf 4362543157) (lf 990910679573102740) (lf 69826438324303)) (node (node (lf 123705863954585) (lf 589831) (lf 123705863954585) (lf 123705863954585)) (lf 9298023808194401632412) (lf 68725718605901) (lf 2089179))) (node (node (node (lf 1679517) (lf 3211543) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 128654135607336) (lf 58827831861283) (lf 58827831861283)) (lf 97926681115943859833552900) (lf 141302345474257)) (node (node (lf 47830836387863) (lf 3162439) (lf 47830836387863) (lf 47830836387863)) (node (lf 8855301943827497320592) (lf 117661971955796) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6375989319) (lf 61030211084387)) (node (node (lf 6241394717) (lf 3408255) (lf 6241394717) (lf 6241394717)) (lf 101716973658265) (lf 122060287959190) (lf 140203773452495)) (node (node (lf 11208532131) (lf 16912449543) (lf 11208532131) (lf 11208532131)) (lf 69823216705567) (lf 139103322218709) (lf 141304224653533)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304358772929) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 14362484822) (lf 125906229502117) (lf 125906229502117)) (lf 9371810785588751548574) (lf 69825364451415)) (node (node (lf 139273) (lf 3309861) (lf 139273) (lf 139273)) (node (lf 7315234853) (lf 12214403126) (lf 7315234853) (lf 7315234853)) (lf 1035945575395639430) (lf 6778806341)) (node (node (lf 18143619768341) (lf 3490135) (lf 18143619768341) (lf 18143619768341)) (node (lf 103366442524836) (lf 128657491050586) (lf 103366442524836) (lf 103366442524836)) (lf 132505178595533) (lf 68727060930605)) (node (node (lf 2080595991) (lf 14228168788) (lf 2080595991) (lf 2080595991)) (lf 33539064504349) (lf 6510288921) (lf 9445818464107209818288))) (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (node (lf 100617059360931) (lf 17046839422) (lf 100617059360931) (lf 100617059360931)) (lf 106115691389089) (lf 140202699612375)) (node (node (lf 10134659219) (lf 3424565) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 123157785346106) (lf 7449485359) (lf 7449485359)) (lf 120410282221763) (lf 7449927751)) (node (node (lf 7969822190145161576596) (lf 3424613) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101167352037526) (lf 131956831289446) (lf 101167352037526) (lf 101167352037526)) (lf 1744981) (lf 139104396091565)) (node (node (lf 8191210140627843104918) (lf 139271) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665309) (lf 12765570287955625001034) (lf 7986798679))) (node (node (node (lf 756683911430455428) (lf 3211535) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101716168335497) (lf 139648178307096) (lf 101716168335497) (lf 101716168335497)) (lf 6644359235) (lf 12986944728738600452128)) (node (node (lf 99516339626131) (lf 3309887) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 138551351017536) (lf 1450033) (lf 1450033)) (lf 14027432133) (lf 6912811049)) (node (node (lf 120407194820755) (lf 3449251) (lf 120407194820755) (lf 120407194820755)) (lf 35737953443865) (lf 990910679573102740) (lf 110620845065368920025317422)) (node (node (lf 123708011454621) (lf 14362001415) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244535) (lf 68725987057693) (lf 1794235))) (node (node (node (lf 385041) (lf 3375385) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 100067638165556) (lf 102815948431523) (lf 102815948431523)) (lf 125908377247941) (lf 9445746397716005191840)) (node (node (lf 84023517438318590189256710) (lf 3342667) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187603) (lf 126458065109076) (lf 3557187603) (lf 3557187603)) (lf 14027448523) (lf 59930565173291)) (node (node (lf 10805813403) (lf 57349) (lf 10805813403) (lf 10805813403)) (lf 833265998702641304) (lf 1777753) (lf 9372026984762365821102)) (node (node (lf 1351717) (lf 10201735192) (lf 1351717) (lf 1351717)) (lf 106115691405495) (lf 139103053717709) (lf 1720444884563640382)))) (node (node (node (node (lf 1204359) (lf 141303419248833) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 15033573472) (lf 1368103) (lf 1368103)) (lf 1581121) (lf 69825364418639)) (node (node (lf 1187977) (lf 3457321) (lf 1187977) (lf 1187977)) (node (lf 15906218155) (lf 123157516910646) (lf 15906218155) (lf 15906218155)) (lf 4899528713) (lf 7315693605)) (node (node (lf 84628054252196339615170568) (lf 3440987) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 846777897163456660) (lf 125359358771296) (lf 846777897163456660) (lf 846777897163456660)) (lf 1080978823360118928) (lf 139104396091627)) (node (node (lf 6375596055) (lf 14630821978) (lf 6375596055) (lf 6375596055)) (lf 35738221977645) (lf 119311441764505) (lf 974899))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 6715398561535624495238) (lf 102264782405656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115557171361) (lf 8265145767599913156766)) (node (node (lf 1220629) (lf 3359031) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 131953878499386) (lf 7449468967) (lf 7449468967)) (lf 6241755211) (lf 131407143297191)) (node (node (lf 1269787) (lf 3309933) (lf 1269787) (lf 1269787)) (node (lf 35737953558581) (lf 138554169589866) (lf 35737953558581) (lf 35737953558581)) (lf 12544200349672429731908) (lf 9298240007368015970476)) (node (node (lf 53330676293661) (lf 11275395112) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472885) (lf 999920078253801626) (lf 974905))) (node (node (node (lf 368669) (lf 3326223) (lf 368669) (lf 368669)) (node (lf 792726454291169416) (lf 105564391079976) (lf 792726454291169416) (lf 792726454291169416)) (lf 111063963566275) (lf 123710025212113)) (node (node (lf 117108525703317) (lf 3440961) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030849705) (lf 14630469704) (lf 132503030849705) (lf 132503030849705)) (lf 15906480325) (lf 827465)) (node (node (lf 981886983952629915) (lf 3391869) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288719541) (lf 103367511432038939215151126) (lf 140203907735783)) (node (node (lf 8265006124671624773776) (lf 15033171975) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356211759) (lf 123709890978005) (lf 208915598770236))) (node (node (node (lf 647199) (lf 3162395) (lf 647199) (lf 647199)) (node (lf 837765199746654370) (lf 116560312827956) (lf 837765199746654370) (lf 837765199746654370)) (lf 1630279) (lf 6913040483)) (node (node (lf 118207768879251) (lf 3211601) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538930286643) (lf 139652204838996) (lf 33538930286643) (lf 33538930286643)) (lf 13893198023) (lf 13355938164705535475786)) (node (node (lf 10805813397) (lf 11274616837) (lf 10805813397) (lf 10805813397)) (lf 34638576115755) (lf 48934106603545) (lf 7583965233)) (node (node (lf 29140078370853) (lf 12080783412) (lf 29140078370853) (lf 29140078370853)) (lf 106115691372719) (lf 9298154428528259072156) (lf 14093884494345342271550)))) (node (node (node (node (lf 1597587) (lf 1157563658807279808) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 15436226662) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738221944865) (lf 123710025195727)) (node (node (lf 1204243) (lf 3260715) (lf 1204243) (lf 1204243)) (node (lf 12684992677) (lf 131953610063926) (lf 12684992677) (lf 12684992677)) (lf 5973286921) (lf 15839568068)) (node (node (lf 101715094462613) (lf 3342687) (lf 101715094462613) (lf 101715094462613)) (node (lf 93696104730989123407855638) (lf 138553498501216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5704933443) (lf 130307900350669)) (node (node (lf 12819112095) (lf 15435874309) (lf 12819112095) (lf 12819112095)) (lf 68723570810925) (lf 119311374647448) (lf 1666396739890462770))) (node (node (node (lf 1237127) (lf 3293449) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 117657945423896) (lf 26940786663461) (lf 26940786663461)) (lf 141300197695665) (lf 1843297)) (node (node (lf 46731190542357) (lf 3522871) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 116561118134336) (lf 12819243183) (lf 12819243183)) (lf 7315529805) (lf 15503769766)) (node (node (lf 10404224882845128286226) (lf 3482023) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362543159) (lf 139654889193596) (lf 4362543159) (lf 4362543159)) (lf 121510599237829) (lf 69826572574823)) (node (node (lf 87046201075363972919820304) (lf 12214919222) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 139100905971869) (lf 68725987057755) (lf 2072811))) (node (node (node (lf 1286289) (lf 3277077) (lf 1286289) (lf 1286289)) (node (lf 1400875) (lf 119858042454056) (lf 1400875) (lf 1400875)) (lf 55531042054213) (lf 141302345490641)) (node (node (lf 7822122132367603810436) (lf 3178821) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132504104607917) (lf 15704342600) (lf 132504104607917) (lf 132504104607917)) (lf 5436465223) (lf 925737)) (node (node (lf 4093878299) (lf 3506557) (lf 4093878299) (lf 4093878299)) (lf 106115288719513) (lf 122610110881943) (lf 140203907735727)) (node (node (lf 3422871587) (lf 15436144742) (lf 3422871587) (lf 3422871587)) (lf 34638576148527) (lf 121510733455565) (lf 17249050845))) (node (node (node (lf 1695889) (lf 3178785) (lf 1695889) (lf 1695889)) (node (lf 1053944579064422562) (lf 125356405981236) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 98531217785703672605851654) (lf 7181492323)) (node (node (lf 100615985488019) (lf 3375445) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363464596172608782372) (lf 126458199326806) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040845519) (lf 16040960235)) (node (node (lf 14832345237) (lf 12214255621) (lf 14832345237) (lf 14832345237)) (lf 11584825526706189451290) (lf 48934106505241) (lf 141303419363505)) (node (node (lf 95119098552483) (lf 12483436602) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117023) (lf 53332690034767) (lf 17114718431))))) (node (node (node (node (node (lf 286739) (lf 141304359002353) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 14227767313) (lf 99517413531813) (lf 99517413531813)) (lf 140200551833759) (lf 53332690001951)) (node (node (lf 1695903) (lf 3178789) (lf 1695903) (lf 1695903)) (node (lf 3288703013) (lf 139650057355316) (lf 3288703013) (lf 3288703013)) (lf 127008023109831) (lf 106993846205060452603936802)) (node (node (lf 7895918115861830975622) (lf 3359063) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 123159932829786) (lf 103916265447589) (lf 103916265447589)) (lf 53331750395977) (lf 68726792478797)) (node (node (lf 2214846487) (lf 589829) (lf 2214846487) (lf 2214846487)) (lf 35738222026805) (lf 5973385289) (lf 1153054011731837136))) (node (node (node (lf 303109) (lf 3227907) (lf 303109) (lf 303109)) (node (lf 100617059377319) (lf 16912449553) (lf 100617059377319) (lf 100617059377319)) (lf 106115691421873) (lf 140202833862863)) (node (node (lf 1812127763) (lf 3309873) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 116560715481146) (lf 3288719403) (lf 3288719403)) (lf 12175256455500821782594) (lf 1892455)) (node (node (lf 119307817394325) (lf 3514795) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015642742935) (lf 138553766936676) (lf 105015642742935) (lf 105015642742935)) (lf 6107586627) (lf 132507057823949)) (node (node (lf 12819095703) (lf 16912449541) (lf 12819095703) (lf 12819095703)) (lf 106115557187741) (lf 52233044189211) (lf 8523800679))) (node (node (node (lf 79791760533807327459983364) (lf 3293453) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716168335525) (lf 128653061865496) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933327044768) (lf 53332555800609)) (node (node (lf 86321931657363) (lf 3522875) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452263) (lf 126456722931776) (lf 16040452263) (lf 16040452263)) (lf 14027432139) (lf 925799)) (node (node (lf 120407060603027) (lf 3506547) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 120960776315028) (lf 69826438324271)) (node (node (lf 123708011454623) (lf 1105992) (lf 123708011454623) (lf 123708011454623)) (lf 9298010295745849426076) (lf 68725718605853) (lf 2089147))) (node (node (node (lf 1679533) (lf 3227927) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 131952670539816) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 117111747289283) (lf 123709890896033)) (node (node (lf 47832447000599) (lf 3211591) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 119860995244116) (lf 3691421747) (lf 3691421747)) (lf 7449731143) (lf 61030211084363)) (node (node (lf 4093878293) (lf 3441023) (lf 4093878293) (lf 4093878293)) (lf 106115288604825) (lf 118761685827734) (lf 140203773452463)) (node (node (lf 11476967587) (lf 17046683655) (lf 11476967587) (lf 11476967587)) (lf 69823216672815) (lf 123709890928797) (lf 1153060608667254972)))) (node (node (node (node (lf 1204357) (lf 141304224686305) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 14630469649) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9371810785588751483038) (lf 52232909938719)) (node (node (lf 270353) (lf 3162407) (lf 270353) (lf 270353)) (node (lf 7315365933) (lf 116560447045686) (lf 7315365933) (lf 7315365933)) (lf 44535120453701) (lf 6778806309)) (node (node (lf 48929945346069) (lf 3178841) (lf 48929945346069) (lf 48929945346069)) (node (lf 103366442524820) (lf 131956025983066) (lf 103366442524820) (lf 103366442524820)) (lf 132506252353743) (lf 68726792429613)) (node (node (lf 4228112411) (lf 14362001413) (lf 4228112411) (lf 4228112411)) (lf 68723570860085) (lf 5973286937) (lf 1153054011731607728))) (node (node (node (lf 1351813) (lf 3449251) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 92369177608216) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744825) (lf 122610245099679)) (node (node (lf 10403094675) (lf 3473717) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 125356808634426) (lf 4228243499) (lf 4228243499)) (lf 981897982156300482) (lf 7449927719)) (node (node (lf 7969822186296669536392) (lf 3359083) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 855785096552431766) (lf 138553901154406) (lf 855785096552431766) (lf 855785096552431766)) (lf 51133264076883) (lf 139104127590605)) (node (node (lf 1318945) (lf 1187975) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 12765570287955625000986) (lf 7986798647))) (node (node (node (lf 237585) (lf 3244303) (lf 237585) (lf 237585)) (node (lf 101716168319113) (lf 98967321215016) (lf 101716168319113) (lf 101716168319113)) (lf 13356277955) (lf 12986944728738332016672)) (node (node (lf 117108525670547) (lf 3350935) (lf 117108525670547) (lf 117108525670547)) (node (lf 91882494582086001678942224) (lf 139650862661696) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14832771277) (lf 925797)) (node (node (lf 120409073901723) (lf 3187075) (lf 120409073901723) (lf 120409073901723)) (lf 4362543145) (lf 1761367) (lf 132507192090855)) (node (node (lf 123708011454617) (lf 14362402902) (lf 123708011454617) (lf 123708011454617)) (lf 35738356244527) (lf 68725718556749) (lf 1144052859522465978))) (node (node (node (lf 647185) (lf 3408153) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 102266661453876) (lf 102816082649251) (lf 102816082649251)) (lf 954875284410613892) (lf 9445746397716005126304)) (node (node (lf 84023517546408279781031942) (lf 3457357) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959873587) (lf 128657088397396) (lf 3959873587) (lf 3959873587)) (lf 14027448519) (lf 61030076801099)) (node (node (lf 10537361557) (lf 139269) (lf 10537361557) (lf 10537361557)) (lf 864792845495894168) (lf 53332287348821) (lf 9372022478413690945710)) (node (node (lf 29139809902627) (lf 11274616849) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405487) (lf 139103053717661) (lf 1720444884563509310)))) (node (node (node (node (lf 1335431) (lf 1157564759124345056) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 15301640209) (lf 56628540153895) (lf 56628540153895)) (lf 35738356260921) (lf 69825364418591)) (node (node (lf 1319057) (lf 3162411) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 125356540198966) (lf 11879686309) (lf 11879686309)) (lf 5436416069) (lf 6778560549)) (node (node (lf 84628054252200188107210760) (lf 3490139) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1499191) (lf 126458870415456) (lf 1499191) (lf 1499191)) (lf 1080987069898653840) (lf 132507057873101)) (node (node (lf 6375858207) (lf 15033171973) (lf 6375858207) (lf 6375858207)) (lf 35738221977629) (lf 123709622509721) (lf 811091))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 8486285992611741450374) (lf 105563317338136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115557105825) (lf 9371954918371161129118)) (node (node (lf 29138736029715) (lf 3408183) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 138550948364346) (lf 7449600047) (lf 7449600047)) (lf 7315497035) (lf 15973802182)) (node (node (lf 50031738724379) (lf 3342701) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772813337) (lf 139653681234026) (lf 31339772813337) (lf 31339772813337)) (lf 12544200349672429731860) (lf 9298226494919463764140)) (node (node (lf 53330676293657) (lf 12080021511) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472877) (lf 1810525) (lf 729145))) (node (node (node (lf 630813) (lf 3178773) (lf 630813) (lf 630813)) (node (lf 828755251310133384) (lf 11274879016) (lf 828755251310133384) (lf 828755251310133384)) (lf 1613893) (lf 141302345490653)) (node (node (lf 117110136316053) (lf 3506497) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607919) (lf 15033172040) (lf 132504104607919) (lf 132504104607919)) (lf 15906611405) (lf 827433)) (node (node (lf 1286173) (lf 3416479) (lf 1286173) (lf 1286173)) (lf 101717107974313) (lf 103367511405016791359471638) (lf 132507192058063)) (node (node (lf 2617548835) (lf 15301640199) (lf 2617548835) (lf 2617548835)) (lf 69823350956087) (lf 123709890977997) (lf 208915598639164))) (node (node (node (lf 9961593105864873607174) (lf 3195163) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053937981860438178) (lf 117659824472116) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47833655337027) (lf 7181475939)) (node (node (lf 100615985504407) (lf 3342673) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339638579221) (lf 119861129461846) (lf 31339638579221) (lf 31339638579221)) (lf 16040714443) (lf 13355938164705535475754)) (node (node (lf 12684894365) (lf 11275378728) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051498) (lf 53332287348809) (lf 141303419363565)) (node (node (lf 55528894308389) (lf 12214255633) (lf 55528894308389) (lf 55528894308389)) (lf 106115691372703) (lf 9298167940976408625308) (lf 17249067247)))) (node (node (node (node (lf 1597603) (lf 3162371) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 15704342545) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 11806208975238779568176) (lf 123710025195679)) (node (node (lf 1543675923) (lf 3309867) (lf 1543675923) (lf 1543675923)) (node (lf 15906218149) (lf 138550679928886) (lf 15906218149) (lf 15906218149)) (lf 99135164195684672269221896) (lf 15839568036)) (node (node (lf 119307817394327) (lf 3375457) (lf 119307817394327) (lf 119307817394327)) (node (lf 93696104703966975552176150) (lf 139653010145376) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 5704933395) (lf 130307900350637)) (node (node (lf 14966595743) (lf 15436128358) (lf 14966595743) (lf 14966595743)) (lf 68723570810909) (lf 123159866687640) (lf 1040503))) (node (node (node (lf 1368199) (lf 3178765) (lf 1368199) (lf 1368199)) (node (lf 3288670245) (lf 119856968712216) (lf 3288670245) (lf 3288670245)) (lf 7121298999747529801888) (lf 53332690051161)) (node (node (lf 46732801155093) (lf 3359035) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 117660629778496) (lf 16040468655) (lf 16040468655)) (lf 6241755205) (lf 130857387475110)) (node (node (lf 10404368998033204142098) (lf 3359091) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825655849) (lf 119311307415701) (lf 69826572574799)) (node (node (lf 88521357631641) (lf 12482723847) (lf 88521357631641) (lf 88521357631641)) (lf 7084401006900703232156) (lf 51133398294605) (lf 2072795))) (node (node (node (lf 1417361) (lf 3293461) (lf 1417361) (lf 1417361)) (node (lf 58827831877675) (lf 123156577386536) (lf 58827831877675) (lf 58827831877675)) (lf 55531042086981) (lf 123710025113761)) (node (node (lf 7822230220957683957892) (lf 3195205) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607913) (lf 16107044936) (lf 132504104607913) (lf 132504104607913)) (lf 6376005711) (lf 7583899689)) (node (node (lf 6241361947) (lf 3539325) (lf 6241361947) (lf 6241361947)) (lf 101717107875993) (lf 119311441649815) (lf 140203773485287)) (node (node (lf 6644097059) (lf 15704342535) (lf 6644097059) (lf 6644097059)) (lf 34638576148511) (lf 139103053766869) (lf 16980484317))) (node (node (node (lf 1302663) (lf 3211553) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 126455917625396) (lf 1417261) (lf 1417261)) (lf 98531217821732469624815622) (lf 6913024067)) (node (node (lf 118208171532435) (lf 3391829) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363464596172608782356) (lf 128657222615126) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 8781650092566125297862) (lf 1071986469458493610)) (node (node (lf 14832607389) (lf 12214902838) (lf 14832607389) (lf 14832607389)) (lf 11584834533905444192282) (lf 5973401625) (lf 132507191877809)) (node (node (lf 99517145063587) (lf 12885426193) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309487) (lf 69825498701915) (lf 17114718399))))) (node (node (node (node (node (lf 548883) (lf 141304358904033) (lf 548883) (lf 548883)) (node (lf 125905692598437) (lf 14228267092) (lf 125905692598437) (lf 125905692598437)) (lf 7084410014100092207262) (lf 69825498701903)) (node (node (lf 1695919) (lf 3195173) (lf 1695919) (lf 1695919)) (node (lf 7315267629) (lf 102266795671606) (lf 7315267629) (lf 7315267629)) (lf 963883583311200390) (lf 1876069)) (node (node (lf 7896026205551422750854) (lf 3408215) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103916265447573) (lf 125358956118106) (lf 103916265447573) (lf 103916265447573)) (lf 62128917192777) (lf 68726792478765)) (node (node (lf 4228128799) (lf 1089608) (lf 4228128799) (lf 4228128799)) (lf 68723839311931) (lf 5973385241) (lf 1153054011731837104))) (node (node (node (lf 565253) (lf 3260675) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 16912621692) (lf 127005338443943) (lf 127005338443943)) (lf 106115691421857) (lf 140202833862815)) (node (node (lf 5570224147) (lf 3375413) (lf 5570224147) (lf 5570224147)) (node (lf 3288719399) (lf 117660227125306) (lf 3288719399) (lf 3288719399)) (lf 113813212455107) (lf 6913024071)) (node (node (lf 6789122479188201341064) (lf 3309923) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 104465954168998) (lf 139653278580836) (lf 104465954168998) (lf 104465954168998)) (lf 6107586579) (lf 132507057823917)) (node (node (lf 14966579351) (lf 17046683653) (lf 14966579351) (lf 14966579351)) (lf 139101174472891) (lf 51133398278219) (lf 8523800663))) (node (node (node (lf 79791760605864921497911300) (lf 3326221) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92919941079177) (lf 131951596797976) (lf 92919941079177) (lf 92919941079177)) (lf 9445602263833815416992) (lf 12986944728738600517712)) (node (node (lf 99516071190675) (lf 3277117) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040583343) (lf 128655746220096) (lf 16040583343) (lf 16040583343)) (lf 13758980293) (lf 843849)) (node (node (lf 120409073885339) (lf 3539315) (lf 120409073885339) (lf 120409073885339)) (lf 3825639465) (lf 118761551593620) (lf 69826438291535)) (node (node (lf 106113677893785) (lf 14227767303) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808193998979228) (lf 68725987057749) (lf 1925339))) (node (node (node (lf 918828892453732484) (lf 3277079) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 138549740404776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125907840311491) (lf 9445746397716005191888)) (node (node (lf 47832446984211) (lf 3375433) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959857203) (lf 123159530176596) (lf 3959857203) (lf 3959857203)) (lf 7449862223) (lf 61030211084331)) (node (node (lf 6241361941) (lf 3506559) (lf 6241361941) (lf 6241361941)) (lf 864792845495992488) (lf 999917878962077846) (lf 9372026984762366017742)) (node (node (lf 11476983971) (lf 17046757502) (lf 11476983971) (lf 11476983971)) (lf 69823216672799) (lf 139103322218701) (lf 2089087)))) (node (node (node (node (lf 1335429) (lf 141304224686273) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 14630920282) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9371810785588483047582) (lf 69825364451407)) (node (node (lf 401425) (lf 3227943) (lf 401425) (lf 401425)) (node (lf 11879686315) (lf 117659958689846) (lf 11879686315) (lf 11879686315)) (lf 4899528773) (lf 59930162520133)) (node (node (lf 31338296188951) (lf 3359067) (lf 31338296188951) (lf 31338296188951)) (node (lf 101167217803412) (lf 138553095848026) (lf 101167217803412) (lf 101167217803412)) (lf 132506252353741) (lf 110016382146554406048989228)) (node (node (lf 6375596059) (lf 14362386518) (lf 6375596059) (lf 6375596059)) (lf 68723570860077) (lf 103971162662587912732344344) (lf 1153054011597390000))) (node (node (node (lf 1613957) (lf 3482023) (lf 1613957) (lf 1613957)) (node (lf 127005875298467) (lf 98966247473176) (lf 127005875298467) (lf 127005875298467)) (lf 106115691323553) (lf 140202699579599)) (node (node (lf 10403111059) (lf 3506485) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 126456320278586) (lf 7449468971) (lf 7449468971)) (lf 1053955576194228418) (lf 6912794663)) (node (node (lf 7969822190145161576584) (lf 3391851) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104465886920854) (lf 139653412798566) (lf 104465886920854) (lf 104465886920854)) (lf 51132995624981) (lf 139104127590573)) (node (node (lf 53330676293663) (lf 10200743943) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138605) (lf 12765561280206010400794) (lf 7986667575))) (node (node (node (lf 368657) (lf 3260687) (lf 368657) (lf 368657)) (node (lf 6789194545579406164104) (lf 100066832859176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 12986944727638820388896)) (node (node (lf 117110136283283) (lf 3375425) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783085) (lf 14227767368) (lf 106114751783085) (lf 106114751783085)) (lf 15906513101) (lf 7584129097)) (node (node (lf 120409073868947) (lf 3219847) (lf 120409073868947) (lf 120409073868947)) (lf 4362543129) (lf 52232775720983) (lf 132507192090831)) (node (node (lf 7084274890716363292816) (lf 14630469639) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356244511) (lf 68725718556701) (lf 2072701))) (node (node (node (lf 253959) (lf 3424537) (lf 253959) (lf 253959)) (node (lf 129204361715875) (lf 105565196386356) (lf 129204361715875) (lf 129204361715875)) (lf 1026932878448541828) (lf 9445746397715736690848)) (node (node (lf 87421443301523) (lf 3490127) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959840787) (lf 131955623329876) (lf 3959840787) (lf 3959840787)) (lf 14966989007) (lf 61030076801067)) (node (node (lf 12684861595) (lf 1187973) (lf 12684861595) (lf 12684861595)) (lf 864792845361676440) (lf 48934106603593) (lf 1974385)) (node (node (lf 29140078338083) (lf 11275477032) (lf 29140078338083) (lf 29140078338083)) (lf 106115691405471) (lf 8265136760400524181660) (lf 1720444884026638398)))) (node (node (node (node (lf 1597575) (lf 1157564759124345024) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 15302008932) (lf 56628540137507) (lf 56628540137507)) (lf 35738356228129) (lf 105784551419033653416149022)) (node (node (lf 1450129) (lf 3195179) (lf 1450129) (lf 1450129)) (node (lf 12685025453) (lf 126456051843126) (lf 12685025453) (lf 12685025453)) (lf 4899512329) (lf 13134568224772871192612)) (node (node (lf 84628054252200188107194376) (lf 3277149) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 34638307680279) (lf 128657893703776) (lf 34638307680279) (lf 34638307680279)) (lf 5839167571) (lf 132507057873069)) (node (node (lf 10805829787) (lf 15301640197) (lf 10805829787) (lf 10805829787)) (lf 68723839311925) (lf 123709622493337) (lf 811059))) (node (node (node (lf 581639) (lf 3178761) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 10201137176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197728433) (lf 9371954918370892693662)) (node (node (lf 46732801122323) (lf 3424567) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 139650460008506) (lf 11879702699) (lf 11879702699)) (lf 5436448837) (lf 15973802150)) (node (node (lf 50031738740763) (lf 3285391) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825655861) (lf 138554572243056) (lf 3825655861) (lf 3825655861)) (lf 12544182333624451366932) (lf 1957999)) (node (node (lf 87045020344130017658339344) (lf 12080701492) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139101174472861) (lf 53332555817045) (lf 7919566904))) (node (node (node (lf 630829) (lf 3195157) (lf 630829) (lf 630829)) (node (lf 828759099802173576) (lf 116559507521576) (lf 828759099802173576) (lf 828759099802173576)) (lf 46734143692867) (lf 123710025212065)) (node (node (lf 117110136348821) (lf 3522881) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751766697) (lf 15301640264) (lf 106114751766697) (lf 106114751766697)) (lf 8707854109071898132676) (lf 6778593321)) (node (node (lf 2214830107) (lf 3441021) (lf 2214830107) (lf 2214830107)) (lf 101717107974297) (lf 103367511432038939215052822) (lf 132507192058031)) (node (node (lf 2885984291) (lf 15301927012) (lf 2885984291) (lf 2885984291)) (lf 69823350956079) (lf 139103322218715) (lf 1711436585126035516))) (node (node (node (lf 1302673) (lf 3244315) (lf 1302673) (lf 1302673)) (node (lf 1053944579064430763) (lf 119858847760436) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687899719) (lf 6778806339)) (node (node (lf 118208171548823) (lf 3227987) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538661834773) (lf 123159664394326) (lf 33538661834773) (lf 33538661834773)) (lf 14966972615) (lf 13355929156955920744490)) (node (node (lf 14832378013) (lf 12080021509) (lf 14832378013) (lf 14832378013)) (lf 11584834534455804051482) (lf 6510288983) (lf 132507192107217)) (node (node (lf 55528894341157) (lf 12215001142) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117047) (lf 1826911) (lf 17249067231)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 15704662122) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 11806208975238779568160) (lf 123710025162959)) (node (node (lf 1812111379) (lf 3178801) (lf 1812111379) (lf 1812111379)) (node (lf 15906349229) (lf 139650191573046) (lf 15906349229) (lf 15906349229)) (lf 58829979623499) (lf 129757741613220)) (node (node (lf 119307280507017) (lf 3408225) (lf 119307280507017) (lf 119307280507017)) (node (lf 93696104730989123407757334) (lf 126459138850916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6107619411) (lf 139104127639757)) (node (node (lf 10671579287) (lf 15704342533) (lf 10671579287) (lf 10671579287)) (lf 95507501207548606221221916) (lf 123159866671256) (lf 974951))) (node (node (node (lf 1630343) (lf 3195149) (lf 1630343) (lf 1630343)) (node (lf 3288670217) (lf 123155503644696) (lf 3288670217) (lf 3288670217)) (lf 9445602264933595545776) (lf 53332690018385)) (node (node (lf 46732801187861) (lf 3391803) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 119859653066816) (lf 11745452199) (lf 11745452199)) (lf 7315497029) (lf 843877)) (node (node (lf 87421711769747) (lf 3391859) (lf 87421711769747) (lf 87421711769747)) (lf 3825655833) (lf 121510330671253) (lf 69826572574767)) (node (node (lf 106113677910173) (lf 12885426183) (lf 106113677910173) (lf 106113677910173)) (lf 9298023808194401697964) (lf 68725718605909) (lf 2072763))) (node (node (node (lf 1679505) (lf 3326229) (lf 1679505) (lf 1679505)) (node (lf 58827026554915) (lf 125355600674856) (lf 58827026554915) (lf 58827026554915)) (lf 97926681079912863791333380) (lf 141302345490593)) (node (node (lf 1237015) (lf 3227973) (lf 1237015) (lf 1237015)) (node (lf 7084346957107568115856) (lf 16912449608) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7449747535) (lf 598057)) (node (node (lf 2214830101) (lf 3359103) (lf 2214830101) (lf 2214830101)) (lf 106115288703145) (lf 122609976533143) (lf 131407411994831)) (node (node (lf 6644129827) (lf 16107044871) (lf 6644129827) (lf 6644129827)) (lf 69823216705591) (lf 121510733455517) (lf 16980484285))) (node (node (node (lf 1433735) (lf 3244321) (lf 1433735) (lf 1433735)) (node (lf 3288703019) (lf 128654940913716) (lf 3288703019) (lf 3288703019)) (lf 118211393151171) (lf 6913024035)) (node (node (lf 118209782145171) (lf 3424597) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363446580124630417428) (lf 131955757547606) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1712209) (lf 1941613)) (node (node (lf 8117414157133615939732) (lf 12482723845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819325099) (lf 53332287332425) (lf 141303419347153)) (node (node (lf 125905424130211) (lf 12886089792) (lf 125905424130211) (lf 125905424130211)) (lf 105015911309471) (lf 53332690034719) (lf 17114587327))))))
set_option maxRecDepth 524288 in
private def p2436973 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x162c4f54cb398e632c63e48a1e995f329c656c79d145532ae32487d51953254c48f45dd8ca201ec03b85dd0bc618d2653c05f00b6188431587b90be1141e28385890c8d329604a809306620cec1a789f713d603e42c9812e994703e46134ca18b12280a642c5890f6d31262c58c488ca3017c02d8c850ca2188431585ee8ca3017c02d86510b6217ba64fc20904b11f8e04c80970f1a1f8c3c44c99817a0bfa646c9651917252c45b4b8792ce2e7c2994651940e28ac6428b8713e6194464589ff191a27dc19b8c98991b1e746478c9b191932762c387b6993702540498c9381f20d6c0974c8f812a024c19883491925322e3ce8a070686325a5c3cc85140e19543288c8b1456323c4fb8b8719331e7464b4b87812e0254198833b170e27fa64bc7b7192b16145014c8f8f3a02540498b8d13fe323c6488c9393d603e40974c918b0e3122647c33106ae32363db858713d52e3604b80951719322e642805f00b617d430c85f29913242c49288b8990f241c4aa893e990b01ec03b805f00b616c42f987b90c71320e04a809306620d3c09789ea988b025c04a8331067e3112640c9eb103e04c263fc9ef0dbe280a63ec7a101ca154a63dc7a10ae6312263cc45b0a6531de39b878898eb145c2994c738e721fa2638c5170a69315e04b809306620cfc62b4c6f845e1aea636c3d1176d31ae4b488d7883e20ce41988d698d3180c3f44c6785da0c6a632c353088d318e290881c98c31c0c3e948b3916625844354c158f46305262ec331063e0c741ea82e518b920864a7882096e72dcc03a428985120a1421146f985ca0c6a252c6f90dea12d42524c5f81720bf262ec9f306be27fa5c4c34305ce0e1417d48058132025c4028b88907b20f402c4c5b97ca28aa62cc9f7066e2e4a62bc257045227da62ac0bd0a69314e3ce8c518db228ac4038a22989f0d0c3db4c4d942e312e3698a0298930d3c3db481f86621eda40ec81f1039311e23b8550988b27dc621c3f7088931061cb87d4927302f417e474b8db2280a1e0c0750e96214448c8938877f0f0403083be987f1f544a8883512be2daa5f9c50f17e530f61ac8c3b8452095a5d1c3b7174530e626784cb0d3530de3ab822d0d6d30d61ac83269833072c2f4866a8dbb121460c46cf89a211b2361c6c30d9e29543688ad68d9f1b743678a5e98671d5c3c64c318ea6286a361c6c316451b5e016802f130e1b5c3508998985f0b941738a870f8a2a7a361cadd0dae2992360c6c115b21b5c53046c18d821b0c52a4c2d87f21d6c4014c2b87660c32614c5f70fd9309e2c98564984b187c3334b7d8eae2df2611c5791725308616e843e983f0d0c5c94c1d8aee1eda5e1c5711785306e110832a98331d5435a4c1787be2f9a60ac56b0f6d304e3e88c11972e2542607c603181b1ea41ea87ec98172e3c2a84c0992962422482c9611209301e1a487b6980b0824601c7110d392f66430894d10f5137626e8bd8974f0d7c5d34c0185a210f229cc027004614e25ffc3a10615246e1af82dd0879214e48d882b80ea20ac4294bfd871a0dda47ec8fd12aa247a5fdc44d091114e62e385388e8f1e943a387e897f31c940334bf78e221e225facb630fa91cae394872b02e6019a5f9c7250f1d2f563948bd497e30fdc5d94bef869e2e4a5b1cb6311552fb65b188fe97d70fac1944be984521ada5f3c6030f4e1fb25f2c79d0f6d2f8e5cb891c97c30b0c044483192021f54418895a97bf183c3a187f297bb22a44684bdb8c0e19345ecc4df0fd122a64aa88a897af18642b14bd58e56019a5e9c8b312c2233a5e8c89f10e725344394bc98bee2f225e7c7ed09ce1faa5e6c075027a212c43ac94f10e92f2e2a884e50fd12f2641a895f0fd92f1e16e84449787009c0118bc2978b11ac0334bc38a2e14da449c3870fa920be417889297831e6c453896112792efe2328540977b1cbc0334bbb83ca09d25dcc4830ad1254e4aa89529717009c0118b8a976f17f43f64bb58bee158a5d9c35306512ec62c886210ac52ebe4048444975b18b42b44bab84120c2a5d4c7a30f6d2e9e16e8446916320cc4584ba585ba095a5d1c3b500cd2e861aa832a973f20c44804b9d92022e6e49288ae9733255447e4b9792c2257a5cac5bb0fa92e4e3d087b6911f25244474b9186ea22f641a88bc971f24244a58964971b0d4c5c34b8b8a3214da5c4c7530f192e1e1d98446913724dc44d4b8585ce0e3417d482d819e1512085c2e512be259441a882d114e233c45b82fd083e042c18d4b838d421a74269872700cd2e06350869d09a611b25bbc4f916ed2dfe3b284f901112df63aa808896f71e743f54b798cea1c0c379492d92c224b25bbc2c701112dd6072831a96e7212c5b8c0591047208c41f481d903a002a5b7c00b00b220744a6883c96db2584459472190922534478471f8e421c7c0334b6b8f520f7c3f54b69872e1f4a5b3c6d315a92d96425807496c720b44ab4b618b0a2b525afc0f90ac92d7611486ba96b703542a34b59967a1eda5abc2090d412d5653e86c515012d4e1a18a8896a32a245a7c34d149d2d3657586c515dd2d2e5a48af70b122b425a4c5770af22b525a3ca8b0af22a3a5a2cb4315120d0c5354b43866e0cec5374b4196822c7c3628b2296831afc3668b2a967f2be42bb8b12967b2cf4571857715cd2cf62c0857115ed) (ReplayFast.packedGroup 6 0x16ec3e84d118e6e1ad2687c7410fd11c86284872100e934361048bfe9a17065c0b581d09a13187c2b04d078a3e2b92682c359064e08a4681caeb1a031b1c5674bf98e4e2fe267fc343066e2aec1f58a8c91c725344714cfd84520c9a67dc2ed07be0dda67ccb6b0fd633de1e88a8899eb33d43d487af160533d654787a7153d33ce3d087a3151d1cc6117832e8817018c03087308813102c041840899e3255c49085cb0faa05843244cef87ce18543f6457b81ca15ec2aa4ced890e13b427c878899d70ffc5bb4ce98bda17ac0334ce78bce17a403346018c02193426d855099cb06a42064c758ada31d2671c30f061605e406d4ce187ea03d41944cdf8f861f2c55b4cdd96221f145544cdb95620e1c5634b819702336601786a099af133c2884ccb867232ee1768cb187960c6249fc93f0f3532b60ff869c97c300f45f04c798afe146463c4c8f852e0ef2643c2e705ca2a1a640c1a50ad119ce3398675165121264a68848982b113c2574b9b8f36321c2a8486780ea03a4427893710cd2e3617382fa91ff252c47f492b929624aa437c94b10dd23a64a588e88cc3282c04b809300b6017c5cd8c15190219842fa8ca5194e27fc50d8c3d18fd19864848a2b0f3a141c2d88099012e025404985d3140e19843378595140627ac36386df1922286c4f78c3d13fd198628385d3140e2424515879d0e96288c2d886611026158c4ff80f91719320660a8c811212316a640c5070b6215ac2b180f913d6162c2c38a130ba6281a60acc15190227dc2d88099012a016c02f8cbb067e17d44f585950cdd30564848a2b0f3a141c6478c149943026404b86ff0f1d305664089f70b62026404a805b00be17d460a866e990327dc6408ca1140e280c2c28ba899432424515879d0a0e323e2e98ca1142532063a58a2300b6017c65d833b0bea204c4ff4bf797ee285a62ec95719160c6a622ccbb175122ee46c88ba97371ef42834b8d992227aa4afcb8d0f6d24263e185068fb727ac07c89f68dcb0d9421e45078a0e31322f7c2230d6d141e28385b10132025402d805f0bde17c433789090a0e17bc02d805f0be217cc37287db0b6216d4513856314062e6c4af89f29737280c2b180df013202543378b9b12ae252c45b8c450e961edc511858d102627ac4ff80f913ee0f5437c4c459976323c4fb4b9b988233044ff89fb1026288c3e48cc7143d257e06f8a2719ae025c04982090d3a096412986ff06aa084c3e889f712ae322c62e47db995a16c404c80950fb619ba372ca0b0f4216c404c8507012a016c02f85ef0be219bc372890994561f6e4038cbc8dcb141c2f7805f00b6283c2d88099012a17c43378a0b0a3e182c5018579197a204c4ff86e512ca252c48485530f6e037c64146e580b6017c2f785f10b62026428380950cde32f440989ff141e282c28f860b14061fb43f483d10e6e27ec372894b12121f6a372c5ef144e283c505851f0c1616d448989570b561f443728cb08fb715e42a886c708e61ad450d45ef8fb617bc65e8099012e332a2f7ccbd0bde1d3465745ef8e461cdc2838a0f0132025c04a809300b6017c2da8b9b0ea61a6c3c78a2b101e20344ff8a130bde1e742fe853f0fd2280c4af858912c2247432481b519012e6e03c807b0f721db2283c05b00be141c6228a0b0b2217cc330856b140616544f5880519b124064808b9b05f933665c68c5a99730f443f5484d909a01d2622ca0f1972182c6228a2a99ab1b1c50d4cb98ad62e4c6228a2b0a0e1e84330856b141e16d465c85e3140e280c19887a10a3e025c04a8cd5129625943f683c9088a27fc1e887bf13f533563d088ff121214cc2478550971b0d3c19f834913fe27dc5c689f299730cc4283866100b6017c2da8a270be6165c65c89eb069e27fa622c5070cc2016c02f8cd519b217cc2cb89eb069e31144ff4cd9900a280a66ac56b1725141e507805b00be284c2f785f10a0e280c66a8805145533562c98a0b140633442da856b0a3e17e466c87a119aa1fa266cc7a112ca257c4a58961121224742a889238922191a283c5070fc71ee4515450793d6284c2b585b50bfa1e745018c0713e6141c491892512ce1f8a283c0950a0e192451181b513fe203c1d98ba719af1b7c4f747e38f3a17f43f487370fc6334266ac7370fc5334e39b878a99a31b645114ccf879210f2666cbe30c91332e391878a98af0d4462b89ee900b1b1c36c8a1b100a288a664c9251245331e38087d0998b16043db4cc3997e27ba660c38d0fa932fe61e8a1a8b6316c465e4cb386762ea22d8c5b10fee16c432ac6550ea632be50d8ca78d8e280a41acb93069e27aa32ac099012e1e32328c579140517762be8b928b6316c4328807b00ee18dc2e986388b6319542d889f7195e329c2ee8a27145617dc2da8099012e32fc41a895f0fd21fb439b83df13f61e346598a22997f026404b89510fa21bfc3c78cbd8e96288a32ac655142619442d889f7197632bc650cca10f6d32ee04a809306620cdc19f89f313d6164c64dc0d5026116c66538a2b0bba289c65786510bee16d403d807719360cc465289ff197219542d886349973025c04a8445088e0f241c187ed196f30443ea4c9b8e96288c65385dd144e28ac65785f70b6a026404b87b719361e3c3c686ff0e6e1f4465acc110fd1326e2b58ca70bba195440c8a131936)) (q (ReplayFast.packedGroup 6 0x251607f8328928700fc01e86bc927f079449f41f583ea2e124a0c30f061a0a6c107434b836a0d2c211493f8522083200fc9a3003d24f64c7893e9277260c49e493792fa24ea494c9a9126d249e4c38928924b25e44934919933a249248ac999123124464ba8914919b264c488408992de233201cc0290071012e014804a809300a4024402181160082021c08b0085011e0458046804300c401040438062010a023c031008d005e00b8088802b005404440138026022200fc9e1003d24fe4e6801e927b270400f493b9376007a49bc9e7003d24a64e2801e924f26dc00f492593b6007a48cc9d7003d24564d9801e9223274400f48cd935a007a03fc07f003d01f603e801e807f00fc00f403d807a007a01cc039003d0206040801e807700ec00f4059919a0162448c8cd1121217e466885e80eb246403a400b9232002a434c91910d120ee48c883a90bb246442e4843926e210a414c9371051209e49b8826914724dc45148479292211a412c949104922264a4888890cb252443248599292216241cc9491071225e4a78896910f253c4434857929e215a464c94d119122564a68894911b25344464861929a2182476c94b11d9243e4aa893e9217255448848bf92aa22fa441c961110523664b0890e918b2364462487191b221c2274c92509d123e6492891491ef249448544c39276130a3cdc9470f3523be4a2879a91db25043cd4883927a1e6a428c9430f351a164948684909f249c342452991f214a2423c8f70a5113a647784e8898723b426141e19106078203ac85100e9210e427807480b3211c02c484190820162414c84300b1002e414800a904f209c0054825904a002a677c6c50d8e2b72085c33502152f6e3ce8bda99db00fc6764ceb8f5234a2670c7a919dd15ee3d7857a98d31e9c6344c2d807e33aa60fc35b19c130664048c2c96ff204460c447d8aee307a23dc03f16fd03ae01980ea859b023c16641b7811a06da0ddc08d037506e604681b88187008c06141f9804a07e2076c03301d903a601980e8843700d410d421d806a087210fc035043d118e01b847c88bf00dc23d4027804e117a230c02708c5011601384608043008402240438042010a284c0910a11011e01080468183008c0604d0586be343266bc09919ad2fee01f8bfa8d9f00bc3674487807e121a245c03f0915122601f8488809700e4025451581321452288c0990a21144e04c851281b300ac06c40db8056036a06ec02b01b90b8604b82e085bf025c16f41cf812a073a024c0390091074604a81d096ef00fc5bb41038076040a082c03b020908ce01e8232820f00ec083446d805e11b2171c09705c5074e04a81d2846f00f411b4235807a08d2237c02f08dd11c60178470842300b4108420f805a083a106c02d0419337e04a8d0a982b131c60a4cdd99be33725bec57d18f927260da8341083d212e6a887b6885b34144e48a0707da0fbc044842d1096346416e8b7d0f1a34de27686b49a3334fc5774cff890a1af25a6c1cd0ce122de3368667039a166a425cb4d15d610b468283eb151a0fc457987a91392281c1f683ef01120f2468c8ae70a1a33fc69b836508560d7c51c8a7305ca212c45b894b12ca1faa45bc8b706361edc072856b15c6187c337484b85ba212a69bc9c9140e34141f683ef01120b7469b8a0713161afc6a48bf915d133fe68283eb151a33fc19f8a7314720e840e68ba69a6f0e940e584469a3334141f58a8d07e22bcc3d48d37169a0b74575842d1a0a0fac54683f115e61ea44e48a0707da0fbc044898b0d7e2ba468c87b71a92162c5fc8a39074a354e0e384469aa316245674d4f89f613bc3c64d498f0e13c43c7442d885a34d66a38ae8885b341421688131a06272450383ed07de02241f58a8d1a321b7469a4d478da62b3a216cd05085a340c1f88af31392281c1f683ef01120fac54683c91a8e343468c8a7305ca35446a78d489aa334446a7c485159e308c5714d498f521aec1098c8d863232343f54d4795de1b345744d05959e341416e86d915dd34ae22686ba9a0b2b3c6828a8d0f461b4c5748d191a8e0d946958a389a8f352456786c715d61b645778d05151a1b4c5748d19140e27245be87a31a8e11140e2819d033207045ac8d4d8b3e158a5f1cbe30c9924c649d89309a972d2c3db4d499a0a2a34503898b1a8e2b3c3638aeb0f8a2bcc3d486d90da62bbc57482dd0f0e34643c68bf9074a110c0e58b590dba335a6a3cd05151a1e8c56786d90da62bbc574881315ce16243db8d1986620cdc68c4d4585f622ae4a588aa9a87162c603492f92aa24ba6a0c16b088134fe36c8ace9a772b3c695c58d0f6d212e39b8aeb169a1d0435f878715da1c44574483f9a5e1d0c03a884b129e20fc69d8d2a9a7b0cdc3db4d3b8e0e1c1402c4d37866234da69cc58b0f6d34de1b287b70b1628e269acae3167a2e4a699c51f15c534c6287866c8e2f1c5438b80669093212403a4293852609d2697c5cb1a5b0e743ea4d2b8fa61f441ce839b0b920162159c2b505660c62694c3e71a4f18243f64d2581720e7417e4d2382ce0bf2422c05912322112690c60b0a3e154268fc7010fa534762dd8ae49a371e1c267878c9a3334345394d1792a6241a450cc731822331a410c8210015208e02c88231141237e4a488de9a2b0aa4153831891bb23cc4a788dc9a27) (ReplayFast.packedGroup 6 0x379e33a8a7e9bcb29fc39c8a809bc719e433b88209bc32c6439c8b1683cf079c139486787c6219a6efc8b512c60c6c3f680df176937766df8a6897bb0e145ee4ddb8a2e2c0a6eccacd07962a7a6ebc22f090a372a320c41f0c821eda6aec31b056635740754dd589ba191a28dc51b0d0223b25eec0bd13922f7417e4dd38a2e154a0d7c385035e107a6e8c2e7071602fc17e444b8896373e3de8d969b9b06742214dcb802e004c01e4dc985fa05641bb4dc790ea225c133837b013e04f25e6c8ab05fa1edc059856b0a89117e1578bcc889735a422f844b1b8b2b9c52e8dc3868e2d843db4dc18e9a1ad26dec8c512d11a2e22a85368897117c2258a691b7e2bca225c45f0d16112a471c2e711c51a2e3458347198a36f26dfc347198936f63458dbb8dbe2b3a6c4c51b0a3a2072345c2e714ce295c52d85190b6e17f46dd87e90e6e1a2c52f87bb14c635d46398a6114ca1b746c38d888d1717f43f683d114a60f242c08519103e1a2a6ddc58112ca259c47f8cc90a66191c24a8a549b7303e40954c558b0631526dbc527104936ce43280ec88bf117c6d98db594be1b4c52a4db388be36ba6d8ca1913b22dca6d7c6d51b5b1b7c56b445f88be366a6d5c69d1b3a2b026d4c5931b4f03e42b1445f88be369c2fe8a5b14ee0d1c642cc8515a5369e5428a69068e36966428ae09b471a046d0c525121d117e22f8d9f94d21b7c5704d9d83d62e2222fc45f1b3729746ccc6df15a9117e225845f1b2f299c6cac6df15bd117e22f8d689b271624538445f88be36463648d8f8d8e29526c6c5050c8d117e22f83d1070a1fb44b28969115620cc1a18b890f6e107411e89c488bf117c6af8589138a280c55c86db1b1a2b726afc58915b1117e6af845e9b1b00b439186dd0d36361c235878f17460b6c67487e49abf253c3db8c07066234641a38a55145a1b642c980f914ca158c09786dd1abd362e350869b053a08326c4c7230f09361e61c85109abf067431a4a0f86b6278607c832891c70e240f982fa8d4f008c01282fe88972784353844b15e22c6c5418b01141e299a246c56d0a2e25944b388ff1812357c476444b967a112c5348d0d1509112e59e88e3167a342c3dd844b14e6293453c8a7714fe145c2db848d12ca258c4b38c09121633242a98b930b5a19241a8833d069a2f62246c7ed12de1fa463983d114d61cdc3a08a8114de362453e444b9a162cf43dd848d089629741a38b5888970b9c343851f0896361c6ba8d8a8897147c4b2896711fe30244768cc90aa200dc5c9834714ae25cc2254d8b94c60d1c5c94d878a3e1fb44b787e907a21cdc6c38c7308be362c2db8d8d0e461e1434d84ff08aa191c47e85329b1b34345324d8b951a2aec5778d898e461e1c35b869d05b608bc1064d879a1a298a225c5b708953616119801d03c62e026c1cb8f0fd136062db85349aff20cc4b44d7d87be0c6a6bac67b0e82243c6b7c9630fd135ae27c84868d4f27843538b1b15062c046b58a668d4f1a9c6b4cb49149931be69487b696931b7c53846a78d4e2c745348d6b16051a9e3538a59068e352a353cd0b1ade1e545a48a5d0aee35a44b28c090aa211f45c9847314a634643538a6118de1ad46ba8d7b94ca35e636c8a549ad31fa439b87bb14c619ec6398a6114ca1c8c6b44d7788d2114a6bac7230eaa1a7434d820d08d60b6c288878e9ae70d1c6b8c577172535be1738b4914ba296c2bb851f1736243c23989630fd21aac39b86b514c135ae2bb8d0c96930d1c5a487b69ad31a6c3c286b508d63596276851093c3359453d89e114bd35966b28a8313c2299a6b2cd6514b2278453a4d659aca1b545264d659a1635946b48d6b13c2296a6b6c3e307c22dca6b5cd6b13c229a26b5c2e70a3e243c4b187e90e6e27842bb86bf1736298423986b49ad319d44f08d678f76298a6b2ca5d13c30d1c4f04d6382722dba6b0c091011a1932507c56d1a1923365078017002600544664d5f99921544225c44b0c8d238e52c8d0d14e912366868a5a88bf3434530444b8896136c29a8533016e123425b845e91b70b9c487445f804e236c471881d0cfe117a433c3e110cd3576432884c9ab725bc6acc90f12c52f660c28135027206dc5ec80e89aaf1ee45334d5594ee17e453a4d5190fa06da4bac87b036d1a2e2db897513de1e743f487370d9a29946a8892111fe23b434585329aa3191c32484ff035a1e1422083b717a934a6694834d06862932694ca53068e29ba68ccd19067a0d1c5354d19949a0cdc5274d0d868e1eda685cd0b1a1a2c143058af69a1b17f43018af49a172c7458185f91621264e176831892f3264c4bc4cf78a8e11342b24cd98c5e18c400b49e787960e1c20e49e18f6e2cfc36a8a5d13b715dc52c49d781ae0ec418649d193a2293c1a88a3093a30cfc19e8a2c939b2a643818a94938b29742c48a5493832a2c4b78aa293772c9c36a8a68936f06740e849b385820b140f449ad845a1af24d4c03f007615924d1cb170b762c2a4cec3d107be2a224c9c7ed12de33da4c7cb350e062c9a4c1c96f153631cc54c497995423034543494d929a2cc43818b22805b00b466c496f8f520f7c3f64961955e2a5c17683df06e925564aa85890b1a28fa4aacad50b1628da4a7c0930095253638087091641252e589858b1481252658985bb160d251e2a3817b0a81))) (q (q (ReplayFast.packedGroup 6 0x203c637483f87920f44529835b1bd520ee6df8dba905f0e3c3e9828306e920ae1f183e116c91dc61768d7c81d303a46b4437986ea0de4177813c8e8f364c53c473d898a1442304c387036a107a300c9f30026005c00a892489bf22040c281b681d303a4225ca69068e1802074c0e906e2112c3e786090e7a297452d85bb031633041e483e307be0f841e8895112b6293c5cb8cc914a6297452d85fd136227b41988349145a137c2bb8de88e7b0d1c304472192a63302378c5c71a39182626d8d9901d2112c304818b19091a4e2c48ad28d0b35846ea86491092057c4ba460987a20f241b886090b7617f46608951172e190e3db85770b12255456889c1141e2ae2304c3d1157e0f7c54883c90f6e15dc2c58af5141e28f20c5c5bb0bfa330460887ec81d303a453483470c1102960c580a50279182607486019b4a2c722e8c58915c103a60748d9a8a5321d409e41f3915623020f6c5d11052245a074cdc30b420b9c225838d01d207b452b89ed12e607cc12087ed12ca258c4558953117e330469787d306ee0dd42e4828308bf210442c88890692117a274c0151221117e14184e901860c040eb845e89d3001404f830108bf1a4c0fc42419a320d242748a2c83e725cc4f682e7071a01cc0f987ed12ca258c4558953117e2e3417e8cc106ee0dd414081d7013e172442088451052222444e887903f204f4630807104cd07ce03989b113da0b9c1c686090c0e190c4ab8951115622f45cb82fd06ee0dd43f5809f08bd07b61a3804100e70b9c1c6860080831684173838d0082255c4a888ab117a2e5c17e83770fda027c304813d10ee21646a180c280831684173838d19821f4c2e4852903e6190c3f6896512c6259c43788ab117e33243538b8d05fa0ddc1ba8b71107a20a40f6809f048223cc44a885b00e201cc0c581830186099c380858b0c9a045402085088c87330431fc63d0f6d1806697895712a222ac45e8dc88a530b9c5c84463868e212a074cdc30896118c07444e592b6332432444c38b923632074c4db06620d244e28a5707be293c51684e907a2294c4d889ed07c20f8c1e487cf06e2126c4ab895112b630245cb8cc90fd2137c2e485cb13c22964053c0a717b613940db85570aa221ec291886101d1029e1e883e107be0f8c421882b110223d40db864d0ee2142424885570aa2029c433449b94ae293c51684e9136225cc4f682e7071a330469787d30b9214a43f4896512ce22ac6048cc913c2296424d885716e20a2c261449b90c621f45b281b7093514a64d8897313da20fc3e38a628a07155c2a880a701d113a62fb86031b52296226dc9c50f6d130e18080c3013a148c2a9449b8c9a180426d852301d2155a231c44b1b860d1c004421f8a061932022c6eb04cd00260f9838d05ce00244ab88ab05fa2e340f581f512b633244a88b9707c20f7c1f185a10f6e162402286db00aa05542e5815f1386162410f864b09ba1c8210fc58b0ad617dc10f8463169636a44aa446393ee25f454a8b831535087e5468b591b4e28e2022c58913860e344ab88ab171a07b40fa82e705fa238c353895b199225445cb88bd12b20f841f180450b9218f41208b71107a1fa41bd8b65112a1d0c13340458b160f441f083e3008a2dc443e8b65036e181c26e864a808b162c1e883e107c60b9c1c680450fd2087c28087430c96371c6a8421f90862d9442d8dc70186028c04f88ed0dde0dea022c5890b160f841f182e7071a181c31f884310562d9442d88e11b8e030c38280070146027c02288ed06f61bc4261400987c20f8c173838d198234bc3e985c903e6002445586a7171a238c17e81f503da2dc4422882911ca216c3db863d0c86162c0618007014623b40008b650aee16243648463109e20fc37487e909d2259a0f9c7b703bb162450040099a72307400489550f6d01d65c688e303da2dba004cd4b07a20f7c1e48075001226fc50789b880eb2604507897a804311a42a0400992ca230466085c9071a1f4c69783e107c6168417380090f6e18f43f4883f00420dec1418b71108a2d9444e89330e7a099c38781df178207d2010c7e907c20f7c1f182e7071a090445688a7105e220c24d81f30e1a0a1c0ee813d000a001c03a8747109e1a1441d8891043e008203ac075109a213c41c86b10041077643b88791072223c42187470042077410f449b96e221145b289330e7a1a24387424185ce238c17e8829013e21e409e40098f6e25944608cc10b920e343e98d2f07c20f8c173863d0fd220fc120837b05062114414889d04ce0014004852884830f841ef83e3015204f443b88791072223c4238843105200243a381f311c60a1c10f88ad105e0086120849b0041370e6e18ddd163937be0c386489b87112c6e18def1b352e4647182831722229a6f7c2e7071a171c6608951117a2e5c1bb83750fd61fb46dac2af0c0e18242e38cc112ae22ac47f85a105ce0e346df89ed136221245b28581110a21d428e813d1b6a014c05f8687060237b60eb81f88a3b147405b85349b87370c2254bcb8c262f2a605c61318161d1a6e1c3d107c20f7c1f183c90f9e0dc46e18a5d13da26c45278a530b8e1604660895112b62e5c66487b7180e0cc451684df1bd7180c6f4c9e114b1370e6df8dc289bf19243f48647035a137c220844510920a5c43d83c502aa06da6eac6071ba9) (ReplayFast.packedGroup 6 0x22ac5e68b850bca07ac5c1402b871a1f3c1b88cc10fa616d437f854502f200ac1e246d78dae0f441ef83c91722112c36f8ab91026218236bcd2319261b5a4c5c74d0d6d1b5e1e88d7d1b5e2e44225881307be0f2436b86df10c32a2c4e48a368daf1b5c1a28d3b08962e4401488611162257466085b5071a1f4c37f834506e2262c084804b0d3a24fc34d84690a8a22445bf4c258a1a30925bfc7cf12e21edc2be8ad10dba2dfc25687cd0e9a1bf25bfc6190f8e30542d9498b8b1a34324b8c6c915b121862258b91068a00a41e48b8503d6218434e88130a962fe42f28b7e90c30d1469d4029992600a2025c46b0d3500be30787e880532e44225802f07a20f7c1e4837110c2348c0148a27153a2b2c5248813039a0d6c2228297078a05e402581308053348c36a83d107be25c4406854b1586266452083b500520734673897d8a1e19c24b8c80d0a96348c1ef83710e46262c2f3817d00520ef4015c29b0d3900a65d18029005625f44b881cd06b604c24c5c3d1131620342a5802d1b4a2e8a4c5cd0d0b0a2ae2430c3d107be0f244c588611b252dfe4098b7f17f1262e36a898a96ff072c6a8498b901a152c686858515ae0f441e48723005a35cc55c47df8a3216b2395c0ab01b100be1e88b9108961f7c2fb802f15e2281c4c58abb101a2dfc5ea872b0fc22e8c28786668e5720341e88abb1316281c1e48d66805f17dc1e8872b1b2a20342f1802f0a96199c2878ba31afb1b7c55c472b8bee365440685e3005e27042a5866b0e561f923efc3d107922e442258d7d0daa1f7c5788a0713162aec574880d0e4635cc1da8ba319ce36962878671086a2fca6b9c80d1acf1f9467382db088619943c747df868e2e44173844b1ace365440685e3005e152c3ef8bcd0a8a25940bc87e90e6e1e1c3c282970a1e019a6b3c6d507a20f7c1e48d671b26178c6b94d93953a2b2c52488131391359e36a8d0d0b1a359a6c6c2db0f1535f61c186df0daa359c5674d73901a00bc2a587e50e462f542a280d31481359e56f880d0bc61f943918ad69aa3110c3c186709a9715c46e94d3983ae0a041334d238b0e301a68ec1d903f132a633e88ec992715ac6864c1d839a3072642c95111b216aa637c8c512b9317e09c8135018530761ad8db897bb19d44764939839a19aa1a0c34112712f6e28b8a5697832f045b248538ba6151230bc8530c2d2f066f18882977b19ac33884ef0a252e464ba8d7a96c7188c30f8dca96b3025404c86610cd9283e3968bbc939307341ad84408b6305cc338454b8b622722017c02b005e262c2f1854a8b63025404c85b10ce1276e0e685951925272604a80990cdd27062f1854492f719ec48745bd8b7a14ca4bac6db12671b7c56e48df8af2140a433cd7f0fd90e462e583910fa9118623088df1081212e38587d28897112c6b4484785161f4a421cca90c9520fe2728cc09077146429948158d022092225c0090895126e23a849a81d7027407546858b2615120efc843037101160ef80448c8722ac17e45c996c6330226dcb6305f9126e290855088c736a4504445f8b763302120c341109503a628b8550814f0f443f6407389e612ba020c7110d3500266cd80e910761f3c40a876f1032104c1c682e700120d1c1a489ed136228b40208a570b8e1604660895712a2256c45588bd172e332403985fd14b620fc3f583771b6a0dd2020c00906920d1c51689b113da346419880e910761f3c40a876f1032104c1c682410082296c2dd818b19820f244ab895112b6278445588bd172e332452c857700e50106295834712e627b419b83491a320cc41c682e7008225944b188ab12a622fc6608d2f0fa61724053882f06ee117c1ba40a78a5628b41e483e307c227844ed849a80830d1c1208349136227b419b8d1906621dbc1c680411982255c4a8895b115622f466487b500e71fb41f083e305ce375432386490d0a20ac4248301110e21ec47881b700a601540ab850906f61b4c6f640418fda0f841f183c90fd214ac51689b113da17242e589e114b215dc24d895712b6302466480a680131edc4e28cc508c620ec020896312a633042dd80088083136c662846301d220ec3e788190826190c2fe8009990a14ac00480730a560024020464386e21fb41e48642907703a44238965115620ec58d8a5d0daa1b6c5898b190e46203c6d5483b81d2219c41d49258e461a7248bc3d111e70e144e4486790ce299c686858915bd219e4238dcf1a8614ac074886714b635e44b4883312c622fc4b288ab05ce29944078a531a520f441c28b8906ee0dd420e82fd050a04d409c82a5059a030c471c85d1149219e423896501d234342c486db0daa22ac56e8ad70e461a740f58b8910cd211e6cd884712de03a44718819153a350c524835b14ce29244b78a9d0fda0f246b989e11601238e42387ed07a203a44718a53101e29946398d6691c71b6c074884711c523960db884390862202471c7ed07a234342c488668973193425c8648915b08c435e489584560c9a448c16d015a036243eca89101e2a6a433cab9101e2b72423c8470b122b7c2c485fd0f7a2b4a423c867108d0e2e173838a90cf343412087b6908f211c6e248618b0e34321c5c38b1a4520fe1ef883f149d215e2608b70909f0b9c1c58c5e90970b9c5ee484781d220ee41d8a6714ae160452a86d914ca)) (q (ReplayFast.packedGroup 6 0x325a330c21318b9017e330805f101627fc4038a2300ba1b1436d8a1b13de32cc65389f68cc315ac2b886558132025450586610c4219a202fca030caa334202ec52b00be152c02e854d0b351d761ac8cfc8e97025c04986c50db6330a2b9c905172e2f2a1e3c2030621017e02e87a113d615cc04b809300be204c51186cd142e2e4c6a88c070662396a02fc9eb00ba31ec4ff405d989a280c4f5805d1756017c6298c9c80bf161c62d405d80be1984505895f144e026404b809500f201dc03d838300ba19b45ac85f70c3228ac50188cd0f3a37cc4a88b970db21fa463b8a2280bb017c4f58587141614ac4f9895f00ba016c3db879d1456201c4058a23078e1b6c72e405f93d6161c505852b0e96397c4f9895f00ba017c3db87a30f3e1e744fb8a1b1456201c51187330db61d7464149f393d60cc41a48351069e0cfc4f989ef13fe27dc1048429128a338a72fc587012e024c5ac8a2b0f3a1edc198834906a2396e4f98c9f993e27ba3a5c9eb0b0e2eac3a58c5b96b2316a3a5cbab13d6161c3a58a23100e316a65ec3870fa52eae4f5833106920d444f98bab13dd257e4af880d1979257e3dc8e5b01320254336854b0ad601dc03d8a2b0f3a1ef431c859512be27aa72ecbcd13dd396e2eb850699072fa44f747db8676320c1a787da9cb303e40934e57861e02ac6714d818a323602729c2870839356665289fe96b3282c3108b588ca3147c6ac8e0c811319440444ca7812e024c114835d04ad315e04a809300f201dc03d812f02520d8c1ae80b30c0227dc17283971b9102265018ca71436153404b8095012601dc0448a071b7e1b7c1988c5713de27ac12b8131025e08a47294e55826204bc729c0ab020d02265018ca714361e842a68097012a024c03b87b70dbe0cc462b808913de095c4f5801b0452041c0974089812e0254049807900ee01ec1988c5713d604bc09880ab020e0354044822f0c02095c1a389ee9ca303542a24bbb87d60d4c0308e4f02da05cc1c0843d0f920adc5dd830a9c9f0d4c1864e4d85ba1e1a6fdc32b1bf60ca2725c7a50fd539260bd86cf1c8f006c06d4e3f861e0c2c0bc8e3e9c8b0c2c721c3a90756019a720c30f06161a74350817909a638fe14f80669c7b2cac71dc6d915b138e61d2814702fd38de1638411010a1daa6dbc4d502fa019a292c5251b6d13f63aa861f09f938d63f28e338a921a641884e31844e1ada464c38d07360fa4464883c9c5f27dc00a8013002e24da320c80f05ba1e3a31fc6410c7e1f52320c95d10661902716c7eb179e06241558b6499632b2c55a8cb1153938ae06a830c9c53016449a870e9c4f1a443cb4c5d85ca0ccc18c400d801a31725b1c00d16c500ae006802a941f0034507471b801a1c6a36bc00d0dad375e0068dd69b9700346e5407f801a01fa03ec00d00f900ee006803a81030034040403d801a00f24d4c00d135100fe006803e928700344a14ce9801a33a25fcc00d17f1339e0068ce68e2f003438b4ce3801a338a5eac00d17a92e8e0068ba2970700345c14067801a019a38fc00d0e3d3896269846e9c47182c3f44e21898e12b270fc29705c5245636d86cd1222082448a4e1d852209ca70cc7b91c3110ae1d9842b02e60c3270dc173088538663df84109b5705dc0e849998c06191a271c55509c6154a2e4c35907d633f217fc1f105d20bfa016c3f706b20cb2008c5c91709003e3bb866c801b0044007800d005a36ac4cc4393872607dc1814e1782020cba70ac1c50889384e28f860b0aa5384628687849c1f037c1e483289c1b182c3f64e0b8a3e17e42a94e0987ee33f2703c5170aa9381633e867f104906260c381890fd9380e35e83250ad138061ad8dff81f22faa5ebc0f90b2a2f5a6fec1cf0cdd37ee16182349bf31f4c6fbc95311a137d60e2866885630d5418742a785620a9a0edc1db03aa0bea153c2a708392dbe04e8b6e9be716fc3ea4df18a3216fc29a4def87260bec142841c9bdb164c2a34deb911207e26f1c88f043537761cb841c9ba71ce43f54dcf8fda2f3c30b4dc989b61f4a6e3c743109137163d483e70636064c3f6484b8736212a6e1c5850f6d1a56477879b173e22c429b869505fd30864078c209b7f15c45c94dbb866e3312463c5191b7518163028dee873f20a4463839e9b7702f44e441af879e06ba693c3e31a4d36e628c853498e305a40b28c708593089c16882c89b6b08941f9832c87cb07dc1c982fa85670f941598b7a9b5f0f5418c4dab8da6249a347c9530fa22e64487868f0a6536963ce8c4e9b270b7412c4d73891215a233cc6b50d761d5c11946778cee19e440e4b758f5e2dd247ec8fd0c91359e4418950988f1eac6234d5186a22e4a69dc5910a891c6e38e871b00cd324e03180610e6931761dc83bb00cd22ee45d879a9203240429b4bcd84121a725e2c3d505ca31745b447978f2e0bea0cec19d039d2e761cd870d0fa52dfe33c82e9121d27261c685bf05fa2e7429a498786c22ffa430c19f020511d618d82b106390bae29084750aa902d605a82eb05f91b5e2a2854702fa2f12014cc93005100ae00a8017007500a66d7802b1722112c1b880290f9e1b5c1df881307be0f244a786df151628dc1ad81cd088a04c414b8179078900ae69183451722112c1b880290f9e1b5c1df88130a960e341738d0d0b1a261c567802b12ae) (q (ReplayFast.packedGroup 6 0x375c5fc89110202384e09f80b0801f1dd400744e980b6005c2744be180b60cac35d8be10d6d38363628e3a9b97158c6e1c0ab020536ee16282329b6b016c2f085e500cd36c62798451095936be07f832e9aeb07fc4d9477f8cd61dfc33444fd890a143427e4119823235660b981ce9aa316fc3e84d3d9a7a28ba6a5c6bf14f934f62c68a709a2f1d0453f4ce3867e29aa66ac8131c99334665f8a80911b22344424cc3839a19ba65fc6d914e132d63638a70995f12147014ca787f60fe43004ca585b6111a650c05b0f0e1e1416d850f19ce2e8c3f24c9f81fa01f239ec2ed121e377a275c4eb0e7932764b18b6a992f0f7c176832081df03bc03e4c958fa21ea465a4c838fa230446064c7f858e0c9a63dc1a703520ca261ac2251869319e65c8c111979316e111825498b308c435b4c57921e258c3f94c559822029a270cb9711b21fb43f485ab056a13841e04c5394da0bb45354c4f9ace1f42625c1a5080d311602d801300551bc63788ae70b7e2c1247ec0f70ac5160e2c181b511fa3152618c225064d2f860d28b76978b0b1404c4baf8202158a04cc05b013123261cb88c880530bc401449c98a322722004c2f100112ea63d28d7494571e746e147698f5228aa3b3c767010e1da2464c39d119100a611c802891bf1e8446f49c985ce2722004c7e7001115ce3d38572918f0b9c4634a2b86662f12472c08d11c9289e4cd8db094471e743f44a1f8f5236ba50dc7a31b75012e392804a942f1d047254a138eae38c2505c7a71c19281e3d38e1294071e846a549ff86b236d24fbc59113810116141804483cf0afc0f349ef83ca3872430c0af10c124ee02d80150026005c48c480580b60054009801712751f8e02d8013002e00544a147db834e0cba3a5c05b17c1026600a8dca812f0834351407b86a60fdc193405b80b6280a03cc3df132501de2e38c7480bb00641018ce280b701dc668874b00b6017404c809700f220643c7407999a21d2c04c80970d8e30c43c440778fc6312c50b8cd10f3a0174509805b13fe16243a5807900ee01ec36f89ef179a313c300405b8fb62014513805b140e27dc5114a07900a289c02d87db10123282402c8050fb728ac3ce805d142616243ed49fb8bfa16ec32349f78e021f0450f49eb81f20d5c195495f803203623a5cc4b142e1bfc391874a906b338c72b80191bf51d2e02d8a26812b006c0a840938f3a331202dc09314161e8402e8a1300b6281c2b6883513f5024e4fd895f00b6281c02e8a130b8e160450d895711fe1d2c04980b30a6a1e4441a40938662312c50b809501260c3c10489ef06a20cf44f58e5913ed1d2e02e8a130b02025c04a8cc517521e744fb8a2b06a61d2c1fb8baf144527ee4af805b140e017450985c71896285c4fd8a1b12ae23fc2c08cc50f2214cc22a8b5718fd286e02e8a1300b6181c50349fb92be0cc44ff8c4b142e025c049834d193d257e4fd8a1b00f601e403b860100b6281c02e8a130b020d0c4af4a1b80f601e403b8601012e024c1a3833706861e7c4f789f7197e27fa4fdc07b00f201dc300805b140e017450985c71896285c2c08a1b13f631443db89570f2223fc4558533170a11540f586a09437016c503805d1426160403d807900ee18042e38c4b142e1f444ab88ff17521edc6df89f70f221e743cf8a0b18aa14cc5158a1b13d611542008ca701f21cc46c54909871a3722044c0d506c60c3a02dccaf18fe312c50b8089188a006c2348b5700b62424505805d1426280c2c4807b00f201dc6258a1716ae18042a0859d194e316202dc05b121215042a4859301b131160448a0300f631142438c530d69311663f808918ae08a44fb8a0300ba284c2c48c4498af280c35b8c538ea63342628c38d0fa5207e104857586be0c2a044c05d142628ac5018c7f1896285c04b809300f201dc03d8c51141615d43d380890b3a329c4fb881f04b2082469e860098a328ac501805d142616243ce87b70fb63562626c3d518b9303e1148c0781f20caa5fbc221064d2fbe1e58c668553107c21182a905992f2e172831c97570fdc3ae4b5987ee30d24afc9ff106b1f6c50148238036036232accb70fd5181e2e387d08a971e9c30185170b8e154468b87d08977130425d864e843f181c10f450798122594607405d80ba280a02fc823059901762a58c5112be289c2838b5900be01745038099012a01e403b807b0f3a19545058591194a19a42fb87e912ca22ac3db86df0b1a1b1c4f789eb1436329c4fb8d3b016603543008817872e0b9417e465596b2017450380890af2165c41a450792be289c5d58a1f0e6e2d64209854b00be01745038099012e025428386690112282c32a8ca51456205c3a0879d14361edc36f858d13de27ac3c486b50dfe157c62b450796b201742838a0697571cdc6688099012e1b4c5fb4b598a9627fc4098cd093e700640a8454b80ba281c2a5856b0b22282c50187a113e61f6c4ff49f380ba281c2a585078b22282c2cb89eb0ad62fba02fc05d140e174c283405d992a01744ff805f1456280c3ce87da83231fb40c885528fb7025c049807900ee01ec3db86c70da61b7c1988a1b142e27bc61e825913ee082419b86008b9f173c3ea405d9406017466a45cd8b9a1164299405d80ba1f6c5058571172632cc1a689f7194e27ba3edc05f14561e7402e85950fb6) (ReplayFast.packedGroup 6 0x256c4ae886f199220cc327834b0ad21b7c048823f0906249c4268115013636ca272c1b509ca1ee46ca47b38ea62024401411786aa33f2015c7a11d3a1ecc08b8403080200ac5f880190c4238ec73485691d6b120c2428013007d39a611780150ec633fa71dc6210f3e290c5628aaf12760d3c400c56907922ddc27684f30f3e1ee45968bb115d618843cf83871002234420e8e3b05962cac403878c90030e1c3c98953117e224c6f983770b6a2c2409985b28f67045c20180190f3e1e843d98a4315f62c54734893a8f67045c201802b0f4220047578a590db62bfc3d9893d802e004c00a893c9d5f0d545b748018056045c2018eaf174220047598b770ec61d4c74c801309d2005436d801e9003045c20188010c5e1f8a759c569090a1f8a757c74b0c5e20da08bc02b06520d5419787a1022e3abc11880990ec618944018837100e296436d8afe9d5f1e7c5308ea78f3e3a5a08bc02b06520d54198832f17e200643cf87a30f42045c7538a4315f62b145308b150c562c243dc87c501da2cb2753c23101321d8c27b86b4822f00ac194835506620cbc5f880190f42045c11880990ec6200c3dc881b106e1ecc52c48378462375c2b447b38dbe1b7456841178f3e1e8c3d08a43158a298458a87b9165a1f0c58487c501db16ec2c581b51432276455783870c122e541e783cd12ae256c4ae886f199220cc32484230bf608fc4268115022e219404e80ec89331d645e2402b8f8a1ecc0158eaf1d4e3a7c07f80190f3e20dc5628353064e12644048eb3100618bc62282b9087e11141d881d089331e7c7538b2b106e2b141a984991d4e39745a048378f3e3a9c557801914863abc58a8eb5079e0f3402344998db62982023c1b50f3e2abc2c58a1913b2037c3e18b090f722cb41c38b950b76255c4ad895d10de332441981150c92193c21185fb093208fc4248837008d13961c38b950b76139275bc7b916593ad63cf8ea71d5e2c5400c8a43155e1ee475c402b8f3e3a9c7578b150032290c74f80ff080600ac734c62f0f3e0fdc562834f08022abc1e487b90ffa1f0c75b8e688c130e1c75a86089d732cb43e18eb7870e18245848eb591a2254c5ca4eaf9d3e03fc00c86211d5e201c75987c51006100c1fb83230056143475a87b91d6e0c3414d83c302ea05f43364eb79ab219bc336859102f6036a75ace57061e164406b8dfc9d671d6c3ac802a9d631f0c5844eaf8f3e3a9c71e42e384ae095414a82e29d5b0d546184ea79d423a9c35b4ea99d5205ec6da80da9d533aa406d8eab80ce11ac2a04ea980c605cc28986689d4f3a8474f82311bae1ad2438c87112b93a7e3d08e9c85c30a541704e9d95a21b4c36f8af914b23a561aa8e5c9d2713b42434ced85be33b200cc3571d2a00647498e9d01ea3a84740802b1d3e020411786b69d4b165c6da85449d3f3a7407a801906ae3a547498e810056120474f4ea389021ad274fce931d2a3a7407a8e9f1d431d8c3b28c449d3f1ad47494e9d9d26006474a835706560ca41178405007a1d2c74dc4810ec61ad274cccd90ad13a5e36f8ad89d271e7c3d08afb1d2a0d5c4f08405080624ec31780f913d600642b4847f15b200f411081538dbe298200cce951d260d5c00c80f1018e0cac19484051d2e37ec0588153048e0c3a74bce951d26031c07880b106ae0cac19484050452253c0a9c12702d61f0c0a94e958f3a1e8458189eb1d231e743cf8e91165d3a4e3cf879d0f421f145818b2f13d63a461148d9e9d1f2a4c2c88cf29d1b145c3d38b9a9d170ae41704dc78e8a371a744c35b17d53a1e068830c96df08a4195488d8aee171c44687d51b7e180c20a8419199a2f9a446c5c70c0625444ad8b97199236fc5f384170c91215e2c28ad6875f16fc2d742a787620ebc033423b872e0a9c20e82fb1bde08ec10d888d03f11ac61ea87a90d6219f45b74287872e234c4ab89651bba107c5b48c41050e38b40b188569d0b1e7c3d18a969c7f0d5471f4e839d0628d419d8a309d070d3c19f8a88833b19c40ce866696df0e5c19982e50fd625944b189691156322c4a9883306320c6c6208b691bde0bf40ed816709822dba740c4031cff08c41934e7d8386101407a81aa9cf709746b6426f84de005273cc3a50746019a73bc49f16e539d636f8ad09ad71adc6b586ba9ce70fac1934e7194b20d3455e43c18f3a2dec5e783c09ca70a3472946c18d82297c3648b1e9cdf2c946dbc6d514cd016e02d8db69c7f016c71f4e4580b63912720c05b1c81003602d800c96c7016c5b1402b80b600aa507c05b141d1c6e02d871a8daf016c36b4dd780b6375a00ac05b0029004e02d8012802f016c00b4cd980b63362674c05b19d12fe602d8bf8985b016c6164ce780b6339a38bc05b0e2d2f5602d8bd49747016c5d1447b80b611ea5c1c05b1705012602d804896ef016c5bb406780b6019a38fc05b0e3d39b6146839e9cd716145684e698f3e1e845968caf1601399e14d82109ccb016c024824e9cc70d744f04e61853a0c4272fc05b19d21cca72ec05b04122f3435084d31c7d396e59c83d515913966335866f099a144a721c05b1c85392e14d817d078537de6fb8cbc9c3b0e1c2c3805b0f3a29a43cf8a610ea61e8452c87a3149e1e443e18a5b14aa16fc6f9895711fe14d429980b308aa116c52f86b70d6a1a6c11782310906))))) (q (q (q (ReplayFast.packedGroup 6 0x7e43dc888b165a211425d8b6889731e7c0168d7d15d61e8457d801914fa017c3c98bab09720f24200840307ee2abc66c8e99158a0e146d4856106460c941a18a430b222c5402488f311a622ac17d81eb04a912e65d5879f005a35f457587a115f6006453e805f1002290c1a487b90f8a1f0c5968aaf161212e42b08591162a2b642dd86d300222c7c0f584690d4112e66be879f00be1ee4596801914fa1f14557838d0f862c243d08afb005a2bac4008a431432266c11c85f70c42336458a822516b22e5456280b9836a162c1a4879312ae256c4ae88ab199220cc17e82fb097219341448423017221143b988a505512eae00c879f1afa017c3d08afb005a2bac23f8bab10022b64226801b01b21574194832f048a1a842c14bab8806101400b49a78db22caa06cc547128e0362400c0f91b520d7466c8791844a0cb2120c35d1d8100b602f8019005a1e7c53e822914e23a7c0d7c6d9150100b602f87a1005a0cc41a18349035e08a41208b59157909061148bab180e28d20d7c02d06920d0c02f879f0f422bec5628a4307ee398a016c79f00be35f43d08afb005a03e4521858704821ee402f402d8f421e7c6be8afb00be00b47618791035e3ada3c8ce1d0c623a420d7c79f1afa017c3d08afb15b216140168801162a171c00d852b0f261e4424484d90c5e158c3e2859f155e398c1c68cc107920fdc4ab895112ba2b1447f88ab117a20cc2e68dd11bde0dd40d7841d054a289a400c6210ac6165452187b904831f145968aaf118e3ac2016c79f1afa2b643d08afb00be1e4c01684050c62090448c8569089a269c1948e63048a0d645218ac5017a1ee459683971b921bfc34f85838da62c7a120c221134d00b63cf8d7d0f422bec02f82410c42160c48c8221005a0cbc562840108062abc40080149d8f07fc58f45838f421e7c6be8afb00be3b142018225065d09063d0879f15f614ac02f8791162a090448c8ec5080608944ff832d158a0d74521859f0ac617dc31585830b6e2c22762c01708fe3a62120c221005a0cbc1958ac5079210041ae8aaf0482290a761c403044a36ba6becd7d0f422b44114805f1d3e1b6457f4ec1880a3af607a832c9d3f1d4c35b4d7d9afa3a7a753c483007d3a860808ea09d3f08a402f8e9d934e385c2018eb50d753a4670e862f0025385e4d3832f1b5e3a8475c803a9afb08a402f89a71cd21d9435b49bb8b0e161451b49a7880a385a02fc79d0f3e2cbc3d08b0300be269c08089bb0462375c04c856116c713ec35a49bb8f3a2b844d3879d0f3e2cbc3d08b0301f2040400c89bb16c635f42428c45064e0dbc50986d9167135f63ce879f0d762cba5b1c32317c1269e02f879d0f3e2cbc3d08b030ac63a441978d7d0d6d24a61cb841e915f0d744a7812880bf1e745708e9d0f3a1e7c59787a116062d8c57084830aba15ac00c8a8513762b341a18a29134e1e4c3c8823904522dbc197835d0792292c74f8ab7070a24a420e88f3083e2c740d8859115e602f417e88a7115e22f45cf83750a6e09fc15284590db2017a494c38506861e743c988d311a222ac45f8b8905fa0ddc1ba81eb016604cc12d80b103d224a274fc485185a0ff41ff87e29afb35f47534b638f3a1e7c5978b5d1b3d26ee00c879d0f3e2cbc3d08b031d7a3b0474f8231045208bc36e8099183e04042b2856916c6068c4dd8d8b0b3e11a429e80b1125126ee3ce89ba9d3f3af4760879d0f3e2cbc3d08b031d863b147638e9f0eae1af2763c79d0f3e2cbc76087550d713b1635e87550eae0052761c10107ea0cba760c79d0f3e2cbc3d08b0315c236543ae8e9c9b2b12141fa83f31b293afe75d8b389d7b1e7459c879d0f3e2cbc36d894314d13aee36c8ae09d73120c35e4e3b86b22dba4a1c22906b22f843ae402b85761e2a00cc79f0f3a1e840158b03165e00644a1855f1d5e367a4a1c02b0f3a1e7c59789430f3a00ac00c879f165e38ec35a8ea7835213ec1638e9f8026005c4944e3b80321e743cf802b165e1e84581822f1c763abc08b855f1afa1af271dc79d0056367a6bec4fb03520b1c00a40198f3a1e7c0158b2f0f422c0c00c8d7d1c7612145708e9f1d3a08bc1aa8eaf03fa069462282bb1cc93a7e3ce802b0f422c0c3cf8b2f1c762b84241892901fe3abc74ec6df14d138ee6be879d0f3e00ac59787a1160615a419286ba9c3b03fc2b44db384522f826ccc3f50e960d4c1f98c450655365600a8eb49afb1e74015879f165e250e08b8d9e81371e343c2829905bd00ae01584051d3e04045f8832906aa026c499cd7d14a5026e01584051d3e0404194835501362e42438c889108121be4998a6489cb1b6c6bc434b8c6204043598568813700ac2028e9f0c621ee4080832906aa0cc400c879f013628b45308a670e621d4c3e287c31006294452d88070ac638741c38a5d0ad215ac52b81b50b762e5452a848312b625744a18cc91066033c327842301621b4c27f82cb027e297c5fc8788813700ac2028e9f0c6200641a5895501350d2e40388030ea63a9a04dc7c51b32026c11fc6df1545026e00c809b0dbe28da04dc02b080a3a7c080832906621ee43e181b501da026c019803113c604541c38871172903b636f8ad2813700ac2028e9f0c621ee408083290662060427285fb1b2a06d43cf87a30f4203b41c386090b762e5439883cd12ae) (ReplayFast.packedGroup 6 0x3c0e5458c47152d386e0bc8e1a9ac335845084f01958232cc5494eff95ee171c57148c1991623025becb7d150d3bf6055803a9df7171c58a4ef9866e0d245184ef792c625ba77ac1fb03d1052e0a5807c9de708141854ef18af22b82777caa107aa2a1a776c38d06f526a62b280ab1351314e6438c529dd70ca4193803b04563112774ca3b0af228da773c75705aa33ca772caa30b122aaa771caad07a22b0a770cab507a22b2a76fcab107a22b1a76ec2d50f151cee76e873b0e722ca276ecb2b0e822cc276dca95066e29ea76cc1a518893b5e2ec80669dab2bc428b8b009da72bb47698af28d7b1d2c35e4ed3942e2baa768c17b02fa0c42761c0851d8528ce0728a329d9f0d5c1874ecd834a0684058807c9d970e341c38a6e9d932cb43648a669d8f0a9c186402b858e00aa761c08708213b06268846e9d6f390c1884eb3965e1b1459c4eb1952a0cfc5204ea183b608ea144c2e705113a762bc8571159d37966f28a849d33131c227846c99870a9c1884b7d99862a9c5be8a329d230b9c1c283769d1f2b1c50b8ac49c5f16447174d179a2e29f2743ca9f066e2a12742cad70b122c4a73ac3490f6f00643db4e69802e004c4d44e2f8ac6158462280ff08fe00fa70ec6751561385e22684869c270d8c1864ded899614425a9c013003d2d0e5a18b5282a302b40a84dd1929a1f4a6cbcadb0b0a2bb26bec06300ca0f0a6bcc26d03d135ce53486c9165d358e3d287a9152d33ce409878a99bb06a40d085b282a305b40a84bfd85ce2ff250dc51715ee2a3c50d8a7499b30a9c662c3530615330e55385171549235646a8ae8992f0d847154c0796421d0458f4bab96022c6c541847d159526b659d8b010c062c6a479c8f315f1269e58a860315f525f659c8aff0c062c6248ccb2b08ee2b72339c673164219ec58f48f38c062c4a46ac5c71625229645287af0f5a2bea452ca8f0f562a5a400ccb514f91ffe265846c896712cc0f64107833e02bc08347fb8f52325a3fbc06300ca0f121eec81319850f6e1ed83dd16c91f8e104835f06251ec600c8cc48f47204c4be47a185a2017e1f98444803300643d1805e8f3f019c1538e868f3b147c2fc85770aa1017e02f8a9b0f271b64545477383fe2e02315c593097203542a284d119d20034304c205062517fe2b08563090a03dc62245058b26394225dc1351ac512e606a8dec80bf1e8c00c8cf30f3a2a7c742805f151212e43d98c1907f61b7471744b98f460064679879d153e3a1454586310c5e38bc50986df149d117e161823280bf00643d1805f08030f3454a40fd8c6203f21e6c6d3151503f6317809880bf1e8c00c805f06620d0c1a68a6b1cba293a02fc01919e63a143ce87a3153e1d4c35a84830dba1adc54587b10dbe293c50982231c5e24dc31887c501fa1ee45438563153a0f34535805f15263a3c2ca8a8d14621f0c4638a90879b2d5c1048b81170614f4709405f8f4600643ce8a9f0f8a2a1c3dc8a9d00be22ac4ab845f01731f0c548405f8f4600643ce8a9f1d0a1d4c67986dd142638bc3e28a870f722a741c386b509061adc111893701fa1e4c17d82fd03d602cc7098b82805b114424340198f4200640168e7514b1006605c805f003208fc1a58403080a1ff47598e69064a3a721a5c8031d420cbc1a58836847f18c431787ff0ff60a8c3f1401980be02e43fa801918b20f3200cc05f005a1ee46cb801900be00b405c87c50ff21fdc0808329066215a46b487311d4e1e4c2008957115608fc1c68b8505fa07ac05980b1027e12e46bc8a5514ca1b4c5c18a5e89731b5436d86df15ba2e0c56b423f847e2942200c01900be00b405c87c50f821fe43fb81011ad21e742008cdd156212e46208cc715421ecc55944b98b7e16ec5528bb11555100600c805f005a02e43e187c10ff21fdc08083290ad235a42418731071a330462886ff080225346c5869d041a01942368bb1134612e468f85bb161912e652e86db163110063d9880706de36a437843cd80be02e43fa8e691d6a1ad2151c231065e385c2af89ac85130e346288c6f06ed06d607c81958b2a158a05cc79f005a011e74b8a60805b017c00c879f0f4208e46be8a7d15f6266c50c802d0bee1884318862f0c562c5449d8b09080608947318b5914862b1475b83970b7602e43ea402d8f3e35f456c84b90f421e7c6be8afb005a02140808d72805b1e843cf8d7d15f600b45758da91486163425c805f0512122449d82a3044a2d643dc8d7d0f3e1e8457d802d15d636a452185610b222c5456281b50ad2006453e834900be2cb43e287c3155e2c242dd8609008e065441f428988021e7c6be87a115f600b4575805f051216442b084f91006201c4d342898f3e35f458a805f05121f1455742899afa1e7c02f8401003229f43d08afb005a2bac6d48a430472269c26c858d06921e7c50c899b0eb21ee43e18803165a2c24404838d0b762e54562801112ae256c4ae80b9036a18244558cc9106617fc1e6884f0c9e0a242828a26880300643cf8d7d14fa1e8457d802d15d636a452183490472017c3c983c908020fdc5578ac5070a2b642c687730b222c540da88f311a6234446a88ab12a622fc66482fb109e0dd40eb84ba8ee735f43cf87a115f600b45758da915b2012425c856301fe0c8c19289190da63b1c12a44bb85021e7c50c899b0da6)) (q (ReplayFast.packedGroup 6 0x2c6c5808acb153a141c2a8403d807a00fc35d4c99802e005464c501b94f60b9454a50198d761ad4162876a9bc3378458e501795d22be459388f301d1405635d8bc50d6913ce27a84f30d69404e35b84f90d754046276866ea01f39e42204fcb9f962b62806c7ed18221f4a805c01d1b153e367c68a8ea013062420f50078d420a7434d4fef817a0c027e4c2d507e63fba5b9cfc915d528764cf89dd143a2dca802c99713aa28545b94c99807e00ec2b44335866a3262801c2d3044a095a800c78f0f0a0af416f4fff8e0629fa7fec10118892cce3ea87d316661c0c46a4ffb85a6095a79fc3d505ca0ccc4a98dde9a1f343c79d87ec9a1f343c79f4ff997f21a6a442c88503f13fde04c82e298630ff461846f986661be27fac2070d3d3fce103869c9fe30af412b4c1b81f2306a238c4d308e13fbe222843f02ea074226dc4db0fa93fb639b8e4c9fd701841058b829c8b390c722830d041603440334a1f85ca0ccc50f864385ca0f5419986429ab70bb46ad4fe990260b5438887510f0d1e461ae8790943f1ac450f4fd78f1a335e66b878697db2fb43e84e2d91520d023d5c3cf1d2102fe05f85348c7f006431f44798f5611e2151c40305452eee31d8fe8976f00645db462b86c618aa1d7c519075d0eae1d58bba9bbf1ea46ef469580321a52358c0350d61302e0478e2c8f4b1e947eb46518f4e1942014c7e7005111e623c8c0a9dd70d4c77542a38eca0a8a7f4c01900113f963d38fe48ee700743b948af915e04aa650c813194124261738908989300646244f9f8b2e3e7a7cdc0191f35343e3d28d0e9f130b5c7c44eed85ce3bb23cec0190f3939f63138e7c9a47006469147a186b21e8260ec59518393f9e31081b49cbf135472f47718f521dc26a1c0191a85375e1188dd69a1b00646864c91803232424cec371133930d61f98c3496870bc45a14e4986a630aa710c53f1c91113e2278e2080b70a7c02d4423811a023c2114fe58c06343a7f1c09f04cd3f866b38eca9b7b0f4465c8dbd1d213c2e7858a969fbf1e3c6a485109f1f0bf47c788a69fbb082478a4c638a46318a7edc2031c813f66268869a9faf1d044bd89630fd53f5614a878e9fa7080c5c0464391da0a1a0b6c643050d02b6056816d01b53f465348771149d35fe26a84cd0f1d245e6bf89169f9f0b0c11b4b53802a2d4a7e6c8f711dd2f6e5ed8a589dd736647754fcb95b61d045704c07980e2c9a7e4caed0e822bca7e3c2950536110a7e2c50f054d3f0e10482b09f830d3c5174fbf82de019a6dfcaa51b7e2a9a7dec4f909ea114c0404fbb955e3ee63638aa29f6f066c0d2812e9d8f0d7c7634fb585ae10f27d9c3f910053cd63ad8c4483eb0d1c0fa4b339e6a2cca7d8c085010e1d6420388029f5f072c3364fad86ca11125e8c13d17a20b327d5c0f3007531ae6358a169f530e0c3f24fa78b16161c5734fa59472160451f4fa394f2162c5174fa191b635ba7cfc0d310a53e76562834314f93e6e19b86f884e309c40f44f9982e605d41864f978146030a7cac80f0fca111c0e38bd49f272c9c7c8c6d315c137360d48dcc9f1f0b9c4414f8d8a2e2a327c5ce7907da110a7c4c35f040a093a7c3c385068610727c2cad10c062b527c1c3c91f030b741af8813054e10fa7bfc56b0a810ea61d48ef29efb204c5d34f679eca16247b34f7b86ca07342234f79902607145d34f77840a0a8249ec08d011e1082274c01309d123c647885088b9f24f4544439d873a173a7bac80d0fc93dce0cb816b039d26ee4dd8a390b1a2b3a7b8cd9906513dbe5518585154938fe71f8d7d1e293db61a6834f14593dae557874115613da6078803a86270344189452d8a5a25ea7b3ca79066e2a4a7b2ca71066e2a2a7b1ca73066e2a327b0c38d05ce0dd27afc34706a228ba7aecacf0b8e2b527adcc8b18b93d663ac878a9eaf1d644014c1398261faa49ecbd714691e7e1b0879e924f005400b8013127a15e44934ed78baa3b5a1eec59507b93d361f68f4c9e9315042a480d50b392d867a4858116c126764ce8dd89e0b253c7824f27983e3c9a7aacadb0b122c5a665caa314aa2b645458ccb15713d4e56c858515d53d4627d876a9e9f2a4c2e38a8c9e6b3cd458b4f4d85aa110a7a5c2dd06b210f27a4cacf0b122b9a792cf250fd13d1e0728bca96a32d447a2c33b067a294a7a1c57915793d0627784fb0f153cfe5638c0d15313b763ad88091db90cb601d803d06620cdc196893684d709ac0f44e5b9cb62a6a79ec813116d3cee56283d5152d3cc67988aee9e730e8464b4f3795861c0c5634f358b8e2bb26bccd7900293cce56c857915f53cc659b85c716313bee77d8b2c98ab31544494f2f9126304465c4ccb842a332a765c7d51d9629b46208aa09e133b2c7848a6c9e5b03d4622411b864e046c1974ee99dd216342be8ad09e572a8c1e88ab89e53165c7284f258fda3c9476f4f27813231141964f258e823c8278fc4f70911260e4c18f1f15613c8e6ac866a815f02bc01d4dd99bb22ada790caaf07a22b120cfc1a7033e16ca6edcddb15e53c7e6398ab29e3b19742214f1b81a63a9278ccaab0c062a9a78bca8506862b3278ac35506153c4e14b83c49e233a941b64f0f86ea3c360c6813c9e172bec63e8a4284cf0dec1bb82ad04cd3c261cb8aa09a8305bc6a04f0786861eda782c367024d) (ReplayFast.packedGroup 6 0x42bc6dd8b530f6e15ac55e8ab90dbe1b1c2c68a53158a28d450986dd01e6005c3118589158103ce36e85610ac603cc07b901d1d4d162e2c587b69bef201c31088029b772d4c3db8579157103662448bfb003603622d8c5b1033936be3918bcc9b07078c1194cf581aa313e2cb89c0988b14646274b5395123d145a28b531d052dde5058b8f140d2d4e823908e92772b343e18abe926f2fa401e822916ba2ddc0d2832a8c6318c43178016924f00cc01a8bcb13710ad63f482b50fd924561b28bc6922315dc324482d953e2a3c67a8e22900b101400b46018976099a0f8c1f10a4a243a274c01906860a1a147c7370fd505b61478252802b23943244013802a004c3db4017802a005a04cc7a7140e182c6c1403987aa0ccc172816c803f034c0e48128802b249c2b580151cd1005e3db801309d22012009c331002e005400980390132007c49d86c50d922d4c5d28910803f0cc400b8015002600e46228099105a24445d28255003e2454300833716de24da416c017002a004c686833d0c023bac49b44e9802e005400987b719660d341a184e9126d04160d3882d020935d626584d10cd9335e2cb802099632f5406b89f69077439c41d8b0e91c332c455a82ed1539026e7eb90ed01351a3e07b80f3203a00ea28ecc33057a1d5c66b44bf8abe069c80a445b96c640540d38564817702ec29a43af9bee279a1d4cdbb0d7500f65ae84830452404c5f48daf007a1cc46ba8ffc85ef0d7c1d44165941a1f0c514400792a62e6428c8df30fa214cc1468165097e20f4414805910b6238449a83af000e030417b851d21aa243a003c00701421a3c01343af9732146429984bf1216116c22b870f0a3a0304050809f121e1ba41d7451d973214cc25f851d05d2207205cc6030bf202e454f50ed8a22019416f50e184c20dd2866caf7160216ec57a4679889a19e2777c60317ce2e3c0744ddb8c1603a2683cddb0f86341a6ecc4871d26021c8704d079a0e4334571499d9bb2267477749cd939a2a724c7c98f167543ae5838b0f0e062c2a874cdf10a6e439e56f845b164943962879000a1c72a441ea8abea1c31d5404d4d07a19a341a86fcacb0b7e2aea86ec99d132530ce15e8c32a1b7021c16f41bd81ea06f406881269cdb188433341d3844a2d620cbc175032e074a0adc15b1cd9408e60683d52046259240bcacd150a2a7c40b8b3a820715942b081a7020533e667c8eef0fd53bce77980668207370c0818545003617ac23750d98416019a86bc1e31ad51bc63788b0f163616dc57850d58cee1a0438742e996fe0ba43878683121d05b61cb816ca1a711b4243853d1a75434627984aea19f069c31947f197d22d741fa8b768c6f258c3f88e870f6d18ce31987c30c6d3e267c48066a19b146428b8af484af089c1688256a1970a9c3048066a19306942084db39b6633f2863c4f109f619ba64cc56301ee3262765c97918223b2a862cc8b050d430e5438c5114d512f686087b688c312f423050c18b122b7285fcb610f6d42f657987b1163942ee55e8571157542e6105869ca0e741cc5324b53802e2d4a274cc45013213a2357c13d04cd077e0c1815703bd0c76072831d0d5e155285bc6c715a142d63638ab8a1671c143838840a1632ae4857c6d915913a765298351146939ae74e8e6b15c542b6101869ca15726ec3db4fad83823eb2854c8f70aa9429e39387889f4f2cb46608a7c9f4b3e9c7d250a584463a7a64cc0131931428e09e81d706f5428684d909f8db23d9284eca8f066e29d284dca9b066e2a0284cc81d104a20f443b825d0712425e09e837aa12b031c7e15093a08e295a848c2090d3d423e56186d315710a461488274a11b08241b1830aa1172d741148be9048211ea82dc0f520b5381e01b80331c0e272a837d03f20de2c8a844caeb0d7e2ba26cecd9d14f940fe366903ea10f2e0c1038066969f0cec5a7508595861b34564508386761ec2274c601174213a2840cabb19662a3283fccbd154941f621f84451cf20a9c14f8175078941ee35f8af8a0f32c543638ad4a0ef412c83ac58315b141ce1a687b6a0e30bb43d78b9aa0df1b4c56e506d9c2e362a71eccef1c79048e2218123087d41ae35f90699cea2902833c56b2081398602d8e609e8f2c045248a83153a0d247a34ce39df2338c5175065840e0942831c2030d4541168228aae897b12f425b8646a0c315ac3db42b7856e27ba82fc5890f6d3c36786837aa0bb412c36386c90e222f3452a505b86ae0ca249cc597127141661a787b6a0af3ba48205055a0962b642c48b14a0a70b64102825898ef13fc63b50518f6e3e743638ab9068629c2827c94f024d4136100869ca0971afc3638ad6a0932d2c3db504786c63972822ca7d071a2cb2821c3310f6d410674187b6a07f1b6456b503d9eca40ee3698edaa0731d94718503787460b3c21e46e583821b9281ac5110f1140ce36990318daa29520d9c1b3083d40be70b86ba9fef074c0b981770a8928ce5538a33150d3fc67fb8bc51fe140b618d8bd3125140ae37f802aa0531d847185027890e4052812c4f308a24052811cc8b0df1407661b8014996f32dc3f4403fa03a00fa810ca8f1f1a15425b1c4f716c50af615e82b90d6d0afe15f82c10d6d407e56e873915b540765788b1b0ada2c024d6d0150e962ddc35b4507858e1daa01fccf5135a))) (q (q (ReplayFast.packedGroup 6 0x3f22107c4d5053a1c5c5fc8734820b0fdc193810511f2200c3d98759178a08d40e281e3088a336441a877d0bc219b2082c3f717e20b5460c805f112a10fc310865d0cb205d432b8edd020a2fe41078e56865b0b541fc844481e310945268349145a0cdc1a18d291a320cc400c8b7714b603c4528844b07ee37a452e80190aee355c28f85f90b7620fc660895712a2302446c8e0b17b216b2078cd191a520fac1988a4d069228b46bd80f117ba39fc60f8327002e3c4c1178ea306592f766c78a6081e303c41944b77884a1f0c00c844b0f96294221bc789086e1e124b9ca630e06297a212ca4d1a520cc468c8349066e10944098b90884b10945c844b5852e3a2c1934425945a073402f84b5084a165c6da82db088e111402d83f5002e14347a0866e884b28b40e684b51226299c2da805f0032295c4b980170a1a109406f80f914b22ddc032806105b617cc22384450f860e0c02d83c914d22f6c6c64b778ae2244c5338ed714b62ddc220838302fa37cc1e289571812281c3e28a6896ef0f241fb8b7714d1244e6528ce6884b28b40e6805f12e6005c28684b50b6a293400c8a67084a110422383c907ee0fac16d8a6914a23b5c6608a5b12a22e5c50587ed14b217dc1ee442594ce28b40e6805f12e6005c28684b50b6a00641c1805b12260f241fb842514d233cc5edc7370ca9244e0be8a2d039a244c2224973983e28b2489c297122512d60e6805f149a2f7425a801707ea03d42208445052e253c093817912273a241e244b594ce07344b989ed00321434338866d14aa15ac2ca85970bee186c3128a5917b6295c52d8a690b7e376c489895712ca16b42d587d50fa2282c15a84b5031a23226edc01911fe3024299848f1bb52f760e6805f0032307c00b850d0ce219b42ca85970c4a13ec5ed8a6917ba39a43948ca097bb17dc1e483eb1eea1fb452887230e2625941738a5f17ba298a652c3b519493dd63f284251e81017e16a805e9ba72b7456d8f2b1ba5230e2f18f7487530ea435a431386c60c4a2d7c37d118616ba878c3b321df20443f24d5594ea355430187c315093f4e00e8fd2a15322e407290a885bf0a5416f50ed85be1e2285cc0d12171439e4068ce720021f94287800ca1730d5c18640cb819601f2397c72f2171435661c900091f318943138016918723e4461500b89ee3ebe0d38016881708a41aa840a9d7b0d7475e444f803a35aa15bc7850f0e143422782b70df93bd680986bb1ad6385c8054eab8e9e1d4400b499385da22ec4c94cff8ebe33fa5c5c1a9002d20ee069817d0a8915fe04280870819056e28c857f1242247c47f8953121620ec63c8b8b0b9a1f446f985ad142a056a754c5fd19290336066807c866b0b9419a41d19f320742753c74907c22dea642c5bb190a344a730c8131f5d368633e8da083f70fec1fc801682db07ec0b68ef49beb188c6fa4e5f890626ce2b0861f0ed7159425f8560839f26ec2b581cf00963fac033836d12a91c6e6da8eaa845b188c2b181990cd1073e4dd856b12aa3ba41b685750e361dac067822d0c422ec42b08ea7090a080c75486a100ca14fc28986690cce066440581ce8ed715147308e5e8aeb1a7434d820b08d6019a1b6c0d70bca1512116c56b137625542ba807d04063f6c350846b0ed61ad435b8485045e088c11680170a260db43118cc3038a14fc334476b93663d443b584f90ac115d600e84690ae9083e14e820e9f7b2d8c80a4ef395aa17f45704e37964e2c4c2fe8b068e3f088c0f441778ebe1d8400b40db87de005a055c0ab02ee1eec06d417787660d7c16e880f17aa2e9c0bb8f948aeb3a9c35a8fbd2031036e3ec835f0f72036c114840b97c2045a06dc0db076615d206dc3b306be102a055c3b306be1f6406d8c2b0616032c055871f17aa38ec3dc840b8f7e102c71b843f05a2090c763c6b720261daa71bc19b1d8626b2205c4470882090c71b86b681b71f6403f83b306be1eec1868e5d01b6102c7cc8ba69b27292c19f8a9e97a7252c5e94c81835232025e9ceb10f6d2d5e58386cd1619134e16e825080ff01fc04084d316ae0d7c5e980d5061201246c9906e9b33366408b407f86be0c3418580cf03fa3b1c03ec07d00fd3b1e04084d316ae0d7c71584c909aa150418680cf061607f42298ea70092095c24080171d8e41ba0ddc87b03753b1e7bc859c81030d7c4eb82a71de501fe040807f002d2f4e1af830d1d8e016c2698548859743548738bd3163a3d1454f874d1c9a1e1c56682cb06761eec59d87c9159a2a7c55b838713ce23444a987c7172a2c42873c7bb17a6206486a82dd098a2f4c3a690dd8f121c566b286b4898b1d3403287150f1213148764bd38e9a439c5e990dd0e2a143c3c450dda1ce3d1454f8813159a0cec00c90d5101a204c3e3898b04261d3435a8b3b159a2a7c6d887c90dfa2adc4ce825b05da0e1c86e88c191820dd25e9c81317a543b63e481e70df92f4e3a686b705963d1454f8acd067600645e94ef196063bc43db50e78e9a1adc7a290e705ba00641658a9f159a0cec5e9c213159a2a7c3dd87c916762adc4f38bd321b9439e3a6878721ab1c447c950af9cf20fbc22141e783ce262a7a2c22913153c4e3ab8755002d3bae2c885609cd320445d184409a8311042228d411e2537f61ab89e09b7739b45d886210bca04046fe4b539572) (ReplayFast.packedGroup 6 0x1e1c6a4876c8d1f2c7c3818b2889bf0b6c6da44c38dfe253488b88131c9a129636f89728937204c7898e11082905260a4814b0f9911861fd87b288331d5470844159e26005c16a878686431f3c889828d090a0e7c4e683210662087410f833b1db6088c56183e783fa134a1cfc35d181d0c86889828d222e12142b187b70b122c4c31181e085f316143db428d8aca158407b8fbc84bf1334288421f929a444c0c88483142a265c4ea876f0f9e0cc460789cd00320cec76d8ac3018e0704058812b0342052c0d181490ad6164c2ca90eb0de21ecc5569119000e263c71b8ef6843b25340f0ca13002d064624184850d1d0616889894d030a03dc7898de70d72088c7d541858f9e27344a686ff06760614561898f10121d4c7264185a2260cc43e789cd129a1bfc19d87b51db62b0c16e8185102610940c3cfc50f1d06160c285f70ad106164a682dd0f52061468887e8830b444c61388d50c2a446450a899713aa25343b787cf0dfe258c4b38007199243ac3238bad09fe3c4c3c44161a0962c7c36f8a5f16421c143838a15132e275400c86150f9e447c08780430b961fb43f4883d0792371c6708cfd1399010e3e78a1d1cde0cc4369904b163e010c19d8db31399010e30a89650da6265c08785cb0af2447c4b38cc91ac22c8485988390e0e1e9c604849b0b8e11843e7904b163e27544b1892f11d2322c2dd84c1143a39bc11c8331129a1bfc56182dd02c20424021819103023c4c3c484ff0c9a12740c3818508e6154c35c8799042608a419089cc83231c1c414888100b223ac41e87a70936371c0db864d043e124438685510f2a318c12f84a482c3012461d8bd2821f28742bc911f0f4e18540c8896512c6259c604895319921b4c3ea8d610986191c4888491132e0a3420c81610aae20a408784de83231f3c50e8e6f0af2447c3d38615129a1bfc3f687e90e6e0644323891109fe105c3698ac305ba1e220c8c6150f4e15e488f87e922421fb41e482b50f9e287473783311242247c66488ff1812254c36987d520962c844ea8997142a2c7c20a86e70dc62b0c0c883911a5e31c45568fff085a33f479c8bd283231c1420a828d0f9e39bc11c87a70e1a42cc41e8d6d073e0f9c0c8888f18c60be4179821d03c144863a186d3164128762bc8be48c2b1854589470da2422c843868a1ca2431c1c3819004a23f1534301911e9d4708bc7518f68a23f18544794e6f9cde44764b986df222d18563818b16832318540c8511b95fa1c0c57c511995da1c0c574511795b61c0c56b511587e60fd400b4fff9ffe29ea889ca450e062902888c813054e110421f81cb05b6019a887c8f91005443640487531a6e1e12884c61f2211442e3a9869d10121adc15c8d829887202c62151098b2212142b043d787ae2dea883c4831d8144162ca8b5ea20715e45535101866e0b946e250ff85ba39343c4881309d50ace00c82b289d30f5427450fd8c220f643f650fb9e0e29b287cc1cd102624526ebcdd7065d43de0f1820c9a572e0469586a09e47144c04284ef1e4523760e6835b0889139e27382ab1091009e01388dd0a1143d61fb8359087d004e6e68443058e004a879cbf30e462e8c34e87e5040e339a870cb8307620c4a3f5c0b301611cfe39f83d70fd5001e5cc80071be1431636a8a50a047034c507869b08d611a481180668e3f07fc38f4c6f98a231bc7b05095838a19b21edc2ed104a208442683db21c141764e085e301a60084507902d8e36408e82680c89f9300ec7a3c13f01613c2e2cb854500420322777c35d1b65342628984ed1a113b162c885610ac612140578efd193e151400b85e11b6a09a473c8380943f1eb450f456f866615ba31bc0190c6d00fe3f3803e9c470b9481648a58a9a22922b6c56d1ddd00e63d480389ac700647a34d0f9ac6343a646c7a9191919e600e86789ab71ea46ad4d7b8f5235ea2a5d05d19dd053e2b6854a819f1e9c711407d819e01f20a1c14300f904fe09f807c8293052403e40ff81fe01f2062c0c500f90326064807c818f031c03e40dd829e01f200dc01b01b920de51c8a3d1be62922202d0df157d03f66fe80f913d610142018ec501fa20dc7ed8235212a01f2781c5870f6d39a60ff8e64988f0d7c7344bbd83962ef2452c8a51e163c0c2a98c4701ca28da170c44705c211024a2c94517ee01f20a2c14500f93dd67ed80cb06193b765268ed78d9229f2767c343217d15ce28b85710ae5317662e8a8107660c2c837820910dd3aa6104906e9d170d443db4cf18f32160429a4c5d85ce1efc55942e185760b820b4c0ab179905860b0816912212fd603f8bcc9193035476746058b763aa22b7d0c518b901de2b786030b8e01dc47d8b9911fe2e5c48f89570fda0ad426187d50c0a232200ac60311f62e6447f8b970ae6247c6788ce1056a005217dcbf505f5351614383971a8939de241876a9cd30ec421e4e57835226b26f4cf130d7102e654980b9151d36ae223843f033636aa6f3c4830d690ef60bc829b06120ef26edc7a92045363e5b186329af70f7c0c54d57810a07143118e58994b128473b4bd98bce2e8a5bbc3cb1325225628c8ace820715842b28103034e370c2a348358ce6243a32ecabf07a22aa2058c0b100f919666f38a7a81f72adc1738a84807703ec01d42b9858a0ae43c34425839a204c223429d8106)) (q (ReplayFast.packedGroup 6 0x1a2c2a2856b0f6e01b4035806900a201340278337068627d44fe8a01128628363638a268d1702cc34583009357254c1c687210faa16d462886ff068a2814506896d069227a42cb8cd71f3e40b4429496d92a6314437f896c8e43254c62886ff0e4216ec50889ab198328845ebc6d9140126ae4b68347066e0d0c1a489ed13ea27f44f482dd102623746a4911492db22a444dcb850d1707ac34e434592a633042df8a0d0b8e2844454838d05ce348c4f483450a2e14bc50482fd17ae0cdc4fa4345868a0b9c1c685bf1a4627a44a98c510dfe006450685c7142222a45cc890f113602dc17e8301066e07ac34889f5142a2f5c504869f0ae21a2a44dc01905ce243c4a98c5100d601a402688bf113621dc44c813d008a3bb244dc01905ce243c4f689ab12da013c454838d1112213c5c68b89066e27f44fa8d1d104a19fc44d4d1d8cfa226e4a18a18909f1a4468e434592a616fc0b28c51003201ac034804d117e22a41c682e7068e00a417e8f6117fa02dc297813d121e21e444d804480eb0d141c680b5109e01d4696c6df138534863e189ce9a230b5440981cd084a111402d802a99c316145704cdd953e0cf45344c89965e1b1c5704c718d36401c3994c6d8b7203542a44c638fca38d406b8a0e8ba33c5c2e887b6988708a41284c279cfe3cb41944c0f8b2a0f625e9c29b02f2019a5d7cc111aa12eb658585bf15d92dde64f8f4696eb08040334b5981aa1b5a0cec50f03392876064854490ff21fc0dc49fb838a42ba0cec5e10339276e04380830c7108563d68214922f245c63649cd99122dd24c7cabf0b762b2a4b9ca93163a37845b5494da22a39fc00b493b85962cba423c39b108e1e5a2a8c35b0aa22bfc437cca31b5213dc88a89e08aa321bc2a88b0d0f862ce41ad891901be33bc5b78b2a92332b742bc80190d8e2cac5ae84730aae30244b287e912231cdc5f4455195ba154436f8a648aa30d6c28f855112ca33bc59582290eba2d641e48a0b1671154656e8579003230242a9855101be2dbc48c44b587ee0d6c0e688dd096a1102017d0fd1092371c01746d7861e082c36b830c8bf317e4301893a91d7030c0028fe28bf717ec2dccce9077216e22fdc5fb141e035c1dd8e328bf717ec3518209126517ee2fd80d708d61cbc03345fb8a9211ac0068ab90622082436f8a528b7333a410585b9062117b623486a28b7333a410585ed141e14fc35145018bf616e42808646812f0194396809691d3081c12948d79046257c4d448818b8a2102381c6210ac2404472c46d1858e3b62347c1c5002d189e61c85128c2b2bac4638a428c1b361477a44c398b2443a10ac21516ed129653d8a810da2293224cc94f13b5038e28f860d01c6154a003c5bf000d10560638f6902590f663118bae87330f64804432186ae38aa10fc0630a1e13440ce4043a096010a10ec5c51a59010e021868e830f36d449c41858a1a1c320b0c35f05ba0fdc61a8c43221e0c9c0e2849882b70e6400c8b7b0caa25a40b188d68087445c0218f370f9e061c4e68cb30ad6253436985790b1a1b7c88d911312e60a340c883208087087430a88e9222e1f3c4a680430ea6263c0ad8187139a1b4c3db8edb02c20cc4737833f2236061410f86b307cd08763e7894d02b6061c4e686ff1026071488e82dd0f1e143c88b821d0f6e0cc419b8447054e3ffa10ec56b0af2163488d91130c4623f20cfc1c510261df428790ae8087010c2618614821f189c2304043929a1bfc3e78043131e20247268e6e808718ec0ad8187129a1bfc3e787e7043a43ac08785b50f961c0c021911b0c5a379c88b84a521fe10542d9410f8f9e087487588e90c761edc0ad80850f9e061c4e6894d0dfe39bc19f82dd22261e240e084eb0a22445c266810f033e337488d862d1bce06ac20ac5ef02950876474863b02b6021400c87cf030e27344a6876f0dfe16ec3db8e6f067e0cdc16e91131ffe1e2427f8511222e27ec265810f0da6247c88d89d5132e285425c80072231056e4a686ff0f9e126c30a821d21d616ec20a898f02b6446c087911682b7056c00b86dd1299056e4a68f130dfe126c30a88e90f9e10544c788810e06087487585fd0b76104c0c389cd05aa1e2427f89fb0f6e0cfc19b91131ffe3ce488b815b223123a62c49116882b2024886841491031f3c0c389cd0dfe253424d8615043a43ac2dd8f130bfa35ec4b78fff12c6259c4a98cc90faa0e0c440905f222d220630a894d0dfe1f3c737833f05ba444c3c48c9709fe2d844fd421d8f9e1bfc4a6849b0c2a061c4e687c30f961c0c021911b222e162425286d30f6e0cfc10e84850309010e3e7898f0c2a273460b8043222d1c0e5588703155920e63d38d20830f1f3c0c382291cdd061e0c386b68f3308a435c418790722534789818722361e6430a8623020215a241cc94d1e26061c88d8101222e1acc19583310f6e1b7c2b5858d0da60c8452f4799929a3c4c0c3911b0202445c41c8f370f323ffc75784a49073445c4a68f13030e446c0808e3b09491e6688b85891e0d061e4a68f13222e15e40c347959e261af20c3c7cf0f6e39bc114818701ea3af475783f51ffe0d0c79b41878f9e39bc198894d222601241a78ba51e6d058636f8a5f0f9e27344a686ff0f6e32cc1988edb1e6e058416e8f791026061a2c1d04b0b051c364048f588dcf) (q (ReplayFast.packedGroup 6 0x254c1c68d1f10961f5462884c1068a17140128845113a20542d4888b05ce20d2278c4f107c3254c3b78c510e12212c1c68d1f0faa22fc00c83e112ea1a9c0ae8eed102a075c6f588988d4f00944a98c510e120e343ea84c11096347c1a288bf05ce20a4422887110f2222c44e890f03f2205405481d71e1d1a064a9839d071a1f5462888bf05ce14bc05b890f027a063434043e18032254c1c680590faa3144260884b1a3e0d1445f88a905ce0bc45c6830106620d1c1a4802302ce03c44148845108221e442d889d11d614bc05b890f0d020f2402289e51d0e33f47028b2e808b0f841f18045212d1a067b08bfd1a3a0112278c953071a1dbc3ea8c510982212c68f8345117e22a41738df30b8a26244e38829108a210400c885b113a25d408c8b8d06020f3e1a488ea8233254c1c687d50b8a31442608345117e0b9c38584f080b30d1445f88a912a60e343e782e70f8604640be8c510faa130400c86810d4e2e1417e838b051620a442288791116227402c8405030a347c40a809f079e211c09e43cf80e20f3c0f8cd391ec106165868df315dd016645482e712a6180408c817d0d021a9c1c687d507160d1462884c1170a0a2c02c89351082006431d852b03da213c4ef8ac9030a07c4387484f92a60e3408c817d0faa22a4300868107160d1417386a718a213045c2828b0c7614ac0f68845113a222c00c88bf1a3e2054423c5a9106b243c36d884e902b0e3417383771dda0ab469c4681868642c2278c871121d0f1677487b682fb22a41c682e712a6180408c817d078a0bf405986a70f860d1445f87c116622c2c62887d5109637cc26085b507162eb4414884510b6227469d88eb0bba2bf21e2c80b05e20cc41a3834901e21f541e288f907f20b4422281cd0f8229121e2c34910161f0c3e085b5175a24e4522417d8c02202c08c8953071a1f3c17883711a3e1a041988347066e0d245328a9b148e0fdc0e688dd1a8211043d082d71cfa0f1447c8017221e05f4278866c8d031f0c08c838d12a6347c58689df13420064454818517090ba6718910e830b0d144a9838d18a21f542e286812165046630087c3068a22a44a9838d05ce1dbc62887d50dfe130408c88350e0e00640c286a7170a0bf41c590b300b224d442382e9102a273c6f989c6902b0b9c3408ae50a5e02dc40a890e85d31c1c260800305d21a042978ae4908f18044a98c510dfe046441a8075030b201c1788331068e03c416e81850f0e1d6c00b83fb1c2901d64a98c510a560064383838d18c21f542da84c10c760d1445482e70d4e2e1417e838b03da02cc8598da30a8a22242cb8681000626bc03a81f88d0313041a288bf071a0b9c6bd870b121d04664c0811912a60e343ea8c5109821804403876f068a22fc45482e700320d0c5c4890f0d4e0bf41c588471c4e07644208e2912f61a04375837506f60f241e5809f104a27644dc87530985260608c8953071a1f5462884c10f860d141738981137e2afc00c890f1af61f045634d7b8d061c1c6bd411992a60e343ea85b50c02201c3e188bf0f9e0b9c08c8405157e147c2d48abd06ee18842c88bb1079239b43358df70a1a066479a411992a60e343ea8c510982180431d8345117e22a4173811906862e2435382fd07160a2c29781ed1082271c385411992a60e343ea85b50c02201c2958d850c4216445d8866b0332046469d4d858c0218ec4a9838d0faa31442608345117e22a4173834317121a9c1c5828b03da210428f89cb0e15267e403899f0b221ddc736499f900e18846fb8591176239b42b08541034a14344c7c9ad17f525b62ca88fc885f201c40181fb030a143416d842f1b6a19b241ac6010f860d1445f88a912a60e34173898f0f82010c58589dd133e2c844b680190fae2e142e185c503ee210438588351adb043c24d498f8c0222a41c6869d03d62e343e0896d900e25b41a481cd148925b61788347066e0d240788a99148a0fdc48a494986b60fdc60c88030eb23c9a44dc2dd06b20962300cd6d0f8622a44a9838d0f9e31443ea86ff129218044b68b051b0a1c04586889b0f860bc41a3833706860d240788a91131e28f416e83f71c9a35247d6875b119936163e1896d1c21268e36c8ad292db1f0c4a9838d0faa00646b689490f9e0b9c1788b9512da0cc41a3833706860d240788a93158228fc84583f713c22c54866851f12f61f044d14d7b917e368c3758d7a8e1716a429281d71dd918061c689530faa31444548601170a07ac3e18d6d1b0918061c689531bc22e544ca89d30faa17143e180190f9e31442608345117e0b9c1788331068e0cdc1a1834901e22a4c5608a3f21160fdc40489e1162a2c648668da11a3e1c2c28f8845121e227433f86009bc31f3c3e18953071a1f541788b051bc20d1c19b8343069203c4548898f147a422c4048e2b96121b145864de18f8635b46f04e118f822c2a6f0c953071a1f5462888a9170a07ac6c2c9490dfe1a726bdc4bb06f535b6343895318a21f0402141f1803222a41c682e706862e2471381f08cef19dc4874d61973a1c2c5914871851621c44274d5188d63f7a697cb631cad3476038813c97c72f8c634434580a20134035806d009e01a41a28cd7a00a26ae3698a008e43254c62887c700850d1600c8345140a22a44a9838d05ce1c840b28c510faa1bfc2da89ab0012) (ReplayFast.packedGroup 6 0x1c6c5fc82a0823322a417e90f9149602f457980b50166204c16e8953088a0d6454f80af85ba07ac0578071160502be69d85b50bca1f5c0578b83164d02be34386bf1276010a038ca4b01ca15f411c801913ca00940f58ae10092094c1098bcb117223dc175881d0da62212005c059079e002459c88bf1152254c1c682e705e21f541c8815d07162c741bb83491e2e3a1c1e48613149500264a980090472002c1ce8070801300644a9838d00021f5445482f1177634a4004818503e9002e00c8953071a00043ea8c510dfe011445f88a905ce0dc411c80710b9605741c585c506ee3bb4198834916860d0c55f83c903ae28d455d89bf1582165c4f08abd00160c0477140718032254c0008c51071a1f542608045051600941a288bf05ce20a44388879121e01bc1f183d1137e04640018005214501be4a9838d0faa011445f8f6117fa075c2d48002800302bc209804503d622fc4548953071a0b9c17887d5050600042e5815d071606141bb80f107920b7433b83e102ce41e2000c95318a20e343ea84c1008a0a2c00c8025068a22fc17388291082211443c8889113a1014004823910e2243c0008119000600140eb837506f60f8c09e4003808a254c628828b071a1f542608345004a211444e8841111220a443c88bf05ce07e46308267015204f4038818d03e10006000806f0006274c0fc8b9518c21aba202c045004a254c628838d0faa13041458345105221e441e8283003202bc45f82e705e218ec40981cd030a21c403a890f01e224541e48f6117fa075c05485a903da04f40378d8886031a2c429400b8516009445f895318c21a44133890f113a148c290800a85070f3c00c897513be0464586895318a20e3402282830d0e1f1c6e842838dfe07ac34e8b22815f0f3c057801913be291c4ba81191a460a0a057c953071a02bc00c800904720c042028b9513a60462202ca3d1a862c12180c95318a21bfc02281eb0d3a1c82141c95318a20e343ea84c1008a0a2c012834511520b9c1a48d251a8607b20b3c359188502be057863b1152254c1c687d5030a059c0fac38b00e9059e40982f106623be40b380f080eb00641738345008a00944a9838d0faa31442608871121e0a2c422889d0c7622fc45482fd0a5e07b408c85a90006271c03a8266830b01144a98c5105160e343ea84c1003200941e78345117e22a417381f500520d1c5fe82fd071638a4141852f03090466022895318a20a2c1c687d5098200941a28119110102be2868085102601140f58953071a0dc462887d50dfe16d46a4878505b61d3c27d84f509f2010c730866706021a7c033856b08ce22dc20285b313e602bc2b4440592a60e343e78e75106d0c0628688130602352434f82db08d636d4730806686031c9c5fc8db51cc10ade0e680a3084906162d481ec82cf0b7488a8445038a005c0249002814714346a4878d1a9e016c007404591520b9c1c6830100462e341e78345117e254c62887d50982059c0228687014606144148e2910f2216c00c8349121e1bac1ba837b031a027c278813c8507254c62888bf05ce243c01486eb1ec1061645482e7071a0c044a987d502ce22fc628828306f6027c417818d056e16fc09e88750a623fbc2e3852b07921c1c0518185171a01641a287cf05e20d1c5c4833701e219dc2028a450f8e20da202c52b07921f3c1b8867d0c262b342028edf137e173c7a2882b157a11e4790467d8b8e14ac1e487cf163a2c5c4e98f4510563bec73184791dfd19de178834701e20cdc33b42b791520b9c1c68301117e254c628828306f6027c099882f031a0f2438380450faa059c37f818501662e343e782f1068e2e2419b834901e2030c42a8873027a16845ca82b70cef2a4c54490f91df10ade15b8a3915761bc4309c2dd07c3204c46e42b786e21a7434d81ff08d202c47b4803b147e291451a8eab10260ada051c8a905ce0e3418089530faa059c6288b8d068a22fc29780a307c20a0c417837b031a16a409e887710b2184a1f0c0a30a5e059c26080231052216c309404591520b9c1c6830112a61f540b38023171a0064022852f01460f84309c34901850f864a9838d0faa31442608059068a22fc173885510b621cc4148b9d050620bc593837b07c616a409e404591520e345c6834905ce243c4a98c5100861b84454838d06021f540b384c1030a008c5c683cf00b20d1445f82f107c227545938e29068e3b6c141882f01e23d141bd8b1f013e19fc33e8827001621e442d889d008a13c66f980c287c3254c1c687d502ce31442608023068a22fc1738b9d16fe20a4422887910b6227447582670b7e1a020c2c8a905ce0e341808023171a0f3c1a288bf12a600644ef8c510faa0d242608167030a010c5918d610dc220a4422883d10b62274475852f016e19da0c2c3cf071a22a45c68349148e0cdc54d8b8915920b9c180895300b21f3c3ea81670b6a02cc01183e11e62307457f838d12a601641e781851722314437f869b16723a64278891919de037c59589ff04521f1c76344f192a60e3402c87d50b6a314426083cf13be2ce41a288bf05ce17dc30985b302661f1c1bb8eed1cf62cc21f0c5450b26165c4be8550879f0d1445f88a912a60e341738c510faa347c42584c109e214ac1f085c50d4e2e3418080231052211442d889d079d1a9e00c83e1117e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x76451480b5079210844698c8b19760e720ecc07113fa01bc4f681d9179a27c205ac807057202d48874071850201bc4f6808b0122204c1bb8a2900e2393415c80b58ea602d411b407180de27b4140881306ee28a45008075140a0b745f9808b042602444fa800100321c9c00283911b6a27a44cf8a0900e203944358b6d17960c7c7c189f086ef0a04000837714021edc1c8c075140a0a042c6800513d10dde409806f13da0b740458213012227d40008e4d1a921e3c39b8bc5033e27e417683df1919078e3918ba3118501d600080750f6d07660458213012227d400c837707aa3d6c46940b583c61a72045ca0100da01ac0348051009a013c04586d32009022e05a808b1412076450883e313d2165403789ed051a12141e7839106ca280436c8a2121f20b744098e5720ca061a1e7ca0100020f3a1f1ca0100020f862c687b6872328044fe839113d2163404890408723022c0ec8a11140200041c883cf85f228121c8ca09012227d41c883d5079628a41cec7c513f10e462ca809113ea000400c806f13da023c046842111a6233c6458b970722037c7cd826713e10e465d88563185228a21c5c50d002d0dee2f087a286ef02444fa8001011e02341ea842085d7165c82e41f58b721524235800d062107762da8892816b2804034806b009e01b402680511419022e5008579016901c604889f50002022c0468070812300043db81f501220a040ee89fd0002006403789ed01f2303c0da85f70c42187c51480170f220f24433893c83bb02d40ee81f583ea2822140c1d9142107760ee806900d6013c036804d00a201bc4f68359126e0a020eec04f00a201a4035806d009a335a0ecc00103ba1eda05ac0010f6d02460ec89e8800302d450881dd000227f419d89f500de27b45eb8a21012228a41758a19068b08a474f4091800227f41a189f1067627d405a8a11003201b4035806900a202340268091009e0d1450486030c9a24745cb837705d6289a1bbc06f13da045c1e487ec85d700044fe834305d627c21a2c00113fa0d0c4f8833b13ea0d3c4f4806f13da01b4035806900a2013402789eb04520a0651386c7140107be10481f08003330405a8001144a2804407806f13da0b743698a150e4619040b2cc391fbd000614089f1066e27d41a489e9016a28441988165145200043018345141228146ff85c713f20e340f74001816a284414089f1069227a419b89f502ca28a40ee808d0122193405a8a11066e27d41a489e908260cc400c806f13da01b4035806900a201340278921123e24746048001172e27e43f687e90b9237fc1f48a271412232c2bb88690d56140a1a2c5f70c06118a0f7c08d01221f544ad8cc90c9e192c2bb85810bee07ba0b2c06f13da0b7404680910fce20244a490f502ca17dc1c185bb10861f52140c06f13da0b74198828113d20cfc4fa82eb14320c060248c3a85d701bc4f6833100da01ac0348051009a013c72e86bf20090a0603789ed14020bac15386d305022854104831285d72804031828180de27b43698a1517f22f3205ac331003201bc4f680b513ea0cdc19f833b13e227a44fe81cd19820b7440990f900160f241c182a707660e842878a25050228a4145866d0bee06a4806902b08210a2e2da84d519a61952140c50f10260cb41fd88f9002e19b426a870c816b02d44f4834f13fa0a0466042838e5a43c2140c06f13da0b74500804900de27b43638c3d1431074e40583f703a6443a05accc106620a044f8834313fa01bc4f682dd102602d2140c06f13da26ac72e8a1484cf035404482051d4907d62bc8a0083e30ecc66241ef88c628120ecc58d140104161a98105129223e40e6805e830b3f1c10641199bf2108a03ac585140101c6072811480df1b7c50040598e2201043a687c70dfa131c6d88dc0808b273c06789ca80170d84212400986be2ffa002cbf90e4e3c6a001c0590012367c02c800905e208e4005800300e23c5c03a4003801608e402c8009003201140128345117e254c1c682e7163a2e5462887d505161304414887110f2243c0378003000a075c786407180b20f3c0048b3905ba0bc4409807106620d247438a4b016b184c15b911480e301641e78009167201140f588a9071a0b9c17e80b3016a2c9c08c8a4b017a2bcc03881678a8a02be2f28b8280e3016400480b5164e22a41c682e705fa046452580bd079e2ce402281eb12a62b84038863b001600640128345125e1b1c59782cb0d3a2cd437f87d7015e07bc0ec81d7121e1bdc2d484b2815f01140f58059079e002459c80b5164e0b741c6895311520b9c17e81190092094c5258ae10426006444d8a9f017a2bcc2c88b0301ca2f2c3638b2f044e204c5c181cb00e204cc350853b016605fc051801703021a7437f87d705962cd42c688b911ee0bac04f800b13ca00941a288bf015e0f6c02b84e30b52426208cc059079e002459c80b5071a01140f588a905ce0bf457080b310260b740058239004a0d1445f8b99039a0d9487c82b704a20f243a58f61034a075c140812b03f215ac2cb859511162bcc68385cd108902d602c80091f2101c6454838d05ce0bf402c83cf00122ce402288bf06ee3bb41e4825b03ae0a0487c8a4b016a02f457980710231057622a854280e3072c1e490f905ba07ac570804904b20d642198a9f00e22c0c2c886d3164e) (ReplayFast.packedGroup 6 0x40188d44802b00c400a4077800201da01cc031000200e20efc0310002077a297c0012165149600080310c85148e0188001143d148600080310c2d13d600086b08783000401883c0897700c400084ba850f0004018828689e300c40008dc689c300c400084e0898f00c429244b58062302a259c031000220aa0f6c00103d9127601888e4891b00c40008d5c88fb00c4410443b80622092210c03110390f3e018800116c90ed6018800110990e46000803110910cb60008840854700045b84241800220f210fc0310919076656085f9157906fe8198dad14bd04663db903310ae2ba204cc0990a8102d66da8d3a8133087c23740919c8e3bf2047c809065902360d183808117070407b812a809b3eac0954045835223f201bc0c7061900ce30f8623002d00c602289bf012202344ec89c3006200cc01b89b4806701344e1803307c226ba019c08f13be024404689d91386013436989d5009601144df8d2d13620b7401989e300320d942028927116a000c4de8e79084a0902026c045137e34b44d8808d009a276201bc07f011500c64e186d913be270c01886d313a900c64e18019011a276401880370d3a1a6c22a81d913a6162404c8f13054602d427f8d87093a1b7447389cb120a0f3a05ac9d30b12024434d84690d3a012c02289bf02321e143c480b505ba10ec0338f75041902664e181d913a6162404c80910d3611a434e804b010a361c08c8045137e024415186df1362081c03381bf027d046604689d90122012c02289bf00320a9c73c8437136a26f43a9844b0f6e39d408c41d9811a276404c80910d3611a434e804b138601144df849b038a076403382a3019a04fc7528d3b054e26bc7748e7513690a8e0ff808a827f033409f817e83b301144df81c5010a204c04882db05363fac1038fc7088e373488a893906d50266048869b0a7e14ec0ec85b50d3a07ac4e1803313c602644de8011136a2f34045409981221a6c29f853b03b2012c4e18045137e39e404c88130483417c4e941d9808a26fc04883310dae26d41a383491362046621089ae816b081c04540998b6a02344ec80910d3a07ac025803313c601144df8099093636d40e282db1fd6111c85789b5066200444de40998122012c4e18045137e3f7c16e808b8dbe26c2019c045137e024408c808b0066023c4ef880f00962e8c01acfdf0fca0b6c67440338116274c08c872313be01144df871913ba006404689d9006a00cc3de87bf139e26f43dc89e50bfa31cc4b28c8b0ff626e44a186db1361022e08c8045137e024401988110f7a1eec2f187b9139e27744f280990fca1c8c3968a0f13be2ef439c856b0b22022a04cc119012201144df87b913ca1eec4ee87bd139e178c0198ba3076a0edc025846b0e36277c7bf85910e72022e04c89ca809b0cdc4a189b8808b34b44d8804513720cec02689af03b21eda026c04513720cec048804d136a022c13389d28117024406a8363011a27646b889cb0b260a3425c85050dae441a026c04513720cec00c808d13b2249c6458965011e277c04589e50f6e15ac026828d0322158c2fb8c0c809b01144dc83d500320cec4938c8b12ca2db44e5847d141601344e787bd13c5022e04789df011a27640458227048202d44e14241808a32cc4dc40b5811a27642b58579009e272a045c08d1d3e2762022c04513ca02344ec8091054626bc0458331069a0d0c4d889b5045223245d082411d0207f400b8e9b1ed1022e05a89cb01162e4a151c4b3016b01144f280b513a60a8c62489ae854702344ec80910b2636a4151804e816b01144f280910c4236a44e189af0b1a4162022c0451a5a26c2022c08d13b201144d7839f1396022c08c8045135e0d7472e8da51369011608c834f072215f4022809110d639d405a89b4808b04641c8854d011a27645f4873700322e5c65c80450f9626f21c8c34f011a276411490130122272c49b803d0646395c2b18591072112ce4e5834f0bb90246048811888f30d6449b4091938e02444d785871a5a26c469187b7136a0cc472e44638c463c4a211c2dd21e502460488d2d1362271c4e185850f6e0cc436989d5084226fc1a18e5d1369108604689d9080a26e419b89b504124382202c22917d21fc475e8f1287d3165481c804e87c7202c08284b4879f00cc01b85571c16180c1e7404d80020f544e587af114e233c4a88035006625ac6268ddb18822da41728333072e013445c860b02c6394c26082fd11ee07b42988e06879f34844f243af86b60fdc4f0439da0c20f621c8c58b13a50dde3178f56863f16540e68702862f187c0da428186ba306a0ecc58d138504664ea86d31385039e104835f05ba3f6c12c825101ce1f8c78a8fcf0092048448d40e784120ec45c140b5806200cc1048fc30112270c05989af0b1a044a048c9df011f1b644e1408d8d8e270a045c579138501d600089051406039c5cb87af0ae61fb415a8317178101c66aa8a7880db3f5c276878c80d72dac05c87e880d302e4810403f9daa00fa028c6a1089a2e02027c6310bfd01361998e228003013c028806900d601b4026800119ad01be40984430f1a07141c54001998202444fa800100de27b40478075140a01c44fe808b0dfe1c8c3928bf9144a04641d7839713f227c410480d71d6d022e03889fd0502022c109809113ea000400c808f011a)) (q (ReplayFast.packedGroup 6 0x22740be80ed0eee1de440987b70ad6144c33890c70cde016c009451381da05f40e581c517f23c4c47840ed95a603b4322419f902634c43a740ed902605f439b80ed14ee1b7c3638a5b16120b743a984231e261e3c5888b0f038a067c44e8aa90006258c3db8b7b0b1a0f2448a8a3c899f0b745f9440585ca0aca0bec0ed14ee268c5868ad302fa1b7c52d90f9147a163473a417d81da10141e480ed14ee18ec00c817d1622133c587851313462c34286911501b62b4c5488aa9190e000c45a896322020acc3db85790add144e2f38513108d179e40988468a2724143c644cf920a204426789a30f1a2c32267c919099e2e8c2878846899f2044267851310922c32267c5e7099e1f92424cad310923282289c76f0a25036e1f680da82fb24141e480ed14ee0fdc1f883fb07f2321c55480170f722a4440580ed14ee0064587817d116a0c6410989190f1a2c3436286b7161124662868846920b211c16e869291cb204c286850f002e0a9c60c83f905aa3c72076c9a3161a22743db888515ca03b452d835f11a6239451e48f1960e1afc58448eb85ba0d7c21f48e9839e1eda141c06719ce0a0a473c89d0f6d23962c68ad291bb2efc38348d3839a165c1bd8c9b054e3df44a748cb869a0d3c52d8267147922de4598b06913b1a4c20288b3160e2274548833b067e2afc51e8ad304121b648708b0c91671b4c569489d880a2b4c74a8644880b29dc1a48a3d066e2a441a38a5b06862afc44d8ad30db210145864889806606d2423c9a316191d8616e84248d2703b452d432f95ea0cbc52d834d11310cbe459834306760d3c53b8a91147a08244238fc2854b378c1da423d89f608a43b08faf065d060e3498b0482b3268c00c889d16220dc4209865d02be32e41c28343014e2f3c09e841f0f6e03b40c1413d870a0b9c46988d1115622fc17e83751d220abc0c7809f02b204f20c1c019113a2c441b884130cba057c5e780a719720e141a181891112060c468841d09ce0aac43d889f0ade0b342be80530371060e1c282e7115222fc17e83751d22044415781de82bf0e14173834312ca258c4b488ab117e20cc5c482fd06ea3a4420f8def083a08f40af82a50306027c5e848b391322bd244ec3430f6e22245828ad30d8e1b7c2bc858d1612296c57a83e91479226e58486c715a522663db88978af22b4a444c3430d261eda442c58515a522061b280c5024d21e634e86fb0d6909d613a838090ef3c4c35b4275857e09d233fc67f06190c961928be090e30d7c72e486b83fe316a434c74d0f1114f637f8bf90fa2344c86180d3038e16d471c8a9083eb07d429e86a290cf0b7421f8ba71c9a066c78948598ea601b242bd0230a8921562358c6c90a71c8c492820b21cd0c4e1048a0f001a0c4a427c3311cba0f4e7b68e9c843308641e98318909b143428788131f020a9c5d3819b03961d2c7c4484b9a9e005a424c7230c8b1b4c583463d8c7a1eda0b0c96910661edc322841e820b0584082449385b642ba08ac4930229211e0688b82908b0d946a9484386a6143c2869115222121062c38e8a907b0b747bd4781887a1e042204839971e20e241bc0390166151241ac3d50a7d20be53f80bd148900b6279802c8637027418d46f380ca4392308c17b0ce116c60e180f5025d12ce00b850d0c3e0f72199c2e507aa0ccc6ef44a384ae005a23eca71017a28da09dc09f02b204ea09ec13d10ea0f3a1b9c5fd199a25ba177c5b109963c8a089c31b1166044a05dc6f30dea1284251849f04c2098c12e82ef110623ec1b982a30b8202ea1b9c4b3079e184462b42ef85de0dcc23e87f30c220f3a415c9631216259447f85c10a6a05642d64829a1fa0ad41e744dd89ba0e44478482789ee0cac0d4874a904b12046ec48218e4a3f6240ec067054e05ec1864815912e0f3a275c4eb0df901b616e806d0d6920161fd8fac90072b2419d8a9a82d704a40b580b08fc70d747b4832a8faf33cc286850f13f6005a03bc7a700ed14fe3d4853e8f5f021c04186328f23435c34e41bb80c611ac04b895f0a91045608981150722057c0dd474f974643ba390ccb1118500d6391880f00962e8c0f180348e1f35640cd819906511c362fb85b31a151c2e27b8dca84db005c1fe88910e1603340bc826d07011c2e46b872b1bae1222384c0870eb243b2304c3630c111c1e03e85448e07385c80346f1810e020c81346d78b26013a365cbd50fca33a416d8daa81570ecc05587e50bd60202358c4831aed1abe06a836304120c3a355d0011fbe436c28845f988d617e2353cad10d962bea14cc29911d1113e111844e8d3f0184853829517051a4606a83570b261b5a345d0d919b1100e20188048d0316446dd467f80b6152233ec0d71985192e5fd869a877b0ef435146438d922952317c6dd1e26316400b461781a605fa309ca7118a22a8a301c73717d21cea2ffc08706b2445460045f98e4a1a7a2eed0610a8900260fe80088b9f338c3db45cd94fe0cdc54c457780861f42125c12b0252092c1b3457390120fdc40145238e0e1c1412044e99f56158a1cac203130d0c1e184830704b106ce1ca81b280eb0ccc1438c8b0a4500c60188074800300c400084e8800f00c400080068adf00c40008dce805f00c4000802e87b700c400083da8aaf00040188ca489cf000401884e68a7f00c4000856e8a63) (ReplayFast.packedGroup 6 0x5ee36f8a4c808b03d43d78331101201146718d1905ba2014425404587ee00fc8678328807f0fdc40480870eb200fc1bb910f09de13dc5a587b70f1a0b7435a8ed701e100fe3ac8572803714646b38df2801f3bbc8238045033606840d481a5010a006c00783ef07f60d947db812b048a1c8c3888bf9007e18d40bd802d0b65091634e869b048e40ba01fc2dd17f21dd41b2844702f204aa00dc0450106021400d803f0d761adc70b87fd0d361bec763401b80a21ad443c87fd2031003e0d2819b049601140d081a9010a0f2400d800f007f09141238fb6801f1a7449286a1180601445c186ff182a1ad40bd87370ea6003c2d9870d167a18dc4a983031755006e05983c91d3e35ac35d86b70812114400d84731c2e1cdc34d87bf0f9605ec37f800f0e1a2cf431b895311520c0c01f8638849704ac094824b049a34aa413c74b10ed205e07c8b5f104e369a19cc2e71f1d0b0e4f582c31bf9085619c82148d033f9c34047cd8a3243a231ccf17102d0c9600c88cc86470c8c19241bd86ae06f22d0c5a10c7117c62d085f08c6b16843e645f38b4218d2258c5a10be512b62d084b08297168425640138296004a06ec0dd002505160a280128bb7176c00945df8bbe004a0a0c1410025051e0a38012829b053400944ab8956004a316c62d0025187630e80128c37186c00946198c32004a2ecc5d90025175e2eb80128bab175400945d38ba6004a314c629002512a625480128f7b1ef400947cb8f96004a3e3c7c70025239e00e848307510a2e266828a91a70064765407587aa01d2202c3370809219e1af886685df38841774791803a1e42035c01900d5122e6ec848a8a3b021c28e48cd967e405a415c7cf16651e9e28c882a856f204c15b419d80c606722b6c7a70ad9232e0318bbc8a2b342428a48bb8b2603ca45bc44d21a522ce00c8cf88f5300647e845258f52149244ec01919951eb600c898289eb13d441a434b847e0d2a25bc01912f1009e25b802684331eb410c4677868619da44dc811122522660198e2e82fb44540be489786c2234a443c809129122163d48c4c80f31ea403c4105900e0412424c3531ee1211e1af90ca803f165c00f48398b6e31e21f6c3ed206d1ffe311896c841f2f5410742cb8f820b2a3edc44d0ffd03d63ed80f48b6716cc00940f581ea29c240acb97176d03d65378d29168a03d43638a7d0db22a043f7cf1317d103d607a8f9d068632d207acb4506860d3c51780f51a520cc45b747db9a522d1419883430fb636cc56247db868642d23e1c1b50066089407c835d06551e663c4878505aa20623bcca9d1e9e1f42337cfab0cdd1d9e129836500911d964ff83f31766112a3adca830b7629e2378c07d0de11d4674186f592aa1eda378c7071d82151a016c02d0d6918064a987c300263c245ca8aab0c0229e2353ca950d7e2a5a044c0890a091a4e32e8b248cdf0314058465d8da62b7a315cdf706ee060e3ad8016811312e42688183011218ac7218e4a8cb71edc32d8fc114dd196e1a18e751469191687d8aa08c7b0bb445d8bee8bd30ecc2dc8c6288ef11dc83845e78f86004a148c00312c507960f28290824b04940e84265902a09922a9c6a714b1144e3c88ef50de208ca25ac5fd07ca35ba231c0cd16ed106e28f8fcd0aa50f964a98d128607344c3e98a79072e2b02012c8391415008e011802506050de61a183e485430b64150416180322dec0b086548637028418d427f87a212d420d8875054609fc1bc432f87a200640b0863d014d060e06a8e1282b708a467f91150eb9023624e864e8027227400981830f6d004e009888511cd004e572808d00262afc1a18462811b268c5868ae511662c1c0098abf02b62a440468513147a36a4197451387c22b4a260c88703f1103e2cb835716b1056e56986d9161a004c55f833b15a602340ad41ed86220c341048f1082b71edc363856b0af216345848af501e628f20acc6af11d1023644e808d081e225c57a408d811a2f94588408d881e2bd40098abf02b623e40468013157e1f14554815903d9118e4658a76881f211c0198ad30d8e1b7c5848a1314b508f63c3865b0f1107b653b8ead0d25056e548833b113102360ad82c3011a1adc44d415b8352023400988f90066233420784f702b62c340f68b070daa1afc52d8799161107b6009832f157d056e04686db0d8a296c5f48b08811b13ec289808d162223e43ad87651c5502360468a5b00262afc36d86d50d922c345838b0908c60cba046c013157e1cdc2fb863b003226440468aa90fd219744b1896912a620cc11e8b0f113a056c4498c671ca613040f68a2b15a508f60098abf011a2aa40ac8a77116e36bc423408d802608f454890e3011a179c3dd8b0e8bcf17dc39b8013157e1fbc4b4883312ca22ac19d87b70bd22c243a685e716ad023611e8a910bee1cdc0098abf21c61fbc4b289691066258c497895311560cec585889b0f7e2c3c3db85e7160e43ac5ab8c610cea1bd4789838304b602322f3c6a506762644343853f14ee411c0e7453f872e14fc1728ea0847b1f9c11e85e7113608a43ed8f12847b17a411e8b088bd3004c55f86c50d7e2c34583875100660cba2f3c7671ea22d5c01e89da8a270b1c5c5417d86b6309a009c013108d03b63bb877910261ca45ea8ba30bd2072c221866d058e06a427d80168027))) (q (q (ReplayFast.packedGroup 6 0x60a054cd19207a427c54d8b4505ba133c31d80a902de1cdc3c48529152e361c0548d19213e2a6c5a282dd02de1cdc29e416f81523d94267887d153a346481e909f15362d1416e8a6b19c60cc40b7818f07922dec4b180030d8e2a1c54b80db07de3c4c29ecd370f1105be6718b45038206b47b2909f1536346429e81e102dd14f60548f65099e162431d8d19213e2a6c5a282dd0a522a5c3aa86dd0f12427405c84ff17c514a63638f64831f18ec54e82dd14d610f429480b9031e1b740b74529870618ec00c87e9196e258c7a78003150e012c73c418f8c7617dc05c85fd029a05be3638a96829b284c00b80f70356158c2b4814d0282164c24187f700ce11b47fa40a9899e21f454e8d19207a427c54d8f6519c600645a286ff17f2071c0c78951172e1b1c54b8529213a1b74509801701ee02a45bd84b507920fec2ad40a9a13e2a6c81e887d153a3d942678b4519c61b1c54b8d190a52427436e87110b9a2fe40e381550dfe0b74198816f087a0f2406d80a88a532d14671903d213e2a6c43e84cf031e25445cb8bf9038e346416e833118d22f9c0b78cce831f1bfc31d8a9d0a7a1de2054c7450e8629ac00c8c53150e430c1c6818b18de0a244a8900d0dde063c44183cf015214a20b7c331168a3464671909f153640f43f3887d099e18ec5fc87250e6e19dc38885cd0e822a5c3a28743038e055437f8a9d14d60d2400c8413070610a40bc816f074a1f4c543895712a2256c6048b971992349c24e83b510ca212c36e86b51c62064400b812b0ab206aa425cf65099e162431d8a6b0692427405c864d0922237a33bc2dd20fa21147eb83a51d85133e43e8a9d1a3240f484f8a9b168a0b745358ce300320cc45498677039a204c21284cf079239e44258c53150e000c4b187ed16f617dc39b866b127239342ca86ff0e223e348618c6f0b9a255c456c6ef11d921f63f38d19207a427c54d8b4505ba29ac6718413066221f439187fd1a9222b45498677039a21dc21248ad8c76361a454c5951bce1adc11184e8910f1c6c06980b491030e8c1d2871a90f3165472f487790262e8c1db83a717aa2f642878ec300562e2c0cf48598db2426a425c383003216d444d805b153a2f6c3c3482583823c4a3fec80f05ba19043948bd5174621121a3c2f1068e03c23fccb551cea290c1a486c5148d1fd62b58955004219e23f0cbe90a0e00f2203c40716b9025e00e90f1012e1d3a2ebc5b51b72175a3d7ce7f1ffa0ca2387c1b50b2234ec1ec80210ac23564244850d0cd109b630c861f0066188c31085911a7615040108bfb0cf226a411586351af2080c13646f38ad6287477442b18c3e1eba08ec80d0fca1ee43df800d0afe1bcc0438355064e0ca437383550a1a090c27d82b10cda199c08e870e8f5f20343f285910a822fec2f8c9f702f216444068565220a17c439542df9e262fa462c80170a1a0b7c3c447999e262fa435a8c591c2e1204676478b802e3c4c4564775861e1c3c3368c7b0b410c161dc83051b66439a3b3c59107b218ba3a3c3571c89195e7ea869c8bab198c3c3455b828206aa218c8130f1e35243328430886717542ec80668863445422143f3902600cc1f982d50cae1d3c3f2850f08621d1c2ad832708661e8a32bc6570fc2110a3b1c56b169a3ba227dc50d09f61e12218c813065210c45f944cf9026133a3a3c2d5058a1e2a384c50d0c3619b237dc81305ba07145f990ae8dd70f2487c46e98ad623f44dd45af854e143c1ee4451828216ca039c45100e5146e28c851b11da1a0c37586e9097616ba10ac67b04291a8622a869a8be3067400644d185ba354434d44b9897211a42c984b91ca213442f88ed102e2080c337467999463c7c6d446398cf21a6a1d4c3a9202a04044244637972e220c37187e8812f119c04b4629838e22022f6c2291d8d139616e876709a50ab678987991d6909961568264890f11a434d40dd81ba02c223bc5ed00f910260f8820b06a63f6440e43fb8c5a18a400b4303835e1f043dc83fb06ee045c1a587f51cde0ddc08b823f0dfe10246fb8e9f06061ecc1188feb1b0e43b2204c377022e2e421fdc7b90f821bfc0d783fb022e10247378b9106071d8c18186b4881306bc3e087b907f6045c73781af07f61bfc08b8b910ea61ad4203ce170d350c0e27b84ed0f660c0a1fdc4030ffa1fe41fb87b90f821bfc0d783fb179a102427286ff179a101c31d8b4b20e62b22204c8250d69101e37f84090dbe2b742038ad488132f345328a5d080f143418143fb80862c945f48db686ef100c3b1823f195d0c0e5e68feb0e1106be53881af02f720040bd803f0ea635a41a28de7168a29d46118a7082f729c40bd880105d229e465f8a81007e201c1a287c50ea61ad471888f9221e3ec46258407090e158c3ff906685d329c42c4803f058303d43db42a185b241343c382c1040e0a82160c2c104f5091607a87470f6d00fe01f8cd0808b19ec23b403f901200fc1228a7914e2162436387b714fa216468c403f848a32fc54082e916961edc0228331197e2a0401f880907ee221c60c8f5f002e0ca45268199178d0ba61228cbf150200fc40483f7075e3e8c3db833106520a747fe424d86b20b7461a868f08890916405824519a22d245268a710d8e29f43a982e88497338c87c8d18848b3344653880b0eb214343c682dd1ad1) (ReplayFast.packedGroup 6 0x119416e8e4d10261e246f384cd1e91097e00183df12c61fb2128c3ef0dc9065616e90f919aa0adc78986d10c460652125c87721f1086e40784271d8610443f2825f005506de86387d6835b000c64e4183898e32a421d414d8b2a02920a0c5970a8a3fcc069871a811b07fc111825080e307fc1118270809b1654019887909d100562438cad01920132007cf6510b2023419b801514da053403883831a32338c5a282dd001e036c37281e0801f003c68c8b4505ba060c0a6413f9e261ad200acf6510b23d9481d814d168a104c0468ce302120cdc68c81af150a0504541813f1ec601c41c1833105ba10940078f65002a29e42e38183071e0bb41ef8977003207843728d2f03421a6c6c38e990f1221a464087370b9a120c5b58c130e0a1b3c4b2851b0b65005653c85c70b020f7c00c8a75143615b400a848f18e9060e3aa853c827f023468c8337035e0dc40a680710706003c6718b450662428481e82dd0096121c34d9087195a071c069843d1d8607840d2813f0a7604aa0a0cb451a32338c00780710706060404683370662427c5408f67028106064088f7b0fca0b5c673414d811a0cdc1f840a580663262038c0a50e6e01c468c808d066e003c6718b45207a121c65680c9196a29f47f98f651d4a1a6c36c846b15020b7486e40a580e2023419b8019001e338c68c8b450662029481e8597039a121c656814d01922a0c0c08544814b023419b8a79035e2a1400c80a512c62dac3f48a6d0bfa1f2a052c08d066e29e40c18a8312ee34640d78a850472254c45f87d30faa1d6c2e587cb0f8e314c53685cd07be2dac67d852f0a460dd44b2888f10e63d94130826319160294363821b0ff5060e0468337035e2a140c1896312ce332445f87b5011a0cdc4bb81af150a00643de87bb0f7e17346298a6d1b460f7c67d8375026e04e412e8263097614041ed418396d61efc5364181835e2a146da82d70b6a36d461f865514da0f241d1843c829b178c2cb854108d61d3a038d0a11ec634640468337035e2a1400c800f19c604245a2841306620b74038842514f216040a08a830b8e1f544a8895b172e33246ea814d14da060421e86e5035a193c27f87891e260fc20c0cd19011a0cdc0d78a85168a0b7400c800f0792036c32a87371eca1e2436384ed0d6a29f20a6c7d512a22e5c675895b199222f41ef82ed187e33ec1ba8737055e1e241c884ff10f6193c0ab81b682830b742128a79035e2a144078f95088e16d40d687bf0f7a0dcc5364071811a0cdc5a2807115062e8c5a28d19001e338c3fe84cb1eca1b4c34d8eda80e33d8c0468337028229e42c08d19035e2a145a282dd0032003c2e387d512a2256c5cb8cc9030601c47b28d19011a0cdc0d78a850f9e003c6718b450da61b1c76d8a7d030210e421486dd0299060e3f48c770c8d05362fb85fd0299060616e81811c9a0f247d68f1282833d8c04683371a3206bc542800f19c62d141258813039a0f2443b8a83030237cc3ea85b50e12036c3fb808d066e2d147b28813001e346436386d31c9a29f476d8f130d36421c0a0861d1d3216ca0c0c951172e3fb45bd400f801e40f20a3c0c90115047e36e89ac81530b745ea880f028d003e2ad811f1a32023419b81af150a338c00c80a90dfe2d141988de51a2e0b743918bf91506071c0c18181001e10f41258559070605e4536812b07be4034038818f83220a32007c00f104d06061988b451a3202340548ce3066e06bc08f8de5150a345c3918a8303063d8c5fc81c702aa1c942e687450e860cfc00c8413031e005c0c0849d07f23d947b185851a32023419b8b4505ba338c198843d04960e0c53c85990b8e0a7c2fb8caa87f31dcc3928bf90e460b7439b80db034a314c53683f9084a166435a8de70d6e0144123862887f30f245418737035e1bfc1c184290fa619dc4ab89510b2a22f453a83750a2e22b20c7cd19011a0cdc0d7811f150a345c39b8e3083072fe40e3872315061c9416e81af150a1bfc00280d314f2060c2c98a75031e258c4a983e50fa6177c1c185490f02185c70b81410f29060e5fc80d3038e04ac41d89470f021a640d2874b09a5047e7b285291ec6023419b8ce31a322d14198885917f20fe40d78a850e462a0c5fc80d305ba1bfc0c186050bbe15242a2869908d2134c12c8223023e0514058455b8e2242821fcc3f914f114a62948f65011a0cdc0d78a8506622d1467183c907be29b442c855997f2071c1d287808a533464046833719c62d1419890a1035e2a1400c86ff05ba1c8c5418b7b1826258c2e3895314f21f4c1c18424853f070437280f7053e3efc0d544cf85ae0a7c7bd43f980c23c6a054c0a921410ede242828c828f0edc42240a98dfe02343918bf90e4a02a40a38d19168a0b74046833119c60cdc15b8a78828f34645a282dd011a338c19b8a83028e1b741f8c1831ec9051e5a281c71d0e021c042808d066229d40c7896312a61f443e986070b6a0e0c7b18617087a10441f28146831f2f9c60b83c914da39e421e41838d8e29f2054c337035d02365a284131a320cc45358ce306923d9481e909f15360b740548a9f0bce1f0440485cd100a05bc37f872317f21c9483e815507920fc41fc8a87002e13643ac878d09fe023415b8a92811b2a742c485bb1a26256c63782891992098409b808c82df202416e8e4d1a92)) (q (ReplayFast.packedGroup 6 0x2a141c28b89044a0d0419c837501d6097426088628217040c19b87bd0f7e267400c800d06f2042c5468a99152e146433d8a1712ca23b462986c91b5e293a085cb5302060de41b78723066e1ef43df899d003218ec006839118a6042c28c8a2b1f9632344598965115623b4354869d1b3a2aba085c98915da2a945758a7316e63b4c1c28dbd021632344b28c6b026a04dc09c8217030621fa1c8c103064e0de619b86a706f20cec5a94379866e19cc3df899d062e006400687bd211228ac3db85190ad61cf45514337862e040c406800d066e1c8c1b7869b0dba1edc2b589bb136602943ed8c32866f00345a9840106760cda1b8cd4b14f50cde3db856b0dba26ec0df8a1301490c5e0818317066e0dbe0078daf16a10cde006832b9cd61eda193cdaf10a50c5e0068b531cd60e443db43059cc60ff444442ef895e16ca169c6190ac10a965cb8b6d179e1cfc87e82a511090b0600c833b1975091636c87b717220d0c5e68a70846329543e18a8a83f318ec2b741b38a3211742de41038f7641bc04f8ebb0032040c3df906f0366027a0ebcbe9007a0b1c2f641b3801a2e4471e86d915722a8c5678dd312ca22ac6488a3710f22e040f58209171229c2081d06f013e00347358b910db22ae43db8343067629c474a8a8a813f2b740068aef0b0a2b245c887b710060d0c74a8a8081332f542f189c10a8205cc7128671089a1ddc35a400d8f72027c55c809f0132003456080f520bd027e006809901ea0064081809f0e46012c24387bf0366112c7f98cad210e33a406685dc836703d4061cee50f6d027e006809901ea040c343852b1d7e1efc11883d1048a0b9c1c2897505820cdc4b2896312d222ac45f883317120bf46f78c491d220dd40d981d703f2027c445885d01850b0658c82b18db22b52122c00d01320912118cab304571b645514225826e1eaa108c2d31fad067674287b6832f162456b41038f723e4c847852b001a02643df87bd032e03d408e8019020606745388aa31776245c51b87b7073e41520cec00d013203d482f811c832f03d40cb811d0032314c4ce84b712ca258c4b488ab191622fc419908f18921edc7728589207e06fc5388ad7151608e41bc83851d223e1c17e8c5f1a2a238c16641978bfa04765b38b1282370474560410381322d2c00682c081331ee408185e3023620340cb89f70b220f640ce80991ab21c8c31782b10cd502660cb8103023602640cec5910bc615045af8317089a1d9c2444099801a178c0cb85910a82046c08183d913ee203404c8d590092007422688230ce222642f880610a1a230c108878b0f061b041128252832f178c0cb859710ae003407a819d03eb2be43698ad0833b046c0cb87bd0a3e00343df87bb058a313c0698bd511860e0c05980190f6e15e456d8ad7154619d419c411b820606740fa85e30b2215045af844d07b20c5c00b89f7019208ac4c7811a83eb06744fb85e30b22150408183d9001a35648378021060a0bbc33487bb0066187c0fa848913521f646568b9083eb08c43f0836f06560c9c2af8370833b41bc2f181970b2e215a0cbc00d1dd2196a081c7b90206065c57086d305d62c9a0cbc1970206178c0ce859710ae00342f1868503ea0b1653d824f8da629c20cec1970f7e26740068103001e3bc42cb85e310ae00343df8c530f7a1eec2cb85e3033a15140fac7bf001a314c406800f0166034c5ea88c30706323c17e88a70f0e2e5c39b88b2833b19643288a74832f040c2cb85e310ae41ba081c1f5032e20342f189f70b22067408187230fca2f4c49241038b22178c2a0880d01321134081422d801e1eda0fac5e3032e16442a0800d13ee01241b48305045a35646e186690aca00cc30f80d917223fc47184197801a003c1e2411d963a0f44555400d83ea00342f5811d0a0a0b1467a811d849e07d4006811d032e2034830819c832f07d400685eb032e41ba19bc3371d7d07d60fa85b919d20eb406a83a3037d0eb608e81f50bc61bd2182c4cb0a290aee8378e95172107d615d83051e523ba40fa438f976e282c57b430585760b165a581f485770aec390906f13ee035c507857485771414127c95503eb04743db4197801a0eb4396846b077a1522093c8dd00cd04763dc811d07a60b142f5838f06621efc0248127048e23740cb872d041207d20cbc3d30662065a123c1fd049d065e6d98582824f28dc1a78ab8823b0b142f5811d071e0cc446480d506420aec0fe854908ca3da40588197024e091c3f142bb858a21540df4255959a0d34534411d99ea04741e98ea906620e3c1e98305023a012415d8255044a387a182c11d071e0cc4190830b07a60824842834f148e1b3452042c5871e0cc40068321061a0c2c06b8067040a0f4a08ec5e30662203408e800d061a1f9406b8bd4823b178c79487b90f761ef4406838f0662143c394819d0b220b143ba841902390b1640687e50f720c1408e87850eda0b1463f42bb80920962127c22117ee0cac12781a5057610321d1c3b90c110e3e1c781d98722423a05cc1d9067602e21c8c33b08010e3e74185fb0d5e2d3a1bec1cd0b2e0dea1b9c0850e150dc628386bc86231a8c7108310866f2edc3de432d88b6158216bc5bf17da1f32157c0670f3e0c342cd861084c722fc6d185c30a4e16a4196843b04c60df214fc5bf188909c67cc8bf884c3) (q (ReplayFast.packedGroup 6 0x86a04cc09920ed02a60e283f508890266006809f05ba203c3dc80990152284c36e8017017e22ec0d48fac817f00344a18f93001e25545f240a981322d84006809f05ba0a0c00787b917ca3e4a04cc09f001a203c05485e30b220264320850f0e9d02a669a809f001a02a44dd82dd0506003c0f787b90182265c5938a951642290480d8a7b15ae1efc55687bd07be027c0068519022602fc509803282271e6c4c988b1045902fe006809f060202f428c853708ae1a0c50986dd002e071405f40c1813e02a400682dd050607bc06087bc815300340548365032903064dd80c081c3036c22140bf817a146400683df060214dc05f85d708b2125c0cf811301da038435b84210426090403c838904ba2302180c8fb12062db44588079045b0cd4109822c8183003c28c80c10da629c423e8a8b05ca1a52060c67501810a0e1ac839f060108b60f584e483df0034407874d0e2639320ebca4f0d922a5a04fc7b9013d05a61b081c701a204c20adc4690289027e75f8b91013e05a483740fb9baa191c32484dd00aa127204fc7bd03de41bc04f8019001a0a0c07d8b1915022bbc2fe85810a3216dc0ad8b31045a0d6c62e8ba91656075c6868a6483af2684343860303ae1fa410f8afe845b1604116415b813e03ec58c828315de1604540906f001a1c6468687b714ca003c0ad8e3c850700340f780fb013e2c642fe8add0aa2162411642578db603c207dcb9103de03ec7778e3c81f71eec04f800f0f7e03ec4b28c8b0f6e15ac5a58ee505621624545877100f2037c1098e3d0ac6404c76380830be5058e0b1849c83df0c64523906f001a0a0c12b81ef14ca0d441a9809f16321ec418b8aee86331ef4141800d0632095c724906f016607bc04f8fa500321eec19385fd066e1fa436d896514ae23fc6c043378e721b6c5314327947e2b9c4208a5c82b72fa40ad875f080d0c66141906f001a095c1a983178142275c3ec8574862744543d7425784ae03ac18942578f760a0c04f800d12aa012437a87f906b2095c2f6428385062744189c09f0de90a0e837828302d305a471e42e1969608b2141c09f048b003c37a4225a22a309a018c517172e33ac0184217955a1b4c55141f195562ab455288391545060678c8b7c81f71eb42fe89731555027e5c8809f0ad641bc07d81f1001a2f643ee818083e300340e688110ce219ac277862681f741bc04f856b1376003440885e30a82232c23580fa81d73d7c07840bb95de161456e409f848a3acc8378245013e08945c881f10f761ef43df82831c1a003461a83590e76204400c89a115de2cc45958a8118ba146433d885111de243c4988b9f11ee258c1708aff1112085c52380bd01760ce42eb80ea85c3182c5038e0f0fe50a0e55986c5155d07c60f8800d0766207a0b4c16900190916006822512862e420f8c00d10220ecc0f8835304160b840e58282844b003483787b70662003c3978e5d18560a0c06889d0842f0d241a38a47039a1e8444441b38a3234ca09bc60b15a1027e006809f1722250c71e40fb941e1d3a075c6ff1f51027e006881101d62d040068811013e03ae050822c8157273463e40a18bd2003204fc22d001a204405586c2801b1ee4006402781f61eda006c7bb01d600345b081370142009c3db80f51d2a0952013c1370f7a027c050876f01d600340d982170f6e03d401383311cba24ca013c0190d0e0d340138e9514c5009e2db85fd004d085e07580a1026e2b043db80f5069a3a5452e41b395ce2aec3db8c4901ea0d348498a38826f03ac0068b610f7a027c050872301d600343df81b3159a04dc57941b3933a420434d84551e0214645db85b7170d04ee1e987b6826f2c748418a9e81433e4c84787bd042e006404f876f01d600340508b1315d22c842db85810f62009e28c813b12ca258c4b388ff1216332429985ab0c8e11242508495004d028605080c18da62b6a050c00d013e085c3de8d471922146400c876f0cea04dc2db85810f621b4c1a1813b12ca258c4b387a711fe23b44858cc90a6a06cc2d586470142128428480c110be23d209dc5b70a321fa43f690fd014e1d0c20b88290c9221d4490891f11fe242c29a813b0fbd085e3de85fd026f03ac08e40b995820d3405c8be914b9040e5e1898c81f72aec2c08ac0813f42c483780eb001a027c69f86d915aa1ec4841858101ea0d344278245141e1cb41dd90b90626293a04fc09f20dd03ae3dd800d026e2bcc6708137191204dc08182170f7e2adc5668225150a0e1407d8f17001a2bcc39187bd0a3203ac34d8455120202f45258eef1b3d08960818327042f3e4c09bc225020604dc0758217216a2b12112c103026e1ef407582170f7e00640068225062e146482885851f963dbc65c896315b229c46cb867b11b50c5e0818327026d089608180eb026e085c0068d02842f1c8c006892505be085c2b583d91cd5085e19380f517c904de09b9076830737f41ab8816817f14642e080be826f03ac0068183026e06fc1cf80f52155060e09b8182842b0aac0ef4183801a04e607a832a826f03ac20581be81d71eec0754135972e2db408588b30d5a0c62085cb9716da43f415983c081d70c5c2a68019020600343df899d066e1ef40858acd15e62a7c59a8ab7165e0cec28c82ed042a19ec441879b14d2264c31e88a7118a085c7c986871b5e) (ReplayFast.packedGroup 6 0xf241ea8b4706ba33f2017c0430d123d142928b46804700645b48951172e43f41cb89571156008c4ae883311b225644988675005e21ec44f81570552015424f81b916f21bdc08887450e86242417f82cd04ca3772037c6d30f6e05bc0df82c5003202640378b4b20de15ac16e8ad5033e255425a836501e60a3439b84f7090617bc0a385f280df1edc369906f001615ac04c82dd102606140dd9109036201bc4a887d30c260e0c06d8443038a3c4c24d80171a360b24134873480df06c456d867512862a2c1728985030a00645cb892d16da220c20291010336255c4a988ab1bbe0f241ef90f9154628dc692806f0b4e155c1cd81f705f501be33a881305ba2de437b873704b6346c1648e7900dd066e5b68b97173a066a0ddc1b312a22e5c5688ee90dd6282a0d9c8130fa60e0c41e8ee88363397c3a68dc1205217bc75a8033193e158a0cfc6ff008621a43a684c50e29066e10e801912860b7440981850fa21f4c2e18383130a184c54582a30482101488083cf09b2183c06d87e908861cdc27881cb19aa1c5c56d41858dfe010c3a68cd482df002c32e415d84fa07dc1c98db50f2e02cc0ae869682af227c4868241055217140d881570b1e147c30585ac805f006487e802f09e20f5a022c1cb008902f616a8016800f02f400341658662003c704834682272b5c36c8b22813341bc04c80f5001e044c53d8ad7068e250c3638b1e8227026407a800f049e07441a3406d8ea620240364099813242fa080c80502dd03b62e382f505e620c467840e19026073402f8888815303e44ff88888133026483b409f80161a4a04ccd35013202a404f858501c203048188ad681c339ac04f40c18e9a40a42f7804c81572f9416540a98016006404c82c5013e15ac2c28e6b15be2b5c6cb80430cea1b5452a839f051a2a2c0c882e5053e028204fc2c5013e1eda050c6190ac5027e07a800f00560d1a04cc9bb058a41a473a80978da628da022c3a501c100d60058ac3164a010c5b4402b90260b741ac80a90fdd003616e8c3c8017006404f800d00560ecc01a81130e4643c467382db0416002c188402b801a00d4089802b008a078c04f4045806a044c01582eb0bc602640dd402b813e044c39187bf013202ac01581010c72144c05f80ec8057044c0558723013200ac05f8bdd0132044c39180bf02c900ae01a800d0056073408980ab0e461ef43dd8099012e1d3c0cf87a30bee15ac2ca81b30a26075c0b28a6314aa29640228a608057003401a881102261c8c055809906d600ac3f2838313761efc629800f0f7a02845268a57145a146405e80c08057044c391800d006a20443df87b917b2339c44d82db038a199421f802b0821028600680351022044c39187bd0f721f943a780a101da05963648e9681db00d400681130e461d3c28788110fca3b9c3c78033086a067a055c113006a00343918811015607341ad8c1f00be226c00b84fb033d030635089008157044c01a800d0e4602ac5ec8ce705b610c2055c113006a003439187bd0f7220443f2874f0a1e02841f9819f086a1e3a050c50f0b363cf43d181c5086a3d042d04035806a02ac00680c10142203c04f40c18156003401a83b30132027c0608c970662366c076858b145903b63db86d5129502ae3dc80aa817f18e4367869a815702ac01a8b61001a027c40783b30e461f947f5882120862072055c0bf16c21efc3dd87bd013202ac52f8a5d14d2298c5278a5714a217f433a85191ab502ae055833d0daa0592055c6d5152900d604f80ab001a00d45b087b901da02646cf416597ca2c9a076c1ef017f027c05f800d0766203c0768112824b208440e4113813206fa076c72308121f92060c00d0766203c64b89d70d9502fe3df8099018206bc05f40c1813e02ac00680350132030407687bf0f72367c1a38bbb1b7d03b604c8d9a81831efc04c87b9017e03b404f800d015600d43dc87bf013203046b98bbb020329443648aae81db003404f80ab006a026452e80c10d922c52060c00d101e0264317892507ea0404398820d030a307c03089b71a9902fe2258a6c81571efc3dc80990896431455640998032027c04c80c1001a027c04c87230c820b7408940998f723e4c3df8165013e066c3f38125009202fc04c80ab03e902fe006880f07662e9c475842b109a07145ea802b1c3102ae3de860b0a3e1eec04f800d033602643f38165024a3ba416e880f18a608b40558b9b017e11cc10986b91bd21cdc07681c518ae19041e4850f1746110a055cc53001e02ac70e8aac8157086c33a8a950156290210dca990156291205fcc53001e147c77480bf121e086c519422d8ce63f344524125801a203c092421b916a01e4200419b813e05943f3819b01320b820cdc00d101e0ecc5d388eb08561efc0cd8bd5043507be0078be482cb07bc0b2907483df250c00641658f7a1a943dd809f03de00341ac87e705ba203c04c8165076631947cc8bd5186a1b9a0b2c6a502c907be0068359074e0fac61041d1928641da0b2d07b0ce61f9c0b286bf180d0596305851f0d7e29ec7d08aac824b0734125883c81570f7c05540bf8c16106a04cc019001a027c16e80bf01321c8c32080c102270034407872302c90306006880f084502fe3dc800d101e0ecc1af88eb174e1efc215819b17aa0c343f2830b040a339c0e881250306))))) (q (q (q (ReplayFast.packedGroup 6 0x72c830877e82e70b7400a88131c9a1b9c16390f92155044e3e580150226046c2e98157078a051e00281408227044c00a85d302ae164469d861901661c3c0a38173195a3b741258f0918a616443db82fd114e41345b68887113a1b7c2c68a2c82e72fe40b9877e828f174c2c880210c3234ec77e8562822700540a3811302371edc2a98f330af2190a089c015028e174c0ab87b70ad63ba408980210e36001482686f28227204c2b58ee9107620f2061c7110225005600c801481371bb4642401585b2026c53c8ac11d9e026c56a82eb02ae005406182d901362b0458e8a7903ee046c824804b210e06e41cb86dd0f92147425680170d62118c1118cad03fe07a437f837f0fa61edc01e89530ad60ccc549411b85b2026c5608b1d132a06e453c80150d4a055c3438aab02364124001828711a2258c45587b70fda01542b589550bee369c54942eb8dbe297204dd0bf05b217441808157002a012c06182d903ee412436e851d0a220bac04d8737096a1bfc32b900085d716ec2fe830b0096421c36e87c9142612b400b86b108c632b417585ee86173c244698911196d030e185844b0f96030a185d0bf002a412450983fb11761bd2180d05f035d0bae39b86ff09690b6685f82d90896055c00a82eb0f6d0bfe02c893f18050bae4a7804b0ad62d2c4aa8ee50dba39e419680db03221f2c2b185f3034607041c08129127e034c5c142d9a17e055c00a804b210e1edc2b58b4b12aa0cb41b281c701a606440954015a17e00540a1d0790f6e16244b889c4802b412440082ef1912055c00a81f705fe0bac061830120f21f240a186ff0f9617f41f289631a1d050e2358469195a3f7c16c8067028619bc3a8430185e61d4217fc1570f6e0bd62b5895516be19e422682f2802b200400a82ef83760a4e36381ae802b41240ab829305de0bd42358e790dea421c644859306ca034c0e38685002a1e042da85df0dfe0f243e88951102a41e217ac1570dea0bce2c989471ff10bbe7dd82eb8f6e41e42c48ae115b20b5e03c8a8a8527055c16b829320910b861f583590ab232b42438f69019202c434d814308d6421a149c3eb06b238044a28c3117ee1f24243829317f20e947a58cdf07010b5e7dd82e7071a1edc2b58b4b12aa1fd407c86790b6a33dc05984da849b201c2c886210d023bac6d484ed01b1074e40383f7049a1d640e942c59b6a07341be8e7900ce007c0838616855b0fac0e6837d06b6403a136c381112234ea03cc003116a06b43568078831b2364270818d0b59002e005826c8557002c16b42a980160ab20a4c00b02910a8e00584b8853f002c31a4289801612c2141c00b18e109fe0058e4a84fb002c86f426980164112132c00b20f909760058fa684b7002c6b1424f801638fa125c00b1d9109060058d7c845b002c3fb421d8016238210dc00b19250846005873283ef002c40c41f580162a720f9c00b159507be0058a8283c7002c40d41df801629220ebc00b15e107460058b368377002c59641b980162c6a0d9c00b167506be0058ade833b002c580419b801617d20cbc00b077d064e00583c2831f002c39a41858016299a0b7c00b1569051e2e988130b22051c30c866b0cce24e40e5850d17f61224411854282bf002c17387c515690576409883d06fa39e20abc02320ed051e2c882d28227204c75587850f0e143405e402f8ea6043c16e878d14260e2a011c02f033a00bc01181130f6e15ac56b85790b1a2be4520862101e500be0df802f20de008c3db856b16962554509804e805f41bc04c802302de1b4c0df81af0bce00643a987c10f8a201c021834518a6184c4ab87b70ad62a8c4558909170a02cc34685450a8e23b46da851f05b21e1c7128de715a1008e81f8f93004600bc591819d15ae1edc2b585790b1a2be4520806f831e0282017d06f001606fc017802302de01bc40c90490f6e15ac4aa828d01e612141fd8757042101be3e5806e813b2d1c77482e50212047c1cb8b690ed237244ab8951013a322c09ecb9707aa00646068b7b179e064c2a7848c823f3d0c55c406f8c760b1478487c700dd04462c881b080df006402187d30f6e25444ae8b9710661b4c5518ab91e562b6c4848289197224a45e787450222077a02bc5d30cd23dcc2d987c709e630542a0405380162b2c4d28019156a3b84173838502be32e40538bcf027a3e1c1cc841f0556139c44f82cd00a6015c6f781f304fd01561ea853e805f008c0df8055164606744a180990ba6204c037802e80ab06fc011906f00aa047c3db856b12aa03cc50983fa823f412402ad06f02de02642e989431026061402a806f8c3244242c881b11cbe0284079866710c2143c17740558ba6204c00c87b71dd206cc87c893912a20f245e440358f8e010a011c2c5037e008c5938055158600d458981971e0d00d65618b23013200bc2c881b115ae00d43db89530b1a0ccc520839f152900be0178af880ab06fc0118b23033a02640178af90b222b5c3db858d148243e407981a9023d00be6118ad680473e440df82c502de1edc369806f00462d2c2b58ad5157225542dd839f18823cfc5454023a0de18ec03787b70ad61b4c0b781bf04720b1404c852b005e06c455c804315b60e5c5b4802312ae24ac455815c805f01bc36987b702de06fc162801915a2261455c8ee90a3e182c1cb802f201a) (ReplayFast.packedGroup 6 0x1b7428e863108c2005a062c1570016202437a859302860b742688bf910762112042c445045a05d4843407995d61b2452b40158016005403c815700160fdc3a98e9f0f662fa435a8b63045e41b203cc00b00f2074c023cd91008d01e60059049002b20241fb83af0f6e15ac4aa83d90c55002e00c807900160caa008c02b102607341ad805f002202140be40119e26005c35b86b50a1a08bc24087851ed22fe4062904e801701e40ab800b002a0044067812306ce415c00fc94f003d048e067801102ae012c03c8015210e17940a39056803f048c0e1801e8247012c78985971caa07245fc8b8300ce413414a869f0baa3c2a067c157001601e400a8011078a00a62cb8005090e1a743c88f6905be03240e188ae8023055c00a8029001601e40088079078902be41680cf16d62a9a008c01102e60a7a00fc083129e007c6c18ef4803f165c5c180af034e007a066d1031545030e305825e80f3055c00a800b0052030c066812300f242aa091c1570dba3c4c00b862f202a407450982bd129e0d9c0918128825b1e243ed869a825326ec2e741239bce16540c8812d0ac603145fc823c819b1b7402585911cbe0334041862307b205342b1804906d206940cc8c9f10d60bfc05781e5040236d405a8067053e05e413640af8d3a02bc3bf40cd8b22397c36e8f13002e26b480e8a1305fe0a7c091812917f21c9c06680b482530afc15e8a130d6e0ae434e8789041a0a6c331826c82471b7400b82bd1e26001411e88ba8187055c00a80290016014c03a8079018606cc5428af315c2161452588c7156e1b7c37d8a688187055c03a80530c461ba45f2407981061b740a6407580a6204c36e8017202a40746198a130fb6362a029c8130dba012c0298f13002e18bc4d686b705aa284c15c800506d60992029c59110260714311866b0ac636d405781a51f8d01165d787e88023057403c894f0185002e00a815700160cac3db8ee90246046a005cc890016014c005804500222b147a98f068023002c02280110052005403a8128822728ac0eb40759b2201d4855400b90020054005859107b2055c0228113133606ec5628f3b152e0b9401c8531016607ac0b34113802a002c2c883d9008a044c149400b9912200400580471b22002e00a800b15b204dc1f08a42826f055c0918f530f6d002e02280110052005414980752156055c2c8800b022742d4363898515160f541cb8837106a16d435686548017044c005407582ae0c140918d010a321edc2c28985157201d45454123828e044e2f085e5210d029e3648a2c808b3224008801502ae011405386fb0235030e0e28813055a0df424982c4814f01141958045002200540ab80791dd22f9203cc8130b2e0ab40ae81cd06fa253c73c82c51e9a1c9c16d81b7002d01160088029002a01141f78079014e044a003cb99000e37c2053c623038a204c2ca80f707ba19ac0d5850f02e20a2203cc623038a204c2c8837b0cd6137c8574045802200540ab80452156204c0e684b305aa2fcc7c54045802a204c0ab81370b2222044098c250042151400b80db09120b54091804511ad004664482ef10023eec00880a7005200540ab868717ca000c2b5896300f20f64799811f0d8e0f445058ad080f3000c468899d0186266c5628a97050e22ac02a401199122004053801502ae3eec00882ef17ca26ec1188e6a80230bbc0428be50ad6004408d8f331dd243e43638079222a2a2a008c1c51026188c33585b502960042053c0a705dd04de6da82db0bca2fe4243878f1a92194c2448eea814f200464480a70b6a00540ab81371f762f940088e6b029707ac0574137814e16d400a81570f6e3eec00881eb015e09ba061c6c705ad029e01480150186200464482ef1f762f940018f331cd6258c0a5811f014e1b1c09b414b9dd2204c3b1850d0b4224e2061c80119120bbc061801502963eec5f2826f937608c67a986c70d9201e4118414b9e1200a400a81571a7602cc0058c53133a0bf426d88a711622e5c45e84b70b4a168c5fe879b155e25fc55084f5150d002e2c8854108d6008469d870f0c3e002c5fd814b04dd030e4008c8905de0054409815705b23eec5f280030ad626ec4b181cd0cd617dc06187e91f9616145b942d99026055c2c88d3b0a8230940598bfb002e0b5416c8fbb000624244b186ff0f0e1cdc16387e91c3617dc395856684df1c4475586fd04de26a216cc591000a221c8268f0a851f089c7fd406f9a7a1eda014c029002a055c1e2832b0096174c2cb80050a8a1a7478580d316e900a600a802902ae01bc30c828f0f6e15ac4dd8e5f0142012c2e988610b661f1c868428f873a18ba037c59500dd092e2b581ef80de26ea0b9c0590e223fa44f7869c8253075c51581ae80531f2c014411393762f92014cc89022600a47358be48053044c014805394e628ac53840298ede0054089802900a63c2430c854d0c761f1c0b9800312c61edc79289bb036a04a20f4cad914562baa0b9cf6f0c89014e0f780530472092a094c00312c622d4173899d02522a5c5e782b322021482094c00312c6234403c8ea715120e642b7402990020bbc0ab80150f8e204c30c811302e6253c3db856b13763dbc6d381cd05ce000c1c6866b116a258c2da85d90866136c16d80b30252037c3d4802917f20a3c3c34173802a055c0b98bf90bb2)) (q (ReplayFast.packedGroup 6 0xb4c0508483090a3eac0528b91011b0d94168808c819f00140678a4707c22b72067c00501462ce45c8805b0b2a001454d8a81000e008c1b283b7019e02ec3db40cf8b2a07344438075014a0fb455940c988f21262051c007004611e403b405b800a0104051805b0489031668987d10b7e2b9a02dc05b07ee028c01f80070eba0d1c37a40a38146003c82480070146003c02d80050f6e013e2b5804f20722e42051c00700b600fc1fb80a30eba0d1a051c05b075e412204dc5391311016e02d805e810b0d240028a470db228da02dc05b001e001c4a1834680b7412402d8077800a2e4202dc005000e016c198800f126e41ba02dc05b00bf0014668405b800e008c23c80051d7e00643db856b00be0ac436c8a8b00ea3b9402d87c91de616ec4508f5480eb0b9400183df1bbd017e8608b1880b71f2c7724053800a01060e886d9035d00ae3e48ada804f18640da401f95fe15e456e4015948e163456e4011897a2c62003ce3d000b001407a8015000e0014007802b01e23d7c002800f000e00540158813066200440e6809900be165c1be894f026216c40698f13002e019c28682db1b1a19c402d8424802b001407a8007000a003c4a1834714f20ba40028007001e250c1a380eb00320cc42258a6d02fa39cc74487551d45001e00280f520ee0014003817b068e0014007833110120fdc3e282dd010a43d2003c801000e00141a4834701ea0054521800506920d1c07a801f002b204c16e8005001e43e441e81cd01464452003c801000a0d2403a90770d0e00141a38349002a03d4007876f004e014c64483470692104c18a809b085a41e41778b4b003203b42e3800713362bec56c89a7165201dc10f848f18d2053c3718e8c800f001c4b1804080a71f2483b8005001e005407a8349068e009c83c80530f8d001e3e58b990206001a013c413062a0b840138c89013700641778b4b20f23eec0018907123e258c693804115f62b644d38b2918d20ad43a183b510ca140c248899902c61932020c6c715a23f9456d402785c20b743888041090e1a74656846b1ed20324103908713fe09cc7e48eab09d6009a00ac801000a0cc400a80f5001e03841a48075803e290a00ac015100100a61108e68802b001400a8349148600141a4801e804f1c447558788803f1b1c51b40159002001400c800f01ea380407c8015003e04240138331068e00a483c805385de2d8400280f5082600643b785bb00a62cbc557826915d609740c585fd196e0b9c28c801b12a2063431b809a80a716ec7dc800312c61b1c5708ea71de6000c4b1891f107e062407d402985020b7407c83fb0ad2278488a84f908fe13b43c48bf9028a19ba013c3710132007c002834914862554835401f800a03d4007833110dd005607a800f13fe1d941a38a6c800b006400a802700a601d41e280050655002e3a986b5100e422c261848b1d36100a002c00b0f8a065c40387c102ae00a40028367003d023e08f8b47019a000c45a82c080eb014c1958053078a009c0ab80530016201c00a87c10f8a065c08d8005800a051c1508db480a7002c013801502f61f1402981f302be05bc1c280750ea63a7c36e8df704261d2c1bb87ff034a08740ef8bb1116a38b40eb407585de014e005802700a61d4c74f86dd1bee1d2c0d287ff176242aa029c00b004e201c3e28621002a014c03a8fb12156002c310859101b2158203ad0ab049a002a029c00b004e1f1400a8f090f82179c7f38c5300a61edc6cb8f530cf6006c68040538016188440387c51fce3ec42ca8157000a192c2b04027a0921bd40298015001605ec03a802700161d4c35a81911bce164c0278083207230dc7fb80c91e0901d611f8da9217d014e82486f500a60054005817b1b2201d2029c053060206e2029c015001605ec0298075962a2b146af8f0680a70054005817b00a6009e767802680a7055c11c80530212002c00a817b0f821dbc29582f308d6421c0aa80d30d0a16d403a867b011e1f1478486011fc2136c17d88b511a23eec3638f9715722a2c42d89e70432228c14282cc811f1f9c61740759eaa3c1c563405382ae1edc17a8b60802b014c00a800b1012179c0ab8075011e06740fa851f052606ec3a98e9f005e1ad4109910b08e61c9c87b80cf03be096c2be90a8811f01d40298015001620240ab80c51d3e00bc6b6810f17f21c9c0e590f7019e0dac04788f9002e143430685e51cc1033e3a986b5000a0142062c047018a01d40298015001605ec3e085e70f8a39ac07180cf0252050a071c2dd21f20d9415b81fa818b011c03a81570c76014c00a8413001605ec3e085e7018a3ba408087c518a604a45578afb152e2b6452180030a3e039443688b5120e155423a84e301c60452094cc530252147c85b41299dd225ec45a89070d8e2b44545831d146d040659486c715b5031616e8809000a040203ad04900a7031403a805305dd01d60058157021e01d2029c053008d033e5768a450b0e04a2029c00b018a188460c80cf00a600543f3817b185e1f143e085e702ae0b743b98049137608dc12981eb025204dc0a1c615155d04de33d8fbb170a229c44186c7112904a65588aed105e2722062d0bf00a7014c06241238dbe0612029c1570016202431080530b2230642b080cf01b21d6461285e517f210ba067c7ff096503160058809018a) (q (ReplayFast.packedGroup 6 0x1c83b805b008e014c4038055003e18847d880270f6d016e37a8055800241dc823804680a73a540004027800215ac4dd856106da2fe4325401b80020d5c464832101aa080c13f8dfb0a9211a47b440119cba0002003c2ef1c7a32243b78007004241dc00c8011133a009c5578ac5152e0e1c176805315d616fc6f9801b1e5e254445e810b0dde2582029c00115b21edc2c68a430d5e054a013c0210022267400390770032009c0298fbb070e015402d8951119e37cc65e889313122a345768ed31ca61714176896304c61e9202ac00100a60e1c3b780190dc230143648a4f14ae0bb46f9813512a1014e0008aa115122aec17685190d921e945298c05158d009e00080210022267483b80271f76014c3db805b0ad6254465e88930dfe16d424390ad0e0d014e0008c05008d009e01090b4802341dc0008e95008d001e6448011000e07a2008c00706560084013899d00a6001c00c854d00aa1b1c02d88cf0f6e00444b18f6f1b2e3f2c5458ab9159e3cbc176852c802322cc50b8e8f0e92336c008405b972e2db44598a171d1e1ab47b582c1153101562a58000804f001c1958053000e009c8554053800e014c85e4007800241dc02a85d31e52001c1e24055800241dc0298b2f163a162c3648a4b0d5e29a2029c02100aa014c4ce8001004201543638ab915462b542a583871f96058202ac019155e2b147908b15070e0cbc31f8c5480a7000483b8e951b21013e000806300c2072c1d882ae807b000440983531086275c5fc868b08d61784831854909ae01f425386a3222a0c24220843f038a02f201cc02b0002174c0e583b101ae05fc2a483c702b500ae0008bf90ae9008e00083531fb605a45fc868b0d36119c20a40219c7a007e000907701ce011a003c5910c32001c2e980210a8a15841b98488802b00041b0859316b100461cc81f8800f16442e98545000e1502007c001040a07f46da8126800f18641ec82d302a216cc3e38c15095201ca002c00101aa14142ef85db108d000e178800180be0014020800f01ea000c195800300a6003c07a8007000a004400086d915c22b3c7818a37009e3c1a000c01100060054029800f01ea055c3438019000e1a9436c8acf1516261417283d50001004601e800380061f1400f80111d75000e001800f01ea055c0038015000a1edc5c88ee91696023c22782131e161aec80987031b69007e001800f01ea007a008c003001e03d40ab801500a6006401c86d91516261417283d50a6207ac3db869d0dfe0272001c0030f8a00440118eba8023000c01180050f8a2ce2001c023000e003c00a80530032001475f801117221b6481c8a8b15461b5c00183cb06d2012445a866105c5004600780f5000e001401580108047003c07a8157000e0054029868700321a9400280230f962e4411c80390db22a2c4c282e507aa20d4143853103aa22ac15288cf00a900e63f3801500a60e5c00780f502ae1a1c00c80070d4a00144d08e5b15360a1c1728039106a22ac64581db04761be418d87b7119e043409e4023802a003c07a87b70ad6008c36c8a8b00ea2a8a011c005153601d455940158046005400781388047003c07a8157000e00540028b91089e2fa45ae84f91c2e1edc824900700463ba201ec053000a02ec7834015801e03d40ab8007000a005402d8b910db200f41bb8ae080b7005400780f5000e001459c83770056078c1a54015801e03d40ab8007000a00545c886d917d22d7401e8737079230b45bd82911545005600780f5000e00145c8839f002a2f92029c005001e42c2000c0010072348c4558c8b016e015437c87b7027a233a01fc4811ed1008e6da8f0a801f001c007803f02ca008c1958023001e016c4058005063e42aa011c0051722003c02d800700460014029880b207223e41e28187099e3fca029c80b0c42164488485611aae005c23d8fb28057001456e87b70af216345c88aff07d2291a007c05300de003c0158071000a095c54040719286001a015c06f001e00ac002805b000e0d1c04281cd011a41ba037c07700de00ac1e2406f800a33440028ebf000e00ac011805b039a023400f809901420cac003802300b60d940e68019000a165c440807100de16d46da8ff31f6a1bfc1e48c130db2407a037c0710b2e01ba038c0711e1636d438e8ff28143006436c8a8b15a2030c5514099800e008c02d832b0ba6113c785408d800a17241148be90fe22d7475e8d6b202611340bb8017050608b42ff401f800a007c3db406f9e1615040a0822303fe09ac23582108057001402d800700560cc4007806f068e03ac06484a480df001c02d8479015208a404c859122120f6488a8017128a2fdc16884831cca158473385ff0cbe10fa015c02b00de00ac06780a31d7600145c880070046016c002879300921b6451b8f03159e16448848e5f00ea189c551888101b61f2456d901f0e0202342da8db5192a3fcc2fb829904463b12046c05b000e164488480db1bea09b415f80168057033c65f80a1019e028c75d8005000e016c01180a51722165400c887901a60364115842d0db200ac4a88b9701c238c404687371f562ed451140e18b2a0edc0a6402b8b7e331c01540d9835a097c39b85f71151034e54582f91519029602d8595000e008c0029109110e02945c882cf06ca089c83240a180b616540038023000a) (ReplayFast.packedGroup 6 0x2ee4039403d8002045c757806d0afe1b4201dc0010152001c198803b1026210c03a803d017a01bc027806717f220843c28f3d0eaa023c789403d815200ec4a1803d037d00ee05480070662030c05e8057053e0004011806f00762fe43928271076220747ba8e4f0f0202b41fa8d2f204a16ca061c001000e0cc44eb80bd017f012c34540bd8152250c0df401186620042054c0a9008d02ee7388571217602de1a68a56816b07cc1a681848157294c52e888d14ad02a60038331002241da052c0011d2a41da044c0890001028e00082a71f023df476182c70d1d021609780f709660b54223844507060a9c1e4828b0f45017e546833f147101660008595039a43e43b0805903521044153850f1a221e8a02cc0010b5e1d82028ca5d067a2a4a020ca93067e28fa006c0e720ed001e00681af00be00040068051033a06bc02085e70a3e001c02c80190ea63a7c35a821308e602140fa809d043a22e447b857b0dbe077c8238184813b0004038805b22163f4c1018bf90e4a19f2042c001035e3a540914051801a06bc028805f8db20742028c007001a010402c81af024600043a98de70d6a2f3410490a520722fe402884631d690106006805f008101b6000835504523abc1cf8eb90092091c07f405f800e016402b829f001a01640d781b302260004003800d00ae06bc037804b00ce035c2ef854908d2017c61b82770dbe1c7c0c24059813e0036006800700b201b40008059001a027400340598002001c042800d0ea63a7c35a8059217e3f4c02882090f6e15ac4dd8e6b0306117c6fb40598002001c00680850ea61ad403780590096019c06b80a3100e36d405a85450a9222dc234862509163a547d840a3800202142f3800d000e1edc0e782a3169502160068007010a01b4006800700ae0a7c051406180c21f42051c085000e42fc3db824b1cd502860fb90d50d550216042800d000e2e440ac8000810b0214006800700ae0a7a042c001001a001c042809d8f6e2e4435781ce810b0004006806f0096019c06b85df0bb9017e0a280b121a216cc5b184bf034e409a02cc05f00b20034003806d80021edc5c8856b137639ac146820900a1017e0008059001a001c5fa8b9080b30004003800d00b23f4c02d805700da0a7c000806f08663f4c042805f065501b685f8059800e0034025806f00ce01c44a780590f6d016e000807110123a7c02d806c80bf01c430c88e7013a017c2d9814517f1021604280a08107000401d869b1d323f4c03886dd0752239c05f8d870552052431685b2807700040378353024a000434d8e991fa6008c041803b1c9e02b42d98b630c66023e0d388488077000434d82a71872119c21b875500763c4a041c00106a601d636e8312804700041a98071129e008c11286dd0b31017e34d806f1026126c30e81c500be35d4033407190e20002036c233010614744728c3280b300042b58169039d00e6000804b054e01bc03380d7078e2fd401c85df0a920c342a2846906c205142ce80b10dba15741d4405780de079c02c400da0de06fc006800700ae1edc85f89bb07d239aa02bc001000e003485287530f6e15ac3788de71d361ad47748e1716b500be404802f00d9003683780710086001c00c800d00ae01d446889630f6e06fc10b908f014626ec6cb8e6b16c234d465e8109073e023c31d858512a226745708a8b117a107420f8bdf16f6085467d40758086254c05187d280af01c414f805700ea1eda051c217070e423a03ac00116963ba42e98f2880af06fc000800d00e2010c0038217211e32f43db89510ad62e5c03a8e5f0ba63ca430c854100ae143c23740758ad604744aa858901e60e7c57085f7096d003603a800d02310286000835310863cf430e861b1299027640988e721a2143c264866d038a126a042c0010c32204c1a988430cda071478980850f5e444425484fc810b3654701400d800201d4003835f05ba42fc042800d1b320adc02440858002204c16e800706be021400082a70f6e15ac5b089bb102607342878d7f0ce1026646a86d31eb9023e2b581ef16c102163b08f7d11d601240e28ec3094501d60df808f00020b74003835f010a022c024807520a60c1c3db80b512a9022e000807f06be164c0ca80d501e6022c5b185f2810b0214047c7b700022d2c44b8ee8810b00043db81bf05ba0014024807512aa0c1c2e98d3a80eb0004003807f10ce204c37a4071a0de0214195808500ea1f1c0df80010f821dbc37080071e8a0b2c4ce807112a21edc2b5811f1dd203340ee8e5080e3001c3528b9716da282c0388aa6810b06fc0428007217e41840d84085800e01d40df80010f821d3408886dd131617bc6f381f71fae01f41248243061d01d6837800700ea021473580ab037d02363a682dd19aa13143c48d651b8101c60388a8e810b001c0df807780020b74262808080eb001c03a81bf00021c5c3a68a130dba17bc6f3801701962dda03ac007037e1d3416e86dd19aa131481a4073800237f44f5822f0e96031c766407185da0f7c1598dc5078101be7f5800080c309f42df907e80bf10cc30e845080b700043a9835317e215cc74081a720163ef201dc03b109101565258a3f1462305c51d4007800e38f2013c0011fb6344c5ca86ff0706121c01b401f80020d8406a830f0416275c3cf857508d619fa003c055078a)))) (q (q (ReplayFast.packedGroup 6 0x3024664809b1f26001400388f315ae248c19240078da62a2c7c2803115a100160008de7007e031c06e40038002001c198800d00060f4c741801504123f0c7ee824f02f2064c14b8029000a00047e18fdd02f2391c1208209049e11b4848400588ee0002001c0111722000c003800d0022006c1988005002a2d4400e80bb1ce2009c05a85e70032011c181800b0ea6018435a895708e630243ce80b901d1007607e800080370004003800d00222d4400a801b11920c842078691129e082c13f81931e9206f415d86990f31004600a8011000d00560df8007002a00340ec4015a0de00141a29076801b00040028007001a00544e8801d020a2e4200ec025000a0034003801513a20cc45c8800100f6202414e801d00ba016c11a401d8002275c05f4015801a001c00f801d00461b6400a4023801a007c0028025013a011a00fc00d17220004006800507c6009400f8023008d007e00f8025837e0036038906f00020014017800c800b00140128b90804f02dc55d40258002001400383311cba41ba00eca55067a2a2a00aca9b067a2992002c001000e0cc400e800516a239740038005003a0762009c5f701e50016000801d0152001c19880050026274400a8897039a00940378fdb004e1d54789802d0a1e1c94410869b1e7a119c0d380c7209d00b600081cd2222019c36880d1209d009e40980270a1e1c943c24027800201bc3cf4025802606fa00ac0010026007400389d1129e337401d80a90662001402880150b3205a40df806f1fb62fe4033869b1872119c06380370262209421b40158002001c19881bf00de3f6c01c804b004e0a9c0338951006e071c5cb84870f020f241c740138002001400e80a9000e0cc416e801310260054024884d0f1a1e3c78980a300fe13540e2859b0f450056000881305ba225c87c8761054e143c68d8d7f1e2606a479e4013815201c40038331007a001400e8019013e004c6c98eb10082167400a805f0b8e00942bb87d10dfe0232012c0071b26255c4a88c09172e06043698055067e2a2a00ac00100e201dc3788043002a1cdc25a80170bb6237200bc08100010056000807f04c20202009c01d000a02a4038809f05ba001c19880130b3200540218f93002e1cdc789802507921b941c1882b12a22e5c0358216804b006404c8c12802f02a40388013000e0cc400e80050b3200547c9803d004a005c23884c9005a009405480710026001c198801d000a166400a8f93002e1324238804f0002009405480710026001c198801d000a166400a809f00863e4c00b84d509920b7468d8b4b007a0064063805901be041c3868057018a255c4a8811d042e30245cb8e0b12de2a3a02cc001025610e470940579b1e16ca00bc02505ba02a43c484cb099a011487f8007066200f400e80050026166400a806504f2018c038809f0086006400b802d838200b4027c09f08a611cc02780990aed013e5a5801912ae25446048b97042e0c94034896f0da63e12016c001018e03bc0954017802e18cc11382c91bd20f2474980950e1a16cc3f68c110189009600080a900e20074002809f000e0cc40098599002a010c5a5803d054e013c10d818f108e066c10290530166139409082270d6a1e04208802d08e60f240d481a10b660aac57180251f25013e00082a705ba1e2428880871d8609ec48d81c71eee019a00ac00105ba023438b80d1038e311c09590292191004e000801d000a02a4038809f000e0cc401e82dd00fe01dc00a87890e6e3c4c0278f930002010c00984651e9216d42ed80570aed004e00080d501de325c058838300261f4c02bcc11015d013e00080430382035400c82a7108e1b941e481a102fe16d46098f92802b000406a8015108e14440e38ec3188d005600084cd09963d22002c001003a001c1988019000a274466e894f0076005440981cd0b2a021200ac001003a001c00289d10152013c037801500ae1e7c392829f0105013e00281be8077061419e81f4800b00040548007066201c416e80050076204c024884d051e09643c6878f00661d34789821b041e425201dc007003a001401d80a900e20cc401e82dd0092067c5d2828f009e167c02f86dd002e016473b8c9e80b3167c4aa8d4d0aca0fec2418eb50556068c3f5404f80b2000403b807f05ba0204022804f002e1acc64f8465053e12ac2294059800201dc03f82dd0102013c3598569053e0fea027c001008a379c3c4807d099a37b42a440458eaa142c3c4403b83ea0cfc0ef4005815201c400e8007066201640028f93007600fe07b8191027d00ee0038331007a01c401d809e807b000411183e6807701c416e819f0dba078400c803b0906379c2b487370bee18b425a804515cd00ee00080c7016204cc0d080130dca03141c1895712a223fc45e81f119f61002002c08b0009007600080a9000e0cc401d8db307a6007401e806f1fb6253c01f8c27104e0c8c0e181bd209e2fe403380c708ce1a6a01fc0011fb61d542bf86b5007e0ca201ec007066202a46d981be803b0004054800700760cc401e8db307a600740378e41129e02845fc82710d320344098867f0b310076000803d000e00ec19880a91b6602d4738825507a6013c06a832111922504120827f003a11bc7a4404f81560d3436a8ac2807b000401d80a9000e0cc401e83d313c20b0c2bf8ce501f2) (ReplayFast.packedGroup 4 0x345c84039800a41ba000c6f1000100de43380008013002400040359c9e0002018c36d000100be03f8000805b2f340004029839e0002013c2f70001009675b800080470174000401f9c86000200ec3ab0001006e68280008033246c000401586a60002009c0d700010046186800080170e84000400784120002002c0050f8a000a002c0010006001c006894f000a011c00a800b00222d447e9801306550056000800700060034037800501422fe439280d11c8a3adc1988699217e0bcc82440138002003436e859511ce013401f876b018e1d5c15e816b17f204b2008c00100163fac06a804b1c8607b2005c00106ae1d1c720872500160b7a006d0470001001e00381be80170ffc82d4007813e001c0068f930002099c002908f20ee002c69a81d90b7e1edc00082670ad639ac2c280c11516010c0098c82801b3e4c0058005001a076408e80931a6900360028089169607645f2400b80020d8c6d99076800b000400183a1000a42345c88001000a0d840018e4507420c341ca80c708ce1c9434d4005800a41ba003c7cb000500160df809f0002000c1d083610ec23ce45b0842d000a001c02182ab01660c32003c7c900050016000800307420b741288f3906c21d843e290771e26172401e811d01322d8421680350fa2255c4a8895b11fe)) (q (ReplayFast.packedGroup 3 0x400d8007000a014c014904080030024000908f1a6a32440074009800a001c00089bb000617243db800f000a3ac419f83cc8003001c00280090092423c007834f18921edc08e80011dd1003e00280971481002600380770011001e0108007000a003c1e987b700f200147a98587014d003e0108007000a26ec0529040800f38f483b8003000e011a006c0130055002e001800b000a005400e8035004602445f54007800e00b42fc8bf900260092000c5911cbe00c4000800f044617bc61b816d04a600cc6da877b0efa199a004c003001600140048017004e0b740178045006e036c409827519be0062002c0050072) (q (ReplayFast.packedGroup 1 0x2c09d4003800a000c003800900022e44025801f001a004419880290f8a2f946cf4009837e0006003800500060004014801b00a64102000d06f0006) (ReplayFast.packedGroup 0 0x2800100062744003800900521eda001c009000e000c00280290002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2436973 : (runProg 6 (evenMask 217) (s2436973,get4 s2436973 0) p2436973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h52 h58 h60 h64 h100 h125 h188
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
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
  have good : Claims4 f s2436973 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3257,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z878,(R Z3991 u100 100),Z878,Z878⟩,Z1573,Z2387⟩,⟨⟨(R u71 Z310 71),Z3472,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1063 6),Z4059,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1784,(R u57 Z2505 57)⟩,⟨⟨Z519,Z3713,Z519,Z519⟩,⟨(R Z1294 u58 58),Z4130,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2013,Z2755⟩,⟨⟨Z686,Z3913,Z686,Z686⟩,(R Z1475 u89 89),(R u60 Z2235 60),Z2900⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3319,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z926,Z4007,Z926,Z926⟩,(R Z1612 u64 64),Z2414⟩,⟨⟨(R u1 Z376 1),Z3546,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1105,Z4077,Z1105,Z1105⟩,Z1866,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z564,Z3760,Z564,Z564⟩,⟨Z1348,Z4148,Z1348,Z1348⟩,(R u57 Z2078 57),Z2788⟩,⟨⟨(R u71 Z726 71),Z3931,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1508,Z2276,(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨Z161,Z3375,Z161,Z161⟩,⟨Z972,Z4025,Z972,Z972⟩,Z1636,Z2442⟩,⟨⟨Z442,Z3593,Z442,Z442⟩,⟨(R u71 Z1152 71),Z4094,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1925 6),(R u52 Z2650 52)⟩,⟨⟨Z610,Z3837,Z610,Z610⟩,Z1387,(R (R Z2164 u105 105) u122 122),Z2817⟩,⟨⟨Z771,Z3954,Z771,Z771⟩,Z1530,Z2336,(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3422,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1019,Z4042,Z1019,Z1019⟩,Z1717,Z2473⟩,⟨⟨Z477,Z3641,Z477,Z477⟩,⟨Z1212,(R Z4112 u100 100),Z1212,Z1212⟩,(R u7 Z1974 7),Z2700⟩,⟨⟨(R u6 Z647 6),Z3881,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1413,(R (R Z2217 u105 105) u123 123),Z2845⟩,⟨⟨Z814,Z3972,Z814,Z814⟩,Z1549,Z2366,(R u125 Z3194 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3299,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z886,Z3995,Z886,Z886⟩,Z1582,Z2392⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3491,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1074 6),Z4064,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1795 u100 100),(R u52 Z2542 52)⟩,⟨⟨Z527,Z3719,Z527,Z527⟩,⟨Z1312,Z4134,Z1312,Z1312⟩,Z2034,Z2764⟩,⟨⟨(R u7 Z695 7),Z3917,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1486,(R u60 Z2240 60),(R Z2908 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3325,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z933,Z4013,Z933,Z933⟩,Z1617,Z2419⟩,⟨⟨(R u1 Z386 1),Z3564,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1118 7),Z4081,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1880,(R u52 Z2598 52)⟩,⟨⟨Z575,Z3774,Z575,Z575⟩,⟨(R (R Z1371 u89 89) u123 123),Z4153,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2086,Z2793⟩,⟨⟨(R u71 Z732 71),Z3938,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1512,Z2283,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3382,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z982,Z4030,Z982,Z982⟩,(R u1 Z1647 1),(R Z2458 u64 64)⟩,⟨⟨Z451,Z3606,Z451,Z451⟩,⟨Z1158,Z4098,Z1158,Z1158⟩,(R u70 Z1941 70),(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,(R u60 Z1391 60),(R (R Z2168 u105 105) u122 122),Z2824⟩,⟨⟨Z778,Z3958,Z778,Z778⟩,Z1534,Z2343,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3428,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1032,Z4047,Z1032,Z1032⟩,Z1727,Z2483⟩,⟨⟨Z495,Z3654,Z495,Z495⟩,⟨(R u57 Z1225 57),Z4116,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1979,Z2706⟩,⟨⟨(R u6 Z653 6),Z3886,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1424 u124 124),(R (R Z2222 u105 105) u123 123),Z2854⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3979,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1555,Z2371,(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3306,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z896,Z3999,Z896,Z896⟩,Z1586,Z2398⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3506,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1089 70),Z4068,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u52 Z1805 52),Z2548⟩,⟨⟨Z540,Z3735,Z540,Z540⟩,⟨(R (R Z1320 u89 89) u122 122),Z4139,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z2059 u100 100),Z2780⟩,⟨⟨(R u7 Z703 7),Z3921,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1491,Z2250,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3337,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,Z4017,Z942,Z942⟩,Z1624,Z2427⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3570,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1127 7),Z4085,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1902 u69 69),Z2607⟩,⟨⟨Z579,Z3806,Z579,Z579⟩,⟨Z1375,Z4158,Z1375,Z1375⟩,Z2130,Z2802⟩,⟨⟨Z751,Z3945,Z751,Z751⟩,Z1519,(R u125 Z2305 125),(R u60 (R u52 Z3060 52) 60)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3388,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z999 u116 116),Z4034,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u65 Z1679 65),Z2462⟩,⟨⟨Z459,Z3615,Z459,Z459⟩,⟨Z1194,(R Z4103 u100 100),Z1194,Z1194⟩,(R u70 Z1949 70),(R u52 Z2660 52)⟩,⟨⟨(R Z627 u69 69),Z3873,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u60 Z1395 60),Z2191,Z2836⟩,⟨⟨Z787,Z3962,Z787,Z787⟩,Z1538,Z2351,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3439,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1048,(R Z4051 u100 100),Z1048,Z1048⟩,(R Z1745 u100 100),Z2487⟩,⟨⟨Z503,Z3689,Z503,Z503⟩,⟨Z1269,Z4121,Z1269,Z1269⟩,(R u71 Z1994 71),Z2719⟩,⟨⟨(R u70 Z668 70),Z3904,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,(R u60 Z2226 60),(R u52 Z2865 52)⟩,⟨⟨Z854,Z3983,Z854,Z854⟩,Z1564,Z2379,(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3313 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z4003,Z916,Z916⟩,Z1599,Z2409⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3521,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1099 70),Z4072,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u52 Z1818 52),Z2586⟩,⟨⟨Z554,Z3756,Z554,Z554⟩,⟨Z1344,Z4143,Z1344,Z1344⟩,(R u57 Z2070 57),Z2784⟩,⟨⟨(R u71 Z717 71),Z3926,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1497,(R (R Z2270 u100 100) u124 124),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3353,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z951,Z4021,Z951,Z951⟩,Z1629,Z2434⟩,⟨⟨Z433,Z3578,Z433,Z433⟩,⟨(R u71 Z1142 71),(R Z4090 u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1920 6),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z599,Z3824,Z599,Z599⟩,⟨Z1380,Z4164,Z1380,Z1380⟩,(R Z2143 u58 58),Z2808⟩,⟨⟨Z761,Z3949,Z761,Z761⟩,Z1525,Z2331,(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3415,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1003 u116 116),Z4038,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1704,Z2468⟩,⟨⟨Z468,Z3620,Z468,Z468⟩,⟨Z1202,(R Z4107 u100 100),Z1202,Z1202⟩,Z1958,(R u60 (R u52 Z2664 52) 60)⟩,⟨⟨(R u6 Z638 6),Z3877,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1406,Z2201,Z2840⟩,⟨⟨(R u1 Z802 1),Z3967,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1544,Z2359,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3446,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1055 u69 69),Z4055,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1763,(R u57 Z2497 57)⟩,⟨⟨Z510,Z3703,Z510,Z510⟩,⟨Z1280,Z4125,Z1280,Z1280⟩,(R u71 Z2003 71),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3908,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1452 u61 61),(R u60 Z2231 60),Z2889⟩,⟨⟨Z868,Z3987,Z868,Z868⟩,Z1569,Z2383,(R u125 Z3241 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3262 u123 123),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z880,(R Z3992 u100 100),Z880,Z880⟩,Z1578,Z2388⟩,⟨⟨(R u71 Z311 71),Z3485,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1067 6),Z4061,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1786,(R u57 Z2506 57)⟩,⟨⟨Z521,Z3715,Z521,Z521⟩,⟨(R Z1295 u58 58),Z4131,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2016,Z2758⟩,⟨⟨(R u7 Z688 7),Z3914,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1481,Z2236,Z2901⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3320,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,Z4008,Z928,Z928⟩,(R Z1613 u64 64),Z2415⟩,⟨⟨(R u1 Z377 1),Z3548,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1110,(R Z4078 u100 100),Z1110,Z1110⟩,Z1869,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z565,Z3762,Z565,Z565⟩,⟨Z1354,Z4149,Z1354,Z1354⟩,(R u57 Z2080 57),Z2790⟩,⟨⟨(R u71 Z727 71),Z3932,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1509,Z2277,(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨Z162,Z3376,Z162,Z162⟩,⟨Z978,Z4026,Z978,Z978⟩,Z1637,Z2446⟩,⟨⟨Z443,Z3595,Z443,Z443⟩,⟨(R u71 Z1153 71),Z4095,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1926,(R u52 Z2651 52)⟩,⟨⟨Z612,Z3839,Z612,Z612⟩,(R u60 Z1388 60),(R Z2165 u105 105),Z2820⟩,⟨⟨Z772,(R Z3955 u100 100),Z772,Z772⟩,Z1531,Z2337,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3424,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,Z4043,Z1022,Z1022⟩,Z1718,Z2475⟩,⟨⟨Z481,Z3642,Z481,Z481⟩,⟨Z1213,Z4113,Z1213,Z1213⟩,(R u7 Z1976 7),Z2701⟩,⟨⟨(R u6 Z648 6),Z3882,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1415,(R (R Z2219 u105 105) u123 123),Z2849⟩,⟨⟨(R u65 Z821 65),Z3975,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1550,Z2367,Z3198⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3300,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z889,Z3996,Z889,Z889⟩,Z1583,Z2394⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3495,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1076 6),(R Z4065 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1796 u100 100),(R u52 Z2544 52)⟩,⟨⟨Z528,Z3722,Z528,Z528⟩,⟨(R (R Z1317 u89 89) u122 122),Z4135,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2040,Z2768⟩,⟨⟨(R u7 Z697 7),Z3918,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1487,(R u60 Z2242 60),Z2909⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3328,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z935,Z4014,Z935,Z935⟩,Z1619,Z2420⟩,⟨⟨(R u65 Z396 65),Z3566,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1120 7),Z4082,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1883,(R u52 Z2600 52)⟩,⟨⟨Z576,Z3778,Z576,Z576⟩,⟨(R (R Z1372 u89 89) u123 123),Z4154,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2117,Z2794⟩,⟨⟨Z735,Z3939,Z735,Z735⟩,Z1513,(R Z2297 u61 61),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3384,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z985,Z4031,Z985,Z985⟩,(R u1 Z1656 1),(R Z2459 u64 64)⟩,⟨⟨Z453,Z3611,Z453,Z453⟩,⟨Z1163,Z4100,Z1163,Z1163⟩,(R u70 Z1944 70),(R u52 Z2657 52)⟩,⟨⟨Z619,Z3861,Z619,Z619⟩,Z1392,(R Z2169 u122 122),Z2829⟩,⟨⟨Z781,Z3959,Z781,Z781⟩,Z1535,Z2345,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3432,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1035,Z4048,Z1035,Z1035⟩,Z1736,Z2484⟩,⟨⟨Z496,Z3670,Z496,Z496⟩,⟨(R u57 Z1226 57),Z4117,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1988 71),Z2707⟩,⟨⟨(R u70 Z661 70),Z3895,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1425 u124 124),Z2223,Z2856⟩,⟨⟨Z845,Z3980,Z845,Z845⟩,Z1561,Z2372,(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3310,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z4000,Z898,Z898⟩,Z1587,Z2399⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3512,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1093 70),Z4069,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u52 Z1809 52),(R u52 Z2554 52)⟩,⟨⟨Z551,Z3737,Z551,Z551⟩,⟨(R Z1321 u122 122),Z4140,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z2060 u100 100),Z2781⟩,⟨⟨(R u7 Z704 7),Z3922,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1492,Z2253,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3339,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z945,Z4018,Z945,Z945⟩,Z1625,Z2430⟩,⟨⟨Z421,Z3572,Z421,Z421⟩,⟨(R u7 Z1129 7),Z4086,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1914 6),Z2639⟩,⟨⟨Z580,Z3816,Z580,Z580⟩,⟨Z1376,Z4160,Z1376,Z1376⟩,(R Z2138 u58 58),Z2803⟩,⟨⟨Z755,Z3946,Z755,Z755⟩,Z1520,(R Z2324 u105 105),(R u60 (R u52 Z3061 52) 60)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3390,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1000 u116 116),Z4035,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R (R Z1687 u105 105) u113 113),Z2463⟩,⟨⟨Z460,Z3616,Z460,Z460⟩,⟨Z1196,(R Z4104 u100 100),Z1196,Z1196⟩,(R u70 Z1950 70),(R u60 (R u52 Z2661 52) 60)⟩,⟨⟨(R Z630 u69 69),Z3874,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1402,Z2193,Z2837⟩,⟨⟨Z789,Z3963,Z789,Z789⟩,Z1539,Z2356,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3441,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1051 u69 69),Z4052,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1746,(R u57 Z2490 57)⟩,⟨⟨Z504,Z3690,Z504,Z504⟩,⟨Z1270,Z4122,Z1270,Z1270⟩,(R u71 Z1997 71),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3905,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1439,Z2227,(R u52 Z2878 52)⟩,⟨⟨Z856,Z3984,Z856,Z856⟩,Z1565,Z2380,(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3316 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,Z4004,Z921,Z921⟩,Z1601,Z2410⟩,⟨⟨Z368,Z3522,Z368,Z368⟩,⟨(R u70 Z1100 70),Z4073,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u52 Z1819 52),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z556,Z3757,Z556,Z556⟩,⟨Z1345,Z4145,Z1345,Z1345⟩,(R u57 Z2072 57),Z2785⟩,⟨⟨(R u71 Z720 71),Z3927,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1499,(R (R Z2273 u100 100) u124 124),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3357,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,Z4022,Z952,Z952⟩,Z1631,Z2435⟩,⟨⟨Z434,Z3579,Z434,Z434⟩,⟨(R u71 Z1144 71),Z4091,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1921 6),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3830,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u60 Z1382 60),Z4167,(R u60 Z1382 60),(R u60 Z1382 60)⟩,Z2154,Z2811⟩,⟨⟨Z763,Z3950,Z763,Z763⟩,Z1526,Z2332,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3417,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1004,Z4039,Z1004,Z1004⟩,Z1707,Z2469⟩,⟨⟨Z469,Z3632,Z469,Z469⟩,⟨Z1204,(R Z4108 u100 100),Z1204,Z1204⟩,(R u7 Z1965 7),(R u60 (R u52 Z2665 52) 60)⟩,⟨⟨(R u6 Z641 6),Z3878,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1407,Z2203,Z2841⟩,⟨⟨(R u1 Z806 1),Z3968,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1545,Z2360,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3469,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1056 u69 69),Z4056,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1769,(R u57 Z2499 57)⟩,⟨⟨Z512,Z3707,Z512,Z512⟩,⟨(R Z1291 u58 58),Z4126,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2004 71),(R u125 Z2728 125)⟩,⟨⟨(R u70 Z677 70),Z3909,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1453 u61 61),Z2232,Z2894⟩,⟨⟨Z872,Z3988,Z872,Z872⟩,Z1570,Z2384,(R u125 Z3251 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3292,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z3993,Z882,Z882⟩,Z1579,Z2389⟩,⟨⟨(R u71 Z312 71),Z3488,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1069 6),Z4062,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1789,Z2511⟩,⟨⟨Z522,Z3716,Z522,Z522⟩,⟨Z1306,Z4132,Z1306,Z1306⟩,Z2022,Z2761⟩,⟨⟨(R u7 Z691 7),(R Z3915 u100 100),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1482,(R u60 Z2237 60),(R Z2906 u116 116)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3321,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z929,Z4011,Z929,Z929⟩,Z1615,Z2416⟩,⟨⟨(R u1 Z379 1),Z3550,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1113 7),Z4079,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1874 u5 5),Z2594⟩,⟨⟨Z566,Z3763,Z566,Z566⟩,⟨Z1365,Z4151,Z1365,Z1365⟩,(R u57 Z2081 57),Z2791⟩,⟨⟨(R u71 Z729 71),Z3935,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1510,Z2280,(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z163,Z3378,Z163,Z163⟩,⟨Z979,Z4027,Z979,Z979⟩,Z1638,Z2448⟩,⟨⟨Z448,Z3596,Z448,Z448⟩,⟨(R u71 Z1155 71),Z4096,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1935 70),(R u60 (R u52 Z2652 52) 60)⟩,⟨⟨Z613,Z3840,Z613,Z613⟩,Z1389,(R (R Z2166 u105 105) u122 122),Z2821⟩,⟨⟨Z775,(R Z3956 u100 100),Z775,Z775⟩,Z1532,Z2339,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3425,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z4044,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1724,Z2476⟩,⟨⟨Z484,Z3644,Z484,Z484⟩,⟨(R u57 Z1220 57),Z4114,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1977 7),Z2703⟩,⟨⟨(R u6 Z650 6),Z3883,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1418,(R (R Z2220 u105 105) u123 123),Z2850⟩,⟨⟨(R u65 Z824 65),Z3977,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1552,Z2368,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3304,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,Z3997,Z892,Z892⟩,Z1584,Z2395⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3498,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1077 6),Z4066,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1800,(R u52 Z2545 52)⟩,⟨⟨Z531,Z3725,Z531,Z531⟩,⟨(R (R Z1318 u89 89) u122 122),Z4136,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2045,Z2771⟩,⟨⟨(R u7 Z700 7),Z3919,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1488,(R u60 Z2243 60),(R Z2910 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3333,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z4015,Z937,Z937⟩,Z1620,Z2421⟩,⟨⟨(R u65 Z399 65),Z3568,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1124 7),Z4083,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1900 u69 69),(R u52 Z2601 52)⟩,⟨⟨Z577,Z3801,Z577,Z577⟩,⟨(R Z1373 u123 123),Z4156,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2118,Z2796⟩,⟨⟨Z739,Z3942,Z739,Z739⟩,Z1514,(R Z2299 u61 61),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3385,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z991,Z4032,Z991,Z991⟩,(R u65 Z1670 65),(R Z2460 u64 64)⟩,⟨⟨Z454,Z3613,Z454,Z454⟩,⟨Z1186,Z4101,Z1186,Z1186⟩,(R u70 Z1946 70),(R u60 (R u52 Z2658 52) 60)⟩,⟨⟨Z622,Z3866,Z622,Z622⟩,(R u60 Z1393 60),Z2170,Z2833⟩,⟨⟨Z784,Z3960,Z784,Z784⟩,Z1536,Z2346,(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3433,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,Z4049,Z1041,Z1041⟩,(R Z1741 u100 100),Z2485⟩,⟨⟨Z500,Z3675,Z500,Z500⟩,⟨(R u57 Z1229 57),Z4118,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z1991 71),Z2712⟩,⟨⟨(R u70 Z664 70),Z3899,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1426 u124 124),Z2224,Z2858⟩,⟨⟨Z847,Z3981,Z847,Z847⟩,Z1562,Z2374,(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3311 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z4001,Z907,Z907⟩,Z1588,Z2401⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3517,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),Z4070,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u52 Z1811 52),(R u52 Z2557 52)⟩,⟨⟨Z552,Z3739,Z552,Z552⟩,⟨Z1322,Z4141,Z1322,Z1322⟩,(R Z2063 u100 100),Z2782⟩,⟨⟨(R u7 Z706 7),Z3923,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1493,Z2256,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3341,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z947,Z4019,Z947,Z947⟩,Z1627,Z2432⟩,⟨⟨Z424,Z3574,Z424,Z424⟩,⟨(R u7 Z1130 7),Z4088,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1915 6),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z590,Z3817,Z590,Z590⟩,⟨Z1378,Z4161,Z1378,Z1378⟩,(R Z2140 u58 58),Z2804⟩,⟨⟨Z758,Z3947,Z758,Z758⟩,Z1522,Z2329,(R u60 (R u52 Z3072 52) 60)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3412,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1001 u116 116),(R Z4036 u100 100),(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1693,Z2464⟩,⟨⟨Z463,Z3618,Z463,Z463⟩,⟨Z1198,(R Z4105 u100 100),Z1198,Z1198⟩,(R u70 Z1951 70),(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨Z633,Z3875,Z633,Z633⟩,Z1403,Z2194,Z2838⟩,⟨⟨(R u1 Z795 1),Z3965,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1541,Z2357,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3443,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1053 u69 69),Z4053,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1748,(R u57 Z2493 57)⟩,⟨⟨Z506,Z3696,Z506,Z506⟩,⟨Z1272,Z4123,Z1272,Z1272⟩,(R u71 Z2000 71),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3906,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1450 u61 61),Z2228,Z2887⟩,⟨⟨Z860,Z3985,Z860,Z860⟩,Z1566,Z2381,(R u125 Z3239 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3317,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z923,Z4005,Z923,Z923⟩,(R Z1609 u64 64),Z2412⟩,⟨⟨(R u1 Z370 1),Z3524,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1102 70),Z4075,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1821,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z560,Z3758,Z560,Z560⟩,⟨Z1346,Z4146,Z1346,Z1346⟩,(R u57 Z2074 57),Z2786⟩,⟨⟨(R u71 Z721 71),Z3928,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1500,(R (R Z2274 u100 100) u124 124),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3372,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z964 52),Z4023,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1634,Z2436⟩,⟨⟨Z437,Z3589,Z437,Z437⟩,⟨(R u71 Z1146 71),Z4092,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1923 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3833,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u60 Z1384 60),Z2158,Z2814⟩,⟨⟨Z766,Z3951,Z766,Z766⟩,Z1528,Z2334,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3418,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1013,Z4040,Z1013,Z1013⟩,Z1710,Z2470⟩,⟨⟨Z472,Z3633,Z472,Z472⟩,⟨Z1207,(R Z4109 u100 100),Z1207,Z1207⟩,(R u7 Z1967 7),(R u52 Z2666 52)⟩,⟨⟨(R u6 Z642 6),Z3879,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1409,Z2205,Z2843⟩,⟨⟨(R u1 Z808 1),Z3969,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1546,Z2361,(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3470,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,Z4057,Z1057,Z1057⟩,Z1770,(R u57 Z2502 57)⟩,⟨⟨Z513,Z3708,Z513,Z513⟩,⟨(R Z1292 u58 58),Z4127,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2005,(R Z2749 u113 113)⟩,⟨⟨(R u70 Z679 70),Z3910,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1454 u61 61),(R u60 Z2233 60),Z2895⟩,⟨⟨Z873,Z3989,Z873,Z873⟩,Z1571,Z2385,(R u125 Z3252 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3298,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z884,Z3994,Z884,Z884⟩,Z1581,Z2390⟩,⟨⟨(R u71 Z313 71),Z3489,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1073 6),Z4063,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1794 u100 100),Z2541⟩,⟨⟨Z526,Z3718,Z526,Z526⟩,⟨Z1307,Z4133,Z1307,Z1307⟩,Z2028,Z2762⟩,⟨⟨(R u7 Z694 7),(R Z3916 u100 100),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1485,(R u60 Z2239 60),(R Z2907 u116 116)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3323,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z4012,Z931,Z931⟩,Z1616,Z2418⟩,⟨⟨(R u1 Z383 1),Z3563,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1116 7),Z4080,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1879,(R u52 Z2597 52)⟩,⟨⟨Z574,Z3773,Z574,Z574⟩,⟨(R (R Z1370 u89 89) u123 123),Z4152,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u57 Z2083 57),Z2792⟩,⟨⟨(R u71 Z730 71),Z3937,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1511,Z2281,(R u57 Z3011 57)⟩⟩,⟨⟨⟨Z164,Z3380,Z164,Z164⟩,⟨Z980,Z4028,Z980,Z980⟩,Z1639,(R Z2456 u64 64)⟩,⟨⟨Z450,Z3602,Z450,Z450⟩,⟨(R u71 Z1156 71),Z4097,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1938 70),(R u60 (R u52 Z2655 52) 60)⟩,⟨⟨Z616,Z3841,Z616,Z616⟩,(R u60 Z1390 60),(R (R Z2167 u105 105) u122 122),Z2823⟩,⟨⟨Z777,Z3957,Z777,Z777⟩,Z1533,Z2341,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3427,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),Z4046,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1725,Z2482⟩,⟨⟨Z490,Z3652,Z490,Z490⟩,⟨(R u57 Z1223 57),Z4115,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1978 7),Z2704⟩,⟨⟨(R u6 Z651 6),Z3885,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1423 u124 124),(R Z2221 u123 123),Z2853⟩,⟨⟨(R u65 Z830 65),Z3978,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1553,Z2369,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3305,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,Z3998,Z894,Z894⟩,Z1585,Z2396⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3501,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1086 70),Z4067,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u52 Z1802 52),Z2547⟩,⟨⟨Z533,Z3733,Z533,Z533⟩,⟨(R (R Z1319 u89 89) u122 122),Z4138,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2051,Z2776⟩,⟨⟨(R u7 Z701 7),Z3920,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1490,Z2245,(R Z2911 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3335,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z939,Z4016,Z939,Z939⟩,Z1621,Z2425⟩,⟨⟨(R u65 Z405 65),Z3569,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1126 7),Z4084,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1901 u69 69),(R u52 Z2604 52)⟩,⟨⟨Z578,Z3803,Z578,Z578⟩,⟨(R (R Z1374 u89 89) u123 123),Z4157,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2124,Z2797⟩,⟨⟨Z749,Z3943,Z749,Z749⟩,Z1518,(R Z2301 u61 61),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3386,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z998,Z4033,Z998,Z998⟩,(R u65 Z1673 65),(R Z2461 u64 64)⟩,⟨⟨Z457,Z3614,Z457,Z457⟩,⟨Z1191,(R Z4102 u100 100),Z1191,Z1191⟩,(R u70 Z1947 70),(R u52 Z2659 52)⟩,⟨⟨Z625,Z3868,Z625,Z625⟩,(R u60 Z1394 60),Z2177,Z2835⟩,⟨⟨Z786,Z3961,Z786,Z786⟩,Z1537,Z2348,Z3158⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3434,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1043,Z4050,Z1043,Z1043⟩,(R Z1742 u100 100),Z2486⟩,⟨⟨Z501,Z3686,Z501,Z501⟩,⟨(R u57 Z1235 57),Z4119,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1993 71),Z2713⟩,⟨⟨(R u70 Z667 70),Z3902,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1427 u124 124),Z2225,Z2859⟩,⟨⟨Z850,Z3982,Z850,Z850⟩,Z1563,Z2377,(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3312 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z4002,Z913,Z913⟩,Z1593,Z2404⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3519,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1097 70),Z4071,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u52 Z1815 52),(R Z2566 u58 58)⟩,⟨⟨Z553,Z3746,Z553,Z553⟩,⟨Z1334,Z4142,Z1334,Z1334⟩,(R u57 Z2067 57),Z2783⟩,⟨⟨(R u71 Z714 71),Z3925,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1494,Z2262,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3351,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z950,(R Z4020 u100 100),Z950,Z950⟩,Z1628,Z2433⟩,⟨⟨Z431,Z3575,Z431,Z431⟩,⟨(R u71 Z1139 71),Z4089,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1918 6),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z596,Z3823,Z596,Z596⟩,⟨(R u60 Z1379 60),Z4163,(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R Z2141 u58 58),Z2806⟩,⟨⟨Z760,Z3948,Z760,Z760⟩,Z1523,Z2330,(R (R (R u60 (R Z3075 u58 58) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3413,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1002 u116 116),Z4037,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1695,Z2465⟩,⟨⟨Z466,Z3619,Z466,Z466⟩,⟨Z1200,(R Z4106 u100 100),Z1200,Z1200⟩,Z1952,(R u52 Z2663 52)⟩,⟨⟨(R u6 Z635 6),Z3876,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1404,Z2195,Z2839⟩,⟨⟨(R u1 Z798 1),Z3966,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1543,Z2358,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3445,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1054 u69 69),Z4054,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1754,(R u57 Z2496 57)⟩,⟨⟨Z507,Z3701,Z507,Z507⟩,⟨Z1275,Z4124,Z1275,Z1275⟩,(R u71 Z2002 71),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z674 70),Z3907,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1451 u61 61),(R u60 Z2229 60),Z2888⟩,⟨⟨Z863,Z3986,Z863,Z863⟩,Z1567,Z2382,(R u125 Z3240 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3318,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z4006,Z924,Z924⟩,(R Z1610 u64 64),Z2413⟩,⟨⟨(R u1 Z373 1),Z3545,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1103 70),Z4076,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1860,(R (R Z2590 u113 113) u116 116)⟩,⟨⟨Z562,Z3759,Z562,Z562⟩,⟨Z1347,Z4147,Z1347,Z1347⟩,(R u57 Z2076 57),Z2787⟩,⟨⟨(R u71 Z723 71),Z3929,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1502,(R (R Z2275 u100 100) u124 124),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3373,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u52 Z970 52),Z4024,(R u52 Z970 52),(R u52 Z970 52)⟩,Z1635,Z2440⟩,⟨⟨Z440,Z3591,Z440,Z440⟩,⟨(R u71 Z1148 71),Z4093,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1924 6),(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨Z607,Z3835,Z607,Z607⟩,(R u60 Z1385 60),Z2161,Z2815⟩,⟨⟨Z768,Z3953,Z768,Z768⟩,Z1529,Z2335,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3420,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1017,Z4041,Z1017,Z1017⟩,Z1716,Z2471⟩,⟨⟨Z474,Z3635,Z474,Z474⟩,⟨Z1210,(R Z4111 u100 100),Z1210,Z1210⟩,(R u7 Z1968 7),(R u60 (R u52 Z2667 52) 60)⟩,⟨⟨(R u6 Z644 6),Z3880,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1412,Z2214,Z2844⟩,⟨⟨(R u1 Z811 1),Z3971,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1547,Z2362,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3471,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1060 6),Z4058,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1783,(R u57 Z2503 57)⟩,⟨⟨Z516,Z3710,Z516,Z516⟩,⟨(R Z1293 u58 58),Z4128,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2011,Z2753⟩,⟨⟨Z682,Z3911,Z682,Z682⟩,(R u125 Z1469 125),Z2234,Z2899⟩,⟨⟨Z875,Z3990,Z875,Z875⟩,Z1572,Z2386,(R u125 Z3253 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2436973 ok2436973)
