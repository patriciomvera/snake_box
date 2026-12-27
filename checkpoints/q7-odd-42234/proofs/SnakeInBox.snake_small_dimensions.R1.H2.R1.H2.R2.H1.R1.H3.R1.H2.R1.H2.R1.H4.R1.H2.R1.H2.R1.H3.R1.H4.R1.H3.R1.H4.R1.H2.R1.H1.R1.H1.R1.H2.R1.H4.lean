import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2314775 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3260685) (lf 286725) (lf 286725)) (node (lf 11745468587) (lf 16644104312) (lf 11745468587) (lf 11745468587)) (lf 58829979639883) (lf 62129454227497)) (node (node (lf 1695879) (lf 3506487) (lf 1695879) (lf 1695879)) (node (lf 106114751766697) (lf 14227767348) (lf 106114751766697) (lf 106114751766697)) (lf 12396716465226540220432) (lf 68726792429613)) (node (node (lf 10671595675) (lf 3424613) (lf 10671595675) (lf 10671595675)) (node (lf 35738221977645) (lf 138553901154406) (lf 35738221977645) (lf 35738221977645)) (lf 104576584825608357357895706) (lf 9372026984762366017710)) (node (node (lf 2886000675) (lf 1105925) (lf 2886000675) (lf 2886000675)) (lf 5033730115) (lf 6376104017) (lf 141304224653501))) (node (node (node (lf 565253) (lf 3227927) (lf 565253) (lf 565253)) (node (lf 12684992683) (lf 14228267092) (lf 12684992683) (lf 12684992683)) (lf 5436448843) (lf 16175145189)) (node (node (lf 5570207763) (lf 3547567) (lf 5570207763) (lf 5570207763)) (node (lf 34638441930791) (lf 15704342582) (lf 34638441930791) (lf 34638441930791)) (lf 5704933445) (lf 132507057823917)) (node (node (lf 10537361557) (lf 3539307) (lf 10537361557) (lf 10537361557)) (lf 139101174472861) (lf 68725718605909) (lf 13577312604388730732592)) (node (node (lf 1368103) (lf 14228168788) (lf 1368103) (lf 1368103)) (lf 11953868503918561476612) (lf 6913024035) (lf 1720444884026638398))) (node (node (node (lf 11342651529) (lf 3195173) (lf 11342651529) (lf 11342651529)) (node (lf 4228243495) (lf 16912621692) (lf 4228243495) (lf 4228243495)) (lf 14832771277) (lf 109412288176133265261609034)) (node (node (lf 1237015) (lf 3440973) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 119860995244116) (lf 66524816023607) (lf 66524816023607)) (lf 47834326425623) (lf 69826572574823)) (node (node (lf 6375596059) (lf 3391859) (lf 6375596059) (lf 6375596059)) (lf 140200686117039) (lf 1135028616763703500) (lf 9445818463007429755056)) (node (node (lf 1384489) (lf 16912523388) (lf 1384489) (lf 1384489)) (lf 56630687948871) (lf 130307497435301) (lf 141304358969537))) (node (node (node (lf 1679517) (lf 3326251) (lf 1679517) (lf 1679517)) (node (lf 62125695688745) (lf 139648178307096) (lf 62125695688745) (lf 62125695688745)) (lf 7449862223) (lf 1941613)) (node (node (lf 101715094462613) (lf 3211609) (lf 101715094462613) (lf 101715094462613)) (node (lf 136901614182553) (lf 125358956118106) (lf 136901614182553) (lf 136901614182553)) (lf 8120868889) (lf 140203907735787)) (node (node (lf 1318945) (lf 3219847) (lf 1318945) (lf 1318945)) (lf 141300197744829) (lf 69825364451359) (lf 8389615723)) (node (node (lf 101716705222823) (lf 12886007872) (lf 101716705222823) (lf 101716705222823)) (lf 14027382921) (lf 13208364209366475784230) (lf 3260675)))) (node (node (node (node (lf 548871) (lf 3211535) (lf 548871) (lf 548871)) (node (lf 1417261) (lf 17046757502) (lf 1417261) (lf 1417261)) (lf 113813212455107) (lf 13282196226605860028456)) (node (node (lf 927837191354318982) (lf 3244349) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7084346957107568115856) (lf 15435874356) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1080978823360118928) (lf 110016824881924623227781164)) (node (node (lf 119857371906203) (lf 3359079) (lf 119857371906203) (lf 119857371906203)) (node (lf 68723839311901) (lf 138554169589866) (lf 68723839311901) (lf 68723839311901)) (lf 122610379350171) (lf 9372022478413690945710)) (node (node (lf 29139809902627) (lf 1187973) (lf 29139809902627) (lf 29139809902627)) (lf 5570617411) (lf 6376005665) (lf 140754468831420))) (node (node (node (lf 1613957) (lf 3244315) (lf 1613957) (lf 1613957)) (node (lf 15906250925) (lf 14630920282) (lf 15906250925) (lf 15906250925)) (lf 5436448837) (lf 15638241449)) (node (node (lf 1220629) (lf 3293509) (lf 1220629) (lf 1220629)) (node (lf 1396149973103861798) (lf 17046683702) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 46734814781461) (lf 139104127590573)) (node (node (lf 12684894365) (lf 3342701) (lf 12684894365) (lf 12684894365)) (lf 35738356211743) (lf 6241820701) (lf 141303419363561)) (node (node (lf 56628003282983) (lf 14630821978) (lf 56628003282983) (lf 56628003282983)) (lf 15369543875) (lf 59930430972003) (lf 141304358756543))) (node (node (node (lf 630801) (lf 3211559) (lf 630801) (lf 630801)) (node (lf 11879702699) (lf 10200973336) (lf 11879702699) (lf 11879702699)) (lf 15906611405) (lf 109412288167125515646877738)) (node (node (lf 30238650327059) (lf 3244369) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953542185) (lf 131955623329876) (lf 35737953542185) (lf 35737953542185)) (lf 14899929238) (lf 69826572574767)) (node (node (lf 86441664369572614550798358) (lf 3539315) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1144019871287591070) (lf 1135028616360984732) (lf 203417839222866)) (node (node (lf 31339370061863) (lf 1187847) (lf 31339370061863) (lf 31339370061863)) (lf 14430036163) (lf 127558718357668) (lf 141304224686273))) (node (node (node (lf 385041) (lf 3244337) (lf 385041) (lf 385041)) (node (lf 62126769446957) (lf 116559507521576) (lf 62126769446957) (lf 62126769446957)) (lf 14966989007) (lf 62129722712109)) (node (node (lf 101715094446217) (lf 3440987) (lf 101715094446217) (lf 101715094446217)) (node (lf 136351858360472) (lf 136354072559706) (lf 136351858360472) (lf 136351858360472)) (lf 52233044189267) (lf 132507192058063)) (node (node (lf 2214830105) (lf 3441021) (lf 2214830105) (lf 2214830105)) (lf 141300197728441) (lf 140202699612375) (lf 8255266907)) (node (node (lf 128105521160357) (lf 14362402902) (lf 128105521160357) (lf 128105521160357)) (lf 15637979273) (lf 130857454854310) (lf 3416479)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326223) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3288703013) (lf 11275477032) (lf 3288703013) (lf 3288703013)) (lf 120410416439491) (lf 128108608659625)) (node (node (lf 401425) (lf 3277119) (lf 401425) (lf 401425)) (node (lf 33538930286629) (lf 16912449588) (lf 33538930286629) (lf 33538930286629)) (lf 5704933395) (lf 132507057873069)) (node (node (lf 2214830101) (lf 3539303) (lf 2214830101) (lf 2214830101)) (node (lf 11658900736126696652828) (lf 139654083887216) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 122060556427418) (lf 62129856716849)) (node (node (lf 55528894308389) (lf 11275378728) (lf 55528894308389) (lf 55528894308389)) (lf 13356277955) (lf 663585) (lf 1153060608667254972))) (node (node (node (lf 319495) (lf 3490079) (lf 319495) (lf 319495)) (node (lf 8707709976289488486564) (lf 15436226662) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315497029) (lf 16712016041)) (node (node (lf 29139004497941) (lf 3227975) (lf 29139004497941) (lf 29139004497941)) (node (lf 1396149973036613654) (lf 125357211287616) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 14765695172) (lf 9298240007368015970476)) (node (node (lf 14832607389) (lf 3309935) (lf 14832607389) (lf 14832607389)) (lf 69823216672815) (lf 68725718556701) (lf 141303419347153)) (node (node (lf 56628540203047) (lf 15436128358) (lf 56628540203047) (lf 56628540203047)) (lf 14295867589) (lf 59930162274341) (lf 140754602934462))) (node (node (node (lf 630829) (lf 3408169) (lf 630829) (lf 630829)) (node (lf 11745452199) (lf 117657945423896) (lf 11745452199) (lf 11745452199)) (lf 5436465223) (lf 130307900137643)) (node (node (lf 118208171548823) (lf 3391829) (lf 118208171548823) (lf 118208171548823)) (node (lf 66524279119913) (lf 119861129461846) (lf 66524279119913) (lf 66524279119913)) (lf 712789) (lf 69826438324303)) (node (node (lf 14966595743) (lf 3424633) (lf 14966595743) (lf 14966595743)) (lf 35738356162593) (lf 8523604059) (lf 141303956185273)) (node (node (lf 89462576903014139050622984) (lf 10201653272) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15503909063) (lf 57731273482279) (lf 1157564759124345024))) (node (node (node (lf 647199) (lf 3424565) (lf 647199) (lf 647199)) (node (lf 91882494649641645491191824) (lf 126455112319016) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 16040714443) (lf 68726792478797)) (node (node (lf 828746454143238280) (lf 3408225) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548443) (lf 128658162139236) (lf 1548443) (lf 1548443)) (lf 51133398278171) (lf 140203773485287)) (node (node (lf 106113677910169) (lf 3359103) (lf 106113677910169) (lf 106113677910169)) (lf 7121298999747529801888) (lf 140202699579599) (lf 68727731888189)) (node (node (lf 8560081976655523119240) (lf 15301927012) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127556637982856) (lf 1908841) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3195157) (lf 1089541) (lf 1089541)) (node (lf 7315234853) (lf 1187894) (lf 7315234853) (lf 7315234853)) (lf 981897982156300482) (lf 16712016103)) (node (node (lf 1450129) (lf 3408193) (lf 1450129) (lf 1450129)) (node (lf 1387141674337476644) (lf 14362001462) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 6107586627) (lf 139104127639757)) (node (node (lf 6241361941) (lf 3359083) (lf 6241361941) (lf 6241361941)) (lf 16980123837) (lf 6241869909) (lf 13577312605488510992464)) (node (node (lf 125905692598437) (lf 1089590) (lf 125905692598437) (lf 125905692598437)) (lf 1613893) (lf 6778806339) (lf 69826438225983))) (node (node (node (lf 1368199) (lf 3391779) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 16107315312) (lf 4228259887) (lf 4228259887)) (lf 13758980293) (lf 61030211084363)) (node (node (lf 117108525703317) (lf 3195211) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772813337) (lf 136352327729216) (lf 31339772813337) (lf 31339772813337)) (lf 120960574849172) (lf 62129856929895)) (node (node (lf 4228128799) (lf 3441009) (lf 4228128799) (lf 4228128799)) (lf 11732696719070564040734) (lf 139103053766861) (lf 9445818464107210014896)) (node (node (lf 127005338443943) (lf 16107217008) (lf 127005338443943) (lf 127005338443943)) (lf 8412670172895966150788) (lf 13134568224772871192612) (lf 141304359002361))) (node (node (node (lf 1679505) (lf 3162411) (lf 1679505) (lf 1679505)) (node (lf 16040452263) (lf 128653061865496) (lf 16040452263) (lf 16040452263)) (lf 6375989323) (lf 1071986469458493610)) (node (node (lf 18143619768341) (lf 3424599) (lf 18143619768341) (lf 18143619768341)) (node (lf 66524279021593) (lf 131955757547606) (lf 66524279021593) (lf 66524279021593)) (lf 712729) (lf 110620845065368920025317422)) (node (node (lf 12819095703) (lf 3539321) (lf 12819095703) (lf 12819095703)) (lf 11806208975238779502624) (lf 8523603999) (lf 16712007864)) (node (node (lf 89464347826477860678565896) (lf 1105972) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 127008023109831) (lf 13208364209916567371846) (lf 3187075))) (node (node (node (lf 1433745) (lf 3359031) (lf 1433745) (lf 1433745)) (node (lf 132503030849709) (lf 138549740404776) (lf 132503030849709) (lf 132503030849709)) (lf 8781650092566125297862) (lf 62129722662957)) (node (node (lf 50029859676187) (lf 3514795) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819194011) (lf 139653278580836) (lf 12819194011) (lf 12819194011)) (lf 67626341195803) (lf 140203773485231)) (node (node (lf 864779649745617040) (lf 3473791) (lf 864779649745617040) (lf 864779649745617040)) (lf 9445602264933327044768) (lf 1144036915530088606) (lf 1711436586065559612)) (node (node (lf 1400875) (lf 15704580202) (lf 1400875) (lf 1400875)) (lf 50033081294923) (lf 66528037642343) (lf 3227913))))) (node (node (node (node (node (lf 548869) (lf 3293453) (lf 548869) (lf 548869)) (node (lf 15772000427) (lf 16912449543) (lf 15772000427) (lf 15772000427)) (lf 58829979607107) (lf 66527500738601)) (node (node (lf 1433759) (lf 3522871) (lf 1433759) (lf 1433759)) (node (lf 132503030833321) (lf 14362001460) (lf 132503030833321) (lf 132503030833321)) (lf 14027448525) (lf 110016382146554406048989228)) (node (node (lf 120407194837147) (lf 3457381) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738221977629) (lf 139653412798566) (lf 35738221977629) (lf 35738221977629)) (lf 104576584816600607743361050) (lf 8855513644349823500462)) (node (node (lf 6644097059) (lf 1089543) (lf 6644097059) (lf 6644097059)) (lf 5570601027) (lf 6376103969) (lf 141304224522429))) (node (node (node (lf 1122437) (lf 3277079) (lf 1122437) (lf 1122437)) (node (lf 15906218155) (lf 14362001425) (lf 15906218155) (lf 15906218155)) (lf 5167996997) (lf 132506789388457)) (node (node (lf 1812127763) (lf 3178821) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930775) (lf 16107044918) (lf 34638441930775) (lf 34638441930775)) (lf 5704933397) (lf 139104396091597)) (node (node (lf 12684861595) (lf 3178861) (lf 12684861595) (lf 12684861595)) (lf 1135012671898615964) (lf 68725718605901) (lf 132507192107241)) (node (node (lf 30239321546787) (lf 14362001413) (lf 30239321546787) (lf 30239321546787)) (lf 11953940561512599404548) (lf 7181459523) (lf 14093884496544365527102))) (node (node (node (lf 6198790635083801870468) (lf 3227941) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7449468967) (lf 17046683665) (lf 7449468967) (lf 7449468967)) (lf 15906513101) (lf 109412288176133265261609002)) (node (node (lf 30238247673875) (lf 3359055) (lf 30238247673875) (lf 30238247673875)) (node (lf 31339772715033) (lf 125358553464916) (lf 31339772715033) (lf 31339772715033)) (lf 12617996332616565440534) (lf 62129856897103)) (node (node (lf 4228112407) (lf 3424627) (lf 4228112407) (lf 4228112407)) (lf 140200686117023) (lf 995415378645057692) (lf 1007715)) (node (node (lf 26940786663461) (lf 17046683653) (lf 26940786663461) (lf 26940786663461)) (lf 12027664488512300269574) (lf 129757943210180) (lf 141304358904001))) (node (node (node (lf 1679533) (lf 3522863) (lf 1679533) (lf 1679533)) (node (lf 62126769446959) (lf 11274715176) (lf 62126769446959) (lf 62126769446959)) (lf 100949364644900102929465414) (lf 62129722712165)) (node (node (lf 88520954929289) (lf 3227993) (lf 88520954929289) (lf 88520954929289)) (node (lf 105565532782744) (lf 126458467762266) (lf 105565532782744) (lf 105565532782744)) (lf 991257) (lf 132507192090831)) (node (node (lf 2214846489) (lf 3375485) (lf 2214846489) (lf 2214846489)) (lf 141300197744825) (lf 69825364418639) (lf 8389615707)) (node (node (lf 97318121824393) (lf 14227767303) (lf 97318121824393) (lf 97318121824393)) (lf 15637995657) (lf 131407277777095) (lf 3293443)))) (node (node (node (node (lf 286739) (lf 3244303) (lf 286739) (lf 286739)) (node (lf 3288703019) (lf 10200743953) (lf 3288703019) (lf 3288703019)) (lf 120410282221763) (lf 132506789404901)) (node (node (lf 1187857) (lf 3277117) (lf 1187857) (lf 1187857)) (node (lf 8855234388183685070992) (lf 15704342580) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5839167571) (lf 132507057873125)) (node (node (lf 1286173) (lf 3408231) (lf 1286173) (lf 1286173)) (node (lf 68723570810925) (lf 139653681234026) (lf 68723570810925) (lf 68723570810925)) (lf 121510733373595) (lf 1974385)) (node (node (lf 55528894275619) (lf 10200743941) (lf 55528894275619) (lf 55528894275619)) (lf 6644359235) (lf 761937) (lf 140754468700348))) (node (node (node (lf 1105927) (lf 3277083) (lf 1105927) (lf 1105927)) (node (lf 12684992677) (lf 15301640209) (lf 12684992677) (lf 12684992677)) (lf 6241787981) (lf 16712081641)) (node (node (lf 29138736029715) (lf 3342661) (lf 29138736029715) (lf 29138736029715)) (node (lf 1396149973103861782) (lf 116561118134336) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 5704818709) (lf 9298240007368016167116)) (node (node (lf 14832378013) (lf 3162479) (lf 14832378013) (lf 14832378013)) (lf 69823350956087) (lf 8389369933) (lf 132507192074417)) (node (node (lf 56628540153895) (lf 15301640197) (lf 56628540153895) (lf 56628540153895)) (lf 117111747289283) (lf 57731139264549) (lf 140203773386943))) (node (node (node (lf 368645) (lf 3227943) (lf 368645) (lf 368645)) (node (lf 11879702695) (lf 10200989720) (lf 11879702695) (lf 11879702695)) (lf 8707854109071898132676) (lf 109412288176132714901618730)) (node (node (lf 47832446984211) (lf 3195219) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737953542169) (lf 136353669906516) (lf 35737953542169) (lf 35737953542169)) (lf 14430027926) (lf 69826438324327)) (node (node (lf 10805829787) (lf 3252619) (lf 10805829787) (lf 10805829787)) (lf 1581121) (lf 1826911) (lf 2039929)) (node (node (lf 57727649128487) (lf 1105937) (lf 57727649128487) (lf 57727649128487)) (lf 15503777987) (lf 129757741613220) (lf 141303956250817))) (node (node (node (lf 647185) (lf 3309873) (lf 647185) (lf 647185)) (node (lf 62126769446953) (lf 117659019165736) (lf 62126769446953) (lf 62126769446953)) (lf 16040730831) (lf 68726792478821)) (node (node (lf 6789122479188201341064) (lf 3490139) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564861) (lf 138553095848026) (lf 1564861) (lf 1564861)) (lf 52233044189259) (lf 132507192058031)) (node (node (lf 4362346525) (lf 3473789) (lf 4362346525) (lf 4362346525)) (lf 141300197728433) (lf 122610245099679) (lf 13946306041455445885018)) (node (node (lf 128105521225897) (lf 14630469639) (lf 128105521225897) (lf 128105521225897)) (lf 127557309087940) (lf 1071984270166769830) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 3391763) (lf 1597573) (lf 1597573)) (node (lf 4094042157) (lf 426001) (lf 4094042157) (lf 4094042157)) (lf 129206509461699) (lf 136905372803303)) (node (node (lf 663569) (lf 3309887) (lf 663569) (lf 663569)) (node (lf 33538930286613) (lf 17046683700) (lf 33538930286613) (lf 33538930286613)) (lf 6107619411) (lf 139104127639781)) (node (node (lf 4093911069) (lf 3178857) (lf 4093911069) (lf 4093911069)) (node (lf 11658900734476825231388) (lf 138555109113976) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 120960977551514) (lf 62129722695761)) (node (node (lf 55528894341157) (lf 425989) (lf 55528894341157) (lf 55528894341157)) (lf 13624713411) (lf 1585318752055590944) (lf 2089087))) (node (node (node (lf 581639) (lf 3522847) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 15704342545) (lf 1433647) (lf 1433647)) (lf 7315628109) (lf 9150666052579048063144)) (node (node (lf 46732801155093) (lf 3293511) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 126456722931776) (lf 1515577) (lf 1515577)) (lf 120960574849172) (lf 9298226494919463764140)) (node (node (lf 8117414157133615939732) (lf 3342703) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216672799) (lf 121510733455565) (lf 141303419347121)) (node (node (lf 88858040197222780681601030) (lf 15704342533) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 15369609413) (lf 13134568226422340206660) (lf 1153061708313116862))) (node (node (node (lf 9887797121271134814212) (lf 3424553) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12819226795) (lf 119856968712216) (lf 12819226795) (lf 12819226795)) (lf 6376005711) (lf 131407411765419)) (node (node (lf 86871620378758) (lf 3424597) (lf 86871620378758) (lf 86871620378758)) (node (lf 66524279119897) (lf 125358687682646) (lf 66524279119897) (lf 66524279119897)) (lf 8120885333) (lf 69826438324271)) (node (node (lf 10671579287) (lf 3449251) (lf 10671579287) (lf 10671579287)) (lf 35738221944865) (lf 6376087583) (lf 17181909224)) (node (node (lf 89464347826477860678582308) (lf 11274616839) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 118211393151171) (lf 61029942616103) (lf 1157564758855909568))) (node (node (node (lf 647215) (lf 3473717) (lf 647215) (lf 647215)) (node (lf 91882494649641645356941328) (lf 128654135607336) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 14966972615) (lf 68726792478765)) (node (node (lf 828750302635278472) (lf 3440993) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12684976283) (lf 131956697071716) (lf 12684976283) (lf 12684976283)) (lf 67626206978123) (lf 131407411994831)) (node (node (lf 106113677893785) (lf 3383707) (lf 106113677893785) (lf 106113677893785)) (lf 9445602264933595545776) (lf 140202699579551) (lf 68726792364093)) (node (node (lf 8560118005452542083208) (lf 15435874311) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127557309087880) (lf 62129454243941) (lf 3383707)))) (node (node (node (node (lf 73733) (lf 3227925) (lf 73733) (lf 73733)) (node (lf 7315365933) (lf 12885426193) (lf 7315365933) (lf 7315365933)) (lf 1053955576194228418) (lf 136904835915945)) (node (node (lf 1712273) (lf 3440961) (lf 1712273) (lf 1712273)) (node (lf 1387141674337476628) (lf 14630469686) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 6107586579) (lf 139104127639725)) (node (node (lf 6241624093) (lf 3391851) (lf 6241624093) (lf 6241624093)) (lf 16980091053) (lf 6241869901) (lf 13577312605488510992432)) (node (node (lf 94569275629700) (lf 12885426181) (lf 94569275629700) (lf 94569275629700)) (lf 55530505150531) (lf 6778806307) (lf 1720444884832075870))) (node (node (node (lf 1630343) (lf 3424547) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 16643981329) (lf 7449485359) (lf 7449485359)) (lf 14832738507) (lf 61030211084331)) (node (node (lf 85772108734596) (lf 3244363) (lf 85772108734596) (lf 85772108734596)) (node (lf 66524279136309) (lf 138551351017536) (lf 66524279136309) (lf 66524279136309)) (lf 120960574849172) (lf 69826572574827)) (node (node (lf 6375612447) (lf 3457393) (lf 6375612447) (lf 6375612447)) (lf 12953575599) (lf 139103053766813) (lf 8892402629997261095088)) (node (node (lf 95668787273862) (lf 16643981317) (lf 95668787273862) (lf 95668787273862)) (lf 1630279) (lf 13134568226422339960868) (lf 141304359002353))) (node (node (node (lf 1286277) (lf 3195179) (lf 1286277) (lf 1286277)) (node (lf 16040583343) (lf 131951596797976) (lf 16040583343) (lf 16040583343)) (lf 7449731147) (lf 1071986469458493610)) (node (node (lf 1677910037) (lf 3473751) (lf 1677910037) (lf 1677910037)) (node (lf 106115288604825) (lf 136353804124246) (lf 106115288604825) (lf 106115288604825)) (lf 8120885273) (lf 110621361578709332567638062)) (node (node (lf 14966579351) (lf 3162491) (lf 14966579351) (lf 14966579351)) (lf 11806208975238511067168) (lf 69825364451415) (lf 140754200363192)) (node (node (lf 97318121824421) (lf 442375) (lf 97318121824421) (lf 97318121824421)) (lf 8486466157489704943750) (lf 13208364209916567371814) (lf 3195139))) (node (node (node (lf 1695889) (lf 3408183) (lf 1695889) (lf 1695889)) (node (lf 106114751783081) (lf 139649252048936) (lf 106114751783081) (lf 106114751783081)) (lf 1712209) (lf 68727060930637)) (node (node (lf 50029725442067) (lf 3539297) (lf 50029725442067) (lf 50029725442067)) (node (lf 1400987) (lf 128658296356966) (lf 1400987) (lf 1400987)) (lf 104576584825608357357961290) (lf 140203773452495)) (node (node (lf 2617548835) (lf 3506559) (lf 2617548835) (lf 2617548835)) (lf 9445602263833815416992) (lf 1144036915530023070) (lf 14020088513050138345532)) (node (node (lf 58827026554915) (lf 16107044871) (lf 58827026554915) (lf 58827026554915)) (lf 50032947060803) (lf 62129454243881) (lf 3178765))))) (node (node (node (node (node (lf 155655) (lf 3326221) (lf 155655) (lf 155655)) (node (lf 15772016811) (lf 16912539772) (lf 15772016811) (lf 15772016811)) (lf 12175256455500821782594) (lf 66528037642281)) (node (node (lf 1695903) (lf 3178813) (lf 1695903) (lf 1695903)) (node (lf 132504104607917) (lf 14630469684) (lf 132504104607917) (lf 132504104607917)) (lf 16174948559) (lf 110016824881924623630434348)) (node (node (lf 14698127515) (lf 3506533) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311925) (lf 131957099724906) (lf 68723839311925) (lf 68723839311925)) (lf 104576584825607806998102042) (lf 9372026984762365821102)) (node (node (lf 10699552938607316860963) (lf 1187845) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 6644342851) (lf 778321) (lf 139104127525053))) (node (node (node (lf 1220741) (lf 3162395) (lf 1220741) (lf 1220741)) (node (lf 11879686309) (lf 14362484822) (lf 11879686309) (lf 11879686309)) (lf 6241755211) (lf 16712016101)) (node (node (lf 5570224147) (lf 3195205) (lf 5570224147) (lf 5570224147)) (node (lf 31339772698647) (lf 16643981366) (lf 31339772698647) (lf 31339772698647)) (lf 51132995625029) (lf 139104396091565)) (node (node (lf 14832345243) (lf 3195245) (lf 14832345243) (lf 14832345243)) (lf 1564735) (lf 68725718605853) (lf 141303419363565)) (node (node (lf 56627600613411) (lf 14362386518) (lf 56627600613411) (lf 56627600613411)) (lf 13758931139) (lf 7181459491) (lf 141304358887647))) (node (node (node (lf 237585) (lf 3309861) (lf 237585) (lf 237585)) (node (lf 7449600047) (lf 17046839422) (lf 7449600047) (lf 7449600047)) (lf 14832738501) (lf 109411845445267746617638954)) (node (node (lf 30238650343447) (lf 3178833) (lf 30238650343447) (lf 30238650343447)) (node (lf 66524279136297) (lf 126458065109076) (lf 66524279136297) (lf 66524279136297)) (lf 122609976533143) (lf 62129856897071)) (node (node (lf 6375596055) (lf 3473779) (lf 6375596055) (lf 6375596055)) (lf 17114325167) (lf 1135028616763703452) (lf 1007699)) (node (node (lf 31338833174565) (lf 17046741118) (lf 31338833174565) (lf 31338833174565)) (lf 12027736546106338197510) (lf 129757943210148) (lf 141304224751857))) (node (node (node (lf 918828892453732484) (lf 3178801) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 35737416605737) (lf 11274731560) (lf 35737416605737) (lf 35737416605737)) (lf 14027448523) (lf 68727060930667)) (node (node (lf 101715094462601) (lf 3359067) (lf 101715094462601) (lf 101715094462601)) (node (lf 136352328261800) (lf 128657491050586) (lf 136352328261800) (lf 136352328261800)) (lf 1549304248285167640) (lf 132507192090799)) (node (node (lf 4362346527) (lf 3391869) (lf 4362346527) (lf 4362346527)) (lf 141300197744817) (lf 69825364418591) (lf 8523833451)) (node (node (lf 128104984289447) (lf 14228185172) (lf 128104984289447) (lf 128104984289447)) (lf 15638077637) (lf 131407143297191) (lf 3326211)))) (node (node (node (node (lf 548883) (lf 3260687) (lf 548883) (lf 548883)) (node (lf 3020251173) (lf 10201735192) (lf 3020251173) (lf 3020251173)) (lf 129206375243971) (lf 136904835916005)) (node (node (lf 139273) (lf 3309885) (lf 139273) (lf 139273)) (node (lf 8855301943827497320592) (lf 16107044916) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6107603027) (lf 139104396091627)) (node (node (lf 1946378261) (lf 3424615) (lf 1946378261) (lf 1946378261)) (node (lf 68723570810909) (lf 136355548954736) (lf 68723570810909) (lf 68723570810909)) (lf 122060556427466) (lf 62129856946257)) (node (node (lf 29140078370853) (lf 10201636888) (lf 29140078370853) (lf 29140078370853)) (lf 5570650179) (lf 761889) (lf 1153060608667254972))) (node (node (node (lf 73735) (lf 3490077) (lf 73735) (lf 73735)) (node (lf 15906218149) (lf 15302008932) (lf 15906218149) (lf 15906218149)) (lf 7315529805) (lf 136905372803241)) (node (node (lf 29139004465171) (lf 3162439) (lf 29139004465171) (lf 29139004465171)) (node (lf 1396146674501730326) (lf 117660629778496) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 12544200348022960848916) (lf 9298240007368016167084)) (node (node (lf 12684861589) (lf 3211631) (lf 12684861589) (lf 12684861589)) (lf 69823350956079) (lf 8389369885) (lf 141303419363537)) (node (node (lf 56628003266595) (lf 15301910628) (lf 56628003266595) (lf 56628003266595)) (lf 125907840311491) (lf 59930162520101) (lf 140754603065566))) (node (node (node (lf 368669) (lf 3309863) (lf 368669) (lf 368669)) (node (lf 12819243183) (lf 105563317338136) (lf 12819243183) (lf 12819243183)) (lf 1695823) (lf 131407546245323)) (node (node (lf 47832447049751) (lf 3277139) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524816023605) (lf 138552693194836) (lf 66524816023605) (lf 66524816023605)) (lf 122060220711062) (lf 61030076833871)) (node (node (lf 10805829783) (lf 3375481) (lf 10805829783) (lf 10805829783)) (lf 35738356260913) (lf 6376087639) (lf 8121032761)) (node (node (lf 31339370061861) (lf 1187975) (lf 31339370061861) (lf 31339370061861)) (lf 14430101703) (lf 1892455) (lf 1157564759124410608))) (node (node (node (lf 647175) (lf 3375413) (lf 647175) (lf 647175)) (node (lf 91880723694654925561987088) (lf 119858042454056) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 13893198023) (lf 59930565189709)) (node (node (lf 720660063086346376) (lf 3318163) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819341483) (lf 139652607492186) (lf 12819341483) (lf 12819341483)) (lf 67626341212251) (lf 140203907735759)) (node (node (lf 4362346521) (lf 3506557) (lf 4362346521) (lf 4362346521)) (lf 141300197695665) (lf 140202699612367) (lf 2072701)) (node (node (lf 6789194545579406164104) (lf 14630838362) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 114362498449544) (lf 127558852591782) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3522835) (lf 1597575) (lf 1597575)) (node (lf 7315267629) (lf 1187892) (lf 7315267629) (lf 7315267629)) (lf 129207314800843) (lf 16175145191)) (node (node (lf 1187977) (lf 3350935) (lf 1187977) (lf 1187977)) (node (lf 33538661720085) (lf 12885426230) (lf 33538661720085) (lf 33538661720085)) (lf 5839151171) (lf 130307900350669)) (node (node (lf 6241394717) (lf 3211625) (lf 6241394717) (lf 6241394717)) (node (lf 12953559213) (lf 139654620758136) (lf 12953559213) (lf 12953559213)) (lf 122060489179290) (lf 62129722499121)) (node (node (lf 88253503491431971867082756) (lf 1089588) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 13624729795) (lf 6913040483) (lf 69827243663455))) (node (node (node (lf 1122439) (lf 3277089) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 15704662122) (lf 3288719403) (lf 3288719403)) (lf 100344827939109294114947140) (lf 1925227)) (node (node (lf 46732801187861) (lf 3342663) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558581) (lf 128655746220096) (lf 35737953558581) (lf 35737953558581)) (lf 14765695124) (lf 9298240007367613317292)) (node (node (lf 1302559) (lf 3375473) (lf 1302559) (lf 1302559)) (lf 11732417495893667069982) (lf 139103053766869) (lf 141303419314353)) (node (node (lf 88859811084653856798556166) (lf 15704563818) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15369674949) (lf 13134568226422340206628) (lf 1153061708313116862))) (node (node (node (lf 1286289) (lf 3457321) (lf 1286289) (lf 1286289)) (node (lf 16040452267) (lf 125354526933016) (lf 16040452267) (lf 16040452267)) (lf 7449747535) (lf 130857723322570)) (node (node (lf 117658348609670) (lf 3490133) (lf 117658348609670) (lf 117658348609670)) (node (lf 35737953443865) (lf 126458199326806) (lf 35737953443865) (lf 35737953443865)) (lf 5839167513) (lf 69826438291535)) (node (node (lf 12819095707) (lf 3473785) (lf 12819095707) (lf 12819095707)) (lf 11806208975238779568176) (lf 8523604055) (lf 140754200363192)) (node (node (lf 89464347826474012186542088) (lf 11275395112) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127007486173379) (lf 61029808365607) (lf 1157563659344281792))) (node (node (node (lf 9961593105864873607174) (lf 3506485) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318524526761) (lf 131952670539816) (lf 97318524526761) (lf 97318524526761)) (lf 16040714439) (lf 68727060930661)) (node (node (lf 828750302635262088) (lf 3473761) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564843) (lf 136354743648356) (lf 1564843) (lf 1564843)) (lf 67626206978075) (lf 131407411994799)) (node (node (lf 725166411895472272) (lf 3408255) (lf 725166411895472272) (lf 725166411895472272)) (lf 9445602264933595545760) (lf 1144036915530088654) (lf 1711436586065690716)) (node (node (lf 8560118009301034123400) (lf 15436144742) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127557309071496) (lf 66527500755045) (lf 3178761)))) (node (node (node (node (lf 172037) (lf 3277077) (lf 172037) (lf 172037)) (node (lf 11879686315) (lf 12886089792) (lf 11879686315) (lf 11879686315)) (lf 1053962173398221003) (lf 15638257833)) (node (node (lf 1543675923) (lf 3473729) (lf 1543675923) (lf 1543675923)) (node (lf 1387139475112755220) (lf 15301640246) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 102157552558725185994768402) (lf 139104396091621)) (node (node (lf 85837127663781805736280084) (lf 3441003) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16980091037) (lf 8389369947) (lf 13577312605488510795824)) (node (node (lf 125355601207428) (lf 12885991488) (lf 125355601207428) (lf 125355601207428)) (lf 55531042021443) (lf 7181492323) (lf 1720444884832075838))) (node (node (node (lf 1122313) (lf 3522851) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 16644186232) (lf 3154468903) (lf 3154468903)) (lf 15906480331) (lf 61030076801099)) (node (node (lf 116558434312324) (lf 3293515) (lf 116558434312324) (lf 116558434312324)) (node (lf 35737953558569) (lf 139650862661696) (lf 35737953558569) (lf 35737953558569)) (lf 1761367) (lf 62129856929871)) (node (node (lf 2080595991) (lf 3482023) (lf 2080595991) (lf 2080595991)) (lf 12953575583) (lf 139103053717709) (lf 9445818464107209818288)) (node (node (lf 126455112851590) (lf 16644087928) (lf 126455112851590) (lf 126455112851590)) (lf 56630151012419) (lf 130307766132933) (lf 141304359002305))) (node (node (node (lf 1679493) (lf 3244331) (lf 1679493) (lf 1679493)) (node (lf 8781505959783715651750) (lf 136349643374616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6375989319) (lf 129758144315562)) (node (node (lf 2214797335) (lf 3490135) (lf 2214797335) (lf 2214797335)) (node (lf 136902151184553) (lf 138552827412566) (lf 136902151184553) (lf 136902151184553)) (lf 991317) (lf 110621361574202983892762670)) (node (node (lf 14966841503) (lf 3187075) (lf 14966841503) (lf 14966841503)) (lf 11806208974138999439392) (lf 52232909938719) (lf 140754200363192)) (node (node (lf 101716168335525) (lf 1105974) (lf 101716168335525) (lf 101716168335525)) (lf 14027382981) (lf 13208337187768711561254) (lf 3219847))) (node (node (node (lf 1302663) (lf 3424567) (lf 1302663) (lf 1302663)) (node (lf 132503030849705) (lf 442420) (lf 132503030849705) (lf 132503030849705)) (lf 7583965263) (lf 68727060930605)) (node (node (lf 50029859659795) (lf 3375461) (lf 50029859659795) (lf 50029859659795)) (node (lf 104466222497946) (lf 131956831289446) (lf 104466222497946) (lf 104466222497946)) (lf 104575551798932480008470554) (lf 140203773452463)) (node (node (lf 2885984291) (lf 3539327) (lf 2885984291) (lf 2885984291)) (lf 1597507) (lf 1144036915261587614) (lf 1711436585126035516)) (node (node (lf 1342097980676988962) (lf 16107233392) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 58829979623499) (lf 66527500754985) (lf 3195149))))) (node (node (node (node (node (lf 286727) (lf 3162383) (lf 286727) (lf 286727)) (node (lf 128654538801323) (lf 17046683655) (lf 128654538801323) (lf 128654538801323)) (lf 12175328513094859710530) (lf 13282196226605860044840)) (node (node (lf 1695919) (lf 3195197) (lf 1695919) (lf 1695919)) (node (lf 132504104607913) (lf 15301640244) (lf 132504104607913) (lf 132504104607913)) (lf 16174948557) (lf 110016824868412175078228012)) (node (node (lf 14698143899) (lf 3539301) (lf 14698143899) (lf 14698143899)) (node (lf 68723839311917) (lf 136355146301546) (lf 68723839311917) (lf 68723839311917)) (lf 122610379350219) (lf 9372026984762097385646)) (node (node (lf 1351717) (lf 1089553) (lf 1351717) (lf 1351717)) (lf 5033746499) (lf 778273) (lf 140754468831452))) (node (node (node (lf 1351813) (lf 3195163) (lf 1351813) (lf 1351813)) (node (lf 12685025453) (lf 14630469649) (lf 12685025453) (lf 12685025453)) (lf 7315497035) (lf 136904835899561)) (node (node (lf 10109185061857406386195) (lf 3227973) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 34638307581975) (lf 16912449590) (lf 34638307581975) (lf 34638307581975)) (lf 51132995624981) (lf 139104127590605)) (node (node (lf 10805813397) (lf 3309933) (lf 10805813397) (lf 10805813397)) (lf 35738356211759) (lf 8389369941) (lf 132507192107185)) (node (node (lf 30239724216359) (lf 14630469637) (lf 30239724216359) (lf 30239724216359)) (lf 14295802051) (lf 1876069) (lf 141304358887615))) (node (node (node (lf 368657) (lf 3162407) (lf 368657) (lf 368657)) (node (lf 91277957943850287122169894) (lf 92369177608216) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15906480325) (lf 109412288176133265261412394)) (node (node (lf 47832447000599) (lf 3211601) (lf 47832447000599) (lf 47832447000599)) (node (lf 66524279136281) (lf 128657088397396) (lf 66524279136281) (lf 66524279136281)) (lf 14899929286) (lf 69826572574799)) (node (node (lf 6375858207) (lf 3506547) (lf 6375858207) (lf 6375858207)) (lf 17114325151) (lf 1135028616763637916) (lf 811091)) (node (node (lf 57727112241189) (lf 139271) (lf 57727112241189) (lf 57727112241189)) (lf 13893165251) (lf 1062977070777794724) (lf 141304224751809))) (node (node (node (lf 253969) (lf 3211569) (lf 253969) (lf 253969)) (node (lf 62125695672361) (lf 105564391079976) (lf 62125695672361) (lf 62125695672361)) (lf 14027448519) (lf 62129722712141)) (node (node (lf 101715631349909) (lf 3391835) (lf 101715631349909) (lf 101715631349909)) (node (lf 136352328261784) (lf 131956025983066) (lf 136352328261784) (lf 136352328261784)) (lf 1794139) (lf 140203907735783)) (node (node (lf 35736342732825) (lf 3416479) (lf 35736342732825) (lf 35736342732825)) (lf 106115557171377) (lf 122610245099727) (lf 8523833435)) (node (node (lf 128105521160359) (lf 14362001415) (lf 128105521160359) (lf 128105521160359)) (lf 14027366537) (lf 130857454854342) (lf 3350935)))) (node (node (node (node (lf 548899) (lf 3293455) (lf 548899) (lf 548899)) (node (lf 4094009387) (lf 11274616849) (lf 4094009387) (lf 4094009387)) (lf 129207314784459) (lf 15638257893)) (node (node (lf 270353) (lf 3211583) (lf 270353) (lf 270353)) (node (lf 8855301943827497287824) (lf 16643981364) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 5704933443) (lf 132507057873101)) (node (node (lf 4093878299) (lf 3457383) (lf 4093878299) (lf 4093878299)) (node (lf 11658630518499183001628) (lf 138554572243056) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 999920078253801626) (lf 62129856946225)) (node (node (lf 55528357437477) (lf 11274616837) (lf 55528357437477) (lf 55528357437477)) (lf 6644392003) (lf 6241787937) (lf 139104060407996))) (node (node (node (lf 188423) (lf 3440927) (lf 188423) (lf 188423)) (node (lf 15906349229) (lf 15435874321) (lf 15906349229) (lf 15906349229)) (lf 6241755205) (lf 16175145129)) (node (node (lf 46732801122323) (lf 3211591) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437260579666835849238) (lf 119859653066816) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 121510330671253) (lf 8855504637150434525356)) (node (node (lf 14832345237) (lf 3285391) (lf 14832345237) (lf 14832345237)) (lf 69823350956063) (lf 68725718556749) (lf 141303419347177)) (node (node (lf 56628540137507) (lf 15435874309) (lf 56628540137507) (lf 56628540137507)) (lf 125908377182403) (lf 59930430971941) (lf 140754603065534))) (node (node (node (lf 630813) (lf 3375401) (lf 630813) (lf 630813)) (node (lf 16040468655) (lf 116558433779736) (lf 16040468655) (lf 16040468655)) (lf 5436465227) (lf 131407546245291)) (node (node (lf 84023517438318590189256710) (lf 3342675) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339638497305) (lf 139652204838996) (lf 31339638497305) (lf 31339638497305)) (lf 122060220711062) (lf 61030076833839)) (node (node (lf 12819112095) (lf 3408249) (lf 12819112095) (lf 12819112095)) (lf 35738356260897) (lf 6376087631) (lf 206716307046456)) (node (node (lf 57727649128485) (lf 10200743943) (lf 57727649128485) (lf 57727649128485)) (lf 15503843527) (lf 61029942616163) (lf 1157564759124410560))) (node (node (node (lf 385055) (lf 3391797) (lf 385055) (lf 385055)) (node (lf 91882494582086001678942224) (lf 125355600674856) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14966972619) (lf 59930565189677)) (node (node (lf 828750302635278484) (lf 3375457) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1548459) (lf 126459138850916) (lf 1548459) (lf 1548459)) (lf 51133398278219) (lf 140203907735727)) (node (node (lf 87045020344130017658339344) (lf 3539325) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 141300197630113) (lf 140202699612319) (lf 68727732019261)) (node (node (lf 8560118009301034123428) (lf 15301640199) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1044949476048404616) (lf 130857387475110) (lf 3514795)))) (node (node (node (node (lf 13020217476) (lf 3178773) (lf 13020217476) (lf 13020217476)) (node (lf 4094009381) (lf 442385) (lf 4094009381) (lf 4094009381)) (lf 129207314768067) (lf 132506789404841)) (node (node (lf 1319057) (lf 3375425) (lf 1319057) (lf 1319057)) (node (lf 11363464596172608667668) (lf 14227767350) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5839151123) (lf 130307900350637)) (node (node (lf 4093878293) (lf 3228009) (lf 4093878293) (lf 4093878293)) (node (lf 12953559197) (lf 139654889193596) (lf 12953559197) (lf 12953559197)) (lf 1810525) (lf 62129454063665)) (node (node (lf 88255274378863047984037892) (lf 442373) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 111063963566275) (lf 7181475939) (lf 69827243532351))) (node (node (node (lf 1237127) (lf 3359011) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 16107044881) (lf 3288719399) (lf 3288719399)) (lf 14027432139) (lf 67627415085163)) (node (node (lf 83418980732527781374738436) (lf 3162443) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772813353) (lf 131954281152576) (lf 31339772813353) (lf 31339772813353)) (lf 14295793812) (lf 1957999)) (node (node (lf 2214846487) (lf 3408241) (lf 2214846487) (lf 2214846487)) (lf 11732696719620923834398) (lf 121510733455517) (lf 9445818464107210014928)) (node (node (lf 88859811120685952352403462) (lf 16107044869) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125908377247941) (lf 13134550210374361710628) (lf 140203706269886))) (node (node (node (lf 1417361) (lf 3522857) (lf 1417361) (lf 1417361)) (node (lf 12819226791) (lf 126454038577176) (lf 12819226791) (lf 12819226791)) (lf 5302214727) (lf 130857723322538)) (node (node (lf 1253401) (lf 3408215) (lf 1253401) (lf 1253401)) (node (lf 66524816023593) (lf 128657222615126) (lf 66524816023593) (lf 66524816023593)) (lf 991319) (lf 69826438291503)) (node (node (lf 14966579355) (lf 3506553) (lf 14966579355) (lf 14966579355)) (lf 11806208975238779568160) (lf 8523604047) (lf 17181909176)) (node (node (lf 89464347826477860678582280) (lf 425991) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 127008023044291) (lf 56631493189671) (lf 3162371))) (node (node (node (lf 1302673) (lf 3522869) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 136350717116456) (lf 106114751783085) (lf 106114751783085)) (lf 16040845519) (lf 62129722662989)) (node (node (lf 1269787) (lf 3490145) (lf 1269787) (lf 1269787)) (node (lf 1564827) (lf 138553766936676) (lf 1564827) (lf 1564827)) (lf 52232909905995) (lf 140203773485263)) (node (node (lf 864779649745649808) (lf 3441023) (lf 864779649745649808) (lf 864779649745649808)) (lf 9445602264933595480224) (lf 1004422578034032798) (lf 1711436586065690684)) (node (node (lf 8560118009301034107016) (lf 15704342535) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1663051) (lf 57731273498665) (lf 3211529)))) (node (node (node (node (lf 303109) (lf 3211543) (lf 303109) (lf 303109)) (node (lf 11611234469) (lf 14227767313) (lf 11611234469) (lf 11611234469)) (lf 1679437) (lf 136905372803301)) (node (node (lf 1812111379) (lf 3522881) (lf 1812111379) (lf 1812111379)) (node (lf 1387141674136010772) (lf 15435874358) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 1744981) (lf 132507057823949)) (node (node (lf 10805813403) (lf 3457387) (lf 10805813403) (lf 10805813403)) (lf 139101174472877) (lf 6241869853) (lf 13577312605488242360368)) (node (node (lf 125355869642884) (lf 14227767301) (lf 125355869642884) (lf 125355869642884)) (lf 55531042086981) (lf 6913024067) (lf 1720444884831944766))) (node (node (node (lf 9739988966106397196292) (lf 3178789) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228243499) (lf 16912449553) (lf 4228243499) (lf 4228243499)) (lf 14027432133) (lf 58830516477995)) (node (node (lf 116558702747780) (lf 3342667) (lf 116558702747780) (lf 116558702747780)) (node (lf 35737953558553) (lf 117661971955796) (lf 35737953558553) (lf 35737953558553)) (lf 52232641470535) (lf 62129856929839)) (node (node (lf 4228112411) (lf 3359091) (lf 4228112411) (lf 4228112411)) (lf 17114341567) (lf 139103053717661) (lf 9445818464106941382832)) (node (node (lf 126455515504774) (lf 16912449541) (lf 126455515504774) (lf 126455515504774)) (lf 56630687883331) (lf 128108474179749) (lf 141304358969585))) (node (node (node (lf 1417373) (lf 3309867) (lf 1417373) (lf 1417373)) (node (lf 1450033) (lf 138548666662936) (lf 1450033) (lf 1450033)) (lf 7449731143) (lf 130857655943338)) (node (node (lf 88520954929301) (lf 3178841) (lf 88520954929301) (lf 88520954929301)) (node (lf 136902151184537) (lf 139652339056726) (lf 136902151184537) (lf 136902151184537)) (lf 696345) (lf 132507192090855)) (node (node (lf 8191210140627843104918) (lf 3195259) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691421881) (lf 69825364451407) (lf 8523849851)) (node (node (lf 128104447402149) (lf 12885426183) (lf 128104447402149) (lf 128104447402149)) (lf 15637995717) (lf 13208364209916567142438) (lf 3227907))) (node (node (node (lf 1433735) (lf 3473719) (lf 1433735) (lf 1433735)) (node (lf 132504104607919) (lf 12885426228) (lf 132504104607919) (lf 132504104607919)) (lf 7583965261) (lf 68726792429645)) (node (node (lf 1270031589472165906) (lf 3391845) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1548349) (lf 136354877866086) (lf 1548349) (lf 1548349)) (lf 104576584825608357357961242) (lf 9372026984762366017742)) (node (node (lf 6644080675) (lf 57349) (lf 6644080675) (lf 6644080675)) (lf 4765294659) (lf 778333) (lf 141304224653533)) (node (node (lf 1342130966160048171) (lf 16643981319) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 50033081278531) (lf 66528037642341) (lf 3244301))))))
set_option maxRecDepth 524288 in
private def p2314775 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcac60e81a1035626bc2f685e90d6e1e842aa83d1134526064dd8bf519162fd44dd8993195626044cd87c10f96270c4db8997056e32544c7498185922602655c2b30eb132a66478774994b0ad44cb4c8f97fa258a5fac9bb17ea323a61cc99318721d5a647c7570032262c4c98c39803e007416f82e1132e266c4c7829d10de1fa44288753003e006c2f88c38991b198438e4bf593762fd46478ca513361f043e589c3136e15543ac85f10c4a18644d58c8d135d32966528996994f259c4284ca5991e264c00f801d053a21b443787f30fd225c442888991942270c15389810eb1323e4c980191316007c00e82df05c21d444cb899b131e0a74436886f0fe61fa44b8885111320a9c4e1832b183a1e740d081ab0d6e17a44d742a7803e006c3df89b704d6074415387b9191e0d52650c555193d2fd64d180c1137613242a58ca113261d642f8801f003a006c4cb8bf5053a266c436886f0f821f2c3f987e9138626dc64a897110a2263c3cf82a703a92fd600f801d053a21b443887f30fd625c44b48bf4994725cc47e4ca18032262c4c980c1003e007416f899713360a7443688710fe61fac4b8896909922fd62a58c9f13861ee42b489bf134e0c145fa4c9f86561e7a64ec95311b130e661c81d49937007c00d85fb04d6076264ac5f10c4e186c64a89ab135e0a9c2ca86c118362fca64ccbcf11f9325e2f886130c3e324e64989ae992b17c4313861b135626bc5f986c112061e743f6897899272fcc4d54c9180ea0cd4448c80d125e2242443c961110d323e18289be98c3114c630481180ea1f9c4084c8d8d822fcc623879a99170acc3ab4c8986321e2a5f6c6d50f3500665f68018990f1a7c03248578fe2215a642c68b0e75214e4a98852988f2ff447e49818c62263a00cc9a30182260400c8c46990731ec3bc4c818aae1e825f9c021003e2fca63fc3b50b8531f63518c5698f72cd44384c798d8231de2ca85d898eb16542ee4c738aaa1e7a638cc5910a131be2b88c6d8df61eb2635c3d10bcd31a63cd8bfd11dd319e12b808898cb184c3a94c6387761762630c4550f35317e442831098bb259c4374c5b97fa1e7262cc96711fd315e352806498ab18ac3a94c538d961782628c9770fd621f41544c4f876212c2626c87912e6225a625c7eb12a120964ae8824989325444a9889a988f132c622c3c9002d310e0ae834898830c941544c3f8f3e11843ce4c3d85fe1e2a61dc32b0551209e4b08826987317c400f801b035607644d7826b0c2626da61bc4170a2530d6363879a986725545c885da98631fb442a4c2f8ace30b620a851498571aa40324c298c360b743aa4c278dce1eba612c53d0f0d308e3bc8c21929e307e4b38964983b007c00e829d05522d4c4364c1b91fe176c60cc7e91215305e2a8879e97e32fc442a4c158ad6133a609c6b70bd1304620b851490ef1fc443b4c0f863e0192606c94f11ab259c437829c8fdf1fbc46a4c0b8fd223fc2db4c098f8e1d5a5f7c7c10f8e2fba468c96711a1301e5c18872980b11242a34c038776133a600c79d17ff25345fec97312e12fee5e7894c97f325444a9893897ef15a42674bf58a3a1de25f9c5950b6d2fc649e895497df270c3af89be9097252c4254bed818e265a5f5c7bd0f0d2fa61e884ca97cf0eec2654be5876a0fd25f1c01f003a0a744c94be18c1a1d4a5efc6930f112f761e885ec9163252c4584bdb8dce1cfa5cbcb9710dd2f66246899e97af18642f64bd5856e06ac14e8bd38bba2f464368bcf92e624225e6c5950b692f2e09885470876112432e4bc98cf619f40294ba388762e8a06cc97112ee1fcc3f5886d112e21f414d835701b20aaa5e3c23503f92f1645b895d11452f0e2e485c5088e1a840324baf88ea2eba5e0c6fd08ea02225dfc5970cc6190a5dec6e901112eee36f865e9773165c3358640976f165c3358b430c822ed64b18bb392e624625d8c471175f096c0444bad8f7e1eb25d5c5970c952ea61788512974f0ad42f9874304d606ac0c885db174b074c4848973109d2e8e21e878697430bc42884b9f84020bf25cec347068a02225cdc7bb0f592e6647f8b9792ce253a5cac0cd01962e3a5c9c87f172324f44874b8f835e06c459dcb3b00212e3614c8b8b830e172a5c4c3470ae61eda5c3c0a905392e164aa85b317071fb44814b81818e0aaa5bfc1ab05512df6224865496f7131c58c4b798c9e1e943c44b778b96170c313819a96b300440c98b5896eb14e40324b73863a2d2a5b8c31b00c92dbe20b801696db14ec2894b6b8cae197c117843d00c92da637c86f701112d9e4048b6580a61f763ee87fc96c71ae42ed4b618fb202bc5afc7d700212d7620b865c96b700445acc0530fae25743fd4b5785522d564a68b5392e621e25a8c5ff0b692d3e3dc87ae969b22dc4ae88c496971a6c34c8064969310545a3c56d0a192d1633a8b43860a1dda5a0c3d1098d2cfe1e38b3d88220e5a59dc0750fb625844044b39901201d259bc775166b1fac4b44b3387261952598c3f307e210fc2444b2f8bf21d3a596c5ff0e9d2cae54485f915192ca61668a94964f2b142fc8ac8964b2c64591c3b509612c8658f8a95059a29f258fc2bb058229fa58ecb1d15ea2bfc2f98b0c963b2c7457785f915e52c762fa85ff15f92c6e26b8ad296332c6426e84d7157d2c6656584d115b5) (q (ReplayFast.packedGroup 6 0x36e46c98a251b861efc6e3c4d7147935163be87610cc235126e1ca190a2e34dc6c98a251b7233b46e48a1d1482026c04c8dd3147a370c39f8dcd129e1fa44b28ce11b8d370e52086e1146a1d846ea8dcd129e1fa44b28dc30ee9375604d8099012a2f9465d4dd39482374c35b86e70dc237045188a351baa284431687529bab06ac3a987610be2187c2ed8a2d121219ac3f989630ee9374e04d80991ba318ac39f4dcf864a1fb26e6c5f10e9e0b146e5c62f1421372619f8a191482026404b837906ee0acc17f8dc712c6135c3f98a3d10f20b7416f87af1422283437380c7146206ac1564dc7813602643bc877d0ec219846e2ca350dc21cf26e1c66b0c4228b26e0c6e70dc228c42ce8a349b7f1fa44b287749a27026404b8d1299db364c69b807b00ee33b26dec90b1b771fa44a087489b73364c03d80770af92cde5968675166d36de1d780169b6b17c45f24d038b2a340a6d9cbcf12c536c603b89cd01c2034a6d7c96f10ee0a626d6c9711b5725cc49a4da98e0e19526d3c9710fe6258c6d2cce10ef1368e1da8a2c9b430c9417f83709b3f323c3bc4d9d8eea366e647879a9b33307c4784d978d7216742ec4d9589c628326c9cd371acf026c04a89cd1312359c1f683a7002d364603b89cd01a5328e0608be686bf165415987b906be28643c481ab0cc2361c6518d789b1f03dc27f4d8d85fe19843c44d33877634ca6bec0a91af9362e1928d830e35362606084ca9b0f21e448482a90bb636161928d838d6e1eba6c0c4af07d935fe0b68a0c9afb0e6425b4d7b942a35e60c88bcc8fdb243c3f6887f055135be19f87ae9abb328c43c4d3780b2015469b8d5d0ad2150a6aecd43144235746b78a389aef0cac50c4d758136026439f877f0e7535ce04d80990f8a35c6309873e9adf137451e8d6d8f8a31526aecd371a86357450c4d318eca34c26b5c1c30e3535765228a210a96357426e8a3d148a1d9451a87430e1601ec03c89cd1312358451887070d82311404d809500b226241f683f3073217c46ac8625121228b41dc87f3166623f46b4c6610b65359e4e68989188935961e88a309abb357426e8a3c9abb35746b1ca311ac3026c04a8d5f87a218641f94d5d8d821e6c4bb87eb121a357426e8a3d1ab21d626aeca1505661b043cd89770fd624344b887f3129a21b404c8095165e28f46ac87530f8e28746aa81a10356284417081f1141a061c6adc0b3053935662f886250c6228b450885951aaf06ac2ed4c1983561d242ed8c19128135561958c51193d354e4bb8d5192a621f26a7c9771a9b254c4864d4b86ee0c943cf4d498d2619526a3c68d0e11351632a8a349a87016402a85489a83015c4c4819a9a7f06ac5084d398e7e1d04373869d146217d45164d379a6e28945108097012a01544c484d51a7134f613581d69a770eec1f64d39941a02fc0764d3780ee273406a4d3584d61c6a699c6b70bb134c635d879a9a5f311c2da4d2d8b6a34ae47e893f8fe624fa694c7cb1432328450e493f927e1d22693c97310d9349617f878e9a472e642da4d218836143268fc7bb0f11347604c80950be2180c0fb8a109a3725f444fc3570fe31fc444f4d1980aa262405d4d178d96176268ac5550f35344e19f83789a23031c5064b35966a2402687c2c114313436192831906ed342e36585da9a0b1d846824d09892a1f62683c54b0a19341633587769a0706ac2ee4d01891e12445ad4cff96aa0aaa67ec5970cda0e7c2d94cfb855221f43f589770f3933e635b85e699ef165c33185ff0b6533d600888490fb725843ed4b6796ce01d25edc1fd0702108c2ab85510fcf218420287e7117d1ace04d809900b2015c3738bdb0d661cea679c21704220d72678c0c7055933be18c878899db14d42bb4ceb865203341554ce98c96190c213840499cf1d843358b4299cb1d9436582a699c70594194835a99c30c1450a4cdf80f227340df4cdd9432336e15d8a1497b7026c04c87bb17b52d7e30e85e68ff71fec0294b37966e25423ecc7d916bd33662ff8a3899af0aec50c4cd5867e0dda669c3050ef133462d98b371201333e03a86d9101e23b449848b792ba22da666c39308720ee2612c7c91996303c3518c2499971e2c3c4853f18f933262ca859715fe1b7c5834c0f8642303a663c443087e170a662c70b07a22c72661cba3083130361ec8c0c99830f5c2f385ed0dd606ea65fc445077132f656985f315a932ee02b805901361acc3a04cb799661a9c3548cb6997332cc35286a3196f24640328cb586421e2a659c7870f120c7c48c4b75829a05641bb49198a762dd227bc77b12c61fcc48c893f0c8213dc3a447b586821bbc3da4cb18dda121439f4caf879e179a656cca710dd2ef63758bbc90ab21543f68ca592aa1d3a62bc12b0892315a64dc01f003a0a7264bc4af07e9325612c81f499171d9c64f4c398be217b260ec3cb002d303637485e697eb0f5c00b4bef981a1d3a4c0c9b30cd626aa481c22b00c90a9e195879c803326ec00c82b30eae26ec4c0801917de266c6528992803326ec00c898b187226ec4c08bef13361d0c010801f003a0a9c2f88993053a21bc43987e90fda21444818c970b6e26dc4d5860d0c4e26bc64d898e854f26ec3ac89bb13022fbc4cd80191316007c00e82e11326265c4c7829d10da21bc3f987e912e2214444c82a71386) (ReplayFast.packedGroup 6 0x23626bacbff0f35351e1af8a3d1bf228b42fa8e1114521eec3e48a45143a154451487671aee343c693cdfd0f3d23661af8a3d146237e451685950bea384451481c71a4e29143d686b706be28f46fc8a2d0b2a17d40e38d3f12aa24f448788d89a7f33743a74d278ece154439189718f3625dc4a9890d11b317641dd84d7098e2892391c09b01321adc365873d0d1a28d21afce111bf228b40e388d912e229143ab87530f5a0acc2f8835f0dce37043168723146228443c482ff142a064450c81ab0532349c6c3435f8f5a1ec43a986190d6e0d7c3308df686bf28c451c87530be21d5c5168631142234fc4a989390e3609ac50a835f143934fe3188a110be224046bd49719c2228a42a887670f2623646fc8a2d038e25c451c8d1118ca28c42ca879b12ee254c4868d471a7e28626a3c09b013201e403d8d751a8e1d0269fc5f10c5a34fa688c09b01321adc39e8d730d1a28c43658a3492e328a42a8876712e228743ab82b31432325c3cf897712a621f41558d11018234362648a24992f026404b8d0c92e328a42a88767192e0bfc50c832b193e25c44b988970eae0acc1ab835502da09ac50682e11421325e51485510ece28b43c486611aee026c04a8d63146217cc3608c970f3e0eec4bc893d12761c6c1358a110c620fca6b1c6190ea523667088df9145a28a40e387b90f8a1f1c5228a39143a1d9c2a888d9144a35dc26383bb1ac6325e2f98c791a9e1e7a46cce0f1c2228a43dc8a450aa21f1c50e87c51472026c04b8095092638544bb897112a625cc46c88971aee35fc1dd84c30182136450680f301da1d4464b4d7f8136025c04a83ed07e612bc3188a1104d60d6c3a880f51afd385651487671c2d383e7088a290f7229142a887670f8e28743e28a391bf2383c70a4e179aee31ca70ac2b30136025c04a83ed07e612bc31880f514220b545064e0f945a0eec7078a310be61b0463c8e139a9e1e6a707c2b31c1e1d62708c05500b2151a707c61b14220b2450a4da59b4a28726fcc05500b237e42a34e0d98421d3a5f2c5f117c9382e2638e0987ae381e4c489cd002d381630685e89c071fac5224e018c4a2f926ffc6c1147137f65ff874e9acb026c04a85f10bf235941f94df99bf228f404d809500aa26244e680590a860ed41f68c451b912f9604d809517c937e63128df89bf724f449d4df980aa01643a9877f18fe150a69fcd3f0bb537de3dc878905d61ec26fac60f18fd37ce3de8cee9b6f26244e68db69be3188463f4def8776131a6f6c7ad148937ae3318de98b2e16d26f3c6110b8537961558b950551202e40580749bc7043407f4de18c16170a6efc33f0f6134e604d80990be234e26dacd5305551fa63f487b091ef23e447b47f394320b0419281c71b6a25343f9887909ae28946e684c88fd7016402a87eb0a8d376e5a08a249b271d8433287748fd729043f48a19067e28740e38517139a016402a89890a92005c17b8a150a2a0c1415a8417072628d43b08d930ef11fa602c80550fd21ee43df87c1148228e450e85470a92376c51a86650a2e27344c480171432285415a83050efa25a43f58871053602a41d384b69bb729040e38517139a016402b8989002e28646dc8a15056a198435a8305075e1df46c9c9690fd621c46ee829a994f36e400b47e9838e016402a8a3d0fd21eec3e18a410a92329c37087b6994f28740e38517146a1d843db8a19142a2c7c669830512d2329c3f580a910e20a6a69bcbb50c851fa651e8a1514320aec4e68989002e071c3db86b7147234dc03c807700b2015c02a8d930efe375c2a1810905fa081c32986f114622cbc4a6894f0fe61fa4484886f1bb60ebc2e58187053a377605484b69bb728f451c8a310bf228b42ca85d9077637661d383969baf14d46eac4dd1441373606082aa9b73105c5ae82fb0a29364e50a8a19057627344c480170d6e28e40e3851700b2015c02a8a410a92151c6c986f1082e28c428a85f9165e0bec4a6894f16ba1fcc3f486610d6a24244b283af0eea0e5c3a18c629b27290450a8a19057627344c480171472145c03d807900b2015c51a87030d62081c3b082fd166e142c51683af1a8b170c2f183969a6f071c28b807b00f2273402c805700aa26243c18a41002e0bc43db8a19142a0c8c3e187c1147228f42a382bb0a2a105c1c98a350e061ac43b08b37145a172c2e18611033533b633a85b2994f1b9c3708a31146a1d843bc89650fd2253c3a785f51b4612da0e3ca19038e287469b8dcd147a33b45208db91b26289428b8097012a01ec03b8ca70f4a15dc28384d9141a285418282b51a8a25a43f5887105320a6c05484b701ea0ed41708a2d032228426a2cd450ef1370e3a185dc994f145c6768a411b9a28f40e38a1d1b8628e43a987570566375450682e1142a2844182826b0be218643128a31145a06ac33a81910efa074c65389649bab364c6e9c4d91449071e6dc833f038d344615982df1a220aaa0e3cd93144a36e46e68a3d14321f046e18a390132025c1bc837705660b7416f82ff142a284450687af018e1adc6e9896312ca25a43f987e90fd621e449b8871055a0a640d581870322071c0e18a31145a1c6c30686610b89374e17f8ced1482145c3bc877d0ec21d8c3308a351452141c177865c9b9b364c6e4c4d7144936d604d8095165a1d3c6da8a2c9b87))) (q (q (ReplayFast.packedGroup 6 0x2a5c0208e591cc1397e2ca894f12aa259c49e88ff1276243c2da871b0bb6061c72f4e6593ca28843b08763158e2b045b48e638ad21eda730c7c315921ef45668e5d8cea165472e85b5030e2a0415d874f12aa24f449d890f0e36176c72fc25f034207b272ec8ff12ce253c72dce3b1659396635b87b70ad22b043b1851d1c762cda72bc6310eb1311662284c69ca30eec7284e558296047c0ba4e5387660192728c47b07d9393e31387549b5736ac4844e4d8c621d6a725c413072d39262498ac09c8f28844d0837906e21f2417f8317062a2b343bb80650cc2121c39d4e458d5a1d02721c3a907e1390638d87771c7f307c49b4e3d8766170a71dc2bb1501321e33087208d5b1a8464346ab8d56018c3564e3985762a5a71bc761177d38d655587bd159a1f0c56486b7143e278c2f88e3514d218743148ac51586165433a85b50b66176438c871b06fe1144108826d07862194456c95d115938d62f886b703562b1430786f115862b1c33a85970e36070c2da4e338b6a16ec2cc83a09c63165436085da9c5f254c48685da9c5b180469a4e2b80c2017c3574e298a1a08bc0918ba300c9389e1e785ec9c4b05640ae84c89c470ccc2b2c5650f3d388612a82069c3f2e5c14c4e1d8a7e14f40324e1b8bea1d3c5fd85dc9c3316743a44e1780521722633c03918cd38563778e11868a1eba707cccb1c17009401484b6973b02245ce85730f6137e60c88df91af1382650080889c0716542cb8afa9bff31c40ea480792ba201a6fccc07053137de1c9841a9933176464c85b29bdb00940968c7c9bb71edc3d6833f0fa9375e0e38a3d1b7f135c3f4492b92ba24aa6d1c18d1b230c0414c4d4385ee1452688c7b90f59071e1af8d11038d34a63df8752838f071c51c87e91a52350c25e862b1a8d35063b0866b0ee934563af8d148fd71d7c3ba41c79a5228c40e387eb0d82380c6c8498984d61c823f5c7e91a5228c45208d43097a368c7008d47145a165433a87eb1a820e642d988fd12e624246ac8a188fd729046948a310b2a145c3f48d43097a368c2ec8bf5121629144b389650fd626226d1c5f11a8d350604d80951a7527362f985b29313145c5208d43131235043ba86751b452626520835f038e26244e6875f0ec2291451a87b1002e0bdc6084d418ea61dd43308675145a189c6a085ca9b231adc3608dec9a530d7c6948d118a6a34443f44d299b2234a41af81c71312273400b805700b2105c28a82fb1b722eec35a4d9186be1fa46df8d91148137061d480169b7f015402c876d1c021522642c09b01321b7c64248d392a6234a6d3c75f1b7d34a630c8a350fd2145c6d28a410ec21d4c6e087cb143a369c3df8d291489370651a8da50fd2145c3f58a41147219943b08a450aaa32a46984da58fd20d7c6c8c5351a231344510497192a62402441c18705391fa64b88a3d0fd20d7c51281c71312273426388830f721ec417b8da5002d220e52281c706be28944b88a3d0fd2132429a8097012a01dc02a8989139a28646c88a1d065634443bf87c51106034c05f80f49b4b0e5428a48839472291450c80c100f226244e6807b05660aac44188a112fa358451887070d8236943ce87651469344650c81c7144a25c451e87e90992131c6c88a1d06561d5c3a98e090be20acc50c83bb018201dc4e68a3101a60b8450881ab055621fc49e890f0bbe34446ff4d9180ee27343e3875705be034a3f4ca411a861fa450a4d0f8f821d5a3f4c51706be28640e38a25099203042638099012e26244e68017072a0e4428a84b705e20bdc6d887e906e2291450e875f0656329a67fc7cb18c9336e1718758994f334c15a8dd697eb1d7c33a8c791b661dd24b8ca2512e22fd40e38b4097eb286466d8d0f148a29043af835f038e01544c489cd00b2145c5188bf5064a0cac50e854917ca1d3c4a7895512ce24f44b2890f0eea1de433082ff1b2233fc2ce8ca7146936464c489cd1b8133fe04c809706e228642ed85d903560eec50884cf05b636425faccff01822fd26e0c6b70d96370267fca311432015402c854919b62f9467f874e9baf25a46a882aa9b8f22844414dc1946a36965b786549a1f0d7c6eb8d0f1472071c02a80590a92371c69f8955127a243c6d286b70dce37046bd8a309b4b071c6d24dc79a1e28e45f28dc714612f962fa8be51459371e0e386e71b4b1fac3d64d878eca1e723f4c1c70fd1359637887ac9a1f071c6878e0b1461343e50c8bf5018225c45208d65038e145c2638d0f148a336c3a7894d1b0e25cc35b88790f6e0c941554d878776286403b89cd129e25544b3893d12ca243c2ec85df0e8616540d081ab145a28440698099012a35fc16d8da49aff18a40fa4d0f8776286404c80970ebe1b04687894f12aa25444b3893d12a6259448789770ef2177c3ce82ff03560c941958a111b2228746bbc2db06e1343e66d874e97eb071c26449719bae0d7a46cc6b914690d7e02a805906be150a3f9cd0f0e9d0d7e1af8a3d1b92071c4c489cd098e1fcc5fa8a308fe7071c5148df9145a38441af8a3d11b228e44b88a45098e0eec66e85ff0b2a2cbc4aa893d121e176435b87b70f5a1ef43f98a1c92e317fc3b385511aee28c42ca86c112e135ee6f785d89aef2d046e448d9838e23646ed835f1b8d351e04d8095139a01ec1f983f5074e0f6a46cca311a8e) (ReplayFast.packedGroup 6 0x3ab633287769d5714745604ea98e72110c39f4ea7927624f447a4ea58c5a1d52751c2dd0ead3a866988e9f991e364a74ec1a101820ab274dc37103ea39540df825105f93a667338ac29d2f07842f64e958ebe1dda749c595158522a61bf88a89d230f445af47db8fb60042454c71b0e3209b4214886b074223b445447dd84da014c3ee88669d1f014c1d087ff1d1b252c4534e8b837217b2744c239046e0aa2071c0e31d0f0b74742cacb1d070b6c5b74e8181520a6a452c961114939fe330867519de2b3273ec663158d39ee09080be9cf301040754e77983a17b273ac4d9149d39ce68a8e719b5a1c6a737c04101e539b63b18e6b8a3a1dd2734c041149d399e31487589ccb031c5274e53802e2f261e585e681c72f243ac80e2992b1bc43db4bc98c62038e07184bd1631038e54b8abf01c62b141e8861d0eb217b45408acb03420aec3a7894d12e621e46c482ac973b0dcc1bc831702a205d2487c20705f921be30e83d106e217b460684cf0372054404446598c3a0f4402081f507e606e426584c701a211a404440e3957e2a5c0e089e5143e267c4f18a211342038c32c85a70c521d645408acb0576399c5ce8acf0e9e253c4aa8967127a2594437893b192a0dcc1ba825f050e0a0456486c10e361c7c330847b1ca6293c48787891599243e15d874f12aa24f448786c11cba25444a989771276253c4b3886f0ebe1e741998331179139760d785a10bb5394e314804102e6394c1fa4c959442268417f8319062e0c5414c8acd00ca061c3af83b31cc92e763d787b11cba15c40208b9d04f63252733c62915022a5c3ac8acb05761d3c4a7896710de39867308b6e9ccb1ddc33085c691231b0c362807511220cda730c04101e203cc054836f053a397e0c381f69cbb1ebc3d884770ae62e7413d83731cd60de232cc6591cae2dbc5654e598d961e6a5b4c20305f9242610f819e91ff0f24265478d8a961e6a32ccac301c62afc4d0804101e605c447f878d159a39345658e59152e2afc4848659159d23fe02080f3152e0dbc72b8acb16d218bc0fa81f70342061c71d85950e9e386c4a783bb12ce0fc447f8e5b873216da5b4c04101e6395c565836f152e0d2c50f899f15922da45678e5b188b1b042ca81c1129e255472f8967127a19dc33c88ff1276243c7188c79034206c41dd81ed030e16dc1cc837f07420fb4453847b12961c7c434826c96d303cc0b88a970f7a2b3432cce651c7619d45968b371cbe147435b8e631581038e54b8abf0382279450f899f13c628844d080c10cb2169c3148a8101c62b3c3ac8acb16d20aec3a7894f12aa25444a68967127a254c4b9886f127625dc43c82ab055a0ccc19881a1035e31145278e69159a397412f8bc9050e2b225e4c75f0d821c6c38f867d18c201d440489610ffa21045e4819701620a7272ec37303de0bfc721c1870531311631480d1008207d413d8089002e0f347214b698c521d645658a9701822da45b7c4e3149d2da6540862900821d6456582bb0e9e253c4a6896712e621bc43c82ad034207d40f9836f030e2cc65c380f481c718a44f28a2116621ebc3d885730ae22e7413d825906e60de40fa831701c605d2598ca97150218a406089e513421f043e187bd15962b2456682bb0e9e253c4aa894d12ce24f44b9886f127621e415681a116622dbc5b48c4506e2097c38d86611c8f005c71ac3a90b85311617f836b18892da64f286b71cc12cc656489e5144203440208b3103ea1edc12f86b716d21c6c3328ac6966315c42628b308cb32a5c4f28a211586165472b8acb1c6a2b3c32c8e5d149e0b1c3a7894f12aa259c49e8965127639a4566875f1cce2b241438e4706e60534735c31702e9399e3608e669cd30c645b783749ccf1d7c33a871b0eee097c17f83729cbb19645618e35159e395c5658abf13420344020878d159a242472ccac9050e18bc1b981f7062a067a3c6c04113ca28844d0831906e60dd413d828102e6022403283cd09060fb41d28cbf088e1e32484c6c11cba2a5a32cca971586395c5658e35159e165455f89e50cb2293c163890915921f24566875f16de391e31782870e9e255449e890f129e259c43789651c8e0dc435b82ff0bb62a040d08c458532061c0f74b6f829a034a484cacb159e2a5c52782c70e9e25444a989770e161b045b7890915992dbe18c89e5144226840698b6f02a6056c0a6879b06e215441408ac1123214425b7c76715822794069856b02a62dbc17e49098eda1f3232ccac31c6a2b3c2ca85cd157e27944d08041188a2b24143862f03ee07d40c381a1002e06fc1e4825104b20fc41f98399199a1cc42db865911fa2b1c4b986cb1212176a5b7c9e5144226843b28767158e2b04101891916de1432622cac31c6a2b3c55f8e57159601040688ac3152e27944d08e59188a1b042a5879b12ee254c4a88e5a9cb31b044f28a2113421d943b38ac71582005c54083c90576131c3a785671cbe0224330820516b938d655f8a971cae2b2c4f28a211c6a1ebc3d885730ae215a45b48b9d15822b1c12786ef0ed20dcc564831915022b3415d851d166d38d654b8e571596165455f834b0f861ef45648acd0cea396452782c70e9e253c4aa8967127a23fc49d890f0b6a061c73386b70e36176c12f8237034238d40f74e6793ca39865c480d29cb31f0c56487bd159a)) (q (ReplayFast.packedGroup 6 0x53430b836713ca288419d833d0112303458c436381c60d9c565814d067e2794510833b067a022454b832506c6184471d887892030f3c67c487995922b3c3e68879114f229c1ec8b18914f179c2f686f303422b1c1548d531b0d21e635b86bb19f22b1c2368d4886c70d8c5614659882a14321b0c6750ebe17fc0e08a1f133e0f3c30e8cf90f3a25dc4ba897912a6259c49e890110fa259449d877506c210ac38c436386ce2b240718363029a0d9454b833f159e2794510833b067a0224192865890e3105437986548ffb154448646599596279451083cf0c3a33e43fe897712a6254459682c71632196452747fd8f42361c2aa8ac7157e1bcc6354367829a038c19f8acf13ca288419d833d01120c944d087cb0f8e2b24566875f0ffa1e744ba896712ca0d9c30d89e51442179c5d884770de62b1c6c985170a3a3ada3fec0e313ca288419d833d0112053430d89a119f20d9e1ea801686c319d43ba877702361c6c109805310021ff43ff892f12c2252c4458867114e0c3c7588e3305223a220a6c0e306c20d8c54b833f159e2794510833b067a02241928ac5029a2b2c1b38ac31c762a0448f86230f922b343af8acb090a21e44bb895310e221f415580c11cc1247e5628a2113422b2459386c10e9e25444a989770f3a361c3af8767158e2b345608693082a19743c7820312310d9e071814d13ca288419d833d011222a41b3490d9582105461782f90cbd22a6565862f090a2c6427183cd149e01041f948798f3a31cc3cf86b70d962afc2a58551158e0f3456083e7882a11e21b3cac501c60cfc5678ac90d820d8c0a68acb06ca2a5c4f28a2106760cf4044832506ce21e44a9897707cd21e62fa890d12a238c459781a1058e39a40fa43e78f42152c2aa8abf06d70f342634369840619721b3cac501c60cfc56786c1029a2b2c2fa836306ca2a5c192834b143e267c54082bb0e9e25444a68c4512a625cc1f1897710f21e84155854b0aaa03042668abe829b2b140718363152e0cfc56783250696070450f899f0f961f1c5648acd0d821d7c3ce897712ea25e44a98967127a240448689651276053474c41e385722e020a6c75f0d8217cc71885950cea2f3463c81b10b661ddc10b88a8823f0b743e58e4e81c70da40a68367062a28844d0831700ca047c1f380e30be2247c5618e4f1daa0ecc2f681e303b60daa48fc14d050e2b2408f83e701c617fc771436d927a247a0a6c11f1d462b2c741814c86d7171c22183ee829b047c1bc83e71d460da418b89e514422c641e8865902ea2e740a684ce86d326844f280e30be20f9c1b58369183a3a5a1b4ca2113ca0db41f3811f06ee0da4614836b16de37021b4c6fd06d12dbe4f28a21177a2dd40a88b1910df0f44267436b86da0f9c08f837506e609ec07185f118522b2c1438ac90bfe2b0c140836b144226843c4878b196e1a9c095854286d7279451089a11c410da637d808902a21ec208fc3e7023e0da41b58ed3159627945108b190cb22dba08fced31596047c7418a2113ca0f9c1b68bbd050e0dc40a6886f163138867298e471cee3a126e0cacb01c62b242ff8ac307ce0db42f889e5144226847108e471cee1c1471381dd1b8139de34b864f0d2a1bcc77682fc9c43096473b411f9da62b2c0718ac90bfe2b0c1f3836d0be2279451089a11c42047c7298dc19b821722742ce471d361722729c1db1ced38867698e84823f0dc472987cd1c8e1a4c35386a900ca047c71082fc9ca71bec37886fd0112052c17e8ec91c8d391602080f487cf038c2f88a2113422b141f38e53062e0c540328ea315962c9c2fa8287090e39145614e5387ce2b141b680e30be2279451089a11ca62b2c59385f5050e2b0c1b982db06ee395417e82551c8e193c7644e5385ba0dcc1438eea87cf038c7698acb164e2b142fa8ac306da1c942f889e51342391a1b6c36d01c617c41f382871dba30a476b43e787ce0c5451089a1062e01941b680e30be227947548e531db93bbe34a85c69dbb2b241b68edc87cf0db407185f113ca26841f382871ca63baa776c08902020192775cac91dbb038c5628b270be62b2c5618ecf85ba393a1b6c0e31dba0db274dc3b30d610db674d828706da038c2f88b270eb22b2a761c6510a253a6e7698acb01c617c451089a11d9e0f9c18c8317062a019474d8ec30f993ba614c8ee792a621c2761c4870e76111c7618b189d3717c451089a1158a2c9c2fa848715861ab439d43e781c63b747698acb1d06038c56285f515860dc459385f113ca28844d08e9b0e76121c1f34e9b94422684356817316dd246e4b3891a87cf0dc439d8ee7033201940b98e9b07ce170a773c1f707ce171a767c7c31d9d3b9616e8e669dc730a45654ee188ce179a761c3d107d520263af8ec70da201d440489610ffa3b0c339867100a53b7e1d483969dbb17c44f289a11ca53b6e34a86550872170a76cc5f10eb13b5e2f38ed587a22c62769c0e30be23b4616e87589d9f038c2f889e513421f045658e53164d315e3c48c570f153b36347869100c93b2e5a58788900f201c03a4ec98446081a763c52d1d8b0c343bc4ec38eee1dd4186830b0a56014a760c24504860aa275fc3331d7b15643cf4ebb81620c3414d4eb982320a6a75bc50d15813ad63908eb38cc21e3a401c05311da200a758c7770e36084c1364eaf8ec2) (ReplayFast.packedGroup 6 0x35e66bc8df9961619ac57c4df796162c445818dc18d7219026bccb0b19f22be26a4ce031a7319ac2d94d0391da238c67cc5970b6527d64fa8b050cd62bca666c0271c2d330657c8a7b1606340c5544c7988ee1c1c2bcc0830af915d62bc80850ae92826040807d0af928161d883ec94030e9c1f649d593ba27524fec15b01a927e6300860515e927d6332867515e127c62718a5493db147457049e993ca151c25849e5896e04bc25849e1843a195a4eec4d709c629424ecc4d71289275656d84d914b9274654184d7151d272e01d80390bdd27062ca89b9835636ec2ee84c189820ab24dac65512be1ad24d8c6050e9d26a62f98a70930f18643ac4983859225ce0c8829892cf0ebc4b0c417072d257e32a82230cbd257610f819a92b731341aa4953831e2f324a5c5931d4e1c82486c7c9121925262fb8df8928f17cc63c40179372005a4a2c9a5128d250e4d08944925f26744a14925933224ba48bc9c1124924264de891691f3271447c48ed936a23b2475c99511d5239e4c688e691cb26c447248e3935a238a46ec99111b9233e4d488ce912b261c44a4035804600d2015c9830055022601389088087008c021403f811a00b401f4015802a022200bc9fd002d251e4f48016928b279400b494393c2005a497c9dd002d24965028016922f280400b48f99412005a476c9f9002d23ae4ec801691cf274400b48e593ea005a471c9f1002d23764ea8016919f27b400b48959396005a03fc07f002d01f603e8016807700ec00b40398072005a01ac035002d00ae01580168103020400b4037806e005a029c89500a5004644a801090c32254430407591da01d23f1c8ed0fc522f647688bc916723b44594801925e20023f2c92f0fc91f8649787e08fbf252c3ef48cd9296245a465c94b11c5210e4a588429043252c410481b9296206a3fcc94b0ff11dae4b0876a9063258441848c392c2249245cc9611171216e4b0885a90832584420481992c2206241dc95d107521664ae8858908f2574423483792a620da416c953105906164b38184814f259c05348c192ce239a231c97308c5204e4b98812914325cc47242479142091a40ac8a1102905264508148900b2284402480f91f2203a08ec8f90239218e47c88ea907b23e446e476b92be1daa41dc95b0ed51d264a487489073251c3a4483792861d22419c9450e911276466849c9063232c24e482f919e1272231c8c308c510d64608434848f218c123418590720612416c83b0309205641e8184902720dc0c2414990660522407c831029120364178148823b20b408e40a79026029a402c815014d01d640780749003203403a4053900a014a3ffc7ff00a51f96400805280231f9400847e38fc600423f0c7e100211f7e3ef801089ef1d8427b4bf58be62fd206cc2b901b1224636088909933165464c4cbf802a33025cac02f17292e3e0188b8e98af025c62b4cb98f9232e2592c74b16492ede3b08bb686cf007c1b34cbb8b2a386a642c0991975314e2ce8c52988b17cc7184c1d85c239ba5e3c5f71af12f063dd8d388f6b1f0c3da4bbd80762f02067c02f019d09c6048827084df02441374273812209ca0b7c08f02dd02de00e80b684db02441364195803e06520cbc01f032d06d601881b4836700c40d941b7806206da1e1c03307850f1601983c4874700841d143a180420e8201fc01b007d1206049848097731d7c5a14bb18ebe1e725d7c76117712e76312875896eb1f1c6774b6f8c1632125b6c029197d0f6e01d83da8913026c24440bb804a02ea05ec025017902fe01280be85170264145428981320a22147c099051d05e604b8178808700d4021495184162f1a0bac09702e9240601d8bae81a700dc06941bb807206ea06ac03701a90a3604c828c82ef025c0bb41bd807206f20dfc039037d0ee601483b8833f009c0cf419d804e06720cdc0270335229e04b8e5490fb009473d47fd887237da3ebc02919990d9e2ca859f0b4200440cb87d712ba20fa1b0c16d05960d5a191c1310a92018c191414d8d7625dc6c340e381c62794510833b067a02240a6836706c20a1c5de86171dc21cfa1b1c3d90bdd0d861b18acb15920d9c0718a97067e2b3c4f28a2106760cf4044832506c22b343fe8a810576229c4bb895310fa2544154874f034217c471348a7864a28844d0879d1b0e1d9c5638ac10de6229a3feca2113421adc35d8ac7114e2b043b387fd12ee254c4a88a81057624042f8874e914f105432a865f16960be45b6436195960d9c0718a97067e2b3c4f28a2106760cf4044832506962dbc1b08ac30c2238ec4534b6f81c60cfc5678367152e2794510833b067a0224192834b06c22b0c308890092cb36b43ce494192ce250470c43679d0e0d9a49ec68d0f11243618c8c5706f522a620a865486cf0d9c07189e514420cec19e8089121a22a249dc17306f51ff61928c730f3e1ff455f490d86ce0534752487988ee11a439f47418e7211ac3a0436786c62b2c7418ac515920d8c5658b2701c60cfc56786c1029a0c941b38acd063221e45618e7f0f121e2c486895312a22cbc48fce391501243651089a1127225dc38d8d8704be2b1c1bd812b169521e6071833f159e2794510833b067a022454b83251c76247a1b3c0e3067e2b3c3608a97064a1d7c3ce897712a6254471d8b2e86c73a8c0a6c0e306c6)))) (q (q (q (ReplayFast.packedGroup 6 0x411e11e818103f9411613586050e3d410e18282c920830644774503f8c02165c35d85b3207b38b46f5cc59126d34ae2cb8d2b1bd5059e184816706b940ee155902b0652201a81cc423074140de69585b296b3062c5ac503586161a043bb4d6b8b3636ea5fac75f0cea16542f986c11ad61e7481a90370bb232645fa890b1a9a00842178c59183e24e45e687771ff21c6c08d821710060d34435888d04da2f1c18750378d821d7c6b5879b0be6165433a803308ba40dc49c893712e2353460f8bcd0b662fcc622877506fe40e445783c3097e20da81cc42f02f622943ed83a1092220da81bc75f0d8235ac3cd845d00661e7481a81470be6165433a8ff90e32204445a90370b662e0c4b585810ee940de22e837f0aaa0f0a6b5c6c10be616543af867512ee25d44bc89711a9a307c6fd8bcd0b662fcc6228d6b0eea1ddc7fc871b042e05ec217823702362d944018867108a09b45dc8194a06b1b042f98675048208e46228dab0e3540ce3e08ed4a063054c069502f88ba40b60a38b38a0570aac12082aca05302ac14d50278c52409602083f096c716745b150238c061d3a810c015006d407e36f85e8a03b0e64258501b8abe1e6a80cc48d09fd405e4a7874ea02b0a1439e4b97972e0a6a809c5ff14dd40460bf819698b7316c4b1500f815e1f7a806c59f106d402e33a8718a013258c45084faa00f165c41b50058c0237ae0c88deaa0071e6c69886c115f5400667b8fff988e34c27fec02d006227bc7fdc19103a93fe604980910e3d3fde364879c98571a9c6154ff59eb606445154ff3928e2b127f8c8071fdf1fd401f4fed83b2075411b827096c32d843fd4feb873e19dc7984fe98cc616ca7f3c2d105922ae27f2c6130eb13f8e33e87769ad7311433a8d6b17993f8610c87769fbf075c0ea821104e13f7628b8d2485ab0b547edc16d06b53f662d081a50bb53e7e349860f1f3e195a6cccd990b253f5e0b08fd591ee164a7e9c625076a17227e8c16d016d3f3e23f84310e313f3605484b89f9702740674fc98b2a2c0a5c3c187170d3f1e11c81d69f8b14d425a4fc38a6a2c8a7e0cee705353efe33d87189f7b18942e24fbb98f60a6a7dcc2670cfa1c6a7dbcc9d09853ed60498e609f6703c4079812702ed3ec62498dba9f5f06846224fad8c3231aa1e2c8af07850e2e1c583c49f57119c2444fa99f2e12d241ac8350a193e9e34585c29f4b206c05b4fa388fa101a7d0c5cb12ba19727cfc95d0b893e76305869d0b893e6e583859715e920d60ab851282df05bc40088349f330fdc32a4f97824202ea7cac12109713e4e3078c6a9f231a4c3c74f8f88662d927c6c6930b953e2e4aa8b910bbd254e34089529f13285400a88ea9f0f135c56f4eab8a4e3aaa7c2c3b5096d3e0e56286c11591271e20388bf00a6271c0084f818b2a17dc2db4f7f9dc602da7bec6cb15fd3dee05484b48b8f0ed42e34f7998c2164a7bbc18916b53dd6005800f09393dce2cb8a8a9ee32a343608a889edf2a2c35d8a8c9edb1e2c3c486a912313dae0d58a7c9ed318546354f678b3616643ed4f65891e12443ed4f6390f625d41558f230f3d3d8642881d29ebf00fc0ea4f4f9e9e2d2c6594f5d89162b7a7adc08d012207627acc23b0486074a1c2c3851b753b261558ec11d92033a7abcaf30d762bc27aacab50d762ada7a9c59715ad3d4631287529e9f14ec65a4f4d81663d2e76a898c9e9311fc2c94f478e361c641308e609e8b123c2d188369e87122c41b4f41816a0a6a79fc15106ed3cf600a80389e77190c213864a9e73182c2e24f378cee11fc38c4f1f832216545e386d71e3d3bce2cb86d31de53cd640c80b69e673164798c1910b7538a63c587871c521442797c46f0ff93cb636f85e69e570a743a384a90b6d34060c4818d1a013ca6603829c9e4f113c2034f25891e12443ec4f238a9603042644f2189361f7a78fc5b7167210c45b24f1d8d0a014c4944f1b945e27cc5b34f1984e2076278bcc5918ba16dc6be829c9e2b168c789c4991b753c460d481a5167535d66ba874e9e1f061c2e34f0d96822fa4635847702b615ea785c5c90b8608b40cd4cc38d26330c70e87869e1306ac6854cc38d521e2411582210b96195c32e83af08e2330a783c8b70ff53c1634987870f12170c2228f038262150a780c7e110453bfe30f85c48ebb0b7c3ae4efd8b3a1b2c77dcdbb12ea1e6a77cc817016d3bde30685e69deb0ebc1cb4ef38b6a2ce43368b64937b26f451e8ed3160d3bc605b87e110393bb630987549dd717c42da4ee390361ffa769ced30a7e14f45a58ee1981e1e2276ecad30a9a2b82514ca29002a233a76bc5950b2e2b8c3788ae49dab0b7c3ab4ed38f0e1e2c1908b4a9d9320844054eb79b7625d2758c16f0fca20d2753c7df11753a6e2ca8dba9d332a142a68a829d0f3a1c74bc2d7059a298a743ca6705a229fa742ce85058a0b4453e4e8594c60aec5324e839d0615442aa8ad09d072b7c2a68aec9cff14745744e7b8ae215cc00a4e7788d211cc1f94e6994ce180455b4e6188fe11f45b34e5595ae2b6456a87610d72190a16cce5514ca0b645254e55858e0b145234e53954219ac54e4e4f95f2180c53d4e4782a205d271dcecd0ca938e630a85e69c6311cc23783969c4300ec01b84ca9c3705b42c94e198ec61d845724d0b8b3a342a70bc51d15c9) (ReplayFast.packedGroup 6 0x2f0a5bbc01316ed0196009806496d7004c5b54b4b80262d2a5b9c01316e530f661e829a9c4304c409282fc99970adc8254b71983e36ec3ba8ec7070614ac2938e8e919f12e409680ba89b7004c88e88cf16e200ec01a8e07096a12c422384db18fa2d2c665878b223e0fcc88b801300fa00dc01a87c70ea205dc07980ba89b7004c5b888cf0962111c88e83991c42251425a88e30cc200ec01a80b9025a239c475878b223e0fcc39780172242241c3f884db12121f1c3dc8631125e23e446e826b22360b52890c5f10b663cc42ca88dd0c3a239288fc01316e202043988488a23b004c4678b711c0e30ac7708945096a02e488e51158ece156c3cd4ccb845e313c35748cfa22e004c5b8877f1c0e1e1466580170a6a00dc01d84cb119e2514249853f1d9623b43b48e1d0d52238c3a9863111ba34ac4754b71a22e3b845b889449dc3004c7104b7180262dc429f807d1c0e14f47708177010244542448535006e00ec01a8d8101da447626c88e69dc3004c3e38ee096e31e3c0098e07096a12c409683b116e10a3621c8418844f089c1465119802601f40408e210af9445688a91190f0d446e1958924a22b004c7039115199644663e29117a212242288ac0131c0e0c6c70e510980264422889c675179936060978d810a85442e009910aa22304ac0ba510f8576387c3a7502d88a640b2886c6f10bdd442e35b86c113962392884ce2113b1441e182877c96b30e7c1ce8b58a20b004c01c803b0be217d447286df0bd5440e0d48f590bb5440637a8bd2a1ff1eec3d750fd8eee1d0c2da50fb8602064c14b426584ca063c0e950f9864a1ec287bc30d01620a5a87ac56317d943ce5fa8016a1e30dd41b887350f9943be1e683eea1db0cbc5b350eb8ece156c3cf50e98f761ec2873c7c70ea9439628690e388ee1952870c6f70ada1eda09dc13902761e7a86fc7b70e521ec286ecdab0e3d436e13583051c8143663bb90d7983e226286ac7610ef1434e0a38c90a19f090486750d182f60a62867c23706a943362488dbaa19702745ad50c98ec22502863c5210ec61de2862c7c518c933d667a81b4a1870c0414c90c184220d5285fc0af100942f637087d4a1771d8c66950b9898a0fb285bc843032d42d622e85d8a167226460f8cd2a163081432f50af84b60d22856c30506560ad44bb897d21573b9c6a887f105320aa40e190a9860a0d52675c2b519d53dde0c68f769e830c0c7a050a78d76361a852c61b0eb1428e3ab87530c4e0b8a850c6750ef9427e3e5862b0eb542767dd8776a13706ec2f45099837617ba84bc6d1100d425619982ab028a1e7a849c67f1e6210bc3ba5091813e03fa7f1c30b1fc5423e19980c50555423618887e5111514be2978774a1170e0420250899b8e0ab2843c94d16a60ab2187c7e511160c3a695c6011a55421649f894c986706ac1628c331361420e35c859d183141e6127828a99031b1c640507786b6044c1aa4d258cc234927a6c18b05393d2e36385570f35391e16d8e469c170bbc32b4d9184c63b0438d4d238ca20bf2666c1931b2132ae1988ec10f392f4e1028656938b276448449ad8a6a12e24cec6031339008e36f8f688027004c0118e0b128526963af8cd2933b0b440c885970b6a23f4483893f10ee128c14e49958cae263612881be80bb0aec492405b8c060644014cd230e9d009e0ae815705f9008e009802309ba2422011c023132900962f385ed0dd606ea011c9a50026009c48b80290f8a1f1c4ce898d00461d4402e402380b6009401180f501e203440bb49a18b32166c3ec499d9c16137c4d0402980521d4a4ccc66119dd26461708756805317c40098027122e189431886190c561d5c4d688dd11ca005c15981910052241c5e386610f120bfc14c8999063221cc0d5899d186209ac0e940298566382c4d0885710ee0a740598f4b133a266413581ab03a5009e70589a10026009c2f880290c4a18c430c862b135a2374472801703222fd433a8bcd138a2524483830510ee24bc14e87c11e990b3e3af86c11c8100a6159802700261d5c014898d13320ad415b892f132240cc3e586270c36271483c801680530b3c01489910c4e26b2014c01305960b3c49789910f821f2c30d89c520ee005a013ccab199a26b44d28e0b134200a4011801307e21d4c3ac83bb07a223942ca80270166263417082df11ba26744cc81910bee0c140d58bd30531009e2ca8013004e23740c885f717aa2492013ce0b13420b744ce830505363b9c4b48527004d420636f907f8cae17a483ec251037541ee18289729b8706ac6e15079935a41de5fa88e4a0eb3ba444d835480bb00a4011805d20bf0fc47d583f4934b2694705905ea0e7417407650718de21eba837c7c1125d41b619f87c10f6141ae33a8016a0d30e7c1ce8b5a804f00a4009802711d6334c182875f0efa271433087bf0b96005c33a89aca0cf24fc4b150658f8e3222831c17702964174288506188de144a82fc4d1134141760a88176a0b71a04183877c9bd3064c6f450598d2e1a5403250578356167c15680cb0fbd41561df83c11675240e3c487870b8a04c448150538a6a1e2c3c3831b063a111c0325051820a144a1edc39107b5413e2498836a09b242c2ed504b8be616545e38949035623f41828bcf16a6176c15682a902862242824c71917f21d3a60dc1ab1835)) (q (ReplayFast.packedGroup 6 0x353c3d051a18f9631528cdc313143a35844c38a2505be136450647ed8fda28c46b0919a9ba30b7c5e8c4df14191fb61898a1d00f201dc03d8dd11f121fb451c85f323420acc16e82df1432284450681ab03222f428d0c313143a468452087c70132025c8b047ed862628748d08a410f8e325c6e88099012e1fb48b0c31906f51fb615982dd143228448b085f70fda34928d0cdd10626287403c807700f62fd42938a390f96468415982dd05be3e2450c8a11141a06448b085f717a3356c5e88d24a3431d7c04c809706f20dec19282ff232b367c3ce4dd18626287404d80990d6e1b0451c87cb1ba1461e29387eaa0a7085410d835c9ae7084c1374d258b2a176a686c51d1a811c8e16b9022862728646868a11057a1c8c49a8a31062628f4811894d17fa46824b2c6790ff524d615e85950bee06ac2ed88879222371c61d4313a30e343450883130c02431451c4313a30e431451c872314320cac189889717fa1e842aa8d6114490c4e6868a1104d61c8c8c38da50eda286415e832b1392022c83b835b06aa059417f878f0cc21c6c4b28939126a1d0c4b88d5117fa16d461d8c81031e06440d38313110e2ce2391d1871432343450882bd0d6e34944bb8c4b204628f43918a311ae628e430090528e471b0451c87c50e45414e8c38a191a1a284415e8d2512ee312c8118a3d12fa1fc44bc8dfb0d6e369419589c9130a35cc51c826b0d9245d483b835b06aa26240b28fb506022852692d1871b4a286403c807700f6322c5148d250e86165c64f8a350a96414a692d19514621adc6928d0d00f206ec8d1c6190bd1349651e8a191a1a284415e8603230e369403c807700f63e240c8805b1a4a443a8caca19230e1adc6868a11057a0cac36081ab14721c8c3e28a3d234625345a9911d1429461e50c8d0d14220cac1a5879301360264520875f234a465433a866b147228d48c3873b0e7a18ac3e75195948234345089195143146ae35d896592ca38b28d2ca41143234345088661232b285415e8191060a36bc5dc51878d6e1b7c3ce8a3112ee16542fb8e2f835638ba686ca19013602646868a39232a1adc8d28a3d0c5a1cfc39d87c50cc229048c38a14a35314746458c8f0fd5461e195918712d22ee28d3c19f03ed469650c8d0d1472465435b82c1234625345a9874b06961e4c8d28a310d9628d431791a69917154464551a78136026439f873b0d1a1f3a8d2c6170bd2068461d51a38e9e17d426b8a311ed228928caca19013602548ca8a3d058246844bb8c4b0e9e17c42fa84d714620fcc1e88a24a3432864195807900ee01ec3ce8bb10f42361c3b38a410a9628d45148da520a546566868a3914320cac0e391951b0e1e7451a875f14821f148cfc68d0f0d46566868a390c5a28641958977142a461e6a88ee7038e026404a82b5223a461c0d08a2103e22e1c25a51879aa23b9c04c8095056a44740d081f103ea061c1708d5b1419343650c9187147a0b04596894d16a62ff4195919505561e84060854b0aaa34328cac4d7144a1adc3608e911461461e8ca919f141a0b848c3519fa32a467626f8a20a337134451251998d921c7a8cbc61b037e07b28cac1c700aa18c43ac82e1232702ec25a5191822a0d5a8c7c0a9053628528c6c3050535462e3838656a31314c43bc5187812e025402a9185817e03d282cc26320b1460e33e82690e3535c604d80990dce35c28c0c6c906622ec2230c6d71761114e22984610e3145fe0c38bcc97030cac5c0517d882e14326c5cd8b06a945ee135835ca2f32ffc6c35177842a0d528bac6610e1e1e3c17f8354a2e7026c04a83b507dd45c62c7835ca2df19ac2da516d918e1202668c67519a145ae6a685d8a2d30bfc14b5167a1ae0d5a8b2c5271b25371604d80990cc219ac6e251638dc228d266ac099012e33528b0c099012a06840d58a1105ba18b40fa50eb89263adc875515f8e9e25345a9894f18ba026404b8095221e0a6c0c380a903e23a74076515b9bae456a130c3310d921e82123c3310d9209840d38246a2bb1554698515b89a628848acc4b1074e381a8abc0d501e50f6e1f983db07e9455634a83ad0caa11d41cb5153850e1ce28a8c3211695453e3318640a29b2044499514b8df21eda8a4c2391fed451e0828132a28b218c4bd514384d626c45fc871aa283112409880649e431264790513f86361e2289ec78b0f0e0c7463e513b8c2e44e60dc85e8a26f0d0c3d851358f7a44ce37e913186821eba897ca19002a2492896cb4117d244ae0ad80d28b0f161c2bf87788b0f25bc3f8858706ad44a63ce8c3f027608ec59c5127881a1972892c021003e16ea891c05312521a0a890cb2d173233da830d0610a21447e506801511cd447615a82a8a2371ae45454cd9863228725e0cbc119b141661348b66a0a7143420b8e068027004c829502180264082615c0131855412e00990589d97004c7654ed380263b4a481c013120538a60098e289edb004c7b64f4f80263d3a659c01319653cf60098f3c9987004c661407f802601fa504c013141138ee0098e3a80fb004c03e4037802600da040c013010100e600980388077004c01d49cb8026272a62bc01318ad2436009890c9c3b004c70e46ad80261ab2766c0131d9931f60098c7c984b004c6124cb7802632da607c013181d32e60098cb89233004c48c4bc38026) (ReplayFast.packedGroup 6 0x1d7c03d80591a2a1e6c512854b197e34823f9c9c901162614369880914291fb684489108ebb18343ac46b386263804516435f8f961d72189c313148a1acc0e3835f0f721e2c66c835f0d66071c1898a450f721e2c17f87870cc201ec03c80771f1228642d3805700b20ad4175819f0fda28444a48a311ae241c4357435f8d660c4c5228a4106be1efc3e08a39143a19d43f9435f94821acc1af8a0d062629145f287f3143a0b7c68947f380f601e403b8f8914321acc1898a450b4e015c15a8305033e1fb4508819112920a6451888731dce35c45c189691472180487e47ed8d660d7c5068099012a01e4170919703ed1ace50c8a15062629143f68bc10f7a287466f8a11147a0b0466586b30fe6253c62e835f141a025c04a81911661337e1898a450fda2f043de8a1d147a0b0435987f3129a2d4c66f81a1055228541898a450fda2f043de8a1d06520c9c66f81a1147a0b0466586b30fe625345a989551bf6253c62e87bb147236941af8a0d1392025c04a808b130a0ab406080eb015243ec14d82ff06060d347308eb499bf332c2d38099012a015c68e4ccb9432332c50a4cdd8fea00fc0eb4ccb947a332c6ea4cd798c60fb2665c313148a1fb45e087bd056628f43598a1d0fe6253c62e8da519960bfc8c784b499972f041898a450fda1ef417282b3147a1acc50e87f3129a2d4c4aa8dfb129e31643dd8a391b4a0d7c50689c9130a1e3c3308d91199606840f3911d22be0ca41808303069a3ed43904ccb978236943c780570fda0c4c5228bc10f7601642d386af0cc2369435984b1073216cc2ca8a310de217bc61ec3cb00752f0635987ed147a0d7c506807900ee01ec5208bc10e1619d43ea8f8919960acc16d8a11032230f402d894f0e86375c62c8c5d166e3cc414e852719c1332e03d807900ee3e243f68bc10e161f5452086750d6628f41af8313148a026404b80950116261419f837105fe30f44a7894d18b2307c62e8b530efa43f4293852b0a5a061c0c881930fca284440e81ed0342286415d82ad0536027405b4c3d978228f466e8b2c9783290403c807700f63e2451c8bc1062629143f687c3143a0c1451c8a3d0d6618bc50881911b952f0661e8bc0990b1d0c2d94c3d8626291404d80990cc219ac8b1873a9783286451e86b3062629143f687c3143a1fcc4a78c5d183e31641608bc10eee1df43a185170a4e16cc66f8a2097830c4c52287ed0f86332a359ca3d062629142d385f10bea17fc5188a390d663cb41e591048fdb28f41898a450fda17c42ff8bc119091fb651e87ed14822f9403c807700f63e2466b8c3d143a0c143f9894f18b2307c62e8b43220e1d0c28b85270b660a6c670ca2107323f3266ac3050322410c4b490fd194b2e0c6524c3d8626291403d807900ee3e2466b8a4106be283468982db1422405c60f8c5917ca0c4c522819119aa43f23f6ca3d00f601e403b8f8919ae36943a7894f18ba30f426e87ec987b01ec03c80771f12335c6d280a91879337e1cc918f097132166428a3886bf0d7c2718a3d038e137c26c8a211ab22892665cce114392f961898a450cea371451c4b5b8cea332a3f6c4b514410d7e1898a4506be1ee46b0435f86be241c43b8313148a01e403b807b1482138c51e81c70f8228747c482cb060a137c14d8f7b14410d7e3f68a310b2a0c4c5228cdf14722f941af8b5b0f7e1f0c51e85f5142a287452083051b97443c50c4b5b94820c4c5228dc51dd632121afcbe519be28e41898a4500f201dc03d835f143a1f0c6428f890322372a1afc313148a337c51c919d17ca29048cd816d01ae022c03c8077130a01ec8d28f890322064c0c582cb060a0d7c8d9852b0a5a2d9443391b111363b9c5ad837d1c0d46ce18286e1220e25bc3f88357064a1edc3d785690f7e27521afc30500f201dc03d8a2906be1d8c7bd909ca34b337c51c8313148a2f9452091a51b8946c61ab835d047209ba8d7c6e1235b1f0c6b7519ba33613643f4519b97ca290451a866b233a337c51c87ed146216548d6919b190946b666f8a39062629148d2c7bf1ac12f968ce8cdf14721fb48d28313148a1eec6d287870cc228c42ca809b012a34a41fa8a3d07322f942d951a59b4a0c4c52287bb0f0e19845188595233717c48a6d01d0b6532161898a450b4e026c04c873f0dc2321266fccdf1ac1335617f8cd499bf1fb4518914d148219d42f99113030e01e403b807b1f122f1c66f8a1096b72724045898505960c148148ebb16b545363f68a310be60c4c5228da509c628f43dc87870cc21fb4518807900ee01ec7c48bc7179a28440c38cdf99be026404a863103e1337e3f68cde9ba70e9c2584dbf918213ea6d8c3190f2135c63df8d709b2b166c0bd85b48dbb453436e4d6189c628f23f6c4e3147a35846e943138fda28f41898d949b430c643c74d478dae2ec41208d249a7f11f436390489a3b067c0f643139a3a25345a9894f18ba01ec03c80771f121fb451e8313143a13746df8a2119ba286469f82db142206447bd829c9a7f026404b809501e603d4060918f1b420aaa68ec7ed147a138c5068d3f0fda28f41898a1d0b4e015c3018a1105b6067c68e4c9798b216ca3f6c7ed1442071c1898a1d233628c48d08a3917ea1b0452087c7192e28646a38d598ea612d425887571b620f7c2654d47946228946a385551ab2))) (q (q (ReplayFast.packedGroup 6 0x47ce3318ad685ab09ac16a51c58b3a47128f8c6fd0f5d47be18b831500c947b6307809aa3d70c748f4c31b00c9479e3c58787063a30aa8f2c3fd16cd478e8f08e0f063638728f0c7bb2279477e2cb8d050cd634da667c79d187e333a8bbc21b22ed430610b90c0a3bb0af40d18c3aa3b7476c53785fd15dd476e2fa860314e1454657b860314f1015602a9150a28301548a0513d80aa44f2009c055002530ae02a8c2aa09701548254ecb80aa3b2a769c0551da5240e02a89029c5301547144f6d80aa3db27a7c0551e9d32ce02a8cb2998701546614e3b80aa38ea00ac055002939ee02a8e7a921b01544864e1d80aa3872356c0550d593b3602a8ecc9bdb01546f64e0f80aa383a63ec05518f9309602a8c24996f015465b4c0f80aa303a65cc0551971246602a8918977b01545de4bc380aa2f0a021c0550085240602a890080cb01540324b6b80aa2daa5a5c05516952dce02a8b72a3b3086c18751d7891e12445c751d58bfa06ac8e9cb570e9d474614c829d0b6e045c21887fea39f17d40c98bcd04360a628e6c0551a7e005401d85eaa39716542fa85b2a393015429b853300c9471e1668b2ea38b4214597516f8b2e45ba814c2cb2051382602a8e08a38701542b6856f1c11470602a8e7b121146fe02a8e1d0d6146f6588832b156d46ee2938d40a3730c943db51b780aa2d2c32b51b580aa005446e51b39c7e1c6262fc2b7035617dc2ca81910b6e23f44838bcf16a6215c43b8d250bba0aa4156910303a60a6414e845f0286084c1a68117100e317a8d2c5ed0bce09640dd519d8f42466e6a78d24a33314cc289519786561e828c7d173162e1d8c57651738ebe1d9c5755163961e1d7c58840298bfe00a26f2c2c11bc9458640c881ea2bf01541da8b230b8617244f28449045a0192752c2dd0f963a928adc46d072a10628acc413040d455630e8bdca29f1bf43db513b8cca2a2a889c15d2225446e30585e8a227055428851058406195a87ec6cb151535663178d58858f0b1c53e50fb88fa1c62848c847107d42262468dbaa10716743205055860e09a41aa503f8ff6364440341418a0613ec0a09090a0731bb43d6502f86860d047c4502d85c239126cec75f1b3940863af87eb191e327a80bcbf515193fae0b28fb49f9b07e43214f3d8ec2366c6a04f1b8ff63c5642c81fc9e231b2c49a4efd97fa22843cf879b09f6091422d8cce9a73165c69c4eeb8876106a75ac48b1cc3419c3ba4e07856a0b245324e0180be15226b3c0550f62359c3d64de980aa40826ebcd1d158937462ca8dd0939b16544e64dd5951a446c5444dd18bb217dc6e5c5f314e937262328437091137163eb85150a1a049422285489b871da46decdbd1b2d36de2b886f70f5936be37c87ae9b4b096c3814da380aa005448b4d718cc219544fa4d6782b224026b0c04103ed356602081f49a97096469f4d4989be292a69fc0551e79348675587749a3b137c52b4d198be21d6a4e0c5f71381345e2fd90829a27198c81f4b81857e2e02680c6351a9133862f991128e0319bc6f446ff80aa048403245458dfe021c38045418a8201842a24cdf8cea39025acc01f16b130ce2fe8c3299b300cc82a4ccb803e3402633c7651df92f960188f10881310248aa405b85a2016a0b7c08f02dd2f464d78f1a9783165c8a74b6f8592368a520c6011fd528f63b48f149473167468b49538bee254a518c6cb1b0d28b6375913a944b024c8164a21806640ba50ec381207128661f8846707e9284602a801511c90c4e02a8015125d026e657809980aa00544e5409780aa319a03bcacd00af134456e405580aa0d2c1898a2d00ae17c431286290c42183c51e8a111d0e28e4518826b165e25546fd8c3100ee28640d581d3030e172c1da8096812b066c2e54057862628b404d809500ad025e6ea8a3c80af0fd41d48e0680ab0c4c5168a25147a38045108a1d1ba22dbc5128a3d143a026404b805514821f1c8b04055862628b4312805700aa19840cd85c496df0c4c5168a25147a3b9450e4b318e861e6a522c1bf03e928968ad8a251ace375246cc3b5097101de330807711b21c6a51ac305142b0ad414c47e9865606ac88e40ab81560a72359d1492331071e4ae865680ef0c4c51686610d26015452040598ebe328202ac05914422f4402c8055017e025c04a80ed062628b404d809500ee035470383a907920fb202cc313145a1fa451e81c70d661fa451e80591a320c4c5168a0d8c4e01ea4e4c55717d91fa67038313145a0ebc6e484bd0fd212c24c2c3051b5d259e28b84b08d6736dc25c407b85c21d6202cc313145a284402c85f100f628c48b983cb1c0d022e195911c80f70c4c51685fd1c0228f203cc2170426074a02cc6b3147a01645188a1114320b143a789551722253c60f80790eea145c8ac4079862628b403c807700f61d843b18dc3146a28a41dd89671c0d01663b6808b148a26141898a2d00ae016437886e70d6237d24c2c079062628b40dd87f38c1e17a2045c6b3147a284450c82c50e9e25345fe89551bf6253c60f876d1392026404b808b130a1e4c3af87eb1d7e1ddc295852d05fe1fcc51c87cd1a7e460459c8b6504ce0c1c3908a1d0b02352a3f9c07700f201ec28e8a290a2e28f45088a19058a1d3c4a68bfd0ebe3afc4a78c1f062628b45b78a350fe60c4c5168b6f0c16) (ReplayFast.packedGroup 6 0x141c32a84770e0d426630886f107be4262995c2c523a932de3e38cb6a6532b3c993c4df14c14c960ae8567012e005412d85eea6432b1c9908acea6472a346c98a8aa64328c4562531f88ee005298ec5551b394c6e96292610eea25a44b1897117fa1e7c96d521d84b6487298cd30323852c6e96291ff163616cc5c1896b0eea4c5e26b8adca5fb4b1497e5315810a0554955c7fd0a2947fe57a8b1319a22c3269cc7c71da9344e8ff8a8685b329c46898aee838b152c19285f105b22bdc5848b17162649842cb86150c5e2c0453c8e131a72071495542d984ae096c2a58517064a17c42f78549025e04ac98892a71a7227d4159862f01ea0b62988d2750eea25a44b1897117fa4b6c2d992890f394bf662c8c1f0eea3fa2889d113076a4bf2986c70726114bf6889862507523b8497e530985ea195a977c2c123a9444e977930922264c341d380811dc215f2977d113261a4c4497787a90f5615a42b6912f16660f7c04b910d14221e1c471802b112a368c98189090c5618c400b88dd26272d6c7c45311a56a4bba987d27b16214c3617b8510a6170b043a75309a5de1f5c32e82f90a254c1e31586190e0d4c162b48b18a60700544ec52df95ea2c5458992df15fd4c0695292ff9a9e28c297ec9091286134c4a25129a1a244a297dcb1525d61d3a97ccb09154e2c047848a78a5ef1c1404c4f6f9ede2a4a97acb0b0cca2c42979cab514622aca978d2ed0a194bbe17b9060a5db1ff41c98080a1fb43f454452eb95520aec54952e996121b2c58052e7833a08c2972c61b21314a960d58b6296532ca455282b515712ca658f8b289a734abc95292db0f3e25dc625874f1a714b8e2b38b18a5c32c549658a929fd32bdc5848fe9161d4b7e5fa8b0ca5bb137456652db9af22c5a96cc43f0e794b5e5588305150d4b5657c8a9316222af46bc8b3516894b4e57c8a93155229ec5818abd1bf20adc968c30512914b3e4bb8c4b25654b361358ab0a5972be45858b1115524b2615d9120a58b27d49628af6a58f152c9579275257a4b043cf897712e216cc4fa92c59612198c58752c3962a2be45858abd16222aa41609120a58329bc5778af1153a4afe5188d4f1e11344e57e8afb1a262aca95eca7b162e2c0c5858b11155235e40d588fd179e2d8a95dcac7152e2aac5618ac9158a29a435d8934a55f49c495752b994f61c8c55e52b78f3e1e7493c86c124f94ad612d82530cad4ace742874ea56329ec58a8a9305a229ec5818b1523aa2aa2957d28d162d4ab668b8aa8a557152c2db88fd17fa1e7c954c4dd159d4a9e6238b14a54b23f45c18bfd12aa1e7c3a78b14a5472c5c5848e1316014a8607880f3024e02fa94fc59d0bb54a76563859d15894a6e5898b0f161229e45538b0125331ae42ce8c32a52f303c3c7529587be131a949c52715854a4693a928f8b6e3404545819114e534e65838af51a722c4a946c75f0eca2c22945cb0914622c02623cb0715ea2bfc5898a31188e34027becf7d160d4a2657886cb15dd4a1e58b8b1514f62be46fc805b15254a160d58e12a5072bdc5018a3f160229e45538c5f15214a0658b855515b949fe2aa8ad2a4fb155456a527b9486281c53d8af916062a4c5ad8aa8a4f32c442aa8ad8a4ef2c4457e8e13160949d67018af10b3a2bba939c4d115bd49be9378adea4e31d7c3b08b0aa4df1344567526d8aaa2b6a935cb0514ea2bcc5868a8d0b2e016a934c2810461499e58d8af49f0f3e1c58a5265988e16ca931c78f0f0e0c643e95261961e2c5c5898b0920022bda92fcac3159e2b1c5649001159549768028a68a4b72b6c5698ad919ee2b5a73ad25b09a239d292dcabf24b3137c528525785aa1fc4483525596861dd42938aaaa4a349445475253961e2aec5848af7059a4482928ca7d151a2a2c5438b1f2241493e5c782a8a1e743cc471524d80ca103c71d524b82a60352924c19105920752923c5f51a4a2fec3a752458352490e36785da9b7b16746de5241850e185c0fa5061a0c21ff4289523fa0c2144c3fe84b892cf0e644b3523d8de231aa91dc5ef0bce18440dd523981a237a219cc89306713fae7f5835aa46f095c0dd52338ae648ca91acb4117d215cc2b88de8a46715c469f52318c1e457a917c94f12aa307c6fd8ec71fc63d1a916d0050cc640f2915cbeb0f160c8461550ff8dde43fa914c4b713ca02ea913c01507a6481a912c4170ca9488e1828356a443352c2f6521f87ae17ba90ec24d0e79486e1fb84faa433005447c52178dea1bcc6f452158dd21bac6f452138e7e1cdc1148288a423210c3ff520f87ae00ea906c01512893ace28b8eb2a4171bdc3db52098df61bf46f452079cf6133a848c17b047a08348484c6998d2164a902c4490f8e48141bb837302560b7c0328223114e0bf2902c44904520194710824905161a34103520385ba0dcc1ba82810256019284bc6d3212d48061a187aea3ff1d3c15d8a9c8e6b1cd43978230a3fb12d4258812d088e01928fdc5110a1a04142078064a2530c1486783550532430c0e19091836a42440cb50cb8ebe0cac2ea859f21953e3e182875f113625a44bb90a906ae2ee46698215225204547c751f98c5634a2865c305056a1e744bb897512fa3b9c6a88c1f0fe20aa41558cd31686430c14d90d1023210cc86551f799c63ed2709c6cb1c26342a8fac7c71da5)) (q (ReplayFast.packedGroup 6 0x242401b937b17ee27629c3cd4716cd3c4656a8a6b155a2b5c7888a98a70b2b145348aab158e3c4454b4c479572311c1958aa4a7071d7c6ba538185ae35d2926c6e124994dfe040937d8caa4d643834579810e15e29bdc07f010201f4879537996022bdc5878a7915762a9c9bbc6c112694dd66a9911ca6e7354c1584da9a6b243946d45371926e1c6a9b1d36315b94dbe2938b0ea6db1374562536b8cca1c6a94ccb11162a2c2c5818a7b25322aa289dd13b151949b69368b149ebb3d745675369817212d2872c41521c909de13b8230a1c71054871536795260b3455e4a479a2e291a10ac71f042a1c629b2cab322f629c20f2c1e506e14d8e2938abea6c30dcc1bb82db114d4d7e9088194a59b4b34537535d819633625cbcb970e9d4d6e54e8aa1154a4004551534595864d1456653598caa095432e535785760b4c5254fc9963e1d3a58dcaf91f922c6a879cda3142243cc90c53559b46284447180170cea472a9a9c0ed01e20b6c0bb4099992a21c4838856f0f4a443432b825101314d4637e934f837217ba9a6c7b7264214329a5ca9d17ea2a8a9a4cbf5156d4d1e13d8372a4a32ca4928534595922fd456253338b664a4a990c4710ff94c7e9548b14a63724d4897531597323e02988cd4f0f454b6e52e92a789be2b2a58fcb1f165229f292bcaf916162c5c96d8b351a8148760c88a90a22709fc39e49c58ada15bc98c436589ba2b1a0e2c365075207121f3c3e70d821aec57d43e795fa1b2c58242538a9614520e2c365138a4a9c1c981c5222611141cc862b0c6218642f8921d07ce145c1928253257a4abc962927526224bf448592f884a72dd418d8349033a094a1f3c3251232019408292c70a290d960e2931506ca444c22281c50c560e642f883df077214dc257853523920fa41f286310c324cdc1928345067e0d1c1f38177142237a46d18313236a005c47180ed0cea16542d99257223d0d960e28365262b16fc7de52ab898e4aac2654365a22611140e2862b0a2e0e642f883b90a6a4724318861906ca4b1419292af26224a0a1b2c345067e0a3c0ce9332838b0d941d481c484a7094c1268230a43b48746a152e18cca2ada95fc515024a15220e2c365138a0e9c0e249c58726197495a8b3305f214540ae931e838b444c1f289c506ca0e441c992a7038a246418d92bf25c2151458c9315067600542b38478a62b246418d87d30f114b861a280150ada11e43d38788a57f2c6499284c6838b0d949539113088a0fa41c88393073207146a151ff95ea2c1c2cb91fe838b071490ec3450ada00524e2c365074e271264bca9d05762a1a4e2c3650726444c64b891906d2325c88989190c5e18541f2836507220e4c1cc92a719720c6c4e285f106920c94129824d0462061c90e8af5162a2c1c53b928b95fe2a947888ab8a43b49d495492c10b6e23f45fe84dd2641325e1b28393192e350a676c4790029325e1b2839307220f944e29113088a0fa41cc815d038a4ad459986e3002907160ae92af25c6071400a49c5868a0d1c00a856d0dda11e21b2c365076a444c1b28c97138a18bc1cc85f10c3a472429a8517064a4cdc95792c524ea4b8497e931112ea4a2a58dcaf9162233b458b49c586ca0ed458d833d0676487431992bf1389496e959894f0aaa316492d52bf96822fa4955c5671bd12c6e1b283b516354a9e0ae93149637444c1b28c970a2e14d490e8325073217c41ef863325562c6c880807d06912c6e9578f87254e2c6c2aa8f539ea62b4a955c32516824d142a59101254f4abc98d521da2260d9429a8c972392082428b83250be24a9c2df860b243a0c54142823104064abc95892ab160e29dc57f92bf15494aae74292b3129e25544a68c1f17222ff497c879d0f3e30fc3ba877921fa0c34997855925554cbe9978afaa55728c433886d317a1487688983650a6a4a9c2df8c9723921f3c90e8349010a041c0ae9347255548761f2921ca54f444c1b28535192e472419283990be218549a48315050a4a0c95392e784064b9a953d275254e4a1c95992c1129e4a4662c9290a693444c1f28c9706ca472429a87cf243a0d240ae9315033a4d1e10186570e564cca9a2c349268705640ae84cc992f0d941da8c96a68315a45b689010f59325e8898365067e14dc1a38177239214d4257851707320f7c1f48b6d192e06740f49340992f2db464b43e78ada1bdc1f34c97868e0cfc1a285f126864d1430e8c970406195c37b9253a41a135c4844c97a4a22ca493a8b1b192e2c1c3b08b12992f4b14929874f0ec2253c64b8af0a68b0cfc1a2828f26654d0e31782e5268303d44ea533f84064cf6370865696db15a42634365a22617c45b685bf07d2183c314862126620d9299bd2b50406195c32e84150e0d0d965b6844506c94a6e269894286cb0d9495a932d2536105432e930d85f2145294dd2b526190d9694d891906363db43e9836526654a6e19293011d0a145c95785490f9a4a6c02f812f025604c499b933d0676030414580ed05d20dea980cb15160e29dc57f8b0d26022a9299ed2b3129e253460f8b530eea0aac99dcaa10cca2a8a99bd3372566253c4a68c1f17fa4c8c3ba8cd325e64bd299cc91906363db2998d33116314cde5838a7715fe2c3455c8a8f0ec2199499ac6b921b54cce17a82eb04614cc62b49294a65f29cc8ea8aa0a65b) (ReplayFast.packedGroup 6 0x4e3e8218968a7070b6404c850726b24af458c82d901322d749c0c20323910b66770807f138a446204cc09907262ea416c850c97532ea43c752e38f820ddc83c87aea57b159c2b5801485b302641c98513020a4af482e82d90ad20e9c1f4924b017e03b473a52d5959a0bc626f8a5e85b34af404c839325aa2c9417883a90c620e642f8861905b14af604c83930a26041441a82f1257a15b49718014a57b02641c98513020a20d496a8b2505e24e0495e92e38c624b8c0ce83a504ed4cce2938a96a57b152c00a84770c620e441cc85f125ca4ccc31292bca6674abc1cc85f1276625dc4ba89711a9a307c97c83a9258a49d499987eaa7030e9c04c536195922b6426a8a5aa58f4d8467c8a8a85b34af416c92c725824de45fa939ca6c333e47988a72a5c716fc1d68277a3de09dc03252d984fe0dda96ac62b05e14a8e3cd86cb1a050bc604c839305e21432678ca9719e2293a942c32b14f93ffe540819114d1302e3c783ab23d10bc604c83930a260bc43c78c0a9bfb1d3c4a68bfd0eca35d43cf86cb2735302e04c8c0b0ad237f239ac19d0e6937f61d38b18981702641c98b250a2620d42a583990be2302c1d4928524c24b1495792d5188e49446fe8ffea50b0bc408283a9074e4b8c00a81c5250a0e940325285a50a067413b4fff960e2bd45868fff19f14a1614087cd26c1464e33286bb20c5439618a8276988f1e7c6818d31273909de1008276981702641c988350a26311c6055099954a0cac55c506f9562327c54e4c47820a0bc43178c46a0c7149c6ce41df8402077c1184c47875206741d283a700ca1cd410092e30029302e6238099072620d428981050752185c178819d0722302c032843f20c61bac39e824b0bdd302e8318279181608c2831c015202b06ec9d44c4781320e4c2898835164a0ea495781050a960e642f883e5074a0e9c3178065263e418c0ce8c47002a080413c8230988f152c23b90152702311a831c2ff23de4e049d34d03956a327c5504c0b8402095496c8064964b20d487293590029239e56c82f389a22b2204cc09925e20bcc04c8f2f17511cae3df8e14899f4abc95142f381320bcc0e2878f25e20e647978513020a133c2b685f111da23ac48b87610c56005c332872b11c6340c2cb8cd11706149c4b58943168624bc81991928e5723b400b86650ec201fc2f8860d0c4e239438188dd0d721ebc86d906e899f1cac957854b11da133c30c937a899f23e42f8860d0c4e133a395d2af0a96184c31685f111da23e4267c8e511ba4a144924099899e2e8417980990f0e1ee488c44cf85e607143c780990a2247ec01b807f00fa00d4040803b020a080c32b84cf260e41b43d890630ea2455c05d88e7096a137c4a140998e560bcc592809911ca005c47589170c4a238c44a802b0c6224945ad88dc964b4394770807d0af91cae31582f3a132302c592872b07be4e0c179843923d64e229c1cc0b164a1cac1ef878f27111cae317872aa6ab201c76387fa8e57302c592872b213207142f8839922321b8498a87c30f5d2c963148b24a3170bbc03f918a9733152c02ec8eb1212005c47c891700ba4e0a592c62121322c947c8872b0a9617c41da9305275d2c9639590990be22c945cc82f3087247ac2a58e0b85de242447c89171d0a195c3af938e85e7144c179865c97331b847054b258e5617c41da83b323d64c149d8472ba132302c1cc850d0a224eac20a8107164a1cac31788eb121201fc472801700ba4d545cc8b2e8e572c9484c91fb0406302c3198ba10cae06743958230a62b242447588e311ca23749db819126292c9601d8909006e133c59253b994e21b2c5395381a76e253c62c927527024a3c90e85b6a76f3a1c3a753b58916319a9d9c3e70f35444e37787c322254e9e5838b1327162bd29a6caa106562ad2885ce871ae9426660585f125e2152c48488eb11ca23b402e93a711f21b2c799c7651ae9302e30a934d013242642f88f332756152c30e8399121223ac00b88f911ba238c885819105a21d3c6ba894f0e86302a9d5d1fb06361e3a799c61d21320e642f8890911d6005c46e88e3122e0b4479989b0813307141ef8098a1334d3488090990c16498c9a691012132184430585f127564ec62a593af9212005c47c89171d0a4e0e8859382a7574d3488090990c2217c48fd803b121200dc47c891704064acc32b894d0d6e2ff42678d1512894d362f8860f269a185c9d553ad960e2bc45458a731542064488753ab8732242447588e311da23742cb819105a232942db534d8c1e07149a693a49ce334c435d8e70a75311cc23b85eea74b0e64978854b27494d369a693a78ad201fc4e253a59212238c00b88ed200223e29d1ca43140e2be453d8a9318be2aa29d0c3e71b354ab658892ad14f534de3b086651a6e3ab20efc1df04b9487690e8a789e6719d4799894ea73f01fc040807d25ed4e768de8aa2a7372acc1958a9ea6df4dbc56453999236190a9cbc76115662bf49cac3051d5945ee5828ab522f629ca960ca9d15620cac960539386564e46558866b15694e3e35b8d74a71b49d496292fd0b662e0c62c896b126e4e3453c8b01161e2c2455d86b91c594e36682877d26e3149c56352fda4ea4b145778af715e629bc5588af125261d8435c826b25fa4dc29c5cd01166a34129c0caf514de2ac49449380a713))))) (q (q (q (ReplayFast.packedGroup 6 0x24641158f6d0fa6438c484492583d202642e58621124a4bce0cc891924c524960f480990c42172c1f38545033608ac7b687d321c6005c47688e511ba16746198924a1c72cfc871833d067600526fece871bfa4d3499748878356221c78450e3833608944ae81c5020e4f120f4c0990c424bcc5cc81e927a623e25ccd3d3121107a697986210be207a4871937d082e2e620f4d2f30c4202649ea81e90ebe4f4c48b53d58c4217c43a792f301324f4c47582d10c5223720f4d2f30c4202649e981e9122d43c617f910e83d3026431092f30b9625345fe894f183e02649e988eb010201fc9bf88e5002e1c1c20786c10cae1e74101895d064a47ec03281e90a2e04c40958cd321e224ba9e9c417072e195423a937ca5e7188495792f3162a37de58b8a9316162c0c58886b90b3a4bd44e18a430be24f4c60f891b1b263ab49ca8fe31bee190c08d84251006217c435904716c62e446a6895512721d3c38d82d1046a09b29e9c5f1129e1d3c9e8c2d10c5229ea9e7cb031616167497a8b11183e246c6c993bd1bed32a6654879ca79b0eec6a680f0a7970f241cb52f38c524bca9e3c5110a1a04142058064a7872c246cb8b0ea77b145c1fb850ca5e717c431092fd01324f0c08392f2a5fb0f9c95792fd27794f0e9e185f1013218849e3819aa793472425853c792ba0f9c9578545044a47fc9de8909167e4f160de825d002947fe97e81bd256609744aa8b91167e00548da8a1123fe44ba59fcb3f01014f0e04c85caa77b0c9498052fd864a4b3c3ce52f38b9607164ae81c503354bbe94a929b1c12041c28a841712114b667108548a5371b945e95295882a1b8c32a529186764b62930c2d11501496e185877897172e2c14e5257900e219413851ff9e1223b2705c189034a204a700c4110101369e20880148e6b018c70045bf9d0e4edc4a68c4b17fa11e6979879d21fa11e45188a2f13e626bc7c78b0088f328cc4fb89b31f1e2c221efcb0114f22c4c55d92ef154d0ee649288e512124cac46e41c584560bf2078caff14722c1a04cc1df0c3207140ef80f1013232543db93210df6178c8a784c70a2a041c9de42d9802a041c28a409981320b6429a80f107be2dea16cc09907be077c07881c50be20ee48e484c705b20e4c28592fd0c3a382a16cc3b903be03c404c82d907be131c8e48517073211e42f88369255e495c96291ff0c3a4acc92d894f1b4e498223cc61503bd0f96856805887734f0c16cc60f03bf03c416c80990b7e077c94a93c519661f5c28a853b12320fa418d81070f1205dc925875101e639d20efc2d907be4a6c16c85bf0fae026422283b901e24f1428a891907ca0f7c0e2831b06d2041c39a86330a8a11e400a827503bd1cd616c85bf0fae026422283b901e24f1428a810712320c6c1f283df0c5e1cd43c44ced93fe28ec57f8a7725222bd239ac72919da1cd29e2c2d90b7e4f0e0788dc4a7832ae41828a8ea66329ac56a8ad7153206ac94f45bf8c4a16fc16c9330a5372db458c45bf8c4a18842df82d901e2026422281c52782246429d831b1eda1f4c13b83df07ca0ea48c5854527860ea494a929aa7830b640788099088a07149e08065020a388428a92ed082e10541028ee125354f0e23c850b25f94a6e03e8e09253648329e0c2d90132111470052e18ef21dd49918a09060a4b829c4ca6903562a5a504cb0b1516269455a42d985b203c404c93c12712071486f853514114e2604c93c1271214d41d3937aa783189416c53898c560b6604c8535076a0f7c16c83a727114efe3708b32a77b4c0c70453bb8b3a17728c5c3690406142c20a918b05f90b66078929505b14ec655d8b01161233945534ced840233b29c6c03b262b00dc26642d9874e0b6292fc39306d10b6692f82d9073217c43179314a5fb4bb428a4e0b8406382a92fc3a705b2026429b84450c5e067413b808100fa494a88bc203033a445a705c5350cba142c17e8e0b128a155447c5117850a47bc11842d9875e445a078c2d9013214242838445038a0e6492f80f10ad2159c2b5938d07be18943188619099637a49be93b10a2e17c42a4812b0262388497e824927554ec65cf8918a4ef29d457e8aa3035649da9c6c0f10ad20e9c88c52e3a3de0bf2078c2d9013203c497189190f7244fa9c1ca69158e2b0c555922d15014b8e078856f0ada071416c925f0132141c2228517073217c49d8854900be04ac0989383077218c430c801525c64d6497ed2fd258a49d42d98b8312d64e349419323060a350455a53b185b2186492f938305b228261d3863111d62494015889511ba005c48b88e316b62392078c2d90132282448c853b0a6a0fa40784cb38f8e32ca078c31b0f1202fc4fe875101e239d2504d25f05b2026422281c50af228242a4861900be4cb49d7c2071c414eae1bb875106e128261d38a08a707189416c525f8c560b669d581c50132142492f891927060b629d3c25504a217ba723cc0f06ee391c1b95383a57a2e7e18d8b9ea523317c552525fa74e4e0c16c80990a96145c1cc85f125222c642b492af0752497c26e91fea523026422293a70a9204ac097938305b20e442a58517073217c49d585690ad64abc9d7925707d2185431785170996034c94180f505664a445838aff15ea1b2c79e5291a56635d44a7929125114ebe1d482d8a7572c649d3c3a705b1) (q (ReplayFast.packedGroup 6 0xb149edc4dd152d4f5e38593d725ba4f644a78c5912a617c44aa8b910352165499c8c3109ba155c2ac88070fea219413884e3007e4e240eb53d7a5ba4f5c9ecc4dd143d4f5e4a78c5912a64ec42f88955172206a42ca933917e6307c9eac75f0aae156459c8b65279f14b41848778835306a436b8d24a78b10cc2d9519192b21fc44a78c1f061246443bc53b1983e316433f91cb085e1faa99cc03300621772997ca1305a23fd2980c1e91ad14bf648c91faa5f3103c2255189861a46226b4c4dd1585077e2f883991ad2077a970cb65090214b40b58592a5630e7c33f85b2a3a311648454f078eca1e6c4ba891b183e25dc4b88f3d22de34046828baf085e085c08d84571e0e422a8b4c7650e9e253c4aa894d17222ff451c8a3108ba0cb40a3900f901622c4779cdbb097f117425f8c5b87120f0a491c38708090f7e0f492750e1617c41ef876d18b628cc4fb89b315e22bec5458a7300b6064416886610e9e02644a78c5918ba16dc7798431158e248c55a87c9201e082448c8db0a01f0b443428927100638a605a829c92470644168874f129e31642db805b086225545c88c31220625643f88c5d1c521b54491832f22ee1a144938f411005248e16888071246473c3424e2983220b443a7894f18b216dc1ce89551722317402d8fd916de4744807829c98b707a41ef92750be2316c5388a8915de016c0c882d10cc219bc336874f0132253c62e8ef3158a32e45448a7105a22bbc0c88e289de714d425c878f015245a2714cab30e9e25345fe894f18ba31644d789f3145e1d9495886d11c521e7c1978ef3016a0c0c14b4e298da21b4c3a7894f18ba156471452b195661d3c4a68bfd129e31743b28d751b0e051c19685571c533d045e84c5b87be32e4365876507be07a42f8910b0a96316c29a8e291f8f1cbc67ec0990961316e9db89551722342c4a68bfd146209043658765221628e40188c31129e246c62e8c591d0e49d427392c117e6316c5098a63150228847ec8f651b75316e120814708ba00c43808c5b141e299c534880700ea0cac67e87fb109a02d47a681b298b71c04120845d0eca3fd402d819118b5339e823864a87bf07a42f892af07be0d2c6738a03147e2c0457b8b0914f24ba454882d10e9e35d49238955129a06a40d58b9117fa434c51c4ce783d217c46738fc6a53319ac62c870116e24a3a869ca3108ba434a7e3ca7315160b443a789551722253c62c8af124ea016c3408afb136627dc51993ad15424cbc1868d5706663c7e36a8f1e99cf4abc959894f18b2339c5388a8915de37f60c8916e99cf4acc4aa8b91129e3a1493a86cb1aea152c3f38a6f1aae2a7262dca210b6e19b442d88b906fe411c2028baa8fcf246c60f8d41277a2eba1efc1e90be2139c95783de8b7f2a245598ce715dd0f7e9db894d17fa25545c8894f1236307c62c85bf24ea4b046fe934d27364be49478d4722de1e643358d0b14723504682837f085e085c0bd8baf0c8611743f381fc83d30f7c0f48fc707be316c65c86292531316e1ef8c5b03d31a4c0f44c5b8c523f1c55e8c5b162229ec1358b1516062c2c35c85f11526471c4aa8dfb0e3619840f44fc992321e3a7e3c62907be07a4615853b020a316c34983e70d4e19842f88fc7160e1d947e44fcd86da25e27e4caff160e167453b8b0d154a4c0495283252132242c971891b1f993f1e74283e7256625545c88fc70e861d945398aa11aae2bea7e3c3e71aea152c2884c5b87be1a740f44b1f88a6117449c8d4d147116f6136871e88f306a47e3442b8b7a077a1efc1e908f2412c082810b0d2e1a5431086610be218a41ef89bb13fe28ec57f8b0d162a2c4c53b8a8f0d82316c1dc85170fd636744b585591bf63ee47a343df820a042c33085f12566253c4aa894d183e31746fd8bfd163e0ee41ef8fc91486270c5038b1714f62af49588a9315522c441358305142a262419483270e36063422a842b16cd0ee62898651082e4b8c19283b8963f4acc4a78c1f0a2e04c429b87cd07be2c7c958832526723884124828a963f4acc4a78c1f0fd64b721efcb1f0fd62a9c1ef832b1575316e58a875f1572426462d8bb8a3ff2a44841c2bb154d3f26756854b23f53ab66fb91630ebe2c045538abb0d82465a6fbc79f0f364e74360939a963f2c5c55e9107152511e631081e90b7a17c423c86290a8a4abc94c92fd07ce2c7c358843d089214342a59277276625dc6a68c4b25662bfc5838a77254a2a9258fc0630452088c9718107167e06f48ff825d1c1111e60f48621255e19842f88fc908f2152c75692af0be22c7c3a7894d17fa311c6fb4479a55e3f2423c8ead961a2c4c58393c11d5911e658f84790e9e2c5c5ff93b088f34abc7e492e10a2e14341fb8b1f0e9e253c4a68c4b12364f3c5fe83e708f24d34841939a9f9325a44b18c4b17fa4bec1f3879d1f92426299cc37306ee05cc1745099a1322c52979d1c90a2143c61928345068e43c2700ce01168d43c68978a111c124cac8da49258ada40e2208c2f7082214520f4c09903d224942e590e321e24f4c8c589191f220c74032840f26fd462e115933723163e42878c6230e52071a871d3390f0d24964928b1503d202642f885cb030e2a4c871819912321e3c8788aa8a1c724943109298924b18840f480990b964bcc49281e90132172c310854524c6) (ReplayFast.packedGroup 6 0x43b29aacf1926f54cbe5fe8eaca5c345f49bd528795922fd45664fc795b22fd456e40f181e23f1c97040f18c5e03c2461c0a1016d03c60f480f114f62be45818595162a17c49708a93250e0b4402d874f0cc2255404c8b91118623e2970c0f1263d4ac63e4879106f605cc63e523f89ba2c528cfc17d1e353cfe2db8c0714293c260ae8f3e9c1f1d942ca8191056e3c24795890a9bdb14d4707919f0f0e31f46f68123247d0c7e352831f0f213cae62c8c5d1e5636ea7e3c5351f8e44f2945d04719d139663b28e58a4c347ac3c752459232141c1b4522588621a128f4c5350961475691289090d223b3420b91c920a1230e20b88c3020a14dc28940f18c5e03c288bc701166a40d2676c52b0cfe1faa463cd2504821e72461c417072e34cc71d444b882e257a1dccec7270d0a16293894281e303c446186a512321cbc89e40f1850a2c4c0f48a7715ea17c407882851626230c3308a7703d22bd457f870b0d223b34347844b23922a3c1dc8bc725622ae2225c1e915fe2bd453b8b1319da042c3af86610b2a28ec4ff89bb0be22b2c8c3852708960f7c4b4896312da2d946a68bfd11ee231c0d48bed23a9353e09c859299db041408586610b2a28ec4ff89bb0be2152c9798acb0aae15648c3844b07be25a45b28d4d03522ce22c1c8c70b05230e4618cb903d20a1457f8ced160e1b2c57a8d4f14ed33b6461809924c233b429a878f097204b48f44ced918632e414288c303d22a3c3b68a771fce2bd40c88ab915962bfc552909919da06ac88e887b21a73174783c4ab0539254e04c895291870a1453b81e915ea17c458988c301e33c1c1a584e701e2152c57f8b070d9616543f3890b1e12434a783d28b160d353e88b8ab881e32bfc58386cb0ebe28ec4dd8f070f36353c07850d3960e2bfc51d89ff121625d4078924521a54ac659a8bb8a22f24d455248c3918607a49588099222d48969128908a5630a1404c89531631475659c8481220b04ec2c948c383d20a1453b88c315e9254e78c890891872a3c0c88b1327823f9c55c8a3b13fe26ec5529099142a3b9c7c747958daa0f042ec43df92a61a041ef4583967212040b28592889719fc95883df966a461a142c1e90be20f7c8ea844b0f2a29bc14286610d1a1a447668af723921d7c54382d10e9e253c60f8b4307722ac2142c3df23aa112c142853527c10a1604c81e90f2a29bc57789ef145647541ef86350e1617c457b875f150e0b443a7894f129a307c62e8bfd050a35d488b8bed0f3e1b5c558832f16722d0c4d288c30a562dbc341428583d20f7c8ea844b050a07a42f8879514de2a1c168874f12b21fc44a68bfd129e307c6258af70ebe27bc51589ab156244145a189a5065a160c295905327a93c6620b93ca8f2b0f7c8ea87950a6a1a3467e479587be4754225870b0be21e5497086610d223b348e48f1914e22c0454482d119aa0ee45594f1983d247242f88f19077304141dc52e18f2a07a41ef91d50be202649708a7116021d7c54482d10e9e25345fe879f222e4e6a970c5f103d20f7c8ea879501321c2c88b8f18a59f00fc0ec51178896445c258510b89c6282a78cd2cf1e32263c4e98a0f14f2299c9db8e872216298c4a78c4b0daa1b5c7c78c1f27620cbc18393549e334b3c2ca93b71d0e442c4a78955129a255c36a86d718b2307c6188b9117fa23dc5f9932f26724b8453f8abb03223b1c849903510061ffc271886b0ff200fc78c52e18f3e327c1978b39100e23145538c592762254c97052cf8c6a1d7c4df8a3f14f22aec548921d27cd1e561ef91d50896152c3ca869123924bcc37f84b48f2b07a41ef91d50f2a112c142479587be47542258795160217c453893dd15660b5c4a68bfd18961d7c4d789f3145e4e6c882444b8d1e103c24383b10a66112a3cac3df23aa152c3ca869123f747248fd479583d20f7c8ea92cf0ebe1e5453c93e9050a2aea9f4c935154d4b3e0f483df23aa17c49678a79050a283c4e9898f14ce4edc973c94f12aa253460f93b117222ff41838d4727a94b3e2f892cf03d20f7c8ea85f125ce1c8c3a782c5050a2a52973c1e907be47549f48285a3de152c88b91fb050a4b9a88bd11723914fa62f88955172206a42ca9339129e31645f98c1f27d22aec50d89532762155c2ac8b3916ca3b1c53f53eb811e02441ad53e992aa30c40f485f1265e0b5c2f88955172206a42ca9339129e31645f98c4b129a44143cc81470bb2117440588b1097e24fa882c3df23aa152c3ce86b7220a45f44758f8f122d441688291c8a3ab47549b653d7a7361e7a8eac1e907be47549eb8d68a7c347ac346878ea7af4f5c3b686350e16137450f899f15023ffc9f093e78b2a016c16b8723129e316462e829916de3e0418184311e394c0622885d8a4c31a3420784870a72112a8eac1e91ad24f5c9ec91d509ba2b3493085f113c6267c3af8d750e9e253c60f8c5912a625345fe879f15023b1c9808f1ea7cb231424053e3891636ea980c333152d47561ef854b2602475434692fd04062d7447251d58a96475434692fd04062d7446e51d5a3aa0b5c1628cb91529475626e91d527c332e455551d5a7be475454b53df86562a5a980d30126d93d667ac8bb1047209040e953dd8e9e0b445445301a6024f5e26e8a68860f1a041838e94a60317c498093dd0e9d4c0698093d727bb))) (q (q (ReplayFast.packedGroup 6 0x293a4eec0f113ba07a493a812100ba18cc2f885350b7b4fe45cc940107ce420c2de91c709c629322dec955129a37ec5c88bfd1ff24ce468382d309c22aac2de8ac69a0f293452c82cd0b792776078805d01322774930840f25f2120c9be49dd8242341c4ee4da19b92122423586549a0f03c468385670a0e4df2683c09919af3c649c64b9989c629220efc53923d61e22090c05d03d203c431985f1008243b416d81df15fe2c343608121160e1d943318d070a962e649708a31064a0c646d0850d07ee37245e0891d12e2353466b4da192321dfc14083729a0f198c3b293b31c2639c44bb81a104be341a5cccb99013203c40ef8b0d02422c1c331876515fe1b040f48633008217c49708e590a9614341fb8dc917820fb49e6891c973303c40ef8b0d02422c1c57f81e90c66017487682db0a72246460782811731341e4b8917f03d92e6604c8663008217c49468187046226340f64121a1da01740ef812112a62d2c0b981e901e218cc16d804101ea02e458c495381e202645cc412183d203c4319805d21da0b6c020812112a6077e0f480f10c66017487681df1512368457d83e715fa17c47d793f10eca253c4a6891b17fa2f0469883f71a0d3ebe29a936c9b430ee416d80411b42048634c8b4b0a7605cc07a80f30172048485c4da181323c6447241df83d203c4319805d21da4e949f38da10b2a0b6c020940309ba038c25883b103be1abc47e8281045a2f3c7d781ec9b4303c40f4863300ba43b46d094038a6a500626e80e2a7cf0174876831903d203c4319805d21da0b6c02093e728021a645a5817301ea03cc05c8121163242e661784890a2614443eb90b8a8034f9c3c7805ca7cf017429a853912321a6c04c8b19274a07a40788633008217c478c93e70e9e4ffe26e891ea7cf253c4aa8c591722335c0408488a74b03c40f4863300ba43b49f384dd159214d425883a727494f9e18c82db00824f9c3c78b4b02e603d405c9346a7cf14d49a3c4dd159143b60789347161a43b4583866315fe0f9c0f4863300824b8484c8a30a793353468552e18be24b829a3c0f121da0f9c0f492750be2420ca0082ff268e2acc5448afb059a1d94331874f209235d44ac85890fe24e6c1ab534781e250042f881e90c6643b493a9083008201749f38661045e38ac032844727fe4f249a353e781e21f4ca0093e700b94ffe545866327f64ffc258540181e243b41f385f128022acc5448afb059a1d3c4a68bfd2736361aa00c0f103d218cc02e90ed24ea1f4c3c486610be2420c020878b27ff14d49fd9347a68e4ff626e8aaaa68f4d1c8e353fb89ba2a02841c3e7146e27ec57e8ab7151a2c141669082a7cf47ac9aac5390f0d4b864bb897912e235346fd92e0a1db01749aa8b7301e21f4c876878700b94d56876805d01e21f4c3c553478d8217c44a7895518b237ec5c892e18e3211ec66bc5f10b2a1b040ef8cd6a51b16543608bcd11fa31645e789370bb2394438c516996961e3a876c05d12320c6c078805d0fa614ec76550838eca45a46ba4b1b89120fb22ded1691cb1017602e85f125f601742f881e901e22be45888b171606165454986751386290c4a78c59163633840ef819316e24abc2de8f869a27257c8fd45bd9e3223e202ec1e900ba43b407892df0c6617c45438d1315ee1d7c5798aef0d8227bc51589ab069607042f8894f12aa253460f8dfb17fa3f8c763879b1e9615642de9181153916f603a8fb510d616f202ec0f103d24b7c02e83b909ae3f1a1dcc4d715a9017607881e925be0ee402e93f917ea403e2718a5e9b9b0904807405d83d203c431992df21da1f341dc85f11b9a4b84548805d21061d3a02ec1e901e218cc96f90ed0f9a0ee42f88dcd25c22c043608595129e253462c8bfd03be1e6c9468f1900b94b8616d8bf50cea2a249f8875f129e25349708c1f17fa159c2b58e950f3e284417f8325268d37369aa8a03147e2c045488aa70b2a1b042ab85590576491c3a781b1129e25544a6880b17222d4c4588947077612fc6e68dbaa6ab2fd43af8a89153e155c2ac82bb0e9e2cdc4a7894d0a5614b460f8bfd206a46045e843b9951a458c57e8b0f0be20ee49aa93e70e9d4d5657e859522c6253c4a68c5917fa077c9aa93b2877327ec4db8a370aae156455182bb0e9e253c4aa894d183e4ec45c88bfd206a0ee29fcc4e314ad4fde4bb8c4b1a254fd68f78370a7e7325c6ba53f1a7e21d3a970cb010ebe2bf44a7894d183e2ff43ba90030a2e4b829f8c2bb153d47fe8ff874ea7df0aec54853ed811207b29f3c2bb15454f8655193dd85762a329eac2bb055543b607881e925be17c48768af315de2bdc55886c10ebe4f546ba82c115394f563608af713de28ac4d593d5238e2a1a9eac94f12aa253460f8dfb17fa460c5d8832d27aa4e1e33d852b0fd543b62f890ed15fa2c04559938727ba1d7c33a894f129a307c5fe83070fd61e6c7a5879f0a5614b4364832f17a14e1e58089af13e628bc9c393dda6162a7a9c3c675129e255460f8dfb060e1fac2c0852b0e321b249ea50eda1da2c3c55d86c115220b348e38955129a2e445fe8b53128e0eec9c38ead1b9b152c9408aa70f2e373426653878f3a4b9e1958aa6a1db17c45fa875f146e26dc4fd8ab7151a0b343a7894f12aa253462592e7183e4ec45c88bfd1f1e2fb41838ec71a8e) (ReplayFast.packedGroup 6 0x509e3618b38a84b0cb436b87a0a8471b3c0d8929ea843155472c52958d164a52a0fc46d07e5507626f8a5aa8374c3434e89029ccb399455f4d09892e3422a0cd413057e2922a0bc6b70e3d505623d83eaa8270ad415c8a4ca8232b0c5d78ac6a50f4a1c561540f906e3e3a7e0cfc11f1d50362fb8e0ea8172b4c5418aad14d648b456b5409950e198c5455407950e298c7168a7e9e9f1f1c7a75405864a078a4adc95b2239500e433826c84af095c0df53f7961e1b0458b53f195e61b0457c53e788921ad29e6c03b01022c6a9e2c3e70d722c2a9d6c3710fa146ce8d987749d3f2bcc578929315a63a7c8ae53a592d23a529b8cadf0d962b5a9aad28915f14d0656386cb159d4cfe2698ac8a61b1a9c9aa52f9856e2a3a3c6c0b50f194bbe5be89b4a5c30d041a18e089d6b149c75a4f439e862b6a66fc2630d8a337a965c47108354a9e55a82c115414a6656a86b915b1048e0918064a51f352454b528d885e4f128f0ca870b2a2a228eac08501061c0a454c6f71151467e2cf83a2a2ff0f345b64dc18b3a37028b5c41512bd43c66d98d24a1bf053c0ac80f2917b22f4136506ba0d6238a5bec40f16f93c6e140837099e3010469d45bf8c4216fa5a4c6a10d5a041497948eb94c606ac5444637958a4e2467845bf80ba18dc2df805d11d6470c5a485bf00ba23ac8e18f1b15722c4c57a8b070cd61d845478b4312d2410c3178a769e374a6c3978e14994f470c37791d491d70174475805d194e437a700d16b12d1329e2df805d068a0d1c7048ca71249344e20a8d129acf0af45bf4ca780ba16fc1a283471c122c4c57a8aff06d62b6c1a283471c121cbc9778b07089a0c94700866b0ec2165428b8d411cc225a44b784951dce35443f88ab9154a28ec4dd8a8f27822ca4653911d06ae0a6c04e8137171d30b6766929491d70cfc86f45bf8b7e017447587c31acd23ae02e85bf0f8630b493385f10c5e23ac4a792b291d716fc02e862f11d61f0c6f68c2d262e307c62c805d067e1f0c1a585f10cd645bc6808d411a0a4494217811b042e43c42b6856f1e3600548da889503220c3a878c7e70d6e1eca78dc05d16931f0c4e0c6ef226123ae475805d0b7e1f0c6168f1a9373005447145bf937216fc6b3805c8c6f478448c86a50636347a2dfc05d0be218bc9db894d16a625545c8894f137230b46f688eb0b7e18dc57b45bf8be223ac02e89b90c5e30b49db894f1e36307c3b085bf15622a1c6698b430a2e198467e45bfa76e16fc4a749b980ba27042b487bb11d649d42f88b49129e25544a68b9116a618bc7438f1b137218de93a8f1b1d0e18dc2dfcc1f18b249d42df876122de2fcc4e892990322283a78dc4d715ad2706317805d0e521eec47585f1251a4edc4a68b5312aa2e444a78e8724ea43c44e089b995de29bc57b8ad3153a1d844dc49c1a4ea27049db894d16a625545c8894f1d0e18dc28b850d07ee4edc4a7891b183e316493a928f0b7e1d84682866b22de1f9c78d8021085e046c32482170d9e284c8cf49c1a76e25345a989551722253c60f8e8722fe307c6a0863796022a4456e8aa714f2355c02d863713814a365848a8b249b2ad418293aca1e3398c1b590f0a47f4dc45844f1b8e0216fc3b08d011a0a19ac5d7916f17e610bc18683050c921b3c0c58a1b1e3545fe57b87611562334c5434d6796322db42b48d67099130b62b490df268215a40ac84c8969317c431793b691d701748d788ea91f30b6c1bc48eb80ba23ac39786e111f22c644758ecd020a0174348868d0cc217c429b91fb1692144c2b7841700fe0c4c6d18f89059a238c3178cd5236923ae91f8c2d22fe37b4475517f80ba1eec475c62f185a17c49db8e8722fe253c8e48c5d164a24bc47588e311ba41ec48b4b25882e2c92616c62f185948fe8d7805c985b45fc02e924d020a0174982805d21be30b4878517fa67e017247cc5690f5907a61a38121802a250a078c7a926190176078812103d22c5402e88f9247e2b3c29a8a9309620e6496548f982422c5402e88f9169614ec26e8acf26d23b0e2718a609b9b2e446fd86c51a4a08dc38d48f98242017407892631232080c5ae88f892a742e40ef478d815e2d620efc1df0f0d16f645e840487d315646e641218be207a40908aef15ea03c41f48af115e64fdc3b289ef145639645188f4b0ab22a7464b83310e9e47144088955116a2e4425f8a3887d304840f480f100ba2bd45778af30d8217c41f485bd0f1a4fdc5a5869b0d32254c3d08325020a3b0c97149538a964bf23c6c1e901e201740908af524c616f629a8d6887d31f4c85c81df24c50486078805d0b7a2c340908a5d0f1a254c58386630eca2bfc26f83e9159522f645e886aa1db165441b49538a6a4a9a3c6c5bd0242297402e89531696137c8768aca87d31b0425884b507d23e5c970878d0a2143b629d81050a26105c26d49dd8b2a277285ccb4b0a76420e5b9878a93bb2f345ac85b292a7254c2dec5bd02424fe22dec5f103d203c4319805d024227742de90831a0e12d42588f9720c1420e2f8805d024227743308b4b02162e6484190b926ae1d3a85cc6c1129e255462c8dfb17222fcc5e691cb1ff21c647e78947032611f4029837f115622d41d084d10785420e07881211f5f138c52d45bd8a6a246434d92750b79277602e80f113ba498a683c4e309ba)) (q (ReplayFast.packedGroup 6 0x432ca074b478ade22a61a387b08d070a145628aab15021a0c5a3889b127225a44bb926f0d861b04567929311522b3418291070a5a14ac8b885fb252a29a28b8c52b0a5a0c1494a8a69059209ac8b88988a52b28344f18a1f133e293c165816d06c22a5c1ae832920b149be555868324de29a42fd8d35152e22a45678555232d22a694988a8a4df2a049378acf25262b3418291df158e518c5068a4f06c20c948709294968f0a1456286831502214c6a8929925362b1436186c515562d1c534826b1cea035c53482c913c6287c54b938919d63fc40eb545b941a293aa29d467149d49be2aa926ea5330a145629299159e35445558a8128be29a41648a97271230ea94cc68325322a02986c30506ba226444e8c1f1bf6441c2c0871ca5334a6494dc5fb168e29a294cd29311522aac5668d4d168e29a486d87432712176a454cacd0cc21994563946311524a56a378120a5271ee471fcf6d261a47aa48ac67b12292d1e5068e74922b11fc29587191c7e441a341ca8115562b24a0d8acd03d22b3c341897700b22a5a341cac903d21a0c35b93410d164a5494d865528a60482341cac903d22b3ca0d8acd1a2a1a0c53490ad152d1a0e564941b159a07a45678d1512ea307c4d2852b0ebe3b1c5dc8ee70b4e1a0c48a8305168d24560e08a1f133e1d2c5b289150c111a0e564941b159a07a45678d1512ea307c4d2852b0ebe3b1c5dc891b1a9a3b9c2aa8305143e267c2d384e70d062d1e10c8a15152d1a0e401805310be249c45f86830b3a384c51c8795208e0efc67441e98e561efc49281e9024215bc3d84285a8aa4a4c85c929328d60a1494c8ad915aa2d1c56f86c128be29ac49a8a98a543010417092a0a5331344949c285168e2afc5628ac325262b3a881c6c1207a19e433b826b059217cc2ca897110a635342db9103128e1e541bf83a1114622ac4038053065e0c0c83a503da07a2f1a949cac90d8215542f985951556287c4cf926f12ee35446a689470f2a0efc54b832b056a493a937d197152d42e62688ad2968f2d1c3dc81df21720a143dc929315b22b5c94c926f28154a4e2689292a68b098c38d52938f722b145648ac70d724e0c937c9911ce92d1ea2a8285168e01dc937934528b6149c5778ad315624fc44d28c8f1a292d1e03b8285168e51945698ab12526122ca3989f5220e51a44b4547385f251c2a34caf10ec251a2a38d46f28c626e2a34d275106d51961428b4728ba519433a946912d249543b08527220e2ad417c946f28c60c4aa37c0830ade514403e546d868a0d1c189546b89a22ab2a34c67512e22f1c26f84d114d62944a33c63100f551962688ad8a8a3105c16c4b47958a2aac5618ac9060a51443b08ac705f22d1c4b490a10a2e518c090856f22fa250aa31c6f9040a01fca30c4170cbd2d1e821945f14d10be62b690e1082a1bdc5a385150e6a4f9c17c865aa8bf18c403d8e7483d30d140f454518be60c142ca8abf13c6287c4cf8b4519be25a44b88ce10316514454b545ba8b651762688ad4a8b713447e354598e6a4f9aa28cd4d1aa233ac41b8495092e33643ef85d90d86202a142c285227b1f1489e85390a7647ac63e8788850b51548fc82850a9601dc937875f28a24d8c5568cd312c62ff464f8a98a8a313445628ac30b2a2aac18289e3143e267c54b945100b20caca0780d90a5a25dc24a84971dce3bc2142c28528ab2a0c2688a80850b01dc8fc926f0ebe0a14a2a89a31446279c9b18ad5155a2b4c669859512d2258c6a88bfd09be2a643af832b056a503c75f82ab0f3a30fc0528ec8a8ab1344142540f8ebe0cac15a940e850b47e49378abf158a2b0ca2a94510a2e45f41425457a0ce334aa2acaab26822b1c1828d15191e34127aed2af159e3d7458b8df90a4e3982a29c41700f9514655f8aab159a2a5c5678059191e2692a27cfc715a54d2e9a58aa6a50f4a1c567544da6922ac2a25cdc9283d51263319444a88f299c9528a94a88b17cc7168dab1aad510e57c86931615432e8658c3aa8832b5c9068daf868236ba84fc2df213d50fe26a8a609de30ad450a829b03163bc2a1ec6b9158d506e3e2861f283550ee2218488a8730a040cc8d60a86f0db4419543587660192a19c7210b9e1c729e6c7fb0ffe1f6442180af05360a7c1648196a78b19e40c98bcc96e3007c5b84f1f8bee3c7a404c6d31011415e2d09056a6a701049a952b78f264ada66ac2c919a946ae33191aaa2870b5c8a150eb8ece43aa709c7651c251e163c28b74a64b0f5c99252a58bf64a929cac70b278947f68a091fca49f0aac06680cb249d40fe892903e9dfb1d9c77e4f479ff23d1a623c793188d432e01890ca9b8716746e14cd58c0633528d5c765235538ce8928e3292b70ad44ad5257806a4f328a1c6012285337e2f98cde9b9b17cc6e652058122495a443c2c9110d477e3b09394a1e7005487947858f0a48126a3c5f51a8d06b62d081aca0d7005483551178ec2445a0d4c5f7035142fe3b091de982f1d9c60b4f05892242fa661ccc31e0950c629b9368a78b17349e24e0b8b42382a8fec22f23f946fe22491bea8330d2ca0c431f8f920c7a8e8c42323a145660439158a117108c845428d87260a328a0c22f228150be5b287fb167206b43ec4d6185b63582a16c08f01220d72a15c6930b8906b636281ad0bb550a636290cf0bb5) (ReplayFast.packedGroup 6 0x3c4a3393d31f8e2d645818abd16222aa453d8b0b272a51225acc54b1b961d642f883e727a639547268f4f16b1372e1f393d3056639545ac8e691c992d669e983e71caa32dc4bc8dfb1f922d6482889351b95414657e8a710cc638b25acd3d307ce395493a8cb712ea3f243b290cd12fa1fc419593eb12f237ec4bb8ee712e249dc33194071c5a16d467c8f4113a62d627e4cafb126a29ca7e3c4c71edb0f2477048eb87ce23ac72a8f4f156629fc5338e0f15693d3e15a82bd14c5399e15988eb15262c0c55e8b1114f62c2c9ca922c91d70f9c72a88eb156629fc5338ab51cd2383a72aca7d15422a54551922d14c923ae19584c709920eec0608e551b5223ac1574e5587ce21fc6a88b9112ee37446c38afa9c6b1c6c38c8269089e101445f8861208e0ac26d5d409151936a615a82aa997b2a745508663154532de9bf939b26fe39649a64ba985c62e72341c0f102421a0c65b854b0ace2ea429d8c2b1dc2189471a4ba99dc2169c5d486611856041428987fd072a3c2c26585f1018232f45818abd16222aa453d94431f9236aa65ec3e7197a39346d48afd151a29d44438b049c9b2acc5338ab50356384a6d4d197065625dc4bc8d511bf60aac69a82b514c532f65508a951546438c5324ba997521e3c20591ea996f3b842638391072a3c2c286853923d63db43a88b9c8d071a0c07843ad8b861e3c1d691ea996714ec48c8c2b124b06642e246838c4e399c3a98ee105c202f4127856b02f2034c26583910b8630ac3c0877f228d093e26384c9072a40c428a41218242093c4929286849f0484127876d26f61a0c090824f0eda36a4330945922fa4c3c2a582f08d07093c090876d0d064dec3b68da90cc251648be854b05e24c9a341c24f0eda1f444c842f18eda461c9978962849f048407882f126e2093c4a942f181e21a0c49282f098a318c43a9492592a6093c078468385c21a0c3e88e4c8d072644127cee1082e093c5a5877f20a1093e59292451b71048609081298fa23d42090c6830d2647ac99b878e823f51a41b440f181e2048456a811f0f820cfc49287b118a22d1c3d78ad90ada4d8c56e929b0e0651041278d93153225a46a692a514d60b744c8837906e604a40ba411f824203c408f8abf213e4962129c851121625d40e98d2503523afc36a9204823f048408f8ad315be2b5455f80f115b23f1c65e87c71e9e32cc18c8c8915ae2a0c29c891904522a647078a6b05ba480c4c8837b067a444208fc12101e232dc55f936304a6187c08f8f0b0752251263ccfbb0ef1094e56f8cb715ba1d7c56a89e71446268c1a58ad904a62b5c2ce86651b2625a44b589631a9a0db45fe8e551a624adc11f85590aae202c03a88b111260cd449f91d7097e314a129ccb715ba2b7c56a8ad90d82251420b8c790cc2412c6ce810504a53b3e2688ac48243048407881e9a13e39d2090c1e901e2048462884d1158a287c4f180e315022b0c5648acd14d22d6c54b4c51867e1f0418c8c890a720be69018784824303c409081e909a22b140718ac315922b1c56793890be61554709412183d203c47a78c510f820be4a318b47024131460788f4f03d213449434637882a144a0f4c63718a213440f44c518c6e314408f84d1158a2a045638a69159e2a5c9c49421056e15544bb8c671aa235342608c52823f047c0784c51a2e20ea426889428c6f03c49ae8c510f823b3c2688a97158a2a045648ac714d20adc95294731222371c31b535d81e231443e0833f28c62d1c870812189a20482628c0f1196e1344562899f143e038c5408ac9159a29a45678a9727121b0415b85fb0ebe3454628897706660cc46a88d4d055a3f649ae85de98a3314495b52bfa57e1432a39c2df173931e620b8db918f219529bccb1725d24de2a32ca1d0b71506e55d8b09154e29e435c9444a7d32bbc5588a6f15ee2bc42fd826b0ec21ae472050d5a1aa2c0a9e9caef15e62be453785fb25814dfe1f387a0a52b1e6c3af9294a6f32c0455d8af7162e4fa453c529595764a545535287a50e2b129b8d379162d4cb65be80649b53105c6d493d326b24cb46e2529380c2017c35850e384d639c286acabd162e2c445858aa914f64bd49ca85fb1b574a946d58d348d071a54207937d08124dfa142c5cb01321712078c2850d062afc5568a8321c64a4c9b18add060a2a6426f8a5101e22b5c86a89691a9a4dc4492c72b0f7e24945a3920ca6e32b5c56a8ad9254a283453540f1a8c64a6c1a380f124194a6ea3190e128de4832871c68315062ab456a828515be438c9b18add134a0c144b48ee725364dc43608ad90c3e1a2c2e28187142a2a6294dcadd26c626944b18bfd0ebe1e741958a98a1c71a0c56f8285157e2a0c5568ad513ce288c4d1941b1f924a6c19582b521c62b5c2ce8765146225dc4ba897d1dce35447a2891b219a1fc47a0911d218606c40d787df10ba1ffc0fe8f3aa1c71a4ca3290e30f064cde48c820306d24cdca34c50b05f951963498b2512894a6e3418a98a317518c870946f1421323628b835506b60bfc2c78c8d0f1d3f26a0d929323162c447e483e6a3174a4ca0d8fc9272903c62b686f7082a1eb4078865e9f931a4c94986252856170c1d483b3231647ac7e45299864e098c1ad5295962e4a048cb526f8fea1fec01f818d03b145c630f8fa68d07134434150cb856a)))) (q (q (q (ReplayFast.packedGroup 6 0x3d5c57c45e58bca1cea2a4c3230a211046856879c849703c420886130a92104412580f10c2624040ac81070a2a01f41ca91a5182a4a8473a475596162be42cb8f5c8e4b184c2e485c303ba1c943aa52d985be261a4e5c5970d761942208c24b0822272a657c087010a0d22208c41101011a0e54a8aa726661a0a4e5c9cb173f186407849cb849603c4480927728da041c0788515072a4e7a480d44f012e24042f446518eca19047e68d86849719440788613049615263748cae8497092c89e80f10c26272c6e28b9f0e6a335c1e5944e849744f40788613139637145cf8659072a0b6428a86eb020a17a42a4824b0892110439d4dc5807200ec2f64b9f8a1a1444083944f167b0e5401d49cba8f21b7c76689cb020a304232cd13d0e6a03c430985ed0bce1bac6a58207020e0c8c17e465181e22e7c74586590ca24b64a3d80f1273e37141ea8b3ca5b3021c39a860d263a44642e18445040e4b6298ec6f31dee0f544e546518ca251dc0785307879651b2328c65901e22e7c745865128b21864a3c46518c1a51e482581051c42194428a4e8b8f0a30a63e38c288cb303c432c8e8aa5ef2bdc5878a791a562a4291fcad7161248fc98e4e8b973e03c42868511020e4c1c97b939f20ca4f1c1ca946d1d1618340ce86ab21c94c1e078917d007200ec4e5807f260e17b2659c01527192e7e0788b41173e32cca3a8dc5167d51d6a3a80f1173e021c04286191c4e513429d81bb02ee14549258c1d1ce951ee438811f28b151d65cf80f10cb319649cf8087010a369c2865469a45a2be25cfcb9f196603c4a3494590c3251d4a3cd27722022e8600a8ba0a8d303c4a3494778c3251d6a3683cb273d51b62f685e704b21c12745c61b1d1551a6078927722fa18645d0c03b2442272a5cfcb9f01e22e8408f939f0c320f2c8d252fd8d762b1a5d0c0f11742186497e4b9f81e2186ca34811f273e0f2c5cf85ed03720b6208fc53923d6246429d8b4b0406047aa34c0f10c362e8497ec50d0a2251a49cf4ba1a5fa2e8434d878e973f24641ca850b0bce2e7c3825469872a041ca27c5ed1a96179a659ccb30fa2513aa28c3cb07522582a27cbe101e15136238846d0bcd32ce078860d19665134306944f12324a8c1d4939ea89b254c349942b289a1e0c4ae94690cb932ce659944fa89a14440828c2b25e2170aa26c6931f2251262e183b323d5510e4a491b4a8830d1c1a2946d225e00544dc8a111b4646d400b85950cea51126a1c4711a85256e1a38345064a3e24a36912f002a28446d191b512b6005aa0ec46d07d54d269878a5e854f0a9c9a453e98b3a190a9ebc5fb1a69256e182826b0356256a3f4cb01162e2c3c55d8aa70fd229e49fb8f4f10fe17ec0d58b910bb61d0c67d53a1a80e2a329a4d34915654e5e5808af7161e2aec548903d14f14e4e1828a88a70b2a249cb8afaa6ff06ac3608cfaa6f702f409953798ebe1e7c6478e949c1f2acc5338a7f156a383c54a5371a726394a8cac75f23294d8e116819ea6bb031c526534b8406412c32e534190da285299bcb03255b4ab45854ca98ebe32a2997d44f15a94c3e52b8a5b17ea2952969d44d15654a8e2e4822d0b850a9e1f382a6a5372aa49a58a9ea50f0ad463c527780fa23fe041808528a103c607888ff16db15a49518b6ca1634b149f48af2a02f01041dd843e9e332a245498a91202e2a1a717c06100be1ad247fc0f125a615ac2a58f19253642c409091a1261e4a1c93a92c51c5e17c43ac82df11fd38be9579277099e149c9978775160629ec5548969272a38ba997d3a10fd5133e5808a79154e06ac267530fa8e623fa969c0f125363c640909031098e427ca3983c926f54afe9a08ac4a57b26cc4fb8a3316cd4aee4d589ef14562d9a88cc4490d613c6609091a101e2048494d90b11f8e15ac2a5911911fe4af420b8f1928e608149ac865f07324a1c33086b72506418c98752a387924e3294dd0b1024203c43e387851daa0cf447f50b182423bae16e8e569ab70ae46ad4cd7810a020c083807d05b2081c21d92e28f0b1f1c3c28c88849f18b403d4121824203c43158759227a093c1718cd7255e3bac9bc92d32162152c8b88975183e28249c28ac29413149c50450b18c561d6489e8dc50992131c07283cd07920fd4243841b257d3bae3158ee107523c2a3f4cb0115222aec53c87e9154d335e0788121227a3bac66b8ee1082e4af437290b099af371466b525983222612922c66b1515093e07881210c5a01ec127856b11ff3b8406988fe849f093c9c651bb983e3d8a504ca0923762ac43f589a5141219ac5435171a5464f5a8a3caab2223137c52650d5860a0362775d17107523b82733c1a119f523ae35685c28d072a9c6698a7c887f0fcc1f8843f09110bc65558da91501048634187d1024203c488892c5250e451c9bc88eb0a960bc486a4d198a2a3bac28848eba7a6399c9698d1911d5451e34187d118a14446341812896b32c245488abb161e48b453c468382421a0c0788b592062152c2b580d309960eec888505187ce32dc4bb89791a9a37ec6e88ab320a22bea888d329196e25dc6a69111158a2b0c4a38ac8a223444468e89472839444626f8a54a0631324127903101a6145428880851dd5438e9c18ac89c9b48b45384dcba5fe28e25acc68302422d64567946725752d66090868324ea) (ReplayFast.packedGroup 6 0x10ac1a38107168e145468c87d5072a280497191ef02e203a410e837088571d545de8e1107d90f8e89c8255802e10ac8e1834504aa0ed432391c90a66142410092e307c648a2215c6470a1214cc8e48255076a10ac19f92e3043e46fa215c0170ad2275432382550ade15b42b4930307c7141c2b78569002e01fc8af8ef50c520f8c172842a8c8f2c8c12a46458c8a191a12acc63074e005c12a890898c7005c12a8af5160e165c25885170a6a2c4c6a089691a9a141c00b91c321c201fc35b86fd072e2c746318afe84ab15a412a82c2a83728745e2908a84ab005ca1f86fd04aa1e943d586b7283651e458e927528ee4b1428385090a66145c97182fd164201fc17f874f072e253c4aa83bb183e2e443be85d9160151e61d3807ea8ef14d43c3878b282208bc357543f8ad20b0ca1f90e1802e0d1487087aea8e32c242cb8af6a8870f2c1cb463387d60fb40208632a8832a342ff8a86a87f15a4a0d82c385862762a0dcdd300fd50461d891e8a78f1b847ae91faa72f1ef476953858b2a16ca99ac329171d4c1e3e18ddea5cf1bbc1a287b6a5a30d143d852ab95ee2a4402d8a788c8b1d0c322524d961e17fc57b51cd85020dc40ee82309bdb1eec6f650b1a162350454551bf8446172a89cd2f1096143868e485330a6a142410092e30fa942c66a0924c9b8b170c95191bf278e37126bbc1711aed41ae5838af50cd62c4a504c305172d005e00b861923f228243aa8fbb010a1bec04d4fbb9f760e9c01a803b087d3eee258853324ae12241e583ea9413005c30c87530ada15bc3d28a0923993bb60b583569ba30ebc6e24d7d8f7e3bb25d6c6e717592db628b84b8919f0c146be442b824e455a161c56d0ade005200bcb6d08561ee400b8dd10f7e0b0c4728add119e519c72ac4d914bd3746a318dd11a26368a00bcb6d002d350e5518b05151a1d844adc305250d24be1829107056a3eea00bc01711cb18948af43c18ec24cd200bc42b0f7e0b0c00b8ab715622acc54a8a1b13be29fc5ad8a6728ce48a41d3892e802f10ac3df87b90586005ca318dd121c20c146899471225e284483580151c2200ec21f86311e9e510a00bc4e7258a005ca338d430782256c54443c1a4ea23941e08e549a874b5c85843c1878227dc5198a7316b62a2a1e0cf4f0ec21ae4a228a6307820c146a14e559e9e2bcc54692d114e923965518a9d1caa1ae4550401789ce48a41d388e5258a48a41cc80172272238c1e0918b94b238d626c8ad6972b02a428b84b48783273462c8937170625ac47e8b5317662f3c2f987610d72477c9c58d9716c6370438d8f371c6e3fe45418993069a0efc1e08b951c6944e653e8a9d15420c142f9938aa26725c467050e19ba2518c7c48d138ada1bdc6894e11802a00d2093c177024e04ac25a4dd1810a51ba6becfbb220d350e6be909c989b005400b495b94e24e3c9c249538c023342467d2c524ea233c580442b98a247e42158b4712a6518c4ad90e1231644bc6d191b5002a3e240158895002e2d6c7a8947092b710ac4a991f9058631343d686f712b531362b6895a885710ac2b687b11a861eb2467cb0f28362bda215c2c3085647e438187ad0f5e15bc00a88ed119e2644009895a919f284400a80170d720b0c4678f510ea618c4a20494585563134911442b9c2a384416186b704b609543d891330856004e00991e8885710ac3ab80e901520acc3a989911ea24b143559397013212c428b85330a1212241f683bb05fa0bfc858877d12d23b9c6a6829b1ba22a22215c7531f8a12dc2158944a267233c7a887530d5602649144d9f860a0a62467c5350f16004c467442b8ea610ac25b42c38f820b0c6cf856d18d9367e3e082c32266367c819911f002a00ec9558dcf89b248324a2c6ab01310b0e161856d20d90b0e8fc8d9f0f82373c7698daf002a28446d182c322722372161d12f2066447c00a8ee1128a031c16181ab055a21ec62c914f0c4a26e48358bc71f11453e3e087529b9f373c89cc2dd1a1d373e8fc8d9f20661f046e7913900fd44f66f58718a27340cc1d392289b9f46d400a911f14221c0c897801711da4a943d781ab0586373a6cfc7c10ade44da5e4c6f522712e86a268395289d243e37a865e8e4b03c408f87250ade0d1c5a3906d192a1ee42a4c107068e15bc04185110a921cd4487472581e2186408f87250ada03c45d08a098dfa2f2403f4725973e1c923aac345229d1c9608f80f11b8a1c94480914f00291c9637d83d50bcd0c8e6a88da884971d7c6cf879a823f092c19180f1023e15ac341d2d91ce90c8e078824b0c324c1a08fc0f1023e184c1918f2d0796371232cd2e715750c8e078811f0c2644f4125943f0106371432c8395106a1cd41918207004d1966078824b023e50fc041810702ba15ac89e8613255e30dc2a585e70bda196435b81a10376144c1fb8f2f0e4a1d5494a897712ea354460f891b0d0651645049410a8b32a440458abaa87f184c983d459186f11cc23b85e6823f03c4a3b943f049651e4083815d00fa047c30c9306823f047c61b5307a87e51e4078930700f951ee35d8bbea8f303c41258b9f28b151de07894758c321f443a954598afa483ca27425184a209542f4543f81e2092c23984770bce021c9724b5996b22bda999d40b15b14bf697e8ac8a63b2b3ca1f8ade9ebb080c3488656982b)) (q (ReplayFast.packedGroup 6 0x2ffc8cb50e18b2e198c9328d30990b4b0c9ad8c151eaa1aec1958b07254e4c2c4a7894d12b231645fe87f1193e45d464250bd802e1f4c85e8013161d42f62a580171cc642c658b8b1316122a9c55d8d31249a2ffc9854e63802e1f4c00949e18d22278439c4e11845208bc1bb4cb38ce219cc3ff48ed802a23b2297c67b0a5d2fee6698a8c97ef217445d928a977b1bf43d648f98bb22fec98547358f1a2e5a350c597156103be0b888f8802f005c39280ee8c8f11d4263456d8d421cea2a4c60b0bcd03be077917f0ad90bc61788a9681df15b432380ef196651bc2a4470381a213222a4c56d0c8e03bc00b90b11cc61ec45fb87350e061f0c2a48cb28e6b15b407786472162398c00b8e110e6a2ef2858c34719652fde07786470ada398c8748703177a041c1f1c51507c6131a5decde9177a2fda809c7b7217a1ec2631c6c518c53fae0d581d69fb7162438f4ef596122c3c2fc929e9cd32e446ab4cd795320aec5414735820e144439a8cd69c231edc3d886e70fa937b660f8cd3151d369e83b8fea9af706c419382a89a3309a4334871a9a2704146154c6383623492133c66904ce1c6a484c8cf161a318c57948cf93f2404c53b4647802e1c9446780ef0c8e2b6c4fe890897372b145558a97158617d49854b4984de3f6a467c0ef068a2d2400b9347119e03bc1a2801728c62e6c58c87b10faa398c35b875509ba4a7454b8ca781c630cc5344b9b81de005c3aa936c919f137446749fd8792131a467c01701de1d5446789fd28c6191c55f8ac5158e4a745408aab15922c9c35c91c712aa2e446bd4b498dde1eda502cbc3033201924fec3450f7a1ec24e2c8410329233e3778b9a8c8f12f42b645bf84d64b3a2b7c4d1241915b600b8b188ad347bc1b940ef802e1c9407743b99cd22ac2161d0051561095624b82c1266a493a077d305002f03bc00b93c704a9005e2b4801704aa03bc65394630585039e1bb80e706e509e68ed874e81df09e4077930704a903be1dc827904aa005c07793210dde1bb42868515020e191a077c3b9002e09e42b78537095e16fc46780ef0ad9233e46783451bd20dac06a48cf9cc603522b7c2792271141e1f18514877309e412a83b9260e141a1dcc01704aa0ee45a48c7e8a0f09e400b85070adb40c44ea450784f2005c12a83b90a0e041c1a385bf0a2a1ec41f1872d07d5141e13c8255002e0ee42b6856f0a6e145c6f68647090a0dac1fa83eb01aa27449338041079e03bc59480a90a0e4c5c8ed874f184242c2323c0151c1234649c686468b7f0d1c3db456f8a1a14440838da70ade106c01d8e11090e28122b7c485283903be0bb80ee8adb095413c92e68a0f2a3c589906b15722ca446743e1808207c21dcc6150b7d09e62b7856d0ad2005c98c94790ad2005c4e2825504f20b96310915e84f3095437782790f8644c213cc4b10a6e417413c40efa6a60b94077427984aa12c48e482790a0e142428b86ef0ad237b400b8345040201fc4fe82fd04ba510c1cb82ff228206842df83bb0e760f8491484b701e602a41598ef507722c1c5478b1320d6344a77acaf1150e2bdc3b08c78877332ec1dc4e6f94263fd45074d138ec24272631c60314e92d1e33a8a8c84ab0954689825528de2d1c63183a7271a318c00b83a704aa518c9294e018cea165470087749bb72bdc63b8b0098c712c46ed853304aa344ca378c629bb7518c12a42e785ce07ba5dacb2916422a3a163d357058e29225a3c56904aa005ca3189c4967f2c245878dc1160118ce30792a287c711b41ca8d1882ab47540aa87b684ef0b6c737425584aa005c13b83b50962145c8e4853507c62cfc5838b0d16262bfc5528d9312d23534952863314ed2cfe13b8b3f04ee0ed425b80a904aa12c45a391c9176a198499d913b05764a8c6e2c5cb0be2061c5f74c63802a495a5dac25504ee0ed425880170a6a2d1c1f185332392145c6ed92570d6e1c0c6d282010f624a8c3ea85f10c524b8c959850b129e255477a8c1f17220eec3ba87430ec2176457d4b3f876a2cfa5a3c3e30a6a47241da8b09161e2c042ce86b90c6629e46198aa68c6718a495143e3876a183c6e2427784aa005c24f84e704ee2c1c5868af50b2e198c1f18b130c662c7457f86b90fce24dc38c847d168e145c28683f7175e24744b8914c968f1d842cb8d9319a225ac1b6941b175d18ce00b8b13161a1d546ed86b70df6382408385110a2a145c1fb8d93176a2eba1f1c53525e247a213bc3e30a6a1aac12a801704ee0e9c04c863318c601fc5a3836b13a92d1e00b8b4698c7005c12a83e30a6a09dc35580990c662c7493a84af074e0e6496285370a2e438403f8c63010a0dac8df804126a6492ca258514a37f49ac959894f18b2307c2d98d9315e143865848b0f15ee2a449648aa68c67005c6ed86fb1f7509de13b9228885717fc578427787c6095425b842b04ee005c12a83e30a6a318c6ed847508d618ca631c01707c614d412a8b478e06376a323c50b05b2276213bc25507c610ac1f185170a6e14cc29a8017163a021c24491c904020d1493a92c50d56191c13b89690efa1dd417f876105fa135c476850b27962b5a13bc97118961d3c64b8b2104ee16d2323cb0f15222a9c580864705762fec5974277830e09da323d275258a4aac5808cf1278510ae29a85332392005c6ed86fb0912) (ReplayFast.packedGroup 6 0x9ac0c8832b193e35544bb9075034625c4773883706020c0c520829d0b322d82964c3d11abe3eb4235946ca42b2fa47b480d12429308e611874ea587289c00b8a42a5171d8c94552a78aaa1534945caa9002e2a6a932c16b021e0d7292bca9f15521b042a887670f35494e77493a4a4a3017c2a3524f89b22952925cb170aa22baa920cadd0a3a2b428e6cbfd1915405e1c880248d434d3419586a09c93392480b8abe9ca7394c5534df99bf22c5a8e1cae115d619ac57251bf95360cac5574e49a02e39228cbd18f162e4fdc3cd517f84a206ea191cc9f06560c8c4bb51798aa22a6a895c4cb2256131a215c63100f610ac9145175813247a28a6c7650ece2b9289dc62d0eb134ce4b08d330895259633b8964a2731a746f8513186fe0f0a7e0c971203a472a0e1cbcd0e36365410881c326bd3aae561851915c138f67558aeb0a322b322f2c3051f810fbe0ad857683eb50e4a1a41f3808230f41f9419f83ea07cc140819e81d701946158e3c8073010416d8fbb050e49046b08d3f02e200e4116821f04560cf48e6403980820a1c16d92411ac217940b88fbb00ca067c01c83cb07520fbc89880ef06f6056409680eaa2631cb491d45e580c2018c243819f07661ab42f283ee948b0b6c0208a448afb0f241e385778aee005c2be50bd8892150a859c571098d42c60b98e44a1572c3457f8b63160d017600b805ca02f12342458ad09f7706e413d81f489070f3c24183ee9e87021c041827b03ea025c1b84ea7a65e2b7a169c0170aee1eca055c2d30155398e30785c2974b0af40d58ba51aad372e2468aec99eb0b848524cc585c24ca25c0c30504d642cc1aa48ed860a0cac4d28f8f215625ba39ac2cb06562e04210cd511f1d08d601b84ca83bf0cac8bc930a839b152c00b81df039a08d45838b15154a2c3435d8d3112ee353439a8acb11da17c458c84df0ad6159c52e8e0908422bfc2ce92a514ee09ec02082db087e07d41dd81a10bc123b65658017162a2c342a58b071a6225dc6a68aa51632137c2b38a5d0842017457f92a51472405c53b47358e6a2c4a11ac235268e08d40e68b0f0e6b14d400b9263185604142a2d061096108d611a81cd0a8a2c6421085bd89ba2c9a210c60f084115162a5857909ba2b1c48f92fd1e65108600b8734869304e409b82aa846b07342a58017046a4abc5848aa7069217e49188b008693005c58b86bb27de35d211acfc3039b077c0e68b13160e005c58a8b0d15ea1d942a58d3112ea25dc2cb8aa513fe26ec1a584e7069208d456590cd084217c42a2856b0ace3314a2745459e862b2a210c6bb0eca34c44ba891b177e2f044bc8dfb12ee25c433185970e3243842da847d073a422c0be8ea686932c3435d8af50eca34c44ba891b177e2f044bc8dfb12ee35343318b1d15fe39c479b87191b9a251c952820b04da11f41c385bc846b2bd45838017162a2c342a58d3112ea139c11a83490be2159c7dd4349960e005c58a8765161a1aec48d8bc107ee14d441a857d23d20e9c0404235893e1d9435d8d3112ea246c5e089791bf6198c38c847d283643820e6c1df0696152c00b84e7046a2c5c5848b0f15ee49340e6423583be08d41a49347069235a41a48b1d0696152c2738579039a0d921a4cb1d0a96005c1a48b11160a2a8c1f3876527ba35d21a4cb1d0a96005c210854515e21d941a4454588420f9c58e9275002e15141a5854b09ce07345508afb186629cc26b8ad70ad6159c476827b0a6a005c54582bb248e068419d926304ba088ca0886ae846b33d49a382350bfe35a211acdcb1ad107363b286bb1a6243842cb86631aea25dc4ba89791ce225c448d8dfb0b6a2f045df8719039a0844227908b046a22f26e5c5791632152c1b287650d7634c487086631aea25e41cc8e851bf61c641e8861d282933d629a8017226212c2430c1fd0c9112a6258842b874e3b82210c01716162be49759121073247a20efc42103be12a458941df8842077c5878fc3268d077e210801703be152c2548b17255e2a9c55d8b0107ce0b042fc8d748843077c2a5801709ce2c742158b07162a2c3484c8ab915ea2bfc35c87650cc632dc6e5919d1ce2272c4ba897904d2115c1c3891b1bf62efc38c8421080a22fc43090468857077c58e854b002e10ac67a90b088572c445828ab715460f9c2154cf59cc6152c2bc8cb7190b25dc6258b9b89ba2e6a2bcc0172551077e0ef854b002e15e458b8b13255e2a9c55d8c4712ee312c16084dd159a1d3c590c5f122bd1cd62b383d128d915e60ef84a9802e1f4c71f41dfa17a077c9a38b0c83bf152c00b90b1217a077a215c765058235d21a4caf515f230549f941df802e1f4c2e6854b03be19841a4878b05fe15e4254842b160d12a62548d6915e912a64fc85ff0b2e12a44dd89ff15962c545528ab9151e4944698876512ee25d44be8d55219a3b9c7a287f121a2433c67a45798fa61e2c17f8c850af22b1c4fb8a33160e2a849538af115161cd4887457989522bd457c8c15192e3cca254c5970af22b2c58a8a8f1a621d94594897712ea36ec77384a9053515e62cb8b21165a00a44a7894d18ba2ff469893d9159e281c549878d05350d2600b850912324504111802705fa4e7c1a493250af144c61d3939e990b4b0c9ad8c85226234c4870897715ea2ac4625930aa2632c1c55a8bffa616))) (q (q (ReplayFast.packedGroup 6 0x1f046b75285a45a4a148d554b78f6252d61a1802aa94b29cc3358a6ea17b1e2c85e87889d332a0c74c8555002e2a4a7ded4a51f7952ce3dc8f509c1338242634d5f8c4a357c1e88f9308d610faa58c15d0aed3c0e3c38f030f1152be01e83eca95b09ac5d254ab8aa234c2a54c7b90f62529e3d791d51dff11dc2bb437b8d163bfa126c37506f609341454fbd8d262f7c3c3813100ca08ac7de54a58d321e1c5d18445122d435e86b835ca9470a342388656a9433c2ca4fc3af00fd52766e88f0a8dc71b8c372802a91ab0b240c888d4a60317cc36193010e31526e57c8b03155229ec6aec2b71ab952663ed839b16c9525e31782e69abb2f1c6ae8b7ea92b195c238865c86c71bcc1b154938cae197c21e8418a9233adc64f548f8f5a1ebc70a948d82ba00aaa45cce118e25226135860103a5521e1ec8c37098d521616f8758a9071464576547f8c621d64a3f8acf08560b84a40ca6109b22b7aa3fc49f198b331472b547d8e4a3a0aa1ec595091a1d9c41b41c38be64f1433c81c28a831504780ca811317519c3e2c4df149115063e2872528ce518c39285170a823bac628945f0f8a519c3dc9329287a137c526848d09be273c4c58767097a395c159928f28fa0c8c4bb89751aaa20dc460818309f613fc1c7813d01463c04067547d993e3522a1ec55128c51f16a3387251582150462887b9159e1f145648eeb1556145ca3e8a4f059605b42a88767133e287c4f18e1b08fe11f454b832b19160c8c4be80c50fe20d84a1e835aa8fb1c945608aab11de2ff4a3ccc8b152d51de3609114a8df10ec8ad4b7996f2009aa31c4df14a547c663791f128b30d1c1a2802aa3e331bc8f8544f8c361d4a8f8c7b123e2512e2b9802aa87f1be4906543d86064162a1ac4d115a10be68f787c705f150762a88d9ca4070c648328b750f8e1e1434c9202a2fb45f403f5197a32e2c02a0ac51d201340247364f138b3e3c4aa08c343068200aa9f9c3cb074e0faa9f7c4cb259e131a96dca610d762962683cd0725b5405680a802aa7cf183c9eecc37289d4e369c68ae0a6af10f48ad9356a7af44944d553c78de61bd401553a5867a00aa382c5e91c4e1c129cfc51915354e362ff8ae681031aec586407f80fa020403f802aa6af19342f35353811207c29a8d1ef067a0dda99dc6610cea2dd458b46eb8dd61ba40154c2f87a24d4491a4c2d94fa298c74281ab197521c661784150ace143409286f310e2257c6168b4b27cd4cd600b8ad0a65f2c4c1258b14a64b2b843008a6ca6432b6426c8a5aa63715c42b983d1269e00aa1f0cac30bfe2b22173c3e105cd4c4e10e828aa60f12347304f7f8316002c7a68299022e3dfa981cabd002e2aba90cc0d117d148362b98571005546d60178031055a276a897c79b048a1e7a88fc62918fd240e34987870b86111448150f394b6264453a50c58e1e0d72846d43d1591421622384b09f431e847d0879e9f67136452c4fa18ece1b045734f89896212d422386fe823f14d408f4e7d87a218645a08e099cee10fa6f4c6751cd9373e73e8ac29b1b180c6fe4d3f853a0a6408b821b211931363e4878894232fb436a845d0bbd26e635c93d69287018c0cd49418ed2250248bc6931f41238e4a68b5303560b144aa8b910bfa176c15682a90286167c2ef8fd91862031c0658cd90fb23fbc23c48dd8a06109c3ba4895859a3e3a2b7c6110bd90f966c68298862706ac67d403b83223c5a01ac61f1a51009630980248057237462689b9006a00ac8fc9218806b34fc88f88dd189a427c4dc402b802a26e42b78ee1241a44bc69f911f11ba313401d80350626250c1708f89236a18ac1f88399076a238c1f288dd189a26e400a88950056245c62f90c51421250e69f8943223d368e19582b50bc930e63b48d2a91bb1c2c4dc8015007600d461c88dd0ea210fa46ec9b91ea223746d18d63142231448da801511c622540159313225d23766e789b91ac6284400a8f5111c6165462891b51bd200ec265920d11ba15dc26c8d11223e1adc76a8313225e3e2413581911749373e4dc8d63142231448da80151ea2238c6f4803b0996483490c86c109b2447c76a931b062530e638589b9130e2e7461c83131a1e30248794c399872447c69fc015007637a42658dce98730d2c4a1c015006a37a47d9456f802a250c981856e93b31d3c2ca90849373382400a803b1bd2132c4ec48dd802a00ec01a85f11872284446e8e090bea26e246ec5f1002a00ec01a843f002a00ec6f484cb002a34fc61c8a1111c617dc46e920d28ce136488f4d3f802a00ec2f8803507e230e46f483b51a5203c44a1857b09a213349064c399a7e005401d8c38937326e41f883b509ba250a982c05f040646da49ec7c912794c0e00a803b1bd2132a851d2d521464c0c98250a3a60e428c3e8861f22bd4c1e9838b01214a0b849815307a60e4c6617089910eb218b43e8530795ee16545538a911576297c9739319035e06c49909229260e0e4448b5321856a2c5c1958a3f140626fc575918f2496322c7b18dbb0646036446080a51e42031418083031052202c3ff80ff0a360fe4280531995762a9c9738b1728b235444bb8c8b15d64c1c1e48916a60f131c265856b01a54c165538abb162e0cac17187e90c561d62981d12d25cd4bc63e58752a5cf395456e52cf898a056ca274b618592) (ReplayFast.packedGroup 6 0x6a46ffd46714e906a64ba890b10f621440d582b70bee221c0d48a11212a3fc2656c0131daa004c656947315e532b600987c7161e147454682df01ae072c57e8aa31a1e2c443b3834b146e27ec4db859528ce29d415b85f70322320c185830d04a6316460f8c5d1b763cac8498f7f298d094e2fb81ab04a5221e0d582b70bee3fea1fcc8692361004ea338013110e005c573851d14ea0fe45798013156e2a8c443801715ce1d8c54688e7857a54121fccab71546239c19383290026221c00b8ae70ec629d415e81cb15fa28dc4fd89b70b4e2a34182851d250e334c641896912c6061c0c681891fa63b9c4508ac9091a3d0405788370b3e4f343ef882910160fe40a048e78026221c00b8ae70ec629d40e58afd154606ac55b876d151a0c1488e887b183e317450a818703222bcc7e9936f19a5221e53a81cb15fa2a8c0d58ab7057a004c51b89fb136e2c449ce8a8d0843108488e42f3857a53f2009ca8d161e004c3dc8b110396307457385510ece519c53a8ab705922c4457e8aa3273a37dc6a98b7e80272c3c0098ad928ce29d455b82c903962bf406b8a3713f61d5c3a98f51154617c457981ab0b2a064462f94e307322b9c1798887091a2b2478b84b7121603845f38c7485e706ac1328a3713f6317c1cc8b0f03221654164863523d22b241cf82f302163d0405a8ecb169621cc5ea91eb0f0e30c41dd8441295e4922179ca37136e1ffc78e87f9179a00fc6ff426585922dbc656826480272c3c54682f3097a239c57981cb15fa035c5518fa1132243cc00985f715ce124c44391e9a3d20c6c5b98e1d0f0d47a63c5853f1d953f0e3b394909f43072c57e84bd11ce2bcc2ca87b916224e748758c1d15cd239e55b81cb15fa28347e194b314ea2a8c9ce8b1124f206ac9ba8fa0839753fc56c8d6325b2239c58784d115922a3455181cb15e612ee6fa83b50efe30ac05c84ba91cf358c473876d237b4b643e84ef980de01c436c4e5b8c1a52820e5d4ff11ce2b24a848b0f24f22adc67a8a75059206445888ad901ae27ec4db91bd03960c0c60e8ae70ece322c875832312ee16642cd80cb1dce1f6477c829c83970b240c88a1520ea21cc4368b8317fa2d4c6458c9f223a2b9c3a181cb1cb647a2a84cd6311ce1db43e854fd832253f29a0c191127e4d02473c8e71ac534b60c88d2c9acb1bc48388d65298a0d1480a5507a5ca179a5fdc33f06e91d6e30c875a91cf005c3e087b9156e2a8c5738b0f0a3a1d8c4738cf514ea2fec4b48ee7151a0c1450a818703223f4c57948e7a9fe239aa82c1911309540e3dc8752aa0300dc07654ff8c3252f2641cc83053153f67c783051dd1521ea438ee127df0f5c9f754fb99a62e546d14985930a334aa5dc6191ac631ac3dc94ba9ccf18641e88c6b0bda1adc733490182ba24024c1cc7b130553e626c8ad8a9ef228c42c89508763472425884b520c20ec437f54f5802e1cb49aa8c1d25d219ac36594f30c5a03547528ab329ea2b543ac90fd05662ee454f939b237553d639686cb002e307497493550aaa19ac544834b060a4e6c9bc54f38c6253ca6f7ce591bde28e2a79cc1d002e53caa0fc7fd08ca0104a0f54f38ea653c63ac82dd0fa137be2a58deea827504c5258a7d05962a52a77ca7f06562a4a953d2a7153153b655e8a931bf22d0a976c51525da48a2396c61b0e4a53ac3a98c1d002e429416e87d10e5a4fcc03e86eaa9d7186ca69cc3d0bcd52f6a5e8c6aa0e717a40f0873e9f8b41cc2644c1d983a1c92794c3d70bcd307629a81778962047e1d3807e81ab534c00b92af023e4194a7587251ada12c47e2839920c202a408281071f2e05dca768f290856035460e4f29a9d21d0ca778b0515e229cc0c886010b6e0b2479454efa9d21d9453d8b1115f20b2433181910c023ca496354ed876e30ac93054eb956a1d9455e54e995161d9454954e380261c92a69cd8529b61ee46b194d2977b1ec46368bbd068e00aaa6ec7b91ac5536e70c94db1611534e6c294b329c6361457d8d6d0f722a84a728ab5151653745788ba714e6538c6c28afb0f722a84a748ac71322534aa74ca8b1b0a539455a8d6d29ba1ee489f8af1174e31445394ba784d606ac2fd82b5174d539e3dc8c50a9c73614a728769155e35b43dc8a9b15c6537462894e2a9cb1ee46448b75067e112417c4ba783222e9c0e986b7109e1ebc5a9832516fd44fe8f38e1d0d5244faa2fd4d728bd538e3b48a6d0d722a145d38f5115c136168a68b0b0ed22bb2443cd6d156e2a345738a75160a3d3c4a081ab110e167443d890b16222dfc2ed87b91b0953865338d1715690c4e2e68a7f14c62a4c7b8832b062523b616488eca9bf0cac83a5259859249645a252d3a5a62aea942ca8b14fe2a349428a86a6934d2453054dd95ce1da458250398ae240e2a6dc76915d5536637b86f90055520ea418ace948f29645238a56a9af189c03d941980fe0f248955413a832504c53f54d58aa23962a69c4df14b153463dc91f0a3cb10048f254cf8aa22b02a66cae3091a2b12a65ca6d091a29a218fc06300be150c18f54c995be124c57654c79e421ffa7b9cf73150d53163d7815d0f59372e6e58acea9872a8455a8c8b15c9530656a855b15c552fe53e8a9d12e725cc53254bd8c320f445a0847727dd52ee6b1861907a21f443d28759099a482406882e2a973)) (q (ReplayFast.packedGroup 6 0x17f42f887930e960fa43b687cf0ce61e4c1f493912ac648644c0956913ea19843b68e5326e2339444f897d16ca1fc443395730e12097cab8557387d24e444fa870b046609bcab8d0a9248955761f493912ab755743a753cfa79e556a121c5dd04861762ab7c6d72a5d55ae3b68e5307d24dc48dd8778a2cf459c3bc55558f7e1cac960d03911510fa63b683e920d646844fa527183223e8412943e9a432558c1f485f523b617c426b955113e21374aa9911380fe3f5e1e483a720490fa63b683e90e9e491415d8e5287d33f5c938876d1bf2558c90c9275129e25544a68b9117fa4ce44e4911315e228ac72c8d0b14620fa451c51138eda3f5c6fc956324e2272460f921913024914763956b2aa93f5e4fa87c31bbe1db400b91c30a3a536c4fa87c3243219842a5911308f611a4a0884d72aa2483413f86ef0e7217c4317954f25821d3c17f89571fae0dda889c9f50cc2444c9069570aadb3ec44a74ec58a4a3b12ab1d56324331db490c906b13ea55b467f9390aadb1db472989f52ada1b9c6fc86b7243241ac06a832b0f3a491418290ad01b2529467a954caadb1db490c906b01aa394c4fa956f1bf255cc3e593912ada470c28e8c8b12ea307c6699244aadb27d43b6921920d6184cab987cb2ada1d6439682e2aadb1db490c906b13ea55ccab78df90f964e44729861319ea529492290ad00b255b28e6d1cd12c555ce4fa876d24323194835556f93ea1db490c906b0c2619843df873717631efc5de8469291d227e1848bb1232a25f408a889ea43355bc27184d72a9a4864aa8557189ae5542ab7c9f50dd627d426b8f692aa155b66359550aad73afc72955698cfe19c457855678ad6159c01547098e721d04384556395de19ac57d52c18eda553c8ed8c229fcb1d2c96082e11fc94b06a52876d20d62bbc4fa8e53258206ac16f92452ac655968fc8df8aac72ac43b68e53145626ac4f7937108414b063b6906b1fcb27d47f2876d0eae1d643df87cb0be218b49608df8aac3132c26380d127b9557e375873aaabb0b34922555baab22bc434092bcaab319cc33592baaaaf0e6471855558cd61a04519953315f5554656b866b15a5553eaa894a52a9e4912aa9cac70cd62b0aaa8ca791522553e15b8e52a48b4914543554d94b219ac52a554b8c2a121439b55498f861b9c6b750b582a604227e8c0a11fa12fb65f686d52169551e30e805caa8b184402e55438576425275cc2bb061a3ae4611489586562252aa0c561065e1e7aa9fc305218d54f6a08920d0f6154ee0c38c82a96311bca58553987a2382402190a585ba4292a9bcb9d1abe0b740214fd3990630d60c38fd2897712ec6b145638ac630d287ac62518fd39a6a1d8c7e96cf1b042fd8e688acb15544b489771d8e43d42b2912f16cd54d6a3b943da87a25da734c2c9065606ac5bf8cfb10fe1d0c73455278bf616545d38d2ca71f4e3c5a151f78316549c6b541679bf61fc44c4816723ed54ce9d88d4716cd15961978564aa631b24a97c32d0f3954b6166952b965a30845a25529815e0a72a93c7450e8e3caaa92cf670b6a16cc0c59498aa4719e433b870f19c641dc5b34da78c0209ac67190771b4e201c4b28988aa432a742ff8aa287470e8c256521782b6485aa17d339285d070e02881c288430ad42104255892a0952153c75f054d4a563c992949bef1e4c6fb54df856a537a980c595260152a66b694a8a88b1654a224b8185922e020aac15702a90f062fd83c0aa3f358c58c53c58be64f1217cc2f920c9318e2f98c628243005c0904db99b7201faa8ec6f10ca93b5e00b8ed6aa3729b42908a68aa330f342665517965e1d3c2fe8a74a44f489c03f5513aa0a544aa8ac5171645544e349950d25ba2c4aa88c6932a1a543e98b8b12aa1b5074a82945eaa17004c9905197a496465aa84d4d72839541682594fda93e279252dc01314b54dfe536937f15c5196632c8b16a9df53bc53e54e3813a0ab2a63caaf091a2aaaa5acad50bf629aa73dce7b098d52be102825c91534834454802aa8971f046d794511b6e512aa28c7c11b5e1eb43d886f72969507631293df9e164dd61d4807ea6df156c54c832b155949262a88a6ca37b06842f75163a37a358a5e4cbc901351a5e34b936f0e491a5e345801722c6152c330937526de1a5c5868b151596461c3af896317fa005c58a879b0d822bfca28807e8d2f1a2c34a904b0d2e458c2a58693002e1f349ba936f09ba005c3308ac915022b3c3af9249283a0c94a578e9512c62ff43cd86b70cbe08141928017159e138c52794c727be2aaaa63d1ef01c605cc1458376a95f041417f830505fa2aac10280e30a260a2c0958376a83b005c567875f15024de43cf830512ee2aac62580e325661814534536fa096041434b936ea6eb1a4c82581050d2e2c4c26e8acd26df4724943c5132493105c03f5163a0960414879cc1100fd026e01586f3013512963a387450eea12942d94ffb88920dd41b9812b04520192656c4bd0a9a32b493c4ff18f7244fa7dbc2ff22d137fe587876322c632b600b8ae683973edc4bb41a98a3a5072009caa3002632b457381cb01e20b7c5ce8af3151a2bf40d48dff1f43165415b85f7007506a60098cad15ce072c0788a8d002e50c40d4916301aa2d2c5ba41a980260b7c0e58cad15ce2e74579801716222bf406b8a3713f6) (ReplayFast.packedGroup 6 0x542a7abc6b718d53d563e382e29303260452d801307ce137c26c92fd15b210ac71ac0431cf902c64c08a5b29f21b341f380b11eaa2604009953881631e4c7b7898114b60b2c182834b160a1b4c3c98a37136e27ec1f385cd1c6a0704551939d0e6a368c7c7842115b202c477390d1036a3b8c4258cb29c6b0d2c4c086cd0eb2004c17149818f261b344c08e350eb21d4c16f87d09c6b1e4c96d86bb07ce3d5c0218e7d1c693eb60ce83b121ca426a7abcf571eaa1b347684f578f2626041a589b38fa21b343a949818d761e4c60e95271eaa3eb44c092db29864d344be84d90fe22b5c16a842b14e5260660e92e50f260f9c36685512a4e3d5436386c90d761adc06a875919ea0acc5398aa11ede26cc7ab89811aa93eb635d92fd1f5a134456b4fad87ce1adc7d655278d9a548e3e387528d9b1b3430c83e693670b240c8826b146626cc4fb834b29862a849a6897912fa537c6fd87f10602369a972cae70d762b928c5ce2b21791b363668c1d01aa4b94ab4918b15fa2bec5718ad509263754318955d1a5629c28c5d54f0d9a4b948c594e52ac5462eaa786b70d9a1ee4ab492e5169e0c946ea950b0d722a8415a918b2a462dfc4c88a72aa474b9436686b72a9e2d3c3dc94c51a2255a42bb8dd5183a0c94a8586b915420ad456b8ae5092628cc4d989f70d8a11346a8889b0c62557453995232a4d55a636686b72a9e55963dc9370aac72adc55a86b915654b9636686b72a9e1ee49b886cd2a9e1adc3dc94c51a2215dc043847325c93b3e7678ad4aabb1864312955b95de2bc435c8af2aaa740145484d2d9a5a2a4a9cacaaf0a3a2aea367d39516051b362f886b701aa1864312863107ce49d4aa892c52aa62bcc0098b05162229d457e80430d9e1b3400b8ae7154606aca5c851d14b628dc4fd8ab70eea05b44b4896d12e2353447b85b309b231d41cc83bb06fe0f0c1f688b508f620442a98592aaa7189496286192aa20f9c318955316162bc457d8a73002e2b946f4896912e22f1c54555538c4a1864aa883e70c6217c435c8b0315de29c400b8ae31bd225a44b88dfd1ba955465808b0f0d722c22aa7cb11272a1864581554da7ee2c02a8dcab313e628bc4d78a9f27360bcaa52c46f0cbd522e30685c2978b2f1420353038eca1aec5e04fe186163f8414c501baa82201c84b901a84771c64390821104761f72734c54d0aaa4c0a233c3b50c4a0fd41f884671cd151ee3b386c70abe35d2a13c3af0b95496e28e925aa79b0f449e653cf80c61a9c04a53cd8c1e4692910d22117d14e465f483d124433e4c30780d1098e11dc9104cbf997e01fa9b8c7ad0f5e0d1490652678f7644fa0b3c16717322a3a0b3c2e3130e059a922d5551519486626c8a48a2f71d9c189416794c629f454482e3149229fc7a78b9d150e17dc0d5899313ae1d643ab862b151a09ac9bb8a93002e1ee45428a911bd2522c33a896b12de063c6e68166a22b2e4c5bf43138f260c4a48ac4df14b50f063b694db122a0f04a8d9218922b1db4a6d870b158e44545398b8105920c141a58ae5218e25bc3f8917b027217ec4b48ee724b2258c24689f7146626cc0b58aa112b628d45b7893f015e06242cf8305279a1f6c6d68914a43319942ce83c12996398288ad51b0a422b9c1e08ae4a06349645385029872201fa7f2cb0f28f62c22153c2a70c0e25d2771c75f065646ec5a14ed984460bf2189ca7f151229f47a783128fd319643f44ea395f62d9c55a43c18cca0f026d6c6c5284d319655690db14d52ee61c88f0a93030684702496794a602cc56049139b5a4452430c96912ee3afc404463d8a3a124ca0a863d1cc108e654e8aa104721f2c63287cb153e21842fb8ea314c921864308ea514c9218654f91f9155229f44308c591bf908e64fa891304720b8a430c975121637bca108a988c0f316460f85b312ce1dd211cc9130566181c54a89f51496276c4cb8aa1153a1c2c06a889f038229f4182859702da445c5a1896912d625bc4b88ee71dd20db43f885b32052062c1b091b106ba219411c88590fb20e044304913953a227c89d8a6501aa260454a46079db227d417191f91552227c53e8a95177225bc3f8896317fa0c145258aa10e160d8430394211cb22a642a5903122f1181e196832f0382276c50b8aa1153a1d2c54f86070e5a244c54d9097100e10045db49f5953a035444f909f152a093c5328981a71e29f244fc76d1ca61db4384906b13ea37e490c889f2a9a3f943358a3313ee0fa49c88981065649141799467294927d63b6870920d647e44fa489f93ea1db4384906b2aca49143b6870920d61364aa883e92722394c15f937101aa486418280d92ad615fc8b8473d86ba097c39e4709913e1db43848df9002e470ca6d83e92722558c90c9275130255a428e84e309ba49147298cd312d20c14160895b184620dc64180a10bea086405b8a2b1dc53f16906836b0e0600aa44fc3e927221db43848df9002e536c18491c30a4a1de44b48c4b2ac64f3c2fa89f52432227c317810b0e9627c493384dd0082554c7eb92451ca6256c05480371f894f3e3b683e927221c246fc801729b60c248e185250ef225a4625955a8e13558c1f493910ebe1c244a68bfd2ade253c60f956913924f3c75ec32f1d794a26184852d1845227eaa782788e1355743a692192ac617d49448a2b15e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2be45818a7b15263d8458b8d6d16223eb47dc8abd14f609ac57c85f71526064455493a30356074c42884ab11a93ee66b6845516223d5c5498af924064cec192949a9f5b0adc5544f6181e22bb458181911dee3d845884ef79dee37a27b0cacf01e2520c3b68cb71ec22af484f93269ec3064416489849eaf186461e91a49def44cc4b44e6b8d6e4c12605c4b5096202e45a58c0a9b970c647654d5f83560adc0c88fa11ec1049e69c91e91dc20f5c26384cb234a056c3a88127202a03d488080b9169534b67d0890a88e3195c32e8471083133165758aaf14da19d486d491392261c7a65bc725231d323ea8a8305056a3f4a4d9c72515d51d7619591df191e361a31fc1c1183a115406a8f510f8e18fc55782c9153646fc9bf8e67286918fe7a887c708aa0f0406a82470a3215442468cb712ee25d44be8ee711821fc427d8941135e28bc4f98a9f27362acc15b8cfb04d6069c67190c31e824792123c6250a3211542a8848d078203543ae82b301ca1e6c4bb897512fa230427f84fb09a2091c54c40e587a24b24a3680e5186e5462123cd51236a1fc477381c1106e18fc12393cd17c6288c556826b24ca2dbc67191e492a3154463347f3a37e4dfa366d4b5266111565888b0b0d9a25a44b88a930fe63074a3f8a7b200a2be431284548fe71b344b18b0b01aa1fcc53d895108561b3c57c94f30b2e532449f49518fe6331453d47f395262c2c58886cd12d235344b8900515f21b3c0948b1128e62aa498e92a52a6e2c0a367cf51136634b222ac4550d9d1b363668acf0d9e1fcc4a88d2d9ea22e743e882dd19e7010c233495196162c4436686cf162e19945678a4313860f0406a8af91bd2350457685170a5a14aca798a7b0c0212c41cc8cf911fa31645d98937175e2efc7dc936b0e32200c029847d10be22fc202800f12a11fce36686cf0fe63d444d9c625290a1f423f9c6cd159e2c2c58886cf162e035457c86ab1bd235045768517096253b404c94848d9f2b3c36787f3136651fc53d49b396160f045818b111a722af44d98b9f15f2198c81e8a92973f18941da875901d212da4d9cabd16222a4c23394688fe72b3c36783c116222c2ca3f8a7b00862a4c3f9846728d22af23f9ca930f8e2c0c5678aa9254a242c7d08f5115f11b3e567861916160f04a9186cf085633d4a4046cf962229ec55e8a93245a2be44c384bb05c51b3658586cd0d9e1fcc22ad47f1366127c6e5845493670f045888b0b093e26cc57c9329130e49cc7c98d5f07a20394a368477099926cea3f8a7b152648b455e8d39264d1fce5889165162d1b3e5858b1122ca4b6a366c49f173e127c06a8dcb0c62186499b44559606035495643c18d9e0f044c086cd0d6e26cc56f84551cd62b7222ac9b30d9e260456f86b729721b3c4d98aad19e629ac22a898115be0f0435b80d5150649643f98ad299e71b3c4d9898108aa519c5568adf14a2005c568851d01aa2a0c67990e493670f04696876d1dee51d41e090a513653bde69689b329f20b8422a801701aa136497b8a58936734b44d98ef708aa260436692f50cca453c55a4ef79a5a26cc3b683c113021b3435b8ef7002e2af439292310d563eb277bcd2d1366260435b80d51dee3d5c58594b915693bde57694b9155d26ce6968455130203544d98a7314f6005c8688a6c8fe71fcc3aa81ba936726cc00b8d2d08aa553c77b866509a22b1a77bc9b3002e34b422a955b1a5a03544d980170d9e0f0435b8ef726c9556e06a9259150a3d5c545554f9a5a11543b686cf0782035491892c526ca49645428f732a4f124c28e8e60a6cb2b8476e863d15e14bde3328f5714a51d5604380830aee1d524d9cd2d06961db44d94d2d930234b496dc017183a2c5a696c6cf13021b3469694c90926540c5754d2d8d6e1b341e086cf25b639ac97b845513020354585947f182a29ec2cb86630c0234b297bc3c10d6e3bde61e8ef6a5b70f0436792db246201da96dcb0901aa136497b946714bd43463328f578a9a18f2735cd11169e057461b85769c6b19947354c35810606ea367cf570783260422a86cf078255443669502878311544c086cf0d6e0f04a5c8e348783115435c89810d9e005c96d86cd0d6e0354a5c95631baa43441828cd314b225a477383c10eb20b845398aa124b2285461a955a8783035435b898108aa1b3ca5c9563002e4b6c6ea86b921a22964a3383c09c6b2bec9b28a571c6a136456a53659baa4d9417094f98d9a1d629b2ca7108aa2bec35e86bf13e628bcab189810d9e005c96d86b701aa0c146698b81059225a44b1896f064a3b9c45087f126ca05ac0b2880b14e227cc51789af002e2b8c54f8a1516de06243db91e51e42152c27d4e3588aa1ae452b89810d9e005c71a8ae2a5b7385c28e86b915c5439666991df1c2d3d5e3668f569c6b115406a851d1c6a43465458ab519a633ce165896d12de23dc3f88cf29c6b035c35b90d11baa2d0498d8e34a1a31b343ac82b308aa1ae406b86b71b2625b44b788f70fe20b8c6798ab31a874c6c5a04cf38d6e0c140b6922306ba0c9438887b70a96164a22ac0d50d9a260458886b721a22c3c546801715ce147452d8013146e27ec55182b929722adc6a1830502da334c641916712d225b44b783250eb2354447b87f10f6e0b8c679854b0382386c8d880db08aa40ec43250d1aaca) (q (ReplayFast.packedGroup 6 0x28dc3008f5ba83a28aa638c2d10322180c6c68c711eb52466168804700d60124034804500ce3e7495d81910c062462785c06b00d2019c0248045008e4aec7fa8c712009321e18282c921b250b25ddc06b00d2019c02480450cc2556430685c4923324643a74b3d8122024c3028bf11362061c4aa85c51bf6321a21bc437147e0244035806900ce01240228093008e2cf451b8bbb257619d4300872114262cf451b80470092019c034806b008a2eec95d86011272214c9568ff497772eec59e8a371e1610dc51f92490122024c7b085c50d6e198434b8a270e3a24dc873cc1f1cd93d8678592490b8a1a5c9ab865e977749240e0825121363c2c924864f0b892cf659e9249038245fc80f4b3da4923cb459e8bba9e1707040ce81c112ba3d849248f0a9ec3170479f86570cba1bcc1464bf18c0a26c448ccbf11eb510de0e09249086e28ac349942b1ec2257479f4437a49249cc51d90e7143610dc1648a12886f49249398a3b21ce286c21b8a370c02169c0e08091012639bc6188853113a24e4a1687211ff20bfc33086b7260a1e3c2f38655123251ba873d0e723ea0b7c50f84df141549ce21b8a370c02169c0e0927b24e61d3a21bd249038235b451d8603086e1f2450d82d724920244046874f12aa30c40eb87378342407a21bc6df0d1a195c32a87390e6e278412484370512303c49e5249a4924b2650992ad856e285a93dc2c5142d492692486191475492630785f103824924939c955186239ba924c0470092019c034806b008a183c81192baa42f0f5c2f784c7242e132a91fd20f14452ee65dc91a4a4234524136514f962e4ba46ed513b9d9a067a841c697210544ce22a92eb16294046313950518fd1156a3f8454986f2b0c2908ae096771654569490193fe26ec59d45ad843248442d642d3986e2402145c377051641e4043808305a53a063ac84b505663a022d6c5ad20210e161c183849c1b38343ba4e8f802e3a3ca798454a1a3112c03f4e8f8e4a14dc00b84551d1e0b847f0c07f1f5b0e9c05d84b69e7f2d7403f4e8f802e44ec22a4943831616da0cfcb152552127c58889ad12863cfc4a68b5312aa37ec4a78c5d183e316458b8675162a17fc52189c3152621c47c3819f14f63cc402d82d10e8616647f090931d1d21c6186852d0ef9067e0e08b170cea307c5498e6d15da316458a85ff0696290c4e184e314c2010416d8aa925d63eb406082ad0342067c9578b0b0eea3b1c8b7852b0b1608ea0cfc5a7033e2c0c4388b410c3a4b3a0cfc5a70b9a01740cf4fad8cea307c7368aed17d201748894f3f962a17fc97d494395f23eb498f866118fe3cfc1da85cb223e12c44f289430a8d41de9ba85c29f5b2c549548af91f5a2c5c588907715da39b44b48c4b096227942a390d1162a37d45818b2f15264f442e150d1889212c283bcaf91f5a420c83b85330961420e79f8c7ea0ef3eb434b86b11fa73cfc9514fb997f21c827d6cb15076a4aa24d6cb11135a3eb458b8b1509ba2b3c7dc8af91fa60e6483b4b858bfe2cb45c28b36a0ef17fc55e8a9326ce54ac5968b858e862e127e9c5ff157a2a4c9b38b2d129e282460f80a916da441a7dccabd076a48c425b8b0301522a4c9b385f914113eb64d68b17157a2c5458886610cea2be426e8acf1bea31fc59185f100ba145c5499367231e0c146114f3f8c1e017222ec3c308ae117427d49ad962a26b458587d323d24aa24d6c7d3162a26b457c913f255126b655e8b111526165c33185ff0c6a290c50382cd0e9e4484014894f0732317479f8d851f5a0a6c05489ad0f1a2b3a7d6c2ff09ba3eb45674f3f8bfe0b343a7894f18ba25342cb8a431386281c49f8f3f0142126c248829b15da2b3c17f8fad8a6a1e2a79fc2cd2242165c2ff874f129a24fc1c189551bf6253c48d8c5d0cc600a40c581930fc6004442f88ab1e7e3eb47a083a09e7f3f3c2118f3e9f5b165c40187ff10be1f7c1c08bc11e7f192435f81fc911b420c3c345bf90061ffc44687f90b7e0c42751c5350f1d3a7e0968064930326049628e9f1e7a48fa31fc79b0c7e1e724a9c6750fd6258c5fe896911a61e6c3cf912f0d8e04fc59c88b912a6108c1ce840692a7254c256809f1ecd330653c8b0f1612345c5534c8d81ca04a25d4cd9315ad18fe9b791be848f3cfc2e240e58c4a11543928cc11ec203541238ba901ca0c4c31f8a712492532c6338a728c7f039400980d5191a18fc7518aa081cb2e7431280e4991b2e741598aab15022a5c1958b671cce2b12123ce750e4a3a0c22a86251ec2260406a8cc10026311c4bc897d1bf61fc41238fad15562a5c5348a8106560adc1358c8c9f5b004c28c8a6d15ca18fc54242478c4a1c947b084551302091a7b0d42b0d263cfe4ae85c329461972123c0130e4a3a0c660845501aa311c4bb897512fa3b9c6a88d4d11821fc479f84d115062b445358ad7048e1b3279fce4915562a5c50f8ac7133e278c5348a81157e2b0419582b7223a33ac13584fb16de069c83b91e499831f1c7a8424d849a0b7c73a4455a83a2a4c7ab8455157a3d846b6862b162e0c1457c8b030b2a29ec2fb8191155228d479f8873073230c45c88887198200f41dd83f09ec3115455e8f6115f23d5c5818a7b0bee2a4c588826b1abe2aa222acf61234211547d691f5162d3eb68d08b111eae49ea7b0cf57159e) (ReplayFast.packedGroup 6 0x17d451784d714460f442f895612215023e51581a1086e1d3c4a68b53142e31040468a0f012228dc21b874f011e25643f88ce514360a1c0498a3f0f920c6462b8376812728ac0468a0f034210dc023804900ce01a4035804518024aec3a789551722024c95e808f1a1628bc0dc8765129e25340488a3717fa246c60f8d4104ae1adc37486eb0f362ebc03e854b07ee13ac16c8a2684af0234507861709ae31ac511408f886e1d3c0488a3712b21fc4521825714362eec19284a50dce023a252ca2b086e06fc87f899484af290c023804900ce01a4035804518024aec51581a1086e1f0caa4833f17a2360c92340939456024c12b8a131436024451b91af1486287c51f875f0949287e18c893c894b011c024806700d201ac0228c01257610dc51581a101262f4492386b71426286c4c684a5062e2daa252c0470092019c034806b008a300495d8437145606840498bd1248e1adc2ca898d012228dc3a7894f183e316417e865700fe19843478ecd0d22197c6dd83930dfe388425284b9143d284e023804900ce01a4035804518024aec21b8a2b0342024c5e892470d6e26340488a370e9e25643f886570d1a26565098b3d147d024e0488a37011a283c30b8f2d09ae48fa048c437008e0124033806900d6011460092bb0e9e25643f889551bf602440498bf90e421adc33086630cea28cc51f8995145e023c5218ce514360c6435b8cbe811f28ac0468a0f037210dc048808f18920c941ad833f1435312651587b7246631224cac0470092019c034806b008a300495d8bf90d6e28ac2e68994980328ac21b806b00d2019c0248045008e37ac51b8d5918022f442fc8e6f14662cbc4aa8dfb1ff21adc4ca4e6f9bd628dc0338069008e01ac022804918022f442fc8a2b0342024404986b921ba2d8a6acce6f145e30066ac8a0b2722288c2698c009cdf19846f58a37086e024404985f91f722cba6acc08d141e18a42708d589c8717e435c90489bd70234507862309ba35668af8a1e99cb285c21b8091011e0cac1ad4a2b945628bc0468a0f22aa312626b8a22980348c450f4bf9886e17fc5968bf91ff128ae0468a0f180231243178a2b1802286c6728a43011a283c624862f086e024404789590fe20d6c19284dd143e457c27184d71416288c0208fc504fa1bbc9a9825c945710dc26e874f143e17d48af8a2a99cb285c21b874b00d601a40338049008a011c19593eb112e2ff426e8c8b19ca287c5138a3321064aec2fa8bba9893312451f8a370bf2286c21b809101262cbc4aa89591bf61fc438f8721285a1adc35c866105fe28cc65fc65704064f64643ce1d0f1d312651b85f91436285c21b874b0122024c3b687d517762cbc192832b12aa290c6fd94170f5d300621b8091011e024c6008a370bf22cbc4aa89571bf623dc38f86b70d82290c961833f0f5e1edc3de854b147e14742c94c01811a283c8858be1850e2f825ddca17086e2eea5f0c2db1ab12eee9858c4927d5252e3608c01165d24663b2879e886f284c15d8a1685db17f43a7408d85da28ec0338069008e01ac0228049086e2f442fe808d24f61d3a046ca1312aa30c40338069008e01ac0228049086e2f441768a3b0bfa0232176c919147e2f8452187b9002e4b0c0338069008e01ac0228049086e2f446b68a370bf60244047809317761adc1e08b4f1a22152c6438a1f0a32252c33087891e062e8c176865a990f246451f8be114862eec6b683c118e31ee48f44bbb923228fc5f08a430f72019c034804700d60114024843717a235b451b85fb1ff224e46a68f5117764aea5f0c1c117c23d6a5f8c55127652f860338069008e01ac0228049086e2f4448c8a3f1ada28dc36085fb1ff224e46a68bbb8b2a355c50b49199232284a59ec3052859246648c8a37167a28ac312806700d2011c0358045009210dc5e885fb03820244049808d10a624e4390871f0cc20f043608a43002e091a59ec06700d2011c0358045009210dc5e885fb0122024c0c8867519c237ac39049199232468450d408d942e019c034804700d60114024843717a2024404682b71fd52466509806700d2011c0358045009210dc5e881c105920c14a16889b10a6246495d85f71cdd246648c8a33060a0b24a16889b1dce390c1bd4919860a0b24a168899183e1db4033806900d6011402484370ec2321caac8cd30a2e2c8c0788e3c886f01ac0348067009201140238437257a4b245098b3d1436246451d80d517c235b451f8305190e50b45dd889b030e3ba25f0c919147610dc1e08a37167a286c509804700d60124034804500ce4af40e0922d145618345dc807e92332cf450992c9008e01ac0248069008a019c21b92bd038202440468093123228dc3028f0b276e2fc44aa81871bf630c4390871f03ae198435b81a10b9640a42f749198382246430584d7197e288a48cca13008e01ac0248069008a019c21b92bd0382246259eca13008e01ac0248069008a019c21b92bd03822f8451d8b3d146e39cc48cd2bb18e228fc0ce89189ce72cf451b81c10c164f7a59eca1317c228ec964804700d60124034804500ce10dc95e86051e16183c59e4be194264b24023806b009201a40228067086e4af47b08cff146e0f04785860d17c252f45114be181222f843e087c7148628fc3328e729ec317c49788f609f3b137c50f4f618382))) (q (q (ReplayFast.packedGroup 6 0x503a521c005008a432a51fc005008a41623c6c045000a1e324eec045000a2772187c045061d28ee0228b70946f00140228de4946700149024583800a01142c14a2f808a00146674a2b808a00147c749a1800a2682513c005008a48ba512c005008a425a511c045000a317a510c04523b1286e0228005207d285e02291d6941f00140228efc941700147904a07800a2892501c00520ad27fe0228005207527ee0228a2093ef011466c49f3800a01145ad49ef800a3d924f5c0051e49279e0028f6693c700147a349df808a001478f49db800a0114665416f800a05ba4ebc0051f69274e00280451d911f8e00287e28023001400847e1800a1f823edc0050fb51f7e00287de8fb300143ec49cf800a011459c480b800a01144054807808a00144034811800a01144084801800a01144004075800a011403a47e5808a1f92401c0451005014e02280528fff01143ff49c7808a2d923fdc0450ff526560228be486cf00141b34891800a01144484809808a0014404497f808a2e3a4a9ce6915592516022800513462a0c5358aad15ba23b454c48db808a00145438a9d13562ac453788ed15ed221e5448a712a362c021f5c62f07d511be32f846f2925220644093a70375220632f846f186a15ea43fc61d1791072e3e19039039520f685a84ca8fdb092498947b5a67e2b623adcae70a422b22252c75f25150dde02280050a4212343af867520121dd44b18bfd114234c44a984fe83971ed4015402f8c1631fa002c02f0396001491889f2805f129401789ff13ae46d443f8c3106ee27bc01789ff0c063ff21bbc9d306ee138c4e74377800a27cc019802f06ee27fa0e5c9e3005e27fc0e5875a894b00bc4bf89fe839700144f981cb13a6278c01789ff006612920e5c02f13fe278c0e5875b89c2273a0e5c00513e600bc4ff81cb0c0627bc4f19391005e27fc252c4d313cd072e01789ff110e00bc0e589fe886f483c2a440338c3a0f44ab0402f800a27cc4c382b3086e00ba018c2df0eb500be01789df094a279c00289f30c3252144a2402f92c612944f3800513e600c4017803313b6275c15a82ad1102354441e89771ac61fb4503855519421d1426147ed802e1ee44f58a030b8f147485d44a5800a53fc4f940598c32012696c95388013183403f94d71771001602c8049000a17c43a94005800a279c02c80090b2a54244f7406d8f5e1eb495a920c80134ce44888dc700120164024875680b327fc024800513ce00c40198059140e236c4e389cf00da26544fb859d12fe276c25289d305b60a1c8da887f172217842ee86b70be21cfc7548485282215a2252c031005e17f43f6933880db27fc4ef84a513fe171c019803100d9271e27189fe932b1b844ca48db93f6276c46d8b2f006200bc84349959b6e50443d7405993b626544fd88db00b126564ed88db006200cc65d89ef09ba0b944f1497f93b6236e15d89d6809301244eb4887858a276a0e5c5c70e9d012602489ff132a072c2e3c4371299072e0198031009227fc036ccbb13de1d3c26e85f122be278a02cc031006617e43608f8b165d0126018805913de01b450389d7009227ec5fa8c45140624443e38dc70396277a024c9d700da01644f78d6d0f96277c5018a07006200cc0248c751222371c0e5c08b13b5012601785f713a6519c4e789db02da0cac024406d80b227bc0188033002e1ee43df89eb140627ec2f98de912d2353463a4059800a54244f3402d81523e12002c02f006601644f58493000a281c505854d0986235c60f8a0f0f721f0450189df0ec6147466989d680130acc8da40078b8e066470e4005805a01644f58493006200bc019855b0986236c5c88c5313ee00144ff85f90bea27ec4f7868b1be2134c4f14005806600c402c89eb092600bc2ad84c311b62e446298c9d12ee235c4608c1f0ece01b40048007000a25fc44389fb1ada280c28e84fb09fe072c73687790d0219fc08789c6839701644f58493005e00cc2ad84c3193a25dc46d8b91110e27ec6b68a030062314c46b88c1183e25fc509402d80b227ac2498031005e00cc26b89ff005a280c2a684c311ae236c4608b9118ea17742ef89ef0b3a1adc4fb950d0395284e02287630a3a39b43bc84fb09fe086c213810f2245072e3b186550a3a486a016c4d713fe00b43a98d6d13f601644f58493097a00bc01987b9140e3a0c0e59476941f135c4ff802d0ea5016602c8a0b89ae27fa4cac2bb13b5129616689d680b3005c503802d0aaa129446d8c9d172225dc44389fb00b2251626c89ce80b335b450189db06be01644ef4887806200cc3608b310bc1129600b8a070aaa00bc01984c30e8a13644e789db094a427c16f8c1d13f62e745018bf513dd12965038031005e277c64f832b26e500b6252802d13ad129626b862513fd00b626b89ff0be200c401989ef18ea244442b863113de00b44e9888713b510de5a991b486ef135c4f342578a322afa0dcc7430ec6176457140938be2170c58e4091840601fc080840d00c9023e3e48cee811b18bc8a9408995ce35b4574406b81124d8c32b4069976241ca033c6f129d5011e26c8adc808b011c505804514760234a338a0e808f011c0228a3b011a283c03382e1141610ac7ce4067808a28ec0468e57141d012615a8944808f13645114045808e0124033806900d6011460092bb011e) (ReplayFast.packedGroup 6 0x1eca0aac01725c605540844fd38f7a1e2c3c48ecb067e388432787ae9f7b137c53b82db14b93ee619f90709f6b202c42581b29f3b0bbc8f5912700fd3e3e60792689f173da45a08be90c2a1ba49674f7f914a273a7bbc8b110153d9e02988aa9ecb187ca504f61906a101a7adc8b70ff5249e35b86c1169e1152343c803124e1a1a7a3d11525493c961018e1c9ddb009c2bd49a9885635b423389a900853696a5487b91ada2c7c6d294c48ae318a42b84ed98c522c8c2b8d4fd1856001a1b5c57106d53a7e0d585449c73018c9284e278de6197a6a9c77f26d22d2a656c78f04623872609ccad15b12fae04381bb1c4d2f0e1be807e973f48645414b1f8aee4b4401549a9973e119a47fc8ff0c0226a247fca750bee2bf241ac8b9139d1c1626c8a568a8b322c6a98c3a8a0f34a485144cf80be15b41128bc2881718449e743e98f7a2fac3c4853d181d0f8e05c8132800717e400182378b3a1d943608b1f0f3625dc4ba8d4d1236176422b8dc080071d942fc86c107c634c4001891b126e161438c40038bf208dc1f481471016212c40888bf139e1d943608dc127d2000c4b4896b1a9a312c6fd8d0b0e9e1c6c1508181039206ca001ce950eea046c107842509d6271c001840487c717e44ba8979183e37ec1f1877487d317e43b286c10f3a32a44bc8dfb07c7162c38c42378b3a1d94360823712f2429c8a4823f1dda4daa11bc6c11bf62e4438d82371a1502061e08080843b0aec36a86d712d2258c6a88c4b17fa1d3c27195430ba6173c26b880b055a20dc41080a5019d07360c6830b221d0096267807f020e00943b68535183a20d428890610816073474f91eb0d4a1e3a012c4cf043a01fc76c81070106005c1f483e3004a152c2838975183e151495785171e420e9c2f24507802e11549578d0322e2311c94a94f50376184c60940258106041c26783e907c6005c10e8ed9010a144428a85070a2e1ff42f28017255e3c844b18bfd08aa12dc0548025254e254c6508d24804b005c22a9171188e1cb401245e588aa2c249408a9125ce196455d8aa715ee246415a8977096e3b9c054829d263248721f1d56707c50fa6267810701060fa4ab385070106559c26344cf80fe23fc20b88352392080c1b4822f004d0fa600b8ed9043a2ed4957807f020e02141f4854b25024a9c4a985110a2a145c3fe8f2112d23b9c5f18f8713a212dc19580a90bc90fa61f49317255e133c7c392af252a45c462386b7079638e2267c975183e3c8428b8dd287d32c547788b1320d642649e09378843b041c79283e9043a05c49764315960e2a2c15d8aa0843b0cf408383e90a2214cc97192f3043a3c9404285150ffa0c540af837125da038425b43e99e4a041c2a2856b00fe3c940a8833d020e020c76c85170a6a472429b853304120c54971821d26a20dc41f481bb05ba35dc4ea43e982a20dc400b815b0a96020c1f484cf0f9a18541e585ec899f4eac3e5870487d30acc1f482df1f590fa600b92af06961f343858fad04ee133c1f48f2d162a2a9457a8aff151e333c53b4f2da3b63832267cb1322a2133a792c33d00fe041c20b88352332472410192e29e43227c3ba4f1f962a2be49238b02810302045834f1d9626341457a4ed980fe3b6434b8f0b96ba4e045924ed9875e3c7478581071db23a7c9794ed9a546551476c4e9f8106472410388350972009c2058e9e9e3b041c0418f1d23924bcc41a949f097201f4205841700ca081c09680269e3b527c78e4ed9838a172c1178ed89e3b18949514f0b9f0a041c0ae851125e612bc7e94e3f8d8a4d123c0c8b5115e4f140c5805301f61f6a142c31b050a066caa28e3f0f025122142ce3f0f020a1277ec6730ce21fea778cadb24da153400b8ae89ddb4e6449b4ec98a0a1404505851f0ffd3ac67428a7725f22a92162c94d16a60b144718a031d82202a749cfa110f5360e22a8e831bee25dc6a88e49105639cc0608837002611549508c8d1ab234fc2ca8d829ce71344555832b05e120ae22a8ad5157e2ab456c8a8309be0cac6d48b6714a203049508a6a8fc30e3c3f0882a86cf2dfc1b34e6f86063bb2734ca8309262a12661ccc30c4e3ef26f5ce9315892cee59d8ad486ef0ddc5774de5856a28ac6a88a429b5b1f643fd4da795e635b457b4da3900e1fea6c1ce49135e2b8ca608ac5156629c43b38b609ab345ec5424d3f95de2ac45378b67150d30de61b88da910f221c5774d2593462b745f28a829a1329c45fa8a6e92034c446924045808a24022d6c0450b5933960229122912b011475845bf808a16fa002c005008a225211dc0450475336600280452035333e0029270999700140228dac90c300140228860997f011400291e499670114002952484a700141294c91808a00146d34c6b800a01146484c5f808a0014a994565808a00142b242f3808a00141794421800a01142104c49800a0114a7d41c3808a070a4b2c04512c931060228005293130d60228f7e980301140028f7691c7001402288e28dbb011400286dc97f30014022906897cb00140228da28bcb001402285e491db001402288ec9793011469f4735808a001439a4b61808a00145b04bbb808a4d7a12ac04504a92ee60228cb2971f00146844b71800a3bc25b2c045285d1f7602287dc96b7011478e4b3d808a49ba59cc045000a440a598c045000a)) (q (ReplayFast.packedGroup 6 0x3ce0a5815301e51b160fc820315ae198c35c876927d115de1da8b23096e279428b80a922be18a43108a6b15b226c44a78c1f18ba2e2c615904b17522b72235cf7707850fbe0c58a1d002222aa1e3c7690d7237049f4871b29ee287213ac25f04ea08a401583c7140211ec232846b0e42196c8f942f99cee0fbc2bb815101e50afe6659044851f0afc5708c4914da0a3c5738949155e0be457283c1245a2a1217cc08905f22bac3dc91e9150a0be457580890f72249c85e810b0f121984560828f15ce31245368949155e09ac3f982bf15c2269c0c882c916ce0c0454d86c512e2214c7738a411ab616fa362c2f915d602243dc8927217a252455782bf15c21fcc1478ae7189229b413587890cc206441648b6715360c0408589a7113624e46718d351312275c3628d6515c5249e1478ae7189229b44a48aaf04d6022417c8aeb0f721fcc15f8ae105fe249c3308a8503220b245b3cee9113624e46c54927950a0afc570808905f22bac3dc8f0317465474571859505fe0a3c5738949155e1fcc6248a6d03222a6c164826b174a41d419289269293022417c8c6e8b1f462c3c442f99292022417c828f15ce312453682bf15c22a14a5c86f115c627cc54d42f99922226c3f98c4914da2abc1478ae7057e2b8433a8c91127226241358d210b1e0be43b88b6706b93486557828f15ce0afc570867512d233168838a8499232abc15f8ae1189229b48218a8485f3312453682bf15c22abc14782f915cd2526542828f07822b9406a8ae7057e2b8433a80890eda1fcc6248a6d200a331447e8b830f822ecc4b58e371d5e348479081f9067e0bfc76a85171f520bf23f9c2bf18924c94573828fa3f202220cec191056e0a644a48c5d0d02094a044c455189229b415f8ae10e963574560828f01aa463c8fa8089155e06745719377153506766b680d523d247d462482bf192238743bf878303390a3e3f9828f23422b9a3f9c4550e960a3c0448aeb150a2abc15f8ae1189229b44d38a9b237e0bca2b2c3051dd2159217cd25915090a3e22a82bf15c20a3c5758bf515c631247ab42d58d8e273a147c2f91536312422a8a6d155e0af43f982bf15c20cac8d58ae504d61c2c6ae8ac105aa387434d8e1106aa0bfc0cec20322020a3c0ce8cac9c230cac44b8bfd1cd61e7216acc4908aa29b455782bd0656357456082d5112e2ff4650879f15a2152c2589029098d0b565578c4914da115415f8ae123562b941358d5d15820b541aa8a5305fe4da48b44c918e96022415f8c49264a2a6c5368ae1134e1d0c17c8a85155e46fc0c882b704d6537c17f83010f1e19842da88fd120e31645fe8b530fe224dc6408d911921357622a874b1aba022415f8c4915362b8453682f9155e4ddc57184d129fe2b426aed43508aa2bac24f8e3d1536312453689a71aba2abc4768a849abb115457582bf15c246845738bf51ab935be2fb8f2b04a5357602c8ae299e70c0c4eb4cc78ff2202a637d4e515d531266378ac108562b4426c8c48991f2ff46504c6f89be3126a338a529837466c3ce42f98e961f1c17c42bf857e2abc5c2cee528391a561988ff6867b0e5419e42bf857e2a121f8d2a30b860fd41f88cc70d610fc62e183f507e21a547d542bf857e2b04a318411941a507215fc2bf01aa40442088f51001211543df8cf28823283431294a0857f3d4400484550f7e2b9c2088a53141a29b41358a9b056a1ee45758305057e320c0c38b9d0ea21cd69ba85c8857f0c1471e858d21ae0afa208c00908aa3d443dc8aeb1536137c6478ac0857f0c14a8a877880130d2c4d387930012463c57582bf14da104457391bf0e6a2a1454d8967a15a10843ce81a10d6e446a208c96708212d9e15e8a9a92cf0d2c0048aeb134e1adc3608ae30c1a17a454281a1153646fc2104411857e29b40048aeb0f26463c1a58a85153646fc20847f38fe62a6a39ac009057e29b45758ae3150a0d2c4d38a9b237e06ac21042bf950a283415f800915d6269c4b38be515350afe506800915d61e4c8c78a8514a62a6c15f834b237e269c39a8ad123763122004c74b01122a145c294d714da00245b38ae29353535c6b689a9191900260048b8595a22e1460d8ae30f2635b41a58c8d08ce12ec0214c1b950a1d2c0448c1b14da2d9e5b38a9a98372b445c2c4d9141a294a454c6f911511ece3d794b10ca90cf61e9937c85f32ba4a728b7520ca2a1422a844905f20c9454d833d01aa2ba40448d3914a60ae46288d6326fd0cf68328b7508920be419d833d00562a6c1928661150a330c8fa8ae10a8229b46ae81bb15c61bcc8d147ab8eda536c6ff8763231e1eac17e8a85153601fc10282bb00562e14aab920a8f571db46ff876305fe1df44b48c4b165a1aa654284d585762a6a145c39700fd088e04380830aed05d63de87890f1605d489a87b315b6088c60d8c2b0d5214fc0958acb18de1eac7fd828b05b6135452e4c6fa40215dc239923a98371ef40ba8223226a1ecc7e9878b0f12112435782291e123bfc6b7422398da088a3d9cc6f2382088e97087b082eb3f4c3de878b0f120cfc0ba4155844605520baca8f0f7a3fec00b8ae9160e1da42248b0d02ea2bd4615853f1596123457f8aa51a2e3ef20bacb07161a2bfc35c859d0cc2169c2f98e2b0d5e08a47088aa50f6605d416d8a7718362f1a3d9d1d51e12) (ReplayFast.packedGroup 6 0x1514575812128621ab46f84047808e099456e80e9141a3952074c017008e09942ee862d0f7e457c0749511048d0996a84804681d3005c1478acd091a03a458080d51981011e8fc8af701d22c0458785f30bba011c52f94670ea61f04132404781ae506402346918be6242c49b8c771cba4c041e2c7db078916262f985951b7620cc81b890b126e0db4233ce5d078d03a63488d630f821efc2ee94670fce162407484668fcf005c37885e90bce0f3c1e586eda0fa524a074cd630f821efc07485888d23358c97383d10f7e131c91a8e7d0f4a4d3c021462d8ea6177630c86250c6218ac5808af714f22c3c55385dd16124a944858c592aa51776318862b0c5a186431285f104cb29e45538abb057a2c3c1358b0103562bdc2ca89bf152248745d2948904ca1b0c428884f18624a0c62c8c5d179e2d4c44e8bc7142a0a742ee82ad19c619dc181837f013a2d92319c6b726e118b6a258add1a1e0b7c72a458987822d622a6c7bf184d13de00b8345040a388432d843b0a8d12ce37894b888cf51cca5d807681d337d41da8b9d08ce18cc02180e9223212ca1eac3d5247513ae5898b07161a2bfc2ce86b91a6d088e11187b68873111421c850c85e70e4c2e142c9859251f4058854b20d90b26058854b059241b474142c981620b2475294f28593005c22a82d901620bcc72d927f23420b22179cb1f002e4a9c05882d908aa1bb42a5927d0d9606ac179927f00fe0ebc27582df245113ae00b84550a960b643768b1f24fa1b2c95381ab05e62e7493f42f38b3a1f9c2fb904c85b302c42a594511d06115416c86971b710b6693f87931d06152c39291fb04060b6493e8bf50d2249e216cc07f082e389c48782d88593304c5fa927d0cea1e4c741854b0dda1cb458f8e99200a23f45c18bb312d64c0c9de87ea816302c4179854d051d02c627b895309d62c7c05882f31d061efc609826b051e1d8c3b692410c5a1adc37894b51d320c141648cd312d625bc6fd87f10e3e16241ae462d8eda0bcc9208e8301621efc60984eb163e0a3c3b189530a961edc1928b811d31189e42d89ce89ef02c41798e830f7e304c179828f0a3a1bb4332895309d62c7c13580b105e63a0c3df83c11b2625ac6fd871d0b123a6413582c9261913ae179828f0a9a0bcc147876312a61db492084eb1d32334c4b48ee7146a4a9a275c0b105e63a0c3df8ad909ee3b7431381870b4a1bb433282f31d0613ac27b8edd0c4e061c2d286ed01621efc1e0828f0a9e154c56c8bbd0ec6254c31690e51d3118b64d181c10ec625ac4b7836d0fe237049f4817d07fa08340cb9467107e21145288807100605b4131823f06120d622d2d50d0b8913de2758bbd05e60a3c3b180b11d061efc4a985952a163a6433a85f3168a0c144b4896b19be25c46fd8ce117e6114c0c585531016282c41b44eb81620bcc74192a700ce1bb43df83c10c3617340e0828f0ec6254ca858e990cca0c14872896912d63b9c6a8836d056a28d48c68c9b09d62f0432086452122168c2d2820d055a065c04e87d9107d13ae0c386ed01620bcc74187bf07820a3c4a9876d080213ac20184f70b2e169476e85c90b8a4a4c22380650412065c41f87d9013a27fa30fc0af016a36b2179c0b10eda005c3e884550e4a3194953861f24fa1cb474c80b10eda1f44309845512a62c7ca4e82b5060a0cac3af927f113e0bcc00e909c8c3f005c22a8953254e0cac058876d0fa21c9463286ed0a961b2c51889750fce49fc30f92a712a63a6431690ad0eb20b8458f4c658a961a42316d2a712a60cac3168e9921aa29425dec62d15a92c7e3168a6a816302c43a946ed95ae18b62aa854d08aa005c14740b18a961bb474184550aaa18b460980b10cc219946dc8ad68163304c22a85551d061db42a580b122fa145c5de8ad51d4e1b0458f4bbd8c362512058ce83182611542aa80b1163e53cca054b1f982611543af85550be2189c6328e988c5b1bb422a85551d06152c309862d0c3e03c456986911e211bb64a98017051e15342a58bbd15aa1ec43d683470d6e2a6458f86ed0dee304c56b86650c4a18c4569944514d51a468fd86911b7103be1a180ee99230edc2584c6f9da64e5c6a98c6f1c3a14f429a878308e3080c1b4847122b6104c77684c698df3b4c6a9939723ea498a624c3d31c952fbe03f83c91b012f5605c892697532d041e8856b27b92d9e57c8b0b22422c424a4c53f18f909d61688274890f18bc24383f4924f0b6c85847f3837e263437286568297135c0a546c58b2a15de33a8e6082971d2c4ea84dd1632274408f814a83e32b745698ad91d4e37a499a414b95320aec2bb8ad3096e02a43628041096227940a5902507ea28642208065091207c42fa8c3d15a907c6141804105761d3c5cb894f129a0bfc62e8b53053a061c6b081f1155a0684182808b15ba2b7c3528d1e8d8b29ac13ac60303222fba0a5c4b701522a6415d857715a6035c2f8814b0c5e18545358ad5167606ac0c88fa11abe2f54428887b12163a240ea8b7f055a355c01f814308be331a0a5c5f1096e02a42588a99057615dc569874b15b21d3c5cb894f12aa316460f8c5d123637ec7a6829d030e0644535861d2a8e2b545688de915ba38740a586610d3627341e38ad68297551c56882ff15b201fc30e8ad5008217c4362823103d609d407990df05f9)))) (q (q (q (ReplayFast.packedGroup 6 0x1bb655984550ebe299c2ee870b00622aac7b28ab1033a0c2c15b8cce8bbb2acc3b68ab70dda2af400b828f272a1d8c3d38ab10bba37a42ca86750be633440c9818b032225a41cc8a671dce0a3c3b1876d272a00c4555899b1cae519c1598a4d1d76398450589e9083e1ffa3d3c76d00622aac59183b50c4a43d4951950522311bb63b6803115561e4c36792d2879f0c143af876d134a236c60f83cf13062992318cf7b17c9169619584208aef1f7c45d4411813a0aaa1e7c32b056a3d8a02bc3c121e23c82023c5950dd900c602b84110f8a015c02380310f823d42018c03100ae011c00b828f0ec6149c24f862508224a3c1e7896919a644421e7c047002e0a3c3b1848d093e3b9c41b84df228e28d42ce81870b4a2962018c0570062137c2088a5680af011c00b828f0062015c25e87a7113a26043e083cf0ec612342938577153e26bc57e8ab31bd219d43189259056a256c26f89b312d225b46418a71015202d40578a570b3616644b88d5111ee16ac0c9902d1966187c0b089a31e9115de0238017051e00c402b84bd0f4e22744c087c10aee0f3a4d9c047002e0a3c3b1848d0a4e137c730867514b50f3e3b1848d0a4e2bbc4d58a9d15620f3c15a895b09be25a44b1896f015e354441b88a10fe2167c2d087db0fbe20a44d184ff02420d2419492229347207c2a785531317273c067902a930331444c08057113a011c00b828f0ec612342bb8a9d14de2bcc68b8af1115336dc45493708aef011c00b828f091a149c48a85950ec615da4c0c0570f4e22740188047002e0a3c3b1848d0a4e2bbc57e86751cc249d468e944b132240c4559489d808e555402b48459c2a4b023d3c0570062011c00b828f23c22a1c92286ed8ec61234293857680af00c40238017051e1d8c246876d0dda015c38584d103e22cec833405780ae004c3d384d1213e2ab23d3c6ed0062011c00b828f0ec6123429384d115062ceca2b46ed8822015a021d24f15a500c624f8031008639d2362cd6307a2131c3d2931a8087010c111c61b2979010e0238031008618646b183d10f7e3822018c0470c3234a40188223006652ea111d467044500c63e080308447011c30c86c504461bec37e802b234a0f2c03e42238446426a362c0470d8a1e9c30c9467246e17a2362c047093e47c4a8f46318ec60c1496b86c51565177655b8ab11dee2aca1e7c7631cda1de46698b4725ad04a62a88bfd11421e7c89789c909fe04fc6354121813e378a074c3c11b363c8202cc7e70b25011e023941d00b1022653e8cd31529016602380590242011c02c80e908aa127c078828f234202243e2412181d21c2c22a849f01e20a3c3b68cb7213e221c61b85950aa21234090879f29de04a41bbd067218d04a62ca830506162a5453382b7032236ec1294121891a3ada074c455093e03c414785510eda32dc293941d25363c6407480d70026342415b812117ea1b040d58e9f1b3a26ac125879b19f619f433d830d12f60cc4199889513ae3f52090c9af06ed03a63b684df269101663b6812101d2468402c40e98252186402384550eda127c65b82c90bba03a439291a5079e0f2c318879b0d6e1bb42f44631893e04a42ee8725051e25d402b8c1f002637a485c45dd8242127c0f44129808e5072090d4ff008e11543b6852709a22512023c04728ce015a074c527093e1db44c0404788aa127c392828f091a262c023876d196e149c074812112ee25d460f84df19a604a47528ab321da2ac2094d467261d04860748455093e1c941478551131618c43b681211da23ab2090c4551d4a093c044c089222103a624f8725051e262c22a876d006601640448ea5228d015e24f8e74808f283402b8ea5008e28343e2404788aa127c02380e9051e451c044c527134a47346a440478eda127c65b84550a4e011a02bc76d170a04a2023d46b19a6137c6a48963191e2942004c5dd00120224023854b16824a02004c121159a015c44e8047162e2aec4228121011232dc004802328e25244553489d908a33fc044c121159a03c4023924b011212340048af7160216544228b1725aa427c55d8fc3154d21160908acd00122bdc0238b17108a016458080f1232e50f4044405980b251d2422c12100ed1fa6aa0912f139d17760908acd091a26ca283c6c9034e33ea090c5dd0242468431585068fcf31843164737934216da316c80727c91776090862d225a1772316cadd024239522f2c3a10b6d177602385dd18a218c4a7845dd808e002457b8b0f160217ccaa68a7915222a9c132c5951a5a355a090d46714f2002457b8047162e2a9c1328b010356048476a87cb161e31144858fa1152104861328121008e18ac3f442658c320482123c09f09fd04865538a7900122bdc02394850eb219641598a9102422b741239487160104865538759152200241598047290a196453c8af702422c04123ce9316fd04863ac8047162e2a9c0048753290a0acc0908b0f14f22aec32c824715d650c425e82650bca405c03f4265a03e3b3488081ba848f3a7c875854516021cdca384121808e1c2c3e84009808e3d445c280090fa103a631294bd024100263128047170a2a9c32c850722be519c53c8047162e03a45c28abb0c4a1d641598cb70e4a002474f8e67160103a603b92311602011c58b8aa725ce519ca398b9d14f21fa455d82b30356) (ReplayFast.packedGroup 6 0x219c9468807196628ec09a87450f5603dc4028137028a164a25dc71b1f9e1f72252c62922bd11c60198a5287cb48c456043cf89a62b021bdc5a10fbd0d7e570801715f10946a21944d0839081e1288206867301d419c42df8f76211214bc7bd227d093e3308243a93e2e3211cc59518ea090c7da41a58a462372093c7ed05f903c64c38f551ac502263d98a7d01e22a5496c8a7d01e22a540d287cb206602243a88c09173a4a6a078c1a501121d4472b81a501121d445ce8e0714ca0d2c04481a501e2265c54e824f03222a9c252938f04721984340867f1ca62a8c3df86131552049c54f408981e202243ac424f834a1d445328a9d032235b4551826b0f722aa470380f1130e2a7c360903d0cc2093c92b9175051d093e2ca86c10c0225dc4bc897110a635346fd85b703b2251c38f8399007a39420d2c0f11daa26443a98a9514ca29f43158f5115462a740d2823923d22a9a11cc4a524b106965518aa1078248b2093c5651532049c525828e824f14741e740f1824e1d5c0d28a9d152e00c45538d6d15461ee45548239153e03c454d943d24ad08e60938986834b2e74093ca9700622a9c09387b9034a3d4454e41a5952e00c45538d6d15460b84532860114fa064409387b90e4a2a6c246939f05be2a5413582b301ae265c6b18a9f0b2a069411c85b709a224144838c5915321fbc42b893726e212b40ec86b7016a00fc38d8f370fee19e44e342398c020644135839d073e08e4428889903b200fc3fa87f90fb254a4057887310ea2e0c9e287ff24ca05ac181811c84730e7c1ce8c5911aa4f1430f41a58b2a18040c881a52912214462c8c5d07ca16d2093ca9700622a9c6b682e114ca29f41598aa901ca2a740c88127053a12ac54b8031154e35b4170872501ca2a7411c859b1546299453e81910c02093c2db4239856629f455482e114ca2a5c0188aa71ada0b7c39280e5153a064409389971546180454a823906020c0c14e952917f2093c52085b70b32187a127ca9b152e00c45538d6d154623f45fe925709a253fc54c4239952e00c45538d6d01ca52fa093ca9700621c941708a6505be29f41598aa710da2ff4127408985be1d4c0938089002e1f4411c82e11ec902261708a6514fa0b7c54a8127154e12940448aa324b2528454e4127983a0dec3a58a7d05be2a541708a650ea635b4a818aa9153a12ec5518d53024e1adc360907f153d049e3a98d6d0e9629f416f8a9505c22994a818aa9153a12ec6a9835f0ea61e0c17f82e114ca29f40c8950315520b7c15984b501520a5c774887312ee2e0c618812686bf540c554874b14fa0b7c54a82e114ca35b454e84bb06be1e3c29e8e1d2a0611c21afd50315522a6c16f8a9505c229946b68a9d154618041358a9906be244c23d93f300fd12ee5518aa1010248b21bdc2e1283908e611c8a9c86bf35b43a987592a061f1c1708a9514fa0d7c60e828e86bf2a6454f8aa314ca2aa44cb925712ee507454e819109a22ce2127ca9b0f2635b4551925710e630c454a8619170607041278a9701ca2a74a4484d103422f7454c424f95361e4c6b68aa324ae049c25d8a9c824f2a546b68aa304d62a6c3c9925703821d9c30090052912076455081a1007a049c2f486b70c7d02266b68aa7049e299454d84a506be1d646948a9505662aa453e91790a3a02244b18bfd130a0dec0c88a9c86f706240c38d6d154e2a544cb837b15420c1412586d10fd108e66b68aa706be2a543ac8a7d060a0acc1278a65094a064411c8a9b0a3a320a11ccd6d154e00c454b8d2915521d64159835f152a29f4182824f14ca0644929867f0d0219842d38239094a265c8408a9f0aca2a64525cf3f040a080cab391fa8f67292c26c941915311eb6422868d0dc21ecc3d64a4d959612344a049ff94da005c53d48dd8ec623a44b488dc88a32f6450541b98b9a332c4e7871908a206e24fac9590fe225345a9832906920d5a4d9ce1f165d26963878ccb02730d5409c835c933b460c2ed87ff02f642da00dc01b003e07624c1c2c1129e317414d89590fe225345a990c327aa0d843ff809d1f492606160832b113615fc64f489b92fa1fc4319c58d06ad16fe562945d158a00c458087b901ae25245778afd13221d5c53888ff153e0acc2df889b127218cc559826b15122b140188b010f7248b457d8e2d0cc21e2417f835526e250fc87c45bf951229c45778191156626bc4b888531dce290450a8b6f1e8216fa4a4c949158a00c4a598b0092933fc4580803111ca2b1249dcaef132227d453888e71511246603a886a91b730ac05c84b6913b0b6c49d46a387ce1a8c18c88db18991a8e44e86cb0d4522763c983e70f92252448c8c0f0f221a749aa866127722bec6b6889d1efa309495f899d21f924661f387c9123125261f3828705b60c6495846a387ce1f2435b894927720a1c16d92b1181e1a8c046494987ce35b47be87930f9224643e48c0f0f22198434e935524ea016c54549198d4636c246dc3e718fa14ec6b68f7d12921a741b286cb15c61544a66812b24ea4504352889d0f924a449d783251d6e246244ec3e70f264abc65c914c8fd326944b188a10ebe1e7c197912f060a1fa44058827141613fc0908c788bbb227455685dd0ddb519ca0c45dd8bba2a548fc86ec913b17748fc8a950dda519c3e2c4d914991e9e48589751bdd)) (q (ReplayFast.packedGroup 6 0x10ba0aec2052202243c7178109087a4b8a0a8c13715c627144fa8ad103ca079c0ae836302a244e418f41518c2205440ae808514120c6403f83d70ade51b4a1581db03ba0dc21b1c9c503ca079c0a8815d026e2b8c4fa8ad1051e0c6401389c100fe0ba41eb922083cf04dc57189c513ea2b44504857b07b24f9a0f2c13715c627144fa8ad114120a3c5748a8515c2079457387c903ce2b942cb83630af61bac26a8a6d00b61984aa544d5850e185c43c43638f9227141b1828706323c221b1c28f15d22a14536899900b5079e0f28ae7026e2b8c4fa802315a10796570813715c627144fa8ad114120a3c5748a8503ca29b416889b1129e31648028ae503ce15ec1ec847711024ea20f2c70b15c204dc57189c513ea2b445048aed051e2ba454284d50d6e4b9454d82bb06320d8c49e815103ca01fa49ec13710fe2b8a26ac28f15d217fc09b8ae3138a27d45688a0915da24f426a8ae510fe079e4fa8ad1026e2b8c4e2815b17d107961eb85ef1e52079c0f244d5851e2ba454284d51e65282689a920c93eb0a3c26b8ae8938b04dc3848ae293830dd41b887c90fd924f609b8ae30a961c222f3c7bd226a31b4a5b4363864a0cec37983d906c6179c0d085f123a504de1478ae9026e08ea075c62901d50c7e18f87c9063242f4644893d18ae4a449d747278f920c6419f90e90f5e3bfc784872719dd261619f94a71bbd1ea618c87bd067e377c3d78b791dfd04de09b8aeb0f5230941478ae9085231bc46ec4e314a523662ed85df0b3e0f0a3d4ca9b051e2ba4542813715d6309457385cd02aa3614572859d15da1b041a582bb18661ea45368ed915c105566128319272e1ef419f8c890f12387429e853f02a91fa63de87b39b6e36bca9e47a98b2a1ae43f4477d9eee12fa2f4c7bd245504de147876d15d22a144d385e915821df4576918f026e1ea44a78955129a307c5c88bfd1d8e27243d98ae1206a317c46acebf15351ece2f48ac1026e2c8a3d4c28f15d21f442fa8b2315c104de28b877d0bd22b0409b8ae7150a2a6c3b6918f15da1ea475f8977189623523d4c8d5051e2ba44d3894f12aa253460f8b9117fa3b1c3ba8779139219841858df118be2b823bec13715ce0a3c57481cb02951dbe4bf82ac8bd30a3c26e8ae8826f0a3c5748137047713745604137950a0a3c57485f90c021ea411d8137172e2e54611413791ba2a141478ae90c022cbc4a78c5d0bf2383409b851715c218a41da88d9170e172211dc23b0ede04dc2f48ae0826f18041478ae9165e253c62c813684772a141478ae90bf21804597894f183e1ea40e0898512aa37ec62e834b134e0a643d9877d0a56162c11d47b3851e2ba43008b2f129e317433086750f65261646e8870922711fc7df48dd8cc219d488f8ae08f5329b454d828f15d22a143008b2f129a2d4c4aa8b91129e31742fc834b134e06ac4f981cd05520ab457081431122397461987430b3e3ae451386610cf61ffc3ef807f013a0ebc5c544618662118209bc1371399072e3e181cb138248320e5c7c3226e072a27bd3710f52483410284f71c42301246ac601051e2ba43a785f10bea457c5704709851e2ba45a0814a8b630a3c5748ae115ca1c2467c43098b620a7214ac5f51c1906e61478ae9052a06e42ca8309150922f68df879e90e70a3c57491731a4d108618291290841201623b825b29191fa6597894f18b24f144aa8b911bf6246c2fc90050cc64484320871b2602373445e908a8b471e7411f85a28fa31804147874f15d11ece1218ae08123081410180910056456403f45a38c8619142d1842508b21eae7ad840486770cec9d247718cf6368a3a9cae10bea2b8a3a8c28f15d217f43018ae324622b82354c67f138d180614786a915d110a6147814b15d10c2633a82cd031600a20dcc28f15d217fc33a930b129e316414a89551bf6165460f89a70c0210a44c4872104d206e49468cc4837317fc33a930b129e31645e689551b9a2e446fd8c1f05820c243b889f503721d444e243098cea42848838309177510a61478ae90bfe19d4985894f18b20a545e689551bf62e4498091cb1b9a25345a98c1f0582269c21487532142416c88383091776271c5bf87598652273a3a9c675051e2ba42ff930b129e316414a91cb08521804160877113ea2a143a8c5ff261625546fd867517224c044a68b53129e317462c82c1199a282408c8a1a852b0a3c57485ff261625546fd894f183e269c1608675052a460c38d900b04c62a141828a09220e27d408c89d6852b0a3c57485ff261619d414a89a70d8e2bb435e8ae515c6253c60f8c5905820d2c3b6870b0c021d0c2da85b3150a0c1450491070f1a04649468983064a19e63ea90708c030a3c57485ff2616253c60f867516862a1214ac28f15d217fc98582c1052a1802217c6751b261d848b78cf90b2e1afc21787fb10b222dc845864902fa07f2315cd95036918064a68b5312aa37ec4a78c1f0cea341474a8d9113ea1b722f4c28f15d21db426e8ac1076a2c8c71c89e500ca457c2248629012904de09b8295860a2a1209bca850b2a0a3c574813709aa00a209bcbf515da2abc19f828f15d2165426e805b06160c342fc89a705220a54597894f12aa255c4ac8dfb1722373447b9301097604dc39084290ffe3a342b2cbc3074104de62c805b0e1609b43ee871110ca) (ReplayFast.packedGroup 6 0x2ff41e791bf0f390f3e00683cf0aaa0a3c5748137155e2a140a8894d17fa3af41288ae32ade27244058821100e219441f89590fe22d4c4a78c5d059a1e643608a9b011636a45bf90c3035e09bc0cb835b053a05b47e543cf950a05444a68bfd001a0e1609b88bc84a3003409b91bf1536003409b8aaf150a05444a68bfd0f3e152c6398ad116a636a4060886e80230a3c57484e314a613745608011029505461478ae9026e2abc16684dd09ae138c3a78ac115a2294c008c75114da00cc76c8752801b2a14576828f15d204dc55782cd02a22bac0068ae300220e1457384dd165a2b044a683cf04a224fa1e7caed0b2e3b5c572834da60a0a3603f8e1d1ba509461478ae9070a2b9c2d3938d09ba2b043a3828d069a0a3c57485a7271a04dc55782cd15ce2cb44a78c590e8e16cc1cc805b14da1374560807f079e14f430e8250879f04dc557828f15d2169c9c682cd15ce2cb44a78c590e8e16cc1cc84dd09622b021a6c28f15d204dc55782cd165a253c62c85b307321bc49828e1d09610a36330866315ca1bc4982865705de321a008c00d00222b8a10cc6f12a3a440491d846d22b60a342058eda80230f94570400d82a22bac09b8aaf051e2ba41668aed134e0044006838515ce17e459786b90cd2198c3338955129a37ec5c88b531b2e47141c48a9b28464a9472e8219014a02846d48b9706520c0c1a689d70e3d086616687d9107e1fec0cb83031365003609b8aaf051e2ba416689a7070a2b9c2fc8b2f238a1ae47218219129e255423f847d001a028448d8dfb172e370468c83030f550e161478ae904c71eec4228ad1079e09563dd91e2843316742fc8b2f0d72390c4a7895508fe11f448d8b911b82190c6cb8b63070e10140c08576802305445758137155e0a3c57482cd15da269c572821904862b9c2fc8b2f129e25544a6895918ba37ec5a987f11c7e00441928345068e39bc5148a9b089a36a488e90c3018206bc13183391b7609549138ad08673167c2ea87d90e3211fc3fd4263965e25342fc80a5019224fc4eb85d5209100465768137155e0a3c574815115d62b941218ae70bf208641668b2f129e31644d382630672134c18186bd0d261a6434d8ae10b2a16cc1cc8dbb070a004424b849100fe2b445608c49171210bc51484b9040a1bfc17e40118b2a16d40c589dd0022135c41744d386720a3c5748137155e0b341218ae7165e253c62e8c590bf22e5c2d88617158202bc4ee8ae10d26134a30bc42f1f2212c45708399270910be8f4877f085d16c609b8aaf051e2ba4166810b1e822d2c56085758f1e10be7928656867304dc557828f15d2090c57385f9059a2cbc4aa8dfb1c7e2e444d386b729b21c6438d807f026a11fc23e8a3f06fa273c1818b97153602b472e87da84c72bb409b8aaf051e2ba40a88aeb15ca090c57385f904320b3459789551bf638fc4ac87f11722253c62e8c59134e0bfc8f5841f04c61adca6c8d350e321c6c09a847d04d228fc4e78e6f1082229419c89b31cba065c7a085950b660e141d04263863a0bbc5b5421995ca05445758aed085e04dc557828f15d20b342fc8b2f129a25645a987f10aea08641928345068e0d84737835506ae28a454d826302ca11346d489cf09ba2e5c04e8f34843315d41478ae9026e2abc1668b2f15ca2bac30b8137155e0a3c5748aeb23d6107c18d894f18ba0b344d3829904322b0470e8c4e843308644a78c5d129a3d043fd86870b2a062c2d846178cc21e3c375861689a7134c32b46eb8cc20a3c57487890f4a01fc4fe814a8aeb0a3c5748137155e0b34597894d16a625546fd85f90cc22b9457589a705fe0c0418185750f121af435b87a529b204d454d8d7b13ae1c7c1a68da9018213240a546bd85fe1e3c30bc6570406387456084d3851e2ba410287b7241a134c56845758aea2b922d8c9eb127d15d61a394d90cc24c222b7c119172d10be57382438f761eb20a8caed02a206e45728137155e0c141478ae9059a10a44a78c1f18ba2d0c3308243085d135630a94d2885f0a3c5748137155e06e45728429129e307c76389a719a614ac5709035100621ac166952b12b21fc462e8305085e16348d8442f95c20a3c5748137155e0b3483d4429851e2ba426b87d115a217c491e915f0ea505460dc8137155e0c14576815115c610a4570842f16421f42217c137155e0c14576815115c610a457081b9129e307c5a191df0cc237c45734429851e2ba42fa8d0518421f420a8c635026e2abc3b6828f15d22a6c0a88ae70dce0f9457091c319aa29b40a5931b0e110f9691881b9851e08ec5744151851e2ba409b8aaf03722b8426e83e4826f04dc57181510e110d8e0f28557139d0c7e2ac8ef90f35079e0c88f5883bb0cfc64a4151851e2ba40a881dd0f2615d40a8815b026e2fa457141e5929e253460f8bfd10121e6a0eecaed0ae6052a0a8c54b051e054409b8ae315d210a40ee8aed231e15ec22681e515c2079c3018a6d006623720f3c28f02a22bac3008ae9150a269c3e888731aea253c4a68245183e2ff481a8ced1d8e271c46a89ce83cb07742bd8477026e2b8c04391ec83bb04dc5718429241a1bf47c98ae1026e2b8c214920d068208cc147815115d618045748a850696269caa48ae7271a2cb433a894f12aa316460f891b1bf621c40ae8ae50b62363488b84bb0d7a))) (q (q (ReplayFast.packedGroup 6 0x40cc3004687a3d2302c322c78316d2387230bc00d08aa1d9c0708e8308761adc175808900124904692824b155a1e6c17f94851daa25d417e8729183e080c0098de900ca2b4c1d58b768bab30ec156935d15590c6e2ea807e81c310ec070831b00fe27941c9839122564d6426584c7286239ec06884770af50c6e03f831b00ca0eac20693ca8637038418d84b10b63497c03f431b85d603842d8831b0406018c03f8b5d0a8d16c610182fd00fe0da45ae83951079038621d82eb0b62193c32691fd00fe0bf430b806516963b3411480e127960e4426385091c71038625884b507223e5c26584c701c2037ca1f93ad0ead185e02f8e211f1110ee21d820300fe15c42d880650bab0e9c4f245b1889242122b8c655166610344f28064887710eca30807e887710ec03f86370cbd10ee1758e210876195c5a585468877112421d865a85d70bdc2b885d500fe0bd41758e250b62197c1ca8413098e51642bd42eb80fe0bd417585d50ae2003419280890c2e35b48f48c711d06115465787670f3e25d446086450a2e1dfc95a86570cba1c1c1fb839509f6124c7348aad056a15140d08bd68c8b45a402f828c8c6f0e4c258461785ea17542b8800d00121d8c30b865f0cba1adc2d88661068e115431f90e712e9185e03f8571081a0e4c4f4460192b617722eac07f067e11548fa8009067615c4006841305ea197c32e86b70cc206a22d8d4d9215d15c62b8833b0c6e10548e48515100a45aa2b8c025002e42bc94390d1239115960048d6d11fe369c57785fb14dd134e2fb84d289ef11543b3851d0aa203a2269c6070f4d11c6360842f922a2b22214cd95078d100ea338a7087cb26ac2f98bf2851f05941978356850b479c14781b90aa2003460e854b050a1e3c6898510851f17a43dc8ab884c728fc15a835d25320c046d141b988aa2c520a8c40307fa36b209bc14b09c600cc53040118636080c0a2400d851e2ba409b8aaf001a1d0c0dc8aeb150a0b340a8894f0272361426e84e3029600445608a5323d21f4c6a98df115c23c5c0c88a6d046318bc8894219859a33320a2c283046104e60dc8aeb051e2ba4131813915c206e45758a8502a2253c62e828f15d204dc55782cd134e333410c9121073205141f2842900a622ac1478ae909ba1592214ca8503722bac0a8894f18b24014536828f15d204dc55785ff12ae23dc4aa8dfb001a1d0c79b847f251a1ae470d814b08e22b8a1f2c1b915d62a140a8894f18ba0a3c5748137155e0b341818f4105363774560438590b222dc0fe908b0c8905160a2813915c20a3c57485ff026e2abc0dc8aeb150a05444aa8dfb0432198c229854b047600343a1894f18b22d440c59005059a448462e8ccd129a2d4c48d89cf00ea216c45c884d03fa474432286b70d7206d454d91b9223908ee35f9344843304e4570828f15d217fc3c981b915d62a140a889590fe2255c47b89551722253c62e8137155e0b340068743134e20ec3b5821915c608ec4b283031cde05ac14d942906ba269408c87150bb227ec2c9423b84322b8c4d3828f15d204dc557800d0e862a1416681b915d605444a78c5d02722b843c9883b047629b462c870b139a0e6426e84e302962b0452984b106d612dc020853d09122fba15fc303053505160dc8aeb150a05444a68b53026e2abc0a281471b522a6a10cc9a7051e2ba409b8aaf001a1d0c54282cd03722bac0a8894f18ba04e45708793107608ec10c8a6c8477064402d82750532045c4b2421995ca0a3c574861d247a052a09cc79303722bac006823b0c6a090c349883b0ed62b9c09c821915c504e60dc8aeb0d2604e453681b915d60a3c57484dd1db22b0209cc1b915d62a140a889590fe225545c88dfb129e317409b8aaf051e2ba4166800d0e86269c5b7826b070a1e3c09c83030ff611fc82286b7260a137470e8ac0827309ac2fc942906ba04e40b589d7057d0e1617f91eb06ba107c0b587fa847706e4575828f15d22b941f28ae3047629b41c2826384c62b9a1c2c1b915d62a140a8895517224a9454d423b95ca0f94571828f15d208ec1c281b915d610a43c78c9123d510a60dc857115d50e160dc8aeb150a05444aa8b911bf6253c48d828f15d204dc55782cd134e1984615869d02162b9c2fc8d970d7208747218b631a3211fc3fd8859116e411c4918644837306e45424251938e45b210ec5f90d8643ea0dcc137155e0c14006876d231e3864300828f15d21374271814b1582294c2148fc5129e0d1437c8c5d20260a6c27b8f7a801b06e41478ae9026e2abc542825115d60c140068981153506e61478ae909c6294c0a58a8504a22bac0dc8137155e0c14166800d19a6308c3a88a6d00662a6c1c2821d15c5102e3ce889b23290e165428137155e09445758305051e2ba40068a9b237e26048ca4251801a04dc5578a8502a225345a9825101162a6a128c00d150a05444a68bfd04a20e121e7c43116b509461478ae904a22b8c1e785f5026e2abc0068a8502a225345fe8ebd2ade27244e7894f059a1554205800b001e35ac8fb8830881700342aa828f15d2094457183cf0b2a04dc5578a8502a225345fe8ebd2ade2724405884b12b21fc45a9894f18ba316416689a7081610bc737879d13be06cc2718da9127e12e605289d2885f04dc8df800c88170b348e743cf826e00345428151129a) (ReplayFast.packedGroup 6 0x5fc3a3849912fe12fc2f0417f906e140c0bf838f0fbd02766a882b50ec6002c24d809d106e0ab42ca85d10356460c0cb4247849a126c123424d856a095c1268e1b02da11fc23e8262849b093405b425782d604342c9835d09fe11f438887170e8e12644bf85da849b206447084e484972aac54082b505e239bc2088361016e4584067421b86920ca48b3406780ce1bc47ff8f93158504ae086809f02fe0e3c3ef87d91052205c09080b706520d82092c0bd001200c40708aab133e1c9400687631c7a022472482d9157e2a046698305056a256c4b489631906354441b88a119d605fc27f84fb013e1f840904101817a002401880e101b32aac392800d0ec638f40448455299e327c4ba8c1f19a62a0205ec0e10e4a0034080821b08aa1d9c06c80bd16ea35b4092824d0f1e1504125897700fe095c880812a84af1c946b6842f1aa2003422a876701121d2c1898257298e2acc41b8595135234fa12bc00d02f2022c24693892999093605e8f9c849737dc3cd91010d6e01fc0dd921e84371ee445441258e96152c10d81250371086e07087250aa20032095c1bb242d036608084bd017a2dd40708725001a022428b81330f1e223417f831d23d61ee420f84550ece0cac06c879d0d6e0bbc8db40d9826625f43f889771aa23b9c195851f0a32267c54082f1056a430c06c829b051e271c40f8fca820302f45ba8d6d01c21c9400680890256040428b878f111a0bfc3dc84550ece04cc1958c9f2a1625f43f8821b1e9e0d54135851914d1086e0068257011211543b38133193e25dc6a88e730a32060ea338e648267146455541018256038405e8b750202150444687b908aa1c94724800d01121d2c10d81791e01040605e80e10e4a040409987b91d9e54745d18f02826704cc09580e10e4a392400680890e9611540bc80e1017a2dd410d41798ece0ad464f83231f8635544bb89750032060c77388c109fe13ec051813d071e1f7c4148121057e03fa099c0e128a904060708725017a2dd4a2a8d6d029e1ee43c482ff020104ae07087250a963a0c092cd110f7204cc3d841019ada04040448e49029e1ee4661812b15562b0c0928a68829f1734125412b9ada17347248cc30496040485c808928d604942688a6a824b16545d393408203004c9b040bd969602f4446812516e635b4080864f05fa096c099812b029e11dc323414f8c9e038439287071dda2d02095c0e102022d2c05e888d024a2dcc32782fd026604ac2a0869b2a3e1c946b6824d049504ce37b9458820302f444680e10a8235b439281010266053c12587af1a220bd4a529458829f01fc3c282f50676104c32f4133820201fc5b980e1017a22342a08b4b024a04cc6b687250bde0e5432f820505ea3a2c5a782ea820301fc5b980e1017a22342a08b4b024a04cc9b8921f020104ce83e923705f9040603f83c91696042c34986611ada03843928101026604d49a1920305f504ce2bd84c6820335b405e80e10d261d5c1598725001a11543b3808900fe2d2c08586610826131c32f854b05ea480c26582fb1bee03041998db4817b2d2c08586930cc235b40708725001a02243dc87c708aa1d9c03f80bd02f2021c175831b07a6158419995071bee25dc4ba897912fa132c6a888c11bf61fc406082f705e102f60708725001a1ee422a876701121f1c5a5810b0d262dcc3308d6d0d6e193c19c8eed017a2d0417d84c70ac20eec3cd897712ea25e44be8d4d118237ec3f8842f05ee3fcc56140bd81c21c946b687b90f8e01fc19c864f0efe2dcc5a5824b0dea00ac08082fd029e04cc05e83cb0c32519c8d2433988ee11d437984c7049505e65a5810b0d2619840708179040a00ac09a807f06371f1c3dc8d6d0e4a0bac17d83d72a0d0bee00684550aa200343b380891bee25dc4ba897912fa25c46a888c11bf61fc421782f7133e2a045558ac3158a0ad46bd85f3278a11c44eb871885ef10bc7738971001a1d9c246883723c20bdc57789af1566375c5b0840285ef00343b385a107ca16545588eab06560c8c15a8d5509fe430c05185d106710bae12583cb2a0d092e00684550ece02246c18e7482f30384392800d0f7211543b380890efe1f1c5a58b731ada524c776865f07ee0e540bc82fd01ee131c7248e830a0a23044ba8c9f043751ac55541798e4a003422a876701120bdc0bc8083029e4d0c09980bd2a0e360a0bcc00d08aa1d9c04480970bde131c6c1817926f5038603f821b05d60bec125865d072603847108f9481c3086c17d824b0cba0e4c20683f71e1603dc258800d01c210ec35b85170a8e31c422a8e830ece14048a2879a84970bac10d82fb1ba638845a584490cc2038421d86b70012145c16c85471b3a3a3a10dc43b05d601fc10d864f05fa08bc8a084b10756019409684b4843701fc18d821b049612da145c64523d1092e1d585b100c9086e175843b00fe3c2c006831b06fa038435b8089015202ec343800905b2185c3b18637040608143298065083e0eac14584b116ee0eec28b821b0dc21bc481980130c022a1c54485f31c01086e23a83bb0d6e086ca428ed50e52178c383421b88aa022424980090ec61d2c94a897712ea36741258c9d106e230410d92d7098613fc2cd80190196043c6d6463785fa19745e586368c2f038454182eb0d0e002421d8089001a490430b87630de2)) (q (ReplayFast.packedGroup 6 0x39746e083870c3d020e392800d091a010c37695090eda1594012806724ea022422a93d30aa23f0c70740258dda54240338025183a34e418c87c70f0a163c71280d2804b1bb4a84804301120024018802515922b145348ac313e62a02012c0432a1202f422a8067258a1aac00483c10dda03540448083001a00940099485013634242f880991e32145c8e482b7096e32a43f5820901520ccc4b4896b213a25c46fd830d27ae278a012c02501a701fc06984cb072248a205ed06d206615cc03f80d30afa132a041c067010502c6392800d091a254422a407b9c6a2b22024ce351b664a92021c0b10cc2010c024949f2915010e05e80b10cc2010c03380d501121d2c44f80091ada30745ba878f0f120f046d5800d0a2e1ee422a85510f3625dc4b894ff266601a4249801302f201ea05ec61900ce02c405e889f0012198402491eb0a7a1e1c3dc845501aa35b41e08c1d001a15443cd89771dce36ac17f8e8081b3198c53940bd81621984021860d0b8a08ac0cd40b18086012472d80bd001a012402180b1004a184c03f90171742510a05ec0b119fe02c405e86130086336a05ec06701aa02c46b68009017a1dd44b18bfd09ce184c02194851a521154a61855103521adc31e8f69128902f60588d6d0a3a0022058c0b129ba019c0588c1d001a53fc1e0804301aa02243a584551d061e6c4bb897912e237ec0788619290a004c9999407092601ec0bc94ff00ce02c460e8e8301aa0f0422a879b12ee003402180890a2e41949998493106e1a8422a80670782035404489870c320acc67d81a1187a17b2058c04900ce02c400b83b122c6017c7f040b19ac653fc00482c900ce0f0406a800d01621f0422a80e90f36490470b89ed12ee124c80340b1801a01244c382b329fe002416480670782010c24f80d50112542c9998e6d0a3a439c249896912c6226449b94151dce2284a0384ff193620dc05883b9060a24bc0958a3481631c6c9668597156a436c539409b99fa5212041c4f7001101ee53382c31569010e85282230e5a33d404d8b9f011233d4041800900ce0354006889f1cda01ec0d08969193a02c430d80bd092617b41dd8043098502f603380d519ea02240418009001a227c73689691dce504c64d896f0fe201ec4b688f71aa202c430d924115a62ab47a98a511c3639841828a3523523aeca6490cf0436064c69489d7264101ee03380d501120024006889f1cda25a4a098b9f1aa20ab4021c89f001a1474021807b155a294406d892e813748c40244083809233d4215944f246201a604494130f7211540338d6d0782307406a863f12ee35445cf85d512fa1fc44ba891b1dce0034021806900f7124c26c88370b2e2962034cc9b15ae2b645568a51177e4c0c19590c31cde423c11e8cbe8093012401880090106012401880091ada1c94033806900f63a2c3e383190676163c3068bea80f701a40248031001235b4392800d091a019c06a807b14fe2ad455b8a671a560394558407b809200c40048d6d00d2022422a806707821c94006848d0e9614642a8817914c63234942406988aa01240188009185201a4a33911080d3186c024872501120034246874b0a32154426f817900f62922024c725001a019c06a8089133e2b1c0248aab00d200246b683c115922a0415a809b08aa0caca678c8b064615144bb897512fa3b9c48d87f1218639bc05e80d91586373c2cb89cb177e3f0c1fe818108a21ffa06cd4d7030502f61e0941d21c5026e0348009010753443dc951e80d301245558067158e1c9400680d500d2020c04d83c11592199471a896b1bf634d453486c5157e1364a29409b8c261b9c5d687bf0e56523c5d892131afa1cfc23981e10bd5020e3b6804901b101a604d8a81010629a42f8876d00922aac392800d00ce0354044874b1c7a334c4b18bfd191606e43738d7d0f7e01a204dc0891502020c53485f100922aac0338ac70e960f0456491df0eba25a44b181b91dce28d40c3809b0e6a2b0a04dc067158e1c9406a85970d8a392449f4083950207040248aab00ce2b1c06a8089010619ac7ff8a351dce25a492a408380922aac1828089057a17c43b68067158e267c39280d50e962b0c04181b91c7a334c641896b12de061c0c681cf1bf61fc42e28ce306ba0d54330816b064a0c9c2a683c11592275c38e4083865623b48568967214e1d6a024c0831ac618643e58048810707a40718a810e4a39245348067158e03545648d2b283a2b0a033c0e10e4a003404480bd001200c43b1899f00ce0d2c0718a690106026c5618a811ffe0adc4f98ac9235e11540ce830d0616094c62c8c1f1e263e04676805311560e8204dc0bd001200c4070806701c65072041c0bd001200c4070806701c61c940068ac509661154041860d234a026c35b81a90cc240a4a45409b8c1a381476d907d22b6197a041c0e1017a00240188ac51586019c071809b010606ec341806701c202f400480310e4a0034a25845500fe487c35b86df035219d4564409b81c21c9430c809b020308148809357121d027662089ce80cf038405e8009006204040929555159212f4555899f0e4a00343b18e3d01121d2c5408cd3060a0ad44ad896912d6258c4b6896f190635446a68dfb114223dc3f88067158a35ec10d824b064a091c2a5854f0f6e202c4e786b7108622c44138121013a) (ReplayFast.packedGroup 6 0x392403380d51c7a398201ac0070e4a00642d3834b0086019c06a803501322b1453493890bee02f40048e3d23f2015a05ec0671ada0f0487140998026019c00c85a7069600c40048d6d078213449994035800e1c94006801300ce010c00c8e030696022422a832b21d63c42003c013000e35b400482c900ce00642d3889f011247e422a90210a2e05da003c0190b4e00d41a58099002602f40338ad7003200942d3803529e6020c2f98007001a127c0218e0301aa00240f8924121ce25a44b5805719a224dc4b8836d085102f600c8067006a53cc003800d0086380c06a80bd2a4e0022069c62703f902f600c85a7006a0d2c04cd467002601a462840838026542a003c0132a1600642d38067258a36ac04482b5006a004c3a5866315ae001ca7381b8806b019c1e080250086006470185a70696004c06a808911fe00d49628c1d001a4ccc2498c1901b229d201ac0670782004ca858025093e019c00c801301aa0224a228a6b14e6020c0048bf5006a27fa041c067003200940098089288a29ac539849f01aa3074006803589261622012c0190086019c57d802507822bf406d804300262b54a338704804b019c0218afb003235b4004866b002602245de802508aa0cac9c99378804b35b4004801300862b5400c85a700ce035400b81390f7e1c1428e893a8033010c3a58019037200943a58019037247e43a580190372005c09c803501060024472801300ce02245788ad3113e2bcc87384d912162954952946714dd020e009804300ce0224a5487b9064a44fca858af115a62a1c15a8f4714de264492740358e9600640dc8013006a42e401894b3001100d601a80430e9600640dc80250026019c0448ac715862b2404194a915020c94a2f82b51e8e29a2041c013002e2afc0338ac702720354044800900921364a2d8a68806b1d2c00c81b91ada00240188035158500964a48aee80330d2c021801300ce03540448793065600940048d6d183a4adc4bb8d51003220ac7398d83029e347473240198026010c03380d5004a022419580091ada4adc4be87f112ee35346a88c1d2a161e4c741800d07820d2c3a58083223a36a400c82b501322b545698ad70d9a35ec0d7859d1cde28345288361211e05b406182ff060205444eb86511d6631a204cc089069600940048083002630743c98e83001a1d2c24981790a2e02640218b2315dd02663a5808900ce03540128009183a00340218013065635b495b89750f263a0c249834b010605e428b894116462bc2041cc1d1ada010c6ac8ed9150d001e0338c1d1ada0d2c0218661010636ac6ac8b230c4a001a041c66100ce307400684930026010c06a8089065635b495b897d0fe21e4c741874b02f2145c3c782ff0c650096044834b00ce0354012897712ea3b9c6a88c1f013202f40418cd3056a326c28b86308107019c041889e817b00c4044801300861c944cf8ac51c92290c540409980ce03541a5802512ea307c5a18a87069600944ba806701aa307c5a189771aa2020e044832b0026010c5448d67173e283453140258086004c03380d5059245c2009c0670112542437680131ada55540048455113e00940418ab114de0af47718a8681070094a8480131ada555422a86ed0086221c37680670026555422a804301324ee401280832a1235b4004889f24ea035404486cb035617dc55a934d0c0e0af443d8975055e3c8c6814099804a020c0339509002635b4004889f2aaa1154376804324ea035404c80bd156a134c53340bd8132004c6b680090106019ca84889f0086555422a86ed24ea0354044832b126a3f24654879d0ca2263c28b897712ea1094258863112e2307c48d83991d2a0c1c32185b9023605f45dd4099802635b401295090086555422a86ed110d009600987cb0049020e0339509002635b4004889f0062010caaa84550e4a4afc0d48ac0804b3154009c083004a019c1e086ed2a12010c04480990aca02f40098ab314fe09945334013817a019c37680250132002460e800d00860354044801308aa1544189905119460c8a009c0bd2a12019c1e086ed004a02640048c1d001a010c2b2808324ea12f406a80890f721d5c171801301a62bec06dce4d1511034e7a7849f01a6263c5398a630cc6162424c849b0d22316448d8f170b660fbc5e040d3a88a09946d540bdaa12019c1e086ed004a02640048c1d001a010c2b2927501aa02244d58ab115e22a1c5798a6f15de4f4c9668f4f03564a943dc8ba5121624443ab8d17031228f442b82e309361f640eb80d71fdd026603386ed2a12010c06a80890132005c09c80bd15e22bcc537804915dd02f603380d50086542493a80830dda23fc44f8607126e026400b8139004a0f04044851d1cda25a44b885b3073212dc0548601274102660339509113e020c01286ed008649d406a808908aa4f4c47f82a68107009403383c10dda54240218089013202f4018800905c61d5c3dc8082817b2b245628a6915862aac6e7944481331c9400686ed0086019c06a8089002602640048031158e2b140248a688133004c012806707821bb4a8493830dda010c03380d50e4a003424695090eda15940098025078249d404480830f7216fc2c7875729c20bfc8f582b3083e02645318dab288a2a1a04ccc1910661d244c78a7314de2e0c5c8836d10ee36f433193c50536))))) (q (q (q (q (ReplayFast.packedGroup 6 0x343b19513008502265898069a41a052a021c015001a1d8c0218661154e0224033800700d237fc00a800d0ec62bdc589918f0e864dc45c4802b040a1f541a5815d15224aac58082bb04f62cbc12e894d03422d4c92382ad0552050c44840898cc2010c00a800d0ec62a9c034918f010e019c90687b680cf001c00a80668107001c33c4069800e00540068763162649346ff8af7231e45cc31a8743064a0d141a3833f00562aec22682c1261600a40138955129a05ec6fd8b531b220aac0418add019a01a403a86dd109a450c0da4083800e463c3ea937080d3001c589930b129a2d4c4df8bc3146d010e0038015001a1d8c58980431ed24c5a021c015001a1d8c5538af71602010c0038015001a1d8c589870b231e45cc31a91ad15760b04193832900d232ec923845f0db601ee408893280d300548c78325001a1d8c0d0807b00b9010e0038015001a1d8c5898b010bea2a9c766810b0cc226fc8c78743008646b455d82c12616009c4a7894d12b206c40d78c5916a61fc42da85b3055643040608069068a0d1c015844d244e2b7406680cb013901a600a918f00d201ee42287b70e6652bc9064069800e019e00687632a1d0176003950e8087001c00a800d0ec62a9c589918f034246bc55d802785822d5c985401580fe001c00b8027020e041420b80150086143402b86e3033d015e225932c8087001c00b8015004e0414284913b1649005600384e7004e015c0338417020e04143a1875f162601748be8b250cc23b346ff924d0086253c4aa8c59172216cc1cc83971c620eec00a8947040a243c5804043800e005c01380571626041402e8b251d9a49348be8417020e1d3c0218203089611dc00a890f1e320aec94d406795ee1d7c1af4043800e105c00b8027020e041403280430a1a47ec21c844916fa2c641cb86e307ae0cf2021c007002e009c082806500ae105c0838509164a3b342238e31002a081448792df00ce1d7c02184b11599019e0328b25088e12c42bc4027802e01fc20b80670a261d7c0dc8027239215e2013cc11082e009a033c4171822144c0338027804e112a033c0071626472496e402788ee080c1b4822f05fa009c12d801480bb0414285807f00ae017471d92ee80bb001c03f805715ee142c0838b130dc6493402e80150dea4d64580866108921ad48ff8743129e255462c8b910b660e64699405d800e01fc02b8b13020e1b8c9268b0f0d6e2bdc28581050e861bcc23a8b0100ba25841cc844500ca0da4114822d0cc216cc47e8b8318b22f3c4aa89370bb61d3c38d81a1056607240f78a7880af041c08284170d2e4d2c9ac8065081200aa021c00709ba2c4a018c6ef005500465548b1700622c446128abd14c206e44e182c122722be45498057129e317448d8219008602a405c8275053a3d3414d8c7d14f6061c17f83031d461e3c0068e1d002205145858d8503f2165c6dd849b141605443ff866d0c91015e0dc874f257217d409b8b028087047c25b4031800e298458b81b90e162a4c975803115f226b418c8f85006b02a405c8c2b0f1e12bc6e285c28063001c54981b90bfe169c3858a61162e270c24f80310a6a38744d6800d04120d2c637874f16162d9c4a786630b2e28f41cc8029096e062c0548b97006a36146dd40358936282c3ec888911460c4402783a0806306e425a84b1015202e41cc8b971f6e2d9a012ca090bcd006600b813880273b2428d8500801325dc4308d14800f001c8d0801300ae00241648007006a010c03380d50782009422a93b312ee353404186cd00ae0024003802500ce0354009804308aa0b249d98975183e0064763803100d2145c295851d001a1b3c02b800900ce03540098043000e009422a82c9276625d460f80191fc600c44bb8d511dce00d404492750d56342441b809b056e125c24a93491936031c3ff82ad03461f7a034c0570012019c06a80130086001c012845505924ecc4ba8c1f00621b3c0744057800e00d404480190086004c03380d51ada30743e394e50f0a0f0400684551d060c94a8587a312ee35446a686cd0926078c76a8a46800f00d40448019000e004c0218067155a2ad455985dd14ce002415b8d6d156e511c7a38b91064a25e4a54915d08a900d60038013006a002402b8aad00d20b843e2406980ce307400680070026015c556849300862acc55a89530eae1ee4633845480af0b7460440358032001c0218eeb0bb9006601a91a1003100d60038a7f002600d45418d39243100d60128034806300c403380d50e4a2b1c03d8ac0806b002401880431e321b3c54040258026010c03387c11309006653f80078696010c009806701aa022400c85a7000e1c9401a8057006200246b68541004a026433087870f72360c0344099800e1c9402b8031001235b404180131c92019c02180191c0603542f980b10132008481b40b180ce00d40098ad728ce3eca04cc06700ae00c40048d6d0782001c3928083001a004c72480430032380c2d380d5011202c4a548da50f720c94226858f23d6107c2f98dc3106e40dc6dd883306fe247449c890b1b9a2efc68c8b631cba411c42f88b30fc601d440183c3019603ec2ae81651019015e0038725001a004c72480190b4e010c03380d501122b1c56280571ada0f045648dcf0b11015e03380190b4e002444f80070086380c00480130e4a) (ReplayFast.packedGroup 6 0x124c54180251512375423343778f7a006476990711502478484442c5852e2a0426e8138819b033416242bd891a0dda139ce97038a0af40f4404da42209ca025c04d009501263b1804889670f9425940038cca000a1eac6fb07a915960e587268a8f017c9a544e789ce151a2a1c4e70af5144e27385428213139c084441d89ce107220cc4e708310036289800c8a1b143400645118a220032299c533001914de29b800c8a7714ec006450b8a160032081c10300191426284800c820b04140064107820e003229ac535001914e629c800c8ac315ac0064415882a00322aec5670019105e20b800c881f103c006454d8eda00545a245458eda005476345418eda005459b451b8eda005466945158e16024200fc01f1339070e3b1956c8097012c0e1401b80362cf2205c75f081509962fb82648a1f0cac6f24001800230d2004c7610011141e15d8caa8a0b0cc428344f78eca3362275d125196513563b1900889a71d8ca0a41f38c3a07ca259d4711fd111de5d48f0c88e700547f244718ec6496a237cc2d027111b677a818288bf005459f4455a556060a225c62314090f5604383d48893018c7c7401d803a187a21dc7672a8110e69fc80f0885f007c60041f58c5207d201cc61d007100860108bf8856b0ad48c6442b803e16b2212d1411ff5104e3149438881b403c0c144098dce446a201c53d189d0fe6a9081c487c30f840a743efa88204e21f5ccd702b90f96926818287af2e6409c43d3992e03621e0c91f029d0ee68a881828763393c0dc43ab93e203621cacb27029d0e4e5958138871f3a140f4437f8752409a1afc50f00190d5628a800c868b37c4540433d87ce06f407881cf01b239643b28fcd177d0ce62fc85da863b1d3c2fa93f8800f001c7be431b800e293218ac00706290c4e0038bb485f7001c75842f7800e242217ac0071e3d0bc60038ef082eb001c0ba42ef800e3c72175c00709d50ba600389ac833f001c0cf4045800e0112049c00701250b9e0038f9a85c7001c99742e1800e2dea16ec0071a0d0b6600394968593001c85542c3800e404a15fc007119d0ade003926a855f001c83542a7800e4b8212ec0072131096e00393c084af001c5944253800e4b7a126c00726b5092e0038f86848f001c9314243800e3f9a114c00713f1089e00389d08447001c4ea421b800e26f20f7c007199107a60038a7683c7001c4dd41e1800e2ae20ebc0070fa5073e0038b068393001c17441c5800e2a920dec0071619067600387cc831b001c3e74183800e2c4a0bfc0070fa905760038ada82a7001c58c414f800e2b2a09cc007151d04ae0038a5c81e3001c57f40d9800e2bd2048c0071639015e0038b13002e06e400a80910a961544006805724ee1b8a02bc007002a005c589809103721544006854b22fa43cc082805700fd02460038017037202440038acb0a4e37b44ba409d9d7a44bc4034091993e2a9200bc0d901e2027412180910dc2052c003865507ee005400b813915ea2bfc56d80bd0b2a124c41b88e8824b14745484101a22627c2078c09d0dc22f4c07840ffa3b64eda078c6e1241a1edc07883cd28b103c690684c681d3124c730409d8dc2005c04e8b89108a1cbc399873101d20dac3708b89002e516401587b7040a0974237865f037a0e541c983ea81cb0b042fa874f129e31648e585950b6a25643f8894d16a6230402d818b032636ec7898d7b0936282c3ed882910d21ffc137851b09c6108c67189a301b703fc280409d8296001c7668661048602740488015002e04e43858b1315ea39b473f896912de3b9c3f880e501b6165406c8afe81d30404606802a81cb042c00b8139000e2a9424c849b091a26ec1a593c1151e2ed44738a3516e2062c0c9816d01c3282c1fc40db800e090c58980170cc239fc00a8e60813b001c121809d235e2ae204ec091002e18d43858015235e2ac455d9395013a036455980070bea16544cd801702721e4c54a8b29184638343a7830d061619fc4a78955129a1fec3ff8dbb17222d4c4958a0b035e397463a845f1d821b6a06cc6e109a902768d78a7e8123027417a809d0dc21a2c32a809101b23e9c2e586230389036634593bf00fd03562b8807e81632e24102802b241a02c205ec007002e04e456d84931de200545898e7f09f502c6209846d26290276345933c8133227c7364089800e3534625874f2155019e0038b13160e2bd49e0938a8087001c00a8b13160e2bd453b8a8f1c6a2cd46fe4015802a536c00b92ae802b0054006876300fe022457b83a9000e026400a800d0ec62c4c5538a91057601fc8c780430de22c043708dff0bf2019ca6c83470df21adc3a1874f12aa2e442ec83bb072e481c329815305f902660038015001a1d8c55382ff231e010c37c86f1037e022457b8b0116261b846ff85f90d6e1d0c5488099013a47bc1138c33221e29e40c3862905cd0276003807f002a00343b18b13081a0e5c1e49316813301fc00a800d0ec602241d48af68113005404c800d0ec6022402e4099800e169c00a800d0ec6463c02186f116022c4c3708dff0bf21adc1dd8ddb172225540038015001a1d8c8c780430de22c0458986e11bfe17e48ff4089802a463c021943f098d010e0038099008600548c78657040a00343b180888137195c04886548133005404c87b7231d02669848043802a)) (q (ReplayFast.packedGroup 6 0x169c2bd82af0cde19b433081fb0aae1e8c4bb89751aa2246c15882a9011e0c4a158c1b90aae123c248800701e2073c3b281e3035e27ac3ef87fb10ba14a48238bab089e023c0f0816b18d107ee245815d091e12442cb85830eca19bc0f181fb0ab21e8c4ba891b056206bc3ef8bf685631d942ac87a312ee35346a882b11946314a0fdc58303c6285c97f848b091e1d94336859718a6342c2d783c3115e22d445c89ef102210140fd8bab102a24820c0c58f0372100407885a7055e002c0e787650af619bc2cb8661106e25dc51881b9039e03c40038c670aae15642aa85970eca36ec4858837123a160c04781e106560cb44e7880b10b622c42d681fd0302003c1e18c528b5b273c45c87650b2e2eac674800f070e28e462985f71f69160e2a8848d18cd1006005849f02a6169c2bd835900150f663e480c486b3127c90a82dc865f137c09542cb8ac2157401540c58f121e1c29c8c0e8017169c2bd82af029e30942d382af029e198400585350f1e03148f5414982720c4c14d40c58a6a313a005c1e1039e163c0dc866f0cda15442d6800b065a1e844bb897d1aa21fc406281b90aa2078419687a112fa1fc44bb8ee7039e1d942cb81c50aa207840f18139062652440008e6f14161ffa062c0d702da0714a098e8906b5002e2d685a7055e053c2c781b90aa207840e787650cde19b42cb81e30cc20314200879b12ee25d4773891b0c96052428b851f0f1e1f9440182ff0272207442f81fd001605f414c829f059602da0a4c1cf080211342a887650f3625d446084fb0926057420180f9883a01fc1e48dd8818b16b42c781b90aa207842d382af039e1d94337866d0cc6078c33083d901e239644ba897d11821fc41ac84c918d2094424088c51192201c46580f909fe124c272832f029203140e244c982d605946d1435983c2078c28b851f0f1e200c4e382ff027221ac4e7832f02ca0a3c1ac824304dd0f662d382af0b1e06e40e787650cde19b433186610b7e160c12e81e102d606e42a887a112ea25ec4be88c111ee164c31681b90aa204d407c814909fe0304249815d09920f6426545838cc216fc2a881e103c6271c4e7832f0f4225ec47b85828b7f15440f081e30a2e147c3c789c705fe273c19781650f4216fc68d45ad839e18e42c781b90da61b442d382af0eca19bc336866304ba06e42a886610f3e25dc4ba897b12fa3b9c46088f70fe215440f081e3027216fc73785ad138e0d8417f878f0a2e160a2dfc257027116b62a880011cde271c3ff89cf14160a3c7ee84fa87b30f642a1458f8b4e15ec15787bb0b1e478c0a7458f8b4e0abc2bd87bb093e162642281528afb491c57e457b839e06f433180d88af3373c564417b839e19940de41678272052c036817b038e04e418985f10e9e25345a9861d07a229f40b3823597d2030406882ad241246f20bdc139029601b41e8956107ad01b60bd8017151a01b45438139046a2cb44aa8b910af22a242fa84d70af631dc35b834d27f515ee1dd857902f604e454184dd15020a3434d840323d6131ca1f8574835b22bc45a87db035a20422bcc1c7062601b409c8a8702f6005c5468a91003214742a0417b82722a240368a870bea00645458769046a05ec548889f07e105ee00c81c714fe01b411a817b0af2123412a8a808af304e4544806d150e17d411a874f129e00644a08a8a82f72a2c3b4813915122a1c2fa91e1151a37546d58b2d248e00a44a7895502f6316448d8dfb1b9a012c5df8d35032a3c5441f45678b3a433c921434583320512036c34500d90fc60928e0c846b071c189422b8b86172c314895c8163195c058865480db01b41c98139038e29fc546822b14c600f41898a891ed6215469e422b80820f5a036c3930272071c1158313046a089c3a78a8d07262a2400c894f12aa307c6fd8b9107e211ec1f683bb079a0f246cb8a8b00da1984736951280db071c2b3817f00da5164a1f82c28acf006448b93cf08310fc65318139038e29fc54683931312411433086b71baa195c036895d1f1a05fa11ac1390c52417c1fa844116464fea115c139076a4fea0e3c139038e08ac1eb822709ba2a042b383932566010411a8297076a18a41f84235844e04e40e3822b151a0f5c26e8a811f8a159c1c992b304f601045448b2f0566006454391e10af21fa400a8a91024a37a477b8cd112d2061c1cc8d4d03da068463a83bb07da08d46e483968af304e40e3822b151a0f5c11384dd1502159c8f08a8707264acc0208a8900322a2c6ea94090ae20eec2bc8a01046915e61158139038e2a341eb822709ba2a042b3839306d6006423d943b0e320fa449b90e7152115c63b48d971932242c6a68c59123624e42da86410ad72efc38d8a1d02fa53da2b3c03324620bdc959437780fa21fa115c1c702720d14543822b0e9e408c1eb82270bea298c0198a8884570d143e1813905660b1c17d8287008218bc6588d61234e40bc1158372868b188409c84dd22be2a020e3c2270396071a162c13909ba0d120e3c227129e307c09c8019151a0b141bb8a91024a2a1c73693230cc20f5c26e8a81094a0ed47e285cb0df2071a1bbc019129e0b1460f8de915210b16162833f0f7a1ec43d7801906ee1da4545943f0f510dde543870b07de25545c88dfb129e246c62c801914fa0cfc1bb8a8b28123dcc67c8dbb091a) (ReplayFast.packedGroup 6 0xeb49f0809722661b042fc82c70626127c63784b1062a32f429a8765214e1544480897712ea25e48008971123637ec21440378566071416382fb008203d41898277075a025c20d847525360f4c54f83dd27c244cc01b80651e360c9405f8c6f095e0c5465e8fc1029900de1d2803688eb0f740e282c705f6010418982b30c5207d47a1841d04ee286491c441d8296071220dc1c508130b1c17d83f98066052a1eec1c507b70b1c17d831307b32f549ff43d5882a19521e2c31706e10eb617d81c5058e18bc1d6425997c218bc1438259148a1ba401c43ad838a052c26e9113152d0d063178287010e1214aaf8a44812f071416382fb06260acc1a082870c5e2f843e180ef1962352c75480970ad10d0600c81c5058e0bec0208a7d132e0c4c15993e106820054553851d029613743a684d700662a5c54f84a51f8a0f4c13d86751bd23bdc2ca896912d6061c0c58d4d1bf607b473093010342126424d8391878a31d21a0c313038a0b1c1c8817327c20bec07583d307f20eb454b9397062a32f41ea814b0f7a3f14201827b0682391a1eac597003207142f38a9f0d7215c41dd84c702950eb626e81c481d705cc20980ea872307149ff8391038a0bec18982b302963f14201827b0682303c1b84391803207149f082fb008229f418982b3154e0e3c24f8bd5094a09dc1e983f90cea37a40a5896912d600cc0688fc506d625c46fd836d153e09ec1a08ce123960dc40c3818b03da0f1c4c68d4b16d60c521c7d3ff03890dfe082800c85e718a42e142e1929a2ff44aa8dfb129e246c62c849f0d761d946c38d310a96051c5a0927f0b2e198c2d99303177e114c50e823f1efd0b4e2fd85f903d10b46168838e840f3b9c14e4201839e06f40c182f11d41076e1f9847507b5055e19d837482130cc4403402f857204aa005c1cf0cc2002c06c802f03720424078859d02ae05ec0de81830d72076c14b81e1038a0ed40de80f1223e172c04981e9030e52b20fcc31902e9076e01781b9001600640e7810901e216740ab81bd02a61ae406c86610636242c16e837f00fd07462a58fc682af00bc0dc858f02ae072c0a94157805e06e400581570cc2006406c9267030614740e7876900fe509c09c825b062654ea0abc02f0372055c0c1819b8f7616220abc02f0372042409c8019029e07840e780f10b3a1da418282bc8213002c06c802f03721984084860b1e72102437385c30a920f74267873b03b6066a084c00b01b21984084861120ed042601781b902f6060c00580d90cc201f4084878f23d60edc9e74109a27e006429f853d0f0601fc1ea9427075e516420e895d05fa351408481570f6d05f630590170b8501f616e939102a500be03e817d005e053c00580d9279a100202fc5c50b861114289805f033501f600580d902fa1844330807d02f6170c0fc81830f2600bc123844500ca081c03f8e2107220b4c170407d801603640be802f02a618445168c0d00564fbc03e417d805e002c33081d102fa053c00381cf01e20f6406c85db0332060c293879304b609748ca41998f2617640eb862305060b2c14f82f30a7614e43c18065033208040a242f3801a0bcc03f429f8a120eb403f42838c460a0c082807f05e6170c22584450a190a0e311851106aa14ec29c82f308364b2c0328465050615b20bec6610016036401781d10bb605f418c878f0a7614e403281990c5217120bec00b005e07442ed81cf029e03c409c81c1000e060c0e2859d0eca078c2ee89751462272475f83311022201c4e788bf1dfa462418680b512d225ac7738f45106e0db414f89ef02fa33a22eec6710ce619943b281e3183e43248c48efd1772271c4f588cd0bba28c44e48ebf0662273a2eec9771a9a182472e45db839e03c42c1814e83a3001c07881cf0eca07442d6c1e90f26071412e81ab0b5917668f387890a7247aa1ecc15d05e24ed20e8c1e9039e03c42ce8007005e053c3b281c503561754199833103a230647098d0b091a1244247848b0aae242c48889cf1016011462e891b1b8e22e44108ce902fa04e417d82ad1ab6033a0e8c0f103d217ec0de82fb038a1754198833303560d2c017814f039e1d940f1866102720f640c1852709be074405a830d18f1074633886730eca3bf45dc8803100e1fe44358557139200fc1388c6712ee276c42981d087b3160c1ec45d583d203c40e281ab000e073c3b282fb19f516b60e281e104e633ea017c02f0b5a060a2c7c00b0b1d034e11f80d28b1f03643308df0805f00bc00580d9039e1d943308319227e1e3c3e48e1d0a6a154491893b312ee35342278199284e01fa227c0f1037a073c0f48345a54a07120fcc611124900be00581cf0b5a00bc078800703c2163c4be87f112ea246c4bb8d510f2609740e2859d0306078406c876503c6198489f81390626075c737917716fe1c2c22781e9083e3cec8f581f90f1e0d1470e402f8b5a060c00580d90f26198489f802f03ad16fe0eb913e8b5b002c330817b1be203622c7ca31065607122bdd23101e107ee29d81fa86ff4e4407883a907920dfc2e181e90be2355c0e245298cd2199c3fd444f80a624a4344440189a20572158c3f70a190abe3b28d870da606020fdc53900c9060675e8c3f139d002e2d382af0b1e15ec330800b011e0972005c1c5001606042c781b90802001c07881cf0eca))) (q (q (ReplayFast.packedGroup 6 0x1244247815d006603c411b869118b2246c4e685b52606062c2bb908a871736ec49f8833206e24dc4ba88fd06da1c6c69885b50e02190c981914906f3062c5ed437186260bec01b800307a6055c899806b037a2d2c5ea83c1029a0ae42468551054203c4190c03302a50a862ca86c11df503de18982fb006e000c1e98157226601ac0de82b30be2145401982a101ee0ae63b28767039e05345a540f785f6000c28a803305e20574899831301ee36ec1738b4b17aa054a150c15d0082122c249814f0a6a2f542588b4b05f2507c28640f792ea34c40e78b4b09a22f540a7406b808204e40de81e30cc20acc00a81830d56094c30e803302ba0bc407b82a312ea1e6c35b806b03ee0a0435a844305410a8e75a8c59183e36ec81a877719da151424a8053052222ac130c3a10b7103de178815d17ea078c15987470b32166c1308c1f21ce40d43f5877719da15143ff851705261f7c17c8511019603dc05342618e8e235c4ba85631d7e31cc130880b054622c41c584c28543111c1fa4157800600dc17d82bb02ce055c1fc8f1882af000c01b82bb07de059c9f08157062a3dbca748f7305f600dc15d81671526000c1e98661050a429c69882a11d3215440198a89188a137448583c118b214d480e8cf6850b25dc4ba897912e2246c6fd8cf716a213742b5930282af0bec18983d91695053629d8123820a040e03f84170019000e17d8003094a0f02001c2fb0c52040c17d849f058e000c18982b309a20fac05f8173029902fe020822f01ea00ac05f812d1e85040e081813900060c4c17d803705721ab4159812b067605cc14383c48207048c899803702720ae409580030cc20bec18982b3037a0a140c1819d020605c40b9802b209609ec18a80810352055c4b18bfd1a620cec2a58569084a10f42864157830600543bb82ff06760dca081c285024606740c180150006198418982b3020625d460f877705fe055a081c285024606740c18015037a44cc001866105f60c4c159832104f600ac19d842506ea040c18b91ef209610f418a80811a6206a42a583da8207429c3cf81cf0a961544081904a86430cec1bc410382061442142c003050a0cec1894285862600dc09c82b9025630ac0b9832100060bec159837104f600ac25283c1080208be068827682bf1d94142879a82470c4c091869d07c5048e1898003054e0bec1598123050e1a7c3e1856882470c4c001803702720ae409582fb28760e3c091920d04f618a46b085c10839048e1f982b306260bec001803702720ae409582a7071e50ec091828104f60dbc01580d102be110437f8e7882470c4c17d8003006e04e415c812b054e0e3c23281230056452c20986b0824705c46bb80d1045e048c0af446585f6000c01b8139057204aca1d8441888e1076020862907e90fce159831305f6000c01b8139057204ac153838f0f6248342b9827b26e2352c0208d7e871f0bec0ae84a509a20f02001c661006e0c4c1c7800302ce0aec1f1803702ce0aec0c18015037a00dc0b382bb057204ac1898019010e021417d862922be0f041f986fb23d90fce28c848d008239b44b58dfb010e03c45228e6104be1344a19815d08f60f341f943e398560c840ba4003871e198401b82fb06260acc8998003037a04e415c812b0c52457c1e083e30d2630ac18a808102e610743bf815306bf01040438033079a03c45228e4507e639dc12f887d08f6119438e835f063624da20ec17323ce106e0978e4487c718a402084130cc200540c1819d0a4e461c4b18bfd07c61ac41008443088e43ba1f1d04b02e60f8c3cf8325062e0dd21f1c54b0aa21054722812f0a190f6e19284250a19000e1ed838f27c200dc15d82c722660bec1898c2b20962a4418a800315121844020841303ea120c03243ad882a14321d2c32111390e3e33082fb06260a1c34e86ad0d3e1a2c1c79133062a005417d862306260a1c0438037074a0b1c15d8a91075a303452243ad862605cc89982b315060eb44ba8c1f0fd61ddc8c3851705fe0f041f190e702090eb61ee8c72874b0054159813903060ae40958173074a0f741d6855d181a03c4003859d1952194428b83f7020a0d7a1eec32527e90eb6178815d0f3e4de44ba82ff183e13443f5814f020a145c1f143a58aa206a4003863d181a05721c7c2b30f860cfc2b440318f860a1c8a9874100610856082851082df15642ab87970f321c7c10a91491232013206fc40f0a1900de0e282c705f600dc1fc8a9e812f04ec0b74037806e07141d6809705f60c4c06f83d30c52457c9ff424d81a205c486f80f30ac2057a06fc5cd0b4e0c6494d4037838a4ffc126839901be071416382fb083a00cc54f83ad27c20c4c01b8173012e44cc360814d07a6165494d85f90082127c63784b108060c5465e8535091234ec2b8424d875a025c0e282c705f6107401993e1062600dc0b98a9f22661b040a6929b07a617e412640df838a0b1c17d841d006e01041e6838f07da11a426680df096e4ffa1c7c3ad012e071416382fb083a00cc9f08313006e05cc54f91330d82053494d83d30bf20e64126c38f18de0c5465e824d19ee161489e414d858e0bec0208313082618a40fa806507ea110459193fe806f07140a583ad012e106c23a929b153e0f740e282c705f6010418982b301ea00dc05f84b11c3a3c6c19283d3038a) (ReplayFast.packedGroup 6 0x6f409c81e300060c4c15983d30cea37a44b4896b12c625c46a68dfb114203a425e80331f8a03c428a827b1dee16544e69301030e062c730838303da126c0d0839081d300640c1851d002a03a405e82e70b2a0fdca8e80f082b308c40308183002a04e40f1802f05f61e4c0ac800b01020a4c1e9825305ce00cc0ae8d1505470a8c4ba429384620564040800b062a01840c181bd002a00bc17d8037094a0f048c982f103c600cc13b80f0852304bc1fa42778b3a459429385590aae25a46548e61142e3534198877d18a5087e1af80be82b308c4030818305f6000c10f81590c5231fc29383c082b3056411880610f2600bc13b82fa843f056411880610f2600bc17d821f04ef09dc129421f82b201841188003005e00dc17d83130c5231fc1e0821f04ef00cc178421f8c5231fc20985a7030606f43c98015008204e40f182b301e21b0410f879d064a06742a8824d02e607d40328a19081e4df2126c375062e0fd210fc97712ea353460f8fe3231214bc3bc87fb0ffe0a4c4568e8d03e612fc3a389eb035e17820acc635046201840c181bd0f26005401b813903c600bc17d8159097a00cc12980f10b4e129436083c10f3625dc4ba8d4d183e3f8c8c4852f0ff61ffc42c88ad1d1a149c1718293052207cc3a3848f13d606bc0c285e103fe01cc1e141f391a620dc8cf84ac83a3123478983a282b308c40ae8061030606f43c9802f05f6010401b800306260acc0a984a507a6094c33a861d1f760be40ac80551b3a1adc1ea41598a2e1474142851101e600aa07ac48d05410186189800300c2303c3c78425005e0bec02083130566074470e828101ea087c204861d1ac103d618982fb005e000c0e883e9226638745ea842507a6018411882b30892061c07a817102b2165417391b7278e03c20acc23106260bec017800303a20fa489985350aa21d9c28b842507a606f40ac815d092643ac41b82f3064a23a46c7828a82b306f40198c6f0a2a002c697900281eb14d42a887671c3a0a0460780411e360f7413b80f502b21e7c257915712ee417c63789710be2002c17385b483a301841898231054a44cc1e0831300c20bec01782b3083607cc0e882fb00c214ec032800306260acc0178041050210940f98033081211240c383d3046203c42ca81bd0d82145412684410e8a1e6c4bb8971094216da220c00306260bcc2209495005507ce18982fb00c214ec0328281084a00bc0018041046206f4159815d05e2122c17981f30812110ea4a83f2888314ec032808707e507ce6d081f28837144c0b9841a884b0c4c0308c0f04620bec01780030566104c0ba806502e6106c12342f384620c541738d310eca3ada030c2f30626018400187bd048d10264c693ec87eb01048c242f3862601843de913304620bec00181bd0a7a14e422283c1091a1d9c2a883f501e20a8417980d887eb00bc19082fa80c30bec01783f50a7a0c841fa80610812372c1894409846203c429e83c10a72000c18983151be6160c89943f58626000c6d843f384060da419d850b25c50fbe20a833a87d7081437c865687c74834a1f8bd287b7282c80687de87b31a543cd8a070f390f5632a83c5882e01fa16ac6c905a90e9634a8ebf05aa1e6a1b8c3410b2631a447888ef0d921b1c60f8bfd1fc61fac75f8770868315142968d98850b1bcc1ea4085850a195201cc039010a0d02023c2b3008d0aee637814a850b103c0324231806e0aec0b38a9327fe0a1420482311ee10a163a6828486df14d43c74343820e1b8c04d4285a7fe0bec01b82bb02ce00bc1428343029600cc2528f1886874ffc118c2fb005e08c40a542858626309414242b984b20232142c14b005e0bec01b82bb02ce2a4c9f0800306263b640198c6f08060f4c8f08a89062a53a46d592970a6a0a14a6a4047850e2432001c31305f600bc02382b300060a1c03541578a6e048a074c0e902b903de1438c7d0f920e92035c0410c5e469c11681f6805f00dc163802f027101562ad84930c6a060c00a81bd0eea367473084d512c61adc36486c70b320fdc5fe89b51c46107c7b0404782ae04e400183d30cc200dc189806b0032011c18a86ab05ce015425e8025012203dc0a78403054b303c0ba40f7837a03c435c876903c6127c2468519063624fc41c8749206e370c48588fd10c60e7c1ce845d059239742da88af054a1e0478287da80ab01ac023815700061aac189815302ea303c8a08c4e808f0acc189806b008e1ef45a5805502e62fea023c15705660c4c17d800300d600640de83d30cc200540c18de912d2258c4b882b9027200540c180190a3a03dc6f4896912e2258c02081e301ae0dbc0b894d9068612f401980f10b2a3bdc4e680471cc2062c1c184e509361f6446f43439142005400c815d017a124c1fb893f0b2a257c078861d234d0ae600c804104ee0ae40ae915709260d0c0ad893f192a165407842b9808206f4330803301e20dac7e289cd28760a9c1cc83ed098a452a07bc0191f7203c42ca8e61092605746d78fc480d744cc0ab81bd0272000c1e98661006e0bec18982b300d603dc15c8371062a020471582e707160f1424684930aa205748708d31006625dc4ba897901e2353448d8dfb08cd0f160208661071e053c29a8c4f096201941cc8281045a33e40fb81ed11fa18740d08bcf188a03c21c7c1e30916)) (q (ReplayFast.packedGroup 6 0x137417141bb8c0a0ae201ac1d7006a479c1a2878923d611140dd434583ae00d418991e702960ba40188c2b0a7613741a24357a9562a2a1a2cac925fa0ae42718605149e00cc534403585d200c426e8ac907c200d2176d1e70bb214ec61542d785ae0bb2193c0412a010c5e9ce8aa314ea4cac57e431580fe0ea420e42e387ce2b1c54b839503bd0b263b3855f08ae13ea145c3d10bdd09566c482aa84870d6c6b983568457273c40389c712ca0e7c4e641eb94d23ffca4441db84ba361a01ac035158d06ee6f393ce828b4c2c54b41078056041c28840859696021203dc07b0db100d63b28dcf15862a042cb83130e9e00a44a78955129a064c0c5891b1bf62ff401a40f383be2a5a01acd31214e1aec2298147062d00c6018803503c204e40799267076a05143498f8d0456447c0c3865703d21adca6c8243026a07140de911f03d209ac91883b5012603c40f181ab03a62144427885318ba2d4c49c829916de35ec679871e828b48c407881bd0016073c25281e9137224e46a68344825b06e4a6a897d0fe225dc6a88ee703c2078c12e81c5223a39bc0d790c302a100d601880f3227e0c4c096853f0f06059c7c28035017504b65918030823f0ed446d40f3806244e42df8030817305ac7e84031817203cc01840f998c62e4c6bd40f381e647a41a687a51f8d03ce201836b01f2006201dc18b078d00c605c8255093e052c06c815d0062088c08f80f1012205142ca91e91aa60d7c3c18e1d0a7a080c18a81c50076242c2ba86b70b62355c63b8cf103d100ee0b3835f23d21e0c70e82030a7a09546a9831501e2165478b803b030e07a46568041025a15d414594d903b607ac079412da92a516208fc0b9029605741118167025a00640e78769092609540de80d91a5607a430e8041023e12c429e905e828b036407885950122006424981bd0016073c3b48941106640dc485893717060db421482c8825b30f43aa86f1221a2d7c0dd40318062006205fc417017d02e63b680b9025a004406b8145041314fc7f04145895204b612580b9864e036405c840323d60b8c8f483d303ae1d9c2a880230d1a03c40968203064625dc4ba897d1aa21fc410485950e1615443b3813903c2078c001825d038a022ca488d7b1f4205140d781e90be2282c8898869169204aa191c79b0d6e15d2171c0b9064e07840e782e705c615441d1897712fa3b9c6a887f10aa2073c3b2800b027207840f1800304ba071473783230116524486180c109362fa40788007035e054432843a38eca327c0e242e38a6a0b8a05cc32701b207840ae82f1017247a41e981d70ece124c0e2949103de0d3205cc32702ba073c1738765074625dc827815d0a6a02e426c812a8747073c3b282f107450c9e189814b064e25dc625874f09c617c423b83130e9e17c413c9113063a2952193c3270aa2052c3b3879b0d6e0d348b88f8b188d0c9e29a83d305c702e42588327096902e662784b523d602e417143dd822e0a621e9c53523d2075c346878f072e47aa0a2c03b1e2e07a40c3814481ab3d7406a43c1810e150a1d1c25d0f3d0e5e207834300190e46a4881c486bf47a46278d5324c10c9e7cb82f2862f034c5df43158912372437b865a85f332942dd42f3801a3cbc28842e38f161e3c63e81d684e709cc74381e0859b37e45a18b1685731d9c2a88d74816f104405b42b38aa6273a152c3270eb10a8e16689590fe239bc4c14293a4ea03640e7800b01e21ae42b8412d80ca387425a812d0f1d09ee0f1880b132a22c41e185e0847b09ec2a8823c84f71d9407886350d46100c3cd8975063608f609c8539037a03c431a800b003206e43b2823d12ea246c6e083f70a1a152c4bb8d4d12e2167412386a701b202445e385b5188a39c40f481870342097c02082db03d908f600c81bd037214e4698854b0a1a10f41234231a9aa06e20acc1bd03723adc8ae40ef83f206e205fc3a72885018629a916906fe105c26d40478016073c0dc80f1000e39642ce929f14722fb432093e90ab208f41c3846a8073192432186d1080900be290930680070c4c17d802f000608c40f1813900c202fc0ae8031003244cc023815305ca00e45f082b907a603c43e4801503061fcc18a800b05465082023c231017e0bc4018801922660184001802f05f60c4c3a3803904b22f84078898d18ce195c0e7403184620c4c17d80610062011c0c1403185f60c4c0308231000600bc018803917c203c42ce87f3039d00c6118831305f600bc0018061006200e4078403180c202fc018803785ca054a018c5cd046204e401b80bf02ba124c3b1883712ee25a418982fb005e000c030803122660a1c0f182b307a601043178a4503ee469c1198187041200242a28ced13920562018c2870f8603bc3178030845f31dc1dd807f082e2ccc1cb417186621b5c0d88c1a82b3200c3ff89c710be273c0ff8ebf12ee25d441b8a0b01d306bc0c240bf85f60c4c0308231000600bc01c862f04b22f84046898d0f861f2489981830cae002c003807f1fae27f41e0854b20c502c6317841305ca01940b980be80c308c4001802f05f60c4c0308015030605640dc801901d20f04246852104f600cc0b8822f1cc202c4005422f81e216740e780b1a9b202c20b8c171045d09ee0a980e985f6129411881590372006403081830a3a005401782fb0082) (ReplayFast.packedGroup 6 0xae0d781ff0309009e01a803102da4f6c26e816709c64ff40a982dd002e0c4c00c899f15860f84564930b129e25344ab8c5918ba23045a988f7043207ac6f58ac51af6009c24d8499015a075c015804f02d6000422887db101605f410a402b82a600ac16e40ad8e8a13a427884ef251a00040094027a7fa005c1f0930b129a2d4c189816705ba054c0f58ac51af637ac4a78c5d15922b0c10c895711ee267c27180191b76009c0eb802b009e042c0b583030002443c14d8fff015a07bc2a7821588fa164a0f7c0a9139e1f6c1be8fc720ba0c9a0ebd30b12b21fc44ab88f7129a2d4c00c855302ca0ca467185931b521c440608be711f100ae985894d16a635ec4a78c5d1592316410c899f0056107c33b802923963ffc1cc804100fe0f246248b1a8057275c4ab88f712aa37ec4e3817d1996164c0eb871e804f4c2c4a78c5d18b208644ac87f112aa37ec4ab894d00324a3427a84f309da16342c5851f138e07bc09a832919c6203ca6c802704be03040d084cb079a5164a57802a83df098c665821d08c619841dd807f07d639ea0f5c3d10469077e789837b1b75075e1a88353054505b601a80190062075c1b2815327fa4f6c0ef848d05be05b20efc035006200641b2876903ae49d46dd894f1735075e26e803102a60b74019803506ca059c5618a690b2e016c16f85788333064c1808a1482fb153c1594179958a29a4564929d211a30ca0b6c0912616253c62c8955172237ec48d8ac3158a15e456491cb211a119a098c3f71b7d02165a68480806b021409880350d1a05e2098c131006a0214346803102da07840dc814f01b2071464585510a321d9c2468975292223040f78f9909f505b695487670aa2054c9ed93fd0046321464f4131806a0214346816d010a00d4346834302fa04c495a8c42826347ac17e820302621e3a0bec68d068605120b6c539072d04c629d806481171b7c1ea40858062021404581cf00fa03c42ce81310116073c01a8085006201f407881b9000e1d940f081c502da25dc773813902fa16b20b6c08b038a073c0dc876503c2021401a81db1942327c003815d0a9605b20c7ca69257e2b142fe82b88117063c01a80850d3a00c426e92a90ece0b740a9939106ca267c55592bf158a4a7454b81990aa20c4c195897712ea25f47738d5112361fc4162808b292239bc86181af093611440a8885d19cd0666a3c8aaa831f00c4954836509ba00d4042869d00620b740a9939115564afc5628a9703be06642fe8a6882db1a743058de1181a1ff40b6417d85da1a741418623053e05f43c7853b0a72112a0bec2ff0f0628541798f0e82f3188483b416d8d3a143429d853900fe112c0be41318062053c24681b90aa21d941c881e0810b02140dc8131000e03c406c81cf02f200c40a78491091606e43b281e103c600d4385825d038a076c49a897712fa35443f8816d01ae04e40018da9223a35ec0d789ef103e219c0678165048505b60e281e103c604aca09816d19f635ec12181af13de219a0bcc085037204c400382e7039e06e43b28eb703b504c60188085029e00d4096c35902a502160188085255103ce2cb866f0259021601893fd01e6021401893fc810b1374042412d831e16d2042c08500622b1c5618765152e327c4bb8c4b09c61c8c527832114d1021601893fd010a03ce01884dd158e2b0c56292bf0bea03ca042c085006a00c406fc4dd09c6485452740858aaa00c426e8abe806b00c417481d7006a04b40f0814f010a1a4c3c381390a2e0bb4246855102f20712042c12d026203c4018814f037a0ba406c80df010a1d9c07a4085806a075c042821523d607ac29d837f0c9a1e4210ac5391119037e01a82e90a96154406f81eb0a7608520f5d1eb006a075c76540df8a72037a098c03100fa00d4018812d029e075c17481310ece08c437a93c703d60f1a098c131025a04e406c8031029e06f40f081e305d2088424684df02a604ac01981e916c20712110c12d0062053c01a81d7078e021437a93c703d70b2c381832e826304b401a8031029e152c178832f0e064f1c1748551006a075c042412d83ae00d409681310d6e240c2f8831305d20ae417641318d261e1c5ef81310cae19541108ba300c904b601893fd025a0244174803104e64d1c26e83130e9e25345fe81eb158509ce01882e9025a13747c142318ece0212096c03503ae04b43078902825b00c409693fc828b0f141aa4085a60a021429d888c825b00c40968977189613741f08144825b13741a282e900622b0c1f0812d03d72a5c4cf832b05822ffc9858c810ab225544ac8dfb0fe22a0479b8e6f04c628fc7ed412d80620f845618345152e052c35b82c126162554618803107a20a2c5af81a103d500d601a827301e2002c0de82e903ae073c1ad82310eca25d448d8dc10062053c2ce90cd05da04e4001812c846308c4176435b806a073c13980f105d21d94040800b006206f40f080d9012208dc1ad84bd06be25dc4ba897912e2353448d8dfb19f2365c5b193e91a3244c4457885b208d0d6e0e780f10b3a0574a1083a312e909ce1e3835f12fa1fc44bc8dfb05d200d4040800b006206f40f0825d05ba00cc0f4827304d60d6c2c8871c878f00c40a943a38eca053c9f1815c86bf00d40e782e90102076a1a2c031268d0b8e3b38bf0806b00d401893fd05d2)))) (q (q (q (ReplayFast.packedGroup 6 0x9c6378693006a091a012c0110272006c0f480d9032206e40de876d00060714012814f007a03c40d58a23188a434c485403d802206e400d8025029e000c09c81e901b2064405387670aa2123428c832f07a200f49e380d1099500f61e882f70516068483e865f07ee37243eb84fb07da23a401e885303a9009600881c501b207a409c81bd004e31bc89680f10d82099200dc0110036053c012811f002206f40dc80f101b204f4028c7670aa203d2012c01b00660044197814e803718d400881b9027206f4013821b1db2036400180fb01e202443608595095214d43bf8e1d0ece15443cd89751e2e061c02840118296009c00887bd0f66024c00d8025052e137409040938022009401385e9052e0b7416d80eb05223912012c093004a4d1a049c025003602440018011004e1d3c4a78c59015a009c3de87b30f510096008802702aa006e0088027004a052a008c01b01264aa406b876d0022092a049c01b1d8501461018448803705940b6809300a2006c0a993db09ba4e440bc416d804e0594a0040938126006c05dc6930176009a0b2c093003614d459141238a6a009c76c8f91181e0edc20789168127048c049934682470594049812300060d9426e86bb037629a20b2c0930246006c001814d09ba0e547c182b8829b1a4c3078f9f1cc650ac37983b30752257420c865c8247048c049805100060fe41f385bd0571048e00d811f8d2618a483b40938006048c028801b2462047c1da83e701260ae2091c16500a3014416e412182f22a5a05dc12303f614e41f984150a8d029e091853b0331014600d8b23006b3e1429f80ba8037006c01a8aa3004e0c640908003268e2a345828af3014e0bdc15b80510cc20dba053cb0515e6009c16d80a70a6a1e3c0a684470d5e0a04116804103ee07b430e81a107ce15f20a6c5350961029e579805107f20242028c5510b2e1d944db80d70e9e3ccc4a7894d0da228f46dd8bfd16a6124c24d8ebf014e062c78b403580360484013814b18de4d1a00dc03500362bc454e8c150242000c02882f714de4acc79989550a9649fc5c892a516822bba028cc1501ae009c0a682b902960324048401b806a048406b80510bfe009c959894f18b2006c056c4dd0159006e2ff80032566253c62c894d17fa246c0138319093e05840b685350f1e00c43308aa11516016c3a18f4b003505b600185ff0ece0d5ca3d900500362a82028c0350242000c0138051029b500429a817680a32cb44a68bfd07f20b8a01ac035024205946b440358006048401a802709ae2a6463793da806b04840b6802700a201840a6819909ba00d20cccb4b004e091c142853907e60192028c5ff01ae1d9ca3d82b909ba1adc1a68a691502006e596894d17fa1a545a98955186217fc013834b0eda550c0c88275100e443c08b88850622084c028801a82db048401384dd02ca038a083c2cb020d059615d802682c32cb44a68bfd129e246c53987651a624c0c8908f4b0aa2506a090c12105b9041e1d68106827b048c013853b0a722d2c03282030885048e0138319024645a2090c14b041212a208ec535095103ee30e847681f3125c3ed40ed80fe0f2c5af4061804e0c6403040ad815a2b0a064c03314a902b65638a8101c6497201acdeb152e2b147c18ca6806334c4981854b0561009e01a80270062066a013c0ed037a00c401a815303c2000c01381670032032407c80f1038a053c24681e30016073c3b4810b0b3a1ae443d893f106602b46bd886d06da3d046e080fb0602083450a40fb87fa32fc3fd832910b2411c15440ed804e00d40188153019203b407cc69301f903b69ed93fd02a60b7426e8ac5072a423494e817911f218a402083bb216610fa064c03102a60b749c88026815b50dc32140a78fb6207c4c54027806a00c4013815305be053c26884df02a60b7406c81e102ce06f40cc8091014e23c444c80f10b2a006428c848d03c6059c0e28003015a05ac05a83031e820d744368875127e1fbc08e84ad09f203ec1ce85930e2a1c4434840ad815a03e449b890b11e221ec00c851903c603244eb80ed0a9e1b0c2c98c770e3e0d441dd82548193242c478889910f61464246855302ca0ca4671859305561c4438a813d019231dc34889dd070e23f445084fc81db1464246822b13ae273c403880b120a25c44e3896510421fbc1cf8435095a0fec0578fcb0edd029e0a982dd03c203c40b38c59278a3174468814f0032146424681e3038a000c08580f9039e05b47a081e9008203b447988f511f635446a68dfb0fe2029c11586c3260231dc72e8f37077a007418484ac814f31747a088c10a3212342a98329014e338c15582a912ca1c3c09e80c9035e1f6463b838709f903b600c816718ba3d0407c8c59278a230428c81a70456275c226854f0d86164ca2c80ed053602bc4ee867712ca209409040ed82c2059c17f8353069e1c7c7e38939241a35441028da905fa030443e80ec8243123450a829b0316048400e83ff09f9069e62e8f410032029c33080fd87c63f1a053cc59091a2f344e689dd0f1a032407e80a6833306f426f80d903c2078c12b803307a207140f482f7032209ac0b68851113224dc0e981d919c606840d3803f221a1fd4005880708fa26220b6c19118b231745208e2916de0a74a9487fb09561cda085c31b01e102b69e28c070331) (ReplayFast.packedGroup 6 0x2a2c51786df064a0f5476681051a460dfa02cc011151a2a4401ec6610116227a013ca8714c6180c54985cd007a009c53f403d802a00445438a630c062a441f88011002a0d2c5438a632046255c47b894d17fa180c53e8a9313262a4433f803d184628842a88ebf022644bc02c403d80220492017c011002a2a443a7894f183e0c1c67689931c1a14b43fd89c7129a2ff475e891b18b22a2c963808f055e28941968384804f004400a874f129a2ff475e895711ee253c60f8a91024a154415c8c171a1a308c897807b069e3de2010c011004e018406c802104a606f40088183029e006407885950cea004400a802f030500860018061029e036401381bd0272137c0958021007a0bda010c0150022060c049812b0cea149c3ba896901a200840f4803d80661002010cee712e2064401e802081bf0054173893e8043064479895290041034618581931dd1031600a848d03bd01860018011002a13745668ac31502009c564952d15560f844cf8541165a14ac28e852d129e25544a68019183e30c45fe8b53159e40d47a589c701c62a5c0128ebf139d00d600a8034804f000c008801500c2060c0a7802703c2015c00582e7018a00bc00c40c5802201840f081830272053c293851b12c62ff402b81cf0372031400381da818b0184096814e804f054c0e58011002a018409c814f05ba054c1a581830a4e036438581b906b203c42ca81c5018a07a4317828704b201ac02082db1ac210240c3865700163c8401389690946081a062c0150b2a0f7c0c88d6e8177011c4a740618006004400a84dd15022b0c56682dd02a601845678019002e485428e889f052a2b12030c011002a2b344cf80bb158a17d43a7894f12aa253460f8b9117fa2d4c81a85451392018205dc2dd242a054a05ac011154d02b600a829b18f61dea035c28705b601aa053c5af0531024e00a830d0a6202d463c4079802a1b5c463406198be550c54b405f802a0c342b78c2280a304147668342808f00546dd40358b2a2fb462f4027802a24fc47e886d1e0e16e2012c0150a0e079c53240158022005200dcf8b01e100460088093006a004401381b9008e009450f86930246006c2a8815d09260142012c047002206e401a802503d20714013834b039e017c0de808100c234c40af85510a6901864bb8d4d254a15ea023c011037200d40138047143e006c0ae82f100c2124c028869b051901460308767004e0c643c783230a2e38744ba813106d1011e0088139004a07a406c8191037200d400581cf05ce1d9402881bd05ee401469788fd22ba34c45e78bb302ba152c5a08046806b00440498153004e029c00881b9006a054c16e8139038a00940f48003039e1d9405681bd272201e2056c05f006b054c008814f027200940f4802701b200d400c87bd05be1ecc24681bd1872073a01ac153004e00d4053ca1f003500d600881b901b2053c0a98139004a07a40e28003039e00d4a06835901e1024e01383190aca05d203cc0f11a2e053c2478491038a00940f481cf0eca017c0de8505001603c422785d505a606ac11b890b12220ccc022880b18ba215c0c487f91ab63d7a02fc0270f92017a01ac1b9039e1d94173800b03d203640c881e3037a0bdc04085051a5640146978f2b1d7e1e6c248848f120e24dc2ab804510ee099c7a680b513c5004601380110f9200d402fc69d00bd00d60088027184a004403c8034811f155c3688d7480f3052c00880df00220b7c3858003004a1db48ed808f0c6a13749ed899f15022b0c5348deb158a09e402d8fff0356288c13a8955221e10c46188079022e2d6a047c025255213740c7405f99de009a01ec59b0b6900d601387c90069009601e802500a330940134025804a054c25280508097165402584bb0b65014600880d900a20244012815d004e017c00581cf011e06e40aa8011038a04e400180190ed2124c0de80f10d721654013814f021636f44198749206e242c1df8b8310ee0e7c72e8701003a0a6c17f8174811f00440de805101e2017c0e7800b038a024406c802502ba078c0e0802706961d941788e1302e239c419e81af041609b44328b8f18cd017e0088025004e017c3d481b880bf009400880d900a203c40ae81bd00be0bc403084930ece0a8202fc01100a203c406c802502ba06f40a7953502790146008802701de004406c805f0016073c173803d0c3a00940ae81bd004e45744bb897100a20b6c020840317aa417c03283990502397c2dc405f8c3a00f402880410806417c1d3837680a30094111403d82a600960128027184a009c01282dd01ee023c0134035818a1a9463e81fb19690096008802703f2009400881b9003602040e7800b037a009c01a803d0c520b7416d823d082601940b98927025e087a01ec611290d00d62528025802206f406c81b9003602040e78025029e0b9c3b2800b0272071401a80f1012201441c5838f065d00d601982dc804b127c00880d900360b9c0dc81cf0eca020400584bd027206f40e2802501220e2c08e800b039e03c411b81e30526154424d84990786384c45781af0fb50096019912c803700943498011003607a425e81b9037a078c00181c5006a053c05d82470ece1544246851900be17c40a680f10d8206ac3cd8c1919f625dc4ba859f066635446a688c1055a177c80c845d0592028c0d64035804a)) (q (ReplayFast.packedGroup 6 0x42e00a8011160204162fa89d88207004400a8b170bea1d3c4aa8b91129a2ff42ca8bed16a6253c4df8add01ee125424b8aa71c4625fc2608cba81ef005474d40f580a2040a079c0150d021ddc10b85b48193004400a8c5d18b216542fa89bf1022202c4948dbb239e282c0c58bcd244a16da041c0110b2a17d44df818b1e9a086414c8bcd0b6e045c1e74069806a550c94d402f941621a2012c3dd053900160128005005e1bc40764025802200540128005005e005c57986f100322bdc28e82bf0e9e308c706894f25ae19846b888c103ba44041fb854b241a13ec2498ad2805f004400a80050032009457b851d113e3834271814b0756032490a82bf056d00960028019004a2cb44a78c1f1bd200ba02cc01110fe0d1c041402f800a0164617802e80b3004401285ff165a253c62c800502ce008453c80591e620e646ee827480bb2fa474e828a80b3004462c816714f2401458486f10cc2195c017907d051500be008805c804b009401780050dce350c0a54025800a009417b86e700b10096012800502ce00643a7894f18b2307c0798a751bfa14747368b050a36198455b910100d20772079c019002e0262012c011000a2c3c37380251a864c5a01eca0b09c60002012c011000a2c3c0b3921d07720094aa48abb154e0c0c887402580220ee4587801728e2487453c9023129e31642db8b0908aa19bc33689bf0032008424f87ff1d1a28f41d04005800a009401e40eb82860cda01ec0110e16067a013c0150d6500960128027007a008405f9108804f004400a8027000a03ac15f874f129e307c7f18c590e16008424f92c51e424f5c2a2852b0ffe3a3407982e115e103ce3a7894f18b20584077c1911c6503ae0088005007a2bdc596894f18b2246c4a68bfd01d6008405f84d71dc22b72075c01115ee1c2c58484b308e64c0c69890a7047e11648e881471069034e05f807e807b0014013803d004a005415f874f129e307c7628fe31bd200543a7895711ee25345fe894f001e26ac4e3851d0aa20ae487382d50e1a441201ec011000a1c2c1f282b90d6e00f40088e91262d00f600884d715ba2d045f4815b07824052007c0150cf6148c7064005801e04dc00a8011001e270c57c8b11162e00140138021093e29ec1d881912046253c62c8c1f206a151484987ff1d1a00f4719409f86561082030c661113e1b7c30a865713c21ce41248288801f0184007802f805e052a047c1571d99022e0c580d280c301840078af280f7004400a8af70e9e253c60f8777061625345fe891b1c1a14b429589ab011e079440485a3257501860088015000a009c2e68021093e003c17b8b0f136e29d43a78191129e25544a68c59183e30c45fe8dfd206a33b42a28f59160a1fec3ff892b1d1a0c7c40385570f361adc1ea86611c6500ce00a818b0b562e3c6dd402f80663eba002c005004b03ec0a5400f9f16052a002c00515f2003c0088af300c22bda007c01115e600bc57b4005804e00141d88011162e29ec811894f18ba06440078d9f1579003e00a8011162e29ec811894f18b237f45858b11183e424c81a89c31d8a271c3fb880310d61fec4aa8c3118ba06441a58fed007e008c0558adf1342070a002c005001e009417b806183521adc02ccf690295009600a851d1c19003e0088005004e0ee453c921d08aa0be43a38597073209d40548011002a0ee43a7894d16a62ff42e680210aa22a9caa18b6d141d00160138021093e009402c889f000a0bdc30185a914ce263c0118a6b09262cc453240058b9a1d3c4a78c4b18ba2f8c0078305000a25ca007c0150d0219fc3a7894f183e3b143ff8e8d100621ac426894d16a62ff44aa8c3118b2299c007850700f501660088025004e26fc1dc921d15761d3c4a7895918b2317446087f100c201640088abb0cb245da030c015009e10c421984270b6e0a743a3859b0b3205042818829013e1f7a02cc74f129a2ff44a78c5d00b20c0c14c40598022005421d89bf16b61fec512952f09ed009600a80270b9a008424f834b00b21d3c4a78955129a255c60f8c5d18622ff45a988f717c60184340867f1d8a00944e3807b14ca550c4e78c610abe14742c984e3112901ee00a86810e9e253c60f8ec50cfe200c43582710ffe3a3442689c70cd625345a98bfd12aa30c462c8191001e074c887954303461dcc4e78a0b0abe283a030c01500221d3c4a78c5918ba2f8c4a68b5317fa0d2c2e6921d154e550c5e485510cda10c42198a0f0e8e16da02cc01107720bdc017c89f0046052a007c1911eb209c40e981b7001e166c2f24027804e03ec11340278022005453e8a93150e2a44010849f14c6180c8118955129a37ec5fe80270cea150401789890b02327a017c01500222a442a08a632046253c60f86750eee046c4c98a93129a2ff48c08c590c0614ac7a58ebf10160c3c74682171c65009e0088015150e298c811894d16a62ff44a78c1f18b2180c53e8a9313262a44546802700b229fca778307193e47743ce8c3f2322152c35b80611c1a145c288810500f64a344e381811d3200bc119810680f73dcc766809a80c300545a98bfd0b9a19ac33f87fb125632ac36c4059802200540138a8d150e298c811894d17fa2554618894f183e31643018a7d1526264c54885cd0696016470687770a2e0bfc08d852b1d7e0c3c10b80f31eb2) (ReplayFast.packedGroup 6 0x2e446fd8595258a55446e6805b00960ce201ec011002a0d2c62c93c50b2a17d400c8635154e318c6dd849b005611fc33b805b09d6500c390402b8b2a1ffc4018a0b10be062c01540358bea0014017874f129e31646498031003200d400a863502ce00642fa874f129e307c762859518b203cc4a68b5312aa2e440818de90ffe200c42f80f71546282c0c581af1cba0aa40c2824503fd00e625884b70a2e02a4056402f802200c400b870b0b2a17d40b38019000a1d3c4a7895512b2316462e8b910fe2324c01a8b0901761c0401c8abb007a0c0c0b5856705320d740c8818b005e09ba01ec011002a00642fa874f0b2a005c05d8493129e3164584870112aa2e444a6870b154e039433687ff1416062c0d78e5d0c76204a01cc011006200642fa80170e9e253c01a85950176124c0e58adc806b307c04c4031802200540028035033e024478c874f129e253460f891b17fa2d4c01c8b0115fa040c81a85450a8237a47a5851700622bec01e8107029500f600a823317a2550c54f40398022005401a819f000a02443a7894d17fa25545c880790b2a2fb44a78f1900724fdc6ba8ddb0ab2204445a8ef280730054008819f01221d3c4a68bfd12aa2e444a78c5919262d4c60f90350a8a01a201ac011002a001401c803516022a245818ab3060a00f44ba8a9f2736161c64f403d802200545808305183e146c4c08a9e806b00540088039000a17d43a7894f18b2307c6498035162e2a4c55e851b059a145c28e80f4806b004400a85f50e9e25345fe89551722253c60f8c590b2a00f45488a7f01e63af49448034807b005400885f50e9e25345fe8955172201e42ca8bed129e317462c870b007a2aec75e89cf00ea2b7407b9421092a125c04187da80eb00542fa874f129a2ff475e84e3002a12f42fa874f129a2ff44aa8b910b2a2fb45a9894f008e02d4195879d09724f5201ec03d0bea017a01ec0150bea1d3c4a78c1f0b2a3164079894d16a62ff44aa8b91006a550c75e8a94807300140108075007200f404285f50e9e253c62c8c93129a2d4c0478aa91d8206c417a408f802a16542fa874f129e36ec62c8c1f01e6151408188031262224c3ff8e8d093e023c08b8d78811f00542ca85f50e9e253c6dd894d16a625545c88aa90bea0d2c047833705524f540d780a517861f7a047c6350e1604d403886e30db63974505808f045d040e00a867f0a563832042c0150bea1d3c4a7859518b2307c0798005192625345fe89551722230462e8021093e4ec45f68d470a8a00d43ff880300a61f943fd85591d7e206c42588b110be22fc3cf8e5903fe04fc0a584bd020602140828f750366316c65d4105802a126428e84070a01021613a80851185040e00a810481b714cc34783968157005428e8128810b06447058f8101560e0c3ec403d802a01d401c85f50b2a1d3c4a78c59183e03cc0028c9312ae23dc4a68b5317fa25545c888c10e16008424f8a9327622fb46a380db044e12f401e852d1a821de40878113010a29f484a89cf1002040c42088a51eea07040ca85b7022f0e0c1d0410b882e152c1aa410394fa298c23781ab055a0e24052849c810b00542968551093214042c98085080d036e00a81050071028620a8354807b2a4c2fa85950e9e253c62c8c1f01e625345fe8955172200542fa80351d7e29f201cc075000a0084581814b0072253c18e874f04f217c48894039802a0284010849f000a2a240a589af183e31746768545206a1ffc40d80db0be2476c143803912ee312c18e84e31ac2230c4414039802a008424f80051512052c05080db23b60a1c2f8803904662a7c5228cab16aa0c7201cc0150042127c002870b1512052c25e8c1f206a26bc67685450fca028462e87ff01b617c48ed803d1eea180c3fd88b710b2271c496884912360d2c0da81fd00720c7c0818116807300543a3866b0c920e3401c4103802a25345a989af138e223c3f2870b06c628bc19a82ad014a2f0c24e40db802a12f41a5870b0e9e25345fe8b530206005460f9035135e33b42a289c7125a1d3c4a68bfd18b21d1c06d831f0cd6340451d916e81b7005460f9035135e33b42a287e51182271c49687fb104a036c7ba88490ffe206c08581b50e9e25345a98bfd111e207c1b18a2f066a0ab405284e3019d036e00a874f129a2ff42a882b91a1a126c28e912f0db2116c77c80da8217046c13a40a180420014544814b014217c48ed810b129e045e889831c821700540508c1f18ba36ec2d485ab0eea2e5414e40a1802a26bc385874f129e253460f8bfd16a633b42a29035138e24b40508dbb24ea165c028831f0192155c5e881038a0e2a7a064c0151aea1adc03f84170cbe0d5410282ca814300545fe85511a1a147418f8a0e80eb004400a834b0e160014010849f15222c0458b85f50b2a1d3c4a78955129a316462e891b17222ff45a98bed00f2040c25e810b239e032455390951002204403a8f75117e217c0fe81170c6a014408e91cb0706127405080a5172e4f5417f832505fa01fc102841705960d5208ec0150bea1d3c4a68bfd0b2a25545c88bed00f22d4c84a881112522004445881d129e316462e91cf0d0a013c188829b0237138c46141178022005458b8b0925d2453c1c48ce88193005400885f50e9e253c4aa8b91129a2ff403c859517da53540648ebf154d))) (q (q (ReplayFast.packedGroup 6 0xd473681a921ce25a436a86d70ba621ec4ba8ee7038a043c156880b139e030c0da885b031620b414c820f03fd00a631a870b069602340f185af006a00a44b489631dce2ff487b803c80531544046851d03c619fc34085950e160d2c2a28029027e354401e897512f623dc0388073038a00ac07b407183c61c2c046851d0aa201c412889cf0b26037481581c480e301c40b182510b2500f601485510a3a19fc340818502be094401e89cf11de043209fc8f312ee06140af8251139e043608685928027009406c80210026006a052c8a1141e04fc0524015802a07420ebc01503e5075600a83d882e300540b841d3802a1a520e1c015074906ee00a8276836f00541b841b5802a0f6a008c01104010156008805482b300540ac41b3802a0af20d7c01109cd015e0088056813b005404e41ad8022103205ec0110179019e00880668087004402141a7802a26020d1c0150a09067e00a8562833b0044177419b80220baa0ccc0151e41065600a8e0c831f00440cf404d802a01320c6c0151295062600a9542830b00544e44183802a3af20c0c0112a9905fe008955082f300546414177802a54c20bac01524b105b600a938e82d7004432c4169802a3c4a0b2c0151421058600a8c2282bf0054897415b80224f0a0abc01108d9055600a852e829b004422f414780220b0a0a1c01518f1050600a93e8827b00544ad413b802a33ea09bc015236501de0088076826b005451d4131802a4622096c0111d5904a60089280824b00441294123802a35d2090c01518d1047e00a9254823b00547a5411b802a398208bc0151c81044e00a90da8223005484e410f802a4252086c0150275042e00a8fe2820b005481a4103802a2d0a080c015187d03fe00889b481ef005441b40f5802a24fa079c0151d7d039600a8e2281c3005463940db802a327a064c011137d02b600a879a815700543ce40a5802a13fa050c0111611026600a879e812f00440ce408f80220632046c011030502160088aba81070044548407b802205fa03ac011159901ae0088b0e80d30044580405b80222b72027c0150eed012e0088a788027004400a81b90272060c0f185cd0b2a004c00581cf000e445c01d896912d6258c4b88d4d06da2ff468085b5175e4fa403c83790f3500ee0d491170b2a33b46a085450a2e200c4e3885f0076152c2ab85590a1a273c1fb8651175e09049e4891c8077005472c8e1312ea411c9cc4013802a00440dc85950e1612f41a581390306127c01a85510076439c73681a911e225d44b489630daa1b5c3cf897101a216d42d9818b0026012c0274013802200540c18e6d12c622840f184230736134c009849b027e0112027c011002a060c0f187ff138e282c4e78ebf015500ee00a8011037218d42ca870b097a0d2c0c181e30cfe00ec4b4896312da35345fe88f717da01e401e804b8096201c46f8011002a15440c1851d0fce164c0b484e48097005475f81c4807b00542a88bfd0f3e228433f86810a3a014c01488bf139e3afc09f8105025100ee00881830cfe1a0428e81b90e16078c2a28029002a1ffc2a88595007623c4485897517da01e43cf82511a9e273a01dc0151d1a165462c8f131b760e844a18a0a806b00c4028833b0aba0282014c6810d510096008802515ee00a45798005006a00645778b2f129e307c01d8661113e03f426b81f0806b0094543800500522bbc579809115f24fc4008801512962bdc597894d17fa1e6c0a3894f183e3f8c4aa8b911bf626ac4e484d70a8a244c95d87ff048200be45888d88053004400a8005004a2a1c57b8029002e227c01a8ab1168625a4625874f0be200540088019002e49d45438af7113e2ac45a18969106e124c5698021189600bc07f4035802200540128af70052005c44f800524ea006401a8ad3092620dc4b4803b802239b457b4035839600a2006c05100620fbc00640298022009457b802925ae2a1c5588af9006a004400a8ab115ee25d454e906f0656161a01ac011002a2bdc60f851b13022a72014c029029500c606d805125c6080c03f8065082e14dc0064029804a001401080290be204048ed402fa2260eaa014c011002a0d2c0128af715f21c2c0028aef150e26ac3a7894f129a255c60f8bfd11ee15144e480290572154428e8e6d08e2535436b8ce5085a164c27180968053009457c8005150e00a4028807f02160322014c011002a2bdc57c935515e2227c6ba855900f500960088015000a008424f80310032059c0128b01135e14742a08afd002e49d4790889f12d225bc271805b1e5a3b9c3f88a5702963f143778a9f1cc2126c24c802915660c1410c892f146a2dc4088818b01c100a63e1806b0119009600880150062059c00c80050042127c2fa8595005e1d3c4a78c1f006a00a4012817f115200ea012c02f006a00140188167004a008201dcfb103e10096008849f003200a42fa874f129e31645878c93004a00f2014c0110bea1d3c4a78c59161e25546fd891b0b2a4b142598b09007600a2012c011002a006428f804f0bea1d3c4a78c59278a255c47b89551722230462e85950c6a2a9c63180251b763c4c0c5849b14161f6c45d817d00962e5c087811300263c9c2c9404b802a147c0278111021a164c7d18012807b00441a585f50e9e253c62c8b0f192625545c88dfb007a004458785f51926) (ReplayFast.packedGroup 6 0x1fc40ae81cb03c2096c08881790322064c0c58a0b0fb221a440b80b92361000601280d90002002409281e10372023409c81bd0a9a258c5fe8011011a05d407d81e88013004c000808f004a023412d81b901b2008400480330042009406c81b90002023c009800903c200440f081b90306023412d8139097a00ac081896912de3b9c6a887f10036073c0188557038a09740a481db08220d844e9401b8be202340f180288013023412d8139001225dc4ba8ee7183e029c027401185e200c2004c1e1030603c40c28595011a096c09c849f0012040c4b489710022073c00394d514622edc85f832d2836273c2dc885b0326062c0fe4011802200c40f04009811a078c00585af0012152c2a880510a22145c0bc40138002023c012808d04b607840dc813901b2078c00982f102ba006c0788023006725d460f819d009e073c36f80ed00c1008e0ae81b904ba038200dc595004625dc4ba897d1a9a307c3f8879500360a3c4e7832d0dae433c8ce40238b2a1c2c0c2818301b6057c004809d02da040c929886512d225bc0c9818b04de35343f8823906ba27dc26484970a56046a009c001011e0094046825b0026008c4ba80328047307c0ce8023039d00ce0128001011e004c0f081b900e600c606d81c48053407c0e281a10b49004e012808d04b607840dc813901b2008407880130016073c00380670206494c88b8bb7217e25a44b1818b1a9a2ff403c8bdb1cb1004e046825b03c206e409c81e3093e004c4bb897512fa3b9c6a88c1f0fe2041467685450fca20740e2825d02920d8405b40138e1607840dc808d030a060c009816d0206494c4b4896f032635343f88079100e2194137825d2151004e0f081b9011a078c00480118a961544006c0510289002633f86810cc2060c0c29425015a027426489cf0d6e1fec00d834112de11ec3f8873c800300940dc813901b202340f18021093e004c0ae8001001a06f433a81c50052073c173801122ba0564004852b0a5a25d424a8971183e041402987fb115600cc1304029824a07140ae81b901a6023406c81bd0cea147402a401b820a33b42a289c6801b0004012801302ba0bc40dc813901b202340f18021093e006c2e6803d001a0b9c014897712ea3b9c60f810519da15143f287fb103a00cc0238031053900a60128021011a06e400982f102ba04e4000801b0b9a00f400682e7039e03640f1849f02be02b4368802912d23b9c0e280e501ee01c44058495092e205c3ef818b1e9a0a64186803189b2230a014c1b905e202b4010808d02ba173409c803d001a073c0f1880901ca071200dc15d05e206e406c808d03c6127c07885950036002c0e7800728423cf44bb89750a5614b44b88c1f123604145d787fb00a600cc4559464803716540ae82f1037202340f1849f01021a0433f85af003625dc4ba8ee71aa2307c2a287e5103a0714023829d0926230ca02803080370264192801b061a14b40bc4001804a004c0ae81b9027203640468021006a06f40928001039e0b9c014915c800302340de867502ba0bc41a581b903c6127c01d896912d6258c4b88ee71aa203446fd8bfd02be07140e188a50002064479885b50e8e01fc05f8a1d09a500060cf80e51016212c403886517ea19d4026862b0e420ab423f89d7018e032c296800113ce1f7c24a811a807702340de8bf50cea0d2c0f1849f020a33b42a287fb138e014c42388ab007625dc4bc89711aa237ec0e280ef10ce022c38d8e8904d9022e36482d50c560ccc154403b811a06f408281e319da15144e381c3038900d6012801302ba0bc40dc813901b202340f180210076173401e800d039e0b9c01a896912c625c45fe916f02be02b40c586d1038a039407a89cf092a03e201ac0d902720234010815d0b9a00f400681cf222e0b9c0f18ced0a8a1fec01a897712ea25c48b7818b171e011a01ac08d01b233b409c802102ba173401e800d039e445c0f185450ff600d40e2400d8e1618d4006896317fa026419280310a3a124c052403d8cc2002c36f80d4807704e404681e301e2165401e8081039e001ca108975183e00ea040c00d12c62ff404c832500621474249811a801b1fac7368517001900f62ca800b007a258c5fe8099064a00c424980f4807b023433f86810cd616540f185450ff621640e2817103fe00f44bb897501ee2e3c0c580e8807b06140728806803719ac385834b007a00c2009c0250026049400d85f108ed006e012808d01b2004c0de8675024a06e409c81e3011607a40c8925306160c3400d81cf05ce02048028d2f18b224dc0e280f313c5006e04681b9037a19d40f4819124a60c3418581e3003625a44b589631aa237ec5fe81c501e6278c35b805c803739b400d8205078a243a045c0fb024901ce2a58b408053445c33a897712ea34bc4b8813519f1006e3f58e6d0a2e041a009c025004203640098029003501c65128807066202aa01ac0f3101202b40558557021100ae011800a805317c40dc8139011a127c2e685950bee07a488980290016073c00381a9005625a44b5896312e20db45fe8141175e061472c8a31283615642dc8193011500ae25e808d03c6041467685451006014c4e3885f116a00ac4bb89751a9a246c0a08baf208e314c22b8387078500ae0c28e59146215644e78331038900a60958595027202340f186350052)) (q (ReplayFast.packedGroup 6 0xc2c0b981bb02f201940fa81cf030e3bba01ac0930a4e1b040858023230e1fec389803112ee354401a88950242155c40381b106620aa201ac559069206da018c0f30069005e049852703821b041a58031126e25d448981d3002e19f418582cf042205e2018c0930a4e1b042d38c1f0216008c0aa87fb0ffe3a34018803512ee353472e89eb008e075c2cf801c806b074c0c289ce806307041a5806f01e61f744bc8dfb0e3e11ec18a4011894a0002002c0110062000c002923105b900c60088003000a4e440a54029823a273c9c389c6804f06ac4a7894d11c6011c5a986c3019a0ab2011c10b02aa04c44e3401b93622cbc5384011804606b401183d7004610e41a580230022006c00c851d00520b1c169800f032a0584330867d0cca0c34597894d16a62554618894f18ba0b4c1a5814b09c6009a00dc4e3003500a60038fae8047052c0118083016a001c00882d100d2545c0148025009625545c8806b254a0284a89802e8053020c168804b000e01a4a8b8955172201ac4a68b5303560ab406082d3031e060409185df0a96300c09440238696035c008801b00320bec28e8023005229c430281950cc2199457d814b005f0fac19f920d0f6e1c0ca6c40298296001c00882fb2a2e25345a989551862253c62e834b01ae006c0e380190a3a008c1698161061a065433e86650cc2003c013c793004e326c40187ff11261fe401f802903564cac23c80eb055900a607e8a72804f03f4550402385f6001c57e8aa314ea545c0d5894d16a60ab406080390295006e003818f05f6001c00d8f7107262a2454684d702464acc0c689550046253200dc2fb003600a426b802680532a7c53889b10c0a068c02f894d039a2ff4079811d17a219ec2958194804f0bec00382d32a2e1b040c68955129a048c011cdfb17222ff42ab85590d821614013816f101631ac0d5802e80370bec0038afd154629d4a8b85fd03564cac4aa894d039a0ccc1988c3117222ff40b28034802f271c3ee81d50e3d0046001802509ba1294071400b80d20634035400780060024003803b0036001e00380170022073c078859d011a00dc12d800b02ce006400481b3022200b40a740118296004400dc009000e1b9c21b40118022052a006c01900b602840348493001900460038037002e004400d8085016a0284034804b0bfa06ac16b8955129a2e445a980312775006e0088037000e059c00b801900520d949fe830526da16740d98a690a3a17f40b040118012006c0088022803700dc00d93db27fa001c0b38019060a147428d817912d2061c6a88007006e3f1c906827d05b2068415680c100733db42654037801200e401b403ba462054a01cc1cb000d00c665182ac80570f2476f400d8b3a02ea003c00d001201f4003402389ba01d2006c009000e182c6e88022800f00240148031007602340f18139037203c40f4802b029e078c046815309be13440038975183e00e40059186800f0714046852703d203c40f1818501e600340e7800b000e17542ce91870662046c4b4848f0922353413d400d81e606140d580930696149c385803910a221ec5bf82ad0662201c40087f510ca208c01f80cf1f963f7c24880a302860c2c00687fb0aa2069405685cf01ed00e631a85a70e16307c460800d091a1544509400d8072003413f82ca807700a4954870b0012169c0148031007613745408075133e2b145558a69060a0b5c2fe894f129a25640b08c1f17fa1fc4296852b0afe163408f8e5920a6339201dc029255200a401884dd0e162a045628a690bfa1d3c4aa894d18622ff45a9818514d217f403a834b09c62a5c9c484610312073401ac80714663372018c029006202340dc814f0a4e00d40f080570016001c12e8ca8806b00d400440398d1600342ae82cb0fe60cec37294ae806b054c16e82db17c201040df808701620ecc243403180524aa40148031006713749fe8a8100ea267c5628305152e0cac2d281a70816174c0b0403180525002015c1e1038a06ac2d2402985ca0022011c9e511d5006e00480118c46457a004c0010032009406c808d001206f46f4896300220bdc1148091185e0574249801b01bd004601280d9000200640468009037a37a44b688f712d637ec4b4897112c619d428e813903c6008424f801103c2096c0b68ee903d2062c01181cf01be33e411d8111093612643ec87db102e228c0be80b90b2611fc1d0402380f606f4011805901e1008e31a8019011a37a44b188a112d637ec4b48d4d12e219d44e69301002602f42118381178a2872009cdb726e25164a1f81468023009404680d9027200240de8001003237a44b18021002203c400980df0086124c617815c8027009401080d90272000400481bd002203c40468675003237a44b480d112c622844b881e3093e1bc400980bd07ee03fc20f801b03224104719830d1ecd006e37880ed03d1004e07886f1011a03640de80191bd225a46a8805d0389004604680191bd225a42ca801102ba124c07b40118032023428e86751bd225a44b8896b1bf60d2c2ca8dcd19c227345e38d4d26020e640c580d112da23dc6a881e306d60a9c008830d0976046c35b849b0932282c3db81c5008a1ffc2a583491e91004601c808c8013009404680010032147409c80d903c6008424f870b002e002c1738199023625bc249849b0932) (ReplayFast.packedGroup 6 0x6002c006814f0802002c000800d029e04e40e2808d03c2001c0dc80190a4204f4059812b00124e44002400d8016002400381b9038a006400081e10272023428e802d0279001e3c98007001606f400081e10272078c04680050b9a071412e800917ca28ac2d38ee71aa2027c44c8897183e2ff4081851b021605dc080810f0cf604646d1400b8016054c00280010626008c012400b80020c4c0129231000b001c0008005003201b4189800b011a078c0f0825b037a03c40e2800d0042053c2d3953f0a4206cc4b4896b12de04f40bc859f0b4235446fd87f1015e02cc3ec87db107e207c00780110ba20aa4156832909a2033a008c5a10026065c1b380110225004e82a918300231b0c152400f8cf619f400e400d801603c400381bd001a024425282d2801b0014036800b038a03c400381bd000207840468313003200340ae8493001e036400889691dce354407b8a35030e33ac6bd81e3011a0ed42e485cb0c5219840f4811314061b0c40540118016001400c808d000207842e3806c801f1654014854c801b0014036800b038a03c400381bd011a000412d81e103c60c4c00c801302f6073c0cd81030b3a1ae44b480f7022e3534044849b04d2397482381b510b9002e006800b00ee00140058069000e01ac2fc8019001a01d4246801500da471c009801a801700349b6800500da0054182800d00020c4c01285a7003200442fc91c7001e05844a78955129a25642908525183e31746fd8b9116a61fc44cf8a970216040c51a82b50016007c0b4842f0356538a008c015001a005c25e800500da0c1400083130032001c4db8ac9154654fc29084e112d2058409e81b31aa202bc2cf85a10ba21f6c15482ad103e0ca4067400d802a00041898025000a01b400c800700220324034806b016a471c015805b001a124ca898027223e012a015c007002201ac00a800500da01a48e38955172202d400c894f02d2246c2fc80c900560c04181801302fe028400d8e5d093605443ec8529029900ae0008313002201a4002806d000e01ac2fc8025005a2e5a008c00106260094015802f002218142528a70803f10ac00f402f80020c4c012800500da0054182802b238e253c62e8c1f049e040a015c001062600940038afd002217f42528a74802300140368015060a00041898011003100560008313004a169c002806d0032001c0428ab3156e266c2fc8b2f001e253c02f88d1183e042c3ff8e8d00562aac09980c5015e0052015c001010a2acc0038ab7152a17e41898b2f129e246c002806d12aa2e4460f810b1336017c00c800f0ff621640178ab5002600aa017c6b90cca0504a118e5d03f900ae0028001000e2adc1898ab3165e2a5400c899b004a2ab42498027094a299a009c001000e01ec009402981ea258a00dc955172201a4003817f02b6055c2eb80ba802f001c002801900da1ed41828001062617e4008c51d02c1002e86289a5022a271a002c0070002063c002808d03c604e40f0825b037a03c436081c504ba143c5f291950152129c28b84b5029d0016003818f00020c4c00580050065002e000800702d6002a002c011000e063c0008313000a0c5c00d894f129a307c62e8bfd0216326c09685450ab200a48c08177152900460008313094a0092002c001000e2a24a77818d151900060018001001201f400092310011000600280f100020064046851d0022053c246802b002e054a015c08d000e00c200bc0050022053c00482dd000200642468019000a023428e807f1f8e00ac017854b07ee198426a401180020064002808d0a3a001c00480f1002205742498017006305ec0e7859d0235005e0048001003212941da8b2313ca06bc82580630129004600280f10002006400381bd011a071400881cf009212940f44011800201fc1d780111f0a12c40978fac802301fc1d789e5209600ba000c01702a600440008023a72244b200bc01124620002008c005000e06e40de813903c6023407886c1002207a4169801702ba34544bb897512f235446a68c1f1bf63f642a2810b12261fec3ff8b8f01ee280c0e24017800e001400881e9037206f407886c1012e04e404680170256008c0a78527016607140d581c9028604ec17f832506ea0dcc45381268047005c0038005002207a40dc81bd01e21b0404b8001038a07240d5813b064a001409c808d000e3e141da80a91f2e12c428b814305fe0bf43f68372802f12f40038005002206f407882d303d206e436080010b4e025c09c81e3011a07140d581a302760c941998017029e024c0d586c1004625dc4ba8d4d183e3f646ab810b02aa167c00e803480471b040c280311016008c45889691a9a236200bc007000a06f407882d3000a04e400381bd03c602347c283b5164602a428b814305fe0c3418580e713ae1fb409b82fd0cc205ec04d85cb044a41e2008c011002e0b7201ac5270d8200d433d847f026d00d636087fb138e1ffc0188e8d12ee35340eb8e5d13d5005e16d8005011a00440a785270372001c0de80f10d82025c0008413002e107c33d8065195205cc192824c802f001404681e30272001c0de81b9000203c4008814f038a005c36084130c52024c16d80d70a4e025c1a5803512c62ff405680ab00620c944e3824d0cfa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314775 : (runProg 6 (evenMask 217) (s2314775,get4 s2314775 0) p2314775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h48 h58 h59 h64 h89 h93 h100
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u29 := (R u93 Z1428 93)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u121 (R u93 (R u89 Z1249 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1255 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have good : Claims4 f s2314775 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3376,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1032 93),Z3974,(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1866,Z2660⟩,⟨⟨(R u71 Z310 71),Z3578,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1200,(R Z4052 u90 90),Z1200,Z1200⟩,(R Z2034 u36 36),Z2771⟩,⟨⟨(R u93 Z609 93),Z3778,(R u93 Z609 93),(R u93 Z609 93)⟩,⟨Z1492,Z4156,Z1492,Z1492⟩,Z2300,Z2854⟩,⟨⟨(R u1 Z804 1),Z3896,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1647 1),(R u48 Z2437 48),Z3199⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3425,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1091 70),Z3994,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1909 6),(R u100 Z2685 100)⟩,⟨⟨(R u1 Z377 1),Z3620,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1327,(R Z4072 u91 91),Z1327,Z1327⟩,(R u44 Z2119 44),Z2792⟩,⟨⟨(R u70 Z664 70),Z3809,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1523,Z2335,(R Z2885 u64 64)⟩,⟨⟨Z898,Z3918,Z898,Z898⟩,(R Z1715 u36 36),(R u57 Z2503 57),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3489,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u7 Z1127 7),Z4012,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1946 70),Z2721⟩,⟨⟨Z474,Z3674,Z474,Z474⟩,⟨Z1382,Z4114,Z1382,Z1382⟩,Z2185,Z2811⟩,⟨⟨(R u7 Z701 7),Z3835,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1569,(R Z2376 u112 112),Z2911⟩,⟨⟨Z951,Z3936,Z951,Z951⟩,Z1763,Z2586,Z3297⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3525,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1170,Z4031,Z1170,Z1170⟩,(R u7 Z1978 7),Z2753⟩,⟨⟨Z556,Z3726,Z556,Z556⟩,⟨Z1421,Z4133,Z1421,Z1421⟩,(R u44 Z2239 44),Z2834⟩,⟨⟨Z739,Z3868,Z739,Z739⟩,Z1617,Z2398,(R u57 Z3110 57)⟩,⟨⟨Z982,Z3954,Z982,Z982⟩,(R u100 Z1832 100),(R Z2620 u59 59),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3384,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1057,Z3978,Z1057,Z1057⟩,Z1879,(R Z2673 u36 36)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3601,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1210,(R Z4057 u90 90),Z1210,Z1210⟩,(R Z2061 u112 112),Z2779⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3784,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,⟨Z1497,Z4160,Z1497,Z1497⟩,Z2306,Z2858⟩,⟨⟨Z847,Z3902,Z847,Z847⟩,(R u1 Z1655 1),(R u48 Z2444 48),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3445,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1099 70),Z3998,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1918 6),(R u100 Z2689 100)⟩,⟨⟨Z421,Z3639,Z421,Z421⟩,⟨(R (R Z1344 u25 25) u59 59),(R Z4076 u91 91),(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z2126,Z2797⟩,⟨⟨(R u70 Z673 70),Z3817,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1540,(R u48 Z2342 48),Z2890⟩,⟨⟨Z905,Z3922,Z905,Z905⟩,(R u100 Z1722 100),Z2542,Z3247⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3500,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u71 Z1139 71),(R Z4016 u90 90),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1951 70),Z2725⟩,⟨⟨Z486,Z3691,Z486,Z486⟩,⟨Z1386,Z4119,Z1386,Z1386⟩,(R (R (R Z2219 u105 105) u108 108) u123 123),Z2815⟩,⟨⟨Z709,Z3841,Z709,Z709⟩,(R Z1585 u91 91),(R Z2381 u112 112),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨Z956,Z3940,Z956,Z956⟩,(R u100 Z1774 100),(R (R Z2591 u113 113) u122 122),Z3305⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3547,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1178,Z4037,Z1178,Z1178⟩,(R u71 Z1993 71),Z2757⟩,⟨⟨Z567,Z3737,Z567,Z567⟩,⟨(R (R Z1425 u90 90) u91 91),Z4137,(R (R Z1425 u90 90) u91 91),(R (R Z1425 u90 90) u91 91)⟩,Z2277,Z2838⟩,⟨⟨(R u48 Z752 48),Z3876,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1626,Z2420,(R u57 Z3122 57)⟩,⟨⟨Z992,Z3960,Z992,Z992⟩,(R u100 Z1841 100),(R (R Z2642 u113 113) u123 123),Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3390,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u6 Z1069 6),Z3982,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1889,Z2677⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3610,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1280,(R Z4061 u90 90),Z1280,Z1280⟩,(R u57 Z2074 57),Z2783⟩,⟨⟨(R u6 Z644 6),Z3792,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1505 u29 29),Z4164,(R Z1505 u29 29),(R Z1505 u29 29)⟩,(R (R Z2325 u105 105) u125 125),Z2869⟩,⟨⟨Z860,Z3906,Z860,Z860⟩,(R u65 Z1670 65),(R u48 (R u44 Z2453 44) 48),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3465,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z4004,Z1105,Z1105⟩,(R u6 Z1924 6),(R u100 Z2693 100)⟩,⟨⟨Z433,Z3645,Z433,Z433⟩,⟨(R (R Z1348 u25 25) u59 59),Z4095,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2803⟩,⟨⟨(R u70 Z679 70),Z3824,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1552,Z2348,Z2899⟩,⟨⟨Z916,Z3928,Z916,Z916⟩,(R u100 Z1730 100),Z2560,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3509,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u71 Z1148 71),Z4022,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1965 7),Z2736⟩,⟨⟨Z507,Z3708,Z507,Z507⟩,⟨Z1390,Z4123,Z1390,Z1390⟩,(R u48 (R u44 Z2224 44) 48),Z2820⟩,⟨⟨(R u71 Z721 71),Z3860,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1595,(R u48 Z2385 48),Z3096⟩,⟨⟨Z972,Z3944,Z972,Z972⟩,(R u100 Z1780 100),Z2598,(R Z3314 u112 112)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3566,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1187,Z4042,Z1187,Z1187⟩,(R u71 Z2000 71),Z2761⟩,⟨⟨(R Z577 u108 108),Z3759,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u93 (R u89 Z1460 89) 93),Z4148,(R u93 (R u89 Z1460 89) 93),(R u93 (R u89 Z1460 89) 93)⟩,Z2283,Z2843⟩,⟨⟨Z771,Z3880,Z771,Z771⟩,Z1634,Z2425,Z3168⟩,⟨⟨Z1000,Z3966,Z1000,Z1000⟩,(R (R u100 Z1849 100) u108 108),Z2647,Z3339⟩⟩⟩,⟨⟨⟨⟨Z35,Z3413,Z35,Z35⟩,⟨(R u6 Z1076 6),(R Z3986 u91 91),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1900 u69 69),(R u100 Z2681 100)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3615,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z4067 u91 91),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u57 Z2081 57),Z2787⟩,⟨⟨(R u6 Z651 6),Z3801,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u93 Z1511 93),(R u48 Z2330 48),(R Z2880 u64 64)⟩,⟨⟨Z884,(R Z3910 u91 91),Z884,Z884⟩,Z1693,(R u57 Z2496 57),Z3231⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3479,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1118 7),Z4008,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1938 70),Z2703⟩,⟨⟨Z460,Z3663,Z460,Z460⟩,⟨Z1378,Z4099,Z1378,Z1378⟩,(R (R Z2168 u105 105) u122 122),Z2807⟩,⟨⟨(R u7 Z694 7),Z3828,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1560 u29 29),Z2363,Z2907⟩,⟨⟨Z931,Z3932,Z931,Z931⟩,Z1744,(R Z2566 u58 58),Z3291⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3517,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1155 71),Z4027,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1973 7),(R Z2749 u113 113)⟩,⟨⟨Z528,Z3719,Z528,Z528⟩,⟨Z1395,Z4128,Z1395,Z1395⟩,(R u48 (R u44 Z2230 44) 48),Z2829⟩,⟨⟨(R u71 Z729 71),Z3864,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1611 u64 64),(R u48 Z2392 48),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z977,(R Z3948 u90 90),Z977,Z977⟩,Z1789,(R Z2615 u59 59),Z3318⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3572,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1193,Z4046,Z1193,Z1193⟩,Z2005,Z2766⟩,⟨⟨Z584,Z3763,Z584,Z584⟩,⟨(R u93 Z1468 93),Z4152,(R u93 Z1468 93),(R u93 Z1468 93)⟩,Z2292,Z2847⟩,⟨⟨(R Z790 u112 112),Z3884,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1638,(R Z2431 u112 112),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z1004,Z3970,Z1004,Z1004⟩,Z1854,Z2652,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3378,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1039 93),Z3975,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1869,Z2662⟩,⟨⟨(R u71 Z311 71),Z3579,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1202,(R Z4053 u90 90),Z1202,Z1202⟩,(R u100 Z2038 100),Z2776⟩,⟨⟨Z610,Z3780,Z610,Z610⟩,⟨Z1493,Z4157,Z1493,Z1493⟩,Z2301,Z2855⟩,⟨⟨(R u1 Z808 1),Z3897,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u1 Z1649 1),(R u48 Z2439 48),Z3200⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3427,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1093 70),Z3995,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1912 6),Z2686⟩,⟨⟨(R u1 Z379 1),Z3632,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1328,(R Z4073 u91 91),Z1328,Z1328⟩,(R u44 Z2121 44),Z2793⟩,⟨⟨(R u70 Z667 70),Z3810,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1533 u90 90),Z2337,Z2886⟩,⟨⟨Z900,Z3919,Z900,Z900⟩,(R Z1716 u36 36),(R u57 Z2505 57),(R Z3237 u59 59)⟩⟩,⟨⟨⟨Z188,Z3491,Z188,Z188⟩,⟨(R u7 Z1129 7),Z4013,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1947 70),Z2722⟩,⟨⟨Z477,Z3680,Z477,Z477⟩,⟨Z1383,Z4116,Z1383,Z1383⟩,(R Z2196 u59 59),Z2812⟩,⟨⟨(R u7 Z703 7),Z3837,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1570,(R Z2377 u112 112),(R u57 Z2923 57)⟩,⟨⟨Z952,Z3937,Z952,Z952⟩,(R Z1768 u36 36),(R (R Z2588 u113 113) u122 122),Z3299⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3543,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1172,(R Z4032 u90 90),Z1172,Z1172⟩,Z1979,Z2754⟩,⟨⟨Z558,Z3727,Z558,Z558⟩,⟨(R (R Z1422 u90 90) u91 91),Z4134,(R (R Z1422 u90 90) u91 91),(R (R Z1422 u90 90) u91 91)⟩,(R u48 (R u44 Z2242 44) 48),Z2835⟩,⟨⟨(R u48 Z746 48),Z3873,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1620,Z2399,(R u57 Z3111 57)⟩,⟨⟨Z983,Z3957,Z983,Z983⟩,(R u100 Z1835 100),Z2626,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3385,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u6 Z1060 6),Z3979,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1883,Z2674⟩,⟨⟨Z315,Z3602,Z315,Z315⟩,⟨Z1212,(R Z4058 u90 90),Z1212,Z1212⟩,(R u57 Z2067 57),Z2780⟩,⟨⟨Z633,Z3786,Z633,Z633⟩,⟨Z1499,Z4161,Z1499,Z1499⟩,Z2311,Z2859⟩,⟨⟨Z854,Z3903,Z854,Z854⟩,(R u1 Z1656 1),(R u48 (R u44 Z2446 44) 48),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z88,Z3446,Z88,Z88⟩,⟨(R u70 Z1100 70),Z4001,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1920 6),(R u100 Z2690 100)⟩,⟨⟨Z424,Z3641,Z424,Z424⟩,⟨(R (R Z1345 u25 25) u59 59),Z4091,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u44 Z2132 44),Z2800⟩,⟨⟨(R u70 Z674 70),Z3818,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1541,(R u48 Z2343 48),Z2892⟩,⟨⟨Z907,Z3925,Z907,Z907⟩,Z1724,Z2545,Z3257⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3501,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u71 Z1142 71),(R Z4017 u91 91),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1952,Z2726⟩,⟨⟨Z490,Z3699,Z490,Z490⟩,⟨Z1387,Z4120,Z1387,Z1387⟩,(R (R (R Z2220 u105 105) u108 108) u123 123),Z2817⟩,⟨⟨(R u71 Z714 71),Z3854,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1587,Z2382,Z3052⟩,⟨⟨Z958,Z3941,Z958,Z958⟩,(R u100 Z1775 100),(R (R Z2592 u113 113) u122 122),Z3308⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3550,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1181,Z4038,Z1181,Z1181⟩,(R u71 Z1994 71),Z2758⟩,⟨⟨Z574,Z3739,Z574,Z574⟩,⟨(R u93 (R u89 Z1455 89) 93),Z4138,(R u93 (R u89 Z1455 89) 93),(R u93 (R u89 Z1455 89) 93)⟩,Z2278,Z2839⟩,⟨⟨(R u48 Z755 48),Z3877,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1628,Z2421,(R Z3129 u29 29)⟩,⟨⟨Z995,Z3961,Z995,Z995⟩,(R (R u100 Z1846 100) u108 108),(R Z2643 u113 113),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3403,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u6 Z1071 6),(R Z3983 u90 90),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1890,Z2678⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3611,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1281,(R Z4062 u90 90),Z1281,Z1281⟩,(R u57 Z2076 57),Z2784⟩,⟨⟨(R u6 Z647 6),Z3793,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1506 u29 29),Z4165,(R Z1506 u29 29),(R Z1506 u29 29)⟩,(R (R Z2327 u105 105) u125 125),Z2871⟩,⟨⟨Z863,(R Z3907 u90 90),Z863,Z863⟩,(R u65 Z1673 65),(R (R u48 Z2459 48) u64 64),Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3467,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1110,Z4005,Z1110,Z1110⟩,(R u6 Z1925 6),Z2695⟩,⟨⟨Z437,Z3649,Z437,Z437⟩,⟨Z1375,Z4096,Z1375,Z1375⟩,(R (R Z2165 u105 105) u108 108),Z2804⟩,⟨⟨Z682,Z3825,Z682,Z682⟩,Z1553,Z2360,Z2900⟩,⟨⟨Z919,Z3929,Z919,Z919⟩,(R u100 Z1731 100),(R Z2562 u58 58),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3510,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1150 71),Z4023,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1967 7),Z2742⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z3710,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,⟨Z1391,Z4125,Z1391,Z1391⟩,(R u44 Z2226 44),Z2821⟩,⟨⟨(R u71 Z723 71),Z3861,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1601,(R u48 Z2386 48),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z973,Z3945,Z973,Z973⟩,Z1783,Z2601,(R Z3315 u112 112)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3568,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1189,Z4043,Z1189,Z1189⟩,(R u71 Z2002 71),Z2762⟩,⟨⟨(R Z578 u108 108),Z3760,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u93 Z1462 93),Z4149,(R u93 Z1462 93),(R u93 Z1462 93)⟩,Z2284,Z2844⟩,⟨⟨Z777,Z3881,Z777,Z777⟩,Z1635,Z2427,Z3178⟩,⟨⟨Z1001,Z3967,Z1001,Z1001⟩,(R (R u100 Z1850 100) u108 108),Z2648,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3415,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1077 6),Z3989,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1901 u69 69),Z2682⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3616,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z4068 u91 91),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u57 Z2083 57),Z2788⟩,⟨⟨(R u6 Z653 6),Z3803,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u93 Z1516 93),(R u48 Z2331 48),(R Z2881 u64 64)⟩,⟨⟨(R (R Z892 u81 81) u90 90),Z3913,(R (R Z892 u81 81) u90 90),(R (R Z892 u81 81) u90 90)⟩,Z1699,(R u57 Z2497 57),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3481,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1120 7),Z4009,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1940 70),Z2704⟩,⟨⟨(R (R Z468 u73 73) u90 90),Z3665,(R (R Z468 u73 73) u90 90),(R (R Z468 u73 73) u90 90)⟩,⟨Z1379,Z4100,Z1379,Z1379⟩,(R (R Z2169 u108 108) u122 122),Z2808⟩,⟨⟨(R u7 Z695 7),Z3829,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u93 Z1562 93),Z2365,Z2908⟩,⟨⟨(R (R Z945 u81 81) u91 91),Z3933,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,Z1746,(R Z2567 u58 58),Z3292⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3519,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1156 71),Z4028,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1974 7),(R Z2750 u125 125)⟩,⟨⟨(R u44 Z531 44),Z3721,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1418,Z4129,Z1418,Z1418⟩,(R u44 Z2233 44),Z2830⟩,⟨⟨(R u71 Z730 71),Z3865,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1612 u64 64),Z2394,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z978,(R Z3949 u91 91),Z978,Z978⟩,Z1798,(R Z2616 u59 59),Z3319⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3574,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1194,Z4047,Z1194,Z1194⟩,Z2011,Z2767⟩,⟨⟨Z587,Z3764,Z587,Z587⟩,⟨(R u93 (R u89 Z1471 89) 93),Z4153,(R u93 (R u89 Z1471 89) 93),(R u93 (R u89 Z1471 89) 93)⟩,Z2297,Z2849⟩,⟨⟨(R u1 Z795 1),Z3885,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1639,(R Z2432 u112 112),(R Z3183 u58 58)⟩,⟨⟨Z1017,Z3971,Z1017,Z1017⟩,Z1857,Z2654,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1045 93),Z3976,(R u93 Z1045 93),(R u93 Z1045 93)⟩,(R Z1874 u5 5),Z2665⟩,⟨⟨(R u71 Z312 71),Z3598,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1204,(R Z4054 u90 90),Z1204,Z1204⟩,(R u100 Z2043 100),Z2777⟩,⟨⟨(R u93 Z616 93),Z3782,(R u93 Z616 93),(R u93 Z616 93)⟩,⟨Z1494,Z4158,Z1494,Z1494⟩,Z2302,Z2856⟩,⟨⟨(R Z814 u25 25),Z3900,(R Z814 u25 25),(R Z814 u25 25)⟩,(R u1 Z1650 1),(R u48 (R u44 Z2440 44) 48),Z3204⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3441,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1095 70),Z3996,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1914 6),(R u100 Z2687 100)⟩,⟨⟨(R u1 Z383 1),Z3633,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1330,(R Z4074 u91 91),Z1330,Z1330⟩,Z2122,Z2794⟩,⟨⟨(R u70 Z668 70),Z3811,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1534,Z2339,Z2887⟩,⟨⟨Z902,Z3920,Z902,Z902⟩,(R u100 Z1720 100),(R u57 Z2506 57),Z3245⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3495,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1130 7),Z4014,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1949 70),Z2723⟩,⟨⟨Z480,Z3689,Z480,Z480⟩,⟨Z1384,Z4117,Z1384,Z1384⟩,Z2214,Z2813⟩,⟨⟨(R u7 Z704 7),Z3839,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u93 Z1575 93),(R Z2378 u112 112),(R u57 Z2924 57)⟩,⟨⟨Z953,Z3938,Z953,Z953⟩,(R Z1769 u36 36),(R (R Z2589 u113 113) u122 122),Z3301⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3545,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1174,(R Z4033 u91 91),Z1174,Z1174⟩,(R u71 Z1988 71),Z2755⟩,⟨⟨Z561,Z3733,Z561,Z561⟩,⟨(R (R Z1423 u90 90) u91 91),Z4135,(R (R Z1423 u90 90) u91 91),(R (R Z1423 u90 90) u91 91)⟩,(R u44 (R Z2247 u36 36) 44),Z2836⟩,⟨⟨(R u48 Z749 48),Z3874,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1622,Z2401,(R u57 Z3116 57)⟩,⟨⟨Z984,Z3958,Z984,Z984⟩,(R u100 Z1837 100),Z2639,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3386,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u6 Z1063 6),Z3980,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1884,Z2675⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3603,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1213,(R Z4059 u90 90),Z1213,Z1213⟩,(R u57 Z2070 57),Z2781⟩,⟨⟨(R u6 Z638 6),Z3787,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1500,Z4162,Z1500,Z1500⟩,(R (R Z2323 u105 105) u125 125),Z2862⟩,⟨⟨Z856,Z3904,Z856,Z856⟩,(R u1 Z1658 1),(R u48 (R u44 Z2448 44) 48),(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3456,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1102 70),Z4002,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1921 6),Z2691⟩,⟨⟨Z427,Z3642,Z427,Z427⟩,⟨(R (R Z1346 u25 25) u59 59),Z4092,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R Z2142 u58 58),Z2801⟩,⟨⟨(R u70 Z676 70),Z3820,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1543,(R u48 Z2345 48),Z2893⟩,⟨⟨Z911,Z3926,Z911,Z911⟩,Z1725,Z2548,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3505,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u71 Z1144 71),Z4019,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1958,Z2729⟩,⟨⟨Z493,Z3703,Z493,Z493⟩,⟨Z1388,Z4121,Z1388,Z1388⟩,(R (R Z2221 u108 108) u123 123),Z2818⟩,⟨⟨(R u71 Z717 71),Z3858,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1589,(R u48 Z2383 48),(R u44 Z3072 44)⟩,⟨⟨Z962,Z3942,Z962,Z962⟩,(R u100 Z1777 100),Z2594,(R Z3311 u112 112)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3563,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1184,Z4039,Z1184,Z1184⟩,(R u71 Z1997 71),Z2759⟩,⟨⟨(R Z575 u108 108),Z3756,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u93 Z1456 93),Z4139,(R u93 Z1456 93),(R u93 Z1456 93)⟩,Z2279,Z2840⟩,⟨⟨(R u48 Z758 48),Z3878,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1631,Z2422,Z3158⟩,⟨⟨Z998,Z3962,Z998,Z998⟩,(R (R u100 Z1847 100) u108 108),(R (R Z2644 u113 113) u123 123),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3410,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1073 6),(R Z3984 u90 90),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1892,(R u100 Z2679 100)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3613,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1286,(R Z4064 u91 91),Z1286,Z1286⟩,(R u57 Z2078 57),Z2785⟩,⟨⟨(R u6 Z648 6),Z3794,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u93 Z1509 93),Z4166,(R u93 Z1509 93),(R u93 Z1509 93)⟩,(R (R Z2328 u105 105) u125 125),Z2875⟩,⟨⟨Z866,(R Z3908 u90 90),Z866,Z866⟩,(R u65 Z1679 65),(R u57 Z2490 57),Z3225⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3472,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1113 7),Z4006,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1926,Z2700⟩,⟨⟨Z440,Z3651,Z440,Z440⟩,⟨Z1376,Z4097,Z1376,Z1376⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2805⟩,⟨⟨Z686,Z3826,Z686,Z686⟩,(R Z1555 u29 29),Z2361,Z2903⟩,⟨⟨Z921,Z3930,Z921,Z921⟩,(R u100 Z1733 100),(R Z2563 u58 58),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3512,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1152 71),Z4025,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1968 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R (R Z526 u73 73) u91 91),Z3713,(R (R Z526 u73 73) u91 91),(R (R Z526 u73 73) u91 91)⟩,⟨Z1392,Z4126,Z1392,Z1392⟩,(R u44 Z2227 44),Z2823⟩,⟨⟨(R u71 Z726 71),Z3862,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1609 u64 64),(R u48 Z2388 48),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z975,Z3946,Z975,Z975⟩,Z1784,Z2607,(R Z3316 u112 112)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3569,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1190,Z4044,Z1190,Z1190⟩,(R u71 Z2003 71),Z2764⟩,⟨⟨(R Z579 u108 108),Z3761,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u93 (R u89 Z1465 89) 93),Z4150,(R u93 (R u89 Z1465 89) 93),(R u93 (R u89 Z1465 89) 93)⟩,Z2286,Z2845⟩,⟨⟨(R Z787 u112 112),Z3882,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1636,(R Z2429 u112 112),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z1002,Z3968,Z1002,Z1002⟩,(R (R u100 Z1851 100) u108 108),Z2649,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3417,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1086 70),Z3990,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1902 u69 69),(R u100 Z2683 100)⟩,⟨⟨(R u1 Z370 1),Z3617,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4070 u91 91),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z2086,Z2790⟩,⟨⟨Z656,Z3805,Z656,Z656⟩,(R u93 Z1517 93),(R u48 Z2332 48),(R Z2883 u64 64)⟩,⟨⟨(R (R Z895 u81 81) u90 90),Z3914,(R (R Z895 u81 81) u90 90),(R (R Z895 u81 81) u90 90)⟩,Z1701,(R u57 Z2499 57),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨Z141,Z3486,Z141,Z141⟩,⟨(R u7 Z1122 7),Z4010,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1941 70),Z2712⟩,⟨⟨(R (R Z471 u73 73) u90 90),Z3668,(R (R Z471 u73 73) u90 90),(R (R Z471 u73 73) u90 90)⟩,⟨Z1380,Z4101,Z1380,Z1380⟩,Z2170,Z2809⟩,⟨⟨(R u7 Z697 7),Z3830,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u93 Z1563 93),Z2372,Z2909⟩,⟨⟨(R (R Z948 u81 81) u91 91),Z3934,(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,Z1758,Z2579,Z3294⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3521,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1158,Z4029,Z1158,Z1158⟩,(R u7 Z1976 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u44 Z534 44),Z3722,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1419,Z4130,Z1419,Z1419⟩,(R u48 (R u44 Z2235 44) 48),Z2832⟩,⟨⟨(R u71 Z732 71),Z3866,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1613 u64 64),Z2395,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z979,(R Z3950 u91 91),Z979,Z979⟩,(R u100 Z1826 100),(R Z2618 u59 59),Z3320⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3575,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1196,(R (R Z4048 u90 90) u91 91),Z1196,Z1196⟩,(R u48 Z2019 48),Z2768⟩,⟨⟨Z593,Z3775,Z593,Z593⟩,⟨(R (R u93 Z1478 93) u125 125),Z4154,(R (R u93 Z1478 93) u125 125),(R (R u93 Z1478 93) u125 125)⟩,Z2298,Z2850⟩,⟨⟨(R u1 Z798 1),Z3886,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1640,(R Z2433 u112 112),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z1025 u5 5) u29 29),Z3972,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1860,Z2656,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3382,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1053 u69 69) u81 81),Z3977,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R Z1875 u5 5),(R Z2672 u36 36)⟩,⟨⟨(R u71 Z313 71),Z3599,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1207,(R Z4056 u90 90),Z1207,Z1207⟩,(R u100 Z2049 100),Z2778⟩,⟨⟨(R u93 Z622 93),Z3783,(R u93 Z622 93),(R u93 Z622 93)⟩,⟨Z1496,Z4159,Z1496,Z1496⟩,Z2304,Z2857⟩,⟨⟨Z845,Z3901,Z845,Z845⟩,(R u1 Z1653 1),(R u48 (R u44 Z2442 44) 48),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3443,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1097 70),Z3997,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1915 6),Z2688⟩,⟨⟨(R Z391 u25 25),Z3635,(R Z391 u25 25),(R Z391 u25 25)⟩,⟨Z1339,(R Z4075 u91 91),Z1339,Z1339⟩,Z2124,Z2796⟩,⟨⟨(R u70 Z670 70),Z3816,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1539,(R u48 Z2341 48),Z2889⟩,⟨⟨Z903,Z3921,Z903,Z903⟩,(R u100 Z1721 100),Z2541,Z3246⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3498,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1132,Z4015,Z1132,Z1132⟩,(R u70 Z1950 70),Z2724⟩,⟨⟨Z484,Z3690,Z484,Z484⟩,⟨Z1385,Z4118,Z1385,Z1385⟩,(R (R (R Z2217 u105 105) u108 108) u123 123),Z2814⟩,⟨⟨(R u7 Z706 7),Z3840,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u93 Z1576 93),(R Z2379 u112 112),(R u57 Z2926 57)⟩,⟨⟨Z955,Z3939,Z955,Z955⟩,(R u100 Z1773 100),(R Z2590 u113 113),Z3303⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3546,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1176,Z4035,Z1176,Z1176⟩,(R u71 Z1991 71),Z2756⟩,⟨⟨Z565,Z3735,Z565,Z565⟩,⟨(R (R Z1424 u90 90) u91 91),Z4136,(R (R Z1424 u90 90) u91 91),(R (R Z1424 u90 90) u91 91)⟩,Z2276,Z2837⟩,⟨⟨Z751,Z3875,Z751,Z751⟩,Z1624,Z2419,(R u57 Z3117 57)⟩,⟨⟨Z986,Z3959,Z986,Z986⟩,(R u100 Z1838 100),(R (R Z2641 u113 113) u123 123),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3388,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u6 Z1065 6),Z3981,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1886,(R u100 Z2676 100)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3608,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1214,(R Z4060 u90 90),Z1214,Z1214⟩,(R u57 Z2072 57),Z2782⟩,⟨⟨(R u6 Z641 6),Z3789,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1502 u29 29),Z4163,(R Z1502 u29 29),(R Z1502 u29 29)⟩,(R Z2324 u105 105),Z2863⟩,⟨⟨Z858,Z3905,Z858,Z858⟩,(R u1 Z1659 1),(R u48 Z2450 48),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3463,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1103 70),Z4003,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1923 6),(R u100 Z2692 100)⟩,⟨⟨Z431,Z3644,Z431,Z431⟩,⟨(R Z1347 u59 59),Z4093,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2161,Z2802⟩,⟨⟨(R u70 Z677 70),Z3823,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1544,Z2346,Z2896⟩,⟨⟨Z913,Z3927,Z913,Z913⟩,Z1727,Z2554,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3508,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u71 Z1146 71),Z4021,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1962 7),Z2730⟩,⟨⟨Z496,Z3706,Z496,Z496⟩,⟨Z1389,Z4122,Z1389,Z1389⟩,(R (R Z2222 u105 105) u123 123),Z2819⟩,⟨⟨(R u71 Z720 71),Z3859,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1590,(R u48 Z2384 48),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z964,Z3943,Z964,Z964⟩,(R u100 Z1778 100),Z2595,(R Z3313 u112 112)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3564,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1186,Z4041,Z1186,Z1186⟩,(R u71 Z1999 71),Z2760⟩,⟨⟨(R Z576 u108 108),Z3758,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u93 (R u89 Z1459 89) 93),Z4147,(R u93 (R u89 Z1459 89) 93),(R u93 (R u89 Z1459 89) 93)⟩,Z2281,Z2841⟩,⟨⟨Z760,Z3879,Z760,Z760⟩,Z1633,Z2424,Z3167⟩,⟨⟨Z999,Z3965,Z999,Z999⟩,(R u100 Z1848 100),(R (R Z2646 u113 113) u123 123),Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3412,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u6 Z1074 6),(R Z3985 u91 91),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1895,Z2680⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3614,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1290 u25 25),(R Z4066 u91 91),(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u57 Z2080 57),Z2786⟩,⟨⟨(R u6 Z650 6),Z3795,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u93 Z1510 93),Z4167,(R u93 Z1510 93),(R u93 Z1510 93)⟩,Z2329,Z2878⟩,⟨⟨Z868,(R Z3909 u91 91),Z868,Z868⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2493 57),Z3227⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3477,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1116 7),Z4007,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1935 70),Z2702⟩,⟨⟨Z443,Z3661,Z443,Z443⟩,⟨Z1377,Z4098,Z1377,Z1377⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2806⟩,⟨⟨(R u7 Z691 7),Z3827,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1558 u29 29),Z2362,Z2906⟩,⟨⟨Z924,Z3931,Z924,Z924⟩,Z1736,(R Z2565 u58 58),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3515,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1153 71),Z4026,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1971 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z527,Z3718,Z527,Z527⟩,⟨Z1393,Z4127,Z1393,Z1393⟩,(R u48 (R u44 Z2229 44) 48),Z2824⟩,⟨⟨(R u71 Z727 71),Z3863,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1610 u64 64),(R u48 Z2390 48),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z976,(R Z3947 u90 90),Z976,Z976⟩,Z1786,Z2610,Z3317⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3570,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1191,Z4045,Z1191,Z1191⟩,(R u71 Z2004 71),Z2765⟩,⟨⟨Z580,Z3762,Z580,Z580⟩,⟨(R u93 (R u89 Z1466 89) 93),Z4151,(R u93 (R u89 Z1466 89) 93),(R u93 (R u89 Z1466 89) 93)⟩,Z2287,Z2846⟩,⟨⟨(R Z789 u112 112),Z3883,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1637,(R Z2430 u112 112),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z1003,Z3969,Z1003,Z1003⟩,Z1852,Z2651,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3424,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u70 Z1089 70),Z3993,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1905,Z2684⟩,⟨⟨(R u1 Z373 1),Z3619,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4071 u91 91),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z2117,Z2791⟩,⟨⟨(R u70 Z661 70),Z3806,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1522,(R u48 Z2333 48),(R Z2884 u64 64)⟩,⟨⟨(R (R Z896 u81 81) u90 90),Z3917,(R (R Z896 u81 81) u90 90),(R (R Z896 u81 81) u90 90)⟩,Z1710,(R u57 Z2502 57),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3488,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1124 7),Z4011,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1944 70),Z2719⟩,⟨⟨(R (R Z472 u73 73) u90 90),Z3670,(R (R Z472 u73 73) u90 90),(R (R Z472 u73 73) u90 90)⟩,⟨Z1381,Z4113,Z1381,Z1381⟩,Z2181,Z2810⟩,⟨⟨(R u7 Z700 7),Z3833,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u93 Z1564 93),Z2374,Z2910⟩,⟨⟨(R (R Z950 u81 81) u91 91),Z3935,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,Z1760,Z2583,Z3295⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3524,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1163,Z4030,Z1163,Z1163⟩,(R u7 Z1977 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z554,Z3725,Z554,Z554⟩,⟨Z1420,Z4131,Z1420,Z1420⟩,(R u48 (R u44 Z2236 44) 48),Z2833⟩,⟨⟨Z735,Z3867,Z735,Z735⟩,Z1614,Z2396,(R u57 Z3106 57)⟩,⟨⟨Z981,Z3953,Z981,Z981⟩,(R u100 Z1828 100),(R Z2619 u59 59),Z3321⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3577,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1198,(R Z4050 u90 90),Z1198,Z1198⟩,(R u48 Z2025 48),Z2770⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3776,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,⟨Z1481,Z4155,Z1481,Z1481⟩,Z2299,Z2853⟩,⟨⟨(R u1 Z802 1),Z3895,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u1 Z1644 1),(R u48 (R u44 Z2436 44) 48),Z3198⟩,⟨⟨(R (R Z1028 u5 5) u29 29),Z3973,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,Z1863,Z2658,Z3375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314775 ok2314775)
