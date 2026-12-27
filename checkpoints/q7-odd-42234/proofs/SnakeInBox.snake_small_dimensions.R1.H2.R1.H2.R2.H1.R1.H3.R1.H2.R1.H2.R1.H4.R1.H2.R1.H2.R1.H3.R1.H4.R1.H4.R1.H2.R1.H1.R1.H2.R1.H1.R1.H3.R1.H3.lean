import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2471393 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3162439) (lf 286725) (lf 286725)) (node (lf 11611234467) (lf 17046683738) (lf 11611234467) (lf 11611234467)) (lf 128107668906181) (lf 15973843146)) (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (lf 12685090981) (lf 101553901350691461298487312) (lf 111225898279995991998988336)) (node (node (lf 4093878299) (lf 1106010) (lf 4093878299) (lf 4093878299)) (lf 103366643761306) (lf 68725718605853) (lf 70927023841377)) (node (node (lf 55528357437477) (lf 11275026472) (lf 55528357437477) (lf 55528357437477)) (lf 35738356162593) (lf 129757741613220) (lf 3326221))) (node (node (node (lf 188423) (lf 3424599) (lf 188423) (lf 188423)) (node (lf 11879686315) (lf 136355548954736) (lf 11879686315) (lf 11879686315)) (lf 5436448843) (lf 16980484325)) (node (node (lf 10537345173) (lf 10200743941) (lf 10537345173) (lf 10537345173)) (lf 104465954168998) (lf 14564237461) (lf 1024101)) (node (node (lf 2214846487) (lf 10201735192) (lf 2214846487) (lf 2214846487)) (lf 139100906021037) (lf 53332690034719) (lf 70926620958785)) (node (node (lf 56627600613411) (lf 131953610063926) (lf 56627600613411) (lf 56627600613411)) (lf 141300197728441) (lf 127558852591782) (lf 3473689))) (node (node (node (lf 368657) (lf 3391845) (lf 368657) (lf 368657)) (lf 3154468903) (lf 15906611405) (lf 62129856897071)) (node (node (lf 1253401) (lf 15033171973) (lf 1253401) (lf 1253401)) (lf 12953526455) (lf 66526426882121) (lf 2072701)) (node (node (lf 1318945) (lf 15033573472) (lf 1318945) (lf 1318945)) (lf 35738356211743) (lf 139652943691934) (lf 141304224686273)) (node (node (lf 127005875364007) (lf 12885606464) (lf 127005875364007) (lf 127005875364007)) (lf 11953832472922519257092) (lf 66527500738633) (lf 3309863))) (node (node (node (lf 918828892453732484) (lf 3482023) (lf 918828892453732484) (lf 918828892453732484)) (lf 35737416622121) (lf 13893198023) (lf 16040911023)) (node (node (lf 7969822186296669536392) (lf 1187975) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184553) (lf 136903761928345) (lf 1720445434923434046)) (node (node (lf 123708011454617) (lf 105563317338136) (lf 123708011454617) (lf 123708011454617)) (lf 106115691372703) (lf 8302034753247350751392) (lf 3227907)) (node (node (lf 89464347826477860678582280) (lf 138551887888456) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 98531217821735768159698950) (lf 128108608430249) (lf 3391803)))) (node (node (node (node (lf 10872733828) (lf 3424585) (lf 10872733828) (lf 10872733828)) (node (lf 12550791339) (lf 136354475212896) (lf 12550791339) (lf 12550791339)) (lf 8560262142083443769540) (lf 15973564586)) (node (node (lf 663569) (lf 3441023) (lf 663569) (lf 663569)) (lf 12617973924) (lf 132505178579145) (lf 141303419363561)) (node (node (lf 4093878293) (lf 15301927012) (lf 4093878293) (lf 4093878293)) (lf 35738222026781) (lf 15101305037) (lf 70927023808577)) (node (node (lf 125905424130211) (lf 131952670539816) (lf 125905424130211) (lf 125905424130211)) (lf 96718788228421268288241696) (lf 61029808136231) (lf 3260687))) (node (node (node (lf 1237127) (lf 3391835) (lf 1237127) (lf 1237127)) (node (lf 11879686309) (lf 139654620758136) (lf 11879686309) (lf 11879686309)) (lf 5436448837) (lf 16980484269)) (node (node (lf 30238247673875) (lf 12214255621) (lf 30238247673875) (lf 30238247673875)) (lf 104465886920854) (lf 52232775720983) (lf 8121032793)) (node (node (lf 6375858207) (lf 12215001142) (lf 6375858207) (lf 6375858207)) (lf 16980123837) (lf 69825498701903) (lf 141304359002337)) (node (node (lf 56628003266595) (lf 105565599039546) (lf 56628003266595) (lf 56628003266595)) (lf 9445602264933595545776) (lf 66527500755045) (lf 3244315))) (node (node (node (lf 630813) (lf 3424615) (lf 630813) (lf 630813)) (lf 11879702699) (lf 5436465223) (lf 69826438291503)) (node (node (lf 48930482233353) (lf 15435874309) (lf 48930482233353) (lf 48930482233353)) (lf 106115288719529) (lf 53332287234073) (lf 14020102025498287898684)) (node (node (lf 35736342732825) (lf 15436226662) (lf 35736342732825) (lf 35736342732825)) (lf 34638576148511) (lf 106390194929471084095537184) (lf 141303956119745)) (node (node (lf 8486322024707362447494) (lf 126456722931776) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 15369576645) (lf 66528037642281) (lf 3506473))) (node (node (node (lf 647199) (lf 3375481) (lf 647199) (lf 647199)) (lf 62125695672361) (lf 16040714439) (lf 140203773452463)) (node (node (lf 50029859676187) (lf 11275395112) (lf 50029859676187) (lf 50029859676187)) (lf 1531963) (lf 51133398212635) (lf 1720444884026638398)) (node (node (lf 8265006124671624741008) (lf 123155503644696) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 105015911309487) (lf 9445746396616225063072) (lf 3449251)) (node (node (lf 128104984289445) (lf 15301640278) (lf 128104984289445) (lf 128104984289445)) (lf 1646665) (lf 136904835899593) (lf 3350935)))) (node (node (node (node (lf 303109) (lf 3162443) (lf 303109) (lf 303109)) (node (lf 3288703019) (lf 131956697071716) (lf 3288703019) (lf 3288703019)) (lf 8560262142083443769480) (lf 62129722662957)) (node (node (lf 1712273) (lf 57349) (lf 1712273) (lf 1712273)) (lf 103366442385556) (lf 8855378520966094717072) (lf 9445818464107210014928)) (node (node (lf 10805813397) (lf 16107233392) (lf 10805813397) (lf 10805813397)) (lf 11658900734477227884572) (lf 139103322218653) (lf 70926889590897)) (node (node (lf 11611218085) (lf 102266795671606) (lf 11611218085) (lf 11611218085)) (lf 106115691421881) (lf 13208364209916567142438) (lf 3424531))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 40134926082057) (lf 40134926082057)) (lf 15906218149) (lf 14027432139) (lf 139104396091597)) (node (node (lf 47832447000599) (lf 12885426181) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023607) (lf 1540282755513507862) (lf 141303956185273)) (node (node (lf 12819112095) (lf 12886089792) (lf 12819112095) (lf 12819112095)) (lf 16980091037) (lf 52232909938719) (lf 141304358969537)) (node (node (lf 100616656707747) (lf 123157785346106) (lf 100616656707747) (lf 100616656707747)) (lf 9445602263833815416992) (lf 62129454243913) (lf 3522847))) (node (node (node (lf 1417361) (lf 3244397) (lf 1417361) (lf 1417361)) (lf 11745452199) (lf 7449731147) (lf 16175194287)) (node (node (lf 84628054252200188107210760) (lf 16643981317) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614297241) (lf 16711950553) (lf 140754468831452)) (node (node (lf 87045020344130017658339344) (lf 16644186232) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823216672815) (lf 123710025212121) (lf 9482770506747171569856)) (node (node (lf 26940786663433) (lf 139650862661696) (lf 26940786663433) (lf 26940786663433)) (lf 47833655337027) (lf 136904835916005) (lf 3309867))) (node (node (node (lf 1695889) (lf 3473785) (lf 1695889) (lf 1695889)) (lf 132504104607919) (lf 62127843434569) (lf 62129856946225)) (node (node (lf 50031738707987) (lf 12483354682) (lf 50031738707987) (lf 50031738707987)) (lf 11584834534455803985946) (lf 12765570287955624935450) (lf 140754603065566)) (node (node (lf 2885984291) (lf 136349643374616) (lf 2885984291) (lf 2885984291)) (lf 140200551866527) (lf 13134568226422339960868) (lf 3383707)) (node (node (lf 8560081976655523119240) (lf 16912449622) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 99135754527523827993837576) (lf 136905372803241) (lf 3473729)))) (node (node (node (node (lf 1351813) (lf 3211601) (lf 1351813) (lf 1351813)) (node (lf 4094042157) (lf 131956831289446) (lf 4094042157) (lf 4094042157)) (lf 1486237360290627659) (lf 16175177957)) (node (node (lf 1220629) (lf 139269) (lf 1220629) (lf 1220629)) (lf 1396146674501730326) (lf 1777813) (lf 9445818464106941382832)) (node (node (lf 14832345237) (lf 16912539772) (lf 14832345237) (lf 14832345237)) (lf 139101174472891) (lf 1826911) (lf 70926889525313)) (node (node (lf 8412490009117514285188) (lf 12214550582) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691323553) (lf 128108608413863) (lf 3211543))) (node (node (node (lf 6198790635083801870468) (lf 3490145) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719403) (lf 14027432133) (lf 9298240007367613317292)) (node (node (lf 84022336846697872777953286) (lf 704517) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737953443865) (lf 1777753) (lf 140754200363192)) (node (node (lf 14966579355) (lf 1187926) (lf 14966579355) (lf 14966579355)) (lf 35738356244527) (lf 69825364418591) (lf 141304224751857)) (node (node (lf 127005875314855) (lf 136351925076026) (lf 127005875314855) (lf 127005875314855)) (lf 1450199766641705027) (lf 57731273269289) (lf 3195173))) (node (node (node (lf 1679493) (lf 3375473) (lf 1679493) (lf 1679493)) (lf 16040452263) (lf 14027448523) (lf 140203907735759)) (node (node (lf 101715094446217) (lf 17046683653) (lf 101715094446217) (lf 101715094446217)) (lf 12416524441) (lf 16711884953) (lf 1153060608667254972)) (node (node (lf 123708011454623) (lf 17046839422) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405487) (lf 141302345474257) (lf 3162371)) (node (node (lf 89462576903014139050622984) (lf 125357748158536) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687883331) (lf 132506789404873) (lf 3424567))) (node (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (lf 132504104607913) (lf 62128917192781) (lf 62129454063665)) (node (node (lf 12483526811) (lf 13422878792) (lf 12483526811) (lf 12483526811)) (lf 105015911211163) (lf 53332555817037) (lf 140203706269886)) (node (node (lf 11476983971) (lf 102265856147496) (lf 11476983971) (lf 11476983971)) (lf 9371810785588751483038) (lf 130307497435301) (lf 3195149)) (node (node (lf 1400875) (lf 15435874394) (lf 1400875) (lf 1400875)) (lf 110514274869385) (lf 8855486620552901755048) (lf 3391811))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342663) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12550774955) (lf 125359358771296) (lf 12550774955) (lf 12550774955)) (lf 119310502109321) (lf 15973843114)) (node (node (lf 139273) (lf 3359103) (lf 139273) (lf 139273)) (lf 12685090965) (lf 114912858317001) (lf 111225898279995991730552880)) (node (node (lf 6241361947) (lf 15033171975) (lf 6241361947) (lf 6241361947)) (lf 104466155389082) (lf 68725987057741) (lf 70927023841345)) (node (node (lf 10773348923200854310916) (lf 123156577386536) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 35738222010417) (lf 1062977070777794724) (lf 3162383))) (node (node (node (lf 319495) (lf 3473751) (lf 319495) (lf 319495)) (node (lf 11611234469) (lf 138554572243056) (lf 11611234469) (lf 11611234469)) (lf 5167996997) (lf 15906676941)) (node (node (lf 1253525) (lf 10201636888) (lf 1253525) (lf 1253525)) (lf 104465954168982) (lf 14832672917) (lf 2039929)) (node (node (lf 4228128799) (lf 11274616849) (lf 4228128799) (lf 4228128799)) (lf 139100906021021) (lf 53332690001999) (lf 70926084087873)) (node (node (lf 30239724216359) (lf 136351656640566) (lf 30239724216359) (lf 30239724216359)) (lf 141300197728433) (lf 130857387475110) (lf 3490073))) (node (node (node (lf 630801) (lf 3424613) (lf 630801) (lf 630801)) (lf 4228243495) (lf 8707854109071898132676) (lf 69826572574799)) (node (node (lf 31338296188951) (lf 15033475168) (lf 31338296188951) (lf 31338296188951)) (lf 12416639145) (lf 48934106505241) (lf 8389500989)) (node (node (lf 35736342749209) (lf 15301640209) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956087) (lf 1843297) (lf 141304224555201)) (node (node (lf 6715398561535624495238) (lf 12885639232) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11953940561512599404548) (lf 66527500738601) (lf 3375401))) (node (node (node (lf 253969) (lf 3506545) (lf 253969) (lf 253969)) (lf 62125695688745) (lf 14966972619) (lf 17114718415)) (node (node (lf 7969822190145161576584) (lf 10200743943) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184537) (lf 1117015867454455960) (lf 1720445434923302974)) (node (node (lf 7084274890716363292816) (lf 109961363914776) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117047) (lf 9445746397716005191840) (lf 3285391)) (node (node (lf 89464347826477860678565896) (lf 139651399532616) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 127007486189767) (lf 136905372803301) (lf 3440955)))) (node (node (node (node (lf 1089541) (lf 3457353) (lf 1089541) (lf 1089541)) (node (lf 12550758563) (lf 138553498501216) (lf 12550758563) (lf 12550758563)) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 1187977) (lf 3473791) (lf 1187977) (lf 1187977)) (lf 12617973908) (lf 132506252353741) (lf 132507191877809)) (node (node (lf 10537361557) (lf 15435874311) (lf 10537361557) (lf 10537361557)) (lf 68723839311931) (lf 16980386013) (lf 70927023743073)) (node (node (lf 11611185315) (lf 136350717116456) (lf 11611185315) (lf 11611185315)) (lf 96718788228421268288176160) (lf 1612349146718330950) (lf 3293455))) (node (node (node (lf 1368199) (lf 3440987) (lf 1368199) (lf 1368199)) (node (lf 12685025453) (lf 139654889193596) (lf 12685025453) (lf 12685025453)) (lf 6241787981) (lf 139104396091621)) (node (node (lf 47830433718291) (lf 12214902838) (lf 47830433718291) (lf 47830433718291)) (lf 1515577) (lf 52232641372183) (lf 8120901689)) (node (node (lf 86441664369572614550798358) (lf 12482723857) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472877) (lf 69825498701855) (lf 141304359002305)) (node (node (lf 56628540137507) (lf 109963645616186) (lf 56628540137507) (lf 56628540137507)) (lf 9445602264933595545760) (lf 57731273498697) (lf 3277083))) (node (node (node (lf 630829) (lf 3457383) (lf 630829) (lf 630829)) (lf 11879702695) (lf 6376005711) (lf 13503584176538181550126)) (node (node (lf 84626873552489231146975240) (lf 15436128358) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 106115288719513) (lf 66526963769369) (lf 141304224653501)) (node (node (lf 53328528777241) (lf 16107044881) (lf 53328528777241) (lf 53328528777241)) (lf 69823216705591) (lf 106390194929471084095471648) (lf 141303419248833)) (node (node (lf 8486322024707295297670) (lf 131954281152576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15369609413) (lf 62129453998121) (lf 3522857))) (node (node (node (lf 9961593105864873607174) (lf 3408249) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446957) (lf 16040845519) (lf 9372026984762097385646)) (node (node (lf 50031738724379) (lf 12214255623) (lf 50031738724379) (lf 50031738724379)) (lf 34638710399003) (lf 52232909840411) (lf 141304358887615)) (node (node (lf 8265006124671490523280) (lf 125354526933016) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 105015911309471) (lf 1876069) (lf 3482023)) (node (node (lf 128105521225897) (lf 15435874390) (lf 128105521225897) (lf 128105521225897)) (lf 48933703852103) (lf 136904835899561) (lf 3375425)))) (node (node (node (node (lf 565253) (lf 3195211) (lf 565253) (lf 565253)) (node (lf 3020251173) (lf 136354743648356) (lf 3020251173) (lf 3020251173)) (lf 8560262142083443753096) (lf 68727060930637)) (node (node (lf 1543675923) (lf 1105925) (lf 1543675923) (lf 1543675923)) (lf 1499191) (lf 8855446076609906966672) (lf 9445818464107210014896)) (node (node (lf 12684894365) (lf 16643981319) (lf 12684894365) (lf 12684894365)) (lf 12953559227) (lf 16980353229) (lf 70926889590881)) (node (node (lf 125905692598437) (lf 105565330604086) (lf 125905692598437) (lf 125905692598437)) (lf 141300197744829) (lf 1612349146650951718) (lf 3178773))) (node (node (node (lf 79790579942186610048679940) (lf 3408225) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906349229) (lf 13758980293) (lf 139104396091565)) (node (node (lf 47830836371475) (lf 12885991488) (lf 47830836371475) (lf 47830836371475)) (lf 31339772715033) (lf 1540279456911376406) (lf 141303956054201)) (node (node (lf 14966595743) (lf 13422362641) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401632412) (lf 69825364451407) (lf 141304358904033)) (node (node (lf 127004935774371) (lf 125356808634426) (lf 127004935774371) (lf 127004935774371)) (lf 4765294659) (lf 62129454243881) (lf 3178785))) (node (node (node (lf 1679505) (lf 3342701) (lf 1679505) (lf 1679505)) (lf 12819226795) (lf 6375989319) (lf 140203907735783)) (node (node (lf 84628054252200188107194376) (lf 16644087928) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12953526441) (lf 15101272217) (lf 140754468831420)) (node (node (lf 87046200935750735069642768) (lf 16912449553) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823216672799) (lf 141302345490653) (lf 9482770506746634698944)) (node (node (lf 57727649128487) (lf 13422477384) (lf 57727649128487) (lf 57727649128487)) (lf 47834058006599) (lf 128108608659657) (lf 3178801))) (node (node (node (lf 1302663) (lf 3506553) (lf 1302663) (lf 1302663)) (lf 106114751766697) (lf 62128917192783) (lf 62129856913489)) (node (node (lf 10404224882845128286226) (lf 12885426183) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1414163272302936090) (lf 1558296054712582170) (lf 140754603065534)) (node (node (lf 2886000675) (lf 138548666662936) (lf 2886000675) (lf 2886000675)) (lf 140200551833775) (lf 130307766132933) (lf 3178761)) (node (node (lf 8560118005452542083208) (lf 17046683734) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 99135754527527676485877768) (lf 136904835670185) (lf 3506497)))) (node (node (node (node (lf 1613957) (lf 3342673) (lf 1613957) (lf 1613957)) (node (lf 7315267629) (lf 136354877866086) (lf 7315267629) (lf 7315267629)) (lf 1486237360290619458) (lf 16980517101)) (node (node (lf 1243008891726479364) (lf 1187845) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 11437260579666835849238) (lf 1810629) (lf 9445818463007429755056)) (node (node (lf 14832607389) (lf 17046683655) (lf 14832607389) (lf 14832607389)) (lf 12685107373) (lf 53332690034775) (lf 70926889394241)) (node (node (lf 1368103) (lf 123157516910646) (lf 1368103) (lf 1368103)) (lf 141300197744817) (lf 130857454854342) (lf 3375385))) (node (node (node (lf 7379382255801213173892) (lf 3514795) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288719399) (lf 14832771277) (lf 1957999)) (node (node (lf 100615985504407) (lf 1089622) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023593) (lf 53332287348809) (lf 140754200232120)) (node (node (lf 12819095703) (lf 737297) (lf 12819095703) (lf 12819095703)) (lf 35738356244511) (lf 140202833862863) (lf 141304224751841)) (node (node (lf 100617059360931) (lf 138550948364346) (lf 100617059360931) (lf 100617059360931)) (lf 1613893) (lf 66528037642341) (lf 3227941))) (node (node (node (lf 1417373) (lf 3408241) (lf 1417373) (lf 1417373)) (lf 16040583343) (lf 14027448519) (lf 140203907735727)) (node (node (lf 6789122479188201341064) (lf 17046741118) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16711622825) (lf 136904298930377) (lf 2089087)) (node (node (lf 106113677893785) (lf 92369177608216) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405471) (lf 123709890896033) (lf 3187075)) (node (node (lf 89464347826477860678582308) (lf 126457259802696) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56630687948871) (lf 132506789404841) (lf 3473719))) (node (node (node (lf 1695903) (lf 3391869) (lf 1695903) (lf 1695903)) (lf 7084346957107568115856) (lf 62128917192777) (lf 111225898279995991999184976)) (node (node (lf 12483543195) (lf 704519) (lf 12483543195) (lf 12483543195)) (lf 104466222637226) (lf 68725987057755) (lf 2105473)) (node (node (lf 93469629776035) (lf 105564391079976) (lf 93469629776035) (lf 93469629776035)) (lf 9371810785588483047582) (lf 129757943210180) (lf 3244301)) (node (node (lf 32438613270563) (lf 16107044954) (lf 32438613270563) (lf 32438613270563)) (lf 119311039013063) (lf 9150666052579047833768) (lf 3178821))))) (node (node (node (node (node (lf 1335429) (lf 3375433) (lf 1335429) (lf 1335429)) (node (lf 102816082649251) (lf 126458870415456) (lf 102816082649251) (lf 102816082649251)) (lf 128106595131529) (lf 130857723052202)) (node (node (lf 270353) (lf 3383707) (lf 270353) (lf 270353)) (lf 12416491669) (lf 132506252353743) (lf 111225898279994892218925104)) (node (node (lf 4093911069) (lf 15033491552) (lf 4093911069) (lf 4093911069)) (lf 1548349) (lf 68725987057693) (lf 70927023808625)) (node (node (lf 95119098552483) (lf 125355600674856) (lf 95119098552483) (lf 95119098552483)) (lf 96716463925156082222497824) (lf 1892455) (lf 3211535))) (node (node (node (lf 581639) (lf 3490135) (lf 581639) (lf 581639)) (node (lf 12684992683) (lf 139654083887216) (lf 12684992683) (lf 12684992683)) (lf 6241755211) (lf 15906676909)) (node (node (lf 1286293) (lf 11274616837) (lf 1286293) (lf 1286293)) (lf 101167352037526) (lf 120960776175764) (lf 8658034777)) (node (node (lf 2080595991) (lf 11275477032) (lf 2080595991) (lf 2080595991)) (lf 12953559213) (lf 69825498701911) (lf 141304359002361)) (node (node (lf 56628003282983) (lf 138550679928886) (lf 56628003282983) (lf 56628003282983)) (lf 141300197728417) (lf 1908841) (lf 3522841))) (node (node (node (lf 630789) (lf 3539301) (lf 630789) (lf 630789)) (lf 7449468967) (lf 1695823) (lf 69826572574767)) (node (node (lf 48930482233367) (lf 15301640197) (lf 48930482233367) (lf 48930482233367)) (lf 12416639129) (lf 66526426882073) (lf 8389369917)) (node (node (lf 53328528793625) (lf 15302008932) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956079) (lf 53332555800657) (lf 141303956250849)) (node (node (lf 8486285992611741450374) (lf 123158187999296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13758963909) (lf 57731139051561) (lf 3424553))) (node (node (node (lf 385041) (lf 3539313) (lf 385041) (lf 385041)) (lf 62126769446959) (lf 16040714443) (lf 17114718383)) (node (node (lf 7969822190145161560200) (lf 10201653272) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614182553) (lf 52233044189259) (lf 14093889002892771967038)) (node (node (lf 8264866511433774596240) (lf 10201251864) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117039) (lf 9445746397716005126304) (lf 3326211)) (node (node (lf 92919941079177) (lf 737366) (lf 92919941079177) (lf 92919941079177)) (lf 113263121064070) (lf 132506789388489) (lf 3277117)))) (node (node (node (node (lf 73733) (lf 3490121) (lf 73733) (lf 73733)) (node (lf 837765199746654370) (lf 139653010145376) (lf 837765199746654370) (lf 837765199746654370)) (lf 8560226109437932765320) (lf 68727060930661)) (node (node (lf 1319057) (lf 3506559) (lf 1319057) (lf 1319057)) (lf 12349374612) (lf 132506252353737) (lf 141303419347177)) (node (node (lf 12684861595) (lf 15436144742) (lf 12684861595) (lf 12684861595)) (lf 68723839311917) (lf 15101304989) (lf 70927023743041)) (node (node (lf 125905692565667) (lf 138549740404776) (lf 125905692565667) (lf 125905692565667)) (lf 96718788228421268019740704) (lf 1612349146718330918) (lf 3326223))) (node (node (node (lf 1630343) (lf 3277149) (lf 1630343) (lf 1630343)) (lf 15906250925) (lf 7315529805) (lf 132507057823949)) (node (node (lf 30238650343447) (lf 12482723845) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558569) (lf 1540282755513507910) (lf 13872528070709319761976)) (node (node (lf 10805829787) (lf 12483436602) (lf 10805829787) (lf 10805829787)) (lf 139101174472861) (lf 52232909938767) (lf 141304358969585)) (node (node (lf 56628540203047) (lf 12482953274) (lf 56628540203047) (lf 56628540203047)) (lf 9445602264933595480224) (lf 57731273498665) (lf 3440927))) (node (node (node (lf 9887797121271134814212) (lf 3506535) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819243183) (lf 7449747535) (lf 16175194343)) (node (node (lf 84628054252200188107210772) (lf 16107044869) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136902151184567) (lf 66526426767385) (lf 141304224522429)) (node (node (lf 53330676293661) (lf 16107315312) (lf 53330676293661) (lf 53330676293661)) (lf 69823216705583) (lf 106390194929471083827036192) (lf 9482770506747171700960)) (node (node (lf 1384489) (lf 136352327729216) (lf 1384489) (lf 1384489)) (lf 1026932878649892996) (lf 66527500509225) (lf 3195179))) (node (node (node (lf 1302673) (lf 3424633) (lf 1302673) (lf 1302673)) (lf 62126769446953) (lf 1712209) (lf 1974385)) (node (node (lf 50029859659795) (lf 12214919222) (lf 50029859659795) (lf 50029859659795)) (lf 1414164371881812010) (lf 1558297154291458122) (lf 141304358756543)) (node (node (lf 1335331) (lf 126454038577176) (lf 1335331) (lf 1335331)) (lf 140200551866551) (lf 7315693605) (lf 3514795)) (node (node (lf 6789194545579406164104) (lf 16107044950) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 99135754527527676485877828) (lf 128108474212521) (lf 3408193)))) (node (node (node (node (lf 1122437) (lf 3342667) (lf 1122437) (lf 1122437)) (node (lf 4094009387) (lf 138553766936676) (lf 4094009387) (lf 4094009387)) (lf 1663051) (lf 68727060930605)) (node (node (lf 1812127763) (lf 1089543) (lf 1812127763) (lf 1812127763)) (lf 1396149973103861798) (lf 1810649) (lf 8892402629997261095088)) (node (node (lf 14832378013) (lf 16644104312) (lf 14832378013) (lf 14832378013)) (lf 106115557187757) (lf 16980353181) (lf 70926889590849)) (node (node (lf 15369314469) (lf 109963377180726) (lf 15369314469) (lf 15369314469)) (lf 106115691389105) (lf 131407277777095) (lf 3195157))) (node (node (node (lf 79791760605864921497911300) (lf 3440993) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707709976289488486564) (lf 14832738507) (lf 139104127590605)) (node (node (lf 47832446984211) (lf 13422362629) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136297) (lf 12617996333166656798742) (lf 136904835801273)) (node (node (lf 10671579287) (lf 13422960712) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 69825364451359) (lf 141304358904001)) (node (node (lf 100617059377319) (lf 126456320278586) (lf 100617059377319) (lf 100617059377319)) (lf 5033730115) (lf 66527500755017) (lf 3211553))) (node (node (node (lf 1286277) (lf 3285391) (lf 1286277) (lf 1286277)) (lf 16040452267) (lf 7449731143) (lf 132507192058063)) (node (node (lf 119307280507029) (lf 16912449541) (lf 119307280507029) (lf 119307280507029)) (lf 12953526425) (lf 16711885001) (lf 140754468700348)) (node (node (lf 87046201075363972919820304) (lf 16912621692) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 96111964126363120197550110) (lf 123710025179297) (lf 9482770504547611443392)) (node (node (lf 31338833174537) (lf 13422510152) (lf 31338833174537) (lf 31338833174537)) (lf 56630151028807) (lf 128108608659625) (lf 3359031))) (node (node (node (lf 1433735) (lf 3539321) (lf 1433735) (lf 1433735)) (lf 132503030833321) (lf 53331750395977) (lf 62129856716849)) (node (node (lf 10404368998033204142098) (lf 12886007872) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1414164371814563866) (lf 1558297154224209946) (lf 140754602934462)) (node (node (lf 11208532131) (lf 139648178307096) (lf 11208532131) (lf 11208532131)) (lf 140200551833759) (lf 130307766132901) (lf 3227913)) (node (node (lf 8560118009301034123400) (lf 15033172058) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 99135754527527676485861384) (lf 9150666052579048063176) (lf 3522881)))) (node (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 4094009381) (lf 138553901154406) (lf 4094009381) (lf 4094009381)) (lf 13826097355) (lf 16175177933)) (node (node (lf 1243008891927830532) (lf 1089553) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 1396149973036613654) (lf 1810581) (lf 1024121)) (node (node (lf 8117414157133615939732) (lf 17046757502) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12685107357) (lf 53332690034767) (lf 70926621089889)) (node (node (lf 25841275035683) (lf 125356540198966) (lf 25841275035683) (lf 25841275035683)) (lf 141300197744801) (lf 130857454854310) (lf 3408153))) (node (node (node (lf 7379454313395251101828) (lf 3539297) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228259887) (lf 15906513101) (lf 69826572574823)) (node (node (lf 86871620378758) (lf 737285) (lf 86871620378758) (lf 86871620378758)) (lf 66524816023577) (lf 66526963769431) (lf 136904768684216)) (node (node (lf 14966579351) (lf 1187930) (lf 14966579351) (lf 14966579351)) (lf 69823350956091) (lf 140202833862815) (lf 141304224751809)) (node (node (lf 127005338427555) (lf 139650460008506) (lf 127005338427555) (lf 127005338427555)) (lf 55530236715075) (lf 62129454227529) (lf 3309861))) (node (node (node (lf 1679517) (lf 3441009) (lf 1679517) (lf 1679517)) (lf 1450033) (lf 14966989007) (lf 17114718439)) (node (node (lf 7969714099905612644488) (lf 1187847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16711622809) (lf 123709622395033) (lf 69826438225983)) (node (node (lf 123705863938201) (lf 100065759117336) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117051) (lf 141302345474209) (lf 3195139)) (node (node (lf 89464347790445215167578120) (lf 131954818023496) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 98530627489893313900199942) (lf 136904835915977) (lf 3506487))) (node (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (lf 8855234388183685070992) (lf 101553310987325458780586000) (lf 111225898279995991999184944)) (node (node (lf 1286173) (lf 1106006) (lf 1286173) (lf 1286173)) (lf 104466222637210) (lf 53332555816989) (lf 70927023841401)) (node (node (lf 1351717) (lf 109962437656616) (lf 1351717) (lf 1351717)) (lf 1581121) (lf 129757943210148) (lf 3260685)) (node (node (lf 1342097980676988962) (lf 16643981402) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 128107668906183) (lf 9150666052578913616040) (lf 3195205))))) (node (node (node (node (node (lf 1335431) (lf 3408201) (lf 1335431) (lf 1335431)) (node (lf 11745452195) (lf 131956428636256) (lf 11745452195) (lf 11745452195)) (lf 128107668971721) (lf 15839346858)) (node (node (lf 401425) (lf 3408255) (lf 401425) (lf 401425)) (lf 12684927125) (lf 123709085556937) (lf 141303419363565)) (node (node (lf 6241394717) (lf 15301640199) (lf 6241394717) (lf 6241394717)) (lf 35738222026797) (lf 12839492372788972978204) (lf 70927023808609)) (node (node (lf 11342749859) (lf 126455112319016) (lf 11342749859) (lf 11342749859)) (lf 96718788228421268288241712) (lf 61029942616135) (lf 3244303))) (node (node (node (lf 1122439) (lf 3539287) (lf 1122439) (lf 1122439)) (node (lf 15906218155) (lf 138555109113976) (lf 15906218155) (lf 15906218155)) (lf 7315497035) (lf 16980484301)) (node (node (lf 1237015) (lf 11275378728) (lf 1237015) (lf 1237015)) (lf 855785096552431766) (lf 52232775721031) (lf 8658034745)) (node (node (lf 4228112407) (lf 12214255633) (lf 4228112407) (lf 4228112407)) (lf 12953559197) (lf 53332690001951) (lf 141304359002353)) (node (node (lf 56628540153895) (lf 139650191573046) (lf 56628540153895) (lf 56628540153895)) (lf 7121298999747529801888) (lf 62129454243941) (lf 3195163))) (node (node (node (lf 368669) (lf 3359079) (lf 368669) (lf 368669)) (lf 7449600047) (lf 5436465227) (lf 69826438291535)) (node (node (lf 48932092846103) (lf 15301910628) (lf 48932092846103) (lf 48932092846103)) (lf 16711622839) (lf 66526963769417) (lf 68726792364093)) (node (node (lf 53330676293663) (lf 15435874321) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956063) (lf 106390194929471084095537232) (lf 141303956250817)) (node (node (lf 8486322021408760414342) (lf 125357211287616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 125907840344261) (lf 66528037642313) (lf 3457321))) (node (node (node (lf 647185) (lf 3252619) (lf 647185) (lf 647185)) (lf 35737416605737) (lf 14966972615) (lf 140203773452495)) (node (node (lf 1269787) (lf 11274616839) (lf 1269787) (lf 1269787)) (lf 9150449853405433495704) (lf 52233044189211) (lf 14093889002892771967038)) (node (node (lf 8265006124671624773776) (lf 10201284632) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200686117023) (lf 9445746397715736690848) (lf 3350935)) (node (node (lf 128104447402149) (lf 15033172054) (lf 128104447402149) (lf 128104447402149)) (lf 126457663250566) (lf 132506789388457) (lf 3277119)))) (node (node (node (node (lf 172037) (lf 3539273) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 126459138850916) (lf 1417261) (lf 1417261)) (lf 8560262138234951729288) (lf 62129722662989)) (node (node (lf 1450129) (lf 3539327) (lf 1450129) (lf 1450129)) (lf 12617810068) (lf 8265082710607389065360) (lf 132507057856721)) (node (node (lf 14832345243) (lf 16107044871) (lf 14832345243) (lf 14832345243)) (lf 68723839311901) (lf 139103322218701) (lf 70927023611969)) (node (node (lf 15369281699) (lf 139649252048936) (lf 15369281699) (lf 15369281699)) (lf 96718788228420168508112928) (lf 1612345848116068390) (lf 3391763))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 6241755205) (lf 132507057823917)) (node (node (lf 47830836387863) (lf 12483338298) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558553) (lf 12617996333166656798742) (lf 141303956185305)) (node (node (lf 10805829783) (lf 12885426193) (lf 10805829783) (lf 10805829783)) (lf 16980091053) (lf 69825364451415) (lf 141304358969569)) (node (node (lf 88859811120685952352403462) (lf 12482986042) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9445602264933327044768) (lf 66528037642343) (lf 3490079))) (node (node (node (lf 1286289) (lf 3539303) (lf 1286289) (lf 1286289)) (lf 16040468655) (lf 5302214727) (lf 17114734831)) (node (node (lf 84628054252196339615170568) (lf 16107217008) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614297257) (lf 15101272265) (lf 139104127525053)) (node (node (lf 53330676293657) (lf 16643981329) (lf 53330676293657) (lf 53330676293657)) (lf 69823216705567) (lf 106390194929469984315408416) (lf 9482770506747171700928)) (node (node (lf 22542605918217) (lf 138551351017536) (lf 22542605918217) (lf 22542605918217)) (lf 1630279) (lf 132506789404901) (lf 3260715))) (node (node (node (lf 1433745) (lf 3449251) (lf 1433745) (lf 1433745)) (lf 91882494649641645491191824) (lf 53331750412361) (lf 70926084202605)) (node (node (lf 50031738740763) (lf 12482723847) (lf 50031738740763) (lf 50031738740763)) (lf 1414164371881811994) (lf 1558297154291458074) (lf 140203773386943)) (node (node (lf 2617548835) (lf 131951596797976) (lf 2617548835) (lf 2617548835)) (lf 140200551866543) (lf 59930162274341) (lf 3547567)) (node (node (lf 8560118009301034123428) (lf 16643981398) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 99135164195684672269221896) (lf 136905372803273) (lf 3440961)))) (node (node (node (node (lf 1220741) (lf 3178833) (lf 1220741) (lf 1220741)) (node (lf 3288703013) (lf 139653278580836) (lf 3288703013) (lf 3288703013)) (lf 1486230763086635074) (lf 13429788191944442740780)) (node (node (lf 1234000593027235859) (lf 1106053) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1396149973103861782) (lf 1777861) (lf 9445818464107209818288)) (node (node (lf 12684861589) (lf 16912449543) (lf 12684861589) (lf 12684861589)) (lf 106115557187741) (lf 1135030266232406172) (lf 70926889525345)) (node (node (lf 15369347237) (lf 12214517814) (lf 15369347237) (lf 15369347237)) (lf 141300197744825) (lf 131407277777063) (lf 3227925))) (node (node (node (lf 110512261243017) (lf 3473761) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 15906480331) (lf 139104127590573)) (node (node (lf 47832447049751) (lf 13422862408) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136281) (lf 1540282755446259734) (lf 140754200363224)) (node (node (lf 12819095707) (lf 704529) (lf 12819095707) (lf 12819095707)) (lf 35738356244535) (lf 69825364418639) (lf 141304358772929)) (node (node (lf 127005338443943) (lf 131953878499386) (lf 127005338443943) (lf 127005338443943)) (lf 5033746499) (lf 66527500754985) (lf 3277089))) (node (node (node (lf 1417349) (lf 3342703) (lf 1417349) (lf 1417349)) (lf 12819226791) (lf 7449862223) (lf 132507192058031)) (node (node (lf 101715631349909) (lf 16912523388) (lf 101715631349909) (lf 101715631349909)) (lf 16711688377) (lf 14564270233) (lf 139104060407996)) (node (node (lf 123705863954589) (lf 17046683665) (lf 123705863954589) (lf 123705863954589)) (lf 106115691405495) (lf 123710025113761) (lf 9482761497348356702400)) (node (node (lf 57727112241161) (lf 123158724870216) (lf 57727112241161) (lf 57727112241161)) (lf 56630687899719) (lf 136905372803303) (lf 3408183))) (node (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (lf 132504104607917) (lf 62127843418185) (lf 62129722499121)) (node (node (lf 10604478619) (lf 13422362631) (lf 10604478619) (lf 10604478619)) (lf 105016045559979) (lf 1810525) (lf 1153061708313116862)) (node (node (lf 11476967587) (lf 100066832859176) (lf 11476967587) (lf 11476967587)) (lf 7084410014100092207262) (lf 128108474179749) (lf 3178765)) (node (node (lf 8560118009301034107016) (lf 15301640282) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 128106595147973) (lf 9150666052579048063144) (lf 3547567)))) (node (node (node (node (lf 73735) (lf 3408215) (lf 73735) (lf 73735)) (node (lf 7315365933) (lf 139653412798566) (lf 7315365933) (lf 7315365933)) (lf 1679437) (lf 16175177901)) (node (node (lf 10537345173) (lf 1187973) (lf 10537345173) (lf 10537345173)) (lf 101717107859607) (lf 1613973) (lf 991333)) (node (node (lf 2214846491) (lf 10200743953) (lf 2214846491) (lf 2214846491)) (lf 16980091067) (lf 69825498701915) (lf 70926621089857)) (node (node (lf 30239321546787) (lf 126456051843126) (lf 30239321546787) (lf 30239321546787)) (lf 106115557171361) (lf 1071984270166769830) (lf 3424537))) (node (node (node (lf 237585) (lf 3375461) (lf 237585) (lf 237585)) (lf 7449485359) (lf 15906480325) (lf 62129856897103)) (node (node (lf 100066162565254) (lf 1089626) (lf 100066162565254) (lf 100066162565254)) (lf 66524279021593) (lf 53332287348761) (lf 1153058409375531192)) (node (node (lf 14966841503) (lf 15033171985) (lf 14966841503) (lf 14966841503)) (lf 35738356211759) (lf 123160269275294) (lf 141304224686305)) (node (node (lf 127005875298467) (lf 109964048269376) (lf 127005875298467) (lf 127005875298467)) (lf 55530505183301) (lf 62129454227497) (lf 3227943))) (node (node (node (lf 1679533) (lf 3457393) (lf 1679533) (lf 1679533)) (lf 62125695688749) (lf 16040730831) (lf 16040911055)) (node (node (lf 7969822190145161576596) (lf 1105937) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288604825) (lf 136904298930329) (lf 1720445434923434078)) (node (node (lf 123708011454621) (lf 102264782405656) (lf 123708011454621) (lf 123708011454621)) (lf 106115691372719) (lf 9445746397716005191888) (lf 3219847)) (node (node (lf 89464347826474012186542088) (lf 136352864600136) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 98531217785703672605851654) (lf 136904835915945) (lf 3522871))) (node (node (node (lf 927837191354318982) (lf 3441021) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855301943827497320592) (lf 101553901283135817486237712) (lf 111225344864161882050265136)) (node (node (lf 2214830107) (lf 737287) (lf 2214830107) (lf 2214830107)) (lf 855787295844155546) (lf 68725718605901) (lf 70927023841393)) (node (node (lf 55528088969251) (lf 11274993704) (lf 55528088969251) (lf 55528088969251)) (lf 35738356260921) (lf 127558718357668) (lf 3293453)) (node (node (lf 102815948431523) (lf 16912449626) (lf 102815948431523) (lf 102815948431523)) (lf 128107132035269) (lf 16040960171) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p2471393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13540ca803b051a0a240fb84a1014a08ac2c180610c5a09fa542c2ab0d7a169437d8893002600345718a7f066a095c54288a5057222c43a487310e8e0e4c46088d9119a0a242548175110607143b885dd100a2d3a542c5a50026003458285df116a2a4c4644a61908e2214402480d917202c445480a7018a298457e8b5511620b3435c85a5001a003c57380d3028200445628a7f16620cd41b1835f03361dc446c8aff108e2cf446a88a503be1f243b6880d150a23242eb85dd119a22d437f8b2696ab2d540a78b3696ab003c00680d315cf1e843b587c710162b9a593c013001a1f0c3e487710eda220c40686e309560fc257ecaed115129864548afd11822b8c53f83350336298257ec8a9164e053c458873d11aa2bf45624b278df6003c00680d30f361dc44418b5511621cc446c8b2709512d56006800f01a61e7c3b487ef0f361dc44418ae30df60cd41c484a911b21c941b688d5061622b25a9c2ab0d752ace009800d08f616c431e8ab307e92d4632386de969f22d423d83f4818f0b1c35e40c5818a031c45c4b4d8c5a01825a5c3290da92d2643a81df0f971dbc3e54b478c321a522c9c63d0b251f1643787c4968b298c2c74aa3857e0af445288b105562a8a5a1c011001a077c2d285cd0b92170c45a88cd118a1a7446a862b16830f242bd4b1b8c622c6a57bc36315892a8e551832915ed2a8e144819515452cfe2d2889b1126004400685b70b9a172446488b5119a194c2ce859b033607041f181d900fe09741ba86990dee11b4246851911821c842a64b358556004c00682b9114a29fc0dc86b9119216942f988b515272cd41eb8a9310992cf635c8adb0b4a17cc2f888c9116a233459dc3d7167318f42c54b3789a2230259ac5a5033606e42f988c9116a0f5c2c74b3385562cc641f88050f86004c008800d14fe2bb40cd86b90b4a2cc445281dd150a23242ee85d10bae22d446288cd07ea19dc2b84a858026003426a8a8496631694009800d15b617cc54288c895672acc3704b2f89a22ac2596c63d0b4e1632595c3d709592ba60dc859c95cf004c008800d14fe0b1c0cd86b90b4a2ba40ef8ae711692c1e1b682fc8953149437140c7816222a405384b9098a12fc26184a9018e234446088b515da2c9c37d87490e8a1cbc45888cd11b21b8c44187710fd60e341368b069653199c3784b27866a2b8a592caab10612c8e12b807e96431da441a4b1f8bae1ada226c7070a52153422686de95d3004400685a50be62ba258ec2d70d75210643e8840963718cc0304b1994961f0a58bc0d3162b21cc589c83b0f452c462f786b6961f22243b487d905291f563ea8b0d910a1faa585c76910d92c26436886f0fdd2c1e4528b058be62ac2581c6e308ae1b82580c34305291e9e43c87a695fb0b34449800b07261a8457e88c495ff0b3439e86b91136002c1948a7f05120ec40ba81e7045209f42f1819895fb0a240c7800895f7193c3794af9955a1b8a569c2cd0e922b4a57bc69d11a92bd63b888830dc52bce19482c107552bc613c83ae95df0c7c17e4aed858e1aea575c2c715a7134435d4a618e5e1cec46c88d50d4223142688a7f058e1af456985d1114a29844644ae983be2292569c5a50e5e23640dc85f3119222d456983d71116295c2c74ae787e222941eb81b911912b9629d86630de12b8e16382a295c31dac3e34adf9136002c34f869d118a23542858729157f1b54368832f06622afa56ec63700c12b6e2ef82e10d712b6632986f295af144c368487b90fa21ea56ac5d10b352986008800d058e1af435d85a515a6077c530888295a71bec3a286e10c7a2332568c5d10d792b3e3988acd85ae1ae2565c35d14892b263838ac78a3e1b8a562c2c105452b0e449800b156e06c40044ac18c76167255fc63500c12af60538ab69577193c3784ab98656018255bc2c305492ad639e86ba95672aac4024ab185b61af2557c7050c7a1ab43708aad90d22aae4428882955321b4553c86f10b91d8e3b180f4954b21c43564aa38d3e231244cc72f1123134435b400191320004448806b035e1e1c3dfc8670f7d2a8616686b8953f19342ce4a9d8e7a2a6e16686ba95330f242094a9795221f2254ac5d10d6d2a4e1f88a918eda2032547c329151b18843694a8b89aa1ada544c82110de2222543c2d70e8e1ae2542c8b507ae0fc2541c52d07b612b2540c6530d311f3e19483b08ec71eac3b187cf03f929fe16382a494fb175c53dc7450d6d29e619486d294ef22144234a7581460b74366828a94e7046c28b84350882181a538c72f09be1aea537c32500c129b62bf857d087e18bc0304a6988d229a2535c20b0c1129a612d807e94cf1cb43784a6583b6298e4238a61910a1f0a52fc6590e4e1bc252ec0b7016a290252dc2950b1a29663ed8a5790c2212a52ac0b1052d294e0d3829494a30c8c52347858c061824119843700c11de63c2875f809a1d7c3bc47598eb2000a527c003009a1d6443b8776949b0a544348a4b910a1f52524c8470b15291e314862700c1291618982fc94870d2c3704a41835606b451fc00300d61d7443c8784947b1e140354a3b910a21a251cc0a3001228de0c3828c946b264c519c2bb12ed28c651889e7098e274a518c4bd0982275a517ca2f1426286c2d38a20945f28bc50785af142128be2d485bb143128b64f484bd1405) (ReplayFast.packedGroup 6 0x212e430884b0b152aee3938aba97db17343564bdd964a15225dac14f0e421524590cb210d592dc615f8b7112492a062d285b50b8e2524540894c97432e844a64bb18d3e25125d1c83b10711dc620589348ddb1cbc5ef455384160c0a226c4f70a3224e45f68bef17ba25345da8951089a24c43b8892917f224845d885530dda250457184bf17e6029c5d1883097631dc44948bb512a212545764771889a2ed44a88bdd129a2fbc49c851909ee2ec42a989410ee212fc5fdcbf912411dc64988bf310621dc440e8bf9174e24825fcc08d01160b7426c8be097e7023404585470a9211ec0a789351242135416e8be0976324e42268931176a25445f78bf312aa146427b86a1128a2ec425c86b70f4617a449084c312692ec65fc86b70d761e8c2f485eb0556248449a8925174e00c441387cb17612fe626c84d1124225045fbc14f174e2fd65f88548889b2fb45da895117ba25345f789390a3213dc3988bf512522c7425c84d909aa1344490893512822e9c23d844d10412fd6398808f011a0d8c16683ae976b2fcc5f14bad857a2ed449080a317592f765f9895517da2f743968bde97bb2fb45f9895517be193c5ee4bf18b0e20c25eec9550122023c5ee869897df2fcc4aa8bdf0df62fcc4aa8bf10d761ae426889410e2e2fba5f8cbed0df62fcc4aa8091011e2fc426886b512821c5c4a6864f0d312fce038806d0a1614fa5f8c6fb0d6e1bec58e89310e322fbe5ee894c97db01c4036854097d72ef42c84be98cf62f9e4418be5910a21625f1c69d12a92f8605180e497bf1a744a84bdd8bc61a844a24bdb8e3a11ec263854697b32f641c6476d8eda20e25ecc33517af18ec3794bd5832a17ea5d0c72717412f4e05182e697a3053c4904bcf85fa24b25e6c091011e1ce45e5c5d70d311da6424876911121b7a5e4c14f0a912f1e2d285f3178b24945e1c1a70b192f0623d8546977f22243ecc86f0fb12ef64448bbb90de21225dcc091011e186c34d476d970e1db44314bb7904a20ec3ee4bb5811a022c15582bd1767038c4904b21964221b25d8c5a50ba2178c4a4894d034e2ebe13681e0975b0234045806d11c202f405f82c501c92eae2c38868975301b402780f6974f02c42584ba580da238405e4ba38ee2207425843918d760e44037806d063e2bb41bb4ba18122023c3278b9f8c361a5a5cec2db05ae24944988723173709b433e4b99811e022c1678b6a95671c3c5594b9785b61ae25b8c08f01160aac15b8b70972b06fc2d14b93829e2a4a563c33d158d2e4639386d08feb223c1c4876f8ede1fd25c7c5250dbd2e3623d87170d092e2e1638288971311ec33d4b878e4611ec3424b85811e022c0dc81ec97070afc3564b8181622dfe19b829696fb028c1464b7b8bae1ce435c4b798e4a1b42553caa70f3d1d7643c875c8ef31de40354b77816212ca524c88514912dd60a3834107192dce16d81f695030244047872715011dde3bb804c96e307d40dc89288eb7178415f89248eb31d6c3ac46e58e1a0cf43724b6f90ee204214fc175053e0a3256bc74116da2ae43188ad696db1b54369851516352dae0dc81f495730cb455c4b6796ce2da628786350da12d9e56e86d10da6144455c4b6196c22d9c4be85bf13b12d9e2e585bd13092d865b08a1096cb169400c801b116e17145b1c57f118d2d864ee85c513112d7e5af89db0b8a261a5afc5ab0b5a25f25aec3630de92d6e194828a96b319342cd4b578bb216722adc55b09492d562518412901721844054b4f8ca616725a1c33703360a5259fc34b09512cf616e86b8966f136435d4b3583360a92599c771103a12b256fc4d90d791dae3b588d095871dc4423858e957f193c5334ab38a4a2a8e1a186e28ed70004450876b14eb13643d14a398a4a12a43f3ca8909591f1e43788208f470b7435d476b8002228426c800111420b74053889b1126002c05180e10ed628e401e476b85ba1af405185e9080a231425286a114ea23522c3c885103911365908546818709b40f1400181862344551800086ab01ac1aa878910aa1f9a062c1950bce15f2000c8b9016222a406188d1014e0004458889300161a7446a82c106520a9414481750011000645c80b1115202bc06188d1018a029c007800d0d3e1a7456188c511aa229400088d915be2304390814f01a61e7c3d087a30ed21dac3b688350f8e21cc35685c9167e1c9c46640019136002c00088c10a162afc39f8ab30b922332000c709001e00340a7852501a61e6c3cf87a10f461dc43b4876b0eda207444188350f8e21cc25684a90dbe113435683451686161c0004b318c361b42593c63315ff0cbc3694afd87ae162a578c1950bce2b9e30c857c95670af4008800f001a1bec356887110e61dac3b687c70f46078c069826d029e233439f88c0950b0b4c578480d86260a223b3c06b0ece1e32061c0a7117202c4454880d055603140618a85166a22c459987710d7603044418b3715c60d8c46c836106be0cd444d854309521c0446a832915fe0a2c0888164952711ec2a64a85950a1bec5718a7f066a2a4c45887490e621d1c46088d9119a149425488830ee220c42a6847b15cd2a4e12b86af055603041be82b9114a06e44648ab311821cec54988d495670df419a86af0df62a4c46a87390e4a233446c8ab315cf135445a4a939136224c00586a1118a)) (q (ReplayFast.packedGroup 6 0x1b8a3bfc04d105e1dfa5f4c52f0959218637f847b17d22e3a42fc85f10c220da64ec80b07e52026437880907e51d763ae8002993708f411d82948ffb21e43fe4c9986321b4a64bc5f309c21afa64ac5f30d71324e32e86f2992319742ce4c8f82f20bea646c60b0af9322e5448ba69913138435e4c878cba1be2642c63b0b3506ae0d5858c9907082c17d4c818f36034263fc46d081531f62f886b897cb17ac35c482190de2084258484797ca211a424c8890c7a169c4244c7b8be61af263cc195101931de43d885a878f0f1c2bd4c7586060bec0868784969b182c34248778c5e2d32400c877100131ce31e858c98e306e4150484990de21242c64c6f8b7e2e6a636c34b05dd31ae52186e118d30cf44c94c09837e0aa2586c0b11812318a40ec2af029e2e9c1c48b0d1039319e29c86e298cb2fa45214c638162130c2594c6190961b8262fc59118bb212443788890dc1316e06780cd029e260c01889d698b30f9422d84690d29315e28a851300c13156287851100c10e861d083930541314e1b080bb0545314621e848e989f0ab4626c3370529312e2f88b96964700ac5914c498cb60dbc3794c478bc6160a622c43b0da11e0e43b8782988727f426a89d4988320e425647cf8e7a1f3a61fc7250de130f639686b6987717bc3b44c3784da1a123b8c09101160f3c1eb8770986b0a142bf4c338c321a6a5a3c091011e19345a34c2d89aa30b2421c86f10851e7e437879e9097212c4454bd18e621aea5e7c74716392f1e136838c978b178c35e4bb990de20223efc7d9052d1e363fb87de87231e344a28391173b1a7c4a848858e4e194c378483994ae208a3b4c0910116238403883e708210e46619850b12821e3424a844d09ee1da441c89590de2193c4a683910e462f3a1c8c6f10dea197431d88850c160e4436948859292253435b85a50d7622145dc886f10ba2e725dcc84915da2f1c4944885929a169449a85f908f60b84172867b1262248442f814f0992218441b854e9107308c3f848399866142c4a0893d0a3e1da43c6849509ee20e44a68b9f163e25245e889310e1e1b7c444888310de2214424883117722f144948c350d752f162d285f1178930d616886b7124217bc0a78935099215225e8c7690f9e30ca5cfc091011e2e7a41cc839179f1f3c49848398e1624f428f8839060a2bb449483431546220c44287eb0d760aac1c48387029e09b449082e5124920e649e851f128a1b4c3058c350e1602440458bcf1292169c31e88390dc60f3c445886110be19ec33e847b04da24d449285f308212f3e38586b70b4a17742ef8935124a09b45c38859110a220c5aac4a912711da63b489389073169c59c8bbd0dc51da63b48c330a16250449e872512b2147c39e89310e72253436686fb092a0244046808b09ee20e461b8889110e220c437887d110a208441487eb09de039c5e78bc1126a2f441e784b7095a029c25f892101c603743588b5497a31bec048808d0116102c20884a30be62494136838d0d6203945e84bc189762f0261cc63b0c0130de2548c3597522f3a41cc51f10711da6619850b128224f439289590a3e1cf44988739129a1b3437d878d092a13dc49c8769186a24d425d847b0a8e20e6419883910fa20ec414888d09de12a40738bce986b0aac048808d0116102c20884a30be6039449282b912411da64a283cf186a25242d3863d0ed22ce261ac2ab11c201c435e85dd07c930ce3c6894518631a844aa4c2f8ba21672615c4cd0d591e362268091092a023402780530f1a145c2b3895518561bb63768958985724f449c844d01221254046804f00a61e3428b856712aa14bc37d869d12a21d143a48bf9129a24c44908c2b126a30b62f48a989857130c6058929058e1af42e88c0f129130a631e894c979f0cd419e8bce984f2eac3564bd5832a15f254cc09101162a623c6c78d17a9309644586831847218442f4c2189760f5c23d83ec97ab01c4029862115031074300478d892a113403780710f1a2a044a8862117aa19ac2e8849b0af52f5639286d307221bd2540c6210f1a253431d893d17aa252454089590e0a13dc28589410a3e1b7c441888510622f6c49a8c198ba62d02540ca8112622aee3958a78950312540468091089a30844a08c190f1a253438e8bd5129224f427b849b0af6174c49a8a81011a024461089411272146c55d8bad0d593086394856697ab1e342c284951842126c351857b17aa1602610c09101160f2420588e100e20f9a60fc07100a605dc60ec41d0c0d306625e89388f1b18ec24a893d089a024404684f70c56193c32689591292305c4a88c1912821e342638935183717945a04c198e7e159a60bc62b0122023c39c886d8bc61a6a3c6c51f11ba023c04580810e0e1b7c4448887110621bc43e8885109221b441488310a8e152460b86ad055616342c584ed09de066c22483b70842047c20b88150fd21e3403581a5124a179c0fa4c178b4a16d42bd8c15879224d2609c1950baa15fa608c33d0dc1303e31e83d7181b1f9c36f4c0b81620abc5d3834318132edc14b47cf811e023416b87ce8f0f1e1c0354c078c9e1bda602c3d70965300e2e7857a902321dc4088416980319743784bff8d3a142c4aa4bfd85aa24c255dc86d10de20d45ed8abb12992e7e31d8b9e9477220c51d86ac97e70f5c5f7c4ad1046) (q (ReplayFast.packedGroup 6 0x178c5504d6d88de15326b5c4d912c9003e007800d0002033a6b4c3c90b05359e04a84b09acb11542564d638a6e1f9c5a84d6182f208326a8c4e11aa1357e4e88337134d3576041808703c5356e11f824503b5356630d8a209aaf0eec2c04d558c7a27226a9c9c71a6e178c31e89ca9aa317a435b4d4f8162256a6a6c03103c1352e30c85fa9a9318646a14d478c4a16026a2c03107e9350e2e7857c9a83183c23c867a9a7f18844a24d3d940a18f45034d3b8c42160269cc63d148534de4e385d1139134d623d84c90a8d0f861d983e0928f251c48587789a6717344ec4d3189f211d623a85469a5f09b41c34d2d83c607840b781ae9a5709b44704aff8c422bfc62b86d095ff18dc57f4d29966621a2693cba30a8d34961dd817d0afd348e5f88bc09a432a2436f4d1f8ede223a68ec34b14a5346e17186be9a330d2c14b4d17910e1b7a234c46907c9345613186829a27175c35c4d1189b2343e16886ba9a1b03c452740ff89b203fa685c47b07e534262ee86b69a0f0224042854c9a0b0cb428a8513148e2ae43694d03940627a428d89f6927b24f400387e89a0309b446f481190221fea07fc2e30d7503ce090809501fe03ca196c6d10daa0cb4523480382a21d943db43df804a113c1ef80038006200a67fc65d13d50bae17584ee99f333e467eccfb13ea14bc4f34cfb8a3e14944f24cf9941a27cc28d8a0099ef282427d89fc99eb1174233841099e70cdc185838699e325ec2df89ca98eb082c63a4cef88f211cc3bc4ced814a0c9c1454ceb816212d2674cce912ee0afc4ae4ce9856e0ad44ad4ce7827203da672c2bf0062078a671ca0d09f62802670c87700c2337e1e58580837b06f42d14cdd80fa118c30488e50419336e2618ba699b3053c2a54cd598d2335266bc33d0696264a634c6e319a631a266ac9a915462642669c34b0dc5334623d803107e5333e00c801705191a26344868d0c01333609e80bc99972edc14c4cc99992332c26384cd12d1332e4eb84cb12c5332650489710992277a48ac3c50815241648a8904998f16fc2e48a12807b022c01e4b67967225dc157895a96730ae4156895c955f280c265896a923b280c27d89f69233259c0588998922b24544f384c512d1245625e84cb12c9244605180de921b219c25e889292131fa427d886687fb16742d183fd0bf9241650489ef097e25c2480c02d0056168a47ec28d051608bc0cc48f989aa23d62ee86bc91e30cdc156838691db1354474c5e90d79239630082270c1123860a782b9071d237e19b82ad034e0a543ea838691af0f2c54048bf8a9622be42f8684913f1d0c5b3489d8b5e2aba44bc701171d22562d38b388013233c00448939176237a43ec8b3112521e6455887c90df235c43c4867918621ba42ac8d310cd20ee46d8854905f22dc41d4829914620ba412c8cb1051204e46388248ff3229c40947f7915e1fe23f4c8bf0fed01fe44f807e8fc3227c3f447cd913a1f82013c015004d007644a801c8017002c3e6403d802a00f201cc015007100ee00a803a8067020c0194035810600d2019c01f006500d600f803480ff225c03f4007800e01fa004c9110011237e47e8008912723d4004487d91da002243cc919001121be482800890cf24540044855923a002241dc8f9001120be472800890532434004482592120022409c8e900111fe647880088fef240400447e991c200223f0c8df001101d603a800880e701cc004402d805a0022015c02b0011009e0138008803b007400447cd9126002203bc077001100a60148008809b1fa402640038fd2000a035c82f00d51df642a877c8ecb21543b2476190ce1d823ddc8670f751e5e43387968eeb219c3ba47b990f2204a3d8c8790f991ebe43c87b88f2b21e43ca478190de1e021dcc87d0771025e43e80968f5b21f441447a590fa1f82095c7f702551e463fb87a48f1720ec3c5478f907620921dcc7f9077104ae3d8812a8f171ebc09547898f5a04aa04bc78f012d1e063c8809680d71e2c035477d8f1201aa026c78100991dee3bd804c8ecb1df402640038eca000a3b0c761000529760108a5c9483008c5204c59805a316261dc4d51875325e1728c96998b0b2c629426f810e09ba0a8c08502a10556042815482a702140a9409b801e026a0c1c011030502e601080b8835f008c0d743dd804a0f721f0c02507c10f7e01283de8783004c1e043c380260f0a23ec08908f900ce0068032813b003c04e44818112120223fc08908fd00d6006803499331cf464c4cc385ae203263cc2d318f131460488c50968f173c5a34b998bbe2e621f3c02d07cd0f9601683e4807b009c01e448f8122123a249c09109251246048849084fb023c13e427b811e09ea0b1c08d02c505a604681688073009c01c416b811a05aa01dc02700750596046816494d300b453440bd805202f20e4c02b0391070e01581c2817f00a405f427f811e09fa0b3c08d02cd071e01581c6839700ac0e541c5805607121e6c01b0799066600c8198998317ac35e4cbf898a2e9a65ec46b08ba1a6265dc69308be1a6a65cc3350dc132de592854c996b00dc0724cb383360f3c2d04cb185c22f92657c6230c0210cc2bd4cad82720bf2655c61d0c3e0182654ca470da5329e10182fa8f071e0c0354ca58a761bda651c3f307ea0ecc1e14ca1848e091414a4c9f8a56) (ReplayFast.packedGroup 6 0xa3a00ace4b116622ac00b80050032005419b87f700ae0a3c18f805880af001400a8e7500ab22ac72588b30686236c397807e802b393472588b31156015c02a8017000a006400a86fb051a0a3c45188d305b61fe42aa886f06661c6c38c87031186233c46d8b1f16ca31244128a5b0c76299c29d8e348aab001400b80191c9a005414688a311a60b74414828f060a392c45988ab1196230c38788db117615546f7c5191cb5232e4518dcf11a5228e72680151c9622cc3908e54802b392c4598017000a006400a87db0fb2295c3f788a311a60a3414782db05ba0c143fc882907120e1c136814f119e230c465874516ca001458f88250b1e001458f882511760f5c35b85ef105d228e00d8017000a0064147869d0d3e21bc4638def0d9e160200ac8ab000a0a5c14a80150fde2c2c73d88551156006c00b800500320a3434e886f1cee228c16c87f91cfa1ab434f8e4f118e20bc710857e9cfb170c73188c69cef22ac0028e769cf722ac14b8017000a006414682dd1cf320a473bc0b1112535e639c8b1e802b22ac14a8e4b1166005c0028019002a234c465828d051e230c16e83051af220a200ac8ab052e029c72588b3002e00540028019051e0c141c4814101ba20a40a78e559186001472a4e7590aa395634e8e549197392c45988ab002e001400c828d051e0b6c18287f9070e069c13688cb14fa233a62fc3d7034e18f462f4e7384da39c623d86829cd7029c7354e6f842e0e1a6dbcdb7006539b612d837a80ff392c45988ab00aa001419a83370dea1bcc3fb853b0a7a01fa29bc53707a612b2735c14101b939a628c86f09ccf04bc05f4e658bbe1af2673c2090605148e00289088a2f148c6b6407f99ce01fc12a830280b3015402c85171bdd398e00d80190b4a15fa1a9c3531cc302b414b4e5f8c32006c00c85e70b0538de28f86e309de0cd407382fc8fcb1d943f24b65803600542d28e3716c9373e2688dce9cbb1e3414c4e5b897e386a729c0b70961392e0028e4b10aa00147298e3a9cb3292c14c4b638b4a006c00c85bb16c5395e1eb8c629c97005c00c8e4a9cab373c4374a5b834e393452d4e53802e0064728c329051d393e25c84c71b9e230a726c2ab199d392e16b828c9c930c4c17d4e478a321be264dcc9b0d05391628d8bc0820b0e3408283869c871ca43784c0d8a6e3032720c51b1c2d38fe3a186d49c7b1a7c42a4e21800a174c2f68e21104938ee34e886e9c7308243014e37891a104a71ac53d00fd38ce3a48b1c9c63166c2d08657038538be0f981f7049609fa716c2e50d7538ae13681da9c5309b44784e278b3638962d086610385388e07280e1025e059a710c1a70ff1387e30680089c3b19943794e1b81620a5c3ee878f174d15560a782af01620a5c3ec87ef07121c8c55f88ce82d705ac0b1855502621bd270cc70f0a4a335270bc72317813856312862300c1384e16e8e1181460a2a707c4b31c1b20e42c74381834e02c41eb85b90062318c411882715c21e443c681e101a20e0414d4da587ae130c0188c631b4a0fca705c45b07cd38261ec83db147d381e197833100c1381624684109c0702c44ba4e01861634026ffc26d0b921a0a6edc30f02920e3a1a0c2971be20d043c1439f8a161b4436a82331bb6018421e855f0ad20e7c099c13302c5376e08981171bb537f616382c5120937ee1b682fa8783108c1e04df9832a18943118289051a045c0304df79282001c4334df5858e0a82229c0250ebe114a6f9c6670df1114e2298129825228f26f8c29704860a621e8c3d1096535be3a38d6e94df33b45374b51800e00a2299c53316a137be00b801b094937b626684c313dd300e1e58c029bd7022404183f5126537a629789e89bcf122c2b4427784ee1a5a606c64307a630326f2c5bb1309378e3a480fe9bc303446efc791104d377613283869bb71cec28584a50ad2158c22e84390d6e0ffc2484dd988c20f926ebc5110da937562b1856908ba12426e9cbbb15f90cb640b847c86570cb4288832a9ba311b42b34dcb8112021c341434d869a19143704add8c6a2b72226c44d1b95373e00b801b0a161292226c08d012211342b4432b865a32a41958c549b9b006400d8d3a9b97023404885669b93175c35e4dc7857235fa1f0c4c907c1371623d84c91a6a084c2a685051b3d370e1348684847f08fc12281e09b830ae40a7838c9b7f06842c64dbd88660f326ddc33d1af136e62f481249b6f1dd43bd4db58ede20f26d9cda507d9355e0be8d569b630f442564d8f9b1e054a6d7c4e111d136b6309867a9097191c1ea884b16a136ae13486150cf936a62d286bc99df02246774da7896a36962c3880491eb138447a4da3867a1b8a6d0c54d1a62367e0a287789b3b104c2bd840f087a116c2494d9b8c3215ea6ccc4fd1b31041e25d847b1782041c2a64d9981d613ba6cbc4ef084a13d26cac7ad09e9364e01883f09b2305446c7c77d0f6d36362a6842b0a91362e1778d898f4a1fb21f0c03107e60f841fa4d0b804a007c68588f69b0f188436b4d8580660fca68ac6451a29360e1a7834d1479360623783d307e535fe19e8d7a9afb10c42474d7b861635e60a78388824b0f242bf4095824a025407a4d77824e048c0684d75800e1fe26b9c00710a935c63d282ee9103220423acba30a91084e281847482e305c410981fc9adf)))) (q (q (ReplayFast.packedGroup 6 0x2a6654c8bb097670aac15f8bb29d5f0cd43714bad8122023428c85250ac2250254cc74112921da62e98a988e833abc5ff874110d22eb45d88c150ed224d260ac58716551da62c287690bca0f244a687710c7a29225d6c6db01220234036807117591d0636d8091011a01b40388741175b12f44a08541072215823a0cbff1d5e3aac047808d0d3e1ab44a2869d055625545d6893106520ec43a0894d0c7a2fbc1eb8c150ee13abe2c28091011601c42d285b51d5a24d25ffc5251282023428c809117fe1582756c3e708213aae37d8707089a2502754c3571d52042c5224ea985820a2a753c5f11d4b0b3c35c4ea3863e0bea750c7050dbd0066152801905453a7e19b88f11b1336241764e9d8416181a74ac28d0512045c74a4e9b85123a6618d831d00c13a5e14682890afa15fc08b843f1d2b08cc03048578ece215a749c5df15613a4616d82dd00713a3e2618bf29d1b110408d80609d17291c19886d49d1306dc2ce4e8786ce1bd2742c66906ca1bca741c73115b53a06494800710f139fe73e89cf0e1228aa73ec6fd0e2a274273dc9cf137631344d24013802600442b84e79814a03da414c921000e20a273bc2a1054a39d609d80bc9c17104c705840e9cc7397c14a8297034e02c44b648df84da1c8c46f4e5f94a627aa0f3c1e70d6a396e24c828c9cab09ac3bc4a6f80de01b403884ad0a3624f2002c00514dd381e0028e0696a300145a84add800a2b7270ac0051c2932a60028ca89a0b00146824df9800a37e21cfc005073d33860028ce095ff001457f4c75800a31d203ac00500e901ce0028072805300140144077800a01da015c005005500b6002802c920300144804c57800a315a43bc00510ed31560028c54995700146554b6d800a2db258dc00516352b5e0028ad6913f001444f4ab9800a2ae2536c00514d9018600280608f0b00143c24a47800a291a528c00514a10bfe08d810f05fd393e21f83cc9c9b14bc36f4e3d89ae037271dc433083938d6112860695df1cfc3684855800a0ca403a8aef18ca21546e680050dae01dc303843508393736111820c90cf001471a48559c761cf442a832918ca1b5c4338291000a1f8462b84a31a8e373a577c867065220341458e4d000a01cc3f0811901ee0c041118c5690cf38ec3a188670e5620ec39e88550df638f4004832905560b4c16a82c1072e1fe441488790b92132c3568869155637343fb8aef1c9b319436b4aef800a2bbc0398e1a9b9b0014015802d0696290c44e863b1b99392e19481150da938f63a08e3b865231943694e39822a059270dc10f01ed112e0cc82888253112c0944c6598ca386c42a4e358c7618f448088249c3718846e74c65800a1f84523833118ca1c9470d4def85160a3c16d819898cb0014014802b14fe21e43f08a470662186c00486290c42182c0398075004e20ec6f7837b10fa09fc3868e3505160a2408c810b03321b5457781f50e761fdc2d285df0be6219c412882f0c7a11ec6324e3586620b6c0cc8e21814a0a3a70dc5150da937be1988dcf10aa0b5c39e86d502320a2a6e7c69f102537362d18824830300140c04d5b8a4a151a667c7290da1293e2438442865706946ad858c83031d0c195417f830205fc5274b65816203325b1c5ef166b136c35b4b1f89b6342252dc5f10d7d236e3308e3891a71c9c37948cf826a02f2465c5bb0d59231e28d84ac802f02bc00b48c381de0cec09540178a6212c200ac2670302076a002c005199e005c4638015058e38f245dc0a7166922de29784b091670db437948ab89a21cbc35d48a78a5e1b8a451c51b09612216350886e90730f5c70747df8e7a1ae22a8c65d0b45148e126827e80b320e4259401984ae071200bc05911a6005400b8019058e0a3223ac87b0fd901fe106860880b300146e68e3a80ab1cd41b186f28037090c11d8386802b01fc4678475118e005472f88a6802b001400d882508ea231c02c88ab00aa215400a84b91c9a398c29186ad10d2292c529401b88ea231c03f88cf003600642e7857e8a47001402a885508ea231c731807f119e016400a8e4b116622ac00c86fb0e2a1c84384886f1186236c3158d43172220942a886f10c76296a23ac00500aa38f203fc01509723934002805510aa392c459871f16c61ab4455805910d2292c14b801700320a34147830510ea1dbc1c3826d114e0b6473c4059800a015442a8e4b116622ac19b87f700b238ea02ac0150972393472588b31156005c0028019051a0a3c16d82dd0d660c143fc882900fe002413687df066a0cdc1a180550fee236c4618059029e1c8c43786f5071e148c28c84750fe51f7e00288931c9622cc002801700320a3416d87f900fe002413682dd10520a3c1828e4d115602c414b87d90fde0e141c3814f0e32230c6e7886e80ff001400b8019051a0b7441480150972393472588b3115601fc46d83431176386c29787e880ff005400b8019051a1acc03f833515f501fe0028893000a01fc412801700320a3416e882905b61fe400a84b91c9a392c45988ab0fbe230c26d8381116d1f7e00288ab002e00641468e4d05ba20a472d85558a322afa03fc01500fe1344461407f9156393400a801700320a3445d800505ba20a405886b300fe1f7c3f7828f060a392c459814f07121c6c4378def110901fe19a8ad880b3005c00c8057863e) (ReplayFast.packedGroup 6 0x2b843e28b1315221fc442e80d31a8a0fcc4708dc10d0a1a0c08483bf043e091c2294ba98e62324a3e7cc310d3e1f3c4a84b57833a256442b8b9c956f06744ac85c10b7a25444a688578e5a2f2a325c8570c951d6e3ad8ab70336168c03883e4956f0674465c65d12b11d6e0cd8ba9125230a44a8875b011a25040ce895916ae253461489510e3a132c465886910ea161c3b78c3b1afe029c154833506c624c40a7838d04da2adc4924c3b833a15444ac4ba9833a25640cd8b57129a02344a08c911dae2ea43c688751876232e265871d11953b5e0588938975306744ac8c91175135fe1e784b31271324615782b3056e24c44928e8312a12ea60cd8297066a2ea2614c19d185225625d4c19d12b22ea461dc951185317746484ba9833a25645ab894d011a2504265871d119621a42c3865d0df2168c28c83cf19d624e25abc65316ad06765ce819d12621a843e78954973f0f342524b1985322c640ef4b99977a1b9a0cec93918522e745d4819d173225245cf8c3098532e746148935011a250476889210a4a06745d48c3b0c761c3c49282b91da6253476b8949173e0f5c4aa8b330fd635fc759892c9daf01c42eb8ed587ca166a769c5c500620ae40a7826d08f6153441a88370f8a2ee461181e31a8a15bc5c34c29973a2ea40ce8ecb18513b465fc8b9c9d9f13646e44c3b811a250449c84bb097e24d449082d111f230a64a48c3b18513b362f780c69d8b086c10f838e9adb14a46b64ba9833a2ea42d28ec512a2170c2d485bb124a25244a6864d15d13b160ce8ba91d8a2e6449285c5126a3b2e16388f89d8b2ea44a485a70b56253461d893497532e74762833d125a0cd40ce806d17521f84181817905420aa416880bc9d8b067404689410e1e01b476289490d3e254449c85250dce22245dd858d03362fe405e8a7e9d8b0674762892517322e72762cec518613b261508ec782ea0662762c08d12821c3c762869f12a2222c61183911d8e24b418f86d50dae1ce43058c6f12993b1e0ce806d00de1b6c1be82e906f20b1c15081bf0fc13b1604689410e1e1b820cec19d17393b0e3088776979b0ab42d681a70b1a213c3c68b00833b2f34494819d124a0ab41a1808d12821c3c5fc86e112422224760c7d914aa24e2410c82111112f366188929033a24941a1808d12821c3c31d8ec1111e1dbc34f8951173e25245e6894d04da37045fd4b9f8c7a253439c8b9e9d8324a4036806f00e202344a08ebf927a3ade387851f154506765ce819d129a312c39c8c30833b2e74494808d12822dc449a847b127212ec75b892109b20b940ce4eb78a4a0d0c387814f15ea3aae418854c96e31354582475b8eb62dc26e9cdd3111111365258a548173134c5f0408d811a11343a2895101722f8a376c52f16550236755837d089a02e44aa808d0dd93ace0388053083a29ac3f0408d889a0e4405c8091011a01b403886db0e9e13442a085609d57113405c895512621d245ef444d8172255422684d117bd395616886bc9acb099472a4d3f8c3225125e5c091011e194c5e54bff8ba21ae25fec0a715c52f1e057853909612ece1648c7088af115c6b24bb1831e0a3a095c34702552eb62e580c380620ae40614b85861a0e1a05cc939170a1cec4a886fb0e521cfc05c895900de01b4038852f12792e165c28d3f173a13442264b8587221b4257cc34314a902e63a1893112b20e4434f894501720cf4496831f1b0d02e64ac869f128a1d0c498894d011e022c037805100e22be449086e311122c2c05c82ab05620aec4948925032a2e1414481ed0cd61b2c18f8d610c0502e649c80b90972137435685c712692be649c8743126202e42628af9057a1ab42e384cf12692a6610d83868f331ca436a46718c1619c436b8305070d1da652b888b112d1d0640f8ba6833b0234045806d1d6d02e63a089490172130449a8769176102e63a089491d562a6449a8bad014e3acc2d28bb10baa24945d986ad10e61e3c05c8bff1b6102e675985a51d562eb4053874112922ec42ea892517661ab44348bff1d6616947558bad014e1d044a48bb10baa24945d986ad10e22b845fe85cf129a2a6449a8aab01721efc49480a711ba226c5e38921015600c43b0819d1a5a09b44988eaf158902e67558a99126a1d044a48eb31762173c4a68ebd155616945d680a70baa24945d986ad10e22b845fe892911ba02043cc80b9178e248405780310f0e0676131819d03c12f1e046808b058a038a3ccc0a711ba02340458081015602cc490878701c6191416586e7068a24c205ccbad014e1d044a48eb3176217544928bb311ba226c3ae879901712ece046808b176502e67558a99126a1d044a48eb31762173c4a68ebd15562ff42ea89250b4a2eb446e80810d5a21c443a8ae10ede02e405780310f0e191413186e70486078205cc929014e023404589210172038c093812105962f1c4984bfd8e8225247598bb10b9e25342ea89250b4a2eb40538a99126a3aac46e808d0116020444d80b1016e02d415a89210d5a038c4348aab1496161c5fe8bff1b623af41a88a3e97fb0ad40cf8b0117f90d461a886450dcd3af62c385369d671a7c4a28eb31d7715f475cc18f0fc13ace34f8eb312893ade05f80e29d6b2d1c4a64bad9d5601c40298bb107222eb4258841d0f8e222436f8c391d671a74758c62112a9)) (q (ReplayFast.packedGroup 6 0x226e1578af8903b132c44d4671809e042c030466f8cde19c20bfc4bf10390046008817e87030ab41c0492d804a3822494c70f1b8d24963878dba92431c6c6bd48d7810a3642464c8c9128d226e15e8bb481171c6404545178976145a43ec62d180521b638f8dfe90af12ec6c043df876e0f7a412c46b19b91f862e68ce48253022409443c1876a0f021c8c2511ac104260bb8dcc8123013c0038824811f013c003887c811b013c00389008103013c5914071800e00aa037c2d11b5d01b618c86d480a70b041b182a080a30d2c14a404f821225140278935079201b45e28580809f04244a2808d1282024404788571262013c44d805112aa01bc4a885e310da15f434a872d02fa18ec4ac80710fc224a404082c7124a1af425c8053029e0ae401888d711120e4246bc79f0f8a034445d81de80a701bc02947e190ae24c403789510102249415687e111121e7c046894117f224840a7803118751f86028895500de2544027889b10da1cb44ac808f012204244a285e30d2a18ec04689410723225c49c407180de254404089250b7225240848945168e013a037cbe300a3013c44d805112b20e445c84051811a250442b8931021225140278c1712a21c8444d806f00a221a455583910dae0c7c496833d16a901be0848945009e305c619895080a302344a0885712621c84263804f113604244a286ad05760314492404f82122514027806d10ae0fa4046805107221b443aa806f0ba22f7c2be406f809e25640468941129a11ec5b983bb129216c431e893909760f5c1f68a491009014e5fd895080a3255442b808d009e1d4c084894516e601b4037807111ae19ac34e8951092e2a52027c06d14de25445bc885716e60144027807100a610743f08e9d0666307a537c06d150225240468941129a11ec5b983bb098e171c49c83d707da20142c38a6e983f127c60f828e96f30e445bc485780da215c08489450122023c65a85e30e8e1a6a65acb73196a01c40378d1b0cd604244a2807111ad346e084894510ae174475d486d82122514048808f10d932d642b8b730e6204244a282d7163a1ae425085770519215e4a8869d12aa0e4442b4c918a3e13ec2a34aa995521ab2619c5b5168e2522616c0310572078a5efc07107ca1f840ba85a096e72dcc5e2c1091d722512540c07100a619745404b73821225142c0806d821201b44a24ac186da0a8246ec4bb1655232e25a8a890951226e0848d3e80db182c0368eb090c314a43218ea090af04244a283291b0d114e2f18a8681170c2c714406d8d3a25440368081821225142f5808f01160202121c0a305b20a32040c19516e501b60848945124a01b40408949048625442e48eb4848724940368081129204244a28c2d126a172c75a4081821225142db85b912a230b449a406d97be01b424b8109128a249404089490ba2114c1e7859b0c76168449c8c2d126a02344a0806f0afe05d40e18243129a21844654453924a02044a48109128a114c75a480983362b02121c109128a17442bd82430d0e1dc616386b8848704244a28c2d00e2090a229c925010225240848945011a2504616893517f22484264803100e21c5c23d83f31772217433d863b04870f9456a4081927202344a08109128a30b449a8bf91242132401883d70486253423d88090101090e0848945185a24d449c83d717f22484048808f0bc6090c49887471ade1ae434c8929055618ec0d380b10b2210be72e884e848704244a285e3185a24d45fc89210122023c12189590e5a30ca121c08d12821c6c0a783d709921494599883110ae1522036c109128a24940368ad11292090c5e2894c848702344a08109128a30b449a8bf912421324018847b01022ee46a283f307761dc449c4081811a250423d8717106a217461b8b8d0cf624c413182690c7602344a0871711ba020444d863d0c7e25646e287311cd101b64928bf9124204244a28c2d126a0aac03685e3129a090c16b8930848702344a0847b0e2e132401880811136090a036c2ab011a25040848945185a24d44928bf9124213240188081113601b44a6871708f60b5c4988243829e09b461b885d10c621943e28bb917461dbc0f081e31a8a0fcc2a7854d071e0e346ed8243043a10bc229406d82122514048808f187a01b44988747186501b64ac808d12820aac4928109128a30b449a8921006201bc0368071029e0b1c4948c3b0f362aac75f4c3b811a25040848945185a24d42648ed701a130c63a38d1a98531cc407f4bcb984630da5d2c4bd11452e860bb81988fcb0c7c36b43118fca0c425cec20b0c052d5e051828e833b0b6426b80a3196904260848ed1124104260ce89590d421a7c4aa895107221f3c49881091741215e046894100de01b403884fb1279079e1ae86f2821302344a08723029e06744ac83910e4a1b5442b83050cda0c7c496810912520cdc1c48ec10fdd042608480c10ad60b1c57686b9174a29fc0f38ab789aa17e242bc72501820aac35c86bb065224c415c82af124a24a40f38ba514fd1f3e3958b4a8eb71f7414c4109973a042449a856b033a2564037805100a6177442b84d50d6e1c9431c865d0c0616747598d6082131d6c0ce895907d22adc5ab894d0d3e25443e78931021224942ef80710cba3b52084c08d12821c8c0a7847b0992020444d82b9006209b476981e10f92) (q (ReplayFast.packedGroup 6 0x33ba785c32702c93c262e489869e0f1dcc01a4efb8996172477d868e9e0b07d40f9822904fd3c0e33186f89e030ccc02e8113023612442b04b15857e00c43568b15019d2d2615f803116921ab277fc22904f9116e22d83e49dfb063c1464efb96121ab277cc36d0df13bde125827c85ff110439e82ff075a04540308ef5844e0bea17fc441045a018417f82490c3609f2139c2e107520eac139811500c13bce1b386f29de3027c1454eef83720a92776c327064a0182775c43f00c13ba630488e507213b9659e87a309c217e2771c2d1059e00e2653c321194d1e6628587989dc317cc26a82cf0d793b7e76f89610562257276fc2bd056e264a0bfc9ef12e227f451089cd1372268c50483370a361c8c0bf41338ad204cc2af4edb96da3b7c6394ed589aa17bc61e4c738da61b442898e06983f0b5c45547df8bba1f7a347c7231dc50bae0c4857e800b3a644f788930db6001419a833d069627044cb8ad3059a0a8467c819b02f205d40d881bf12fe27ac175868f0c0618ec5eecc1f0dbd1a3e2d285ad0afa27a2175c893000a0d2c4cb8335067a270474c89ef059a0a840ba81790db62b4c67c89e51daa182c4f3834b132e0cf44e084fb0d1e1b7c443887b0f5a0bac364468f859a18ec30484371cd1001674c89ef112600144e08edb13e20c2c5ee8ee118e61b8c28c8ee50d1e3ba44f6468f9d3227bc3a286b70d1e157c2868caa9dd31b8431d863d13d63b64773c6230ba22b542ce8bc502f21822772cc730dc23b6c4f88e9913de224c35089e9031e15f42f185d113da18f44f54c739db627c400289c117ba3a644f78893110e1e944448bbb0fb20c2c35082ed13d207e40c7817b03363b9435e8ad10b4a178c63989ea9dcb0aac1638b01132d3b8636d89e513ce33e427d86e3110e21ec3d287ad0d9213b430584151dbb0bb40fc860697bb1b6c74c89ef13ca12e42688d6b13ce33e40a784fb17ba1b8a76dc00513821b6c74c89ef1db63b7425c84950932134426a8d6b13ce33e44e9814f0dc622345d1854d08f627b414587391dc13b7676d800513821b6c74c89ef0d761cec67c86e3111e1dbc74c89ef0d76224c4f28edd12ca384c0518e070d9a1b2c14684a502ee10cc3034edd8d761cec4f3873913da030476e89971cee06c44bf8ee384da370276ec2af1dba24944bf8305030e0a2276dc00513823a644f789e505560b7416382db12ca265c4bf8edb1dba279c39d850b05ba2cc41cf4ee18da23b7e3188e069dbb3adc444888f0fb21dbc72f8dc11af209b44f64edb85563a644f789e5092a134435986d513ce0c144928d1f1d6d001674c89ef000a279c76bc4d11c6500164f28e9913de224c28f86e3110e21ec76b89f105ae0014144818f1db31a844f440059d3227bc16b80049daf3a6476889ee88d3167423485a09dab27c4768c73d1a090016182800513ca224c27d86c90d42182c4f483cb031e1602639cc7313d93a6674c869d13e1081e10380069d83142c6674ebf8e56341275dc49d1d193ae61e285fc9d6b062c197828e9d67168c2ce85d307c93ac633486f29d3706fc0d885fa9d33224c34f89e9031e337e74b832f0662337a74bc28f1c42127456e86d69d2b0c04737c13701ed0c5e18b831500c10c8e191832100c1337e0308add19bd2f4e1448bd3051d37ce105817a953314ec6f9421f843e2a6210ec21d1cdd3a46156819f160107fe07b8061026e0c840ff82fa9d1b291c36b4e8b85560a32027c04f1d1939fe0278e909cd3013c74a4e5d809e3a6a70dc04f1d2d06060278180800b013c0024e07809e381a56ec04f15b938560278e149953013c6544d05809e34126fcc04f1bf10e7e027839e99c3013c6704aff809e2bfa63ac04f18e9001e027800698af013c62b4877809e21da62ac04f18a932ae0278caa96db013c5b64b1b809e2c6a56bc04f15ad227e027889e9573013c55c4a6d809e29b201cc04f007100ee027803a94d3013c5344061809e01823c2c04f0f09291e0278a4694a3013c5284e1986020bec09b8e1a9c130f8c2cf4dff93fe229c5154dcd8c3618126e3c51b165536ee1468187005136ce0898e109b230af426286ac980b13046024d81809e381c3698d7f84620a3a6b9c04f1ae535f6027819517aa15fc21f8e949af728941a189ca98c3266c0d38a048acf18f42d88c608877158c2b3843b092135d60278e989ac308bc69fc11b0665346e1198231052133960278a470c0533760278d749273013c15285a11272167263bcc770cf5330e66187110e26281a661ca090e2e288265ac7110e2a272a656c13f195911be1a1834b139e330c4dd43d587aa11bc1f94c3b9b6612ca619c04f0a1214340304c1f977a16325ccc63d17322cb260bc70d06861b9a106c2530419300e0278e8b0da12fee73f8a2697f326a438489b897c721343c784bb0a4a2caa5efc1a70b72163a52dc2e10e8e296a5e2c46108392ed62ef859c96f304440b14b7384b6094c3014b558b9e16725a8c5d30b392d1e59284a887db11dc1df83ec964714ec32c86f095f30f3c2a8445988b235f214ec34b05392a06248855e94df051c6774959836607ca4aac0b11c1d25464db860d136525361578337124125262d585a713b9251e0278b50928b0dcc70e4941809e001c4374939827629a249ac25900e3013c038438189860e02498c37d1c31) (ReplayFast.packedGroup 6 0xf6c2c5505186d60da46b9447f947a11fc0a3854aa09f0214043838ca09b1224221504b834a19242c64b85804a008c2c7426784ce2e125d0c22317411b6639f86d8a093029c5625047814e0a92822cf1d0545410e4db8a4313414106055892ca07f25cc26587d2a07b06546fc8580a07715d43118e689b0b1dd46c244298ece206c1f883f30852120277ac1490ef10c5618a8ef4a02f405c514503993c20f5c4f850378cb21a5a81ac36b06d2001a819c565080e158a778c2d51de140c60038893098220ba3e9c6ad0d3a263415f897284df1e0c3e9826e99af335c6af50199f1a088c80c502f9f7a26ea816cffb144540ae51590298d42285a813ca0b204b1a845015023935625f44ed8995189e26fa810c71d1395407e5018717142140767c98a2b141a1c6c4e84faf9f5e26ca78ccf191452288438689cc9e333df478c501ba03628a44e6870f1411406e80d87090e0e271280dca0d0e42274280ccd7505f5405e4d18343139940564e38aa3133928d651a82b1056a25ea809c72d18912b0e5618804a0231cb457d4fb18cb61cd47d8500f88ce11ac2d1500d943e263c4f189f3134e27441c089749af735ec4d0500b862639f2804c17d0ae1401e7e7866aa00b287450a8a23131a273c4d290038c7a2f320e0c1c1054140067a889ec9fff26f450f8a25131e274468089a69ffb1a845074ffb8d4228427fcc6a113653fde4e48337133d3e067a38f80968f28247b389ef168e356a7a5ca0913be28a47b389ef1e9612a45448b2a9feb18f46084fe1989e3f843ed4c4f834e313a552c80b15493eb605d8946996b32d47d64ff39a3e30427f8cda31aaa1b7a733ce671bda13144e94fef93560cf44df4d5f9abe26f27f6c9b5067a27227e6c34313513d2e7a58a288aaf3f3436f43ad8aae0eb27f5ca290d3a28aa6aacd5513953fa616182889fcf281457e89d69fcb27ac5d3896c84371a0c10d867a9fc70f5c4388fe194ae2f7a7efc9ad132e270419b8e5e9fbb2654595899e9fb7341c49f4fd99372262c50d8a21139a38044d14fd78fb21f8a7eac9cb066e26827bdcf7b130906f604681bd12013f4e70386d69ebf3d7c34f8fb49fa30b4c1464fcf8c0209543034fcd9f9a18f44d08cd3136d3f364da8cd3133d3f2e0038f3e9f9301e43354fc783220a227e2c6a113393f0e4d4834313213f065e68e809f7f27c450e8b2b13c13ef619b89a49f770aa415082c519993ee668f89249f6f2ef43744e6792ca13044b1455f93760d2c4d2440181ca399c07043ff88020ffc2af4fb593660cf44e34fb393760cf44e74fb184e21a5a7d7c337138d3eb6511871f139d3eae10186069f533ea45058a270e42273a7d4cfa9139a1c6c5044fa98e261c544e24fa78e622c727d2cfa51f4e281c38689c49f4f1c2c38789ca9f4b2834512872313a13df6384870513953d367a68f7c9f470b0c1464fa1935a02c44af4f9f9dda0a427cec25b0de13e6e5048a210e46273277dc2bd1df53e5e7cb8f99996a288438c89cc9f2f273c513871f14453e56162828c9e83001c7a04f939f26282c38789ce9f271c0c38089c491bf26ec50589a5139e287451188df13193e4650584bd13e13e3e7b28f8a9f1b35d41474885910a204a584cb091e553e2e50986a1144d3e267908a2b144e1c145114f87936a18f44db4e5f932e397c4bf4f739dda0a3a7a6cf4d1ee61c644e8400f801e22821bbc07d06ed3e163a38a9a9eef3ddc6d14f479e8e272c38d8a069f070b641454f219e4228a437f8a209f03288c4e7872314153d3e7a78a2b14461c2c5054f7f80ba017c1994f7d9456288c38689ce9e431bf47904f7b84da271a7bcc7530d753dde68f89289eeb095c102817a9ee71bfc7a64f578dc61b847ab863d1eb13dc64bb868f12b93dbe1ba8373000d3db67b580a5031601827b3ca3113be27bc25d8a089ebb3d745148f6714552de6144828f058a2de27b5ceed1ed30b041444f678e2628327b2c69d0d3e28527b1c397072a1a5a7aecf631eba289a7b1c6fd0e0e282a73ec2d51c212fee73e8bfa9ec328a47afc69f142d3d763808a089eb728ac4f8852514153d267a489e89eb3281429289ea9eaf28947aac9ed0a4a281a7a9cd1f0d1d3d4650c83d713b93d3e7a78a250e02281a7a7c6ff0e2e28327a6ca250e06272a7a5c9ef0a4a282218cc6d70da20c643aa4f498a4a280a7a3c7190e2e27127a2ccc31446289c38e8a0a9e871a744a04f4192823cfe35088129e7b04ec09a83029e77095c1bd4f39826a02fa6ebc0e5198200f2148c19505a60a4244fc7431bae227a79bc0071075379e3a58de69e6b0d7c1d742218d2e1a4412482210bce09ea73ece7d139a1c0c5144ef180c23bb47784959830e2562799c51b097a12b2798c3bb18253cbe0c882909b6f05340a78db694df29bc1c64f2d8baa1672686c0eb1a193cae38f82bb1a5d3ca63938eda90a7013442986169e4f0dd429e86f89e4b25cc5118cd1141506d60da82a89c8714ec7214e098cce382232bc5a30caa195c0034f2386ae0bf2790c71114493c7e235813f04b6001a10ec21d04ce078a78dcf1b05493c761b0808105820d7c4a382a49e37168c330865f128d3c664e8871f14493c5e34c8691045a09ea78ac6530e6a1bda789c2c318e1224e00388929e230b0c7774f0f8e42023a652c1c100e2199c6524f0d8612))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3a689c72d1a254536511914d139545663298a669e0b06e4782515787ce10428aac8cf0551454e1b986f8a2171364885515197e233aa586c3d71619453e86989ce8e8321ec3a0514d92de268450389ed136e452e855894ca2932fc42a650a387ae11ec851514789b238b28a2c9c912c227044df897b085e264a8a1ca050e36272285fd0bf143944d60388007226945062f48a8a99a312fc2d98cd09d130d8c16682a2885f0f5c0d382b3016210bc5ef46618cc23a22638c1b9059e24e4638513f8e761ada89ec9ab136e172c4bc513b8cc2182289cc295134144de4e7898d13c2282c6db8972a26b00b42a8513385ba23d2898d05d02cd2a863a38aa0a25f273c1a189a4a25b119c235859aa2570b8c47a512988ca11845ca4a69a2420204534859ca24f00ac01685a0a24b1cf456d512386862c3a890c5a1126a166a88fc46508c2166a88ec2dd14e1446e3a285f1216544668868972a22f0c7c36a51158b662e6a889c487026542960d3863d161d2d7e5af89d9214a283a888c8cf0605443e35089baa21b1a844b5438193e228744f08973131a0e044d2510b85ca33021afc35d0de9044e138835f0225442602e805b0c711de6462890712861de263ec2e10e8e31f285dcbbf19a91a6e4d889c51336313c4c14691937642ec4e7424f8d361a44127827a88231044207843909254266841867b08f642645055081a10226da883c9c7133a313c4c24bcd935225e44d98bcd132144162f582db03e52d265a4854ca2070d1c67750ffa1fe29fa880c9ab1ce625e287fc08115c543f60388f04a17b42f450c89870b96276a87dc2cf17c90c8e36b84430645044e1d783a902260592587cb0f0dc143e65d082fa85ff285c84e889684e709cc17f4daf85c636ba87bc72d189543d680e86dea1e7063c6f950f180b6065c53650ef85ba43aa876c5eb05b635f2875cd751cba0a2c0cb809f00c139c62d88e709b0b202c6c28786a1d30cfc132838ca1cf11ec6b28682a1cb182c2bd50e387b2162a668c3d719a13c1e78380d0a1c30dc437a48838a4e153233bc67d11060e3a11ec23d0cee28f4091854c816702cc3b0414b8296152286fc1470a9942a627085f3215132262f78c88a0b7416c4f450dd9f8a269286dcff9137543662f58bd4a1af17ac55850d589b623a2869c6a1138d07ce0ca8e1b03ee07cc12581caa1a302546364c9585b63252867c96b133a43365d38bb71701418e1b99062a17f41c44f850af833637d2423c5a718de211c5e14c518b622bf234cc69918a21a4a844c8931c3b0d9470e50638e5a196c379482f800e20ba825c2e517c93d5e85f89f29df710f4249400d8e460032754c6db1ead36de2648db6873f1cec1cf4b49810a2d225b4c71d1df52c562668b148d9f173436742ff85fe3262593c5ab15f92ae618e8ea88e7f1cfc5938c551661227e3a1889f16d22ae27bbc65d0e5e1bc429d86f3027e02042d1808d04a618245b984371789003600690ae9b8b1c5c6e243a385820e8a51cc4bb14713b4e013906283ff1c047bb40f983fe03e26dbc7231da50e7e268839e9ac70f6c6b1423b8b4e08ea137c08704dd2d260068db6962b173458a46cf899a2d2217fc6cf05fd360602f8d809b4b16e46d250198b5a412a743c05f20310fb62de83ec9923001c63249318e023242174c2e91261392e29e8e869b8f12ec6e3439d873a392a66bc2e919ad41ce39a9072a043422481050cb85822d6a733c6a31ccd432623383e4809f08cc02741a98ebe1ddc51e81a90eb1431e0428087071d4316310857ca187149c0a38548835319040d4858ca18318fc51e4fe59fca267a65dc69b1976123a85fc9c10e1e279a1d1c1951fd20e8c0fb50bda17a16e42d88988a17b27742d9897ca1772694627898ca1731d2456650b7832a3fa270dc18f1c3542d639886b8a167137c8594e5589be3952859c2e50d7d42c6305867aa15f30dc1358db6a14f3f3c85350ad85ba36ba855c7d517030abc5c050a985ca1af2853c1090c0d42962dc8984a147292442c86829a1f138468750a197c62bf25fec33517f9419e378866320cd427e511863d14554276508863d142d3f2603d8fc8a137110431c5063805a01dc83150999306266c70089c4a12f001c0044dd785ba137c04f815d1bad4256114822b051d424e3988b5ca12305f404c828ca11f283c3508a1ca11b1a84515440181460b7426c8400a117137c6874a3987ae28e2838c9bb13c226344e790711349422638f8721140d408681089c49a8f065c6a3508786ca0d9c6b95085832e1602841c9b712f22e6c4d4508194321d8e4e589a1189e26221bbc1951f4508e603d8376823f0e1c1c48239023e1d8a0c8c1911fd141fe39b8b5c9d0f1cdc743507d85a640f2833c6f504b6419a83dcf2706e6250283cc785044a0cca83bc1310276038a70fc0071c3e204a83ac36506ce2502836d06d143541ce32d83650ded41c61eb8fe0a0df04242c0506d989e268a835c007102541a61b986f2a0cf0dd44a0423b94ae308c320858d047619f2832c8890fb2226a0f6c22f045607b2831c4930815418650584cb12e5417e5568ea09feb288c4e78ff51375417608881130515416e35089f0a0b31b5434686d6a0af0224042854e846b07e4179420185b225c20c2c185040208d282ac1130ac9414e70386d488ff206423f46478c8e) (ReplayFast.packedGroup 6 0x13dc59888910bae2a1c80e809d1b920aac16e80a9019a25cc4c689cf134a28ac0a783431eb627c457a84bf016212a43f5879b11120e3406887d903a20a6a066c4f7013a02a46e482dd0bae2a1c4488b31203a13ec67c8a01133227944b389c323aa419437140a98bae474c6bc409d8bae2a1c44884f7166240748e984b909b2135432a822908de409c26c84b9013a27444d389f312ea1ed45b3814f019a0a3a04ec4fb138613ec26c8b671332140c28284d509b212e404e8ed8800700c40a7879f0fb22ee40688e9107e635141f080a90766000a04ec34315661494444888d111e1e7c3ec87c717461dbc0078d071136256c47189631d22099c6d8877b0f2e1d8404e80b51ace1e02237d01d12e6263450589cf134a28ac7ad89f113c211bc0a782af006202c457a8c80845313542eb91d308d23b1c0ba822904623164718465589aa474c2eb8655045e3b1c23446558caa1acc72d46558bae1354543865516b12cc639c8b309aa71f1c4448d529123175c3a288909f870c0417d81371cd919561f2845b00fa19526afcd5f19ae3f0a8e7c9a90e0626ea374c6e10dd214bc8e751d7923227928eac9990686270a32ac6551e2d474e8e5818f1a9147464b289e7179227028e7c9f10e0627028e6ccd70529472e2eb9126a39301f413d4fcd86161b2214ecc6b11121f6414d829d1f9935e635b87451af2409a8e3c5f115611ffe515909f0dbd11563fd87ff0f06013422a821aa1cb18ec37c4d5390fe20ac1498cd50dbe13ec27780e70d3a1a844e689c71aa6471c1828d750d920f2c87251c785263354371833505f947164cd851f133131ae6358fc30dc1470e7e38060a3830b6c35d51bf816212fc45151bd8da61b543148c569d87183c76151bb8daa18a462a51b98f8e395a8dbc8050b0e371a8dac4d1227d46ce0cb8060a36343344d34e038c56306a588c3cf15a91ed626c8e0313e505463a38b10829713f40a5412188f6041c2a6812111ae05443da875f0c22097c34243218da61b441908c549deb013c6394eef8bbe1ae2225c44b0ad640b2225c2d10a3615ac77784d90f461bec392873d144a272c22588890f8e3bd4898ce1301461b347039077878a1292225c6e31b461b7c19a89b70c7631d4653831f08953bbe26c8eee98e3177c6384eefa152277416886bd0f4639942d286fb0e4a28647a88a251dde208c51c8a57066a42bc2c74eef85a242a44ee8dc70976286445180a71ddd3bd61638543007a277425d88a3014e2b8c0719077226109861c3838904c23bd28d5c13d0a7d0f1e0308add078d0b7e26b91ab05be00dc8d7c0a301c146b635089f6a3570b7c0518dba839709640e5500d84c20ce46e04db9a01a46ac6dc500d814a403414791ab831e20ea806d1a712ea46a44e891ab0236269c15789e300ba0c147038d75145626f46af89f321da403441d8a0114aa130c2e88a95031e1f5c86686fb0afa21ec3d2860b05de139c364411b814a0b1c063828d051615dc08d84a4a35746a44e891a712ea278c052805d09721344506814f235a46ac4d38377058e263c14582b90062381c6ba8a0119f228ac4de84fb0a9220d441e879f0ede03445fe8920a35746a426891ab235b016c02e86fb203a381c62b86d4a357134450689f3097246a44e891a712ea029402e8cf91bbe2fdc51584f71c0e1b54359828aa3530b5c67651a7a21600f46d9c0a505ba13646d980e494cb0ab40d38a651785469639d86d30da2143e2878e069cbb0a2c72e80a5046201826efc543140233e427d8bf6819b026450080cd1bbe228a5b6cb6d0d0e1b5a8d1c799199e045c56e41238246048414b51a1937626dc38c89a8a33f0abc4b8519d8d3e2842046cc8706e602328cdc5d517a946661b686f49b1f09b40d18d8f07193c3e6b98f0f1bed465e23a86c89f7b177c5cb47d593763ef43ea51959846457a8c9c78f096546462e7859a8d371a6c50241ef85b207ba603c735180d463e0bc81c2811b321c32e8375011945be0ba81ca94df04145375165835a16328b1c0bb22dd3ebe7d7899c9bcb053c4b145c38b8228842e18a108b83331c6f2898a8b7716ec5108a110b8227722ddc5bb22c6277a729c9b113360cdc4e245bb8b764592293c5271ca528ce1588a32a2a719948a943db87b20f6c52e84b0a31b0c1c3af51218ba244828c5c0710aa146261828f2a8cc3177c3305169a2d2276c2e08a0ea30f256c866897699e333c44e3516788f60f4c5c391670a9945b68b689db0b8e28628c2c07900fa29a46435183937208044e65181806e38f2704c1b91c1145fe8838a0e8b87170c4c4517d9422280c4b589851ef623844e34d7f809e35fa8bdc69f1ae50bae2f682ea836b0dcc0da4881829e220436451798d3a27c44b98cbf134945de0a28cee8d2b3f4c7038d7e881b17dc01c840c849315f434a8249021145d60cb857ca2e726ac4d98b27135945c64f38b271405305660a8804a2df0b14151516d8b5e16d44ee4201934641b45c08201131545ae01e80da831b06342be51698b5216d44ec5167828e3592810c2d91af93e6e8108f9aa2cb171c4ec51638b7a284a8b0ca230b7628528afca23131a2e6c4e7515d937e2654714897c96932d241f94f2d8b82170c4be41b7836e3cb23eaca0b134a27c44c689bb12e609b45c087d51b81456e7c6831b04460c02855c3372156)) (q (ReplayFast.packedGroup 6 0x1c016802700d2007441784d5000e007441785e90016150c0888fcb10de1c940908c030946360462b4121805a009c769840b0c4e3112005c01d105e001c08880091e6e08f4048863d000e044400e882f047a0244004800b0b4e0484835423d8bba449a005c8931e6e149436f88891776224c8718525000e035c3e6800b128e01c436f8d6311121f1c258858d14ba2432090c5430222001c01680270bd201a626a8410803b224c00381110012007404885b100d23cdc31e90a080d3001c0888009003a02442d8847b0a8614fc44980d7127a146c6e388230f8e308c41a854709ee24244378725187e1b4431d90b0803b001c00e87f90bbe449a00ec007005a01c400e85511e6d00760348031000e0444004802d2242204c2de847b1126035c3e6800b003a14944338121047a35141df8b8f111622346118ba304361a0c083854d04c6367a11ec5250b7a11ec402880b17722aac41b885d0dce041c10d8d410d0619ec3af823c82433af4402885680d3001c0888009005a448440985bd08f6224c06b87cd001644d479b852510ce04840348ebd07a620c442c880507da041c6b68e730436200a090c8930a4a001c01691210222002443386df000e044400488130b7a11ec44980d70f9a002c00e8889111622343e38c23174639cc10d8d410cf6041c2a381211c3e1d9445b882d0a0d044600387e9000e1fdc4178027005a04446fb855b011e3b5479b889307fe3a0475b88890f8e46fc20088288fef0ffc74080071126227c41487f719ba10bc8e580908fef17c43fb8f370ab6023c1ff8e81045237dc573c74509a20b6c35f489f800e0ffc01384008fef001c39687f71db621ba3fbc93d000e224c2ad808f07fe3a0406b86a120d6178c61e84d109b237dc48488290e36146c5fb455b800e21544a08a870bc63cfa2a0c4d502a1103e2f18ae687ff251c0388a7e8223136c44f40d78ab6035c41482dd07fe035e06b9097000e12e42ad8893005a009c26184bf105e227c6fb40d79126035c417811109860ffe41484b9000e009c4a391ae8223035c4178893098620a416e855a81af19b42ad84b9000e00b4013811101ae1ac42078411227e0f247a040d78ab6001c8a088850972001c016802701ae0ffc3fb8e070f310ffe2ad8111112637dc25f82dd1051035e25c855b1a1202443368111192a3374003914110261adc4498f370a8218f406b8df7097e20a407f8d0f1f82023a06bc50b20660ffc25280d7073d04462ad88ed0222023c7688f408223001c2ad894700e20444486ca7f10f10446003855b11da204c47c809109721af42f98cdd055a09b40d38111105224348018f36921b156c4558df7097e224a088c37d0ab612e40038027128e038c07081410222059c4558f3716021c341a187d90fde0e3244fc5ef1c090376050815d01b9156e25c8d73000e243444984c51052009c0169031128e227c20580a30ab6037248ac7990a1608cc667489f800e0f246e747f7890e24521e3c07300ee01d438487151e6e21bc3158b9086470f24016807300ee01d40138323099e142c49e840f0816129444985a50ba617942f685e908da468c44f8091001233746b98f37011e3df4136852f0c7a309475043239c0601dc0398075079200246fb8029210a0c8c02e805f0c6a0f1c60c85810b4a17b42f4809119ba35cc42a87e50e3a243404787f705761ab44348a4b189e1b5c43c828100310c8e84280770792124c20e86210b020c8c85350858792315c31b9084a31b001c38487070dfa45be0478df7030221ba83dc69d1ae5419616d87969ef3471c7bc502987ae2f8c44a5013a2de07da1f0c9f1203a0f82767c6f10de614ec83d4e918a323efa72dca5d0b1d09ee34c827b1e2d38d619a90ae9c631a844ff4e259c4a2b526e4c039082535e638789ad052a1f6444484a89aa70b3c6604d279c6a0182683c51b1331338e693888c990346dc6684c5984da16c423d8031029e153c41a88370f8a2ee46118baf07e616247384b7b8c7a16c43b4c76915f909ee247805f04f5240637186df19aa0cd431d8c7512012cc68df896a964b0c248c64aa39456147c4ff479796f622448e990271a26224467c87971b923b3c2eb86b90df612e45bd8d13013a22448e98a8715460f84592902887c30f844b94b258bae2a1c448809d1a262dec6e484b90d721bec76787971546474c5928549166222243e386a1096225ac058899c966312a48ea8b311d6e3162592d1d30bae2a1c4188aab0d424052551c9f31382265c8e88b25154531660a7895c9663273c4b089931aa62e9a41dc9c5133625a45c089b087c3273c1f089a4813b02743dac2c70f2f175c3cb802b12711e5e0158df48cab338c515446f8caa279a015c1bf0055027604e85d71562136404e82db16f6474c23790dc8f031a844d2446f8bae2a1c8e98891013a43dc16d8b7b204e0b6c5b8803b12b219543c0846f139e13ec4e1478192e613ec4b3465593e213ec4f2446f845220ea1f0ca2b1eb60742133c9ad0453419455941d1a0ca2a8a04ec4f71122474c2eb8a8716620274689872d187a194c76a82ab05ba12e405481d1138a266c4b489e70452209c3c68b811362404c56c8a671e2e0dc422e853e84532e9c28c915883a313ec8d640cd86821dda054c973131a282c4e789a513fe27844f8814f237e00c40588de0813b) (q (ReplayFast.packedGroup 6 0x1b4c36a863718a93df631b91749da714ec7694f4385ba137c5684f4188d614fa79fc5e30ee13cee013814f09ca153279bc87b0d91232e29280a71195100e2f581f3198215fc201803a9e1f0eac1d8824d04f939ce7398efb97ce3042769c53d000d3aee57e8bbd1c9911d623a838e9bbf1af435d85ef0ea5026e38d84bf1bbd024e06880d30126026a753c73b21153a06098812f055118d603d863494b329645e14e678c0611943034e258c06182421b841c923312b4259851b1231339e1b48ce69c3f09b42df81da9c33136416e91ae9c1301ec03e8378805b09b42e58c370c1600b2691cd231b8d143e601850f0a2138160538a7e9c07278435089d89bef38c44fb437b86020bec09b837a9ba318f47264dcf91123ada6cfcbf116550c5e3318006804f1c8c23d802684e70c5c39e82728fff1ffc50e4d81858e386c0ca8d81017a00626c0c2c7003201e409d81c51be935ce82e81649adb082c1804b238e662c8a175c07307920baa68ece6713de25c426189de824b34744b880731bda063c4ef85d30249347668e85d31ccd355e70a8d218afa15ec0cb83cb00c134760398e67031e0492687cc551805337600381c3201d32ce1188198995317546be490d8cba24342a8407f80fa197c03f4639846218e2648c85f0d01322e7a48a168027004c462435b86b60bea148c05d00b60c9c04f82910c71319651489ef024227f25dac0770c4e2ed262fc73d15992ed603b843f182601cc0d9818702f617fc5da8f8e988b0b4c1448075830e01ce039807480ef0b4c6768eed238501d603b8075000d3106514897113fa268c4dc89ef0a5e322c6694c3f89c6129254fcfd705d9176e0dc85db153d30d62f884d91d4e00ec80981f4985b14bc4ff4c25936a27244cf8b8112d92e7e4b585bf12b52e3e50185bf13052d164fb85bf13012b9650a85bf13192a365df88a694a305d40e14947914e250654488b68fcf14bc3f388a6927b0dcc1ba8e09000d24361c88608921317b481049018042008c14c88ea913f1b7c12386e2912712f42a448858bd642d243ccae5000d21be2e58ae110162ebc65983f090cf14bc48045598bd223b41e491411cfe104c2ac8c350949215639786b6905f0dd400345118daa144465447e993d2271c86789b2864708e4379846b0de905a6709858506461fa40b4881398ae127475a416985ae2dc401c80910daa1b5c3588a47014a455c03d80fb02d204723f4c28b014a3aea384c2d7156918d603e837a878f0b1c14540d7897e2fda048c7090fca1b9c18f809115ba18d40528e5d00ae1acc2bc84a481231fa438487e5063e204c048882f01ae0184052820b1bdd035e37383c7087e10f406b803906421ac4209482f8fca20b65238627014a2e7a048c6e7063e1acc04848138dce1c243f287390e4a1cf439d831f1d46204c048482992da28645028b9313b5204e1808137058e39fc35886b31f860dec79d807d1df616747568e790ff3393c25247e98e1218a43f24709863e38641018c568dcf0c7c36986d51c32089c62b43c7863e384a191c07700ea01cc0054111863e0442190c31f05120a2c5d081bd814a044674a8ea281af0c7c16d80918c4e3972047c0a5148d01c618f8a8c805b30b46ab8d44804f053c264854e800f009c79b8007005a023c8c58090804f002c6b9918d001635cc7a183c7011e0244003802d004e18ec0de4027801635cc0138cdd0576035c4348aab128e001c038811081af009c66e800b1ae6035c003869f17da41ac191882e82231b8419a8343055221e2047c007128e01c43fc88790dce001c0058d73004e3374088808f057616dc06b83211e6e1c2435688691556224c45387e8885300c421447f9801635cc0138cdd0222023c15d85b701ae0c8479b87090d5a21a452581a716011fde15a8d1c8643002c6b980071b9e002c6b983211e851f360d3887114ae16dc2c643218642009c66e800b1ae616dc06b8ebf011e0aec35688690b0e001c191882f127a2bfc3948df71b8e224a190c321078f04440474321801635cc003837d0e2a1c7c787886f212e142c1e340698b6a309c6024027800e01a48358195004e337c437427f845a09fa11ec23d06411d6e0ca90c48dcf0cd4154455b8e3a2a4a088c007001635cc42a8f4280d3002c8bd4027a0f6002e00381110012002c03480271e6d08f652891ba80d3002c0038111001201a404787230e3237dc4378c91234901a600580070222002442a89410e2e307c6fb40278e161c3437f916e8017001c0058df7004e21bc63291a4804f08f479b8069011e251c87f8e810686001c0888009005a1b040138cdd055a3f2c3738e250ab51b9e7e5894721fe3a04034808f0d82009c66e823d1e6e0d0c4498007022200242d285d10bd2024462f882e804f01a40888007004e0b6c87e85eb1109156e85280908a0f069c587423d801637dc268800b1bee1cbc003823d23821fe211ec007128e01c411e890c882318ec37843ff968a2eba11ec893001637dc397823d01621e8c41443bf9882164211ed1350122069c034808f055a001c08880090b66224c136800b1bee1cbc06b823d0f1e12c428c82990fb61f6461187ef0dea1bc419a863b071a1a0c0a08dd0847b069c156875a80d301a40058e331bed048645b852f1a4101a600584d11bed00762978c0e8017007441785430222) (ReplayFast.packedGroup 6 0x27844f88a23003a28ac2868737092115ce4f88a23143a16bc65a80a10a1a134c2528573079201cc4f084c107ae2a9405380690556386a552c0a109a6143425283bb02ba037406f802f05562a941f851d993fe282c28d89f08fff2a8c3ff51cb9456137450e51c38a362fdc3e3883523763dd44f051bb8a3611ec722854d09f63f728aec9fb140227e44ea8b7b13c9403e4d78be312be13ec807512f944628ac50e89ff13c225cc4f88ff1898600727c3c6df1fe23e1a87eca1d13fe427c4f08ebb13e14296004896ea047260485289f89bab057c6ea4beb9c9a0f5c5f54ff7a25e28aa7f2c9eb0b6625fa005c7311c3a1bc437a866306ce002a7eeca0b139e053c4b94fc18e622a6a1c0c381139d3dd64eb89d512c626544df84fb1c0312fc8074de9934a26346c0c9f112e610bc4f04bf79fca3f742588b2b0162258a43cc94506ea21e238cc9ed0e32124a490c9190fb21f1c7ef8b2b184924665b3896112f60acc4c944938926265a44cc9b1133627144b490cd13cd124e4f889eb135a25fc70089c08237046c31190ed1b02124c6ba889900e6063c8798c751eea072246fc9dd13ae274c4b189bf17ee265244cc6650cc617fc005837105f51a6e3978ead06e20dbc43c44939b0243b408d849320761ac416b8623064610748dd80730de61bc4304813f040d124e6f48d8121da385431086190c16100c15582d7092622647c08073031e3884182914d11be1a6c3f7885d10fe1b2423791451f8224644da896d140a3fdc4904fc1a2ba26aa48cc3d7123243f47e0491989f611ec59d89808d371f643e3869b20463f7c61284bb07ae24628ddc6650bfe07248d3c0732133063c0bd48999132046a756c72f0dea1bcc67ac6651da5124e08d849309b62152249c40305ae43b46f48d810236188c30c849319ea08e426a80391d5933d630c86230236360420182d7092643b46f48039234e45043598cf52131469e8768de90072046c37a8f0321331acc756449389261174818c2391e0537a670a90ad234d3606163903b0807386c039411b8c46046c6ba90ef08060b1c5c5903b1b01375e29789970686270259dc5b3186d100e08d86231aea100c039820b031e320c7ba837a880746a470a411b9c2a46a470a86210c32100c163811b207613443a986b888073d346dc860b1abe100c3a98ccb2282469c85e8b3b1d524534444888b0c7a1f64611909920452cee50c89b513f2261c4b689c9140a09b480944039e9a36e4052850d09a215642018dd7094a15cc35e82ab228a2cec4da8de9133e27ac4b689db0986433259dcd5f16762224370863d20612cee85e87d9177642047ef8b3b2045100e16d81950806137c660517b945626ec4d289f1131a2edc4b950ff876245ec1d54be3a1fe26aa26ec63d141627c44f08be318a104660b084dd0ac1044608c8c5704460442125c2a1049607ea8dbc51b13f52436472890ca3630ca45da86d2a35f1974779517b849a3bfa68dc0a30f9e0b546398d1b18ad15a65da919a8923158c2b4853b092100268bd8009234610028d2cdb300c1468e051844b946e01ca200c03d0801002626c917b08960b4435e80a3232600240c78a370bf1464e0518f94a31b1cbc4fd84fb140d45ee8568ffb144629d6270913109c21e8a225c44b09be29d439d917a8897112c503518b86620a2a225c2dd226627b426c8e6515a200f44fd8a110896100266ec65d19263ddc600912120660dbc66e853f08c629aa8bdc2dd15a240b28bbc13f14d145be0518e22a2af13546ef46998be20b8452d874704f2135461a807d0d3144d60a6854c87372dac1cd8f129a0f266c68389969ccb13641728e649c730ec41d481311c713bbe1678e64946f0b6c51b4c9985ca3bba139c54d17e22e9a036c72500da32641ae844104e5448e12b81c8887718f48914115822a058e098843a822b10ec08a8162a24f198c3328006a243324c32e8c01027e14fc191882508ce2e521cfc73909a20e7c35d50ff92be13244d850fd898625a2867c3d71c1a2caa859c4c318151ce639c8eda98a7314c00350b18c36180a850c4f71695425e4be897f1656261a842c9bd12ea46c44e8507b86962952835c9c3067a26ba819c6f3027e1bc232dc0070a7e196c5334f579eae474278ac13f0de537a64f5852f13f133366f489f695030964125869283cf1cc40f341bd863e06f402b41158876017408a8a80822701e40894af385462bcc0978d728d170d8c1508ccd1da61bdc78a8659126a07140ac8175075e3dac34585090ac9333657b8ccd20e53cd61388f3483f72d7472581faa06328944db89fb13da14bc6d146d98a161b62786c33906760c1c7865021893a1b5a809c33d158e370668f8dc08edb1db4013500f8a362fda6b3c54922ee151a3d4cd030fd107ee29d800681eb0bbc1768d6701ea1ea43d5876103f61d92801c73b0465338e6718da28467469468782330a212ede05882b3174e2edc68c4fd78e7642ca5decbbd178538be1e78fd683ef0b6c0ca919b03ee08b40ca8e2e9ce7172c7394de59bca26fa7ebc63b15a93f2e853911f1c752fde3918bf69f8325a441d899b0fba02c48c94ccf827e14fa3adc5eb0eb501661eb8058999717ac5cb47df85ae1f7a62ac0b1199646fa584cb090d5918de31b832f06622b7462a46378e5218da62acc55199d28ee51d88a68c6f)))) (q (q (ReplayFast.packedGroup 6 0x23bc4d48bf91b4a2224443888b17761eb46118d41179a325c4bc908304da40643088683135a11cc2a290e309da13bc20b8815009a03a43b34bcd9362257c25f89ac816726f47fc89bb016626c43bdc9b5136e18f40c0877b150b1cec1cf477b936a3a9c5388bcc81673fe44dd8ed1137a147c4da89b70c7a1c2c36f888917761f644d989a90166257c54289ad22e6226c7708990816726cc4db89b51ff226ec4de851f0c7a1c2c36f88891776222c611888d17463e5427e89a90b4e35043e388ad125623bc64b8979210609b480c8dbf0c221a0c4d68cef0ef6228c87180b29f2b26a44da89bd0c7a169c3858d41115a24ac47785490a8e053c0a6814708e6257c6b28c970cfa25e4308901919dd3c2e392850e97b32f644dd4f039e06178c618c4d918613c0e4db82e3136a30a44768ecf937a1c2c4d589ad097600744d74e2b8e72443a64bc9a9137a2fe453889b1135e26d439c8da511121f1c4d68dc7215226aa538c9a9136a446c4db8a71137a2fe431e8e2b13763a9c39d8fd718d6325c2f58889177645ca538c2e514e138f62d88eba9c57442c7fc4dd5935e26d44db89790b6609b431e8bf906fa36944458c230d06207423685e900de13541e48dc89b4b147c7c34d8f82c20b2c1d74ce38e4a443a542c9b70c7a2fe44bc85bf04da0df445688ef0dbe2224445888d111e2eec6118ba30ede4064841868302961a3c3089102859309e439a836315ee0b24542812f1e150b261b182c90751337e66f8cb5831e01ca63fc67d0d02171c23e4c67868e319a62cc645068a1b82629c525135930563948879128a301676986f497f30df48e78bf90e1a2f6639c89b6915722ac29f4b858e4a1bca59dca0b08f6288a563cbad004e260a537c2ad1b1d06a65c281a884c30ae41304a5d89763052486c72321cd20963918a6e81532464054471986fa1c6226ec4dd14550a76149829c903b1c8c88047cd8db643d2061d0bd018509ce25f827288771c3421d470f8e1e404a2b1c70f19c5056e391815a8ab73e647ec409b8452026a034c4c100d112ae14991cc8923476c7a2444d8cba24321edc70f158d0a46263855a846f197430040c3930e25b44ed8a19018627220dac2b91c55056e15c8c58821f288c4c689cf0186278206fc973131a2c544f040a18c42186408d8a27143a27c40508973021e056c65a8f8923b6269430c8621196a1bec70a862301be387476940df8a1a32d40af86fb0ac61594267846d13c2369406f898c82b7043c31089f10236289c0508973098a27fc30c8a23143a3854311860b036a21c44348c2315563744515858702b6269415b8cbf016201a428c84b313c208dc4e7873705221f34175898c852318ec37b8335089908de1e7823682b7188430c8a23143a27fc08d8a2713e2188c70a80a1036a21a45558dd1145621c4611810f12e61314305815b09623014259851913c20f3c83f89cf046f0f2417584cf131a00e463f8b3a82b718844f880a10236289c50e86231c2a186451181b510ea1dbc4348aab02b60cd46ff8363139e188430c8a231c2a02940398377031e26348c4828e836b27c45138973098a16bc6c887d301be273a0adc0a70c4227c408d8a27014225cc30c8a23143a16bc0ad8d91158a273a0adc62113e202844b980af014e046c51384c513fe2874541810f0a86186451185af12a6245c305886b10e221a43d68c2314ae2aac6e88a2b036a19ec33e823715fa162c255815a846f08dc1328ed320fe273a0adc7671036056a0daca1d1506150c4a989170c7619048728ecf0ece1464769873710362cac4e7815b167606d44c6415b88fa108421584ec821f18844f8811b144e02844b984c513fe18645118a1d0b5e254c48b88d51c2a03f43058f45141647640878757139e3f7415e8d91103a21c4434887509f2308c55585870ede1ffc54188a3015e35945ec867c821f18848ec8a0b0c32046c7a289f1144e02844b984c513fe288c50e8e150c46043c4348aab0b0e1ffc4518cbf014e2bdc4d2410f944e16bc3e980df814a3e7a050c6210c32288c08d8a27143a16bc4ff8e1509223d1450591d91f222094087815b01421ab415a8290814327c450e895311aa21a42c388c71506228c7df83d9014e29744398ba310e22b842d780a109ae0f248c08e3d01be12944c6802f055613dc3e681e10cea151a087c8250526188408d8a2709223e448ec8a0b0c323d144ff89f1144628742d7895311aa38544e782b10d5a21a45258587118e3efc1ed8e7b0142135c1e484a5009e043c554cd6d00e5209631089a50922046c30c862118a61d5c3058e151e8a282c5138f911baa419c0508aa90c761bcc1b683750a7e118c412860902ee3e52554ca23144e28742d78377139e26348af82bb155137565118a27143a16bc84f87ff1116308c050837722bd314e310811b144e12447c886191e8a27c44ff8a1d144638540ad82cb0142314c515909f0242137405384d701bd314e1b185731baa3c0c6294dd58ae60d8c1658c530cc6118c30482a102f201ca629c2cb18a515ce03e80790a7e454a248c621143a046c51386191c2a15cc6ea849083f71cdc0fd51db8df607ec7c44dd593e212e42608aa513c11246269849083f725140fd429185222632248ce150c4218644ff862309222a96050850d07921292248c15d09221bec2868dd48923) (q (ReplayFast.packedGroup 6 0x1cd481b4ac7977e2cfa540c63b024126f605184d91a2236cc3a28e22935f3b4c37b495f8ca6173c6a1873516aa2a045284135826a03da4a0c939054123d629a83470dc523be16888f4874b118c66740b3804e21bc41b400381660e94001839f9cca033e8998400800702cc00182d7019e224447791a1073d23be80180ce873f0e9400182d7019e02cc4dd8ff90ba2134442a89bd0ab226ac4af8991135e26b47d084c3073d148e2688285032e15e41e6cc330949099e65a857c819f000c16b89a9074a264405980cf136e1ce48e990da819f257c4d880cf11de26b2001c95f074a264406780b30f2e26dc1e689b1000626b4133852291df38044d7426781662ffc68290da800702cc47c89ab0f2e26dc1e689b108f62f8c4af83a51322033c37d800312f2177c4d688ef137a099c6ad8525135220d4418873d0f8e2aac4dd8ceb112e0f3c64248ef819e02cc7418523935e38044d44003816623e41e68be313621e5c4db895f074a264400187250e6226ec4d4900f1359000e1d28991039a1bec05988f913561e5c4db89b108f6033c4de80030e7a436c2e88e1b1c4e26b41e78d5b0a4a4542001c9bd13220acc2e589b108f602cc2c288ad11de26a46af82290d1e2f9400187ee879b02cc2688ad1079a1aea1d2c941093e02cc16388f9017600ec4af89410f2e033c145828d045e0e9425c84d108722b1c2ef8fbd1e262dac1cd8522958f26ac4db89b108f605f411783bb12f244f40cc8d450796203c4058eed0f9620dc56389a8874b0b1c146828b045e3a4c5688439033102ee16388f91cca136468880a32326384c01e80e1045e36cc5f080bb00c20e940b3873b1efd250616380b3163e136468880a31282129221cc2c7037e10e258fc4550165254615c8bae928301cc24e802b05160a341d086cd031634fa22ac2c7005610e61508e7514fd033e22a84d1019e2bb439d89bb0166031c2e88ff8879b1cec86d40cf88aa1344067873b13760f342ac8ff8879b26b44c88455019e1d2405984d11d261cbc4de86fb135610044af8fa1098626bc1cfc94110cd033e4c880b308aa134453e89b709ee2c7c35b8a950d7626ac2d285df055625e42008e3312be26a401889ad1f42130c1e684a5013202941cf80cf026626ec8d087a108da25445e543cd879a017421c813288ab11544db809d016511564d88c17137a349422a84f9135d099e4de89b1016639941334d2589fa26ba629c5cb186d305e05989b1135e13ec4dd87251d7e4482538c4d51a11115622a89a914e226ec39e90a094e326c427d89ae903b0b5c47c445588aa26ac40e89b112be02cc47c89ad04520b1c4c8481da26602ca22ac9b10e1611ec5f28c5308aa136440e8d25182e29c2692c0b30e1622b449588ef136a26cc16e8ad0903b0fa44d8866d01661154732913d18a61c2c23d8979186e182c13684d917ca0df436d84f7115a24ac477883d0ede34941688d1115a21d4c4d989b50dae0d1c0a38305071511566298be513620fa41be866d0166257c01d8be308aa177c4d6822913220b3c330c6611e09115623d83e90e1619b4456892b11de25e489e881d186e00c43228d79107a203c53883f3136a11546514d79857209b40a7876f11c23b14363831098a726c423d870b10c62e8c60b8d7912be053c629854c9af30fa44d880b31cca136401e8d2505a2314c2a6814117c134960598e650801305e4d884bb13592f961f4866d136202cc294864317ca349489e881d136621645558c17132235e425c8be305a22b426bccebd1359349632183e90b7a207442c89ad09763af25f2c9b10a5211ec1f4870b016639944af8be3135a053c75e8eaa94e314ac86f49b58b7a11ec6b2890d0d0a19143c18ec290df0ae40188ae110de34945d6477b89be1e8a059c0b3136a29c44bc8be50ef62b4c1668d6f136223b44db8f0312be35e44d54aeb8bd22d023bdc0b30ef62bac39789bd0df6134453d89b714e226d42ac89ab007a26bc4d683d70a5e37447f8888912be1f1c70c80a7096d338e43c8eac95d71dec5758be494f7178c53d477b93522f94059877b0bc6338c063477b936e26c46d28a7113561dec5f28979016626d46ea89bd135a12ec1eb89af1902231c4af87c71a2220d43928e4509f626ea6d2cbe5016613542f480c697cb29c405989b517ca38ac6d284d511da0f242f48e7f1b3936964bc8da5132138ae5388979132226d405984d10ab236926bcc9ad190226ba5f2c99114e225e405989b50bc635e476a8c3d135613645f289ac9af329c44bc89911c561d1c4d482ad0e8a26c46af89bd136a069c6bc4e2b816626d45388979132245046d2c9ad135610045f2c42f12bd29c616d8da5016626d447689ab17ca1bec4d68a710e5a1d1c3a289bd1abe28e44d84a71816626b45f286fb11da26ac4da8da5132226dc71589b10e5e1d2453889bd12be18f463591b9111138ae2a189b717ca1bec05988ed1356369425d8e2b110a1c944d7910b238538ae4db8ecf13692f965f280b29b4b02cc2f58d5319c702cc08d84970af5325e27d8bd897f32fc46e34bf58e5e0e7a5ecc51b17ea371a059c9b30166338c4d9910f179b46f477a8c028ef71c6c3918bd88a8b0b3c7bc40b3936638ac05989ae84cf099c4af40b39ff226ec76889bd136a3fe44dd80b30ef626c428f89b70c7a26cc2d388ad1256) (ReplayFast.packedGroup 6 0x27cc25c8f77145538761dd84a4862f1cdc70e83169f4b1cdc53e8c170cce421a7d0c7370cba305a18bc737182e392c18b4a3f9226234451f4f9f8c9e180a7cccc9300163e5689691769e8f27b438b89e69d131bcc744866323553c2e5028717143133061708cc09e07270c6b789989c271c5c37f8dd792ae045449f4c179c3a305a0d4c14b015606a2488c4d7122131760e08fad0545231e1a188a68c931b7c46386e0868b4064324834518b936e682d8ccd0a5e38c26aad02719161a845514c478bd22d0616b840291b325bc4e589a1170227b2463cdd723a9141e4bd8993139235542834655a00e1802287c10900fa38ea1ecc98912de26845db89ec82d3143c32a816907b212262f483a90c422d021ecc65502d217a426a83c911da36e473f88770826311c24491b286570f246cd41698caa05a419587df20550cae32a81691d9605a4287865522660f620b4d02b0caa13541958f0b143e143c39c80911f4a05a41828ffe87b325d44f989a713a2283467c809b1c260244515432b9e16195428782c722ae3c2c50b865509aa263c4e88739144a09b404880030a1e3e944f982c7143e1954506895711b2246c35d913119f201cc4ba8a0102da12fc0a782b91d9e052c2a68d8d08e600443f7868f1e1a2382008c4bf0b5a1f143e38bbb118e228c1ec80ab073a00441954ecf897e20d441e87c70ede231c00b88a3201a410232ac98f0a1e19547818ecf1e173b448154ecf92ea278c5068f4713e6287c2dc8ecf1ade28946408a009e0719544ba850f141a278c4f984bb13a2053c7818a2b203a3c2c7a38a1f1eef325c5004f478ba236e46ab4f0ba0563c0e4e8865512ea143c50689e3131e1ce45128cdf142e33e46db46558caa100277acef51f49367e781901c8cab00f42878b731b1e136454e86550ba240aa32acd110e8e289426c8a9d0df6143c50689e313e612ec50f8cf90caa367c5e04f038e723e92549ca0d144a3e945494ef7829e0ae40684ef59a0a3d3a287c98f0a1e278c7558a250e8a22442688a1f0b722bb477a4eab80e63bdc7558a171e06063c2be85810d62127c77e4f039d56285c6dc8e149def1344576850f13c63aac50b84d1152a287c4c785cb1deb3b3c20089749d9f27cc26189f3134e02c41eb81a71c1d3b1639d8afe9d571a848018a2a8a1f3aac287873b2055143e755850f20553ab6039820b0f0a35b2755ceab02362baa755ce85142e136c2ee913f21193a1626d85589b4b180c303846508392d8e350898486f73694341425785f63f0c1bd82570b390dae17d836b06d2001a1d8c74516c50ea68a088ed05ae1d4a1cec0af015628fa0b2c73d05ae0ca41d483b102620e740b24e5980fa0f926f0cde116a124f649e8f129c2725d425f90849bc30f2403981750afd08f650589e1134a47644b98fdd0479033605882af0199368625d91ba952f172c2cd859d079e066c54b4d8f85a22b7a684c2e315bd319e5678a16952f0fcc54b8bae978f1c9435b40d78a36035a544cc6715122f1a67ac5cb04d218545c64ce389862eda60fcde1116d2bce62b804f045a38e256ec0af11850d865798add06c235ca602c4c3116d2fd6264851b020e36825b9c2dd09b236cc8b7415b8992056a58ad09f14390eae2e8857a859711ec498422b86c60b2c0b08d8f075608ac77b82a095bb0ca487f828892230b544884a7d8e6e3a14602484990923e5a45dc69d0d3e273c66f89c690ab146c4e148498d823d3408a8f468f0314b429887868e5f21246e846cf87ae130c675455598ae0cbc2aa469b962a22ec367455598ae065c1478c57032e145456e84a30b010dbe76990e1000d096e0cd8550847b11ec1394239975e39643e141b58e7608f20b1c10b026904560da872f022a422c26886bb05c621542f48a9514f61a6c756811b06462dcc0b14115983e06d426888550bd21cbc54a8a7b0d363ab4671811b04722dcc76981148467190486041639da6058c00341b5836a33d411981b509a21cbc37a825b157e0c5c0b1c07b02c508ce0da8cf500163c2c34d872f09a221542d28e131a1206d431d8a7d0006338c35089cf134a28744c68a59189d06d653e81b50e5e13445768f0b0f0106d60da872f09a21aec16d885515da4474719836f14fa08cc7bb80030bf2276c4f589c912da130c2aa90cc846716142fc87390d4242fa0dacead0e5e13445768a7d0d4206d411989a4836b1cbc26888550bba29f435081b5046628720dac72f223a2d8c35081b517ea288a0dac72f09a238cc57688550b4a1aec16d85dd223a0aac35086f11da6094c89183351d56069c73187db15c208cc4e78973036a05f40bd80729d571cbc26886bb05b62f344c6436f8de61bc41b78ed29c87390c8199069000d29f634d8f0b142a134471989c714fa284439786bb05b62614576899d223a25ac001808b0fde1f645c089e894fb1cbc26886bb05b62614576899d223a25ac53e8b63141e276421789e89a5f0ae46974e2b8a32002a13ec15907560ebc192827c9c27136c2f9885495d3177c57448db91b601cc74e820b225240d40038f3d181137565cd8da597ce39326bcce892126015423591aa8d7f1d1426886be993f0d1c64f4d5b8b1e09142c54d25858a3842618c7471a2230c42f88400990b1ccc6248c179da61bc25f2c335209222da5f1cb0b17d92f2e0188d2c963f))) (q (ReplayFast.packedGroup 6 0x232401489530e72252c31e85b31b962164555885d17762cb45e1819b124e32e46fa41d9926e04544ab802912a601fc49d806300ca0104033803f0086232439c894b0c7a16cc043808906f61c34388402980c601940208067007e010c03f88c90052252c2d9893703b2181426d86a10ab2250a302c94b127e24ec7098087010a022427d851b0c0a22fa0ecc9370052252c709806300ca0104033803f008601fc46485b3010a24cc389893f03b2325c49d471380c601940208067007e010c4648087011204544ab863d06f624ea302c60b0c1a2bac4a141d98f9224ca065c63d06f500a6014892f08a60104021806300ca019c01f8604805307341be802905560ae4156891f124e322401e89bc8053137c06590c7209e0c141858335125600a4493834312ae045439686f50de632b47a04029971637d457181750051032e03180650082019c01f804300fe232404380830fde1f1406585a50b7216b4499894309aa103c063817d124e069c0ec40cb8f8a1e7c03180650082019c01f804300fe23240438083010a35740f0817d0336069c49382c714fe0a3405380990196403a343c9530e72252a2a5c5d314e237843438c1889bf1c6c3818dd687571c343918dd681ab0c1419490c7125d01fe03f80d512a6152c26f871307561c52500ceed0a1241da36ec4bd126d0eae043808905ae2b3c36e90b90d7a252c25c8809106a20dc5dc8c230d0a182c3068943188e0eac1dd8dea901312e449f89571fb6149449b471389be01fc404894f21721c4a404c0d51ff1137e06a895309be1c5634e894e89bf03544a9806700ca018c021803f0082181426f80d512a601fc36e894b127e24bc0e68715126600f43e48b73123e02cc27d893a8e2b1b7437e471381aa254c03f86dd129616fc2e5894312661bf66f0865d09111b76033806500c6010c01f804123a61816350877889bf24bc03f88911296137c30285bf0b96250c742893289bf0aac15c86bd09be247a302c891129624bc03f80d50a96254c36e90c7209e0c141858335125615be64180728a97254c2a5892f10921c5438d894f112224fa2a5c6fb159a253c38986fd1a7510ce30c8d9b0c9a18142198bc516b1035606a894300fe18842a585550fc9152e8628f7d0c4215ec853843318ae3f4a270c6210af643140488fca81ab03544a584e10a9624bc38f87230e1a375c4a7454b89c203544a58ed1129e1c743828d3a89c301fc0e6869f129e3b44497854b05560ae450086bd123e13842b7454b8d3e253c768892f01aa252c2df9003127e1b7486383050a9624ea36ec07f010e020c3f787f10f8a308c0f088091b95152e048892b010e0214044854b0c161a1442e88650f8a1dbc6ae838d02fa0cdc548454b812224ac04280890dae1b4c27b872502d2147c19e854b1b6a413a33fc4350c0d035639c859480ff01fc662894f200601fc06a81cd0bba15be01e8ed1125e0ae433f407f8082010c031806500ce00fc03f856f0ef10356020804300c60194033803f00fe1de40e68cc5129e1774499803d01aa1b742b74a919716249a3e4c93f097624da36ec4b90e12400c49f84c90cff2dcc48f40d5998a253c2ee89330bae252c020804300c60194033803f00fe1de42d280870106022406a819b03c21f2457087c517461fc442e867f12a618343428b8d10923b5c49f467f810e02147688bcd125e1bec392873b071a372c7ed86dd02d10356662894f0bba24cc2eb894b0082010c031806500ce00fc03f87790b4a021c041808901aa1f243e28a9110ba0fcc1e785a30c7619fc6e5860d154f1bec5e6895281ab33144a780410086018c0328067007e01fc3bc85a5039a35742d285dd02fa175c4a580d5051a1ac45e6856f8d42254a06ac93302fa03540438083010a022404c8f1b1bd60fcc2b783cf0b46100431d891f0cfe2a9c0694f1b8132020c042880f0f22034c80740d5810e020c0428089171637d41638a7f060a0cd409d828d014e3c6c1e783f3101e1e443b780d1070a247c49780d507422a6a69dc9571f4224fa662c0410086018c0328067007e01fc5a6c69f0ef11c460c0892e8b33131480745958d3e253a03fc07f0ba2253c2e989330b9e16942ca90070b3116562e8894f057e165448f45999296253c043808301121c444388c2315c2202c0f08d5d07ea066c0be83bb0aa234ec2c08f891699165603f85d1129e0aac15d82b5125e249c662802b1e3501fe2cc8fd90b2a0f3c2e989330b9e174403f894b129e16940418089200e0fcc40588710e220aac15f8efd201f028c48f471197da1bec3888aff12a5401e2608e989ff31a744a9407f87ca1184472807e9fb343cc0394fd793f62fa44f64f7793fe2fa44f84d8584060c02500c73b0d7105a6500816909a22ac45008d850e763f640b44d85940213448e08168940305a47bb8e9302d2280450b8bd58bd62a4e08d8bd49403287c7eb8a2502d207342d3908d16e23b444f189f307ae2894506847b0976274448d8957140233e45498dc717de051c0a788230c8218fc6c24fd98bd640aa7ebc169238e3dde0b48f770bbe135426c803b05b625664ac80729eef3ddc768816905c240ac7d6c5eb1af92a4e5498a0c9eef283426c897513a2053c50f84d513c627cc25c8f770e722a4e5008cf91b8e2fc45494f77941a13644ba89d1029e367c50f84d513c6) (q (ReplayFast.packedGroup 6 0x1e342c9891b0756129c2d488e70b6616e42f6c90f1daa23da2d4c6b9055643ec4804193922617b41d585a9120e16dc47385b511ee16bc48785931236129c393862b0da235a40c98c568b270eac2c989130b5e16d42d4890f11ee241c345c6191835164e01288ff004214bc25b882314ae164c4878739122e1a841d58585120e046c57588f721b216e447343ab91fe008c01080250756244c31b8e0d096d18de297851b02d2045448145ed8d3a245a2c9c023004a164a2c8c021004a12da26fc6a1122d129e26f8907094e244c2c889030d42400c48b4591804a008c2d2858f109a1e3c01084b70a3623fa26fc4a71226169401180250bc617a4487859112062b0c26f4591894e244c2f1890f0bd616940118021004a0454755863d0b2221343c788ff0a5e12da26fc8f70976342a253c5a50757008c01080251c1e0eac34f89068757131447184bd1206130447b84b9079232d4121c0a3094a16046bf8c32837306e478982c3127103564f4896b16ee2672065cc570dad02261058072810f27ec39c89fc810b30b44f84067902a105a032c5df0cba16740d9807280c7282c4ff89cf134a25cc70089f08087017c1c840418df60454360835f0dea1bc442483710cb2196a01fcb711c0500a649d80d50196254c49b84df00c601940208067007e010c1d588c90bda253c0148923010a0224043893f048609cc27d84bf124e2f647708932810f17b44a7811512ae129c0148923010e2b9c4a540878bda253c08a89570052248c16d8086894f17b44a78029124616942f8863681ab035448f40878196254c03180650082019c01f8043075623242f6894f0d42021c4a185b1094d18de043894a894f23b449940cb927624dc26f806300ca0104033803f00860eac46485ed129e00a449180cb123e18dc4ab81150e4a24fc64a84bf12662fe425346378196247c2f6894f0e72252c49b84df00c601940208067007e010c1d588c90052248c7f880871266169c26a90d71285032e2f6894f0e72252c014892305ca136406589571b52021a065c5ed129e136401489230e4a38b2043c93709be018c032804100ce00fc02183ab1192021c04480ca89bf137c55346178df62f3226fc5ed129e00a449184df1c2624bc4a582e10be2185c49f8701216a255a30bc5ed129e00a449184df125e384c4a585f105c21afa1d5c5ed129e00a449185df07561bec5cb43ab87561b6c01489230bda253c2ef8937156212e431b893f1012090c30b8831066a2aac78986df124e18ec1a5892b0d0f31d403946378bda253c01489230bbe2cba30bc0850112090c65b84a8875700a449185ed129e177c042808912ae045449f83ab0c2e254c3928c990d72247c1678927126e090c1394617927617b44a78957022a24fc27d865d0c2e24bc4ab83ab0bda253c08a893f127600a44918e65123e24dc06b8ae9124d185e4ab85ed129e00a47418922875717b44a78115127e00a449183ab1d0624ba1d5c5ed129e0eac38d86868c0b14246f345ed8d3a1a7c4a98cdf12850dbe3998c85189219641b74599832a0a22253c93f0a363f6a121c51b1275020e161808283b33c4c73a8f1081ab00a403f8922810717b46be407f80ea090a014c029129e020c15a82bb057e249c497891f126e01fc25c84c1097a1664499893f1402349203fc9370052253c04182bb125e0764042808901aa24fc38385250a9a20dc611807f0d3a252c56b895281ab00a44a78083057624bc0c08ff880ff076403180650082019c01f804300fe2324014894f0b6e021c044863d0d05020e014894f01aa020c7fc40d583b2018c032804100ce00fc021807f119200a44a785b712961c1431e8dcb10ba21645dd8b0b15561ab4750858b094e24da041c0830e7e24fa041c1d900c601940208067007e010c03f88c90052253c2db870701062b8443886ad097a3a62041c1d90052253c383806300ca0104033803f008601fc46485b7010e020c0f08d5d034e05f44938595125e181406a831f0fd624ac55583db1275181603180650082019c01f804300fe232404380830052253c2db81e1034e249c6ae817d03b21c1c0428289051e0b1404c891f09962c5c356459586523da20ecc95703b2252c2ca8f2912a5165601487148aab0b043458b5d1da6058479a41d98052253c7fc895700c601940208067007e010c014894f03b218dc5a641d992ae24fc0ec892f0e5600a44a7871d00c601940208067007e010c03f88c90b6e021c04487cf06521b7427b86d320ae182c45741d98052253c49f871d03b200a44a782bb00c601940208067007e010c03f88c90b6e022457087c50fe2217406a869f186e250c30585550dad0766014894f057624fc38e86c100c601940208067007e010c03f88c90b6e021c041808903c235740d0817d03b2060c3dd88510b2a03543f88c230c2e30da2cac1d91d2e250a0ecc595005300a44a981d9127e0604014895303b224fc03f893b00c601940208067007e010c4648739129604544ab863d0b66021c044892f07560dec49b41d99276150c0ec893300c601940208067007e010c03f88c90052254c39c894b039a1c44302891e8e2300f426c8b73153a1002302cc81126d0766014895303b2255c244c725179907660ec893f0052254c39c894b0db61c2c30284891285181603180650082019c01f804300fe) (ReplayFast.packedGroup 6 0x1b8c6698fb52196267212fc0fd1226105c40a8b6f0f72013440b877f114e221c445888d0f4a308c5d1825f05ea0854177425f81ce03bc274811d0e2a0504322825f112631fa368c69f0d461b446668d031d823d82368c69f0dae0ca44e3832f0da21bec7e987e512261a8c20a891f066a3ebc7da8f610e522e445018a1113d228b448d8927106a24b44ec8291029e25ac03f9193058a3b22496c3c5088611b42a6814f12d6028c495c4d70949249e35187c71616228c35680a7124728bc78885c0923f1a7c36b8329138e0c1436886fb0fca26cc20a891f142e368c44387a51db9247e34f86d70652271c18286d10df61f943948b91142201cc516891b123e01fc3f482c30362136a48fc6a3130a1704584491b857a0aec4b5807f1309244e48989178d3e337c4fb49138d3a27fa1e1c4230785160e3168582922325ac26289e891ef0a94151819b11ed243e50489ef0a3627f2486c1af0f7e1d92040c0070102094c84c4769938e08a4501409b93ea026c4e1469993f227d44ea8c3109760f5c2d5896719d61da4411863b14ae1a645ef898080cf0134033490b984a27aa483c02712c9194632889d291ef0cd447b490394221ce450a4901855a294a47fc5f115cd23ee21789d8900725fc4018981130e26244ad8ff112f9064e0c9898491ef3edc2c648f3834e2f72475cdd30dbd200e4c486ff13190a6e05882b3053500a60148a3e835300a40d447818052200a00fc01f00521e02473c0291d9d0e7600f80290739004600f802900210336014801f0199238e00f802917e908ce00f80290465235e00f802913690d5600f802906a923260148b24917f007c78648af80523b0a43cc01f1acd03d600f802901e9192e014801f0c9521660148e5a84c3007c01482608853007c014842890ab00a400f8a6e904b007c41248538052007c8b3400d80520032428c01f00522432404c02910a51f2600f80291ac909be00f826e88ff007c014847e8f77007c0148d0c862300a41884129803e04a21a0c029003e0d023c3c02912591e0e00f80291b891dfe00f80291b051df600f88d68eef007c677475d803e1d723b0c01f0ec11d6600f87588ecf007c0148a3c8ecb007c01487868ebf00a400f87828e2b007c01487668e27007c014877c80d7007c014806a8e0b00a43b246dd80521dfa026c02900991b4e014875e8d9f00a43bb46bf8052290233fc2b316c5195e4e28855138119464df822912c518de5dd87c70d9e2c9c4b5462b878a110a13cc7470d32296c17082790ca2135461a45ed8b722bf21adc31306b516667968d331309164e0bb867f1b4910d674e84351b4916460ba82a5054204ec7048a690cae17641f240fb826e03ea26dc2a509b60a822aac64f128a21e44d743efa14a26244fd84c3027f14bc5db404182ea0fbc6cf80410c2e3e042aa813f228515566cf8f81143a04fe2eb8b4e80830fbc6cf8175027e01041638ac080830fbc09f80911f02367c2c286fb02ee061c76a8401070201042aa8f1f045515563798303047304e47a0413f87de367c2c286fb031605d40c7818704723e0476a803d16e6137c191865b15f6367c09f8abe89bf29fc6fa84db86ea02f2257c99b13261c8c38d89a10e7226921f7c1771f363ea480d864f21610c967b782a084731ce462b86d505021ae455b86ba845718242318e24836b16dc50c411982320c9473e41198232135c05181b51de20f142528441086a3f3a0dac2d509ae028c8058e7d051a2d6c7788109078a29cc25241198202121c11581b5023108ae28481019dda39f204ac2ed05ea040404a41b582c2244409e80be83271a844c640258b8e2e2200fc01f12261a7c483869d19be245a011c72b2361008639b85550455007e00f858711f6008401288ff0c6e12da00fc01f11e6064c48581b5103a23da00fc79b036a23dc47d8193121608e447580231206007c89988e2803f007c010814f055e12fc068402384721f0c0c9890b036a23dc011801f09b644cc4488b0516ce243c4738baf0ab216fc48342398326242c0da8ecb11ed077626a80c6836b23ec0c9890b0046007c2c981b50976130c48188e31bc6166473288f311ce09b411c87c3175e0774156817d232623aa11cc8fb095e246c2f685870b2223ea0dac8fb095e246c2c983e90326242c010802507de238c73288e70b9606d448185251b4e342a0dac5930326242c1f788e31cca239c2e584d90046007c0108de311e606d42e88ad11caa0aac11c88ea836b137c2c984af12360fbc4718de311e61c3447d80211d4e06d46af894711fd0fbe257891b11f60fbc2f6c52f11fd166626885930b96166447343ef91f6164c1f48021004a12d44118ae1101617b41f789028bdb164c0c9890b0046007c76b84d111e63a4c47382b90b962eba257c59307d223ec0108025022a23fc4818637097612bc411880b07df342c2de83ef120d164e4878739122e164c0c991d3121516a6419854689bf137c483459983263a4c48545938d42241a1f7c1931216007c01291d3121e172c23d88e71e620fba253c2d30b32179c0ca832714d90eae5318bae832723ec010802511fe0eac2c9891b032618dc08a84b712061f1c41a84a70df61c943968917121e13ec5e085b311ee2dc447344a78326164c48d83ab094e241c2d385ab0bd9129e47f8021004a064c31b84b7104e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25cc3df80311b2634b42c48bae82ab00d434e825f13c22634118874302aa2fb43e982ab16f9055634e869f006a28543bb82310b0221c4434887315c2202c525858716261f8c1468155035f134c1214155806a150c74c82ab0d3a1a8c12f89e10e861144511898d0d3e28544898973006208fc1d987e103c205bc00b87670ebe1d943ca87af0f661efc0c18047012605541be86d105ce17ec1498585035d0ece01a869d04be278401882ab08a21a7c33a826d07ea0fcc45d83b307860b043fd89a50ebe35dc73047e38d5228523bbc0350d3a1a7c50a8777196a182c34e869f006a28542c083cb006a1a7434f8a150c1616043f1849f1ee51f8e01a869d144626344e7826d05761a7c50a86a304be182c4f084150afa17ec3f18bed024a028c8c98f8d051e26944dd830511e21fac555823718d63faa3f1c60b006a244c351841510d22aac11b8feb1c9a3a623bbc69d006a263412f89e10d3e285420a87e30eee1d0c2c08e150c46029414682ab17da3dcc8ca88708eef1a7434f8a1513c21a8c1e588790c4a45d47d585fb137608dc7f588931ed626943bb8aad1485224e4e78efb22bd21e634e869f142a0f2c4c68061014a0a347b982ab13e2457c2608be310b91f8e01a82308eef1a744c682b5200e2fb23a1c4c113e1097e12f869d0d3e00d450a87430ee70f2436847438ba6028238fc5a50da11c1e0ca898c8da301cc0c7857e8d570f24039818f0afe0a3c2f2804f1e8a133c25246a9814a385233cc3c905eb32d42c0425f8d3a1a7c01a8a1507921604118c69d0d3e32d450a422d867603bc6c58f2a806b337c01a41e3931e0f6c4bc419d88a2113c5f7403592261a7c35188c5006a13dc2898c570a16381c1078a0313d2340c516822d138e1c840f180a30462284412f882b106a13bc70b88932186151c07389d9028205343bb819d1a4a26142e08a3322b626740d186ad1f5e293212fc69f046228440f180350a16280c11689c70e4228b468189e90a26381c27b86a31616097c3d688331c2e224c4ec8141033a34942e08a330d59097e12f869f006a142c4898d030fb2078c051822d18ae144c703851509ee105427780e722b626cc52382371f0634948bf425f8d3e00d42858231045a19e450b423183c6028c34f80350a16280c11689c70e4228b44898d0313d2315c107851309ee23147948a1704be26cc17a85631112221c21084470f8e1eb42568d99076e019a0f1c69f006a142c501822d138e1c8451689131a0627a42898e0709ee25ac0f182bd01ae20d44198831133a1eb455582311e52285c71b83db136508c64938a10845b00d4285869f145a244c68189e91406315c10785131c0e13dc46286a315ae284438e86d112d608b450b86a90d5508b64b58a030e3a1a8c3958a79045a08c471c859505560b4c4ce85c1184e46fa368c0350a26381c73e46ab80ee26142e08b828d5321a44398aab1746227c0a588788d031c745ed84c7164119e635186db0ce71d545e641e383c6280a12fc69f14061c1c12f8eaf194d097e34f8a03110e22343d68ba309de039c8ad80a303c725ac5578bc8806b1a7c3518035199a340c7b081d7922a1ca468740358d3e27a436889130d46078c18f86d50df600d43a18ad70f9e39f45018a2d1422285c4b581d7133a0adc05891bf02421e3c84e8873141e1ab45da85c083af2ae4523403583c60c7c36a86fb0d3e27a4368860b12261a8c20a89c70c3628443398f610f32280c516825f0cf225ac01a899d160e0db446782a9191e01ca01ac14f056202c48df8273104e1e3c23d87910f1a21cc0688341053236443b981d7006919e618f86d501463e0c02b807317423a8c3758a6a8ce7186c34f89c7063e1b5437d86db0ce6028c03f8d2500ae2e847e186088ce71a7c50889e90d4625ac4888c0b133a0e0c36f81211112029c58589231b210e0e31d8a6b00e5078e34f86a303c63d843e789c707061bec38f8edb14210e0e5e6869f0d46078c7b087cf0da2182c48986cb0e521c9c5018a2d0ce6023c1c146738d3e28444e389e9161619cc4b587e9057a249a339c6a3123601fc2e086ac87071a7c4f48a1104be271c4d988c512261a8c3f7882b106a21746cc8679084219cc1c188690b0e1a044b5807f130a17045cd4681802e0af40a787c90d5119ce34f89c7118a18ec339867510d2292c2c38f33079e1a044b582bd029e1aa61c688bf071d1a06039807f051e34940ba91070b46283a33cca11118a151c2a684f90282053c0a3896b0f921a142dd819d0b8119ce339891b0d590e0e34f89b3122620ac6cc885d106a1f8c4f48a1104be271c46286a30d0210841c1867d0b4a28bc2e081b91f061fa21c1c6790f921ab419d80ef07060bba340c5470a9a1a0427c81470f91097e34f89c708a2113c22384ad10461f1c6118835004a1a042a689d91ef605040a7819d12d5078e34f89b313d21b4430588c5011e300c30d8a470df61b2c50882f51112222c3e287c71846247c0f1825f08a2113c22384ad0d5219ea0f1c69f13d20edc25684b7051e0a2c25c86ab0d5228b448880a702fa0b6406e8181130a3dec01781e2923f1a7c368808f18061bec17a888d1746221c3d688891616186c50886cb148e27a448986a3084a365c073811d0282224c501818102ba055c4e3896b12221fa45bc80731b22061c2e042f59366) (ReplayFast.packedGroup 6 0x25fa164c6fb12de27ec4e589a1231a035c4f642bd93ae260c2e58a06856b16e4502427580e6097e0c7840e848716943b940df8b4a007c51380df143a090c12f8275131a16e42d989e10656288a13ac5a5143a090c8858d53198208c451185b105d62782118c6b70e8a08c212fc01f144e037c50e824309aa13644f0803b0b7216c44c68a23049705648824243942a169c2d585ad205a27844c684d5238d037e00f8a2701be285412184d513c217142de898d20ca40b2121c5a51d26031c35e8ae505ba0b5c81688910461037e00f80df144d08c661e83e0845b06cc23440df8b4a474c5118035131a172c3b989e0806b065474982db18261284146401f8d3a1a7c01a8a1504be278400f85cd0b8e16d44c68a23143a06546a44097a37e27c2013cca122c9007e48980350d3a007c50580df12e6009c4d2825f13c2131c04b82b70d5a21a42c391bf1d310876227844707e5037e34e8035004e269434f8a150146037c15582b50e0e0a3206fc0350d3a028c34f8a1501be22ec16a818c81bf00d434e825f13c2007c50584c7012e1ab443485871556244c01389a50d3e28543518eb71fd6065c01a869d003e288c8ec80350d3a007c5058913004e269412f89e1098e025c356886915563adc4398ba30b0e292c4388c2311aa1a041488d3109fa051c4f88dc71e66113c42880939942192a013c097006a1a7412f89e1003e1a7c50a891301be024c511802703db32d48c94027939e282c26389731fba0af435688731746009c2728290812700d434e891304be007c04b80df139e278450584c70d3e28540ac898d05761ab443485870126065e4f08a0b098e27c48ec8fbf1e66194c1e79190812700d434e825f13c2007c50584c7012e244c06f89cf0d461a7c50a8159131a0aec356887317462c4c434858715563fac55188f5113e0f6c36f89bb08a21d7c3c98093058a43ac43e8fbe8127282c4b98fdd0062052c04941598bce049e1618d7c81bf1a7434f8a15058233b408980df0319044e8d98f6a81bf1a7434f8a150146026450589e1083e0f2c0898b3b024e2bdc02980a701be06c403941278d3a288c34f8a150d460df41498feb20fa1a7405189730132278426388d50d3e263406f903f006221c44348c2310162aac68a8ca310c22b243fe81270efe0d52089c05f0d3a028c4b9869f142a02641608ced10ee3384062817d0d36263204bc01f0d3a1a7c01a8a150d461bec7a28f5d1f52025c160805319da21dc0cb80a302260b2469085cf038a063c0ac8f6c832f0b040c6cefd00e5025e00f86a3006a3ea47a2869d0d3e285404b8073031e3dcc02e815980be338204bc69d006a269400f86a31f523d747a2825f13c21a7c50a80a3014a25cc43b80c512be263450e8081885e27c200fc0350d3a097c34f8a150d46007c353809702b2020424f83cb134a26344f089f1031a3dcc776817d0aee39f44b98031085e02c450e8b19033611a20c6cbfb1f2e2c8c1b783e5217e194c8c840818d3a00d404b825f0d3e285435184151d3201cc17a86d1031e020431685cf045a28747c68f7320e1020637d8f891f2e063453e8c171c96199c040418d8bf61b420acc01f0d4a1bec01a869d04be2784351818d1f123e5c1608af700a60d8c053819b04960ebc0ac8ca51d3220e450e418d8d4600d434e801f012e2634352825f0d3e285420a818d032e0b046768061079608720cbc6a3006a007c37d855517f5063637d89e100be016c0cb862f23263dac6a1897317f628740188581077606340f68697212a128c250813283db2784236848507ea20142c381cb1d221bda0e5c373105d06364b9863b13c227c481c81558bda29846c940978d3a1a7c01a8a150d46025c1618d7d0bce12447cb40978d4600d434e869f142a0654352825f1226269404b807f12e606340aa83cb00c201dc05289cf051e3e3418289f11376090c86683370fae13ac6b8418d8d3a1a7c50a86a31f2e03f603b82d3079640f204bc05b00be065437d807700fe3e5c01d85e710ee09d46a1818d03e2072c349401f806a1a7412f89e10d3e285407e8231079601dc4e7807f12e6133415e86ad10d621a452585871d3200d434e8077139e25cc15e825f00761a7c50a819504860264052807300c205b400f8fe9058606c40f6401f806a1a7412f89e112e6133446a8913134a45e405884eb1be20f4404b8761003d090e0ca83771f1a26945c089ba846300d434e869f142a03f40ca8581006a1a7434f8a1501fa304c05041558bce1b4207ec0350d3a1a7c50a815501fa186434e869f05ea285210ec62d0a120872116c0a510ee16040cb8c3300c20876245844281fb127c0aa822d006a1a7434f8a1507960eec336825f007a26342a189e11226090c4b987d300620afc438886910ea2b8440585870ede35146c98421088e120440b881b04623e347b989bb139e03f43178d432072287207ec8d500c227c407e8017009a1d7c19c821c84871a7434f8a1509a632d434e898d23263e341478f73134a3a2c4dd8305139e2fb419b886910ea292c3b78b7f1cd60e22116c0350d3a097c80389e082ab1a7401a825f13c2401c01a869d0d3e28540aa83cb0776097c4f0898d14461ddc11884511226127c34e828d1f1a3dcc14782ab1376273c1828bed045a09b4438887515c2202c3b78e291e56269419c91930eca)) (q (ReplayFast.packedGroup 6 0x35e06f85a5003e074c50989ef01ea28a479489fd144216ec5178cc70b8216f401180d7127a268c01b80e10f32133c3948e070662444a070c01f13de25c405889cd055e28244878f9b120a053c8df8273104e111c3c8878d06823c1a01bc0a305b2135c01b8dbb01c1035e4e684f70a26142c7038a091f3606e41ec89a301ae25c207ac0df03a6007c50988d1082a1b6c1a889cd01ea262c2e085c51442277c0818e07083213dc28a8c570a1627f41078a092036243c07c89b91b46221c446888f0f5a2e8c3b78d9908fe25c4051828f031601ca23fd00d06a903e67038d8501f201ca20cc0df082a007c0e980f50b822884509898b0b8a277c0818e070b4a074c509898b0b5a286c2e08a210dae18cc58d80a5051e3b1c5b6859c8207144c31883c5209903d600f80df03a60d4420a8419060a0c7c70383311372107c289807f01ea040c2dd83c5099e121c09986cb0885040e39f80de81eb007c4b889cd067a1b6c4f788d11412406c4878905029e12a45448889110e22343e387a5174612b41778549076e13a408180f48833007c06f81d306a227344f7841907b2007c4f780df12e2032e00f847f0db2282411489a305863f1c065447f963601cc0c38e208833074c4e686db0b4a28bc78c81b91346405c1ec897111361f6444488a713f90f660518f8286a3037c0e9801f13de169420a832906a227f456b91bd0302288451786fb0b8206e416f8bb5134625c4482860101622a021a8cad70b75090e464876683a7169462f91b50e72074c12184d509b225245b0803b05b62e5c392816906a20f642de8a07139627b450c82290cc226821ecc9d7137e274c4ed82290cc226521a8c9630b7a4292121c1d30122000c2d28c5f236a1ce45e386bd1562031c0b482dd19e20d441218b9f21490d464bf85bf13d9090e1218a07236e12fc1ec42438b7e2e3c114897683a7169462f91b50d82240c4f481d3178e1af455880c7142e0b745cf87691339074e2d28c5f138e46d450186c112061c8c04880030e7212e426a84d913b22d844b5847b172e053c3928a170a4a32dc6d140df8b4a037c35081d31f1e090c4ce847f05b62dc45cb8ab115be276425c84d120b625ac1a88c7d21ee1da450b43518d42280c37d8f8f142211ec2518c670a4a30345d382730f8e051441a8889042624c41a884190f721d9a251c6fb0a1111fe3508243133a3e3c23f82d705ba25ac251884920b6133408a8509923a1202266d05b10921a844e3899d142e226c3ec8889199a4052251c6a11f1e11fc16e896b05ae090c4ce848f16be0ec476a8a170ed227a2247c6a105ba25ac16b89c7133a02744488a030e3627a4240ca03138e035c4fb447f8b4a1af426a8b5f0f2e2d82121cf8f0b4a031c26a905b04862d7c3da8b6084871a842d280c709aa27646c7803b12d6134425c87710df60b1c0f98a110b62283c1cd866083e71a84501906518fa283c4e3814f192e27da0e9c5a503e6049c0e981f30b4a007c4c5824313be16e450d83af80e606fc23441f38b4a07cc2288773075d114605182d9032a0a321d7c01f03a632d41d7424f849e32ec8e4848e881f1864510419f852a0a5c0cf81a3016a02dc01443af93be262c2dc8a1b0b96352451041f3803e074c2d281f31316090c4ef85cb0b72288450d887d21e201840528cb5051a3dcc17341f38b4a1dcc0e9801f12e2169401d81f3045b08b403941f3803e074c4ef81951346169450d81f30b620aac1698a21139a0dbc1b98f8d13720cdc58689ee8747007c4e68a2106de0dcc7c689b91346150c67b894d0fda21ec6468fcc86e70294536436f8796160a0e9d0ed03a50d560a78cd90a92108422384c90da611fa195c4d114f509d688582e111da00ec6588035074644120e9c5a51682074c26884d501be09d442483af0e36260c8e982b484eb074c26c84d109aa037c00f827502d20cac15e90bd06aa0dbc1b94355a17a0af44be898908aa0d521b7c4d909a2135422a83f50b960dba1fac96f13da27ec1fa89a08657135439683af09b2134426a85a523a61dc4207832b1305103e1d982b5081e16e44b18c4307ea2652207c96d13f2267c1fac4fb01ad0ebe4df83f512f509d60e980df082a0ebc13a43f58b72474c4e443af8972135426884d9075e16948e983b3056a14941e88bf70f8e22243e6863b023618021e8c2c708050ad615a89d68767274c2dc89ea875f25ec4c1897d12b625fc8e9814f130e0b2664b898084eb1b6c26c84d109aa169415e87530ee209d44bd895b12ee08a44bf42758b4a135485e84d10db61d4c3b8827505910dce4df85cb13950b262be818f08d2389c72c8a5084eb169436884d90b4a135426886db0ea61dc448c83cb094215e47c682c90b9645320e9c5a50ee6074a06cc0d90071074e13a811502d229ec2d290b90d7a0aac35b86fb01be1c7c85e83cb018e0b7413385230592074c4bd83730006256c4c080050a5e130c8c341d38b4a1af41338523018e04540b48a7b21720aac35b86fb082a172c6bd89cb06e6000c0e9863b1dd216720e9c9a120862c3c44781d30ede33ca164c96312fa27744ca89bf04da0b241b9cf8d014a355a164c9bf000633cc3f787d91702274a13ac5a50d7a1adc37d80df048609d406382dd05ae1d4c15e82c906aa0dbe7ba89d286ab172c4bd832b92b626044bb84fb01ae) (q (ReplayFast.packedGroup 6 0x494039818f13fa27bc2bc8385051a3dcc1478f8d055627347cb82e7060a26e4136802b213207e41128d3f094a0eec00d80a70552087619a8d89070d006e00f89b9060a3e5c4e6816d13be00c451080d70b8a034477b8143141218c440f8823104e1e94570880b0ede0bcc5d7821d07e2006c07883b7005118c625984b1116e0f3c28c8feb172a199c78045c58f3a1e6c3d2858705e613ac25845799f1e1336052849f1c2a0bd2213cdd51451106600f810701923e3c2e78a210baa289c05181ed06b60aac16a8f971316273413689a300e6063c5e98305070a35d44dc808b1d3e1fbc0fc87d9168642621c2c3cb094a110417a435b81460632083c0c9082a17442ee85df0bae1064083835b0802464c05d802b17420a8403985b520690d6e35d845506b63b5c330435b88aa1aec33084551f4e0a5c189880d05162e84180835b1cf10a5e0b4905b00060a5c350897313c23d6c261917a852f25ac4c2899d13b23d24671410788321aec37d80c90bbe17442ee803d0bae007c04887090e4a1cec0018b7302d2115448c8d5f093a33e41c28cd5084e2224445888d0fb21f1c6118ba311b20a5c3b58005016220ec05b896b12c2258c08384bb0a6e235a1c2c16919f200f43848b730122000c20a8cd51112222c3ec8c2311b20e1431d88e50c02315c4164385893a035c1c2867b12d211ec4b1441981921ac45e68418870b0e1450389ed0aee272c4ee84bb21990e1626689d313aa27644be89bf13ae46fc1c28c6e899b035c07a84cd13ce27944e0897f1b6e13942bc449d893a266a266c4c3016213344e289c317120e1445144cd97021f6c6118b891736260a07ac99d01ea27a220cc2dd058e0b5c06485d70bba174481684190d4225ac4ce89c713b2416c26180f5022a05a46668c0a81eb280c23d80f4883303242ee89e105ae273c16389a505ba25cc2eb81d10ba240b482d84c3047a04540b48085181507467a681151f01032606484190b8a18c435b86bd018e3a4c15582d71cfe0b7433a81d089471a844ce896b20b6128c26641d1a05a1bec82d866103a21a84266896b133a128e08a84a283a3416c50a8973134a273c4c68693022a05a404281d08d2725cc4d280b1139e27fc46a80d71416018c8ec8fdd097e46fc27e8273103e209c236844710821e443c684131dee0a641a083bb039e22bc2b8467585ba0b5c063848f0461198682d865f022a05a426689e112e6269404290b3139d133635084cd12d5197e816905b0df608f4350896b09462672318c5c50832032426a863100e611a424c863382ea0a32318c4d909a2135425c82d7058e0b6c318848f015118c616382d709a218be8168f810c5b416c26c84d109aa08f4350891d12d612044ce45ed8d421ea22e2c5c5092e1b422e2c0c9006a1dcc133860b23a6035c20a86b70d7a031c37d82ab05ae01cc23486d102ea066c1e5849f1f1a000c774863b0cba05a46af8005161e264c4d089771baa26622e0c7530ee20f822dac65f0c1116263b4896a8b070b7456f457984da1db22bbd1b713d915563059008887325944e08b9313a5106606480730832363c21c44198192106426a807308d205d424c828d0d662f32284c961138631544e0449d933a264c4d0895d12ee341c6db8994883303248da873901ae2f1c35b86bd02d233e437d873d05562ac404882dd0006357c66a80051112223c3ec876f107623642078f711325103e83d8295114225844b3895b0336068c714826d0b3a0c1c31d882506f50fee4fb8b3113390e16611882286a31eec27740c9881e007c03983fb0192381c1478e21093a4084030822702f606cc0df8bd30f9e037c1a840c987f6106400f89ef13fa01cc2078cdf1426035c20f85130a12066c0d98179037e262c0de89a31372155425280a312e202c415982990fae1f6c3ee87d90f4a2b843c787ef237e282439f80df144227345e9826d175e0cdc182838501920bbc2758ba68aab007c4d1898b13de27f4039816d11a2035c25c84991ca20a3c14689cd060a0aac1738c4d066e134c26b87d70fb61f7448789df0f4a2b843c782ef002a36c43dd45098832105420784690c4e040c2898c730dae110c1948487046e1d521fdc41900e6103c0c38175031616742d0846918ae0fec25280a3014a0a1c01c8061204210f420943fb87d20f3c039818b18ae007c4f784150972135c1fd84cf12e2243c256881f108213a42218fd289d301cc0c5801f02fa27bc0b68cdf1426234406b860b0ae20f041da87fb0eb202ac313847f8c76315c82986fb0cba319220cc01f13de27f4039840f19be284c06b83bb093610640be81750b3a11a431d83c51fa6414c30586fb0ae2197441f8a291556393220cc49f00e61054207828f1c0e10fc1e2846902f2181a207c01f144e3e3c1338419139a01cc368849f031e386c1e483cb1f1a0aac1d78469045a26e44d1819b131631343ec87ef0116103a20ccf8f00e61b4424f818f07963dca0cfc2ad003e277c4f78a09121e2d1c559844711121f643e3819e86a328244fe89a313de28a456b8e7d144225c4482870b016231044a38335194d083e63986fb134628a436b87e5065233544e6901711120ab43ec87c70a6e067e6d8819e81bf0ca471f40d781ae337c06f41d38e4a2bfa0dcc53f000e3e7437a40f99922153207aca03138e1c8c0a78d0304e5) (ReplayFast.packedGroup 6 0xaac4e689b9019227ba107c1cf003e0f244ef83cb0776282408389a319be006c50d80d712e233244f780b107ae10bc61d898b08f628842f3801f1412289c33683731ee63ea41d141cf803e337c5138cf7020e03ec00d801f1346286c17a86a9003e243c4f782f501ae129414784b9060a073c4ef84e3219e11440d3898a839f12e430589ef144e1aac26b86c90e8225c2083c0fb003e337c513801b020e282467b8cb5232625c410782f5121e241430581cf094a0a3414784e305820c1435588811399083e8c98971144e33dc50489fd14360f241e589df19923dac4e68fa9029e2f644f74107996a03ec08381d98792133c25281cf8d520bd2083c415020e0ddc1618fe9014a40f46fc83cb1a4d041e00f801b1316041c00f89df232625c4018841513fa006c50d80d707760f2c24f89ef1a3a0a3c7c683d707e20c144dc8807100a1e9453b858715fa2cac31d84eb046a182207dc49b196a03ec2c0804f051d041e2c08d4b0afd03ee0528e150b01037e1128da481930f5c19b8b0d1fc225c4228898a8037032400d80fb01be17442ee86b50d5e177c083845509a246a424a849916960a2c146831317420a5c32e8784833f182c303410781be03242e880fb003611542eb86af09a22f3431740df803e03ec4b888d1003612e4064858501ae27bc08386c119be284c039849902da27f406f802b219627340bd898b033e0fa42ec84cf14420ff4504890f1f3609b431d81cf1046209c3e38c230ede20d43418d4117361a3c470814b0c2222fc18841cf896212b405583de82f7061c7d140df8036126424a8073020e337c00f89ef01f625c406489a3039e1cfc26780df0bfa27340c381b300ae0a3c0bd89b9060a07e45c08337153d073e00f89ef01f625c44d180b113fa041c00d849900e63ad424a8497082a337c25c80c91412138c8df83e9080e17642f0881f104e262c420878d05660a640cd83fd08fe110c274828d1ca20b9a0cfc4e30e7e17f2083c01f01923e3c2e78a210baa262c07d801b0ba6138c51384b901ae01cc24b84950932063c77e89fd05ea0a3c155860b020e00ac1609099139a09b40cf90f303f2289c42489cd060a3e3c4dc85ff1d66087454c419f944e21244e68a2113de28a43a78dd50c762e5487990792192116c82a410785ce3e941898f21188103ee00d80c9003e136405184d309ae27bc50489df01f6289c7c785cf14423d1408389cd00e6125c0c789fd19ee0bd41478e410c160c1479b8832820f028c20a900b05aa0a342ba90a681f7032400f801b0972136426b84d3121e337c07d807f13be27bc4c585fd1e523b6c56b90590d1a083c197831f058a464c2c8819881f7337c051801f09ee144c62b8e070046262c2fe8f2915ae28a480d89cd01f634944d140fb8686067a011c2d91e5d006e06481070036105466f802301f6007c05189fd01ae01cc03f8eb513de262c62b84a5039e17641fb83c51442381c7e990531de20a3c30586fb139a3b1c0bb86090aa218ec21341cf931627bc4ef8e4f0bfa3ca439f8cf91ece083a07dc0a3058a34948658e07066201fc28984a5078a00f42fe873f1c45008e083801f13de007c08389710036032401189051a3a142c39f80df0bc228844e6898b057209b407d89a305ce073c4dc8337170227f43ec87ef111207641828e0706620e1c24386fb0265076600f81070036142c06f85110f321bec4338a28839f337c19040fb803e041c06480231a3a17844c5801b120a142c06f89cd0e7e288406b841501f60c7c3f289fd0a221e6430586fb14520e0c6ea40238af2006c083801f00460c7c0e7802b13fa076436a86fb044e28a44a383350add089e1b69155160d076618f84f70a26315c2858a09121e228c40f87ad09de039c180822722b5073e00d8023063e007c08389711346073c27b8c570a1627f4504890f237e207c3d684ef01ce36120e7c01f020e268c00d8023063e15e44b88cdf142603243f290590c16073c06f8bb5121e262c5d382b3104e1e3452a83351d46291418a8627174219c47b941cf8daa1bec00f89a3039e28a480b894713f9073e00f8971139a0abc51080d70f3227f4504890f237e053c40f882704e621043c8878d088e11ec0688341053203840e787fb078215c2011c01f020e25c400d89b913fa07644d18023050a2734866890f0a5e075c514428596961f3c1794023803e268c4dc89710a16243c86689cd050a262c8d8802305e71bec6204285803e142c48790cd139a2edc75f8a2883b3007c083801b13fa26e42bc8971005603ec27b851318ae142c7038a09121e228c3e388351112064420c82a1058227340a783db0a9228a47948f9a81f70764083801b082a032401580fb08320aa415080bd1d020bcc039817b050a0a040c584a50dae04747754419805603ec73a80c90056006c0838415054a0b0420c85c481f7233c07d82a88af3007c0838971082a006c06480a70162268c0158f1105520a9416084190af203ec2e2ccdf00e605ec14282810316315c82c86d7094a1b542fe843f07ee0184226811d22760de40ab87548af3007c08384150b6a414220cc107082a006c17980c8844f0c7c11342f399be2e84179828f014a10640308227844e408220cc5131d190bce1418e070a262f3425286891d71006e08380c9003e3e3c2e985d50b9e262c510841912e2)))) (q (q (ReplayFast.packedGroup 6 0x222c67c86de808b00345428ed10036035c0488bcd0df61c940b480e10c7a1b8444487d9177616340cd804513ce20ec033c0af14fd01160068bcd0e4a05a400d8ed10df6038431e80d70dc222245dd858d03361f1c02289c31382258425f91bf024238144c940458036003466f8bcd0e4a05a437d8ed101c218f4370888901ae2eec2c583b7089e222c61188870f5a02440018a8519f203a44b3896b114201146cc8d41060e019a074c00d150a2f34392801b19be05a437d8ed101c218f4370888901ae2eec67c858d033622345d187c70122000c0748b71020e28e425f80fb13aa2af4090410793a6040e264843881f712fc5fb40e98c7a1b84447876f0d1e053c06b88891776162c1db844f111a2e8c4458c23130a22944c0897f1a82011425f8add060e06a409040e1950a1ce44e48ea912da281439c888d111e2e8c3b7868f130e2dc44f58f59097e20a2022c0d71112221c5dd87a50b1a162c17682ef089e0edc120817301e203bc3b387b90eba011420b40d99f920de2065c9d50a36275a064ca191342262452c8762815f39d46fa408f96e2135439c91311dc9009e1e488ed0bd2382c25282eb01b100467f389e6801b007c20a80c91f1e00440068a211e522b5c51489cd004e040c70383d912e2032c4f74027803e03247c7800d14423ca456b89cd1db61bec01386cd0d96041a013c01107b2035c00f89fd01923e3c0068a211e5228a439f8a090a3e3b6c37d801b1436277c4258ad7139a00444b88cc9011e268c0138dce811f0b0c0c8828b18ae029458d86d6804f2eec3ec801f139a053c514851f11a2035c4d190171d6e0abc013888d111e0d4c5d1876f0ece36340a58389071a0864369400d802203247c7801f13fa02bc0748a09001a31cc55d89cd011e25c407084f718ae1b340c889a31c0227ba070c01f01923e3c057800d157627340748a09011e25c40a780fb0cda00444fe84150dae3f4c3f2830501c2277c1e2844313de243c482817f08da120c16181cb0a9a0a8c41a80a70f8e228a070c00d01923e3c36b801f011e25c40578abb139a03a450480fb0cda00444fe801b1436035c1f484c90bea00ec1078835106e2eec61180e10b1a39c40cd825d03e20a040fa40e1801a105461c408f801a007c07480110036286c06b841513de243c01b89df1ece30e45f940238146315c3668022801b03a4057801101923e3c00682d30f9e1cac0ec400d8c16007c0748a0901f600440648a1313fa006c50d80d7139a023c4f7890f006e277c7b3847b07ae371c41187c714ba308c41a83f307da2e1c006854c811f007c4e6821d01d200440648f8f13fa0fa400f866d039a03844d1808f02f601ca10ec01f12e203a450480fb13fa006c50d89df1992083c41a87c71b8e27ba107c47b1e7503a605780c903ae3e3a057c0fb003e27f400d8a1b01ae28a431e80af1d7627ba057c01f01923e3c1078181139a150c00d8a1b145203ec0088a1313fa234406b841513be00dc4b880e90c1627bc31e852f1c9a2224445888d177602bc44a40e98a163f4c1e28a4e815f0edc2278c230c7a19f411d867b04d6108423e8817103220043af86d307ba03a40a18347015e1e2a107c66d01923e3c33980c91f1e0ca4008820f0dae189c03b420f8a2601da0eccd1b15e503ee06486171f1d00460648f8f0c2e007c0648f8f041e3ca451081d9139a27bc4c58a1313fa006c50d8415002208744ef8235164e21345dd878f10ba371c6378a090c163b02008c01f03b227344c580c91f1e083c7948a2104da073c4f7807302da284c4fe801b1436234406b84151c0e3f4c3cc860b1412243c14280fb0cfa349442e886312e224145d182b9029e06740a58d8d00210a160e78fd31c0e18ec3048a471742388210ec0c91f1e105410e82358c76189c300421d878a007c0ec89cd131603247c7820f1e522884136801b0bee286c06b821d0c1610f433e885d1776162c1e7840909ae103210ec01f131603247c7820f1e5228840e781d9139a03ec1e2826d00e6006c50d80d7082a1b5c7608443060a282423684830d0621744328bbb0ede1634695819b12e20b14192420f803e07644e680c91f1e073c4f7898b13fa006c50d80d7082a28a41078e07043a288478c826d0c7a08141bd8ebb0c1611b431589de843b007c0ec89cd145203247c7820f063e26e419e8e070036286c20a873f0206406c7a5420f803e28a40ec89cd01923e3c0e789ef131627f400d8a1b01ae1b5436b86fb0c163564102c63d1ba907660648f8f039e007c4f7807302da262c50989fd0036286c46880d715ae0ca473e8181144225c4482890f16961f3c37d8a290c7a1cbc0908bef034a02bc0558786839f204c039410781923e3c39f801f1452006c50d84151fa61f9408189b9067a3d2a07dc26d003e268c0648a131f1e006c50d80d7178629944278bbb0ada1e3442e911520da1bec88b89b88193007c00d80fb020e268c06481d913be286c06b807313de0f5c0e7898b08a225c468e80b118c6383c411819b14ae426457e863b099a268c50d83d708a225c463188270f1a063c146828f1fa20aac8c182f7161a081480b8ed30df1073e50d89ef07ae01cc0c789a3085e2f7c4b8884f0146134c1ad878d051e0e1416a8d752305032665a801f020e268c00d8a1b039e0f241e589df041e028c1468f731f1a) (ReplayFast.packedGroup 6 0x66c26f420f82aa007c0cf80d50102437400d800d01ae04542688e3303e205a40e890fc833f007c0aa808121ba003400d908f01aa05fc06b86a113b2067c1078a03022a13447198169213a416c0e88ebb13ed083e81686a113b2423c2a1871713ee247482d81f597f239120cfc6a112d6423c0cf816903e2280c26481ad20b507c6268874515d906b63808525147238d4867419f92d60b1c84781151406132482d8d03219e066c26d415581aa02040cf899502fe257400689970986006c4cf83d7007644144bb80d7082a046c30082f50c760eec0aa419f801a006c20a807302363a748538581093e067206cc0d90cc6072a0cec2c71df904ee8888ae281eb28744f089f123b2433a06ac08102fe007c006801b09aa03544d28ee1007203d42f480c881eb01cc0068081003e03544d2817f00ce007c006808101aa269426a80c70bde40b457686fb058e2854770898d003628740bf897301ae10540cd817502f22e2c146819f060a045c4ff905b0e5e05a408a87311fba273c15c826d0cee18ec535907881ab003426a808102fe007c00d80d7082a1a840ec908f133a25ac5b88aed018e064c37d85ef205a416c03989f701aa29fc571817502f20cd45c5819f060a0e4c4e38f7b057208141c381690fda045443d891d0d91035600d800d02fe105404081d90d4226745b8807309aa00e416380bd00f604ec1f382a102ea05e414f849f0816181c21e8e6881930f247054081801a03d40ec80f5001a032400f80d503a20204149817f003600ec882895b130e24644bd897d131225fc8dc8b0d106a0d0c0b48115130236844c140f5801a032400f80d5010205fc00d902d211e064c5b8819d0d4225ac4ec89c7055e0a4c07a905b022a2c341a18168833b003400f808103262dc400d908f01aa0a4c0bf8973139e2784157819d022a3fdc586905a833b007c0bf80c9205a00340e88293047a27c206ac0c901020a4c0bf801f001a006c76b81f1205a423c0c98b7101aa137400f8a0b02fe25cc4f084c9019240b423d801b211e003406b873113fe416c81c91d9016246fc7078c3b033a2fbc3e381ad076a108c20b863b102a079c379871500060cd40a280ef0f110356847902d1dae1a8480f896b14062764264905b07ae03543e388351a06247469a41f1801a0b5c76b80c901020a4c0bf801f00361054476803b220a26344c1898912fa261c4bf8b7b02d21cc40fa40c98102007c00680c918fa114c0c940c9810205fc00f800d003603242f1832b0ee600ec125895b131a261c4bd897f130625f438d814f097e0b22064c29320b6064c47f90f702d20f84350858881030a4c0bf801f001a006c0e680c903e20204350820f138e24644e4832b034e14244e2420f8a82114c847896b11f6416a040c973139e28742a0808113c107c6064817f003e003400d80d703e225cc4e78a1d0566069c4f880b1085e0a644f087db09aa295c5e18fa7162907c606481cd052605fc006801b0d4207c44e3811b15d645120f8c1f102fe007c006801b041e28644b6908f13d6311c76b89db140a27e48df84fb17e23912107c1f1039a007c006801b01ae105410787490e6205a410c811b0c0218ec67c88f284331a84813905b213a2ef417f420f83ea135458e41f5963a2b3416b85f90236181c04490a7051a12842c041f182fe007c006801b0df607d435081f10e2e1bfc0b48115140a25a450189e7228210bc4eb41f5801a007c0e886fb02fe006c06b8973143a069c58e84b909aa40e44aa89f083e3074437d902d214a28648a08ed713ba10bc7a341d98bd21dca0d4c72d14ce09ec22e8f168193003400d80c90352046c2f18266835303240bf829316720df40e6801f001a006c06b8415211e06a43eb87db0f4a295c5e1863b0c02187c30e8cab014a07640f881150e5a2afc3798323199d07c60b4834303b2000c0f8830505da07e430441f1851e2e8430441d994d635d46f741a9834e294c5808335202205a2064c17f06fa007c006801b082a0744064902d0352423c30382931672069c21d8169022a182c0ec8a15108e18ec30441d986fa1a8448e896b0902416a0d4c01f019240b4136800d06fa07440e6829302fe006c0fc8089000606a48028169022a1f52064c00d06fa007c0e8817f05262ce400d80d7082a046c3008aeb0c0e18ec0648973143a288c4f081a7178600c41d540c983f20df40e682930112000c064826d03530c2c74f417f803e003400d810701c1052e0d390ce820f0b741ad40e18146112c16e84d90f4603848168745179e3224074c03d16e5038616e8adf09b2028c33685f91c220a3447e822f0096129484d859280970b7456f83c5080a469200fc00d0036337c00f8045811e400c051844b0e21007e0068ed10e72006c20a8a85008a281c4e58a1901222f3400186fb0e4a05a419e801f0c76038402587d911123aa2025cee90095038639c8b7113da28e44ee404b80ce420200fc00d0e7201145e6872502d21bec04880030036286476889cb214a23345428a0701ae007c6088889110e22344478bbb0f5a2e8c2c6858b0336113c1db80af131203240d28a7f010e029c7aa814f1186012a057c73916e24002025c7670f72106c20b8d99009610941aa4045801a2a1466f801b008a0cd47688091179a000c37d872502d2335c7f68fb50c7a37d40cd8b2d14ae)) (q (ReplayFast.packedGroup 6 0x100204dced10a86270c14e8999013602440fb409b8136260415c896709b23444898871083ef05a48358003053a266404d8981138609b43858071168a27dc45e81f713f218f41a28c111116223c611876f222a1a0c308882483ef05a438585430176259c67c81f6853b270c0b4870b0136260414982ad053a0244067800312ce42ac4f242d38ebe22bc61b424d993e347c5ba41f79386026c4c0800320d63d4c6d1409b80e227dc04d8967228e09340fb89f4849b026c4b383250be227ec73289f905ca0bdc03889f7049a05a481489e4849b026c4b3807113ee451c3928e30806711ec25d83d70a9a29741f9814700661dd43b2409b80e227dc04d8bcd1c61026e06082db16e200ec04d82d320ca177c789839b16d6093478242d380e227dc4fc89e5068e38c204dc9e500e227dc16d82f706a627e42d58999068213245b886fb05a622f41a389ff0a06141404d873121ee270c4fd814f237211ec306883510ba145c5c688830f91026e2a1807113ee05a467c809b0d3245721a3c6a3010e1c941a3816886a703045b8803b05b6177c4ac4347868201c44fb902913aa0bdc77082e1133208a44e1434180e227dc4fa81f709a24702192c2e515bd0bde35189d5188631ea169c07113ee0b4c39c8e3085a70b4c03889f703ee27ec4f282d316e227544fa84bb08f606744ff80910e4a1cf4001816919f2158c4e142d3833a2f344ff426780e237da0fbc73b1c61067603891ac81a334545f3834c80e301c406889c30e9227d439e89ff0e621d1c1d4819d0ba245720cec071033a1acc201419d81a2270c16b86bc81a303440ec89d481a343b403880d102d21cb44fd81f713f204544fa810712ce13240a7898100620ae417b899913ca3344407879100e6034c04c819c83ef03440b4811513ea041c4b384c907d200ec038872d13f611ec1be85d103ee260401882b910de2a5c3d086eb1dee029c57191d6842717ac0328a92825318ec72340d1820e43b44c0821313fe01c437d88bd12ce0ae4068874513f609b413389f90b6618f41698c590dc21b7c1928ae10f8a1fc442e8ddb222a1a0c6d586130da604a2192c96721da2604038837d00720344133831513aa00c43a289fb13f218f437d82d30dc20cd415c829d0b6642bc5d743158bd2135406442d380e21bec1be821321da26044b382b901a21d144fd8267053a27e431e85b304da27fc45e88891116223c3e28bbb18461dbc6df91151b56376c30986dd0f7a01c43a289fb0ad6060c1638bad21aa275214ec99923aa408a133c5d104ce03442688ad10ba243b44c0807112ce0ae41be86fb05a626642ac85230afe0f2c6ab80a500e611a47c68ee723ae066c31d829c85a70344164c4d1058e2b42068c2130db60df4038875323a6259c1be807104261b6c3a985e313ea053c8768981057227fc068899901362792068c9f913021b6c35182c7018e386c00c84b91886279467c80a700620f5c0688b330f35084e3ad80710df60df4048906b0e7627d44f284a9111e1dbc351808713021a3c4b390ad0e2104f65dd8c5080e30b4c09e816900e2084c4fc831519960b2218ac21313f20c544b38071027a0b4c4ff832513f6178c35c82db1302279404d842f07622752192c13d02d20b4c4e189ff0e06084c4fc8071062a259c15783430c7a1b8444487d914a6332c4c04213862a259c038813d02d20b4c4e18a9513ca08a410943159aa2412c038829308010b262c289c313020ab435180870e1a0b24179c091000501c617989ff00e227e42e884e080e304f40b4899921f6260435182f313fe021c8a089d505a6270c386863d00e2000c7398ec513e901c6179807113fd0bce4cc8f3f027a45041638aed17fe4574109c4d113e904f608a82d30602046c109828505e63d04377813d15c50a168cc8abf0509084e180821313310c062e883011801084e4f2811513ea0b4c4e18aff13fe1c6c4fc8213157e1bc437a89fb0cc606e41b880030616452c680896720962602109c11b13f2279408a89f505a6270c57f89ff0e361464179863b0c9e27ec8a089d5097616c41eb847b21462924136826b106220141098b4885e71bcc1d2860085a732c44c082f3022a27d48a089d505a627e42dc83150236279425d83d7064226640d383251de61804231853e864b146431d83be864304541b18e88862b002c17943118ba22b3a180cf9519250bce8a082f313f6178c35c82e312ce0df478182d313f232c44c089d505ef10bc4f242f385a627e465889812282275407f8967163a3b5c25c89f513ca33e41eb8cd116662012169c5d115990b261a59022854311ec13d4285928a1bc406c86f484f7452446e407d80fa01e429f425d88c6119c22642418c7a38f211ec5cf086508ee3d6881e80cf066c033420f85c222120f4c72d1e7d067e350891d138e27dc38d814f17b105fe4b3851b12d1016602c8afc82cb26544b189d313ae452c4df4155a04e416c70184bb0bda02a2087ca1d140a25b44c381ff139103ee39c82c70b2a1cf40b281e906c103d639e80fe81af1f6483d40d581621f643e3889b137e30144e14081876a108c40883c2803f03ec5fb84bb12c5006e0878972801b035c00d800d003e05fc04080d502aa43740cf820f13c225cc50584c9058e423c82d80f51eb608d6867821d833639da07ac9e112e6282c26480f50433) (q (ReplayFast.packedGroup 6 0x18e2065c1750389025e5c5828d022e3dfc83c83331cd2198c1128c1c80b30db463a4049805e17bc2f985e9033900be01790f7009200bc3968059012e456456c8d1320ea0e5465e4097805e1cb450e86b915420b8c6f44059809204540178059012e0e04831864f0351025e017872d1679016608a865322b201f40d44049822a282c4f089f109764764017872d0b4a17c42eb898d143a3efc81c90cf104e2fbc0cd81a70f2218ec4d28055139e0b1c53f80a700922cdc4b9404980623bda017c0970e6200bc0248a1500b2288c4f085bd022a282c4b984c9013623548ec89f11d1e371c867863b0c7e2f5c40f882303ce0d8c3d6880b0006269461083bd001a13d407780f10d7d025e02c811514162784017897309922cec0e88fdd1416476413d89f080b328744f0802f0092016450e802f00922854511811500ca476489b405992e60454505809b0e62197402c88230de60d8c04b89a480b301944c68031144628542de81151416132459d8ae110160fcc1e785510336021c4a889ce805f00bc61489ce805f27845118059143a16c408a8a0b06fa2cec04d89f1207212ec6e3882310160fcc0178b7280b304541be8e6501d1012608a8a0b13c225cc024898d1446026c02c8a1d190227c202cc5d10092278408a8a0b159e041c4b984c907a202a2024c06513e204548ec8a0b13c217ac19289730992083c7df87c7106a332c08a8a0b01361bec3968da1144500460088519001633e2008c6c10136012427d90270136012427d86c108de004442e87ef0cae0d7c180828519f21cb41bc826d05ee1464083805902fe1b140ec82b9070e0af419a90e5173501661af83010cae1b04024846f020e05fc15c809b09f6230429685310a0213fc00887ef050a33e4396837904da0bdc30a86c70d9e0e1c3af8335067e0ce46838003011204ea024c011106a195c1428cf90e5a0de402483470d420e1468140498cae0bdc008887f0136217441587ef06be0c041428cf90e5a0de413688c113ce012481280eb01960af4006810709e605fc07382b91bb6130c02c86c91f9a0c14554800280b3026c296853100221fbc32b835f06020a1467c872d06f209b417b85190c2a1b0c38286cf070e0e3c0e187ab0ebe091c1a9833901e60162075c1d9204901263608613204e0764065847718a500461428cf90e5a0de41af83010136195c28c87d90682060c28d85311182070c1a98011046618ec37c833500920c2c186830f02c6000c3698d0718c2107c14d90ef02fd01261428cf90e5a0de432b835f0602026c28c80110c761be419a82f10682070c08d8601082a060c296853106a619043af87b30c0608cc28d88c105ee0dfc106804901d61fb413081aa81d71eb427980eb063108361bf826d0da60834309919686ff09b40238615232e0832178ccf906820d7c28c81c30236004431d860303f21be419a809b030614b429882850e5a0de41a986410ebe1ecc119851b1182195c180826d05ee139c27f85010da60c3410687ed0f4a0bc418cc089000508361c3838b0572054a008c1830a3233e41af83410386046c04d851b17760a14396831915d600420e1c5d10cba321c8c28ad5185e32bc5e2860111ca1824773820d1df2070a18cc379060216942d982bd0dfa0d4a0d5c10702fd060e1d1828519f21cb41bc835f073619747f28cff0c76026c4f3851d0a421b0423783410ad62eec3e28657060209b417b8319061a058c1bf8d07034e06ac19f81db03061ebc3b3431984da0e5c4708318874733e41cd86650cc6001c142872d06f20d7c67f86eb0d8211bc4f383410fb20c0432b82f71202341c8b1816312ca0e5c695439b850a33e439683790cae0d7c18086c108de146437c833513ce0d041cb868f06310e5e3f98ba3070b0764083890713a50e0e20284a486f315dc5034377879213546ce4373821a04d21afc35f0d422f546814361823615f20b1c30506160f1c001836d160e058c571435f80ca33e21aac3550f2d0a1628c8285157e33e21aad1d3091d0d4e502834713d50c064c1834712fd0a1628c8285180233e2142ccf906aa0d1c2bb835306020bdc3608519050a2e5c24943558cae0d4c001830b06020bdc28c8a0719fa05a437a86f11802199406c8a051a0e34045cb8982868f146c04d4301860233e218cc10712c90c0628c8abf0cae0c641a38003013613ec28d85a505ee14642bb835f13a611ec20883610c1a340c18085eb06a90d8663b8fcc86ab1b041aa435f8d8217742f98355850a1c621a9ccf9068f146437a86f106e2198c0dc431999f20d1c18c8a04868f17441a0c6a11a050c664f386c10a32161481381d9020e17ac4eb817f130610bc1428d0685ef1b0428c82f70632212455f901c863333e471582f78d3a243a0dec1cf0dad01de4eb91711409015e75f81811a0a3b4456b80570632315c1018ca7037a0e5c0888b5a80af34143108a470c4e33b40528077072e015c5d08ea285cb026470e429d8d46241405184b914623a6425e82e5053a1292172c1cf0d3a3e4214ec3c904cf1a7c50142398d3e27a20cecaed0ee2344426a84550bf1026e038819d091227fa043c00b0e622b3c16b8fa7010e13542fc8c9306ce097445540878e620454565835f0472079a038c26700e2400c4fa407180e227dc351809b010e38c204dc07113ee026c71841f78176) (ReplayFast.packedGroup 6 0x1c4076883116663b3481c40ed804e25cc0388f85139e150c00a8545131a0ae40428a1d003228542d68fdd145614942a484f701da278481c803116661e6c40280d305ca364a076cecd00e1021603880850f6a2692064c60b11b5021603885d705262a1c0388891004e00541f04071802a01c47a78ed71e9901c60388ed70109027638987b6810b0274013845501da263451189cf04da005451589f1013a009c4b989a51fee02c404285dd13c2130c0644085802a3fdc0138973131a273c15c89f1145603cc044808504ae2bd418287eb070d03ce00a8ff7134a273c013897300062e043ec88891bfd03b603884d11d260272038c09d00e226342ef80ed05c201bc11640ed804e00543a98ea507c101c600a8f5b013a288c0138019142a0734038875314e244da066cac71a3101c604e8015145627c47ad80cd1446190c322863b004e25cc50584bf0032285446a807101da269416688f913c22cec0798f77079e045e5ca807281e716fc41187c7184620d447186111b8503b64f8801500e207340138973141612fc7ad8a2b052602c48bd8947066a1a1a066c02712e603344d280b1141612fc41080150dbe28aa066ca23003228542df802712e6282c00a8a2b013a235416688f913c22cec25f80711c9a0dec606888d04d2098c5d188e2813b288c01389730032285400a8a2b11aa287458a85a700e202744c680cd13e237443978889034a069c0d08bbb134a191c8718ad3073a282c25f8120819b009c00a80cd07d244ba066c09d131a005400c8a15145628744e78345144609b403885a7162a009c4b988d5019a36fc4f88db91ba20dec102864721c6223c216839d024212fc23e88170ebe1d640768143025503365158a1d068a288c13685a7162a295c5dd888b10ba1ffc29988f518de1a0c3af860f0659013623e804d103502765b88027002a44ba037c4d518f5009e00a80271cca451c37d83250be2169485490fd1455009e04e8a1d002a01bc0138d110df60b4426c80191456028c8c988fd031605d453f8df513e2021405383351bfe22243e384b72072455c02583cc813b01bc0138d1105a2363c26c8019002a17742eb803d0ea607dc05191931c3236cc5f088fd174204d42ae8303094a40d47278e6680df009c6c7806f0bba402c0fb406f804e2b4c50584d91f0a363c2d28d1105a2006400a8a2b143a2c540518e11154623f41d0829f11ed009e4c68019142a005451589a5019e28740d380271bc603fc50586fb0e8e288c5968a5711161ffa013c0cf0b06006400a8a2b080217bc8024019803202747a1809d003213442e880c7013a00641958a2313e2009c4f08973098601bc4e785d1019a2634437888b03a200547fb8dfe819b27c401389e112e6130c04e801909a22b44037832b03a2005451582cf134a3fdc05880c9928e27fa04ec01500de02747fb8027143a40e400c89e114560cac51181d10acd02764f8802713c20274261810712e5027600a801914560214037809d06563d3204ec027143a40e400c801513e22784256882314ae027472a85a50bc62c5457e409d8032009c00a832b225d018e3e38b2a803301bc0648fdd13e2009c4f08a0b0976005480e8f5b145601c400c8bd90a92033450e4019802a01c403780c91fba0f844b989f1004e278450584bb00c6273c51581270b820b1c70d809d131a006415c8031014e307a064c0630192363c4d240c9802a01bc4e78a2b06860054037901d00c6282c4f8802713c228ac59e875323a628e450e406f804e00540648a1d1dae018c0378d6f18fa1d1c4d2898d0d720b8c6c040c98ba242e42e88a8713e2009c4f08a0b097603cc4c680c9134a174400a80711456288c7a785cb1a1225cc8df80b110460484405863b16223c92079c5d104e9033641a88310f8e2aac5f48e2f1c99032601385d1075d01be26e8a2280c7009c00a85e30ba2472c51140498c9a2d52013c027002a13542a585590751009e0138049059a23b2024c0270092435477183148093135400a80270bd2377c77180c8804f42b400a802709aa00be2f4802f02a20ea2017c7491669009e00a8e8507c1005608a802f022e0334013801500921cb43988a23215a018a013c4f709aa009a00ac02f019a01bc08b801509aa3b8401c80c8819b00bc76a802f002a077401784d5002a2ac408b80150d6e1cc40b18a1d142a288c2d380f3022a033404d416381c2045e0178117002a23bc854865d0b3a166c1f18e25027709448c74117822e1cc44e7872d144603cc00a802f022a282c04d89731fba47644f884bf16e2135447c898d0072031c15589a50faa46fc139882708da1e443b7841316ca1a3c69583c50792026419a830521f23e3208bca71005d03ce37d8049802a2a2c0174015805e17cc4c685dd143a01244d281a70bde288c2f48a150b4a0454505809b11aa03cc4e781d1055a47644f88015005e17742f480e0819b27c48ec898d134a273c15681a71416235400ac9731fba018c8df827309fa10ac411882708e62b843c68015019903ce01785f3131a177450e8049134a069c08a8a0b01361cc44f880f317a22d4c1718c5512e503ce26a802e80930124078c73101d70c840054049805e177402486b10be617a42f781150ae603a60748b8b051a025c08b836d15822b8c0e281350aa503a65d080cb1bea1bac3048603086e))))) (q (q (q (ReplayFast.packedGroup 6 0x326813911920b6423c0cf8e0280b31c94373403f807e0db403980590416449c79e8ae2807f00fc0488014807f04d4064803f0d82026c0b48f9302fe062c6aa914f204e1d4c27d8d11221a053c82d84bf0a9220d441887c7155622dc5fe8ea884a31eb4119c4fb001b0034276418b858e062c30e82319aea39720c5c0730112399c81a818b15c505fe064807304be05fa064c03f0d821ed409a87531a22115201fc6c102d2026c2688ad30d4200fc777889103a20b244e380c9130a28441638da913d2375431d88db011244243c28230807f00fc2688a7b02ff046c04480730166426201fcad30d42134436081690136271c50781f1018e1c0c50885a5007e26140bf820520b505fe305807301122e74733817f0cd500fe0f88a11141e05a401f807f12d63fc482d417f86d205fa118ce9505f5089600189b8841b05a451441e383c625ea094cb691a560cd445f854d025221b20f3c1a70c95077613687210996053c5b48d2b060a22fc342854f0c1613dc36b41d98c9e234a0e9c72b1801071e23c8dac8373291c3658e208357320c2a98139021a03da0d4cd7503430f2c17a419d976201ca0b1c5871b620f5c52484b50c7e216204dc16313fe026c48b89fc83170dac1b9830283071d2c242848b000e3bb4839836504e20eb209ac357158a2ae409a8a44825f0b0478e83a71ae604bc822410182c2134c302810082ff095412c8ce705f60dcc154416381361a744fe40cf8ba61dca059c6070c063f242328934811f3ac4769406d8776364a00fc01f21ba01b424489a680db01b44d287391342019c4cd86db238a1c2c04780910355023e0c5806d9f8a007e05989a719be269400f81630e023b5c4cd401f811e007c0368cdf019e26544ae89970986267c4d2817f1342178c1958a871336264c0a78c97013505fe047801f00da02cc067899512ba265c26189a7133e007404d40cf80720c52059c06d011e007c01c80b3062a2652059ccdf134a04544cd899909f615ac036899f003e25dc047895d006216e426489971a0e0f5c6e3881f10461eb440584ed10ae02046c9406d80da019c44884d1134206a4719817e80db007c0ce866d019e01b405989a50e4a3372036c0cf00da0d9c5d440cf833a19b40d081830316033a0d5c993134e007c4bb808f12ba26446af8f5318d1060e0d089a5134e06740c18d071336007c4bb808f12ba02440d587df1326357c7a98cd4835719b400f808f1da212720d0c6c121ba067433680b30ba22d020cec19d1341060e0d089a10e72175c0c189a48343266c38589a700da058c37d91ae80db06744d081a10df6058c0d489a500ce266c38589a7037201b412e8b2883531bfc38b89a7022a266a0d0c1a1103a26540d0818b033a26840d089971dae341c4cd847b011e257426482d7003e25dc2e5803111523f142e88e1b159e389c4d383cf07e620144058bb915563af441b885d113e33d43c141a1833a06840bfc1a9132a019c4d0817f011e25744cb84c3022a019c4d386c1003e25dc4c9899910ce222c43790dc8353019c26885591f8906860ce89a1003e25dc4c9826d011e25744cd80b3134a06842ee84d5178e265c4d380911322357c6e082e88343067400f81a1011e12720d0c19d019f174405984e1134902ce4cd801f011e264c4d0803912ee25747e285d106ee265426480cf0165067639c83551349060e4cd86fb095e1c047cc89a6803f007c0ce818316e226520c1c01f1f7a007c0c18d07011e25744cd8997097e068423d81a9134a44944c9814f0a9a20c45558725134e0ba417941a98d82437401a801e8343060c00f86fb15b612ba0ced0651341007e00f899b0307019c26886c121ae437200fc01f0306033c0c5ced11349060e5b8808f12ba265c25f85431a0e264c0a78163133e26540c18739054226820c1c01f134a033e27d809a803f023c4ae801f1326053c0b185431a0e265c25f8549106a1f1c5b88bf6803f033c4d28543011e25741708c7d00de26846838997132a007c38b8bf11a69033e047895d132e12fc2a18d070e7226844cf8ed11326058c0a78b7105422652047c1072346033c200808f21b905fe2e88fc482c7264c2578067022a1c0c4d3415f86ce301a0a9c2bf1a9900b64e4810712da074c08a8a0513f2287427d8115140a287401684bf13d500b608a8a05029e00b40088548805b286441a88370f8a2ee46118115140a046c57590d913b6261c23d802c82a30d941b38151000e057c1cc848519562c7a0a8c36506ce001c24286591da61ccc2b28c330a1a32ac13b412b8bca0f24267848d05d63722093c42f141d048688f83e481e7071c0e4912304b231d2076c4151d39027639683231e2a196a042c3fb13d101c64e2901d1b45019e00a873b0ef62a1400a4027813a054a00cc64503462c3a00ac015003201c401384d50a8217bc118401593c200644d28085143a009c4b989f1002a10bc4c64015803201c4013801518fa17c411884d107c10066038801903e2282a00cc071004e25cc00c84b909923b344f040198a86021450e801500e2009c00c901d154215042d290391eb603b44118a5700ce163a076c4ad13e100664f88085143a03b426a8015145640e4079819b003103ce53f8df5066a232a00cc085143a006450a80ed09aa27842d580151456149486740ed802a28ac2928085143a) (ReplayFast.packedGroup 6 0x62e05380b1054a007a096c04b13ce01dc47c89d7098627140328983057212cc411882715c21e445d6909118b502b602589e700ca260c03b80c1138a281405688ed13ae0ad4018842f07ae007c0f48a0704320ae41ff40ad80961224813406580ee030403280ad05b601bc096803b049504b602580ad022b1ce481340ad8096045409680ad059e1a847d68a02825b026c03281690096367c08a8a07140a279c03b8ff11dc2275a08ac0650096279c03b80c1007e394c41d87d9111204540b48d9f1d51045603b80c1007e012c4f3883b0fba1e3c00f80ad01122dc44eb406580ca012c4f38169007e000c4e2833d1b3e01dc0608c7110761f64444812c80ef012c4b481ab1cca012c0c58969035642a439c89c5007e000c502811502d2367c19e8d3d1d5222245dd910b00ed009e3f78889020a0e3458188f5004d070e39291208357062c0258969033f29d4388418b831600520c9cd8f09b2012c01f8b730146464c01e83c71ac20e0a0c5c04b12d2041c8124115809625a439291470e4a1ce42c28aff1dc900b633687231b6e00b4507410d8c7a39ca07bc26d007e000c351868f11c20cd419e8305061637d41068b8b002a032c12c8b8480cf1a844e38a03130a25ac64581fe8097019c360804b0df603dc0e8889111fe0ec426886bb05ba0b1c8a2404b807e000c033811502d21344025889106561d1447f86bb055607c416e8d5f01ae1f644448c690d42333206bc03f0006007c7318d191a9e3f7a025c04b01ae134403386c121ae416a06bc03f0006019c360811502d2134402590d71d26453c5b88e030136035426190a50d42090450740d5867a229c44487c70d82380c3768ffc8097043401f8003022a05a406b833d01aa012c2688193031642944ee84c3033e007c06385d11ea21f9c04d419f822a05a401f83ef0005064e083811502d200fc001833d09a225f44ad84c30326031c00f80b1128e026a0c9c0670d8204540b485d11005062e083811502d200fc001806706160cf4268826d0316031c2e8809b114e223c3b783870572258c120896c831700fc0018067061604540b4833d003e38a43f58aab025b229c04d410d807e000c08a800502d1035e06a856b0096134408a8169137e272c4bd809b020e25844e0803f000614bc12084c31a6e2edc063801e81ab019c869810d01ae00fc0018067022a05a409680d5028b02ec22a40d5813600fc001811500ce05a406b810d025a0cf402586c1003e3b64453888903ee035488c40d780ce434c02580670d82064c01f806709a20aac35e85f90d820ab415c801f01764462025c4d100ce1b0401f8e8501ae453c5b182ad0572007c88c91931a4a028c6b0822f0096129206bc0670d8204540b48e8501ae23e48a7803f000640b4096c30b067a2d8c350826d141e0e1c84e8ff281af035c742810d9ff6019a06bc115007e0b1c00f82dd1d0a000c03386c102d23b643508193138e1a84045896b01ae1fba02ec293022a002c4bf805d04f2027202ec00b12fe0174768820f20b50176005829312fe00fc02e811b0bd60d842bd90a71c76118c818405d801625fc02e91470e4a416a02ec9ed022a279c4e089d305262594264805d015b122400a405d8e46004402e400b815a146408a803f0006002c55f837913ce270400887231a02043400a40ad839a0454149803f000602b404e89e7138227b43918d010926043618287252379027608a803f157e193c04e40ad834e073401f800301360454149837d1da21cc4614801512ca274c23789e707660acc01880ad021a19b43278ef30de6422419a84451cbe1f6c5708a5703c2077c10b826f047e1632086c9e71e8e27b469a8251106502b60a280ad069203bc14c87d90f1103de08a80670e0605a2076c51f04a2345a048c95b237e25fa044c01119b6279a02ec09b04a213ec1fa883300b3151c2a4847b1bc900fe01f805d011218ec04d80731906154c08680e7031602443738ed100b2291c37d816919f23a7432484151b2a221a048c18b002a004404d805d00e6154c641810d01ee04b407383050356082c044863b007e39246ba80910dea05a43e6888710f61eb40cf80ed09e9024602e8073190635d41058e490316154c048810d011200fc0e18cab1c2a10fc3a9865d0392129405182871be603cc582865e8393135426c865e83871bec02e807319060c6c1058e4903160054008809b0aa6043407b807b01ce00fc74e81a9082a13d441587ad0f8e20cc0e184b909aa136424c86b30d5e0f9451b828d1d8e16845fb846f23a1070e02e80730aa6039c04d818b00223a7420a84f510562eec3e38c83021a03dc03d8e3b012206a403c80890c7600fc252828301460a1c35e8df30b2e072458280770d4202120c5c05d00e6154c641810d01ee04b404881ab09a215846ba843d08623a72098c46b08be1582044c68700bb017404491a91cdd017604482f91cde01746d28137007e062c712822b0c6a2afc02c91090236084c0e140918416013c21a408981120c4c55440898136024400a8335007e01cc0448d6d060a35d418e8ead0c763c7c0c5813106e205a4374888710f61eb40cf84351d3a06a420a843103e6004427684fb204d07ce2688560833f00543058cab0c46110421e81d10d921a84816891d0c5a15820c5d1271cd905fe00a911920b607cc70141358972)) (q (ReplayFast.packedGroup 6 0xfc0168b7109aa00e418a802b058e2bb406380730bde39dc0ba817903760a345c580a50f0a036457180bd1f921c94074402b803200b40228b71005601140168b7112320064025803f0e722f3437d872502d2357c04f8ea8805700ac025803f002a004401d809b1daa13ec0e8914d09260104415800c8083007c015803f00061f643e3890b012246fc62789608077012c0088d9f00ed00b601f802d179a1c940b486fb0e72011400c802b009633ec7c3888d174600ec4e489db13d612ec414403b805600640168041008a1ce45e686fb0e4a00ec01f816905b63eb467d8f8711121f1c03380591fde276410e8b9880cf2f3439281690e72429405789ed097e3f5a02cc63d1f0e2224446813d1746019a01dc03f000605a401d80190056012c00f91051abe194475488891116223444787d918462e8c3b788d9121618f42d880590c6e019e081896480b300ac025803f00060d1c294852b0cae3d2445c89651a8202b2020c03f000600b45e6872502d21bec39c8045003200ac0258041003e24646af80770ca2141c1808379021a0d4a020c73919be0b1c2fc80730d7a12643198e76805b012c01f802d1b3e074404e82c700e6010404b402d80e2011401f8067005a0274163807309be05d404b402d810a0054015809b09f6012c0088019007e000c016805915da007c0b2914d1a460172016c02b1392261c4ed8a19005a25b202cc4b9005613ec02c89c113a635ac4f6815b12fd016601584fb0096004400c80bb13ba258c4df897d11be01646da80f6817700ac27d8d23192e272c0a790a4810b0054025801905b6332c09a86ba80cf00540258071007e000c00c816900ce0b6c6658f79229e416c25c80d50135019e00c8169002a012c008803f00060114015807700ce043c5768f87013612e405d4071802a1bec038801900961d4c022803b00ce092c0428f79097205fa033c0150096004400c8169007e000c022802b021e01dc04d806707b6078c4e08961137e16e425f81ac80cf0054015809b003205a401f8003009600440878085017612e435e85e300cd02ee447876f111a2e8c44487c709f63d5c6e3909712c624a44df407782d200fc6af891900ed027e5df80d6810b05a401f801900960aac16d82c71abe004403bd0bb01ad01c637d8015008a0064015804b007e000c04d872d00e20b6c1638165229a124c0088da10976248441a40718e5a006403880770d7a32d403a85f880ef011400c84b9196a005402580c880e30a3414480a5007e3dfc1998e6901bd011602582dd008a2dcc0518b370e4a01c4225803c80e3028c26c82dd15be012c5b9803f080a38441468d6109490116083801900e2011416e804b09b23de2038c04b00e2067c0c9407185ba01c403b8c89080101de00c804b0ea63b92038c019008900d604f918a803300d4025803f0d460214038801880c700fc0324019807e01dc01a806312fe0064032896480332704015873913da1c8c01f8003003e0ab419e801904da093436d868f0e1e1fbc3f687eb0f8a1f643d28aab095634645218b03033618ec3b3859d0f4e1ec42ee809513a605c45d640ad855e053c39190e904862492031c0351f7a1c940b48e9309721ce403b802b007e01945b88cfb138200ac4f68723007e000c21c88311556334c372801f0c762ba201ac0770056012c01f8003002a02b44e989c100220194031871b061625944f684c9087220f43b786a11a5627a401a897e815b44cc00a88f914e2033c03182c7094502160e1820c80ef00fc032802b0096000c04d8071003e018c03b80350ba2033c270801503a245340b28da1106a20f43e3876f237e02b40484077809600fc03b86fb2242367a03bc071003e026c01f806500560d1c0018077179a1c940b48d5f167e2224443888b111a1f643e387ad18462e8c46c8085237e36644b088a10176194425d8d310a6e149c46b40bb813601c400f802b007e000c59f88890f8e46fc447876f0fb201945b885dd12322e7c207407780e200fc032804b002a01dc2519120815b022c4b0407780e200fc032804b0ea63ef4538815480e300fc0a2406581760e7a031c0710f2d00ae025803f0006271403b80c100ca260c0158063140e279c163801f10761f643f7808b002a122401582c7003e012c01f800300ee03044f3883b0fb222240b48d9f19f2334a038c739002a0b1c1aa406380961ce400a802b00ee030401f89e70022018c44480711daa275c16384c3113101c6025803f000601c40b440638096279c01f802b00ee03043ec82c7107500ae025806300560454503402b809600ac6cf8169007e000c4e2833d015a33e437140ad80ca018c0258b8f138a260c01f8003005605a413689e7067a367c03b82b90182222444787c50fb21dbc41d8387060a2e2c0be821d03b5018e0158169009600fc00189c5067a367c03b806513060ae4460856b015a28140318a071a7a3aa413685b31116223c611876f222a1a0c1c38105043e10b4185880880c7012c0568a05005605a44f38d9f138a00fc00187390bc6005435e80110972368c8ab888900c6275a056c04b015a1e5c50340ad97fe1744015804b0cda13843a9402b80ee012c4e2806513060ae4060803f13ce02b468988f9140e0af44eb8031025a066c5d787c3149600ac41d412d815a344c0258a0700ee279c0c58af90259) (q (ReplayFast.packedGroup 6 0x268c8cf89cc802b193c30c80190e6600540168c07135e14f40c18fb0805b00640a8801580321ccc3278619002a088424286010916107200cc0190c9e00ae30c801f973a01ca00cc02b0c9e006439a86f08033193c30c8601002a00bc08485811c7600b42f284590bce169400c802b003e0a7404d822114be1bec3e988690b0e1a740cb402f8c9e18643008015005a179422c80190bce007c14e82530ae63ec40ec869d015100b630c802c8033193c30c8601002a00642f2802d8afa143c6cd40198c9e1864300801508b2092432786190c02116401580150bce00f400c8c070e6a01547d8815f1ec61a5c08483990b0202fc07184a101b500662f3864f0c32180400c8459003e005411087270d3a42fc8c98573021100ae32786190c020054231807d1c7641ba00fc68b0c9e186430084590056000c4ef8a09082a27bc48780191436237411d801e8057005430c864f0e4e2b5c110401f8006026c4878a2719ee13b200cd1910b9e048200ac6191f3d004600188bb1399002e74c8073114606c48234009800627bc6f68ba680071a8c00c80390016000c1068e830622021a001c02b003e00647688015007e002c032801100723b5c00480030db60d2c7a786e311121f1c017802d0056007c01c80191da23b5c36d8f4f002200fc001834b0dc622345d188890f8e005404d800909f646fc5e090a4805b00ac00f803900323b4476b86db1e9e004401f800306961b8c4468ba3002a026c005806500120fa44f389ed005a0b2a015c03f028a002e04d8019008a002c7fe800b13d6006476b8a05001212ec01c8a1908f600441f4856b020e018c038896d217a261c00a80311e1613ec722883510662ee43d68d4510ae020427640118a32002c00c8ed700220d4c015805c801700e400c8ed700120fa401f80030b0a01640e680670bf201c4025800b0db63d3c002400b809600241f480590b0a0064351820d0e62002c075801e8097006476b803900120fa402c81cd0b0a019c2fc8071002a00441eb804b098600c42dc8b33100a0fc41dd811b05e901c600c873d151d019e00480590b72161401c80191dae2b3c5668c5f02d21bec00a801100ce01c469e88ea80e3002403380191dae317c00a82d700222b3c2c286bd09722b3437d816900b216e401c803f16f601c444481ad0aad01c6004806707ae006416b86bd09722b3c0b480390f8e3f5a033c0191dae317c00a82d700222b3c35e84b9159a1bec0b480590012012c01885b9007200fc00189ed1172279c31e847b0dbe0344444888b111a2ee46118ba307aa36ac3c1404b809600e4004807102d2429400c8ed700ce25a400a8b7b12c9003627d88870f5a0032033c059039a161401c800907d2006468481070bf1016600c805900ee35ac384806680ef026c02c807100ba05a401c90a500323b5c00480770df61cf460784bb12d2041c813407780e205a401c90a500323b5c00480ff163a25a425c870b003901c60048039214a006476b809b18523e9c02589691ad60054008871709f6348a02cc0590096019e00c897f20b6018e2f5827480bb006476b8cf880b3030400c8ed705ae002401f800309860f5c02e816900b20cd41a5801f1bea0a8c0cd80a709661f1c4448067002a004401c80191dae3d3c0b48009181e281c031806f8b56433a033c0191dae03ec62f406382d200e400c8009002a2dec17f80fd1311017600484c300323b5c025801500222cac40f809b0f5a08cc00c8ed70096260c107902680b3002401c80191dae0164503805d1fe2026a02ec6db0072006476b804080b31b6c01c80191dae002451c80418df63bd201cc01905ae1e5c39c8453211e006439c845320b600e400c8bcf09722a1c2d28ed70e72005400882d700120fa46188041046a007a020c00900323b5c39c83e918621d1c6258453007e0a4c14b403980320b5c3cb800907d230c43a38c4b08a63b5c6bc801f008200e44b581271309010600c800907d23b5c6bc801f05ae1e5c02040398e721a8400a402f811225a2015c1d300290026004802b007213540258019005e416a025ced1003100e600c87312282012c4f4402b93a6002600c800900563b5c4eb402b89aa006416b801911d21aec55a8749204d002600c802b059a00e42a084d511d223e454e8a9b1f821bec0b4809b00ba0164004405d8032135416688f91f822a6c2a080731cee05d40bc8b8b07260a8c05e807b1f92389202cc01501da18f4847403980323b4401c806308aa00aa01cce03003200ac0788015003200ac6b789dd0e2e00e485e897d13b622d40b4863d112e2224443888b17761eb461190e31b7e071c6d5809b068e00fc00184fb06a100e600c802b059a3eb4701402b803200ac07a8039080211447014039803203d48958daf01c100ae00f801900b200ac76884d50032150401c801f00ba0c547d380150a8600fc00181691e9e4464058867f0199017640e80188057007c02c803f00060d1c00c86a312fa00ac4b180b10566026c4518bb7104e08343c6873114aa0a6419a81a71926276a02cc01905c201bc01589630162026c00c8c7d05c201bc4ee803f0006228c3e3888900b205a43858b3e80b30064170806f041e2764025c6a1008b3b4400a404180ba27aa016c02b005a2592015c4bb005500ee3918d2a805b13244e9402b897e258a00cc0450032) (ReplayFast.packedGroup 6 0x28c26984a51b7a429a04ec06300fa019402e80ff0136251c7f880a700aa3c4404e4099844a083419e809100c6043c06384a91112223c3e3876f124a01748c982c500e612c40ba9046805f2f340028087005e142c39f8c150dae3a346c3807d041a01cc3058627014a05ec04d81b9012e000c5d0806302e2060c31d805500bf1824894841c805f02640028087006a02b466f81cf00963ca403e8d2500ba02440a780890dae3a3430586290c4e0294147828b02fa0b0c6fe810f012e000c7638ba100be09b4113846d044a00bc34787ef0fe2210c611857117360eec31d84a50c12027c20e846101e902b65e680850c3606f204cc0051a4a0174043803500ca026403e80ad0a1630547468d87041a0294147828b00c605f41618097008a2eb43e183af1556026c6e88054815b349466f81cf00e902660328d2500ba1cfc794861b012202b410686d7029e13dc04d8c570a3e06442a48097106a20c4018879f1556034c1ed86e30132089419a8e86813b01141d7405f8a9a217c61b402f866a3eec37c863b0cee22fc07c40238586064a002c087006a337c0258bcd004601f4017850b0e52083407480050146134c03f84a50136025c00180630776229c1368889111e210c3b78387060a1b5c2aa8b56800b2f34017872901d208342858081010e01740398039063e0894002809b151a226a01cce8d014a0a3c01bc28b030e0272017c023179a337c0438035010a00bc0e780a3179a020401b8305063e381c3658225021601f403f8097008a340402a82370cba00e201bc0a30db6024403e804b01021b5c305805f09ae00dc5ab84a5012e000c0be83bb04da15c442288410f961dbc42d8e1f16ea30dc63781a3034e11cc325405f8dae3a3402d810f012201f404080650206031c23d805f044a0194305806300fa0f645ab8e11012e01147638c5310ba1f6423480f080bf0194031805f07b201540a58096805f073c0408087005e089402e80630152043c86640759d1a1b5c0528e4f021900be18f87e51d1a189c11880a5013a01d47c64023979a020404380350e7e3ca430d8091041a03a40cc80a3016a13dc04d8c570a2a1b340118eb70a3e025c44488870fb21eb4017822501d61934672822301a100be10181551f86039c0178dcc816b028c04880810fca3f4c36b822502160c14031810f05d203344448887111a223c05a87d90f8e1e945d1876f052a31b41768389070e05cc0a68211035a047a0cccf29041a1cfc048808700ba0204114806280bf028c79481ab07b2017c763804508d104460888072806b07241558193006a337c00882bb0d3e2612085c3c5125500d630b81c919be0aac01a80a70332464c692822f02163b1c15241b18556064a0ccc2ab0392021c02e82b9033100d604381c9006a042c04b82b900ba464c0518d2509ae08bc7038c5720ed042e1558193039100d60e482ab021600d40ccc097032701cc03f8111836239da01acf2900fa040c032808703920aac0e682b9007a011402e91930146349401a822f0332381c62b819300c601541eb8111094a12e42698e0f096602440ea882308f63272088c497087e3b04711410b80c6083404381c90556026c08584b9018e03fc285807f2326028c69284a51742381c6de843f0c0d042e4a38335067a089418f82fd05160a2408581111d19072600c807f032f065c51a8086838f06fc73b414982921f220d9c4fb03e906260c481b31be5001e00382072275070e038806500fa0244064810f018e11ec27d82510b5106de33481b683770a2c1478195013906b603280910112018c0638db11a621eea0d5c31f16ad056e0f680fe811b182c32e801f00871974301823702b6072c046841d00863eea0adc237225201ca047c08f0de9051626387210b8e1ab44398ba30522051c0ad84f708f644d404d8d3110ea1dbc434858710e2308c36d8f3307a6214c428864b048e19ba095c12b028a067e43b8c1a832f28cc04082ad012d064e0df8940831719f42168682830716cc0c140ed8e0203b20b2c14302c9017e02f869483071c34102417f897609ea0b8c70d1ba901e603c827c826b04d43f440f781ee45f20b4c0e322bd04260848ffe82cb14c456e415f81c63fd20a9c5cd02a5009638e802482b7171c340400180020e720aac05f22b505462f0893c828b135c55240dd89a6037209ed06100e104d6488804a825b18948ba41278e52390a083c10701c504967c8807082434584038411b955e012a08ac5af0b19000e00185c2821f000c487410d800630fa014c003005104260018f18820f000c2484103800616ea07fc0031a3903ee001812481ef000c7cd40f580061032078c003040103ae001906c81d3000c80b40e380063e5a070c0031f11037e0018f8a81b3000c7ae40d780063d8206ac0030ab503460018bd28193000c7a240c780063d9a05fc0031d3502ee0018cc2815f000c5fd40ad80063322054c0031209027e00183fc813b000c17340978006262a048c0031411022600188d0810f000c4e6408580061d52040c003134501f60018a2080f7000c3a6407780061d42038c003144d019e001875680cb000c4ef4063800627ba02ec00312e1016600185fa80ab000c50d404b8006284a022c0030bf900fe0018a2e802b000c00a8f291f1d00e6090859a805f1054278402d80063e3a00cc0031dbe)))) (q (q (ReplayFast.packedGroup 6 0x4c01a805d021e00e40028ad7002608340208057044a00040408cd311121f64019834b012e0acc52a80628003001456b8cdf0072004c1068033000a165419480410096000c03e802f00aa18f403180050652024401980970a4a1b7c44487c7177640646df90e30c8e39f404d80a900ba000445b4013802600e675f80048027337c00980d6805f0b0401c803a8027337c8ce802f000a165419480130082010c34f811b12d60114001898500760afc5078f490d5a18f482f4045805e001486583290322029462b8e8c807300e478e8c5c808700141948d25005d00ee16080391e3a04bc0e08efe80732e84733809d196500be0178035800a0ca473e402f805e00cc67480030026010434f899d023626cc356886915563d246694033800a0ca4622402f80ae0012009c181000900461618ca8801f062c0268682800f0ce46ee40058c2e00d400280071c0e0cbc198851319be003c051806f00223ca4009802f23260b1401980a70472040c06386ad10d2161c04d8ba504cd00ce15182a506ea3b1c0b381e501b500be0028035000e381c2898cdf001e01bc0088f290206004c06386ad10e62e8c4348587149621c4611886b0f5a026c060841f063e00bc45889a9138226fc4e589c50cae264c799847b1b320a4409183d30efa1e04650821a805f001401a80071c0e144c66f800f00de004479481030026031c356887114ae21a418f80331ca600e40178997066e26b2017c5870136146c0178337115226546e381448067001466f8239006a001c18280051c0e144c66f800f00de004479481030026031c35688750ede0e241c388690b0e292c04d841f04ce05340a38f3300660994135869f0ef20f4c4ec4033879e44e412d8f50805f026c28d88ad136e26444d581630289004e01d8ec0802300440038e070a260014007806f0146337c18f8305006a004c0638043058a00bc43488751556161c3b78bcd010a026c0198335008a01d415180a7174a0222019c0c700660e244f189f3141a05046e388a3143e029c2ed916a811327cc6d189ac808b283419e89b0805f00bc0394043800e381c289800f00de001400980c719be0c7c01a8d5f01360224356807f0b31004e0038e070a26003c03780a319be0cbc18f8305006a134c03f803b094a2bbc6de8013214e464a009c0451abe1804303863b072211a432a8109026231ac0a087f4801f001c009800f008602a47948cdf000a00d405980b5015a1ab205ac00302a200fa056c005000e0c1466f800f1e52004c02180ac8167001c009800f008602a47948cdf060a001401a81030d5a02b643a876f01321a7c07b409985860442021ce070a260cc43948ec1024e10f4099816b0aca14ec29e81cb126a3eea007c011001e001c66f831f060a001401a869f01ae25ac50189e9013226ca017c02f0d5a06fc2d28468801f004c0038e070a26003c1e284cf00e6129439f8627050639dc0df81790165003e39f800719be0c7c0028f5f000e381c66f8103083e0c14002803501fe1ab4434887310ea2aac589876f001e026c02180b5018602b44e888a7138102b61c380ad0711030e356886915562c0c06b40b592ca229c4ba40ad8286052204fc3d30a5a12b2021ca25114e27b2009c00719be0c7c002809b0026099c34f89e90a3604d201ccfd5136d004e0eb8007063e337c002809b1d32035c297869f0269001e0e780070146337c1ec80131e52000c3cc86db051e05f46928005006a1b5c74c829d0c161ab434f887110d2271c501899d142226147bd8c2315c2161c2938b9b03b6115c12281e68027073c021800701460a3c1ec8cdf09ae34945e680050dae3a3425280731d32026c305861b02ea0214001869f02ba271c50b8a11130a04740c181711e72283c31d80dd07f2168a003c1cf000a00d436b8e8d1b0e182c30d80a5000e1e6401c828f05160b0c0018ba101521ab46fd886b10e221cc43a884118462e8c3b780130d3e25ac4e38a03142226140ee89b280bf197402f4037883a1822003ce8d014a1b5c30d86270c16361c5e68005010a01cc74c809b037200dc0bd8177000e1a7c4e38a17142226140c18a0e800f027420e800702ae047446781371811027689485b4806f01cc01b8e208087073c021408990d22aac01980d680eb146c28f89f28087361c021879900ea010c3cc809b1b0e1b5c30d8103179a001401a80c70d5a21a42c38073037201fc0ba804508d2099c34f89d913d2371c50740439b0e1b5c30d81031d1a02945e68005006a021401d80ff0d5a21c45708043051e0a2c0be82c3008a0ebc04d8e9901861a7c4b589d9142e3fc450840439b0e1b5c5e6861b010a00ec01cc03900e500ee05184d30ff100ce56488a713cd00be8b486ac800b00d40438005179a00bc182831f1c0e1b3466f86cb044a00cc1e2806300de027404d8f29182a024408780a9008601cc0b6802300aa01740a7807d0112025c01d88e70fde15343e3846d095a0f3c07a409d9c0e2f34366806f00ba018c1e2831f044a1b2c1978305041a0264048873f099e01cc25282831cee0e440df80b281330cf47dc84a880df028c085403380960224032809901363ca460a807d0206024423d8063021e031c021805503ea0f5c6e3806f02fe13f45f788230f8e09140a781470c7e308c41a82d300650266112820d067a026439f809d2326) (q (ReplayFast.packedGroup 6 0xdbc43b802f814a3e3200dc00b18f200dc005801b0626005c7b482c106ae3c8c06588cf054d0096005801700e6082c0df81c7013a37cc140836a80370d641048e48802f011c34e8045002e035c00d85c900a200ca00bc0470d3a01140178057019a002c016806b002e21c46118025008601440198c370146013c0398bb10072063c6ba80e7079606ba012c025002d01ae016800b0c16028c03981a91761005e34e8035005a00bc0358017008e033403b40258d3a00d40128033005a01ac0378fe3009e00e203bc6ad009e130401c406b83da00b200fc65d003d00fe1e58d748037011c01f916d1212006c086405185b232a2023c015001600b4020809b0d3a00ec016802f010a010c0698039006a03d426087e703da0382020c0a310fa35d40ce403781e63f62017d00b0015009622880ae803716bc784400b804a002c00d800b0556028c0c680ae804f058405c4025801601fc012869d004100960d8800a804301bc15b804a80371a7401982bf0095005e02b82b100dd002e0058017003600dc0668fa10111006e00b80370191005e34e802f00ee002c013809b005a00d402880390982011c02285c70d5a21a443988751496161c5d1876f002e01bc04f801b00ae01ec07c8b8116fe066c02580b7004200cc1368e2903460414183875f10aa1b3c27c8e44804317548cd8195036e09fc0f7401b802e15a40378039098201142e386ad10d2161c52588711846026c36d858500d23e84305804101ce3ccc293802502120f4c32540178072130402285c70d5a21a42c3887115c2308c04d858505260044046802101ba07b401c84c108ae00cc022805704da171c025801b002e00c40a9816f047e2432028c00b005a004c0134047802a009a010c10b01362bdc01080a7174a0102013c69d005e00ec01b804500f200e42e380270166011c01a84c11475011e03785c7007600d426086ad10d621a43d28aab14963af41a6810700a23464389806b0f561f440234027805a1a7401b804500f200e42e3803b005e002c2c28293002200cc04d809500ae02b4013815b17d9009e13685c710d22aac1a68b0302062b2403587c110e22c2c5708bcb004d025601d803502b614bc35688691556161c5f286e2808f02540b981fd042a011c8684037801600dc0164099819e00b203cc02d019e002a038c071049d008639b802080db0b541ad4069846e1974301813b1bb21542024c87d1dda173c8788061014a067201bc5cf21e208f41c8804880430b041b1805300f23292007c00f0191004e2e9865d025a32bc5a8859b07220f8c01b400f802602ea005c69d0086036c07a80390042012c01a84c5001e02d402285af0016037c0668c2b00d221c4058880b00de00b4025809901b201b401940df808600e401a81fb00de10bc01980fd0059036e34e802d0792036605082f4804302d434e8045008616bc005800f0042033401a80d3007213043568869149600b422881ed01b1034e027802c8043034c08c82df0041034e26980a305aa0584072807f0079002e34e80d3001e02d4017804b01ee036c0718057008601142d780890d5a21d43b78873174621a42c388711846010404d80df008a026c08080330586002a080c0770251036e02180450b5e022435688690b0e010404d80db01bf01bc8df803481b7010404d8af7014e2e9401a40d3816a022404d869d0086011402085af005a013c01c84c70d5a21a42c38dc70069013e1e480a309ae129403982f5009e2ec205ac015001f00b405a80850d3a010c017803b015a036c078804501a616bc44e88891116223c5dd8b0b18461dbc08a858b01be01142d7805700ee00cc06e886d1e5609b40d2821f08920fac1848825001d036e080869d016a00b40508af11836036a080c69d007602d4056802f010a00b40218159006616dc33680a1183600d401c80f502b628e45f68d6310e221a40f6880b14ae2aac0258d5b020e10a205ac69d008602d402285af01e2032401d802f005a030403780b31a722c3c44481a7161600cc06fc2eb08a200e4615804a8183047c01640b58d3a00b42538033008602d40958101023600d401c804b085e01ba05ac69d005a129c019809b007600bc02180c10082147c05a806f0fee2efc66940b58d3a00ec04d80410a3e0304021802d094e00cc2db80df02221ab45d580b4823f0b046768113822604761e5862305e9046e1608ced10ee06840894111858233b40cf410d836a262202dc2c100b60c9c82e90b71e1d042e1b18bb282070d3c08141099942326a083c539069e1b8a047c08f1f2a1bc2081c5350dc5000600081c281f3000481740f7800204f200dc001003503d6000903881e3000458a40e780022cea071c0011fb903860008ff681bf000409240dd800205a206dc001217d0366000869081af000409040d38002057a066c00101c500b6000802c8193000407040c38002037a060c00101b102d60008fbe816700042af40af80023d92056c0011f65022600080c8810b0004057407b800239ea03bc00111a901d6000807a80e3000403b406f80022692033c00100e1015e00089ce809b0004033404b800225ca022c0011445010e0008a1c80830004505403b800228aa01cc00113c100d600089f0806700044c6402f800226ea009c001002a3e8407140058a5e32fa001c107000300140c0800515ae) (ReplayFast.packedGroup 5 0x9b415c8017002a002400580050136021c048804d09f6053c0158025044900ae00480050016021c066830b08ea3f3200bc60b05e9000e002802f01360154001802d00c6005c0328317000a0024005800d012202240d94017800a020404d80050016018c00b804f0122043c02e80a900562e9a001c00900160034002802f0136015400182c103f6014c04884fb005a03f4031857303ea07140328e1b207619e2017c009001a001401780810136015400880650b62083431e80c3019203f404b81a717d6018a017c009000a004406180fd00b20b046768d568023001400880c3002f0f2400ac4cf05ea351c70a8c33014a1292008c00d0016001402a820d0c7a0244076809a801b0024002807c8013005401685cf001a00243298733011d0026002802d002a173c031809b002e021c0678065041a021429780110102231c44487d90f8e002402e84510082065c2348b430449004601680150b9e0042006c015005a033c006809b0ca646441e7800500160244031810f018e12b4015c251103d004606783ae801b001400580170122021c10680110102026c75b851f0019004600b802d002a173c878887d019e004430c8070802f0054024802c802b005400b402980160c2c19d80ef05dd008600283d707e22014407858702ca2cac01484e50771005e0028017010a00840168047012e026c10680550c32306c03285b900c614bc015863b11d500860028225013600b410680550c322bc460d809700ca005c0438085067a018c1eb88a70fce222407f87d903da03aa00bc005005a015403180050c32306c0328af1012e01b408d805d085e0202005c067000b001434e800b008a035c2e480210065002e016869d002e001400580cf008e00e42e680328043002c00b818900e5005e01680050d3a010c2d785b7008a2bc40194005800a00b40058017003f01cc0c7801f0c4600bc70a4017802e1a74025802100ae010c0058005005a028400a80cd006a36444348587007e01bc72b8679007100fe06c803f00a30db42b7403b823a35d2012c36d233222cc03991270272154a010c00b000a0d7400dc3130add001634e803b002e012c016801b01f600940378021000a015c04286ad10d2292c44d8034800b1a7400b8025004201bc016801b01f600ec02880c90d5a21a42c38017009600d4002809a804b009400dc69d00d603c400d808500ae00ec00b804b006a36444348aab1c9a026a035c02d00d6002c023803680d7026c34e802d0036021402b80430076005c02580a1183600d407a815b1b2214bc694401b803600b2028c569047a173c30c864d027618042cf8caf1789011e0ca85e7018a))) (q (ReplayFast.packedGroup 4 0x76001802d0032004c008806880330024001800d00160014112802d0022025c007820d0032020400e8087032e0c2c136808b1d3e1fbc0fc87d91602066c8d3401d800a083411280190102026c0028003005a004404b806d00ba03ec09f80628033002c00280090006089400c820d010e0cf4185809b0022025c016800f03da017400a87eb1556229c03140198022007400c803d00060b0401381c700e500760048005044a01d400e8087001a001400580910032019423d820d013613ec28f80c70ac50076004802d00b6044c01640198132000a00bc3af00050046001802d0baa033c11640078b0a000e004800b000a001c001801101aa00dc0164011800a00b40038003032a114402e801905d601940318011044a00ec0dd8289014a355c08e8e1500c207ac0c280728023001402a8003010e001c04083371619001e0168017000e00ec028400780120014005800d0006021c112830b0136015400880650b6200b40668073004605b40c78063012e07b402c83d700ba03fc2be857f057200c430583bb1b26201c402880f10f6161c3b78fcd150612cc00380ab0041005e002820d00120014006801100ca00b400180cd00aa018c0f6809b01fe007200ac009000a003404380cd1a5d00460068005002200b400180870106013c1e4809700ba) (q (ReplayFast.packedGroup 3 0xc140168cb501a1004e0018009000200b4067801700e602fc8794007801600240028003013603040408063000200b4007900b00ba03ec0588947066a006a000c009000600140058007001a00b40088097001e089400c86db0136004c03285cb0042008c04380010102065c04587ef0fda1fc43ec87a5184600a46298b9b08e2024a000c009000a000c0058019013600b400980010cba3c9c00e8623044a008c043830b0022025c0f6807300ba02f402f8c0903f20cd46c48014803b000c01680190026197411b801d1bb2045a011c003000a002401680190026026c18b80008043000c016801900260044305808d00d1) (ReplayFast.packedGroup 1 0x3005a000400f800900060014005800d041a001c043800f002603a40088197012e09b4031809b0102231c447876f070e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471393 : (runProg 6 (evenMask 217) (s2471393,get4 s2471393 0) p2471393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h90 h105 h106 h117 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s2471393 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u117 Z1037 117),(R Z4139 u109 109),(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1839,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨Z315,Z3878,Z315,Z315⟩,(R u90 Z1306 90),Z2035,Z2883⟩,⟨⟨(R u6 Z641 6),(R Z3962 u109 109),(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1479 u89 89) u125 125),Z2339,Z3267⟩,⟨⟨Z858,(R Z4039 u109 109),Z858,Z858⟩,Z1595,(R (R Z2592 u113 113) u122 122),Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3719,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1086 70),Z4162,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1909 6),(R u117 Z2784 117)⟩,⟨⟨(R u106 Z460 106),Z3903,(R u106 Z460 106),(R u106 Z460 106)⟩,(R (R Z1370 u89 89) u123 123),(R u106 Z2158 106),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u7 Z691 7),Z3980,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1516,Z2386,Z3283⟩,⟨⟨Z902,Z4073,Z902,Z902⟩,Z1626,(R (R Z2644 u113 113) u123 123),Z3436⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3776,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1122 7),(R u70 Z1951 70),Z2813⟩,⟨⟨Z527,Z3923,Z527,Z527⟩,(R u90 Z1402 90),Z2231,Z3158⟩,⟨⟨Z739,Z4000,Z739,Z739⟩,Z1540,(R (R Z2434 u107 107) u109 109),Z3305⟩,⟨⟨Z942,(R Z4092 u107 107),Z942,Z942⟩,(R Z1715 u42 42),Z2661,Z3505⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3830,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1168,(R u71 Z1997 71),(R u117 Z2845 117)⟩,⟨⟨Z577,Z3942,Z577,Z577⟩,Z1419,Z2269,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z784,Z4019,Z784,Z784⟩,Z1566,Z2483,Z3321⟩,⟨⟨Z976,Z4111,Z976,Z976⟩,Z1772,Z2683,Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3654,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨(R u117 Z1045 117),Z4144,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1846,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3883,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2049,Z2890⟩,⟨⟨(R u6 Z650 6),Z3966,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1484,(R u106 Z2366 106),Z3271⟩,⟨⟨Z875,Z4044,Z875,Z875⟩,Z1610,Z2613,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3735,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1095 70),Z4166,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1918 6),(R u117 Z2788 117)⟩,⟨⟨Z477,Z3909,Z477,Z477⟩,(R (R Z1374 u89 89) u123 123),Z2177,(R u58 Z3066 58)⟩,⟨⟨(R u7 Z706 7),Z3986,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u90 Z1520 90),Z2390,Z3293⟩,⟨⟨Z911,Z4077,Z911,Z911⟩,Z1635,Z2649,Z3445⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3787,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1139 71),(R u7 Z1965 7),Z2824⟩,⟨⟨Z545,Z3927,Z545,Z545⟩,Z1406,Z2241,(R Z3182 u61 61)⟩,⟨⟨Z751,Z4004,Z751,Z751⟩,Z1546,Z2458,Z3309⟩,⟨⟨Z949,Z4096,Z949,Z949⟩,(R u106 Z1733 106),Z2665,Z3514⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3858,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1176,(R u71 Z2003 71),Z2850⟩,⟨⟨Z584,Z3946,Z584,Z584⟩,Z1428,Z2285,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z790,Z4024,Z790,Z790⟩,Z1571,Z2487,Z3333⟩,⟨⟨Z990,(R Z4125 u107 107),Z990,Z990⟩,Z1799,Z2687,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3661,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1060 6),Z4149,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1850,Z2766⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3895,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R u90 Z1321 90) u122 122),Z2060,Z2906⟩,⟨⟨(R u70 Z670 70),Z3972,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1506 u26 26),Z2371,Z3275⟩,⟨⟨(R u90 Z882 90),Z4063,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1614,(R Z2619 u59 59),Z3405⟩⟩,⟨⟨⟨Z161,Z3758,Z161,Z161⟩,(R u70 Z1102 70),(R u70 Z1935 70),Z2793⟩,⟨⟨Z484,Z3913,Z484,Z484⟩,Z1382,(R (R Z2193 u41 41) u59 59),Z3096⟩,⟨⟨(R u71 Z720 71),Z3990,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u90 Z1526 90),Z2395,Z3297⟩,⟨⟨Z926,Z4082,Z926,Z926⟩,Z1639,Z2653,Z3467⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3813,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1148 71),(R u7 Z1974 7),(R u117 Z2836 117)⟩,⟨⟨Z552,Z3933,Z552,Z552⟩,Z1411,(R u106 Z2261 106),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z760,Z4010,Z760,Z760⟩,Z1552,Z2462,Z3313⟩,⟨⟨Z957,Z4101,Z957,Z957⟩,Z1748,Z2675,Z3524⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3862,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1198,Z2017,Z2863⟩,⟨⟨Z599,Z3952,Z599,Z599⟩,(R Z1452 u61 61),(R Z2300 u61 61),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u1 Z798 1),Z4029,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1576,(R Z2564 u49 49),Z3341⟩,⟨⟨Z1000,(R Z4130 u107 107),Z1000,Z1000⟩,Z1823,Z2691,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3690,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1071 6),Z4154,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1876 u5 5) u53 53),(R u117 Z2780 117)⟩,⟨⟨Z421,Z3899,Z421,Z421⟩,(R (R Z1346 u25 25) u59 59),(R u106 (R u105 Z2147 105) 106),Z2910⟩,⟨⟨(R u70 Z677 70),Z3976,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1511,Z2382,Z3279⟩,⟨⟨Z894,(R Z4068 u109 109),Z894,Z894⟩,Z1621,Z2630,Z3424⟩⟩,⟨⟨⟨Z188,Z3762,Z188,Z188⟩,(R u7 Z1113 7),(R u70 Z1944 70),Z2805⟩,⟨⟨Z495,(R Z3919 u107 107),Z495,Z495⟩,Z1392,Z2223,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z727 71),(R Z3996 u107 107),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1536,Z2401,Z3301⟩,⟨⟨Z933,Z4087,Z933,Z933⟩,(R (R Z1661 u41 41) u49 49),Z2657,Z3489⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3826,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1155 71),(R u71 Z1988 71),Z2840⟩,⟨⟨Z567,Z3937,Z567,Z567⟩,(R u90 Z1415 90),(R u106 Z2265 106),(R Z3210 u122 122)⟩,⟨⟨Z775,Z4014,Z775,Z775⟩,Z1562,Z2475,Z3317⟩,⟨⟨Z972,Z4106,Z972,Z972⟩,Z1760,Z2679,Z3575⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3868,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1207,Z2025,Z2878⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z3956,(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,Z1468,Z2331,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4034,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1584,Z2586,Z3373⟩,⟨⟨Z1004,(R Z4134 u109 109),Z1004,Z1004⟩,Z1829,Z2696,Z3623⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3651,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u117 Z1039 117),Z4140,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1840,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3880,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u90 Z1307 90),Z2038,Z2884⟩,⟨⟨(R u6 Z642 6),Z3963,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1480 u89 89) u125 125),Z2343,Z3268⟩,⟨⟨(R Z870 u26 26),Z4040,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1598,(R Z2593 u122 122),Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3721,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1089 70),Z4163,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1912 6),(R u117 Z2785 117)⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3904,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,(R (R Z1371 u89 89) u123 123),(R u106 Z2161 106),Z3052⟩,⟨⟨(R u7 Z694 7),Z3981,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1517,Z2387,Z3284⟩,⟨⟨Z903,Z4074,Z903,Z903⟩,Z1628,(R (R Z2646 u113 113) u123 123),Z3437⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3778,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1127 7),Z1952,Z2814⟩,⟨⟨Z533,Z3924,Z533,Z533⟩,(R u90 Z1403 90),Z2232,(R u58 Z3176 58)⟩,⟨⟨Z745,Z4001,Z745,Z745⟩,Z1541,Z2435,Z3306⟩,⟨⟨Z945,(R Z4093 u109 109),Z945,Z945⟩,(R Z1718 u42 42),Z2662,Z3508⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3831,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1170,(R u71 Z1999 71),(R u117 Z2846 117)⟩,⟨⟨Z578,Z3943,Z578,Z578⟩,Z1420,(R Z2274 u107 107),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z786,Z4020,Z786,Z786⟩,Z1567,Z2484,Z3324⟩,⟨⟨Z977,Z4112,Z977,Z977⟩,Z1778,Z2684,Z3593⟩⟩⟩,⟨⟨⟨⟨Z35,Z3656,Z35,Z35⟩,⟨(R u117 Z1048 117),Z4145,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1847,Z2753⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3884,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2051,Z2895⟩,⟨⟨(R u70 Z664 70),Z3967,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1485,(R u106 Z2367 106),Z3272⟩,⟨⟨(R u90 Z876 90),Z4045,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1611,(R (R Z2615 u49 49) u59 59),Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3737,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1097 70),Z4167,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1920 6),Z2790⟩,⟨⟨Z478,Z3910,Z478,Z478⟩,Z1375,Z2188,(R u58 Z3068 58)⟩,⟨⟨Z709,Z3987,Z709,Z709⟩,Z1522,Z2392,Z3294⟩,⟨⟨Z913,Z4078,Z913,Z913⟩,Z1636,Z2650,Z3446⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3789,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1142 71),(R u7 Z1967 7),(R Z2832 u53 53)⟩,⟨⟨Z548,Z3928,Z548,Z548⟩,Z1407,Z2242,Z3199⟩,⟨⟨Z752,Z4007,Z752,Z752⟩,Z1547,Z2459,Z3310⟩,⟨⟨Z950,Z4098,Z950,Z950⟩,(R u106 Z1736 106),Z2666,Z3515⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3859,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1178,(R u71 Z2004 71),Z2857⟩,⟨⟨Z590,Z3949,Z590,Z590⟩,Z1431,Z2291,Z3246⟩,⟨⟨Z791,Z4025,Z791,Z791⟩,Z1572,Z2541,Z3335⟩,⟨⟨Z995,(R Z4126 u107 107),Z995,Z995⟩,Z1804,Z2688,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3663,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1063 6),Z4150,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1851,Z2767⟩,⟨⟨(R u1 Z370 1),Z3896,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1322,Z2061,Z2907⟩,⟨⟨(R u70 Z673 70),Z3973,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u90 Z1508 90),(R u106 Z2372 106),Z3276⟩,⟨⟨Z884,Z4064,Z884,Z884⟩,Z1617,(R (R Z2620 u49 49) u59 59),Z3412⟩⟩,⟨⟨⟨Z162,Z3759,Z162,Z162⟩,(R u70 Z1103 70),(R u70 Z1938 70),Z2794⟩,⟨⟨Z487,Z3914,Z487,Z487⟩,Z1383,(R (R Z2194 u41 41) u59 59),Z3097⟩,⟨⟨(R u71 Z721 71),Z3991,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1531,Z2396,Z3298⟩,⟨⟨Z928,Z4083,Z928,Z928⟩,(R u1 Z1644 1),Z2654,Z3469⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3817,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1150 71),(R u7 Z1976 7),Z2837⟩,⟨⟨Z553,Z3934,Z553,Z553⟩,(R u90 Z1412 90),(R u106 Z2262 106),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z761,Z4011,Z761,Z761⟩,Z1553,Z2464,Z3314⟩,⟨⟨Z958,(R Z4103 u107 107),Z958,Z958⟩,Z1751,Z2676,Z3545⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3863,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1200,Z2019,Z2865⟩,⟨⟨(R Z601 u5 5),Z3953,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1453 u25 25) u61 61),(R (R Z2301 u41 41) u61 61),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u1 Z804 1),Z4030,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1578,Z2579,Z3351⟩,⟨⟨Z1001,(R Z4131 u107 107),Z1001,Z1001⟩,Z1824,Z2693,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3696,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1073 6),Z4155,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1878 u5 5) u53 53),(R u117 Z2781 117)⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z3900,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,(R Z1347 u59 59),(R u106 (R u105 Z2148 105) 106),Z2911⟩,⟨⟨(R u70 Z679 70),Z3977,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u90 Z1512 90),Z2383,Z3280⟩,⟨⟨Z898,Z4069,Z898,Z898⟩,Z1622,(R (R Z2641 u113 113) u123 123),Z3432⟩⟩,⟨⟨⟨Z189,Z3763,Z189,Z189⟩,(R u7 Z1116 7),(R u70 Z1946 70),Z2806⟩,⟨⟨Z506,(R Z3920 u107 107),Z506,Z506⟩,Z1393,Z2228,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z729 71),(R Z3997 u109 109),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1537,Z2416,Z3302⟩,⟨⟨Z935,Z4088,Z935,Z935⟩,Z1693,Z2658,Z3491⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3827,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1156 71),(R u71 Z1991 71),Z2841⟩,⟨⟨Z574,Z3938,Z574,Z574⟩,(R u90 Z1416 90),Z2266,Z3211⟩,⟨⟨Z777,Z4015,Z777,Z777⟩,Z1563,Z2476,Z3318⟩,⟨⟨Z973,Z4107,Z973,Z973⟩,Z1763,Z2680,Z3577⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3874,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1210,Z2028,Z2880⟩,⟨⟨(R (R (R Z632 u69 69) u73 73) u109 109),(R Z3959 u107 107),(R (R (R Z632 u69 69) u73 73) u109 109),(R (R (R Z632 u69 69) u73 73) u109 109)⟩,(R (R Z1476 u89 89) u125 125),Z2332,Z3264⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4035,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1585,(R (R Z2588 u113 113) u122 122),Z3375⟩,⟨⟨Z1009,(R Z4136 u109 109),Z1009,Z1009⟩,Z1830,Z2698,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3652,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1041,Z4141,Z1041,Z1041⟩,Z1841,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3881,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u90 Z1309 90),Z2045,Z2885⟩,⟨⟨(R u6 Z647 6),Z3964,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1481,Z2345,Z3269⟩,⟨⟨Z872,Z4041,Z872,Z872⟩,Z1608,Z2594,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3722,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1091 70),Z4164,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1914 6),(R u117 Z2786 117)⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3905,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,(R (R Z1372 u89 89) u123 123),(R (R u106 Z2169 106) u122 122),(R u58 Z3064 58)⟩,⟨⟨(R u7 Z697 7),Z3982,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u90 Z1518 90),Z2388,Z3291⟩,⟨⟨Z905,Z4075,Z905,Z905⟩,Z1629,Z2647,Z3439⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3783,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u7 Z1129 7),Z1958,Z2815⟩,⟨⟨Z534,Z3925,Z534,Z534⟩,(R u90 Z1404 90),Z2233,(R u58 Z3177 58)⟩,⟨⟨Z746,Z4002,Z746,Z746⟩,Z1543,Z2446,Z3307⟩,⟨⟨Z947,Z4094,Z947,Z947⟩,(R u106 Z1730 106),Z2663,Z3510⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3832,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1172,(R u71 Z2000 71),(R u117 Z2847 117)⟩,⟨⟨Z579,Z3944,Z579,Z579⟩,Z1421,Z2278,(R Z3235 u61 61)⟩,⟨⟨Z787,(R Z4022 u107 107),Z787,Z787⟩,Z1569,Z2485,Z3327⟩,⟨⟨Z980,(R (R Z4123 u107 107) u109 109),Z980,Z980⟩,(R (R Z1794 u97 97) u107 107),Z2685,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3658,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1051 u69 69),Z4146,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1848,Z2764⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3885,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2054,Z2896⟩,⟨⟨(R u70 Z667 70),Z3968,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1496,(R u106 Z2368 106),Z3273⟩,⟨⟨Z878,Z4046,Z878,Z878⟩,Z1612,(R (R Z2616 u49 49) u59 59),Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3746,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1099 70),(R u6 Z1921 6),Z2791⟩,⟨⟨Z480,Z3911,Z480,Z480⟩,Z1380,(R (R Z2191 u41 41) u59 59),(R Z3077 u59 59)⟩,⟨⟨(R u71 Z714 71),Z3988,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1523,Z2393,Z3295⟩,⟨⟨Z916,(R Z4080 u107 107),Z916,Z916⟩,Z1637,Z2651,Z3463⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3791,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1144 71),(R u7 Z1968 7),(R u117 Z2833 117)⟩,⟨⟨Z550,Z3931,Z550,Z550⟩,Z1408,Z2243,Z3200⟩,⟨⟨Z755,Z4008,Z755,Z755⟩,Z1549,Z2460,Z3311⟩,⟨⟨Z951,Z4099,Z951,Z951⟩,(R Z1742 u97 97),Z2667,Z3519⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3860,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1181,Z2011,Z2859⟩,⟨⟨Z593,Z3950,Z593,Z593⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2297 u41 41) u61 61),Z3247⟩,⟨⟨Z792,Z4026,Z792,Z792⟩,Z1573,(R u58 Z2559 58),Z3337⟩,⟨⟨Z998,(R Z4128 u107 107),Z998,Z998⟩,Z1820,Z2689,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3670,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1065 6),Z4151,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1852,Z2768⟩,⟨⟨(R u1 Z379 1),Z3897,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1344 u25 25) u59 59),(R u106 (R u105 Z2144 105) 106),Z2908⟩,⟨⟨(R u70 Z674 70),Z3974,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1509,(R u106 Z2374 106),Z3277⟩,⟨⟨(R u90 Z886 90),Z4065,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1618,Z2626,Z3413⟩⟩,⟨⟨⟨Z164,Z3760,Z164,Z164⟩,Z1105,(R u70 Z1940 70),Z2796⟩,⟨⟨Z490,Z3915,Z490,Z490⟩,Z1384,(R Z2195 u59 59),Z3098⟩,⟨⟨(R u71 Z723 71),Z3992,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1534,Z2398,Z3299⟩,⟨⟨Z929,Z4084,Z929,Z929⟩,(R u1 Z1647 1),Z2655,Z3470⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3823,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1152 71),(R u7 Z1977 7),Z2838⟩,⟨⟨Z557,Z3935,Z557,Z557⟩,(R u90 Z1413 90),(R u106 Z2263 106),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z763,Z4012,Z763,Z763⟩,Z1555,Z2468,Z3315⟩,⟨⟨Z959,(R Z4104 u109 109),Z959,Z959⟩,Z1752,Z2677,Z3572⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3864,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1202,Z2022,Z2869⟩,⟨⟨(R Z602 u5 5),Z3954,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1454 u25 25) u61 61),(R (R Z2302 u41 41) u61 61),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z821 65),Z4031,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1579,Z2580,Z3353⟩,⟨⟨Z1002,(R Z4132 u109 109),Z1002,Z1002⟩,Z1825,Z2694,Z3619⟩⟩⟩,⟨⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨(R u6 Z1074 6),Z4156,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R (R Z1900 u69 69) u97 97) u109 109),(R u117 Z2782 117)⟩,⟨⟨(R (R Z447 u26 26) u42 42),Z3901,(R (R Z447 u26 26) u42 42),(R (R Z447 u26 26) u42 42)⟩,(R (R Z1348 u25 25) u59 59),(R u106 (R u105 Z2150 105) 106),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z682,Z3978,Z682,Z682⟩,(R u90 Z1513 90),Z2384,Z3281⟩,⟨⟨Z899,Z4070,Z899,Z899⟩,Z1623,(R (R Z2642 u113 113) u123 123),Z3433⟩⟩,⟨⟨⟨Z190,Z3764,Z190,Z190⟩,(R u7 Z1118 7),(R u70 Z1947 70),Z2811⟩,⟨⟨(R (R Z522 u73 73) u107 107),(R Z3921 u109 109),(R (R Z522 u73 73) u107 107),(R (R Z522 u73 73) u107 107)⟩,Z1394,Z2229,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z730 71),(R Z3998 u109 109),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1538,Z2418,Z3303⟩,⟨⟨Z937,Z4089,Z937,Z937⟩,Z1696,Z2659,Z3495⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3828,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1163,(R u71 Z1993 71),(R u117 Z2843 117)⟩,⟨⟨Z575,Z3940,Z575,Z575⟩,(R u90 Z1417 90),Z2267,Z3231⟩,⟨⟨Z778,Z4017,Z778,Z778⟩,Z1564,Z2477,Z3319⟩,⟨⟨Z974,Z4109,Z974,Z974⟩,Z1768,Z2681,Z3578⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3875,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1212,Z2033,Z2881⟩,⟨⟨Z633,(R Z3960 u107 107),Z633,Z633⟩,(R (R Z1477 u89 89) u125 125),Z2333,Z3265⟩,⟨⟨Z845,Z4036,Z845,Z845⟩,Z1587,(R (R Z2589 u113 113) u122 122),Z3376⟩,⟨⟨(R (R Z1027 u5 5) u53 53),(R Z4137 u109 109),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1833,Z2699,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3653,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1043 117),Z4143,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1842,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3882,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u90 Z1312 90),Z2048,Z2887⟩,⟨⟨(R u6 Z648 6),Z3965,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1483,(R Z2354 u42 42),Z3270⟩,⟨⟨(R u90 Z873 90),Z4042,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1609,Z2600,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3724,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1093 70),Z4165,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1915 6),(R u117 Z2787 117)⟩,⟨⟨Z474,Z3906,Z474,Z474⟩,(R Z1373 u123 123),Z2175,(R u58 Z3065 58)⟩,⟨⟨(R u7 Z703 7),Z3985,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u90 Z1519 90),Z2389,Z3292⟩,⟨⟨Z907,Z4076,Z907,Z907⟩,Z1634,Z2648,Z3443⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3784,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1130 7),(R u7 Z1962 7),Z2823⟩,⟨⟨Z537,Z3926,Z537,Z537⟩,(R u90 Z1405 90),Z2240,Z3178⟩,⟨⟨Z749,Z4003,Z749,Z749⟩,Z1544,Z2456,Z3308⟩,⟨⟨Z948,Z4095,Z948,Z948⟩,Z1731,Z2664,Z3512⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3854,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1174,(R u71 Z2002 71),Z2849⟩,⟨⟨Z580,Z3945,Z580,Z580⟩,Z1426,Z2280,(R Z3236 u59 59)⟩,⟨⟨Z789,(R Z4023 u109 109),Z789,Z789⟩,Z1570,Z2486,Z3328⟩,⟨⟨Z981,(R Z4124 u107 107),Z981,Z981⟩,(R (R Z1798 u97 97) u107 107),Z2686,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3660,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1057,Z4147,Z1057,Z1057⟩,Z1849,Z2765⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3886,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2059,Z2897⟩,⟨⟨(R u70 Z668 70),Z3971,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1497,Z2369,Z3274⟩,⟨⟨(R u90 Z880 90),Z4047,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1613,(R (R Z2618 u49 49) u59 59),Z3403⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,(R u70 Z1100 70),(R u6 Z1923 6),Z2792⟩,⟨⟨Z481,Z3912,Z481,Z481⟩,Z1381,(R Z2192 u41 41),Z3095⟩,⟨⟨(R u71 Z717 71),Z3989,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u90 Z1525 90),Z2394,Z3296⟩,⟨⟨Z924,(R Z4081 u109 109),Z924,Z924⟩,Z1638,Z2652,Z3465⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3792,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1146 71),(R u7 Z1971 7),(R u117 Z2834 117)⟩,⟨⟨Z551,Z3932,Z551,Z551⟩,Z1410,(R u106 Z2260 106),Z3204⟩,⟨⟨Z758,Z4009,Z758,Z758⟩,Z1550,Z2461,Z3312⟩,⟨⟨Z954,Z4100,Z954,Z954⟩,Z1746,Z2674,Z3522⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3861,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1187,Z2016,Z2861⟩,⟨⟨Z596,Z3951,Z596,Z596⟩,(R (R Z1451 u25 25) u61 61),(R (R Z2299 u41 41) u61 61),Z3257⟩,⟨⟨(R u1 Z795 1),Z4028,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1575,Z2560,Z3339⟩,⟨⟨Z999,(R Z4129 u107 107),Z999,Z999⟩,Z1821,Z2690,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3689,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1069 6),Z4152,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1875 u5 5) u53 53),(R Z2778 u53 53)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3898,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1345 u25 25) u59 59),(R u106 (R u105 Z2145 105) 106),Z2909⟩,⟨⟨(R u70 Z676 70),Z3975,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1510,(R Z2379 u109 109),Z3278⟩,⟨⟨(R u90 Z889 90),(R Z4067 u107 107),(R u90 Z889 90),(R u90 Z889 90)⟩,Z1620,Z2627,Z3415⟩⟩,⟨⟨⟨Z187,Z3761,Z187,Z187⟩,Z1110,(R u70 Z1941 70),Z2797⟩,⟨⟨Z493,Z3916,Z493,Z493⟩,Z1385,(R (R Z2196 u41 41) u59 59),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z726 71),(R Z3995 u107 107),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1535,Z2399,Z3300⟩,⟨⟨Z931,Z4086,Z931,Z931⟩,(R u1 Z1653 1),Z2656,Z3472⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3825,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1153 71),(R u7 Z1978 7),Z2839⟩,⟨⟨Z565,Z3936,Z565,Z565⟩,(R u90 Z1414 90),(R u106 Z2264 106),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z769,Z4013,Z769,Z769⟩,Z1561,Z2470,Z3316⟩,⟨⟨Z961,Z4105,Z961,Z961⟩,Z1754,Z2678,Z3574⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3866,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1204,Z2023,Z2875⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z3955,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,Z1456,Z2329,(R Z3262 u123 123)⟩,⟨⟨(R u65 Z824 65),Z4033,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1581,Z2583,Z3372⟩,⟨⟨Z1003,(R Z4133 u109 109),Z1003,Z1003⟩,Z1828,Z2695,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3718,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1077 6),Z4157,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1905,(R u117 Z2783 117)⟩,⟨⟨(R u90 Z459 90),Z3902,(R u90 Z459 90),(R u90 Z459 90)⟩,Z1356,(R u106 (R u105 Z2152 105) 106),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u7 Z688 7),Z3979,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u90 Z1514 90),Z2385,Z3282⟩,⟨⟨Z900,Z4071,Z900,Z900⟩,Z1625,(R Z2643 u113 113),Z3434⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3775,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1120 7),(R u70 Z1950 70),Z2812⟩,⟨⟨(R (R Z526 u73 73) u107 107),(R Z3922 u109 109),(R (R Z526 u73 73) u107 107),(R (R Z526 u73 73) u107 107)⟩,Z1395,Z2230,(R Z3104 u122 122)⟩,⟨⟨(R u71 Z732 71),Z3999,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1539,(R (R Z2430 u107 107) u109 109),Z3304⟩,⟨⟨Z939,Z4090,Z939,Z939⟩,Z1705,Z2660,Z3501⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3829,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1167,(R u71 Z1994 71),(R u117 Z2844 117)⟩,⟨⟨Z576,Z3941,Z576,Z576⟩,Z1418,Z2268,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z781,Z4018,Z781,Z781⟩,Z1565,Z2482,Z3320⟩,⟨⟨Z975,Z4110,Z975,Z975⟩,Z1769,Z2682,Z3579⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3876,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1213,Z2034,Z2882⟩,⟨⟨(R u6 Z635 6),(R Z3961 u109 109),(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1478 u125 125),Z2337,Z3266⟩,⟨⟨Z849,(R Z4038 u107 107),Z849,Z849⟩,Z1588,(R (R Z2591 u113 113) u122 122),Z3378⟩,⟨⟨Z1035,(R Z4138 u109 109),Z1035,Z1035⟩,Z1837,(R u117 Z2730 117),Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471393 ok2471393)
