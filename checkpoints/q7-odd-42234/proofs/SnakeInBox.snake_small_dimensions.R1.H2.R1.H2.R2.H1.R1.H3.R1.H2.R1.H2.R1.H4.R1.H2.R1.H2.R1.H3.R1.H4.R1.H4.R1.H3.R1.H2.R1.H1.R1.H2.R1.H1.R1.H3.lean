import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2464782 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3359035) (lf 548883) (lf 548883)) (node (lf 101716168335525) (lf 109963645616186) (lf 101716168335525) (lf 101716168335525)) (lf 1630279) (lf 1603340847951945764)) (node (node (lf 1695903) (lf 3424633) (lf 1695903) (lf 1695903)) (node (lf 35737416605737) (lf 128657893703776) (lf 35737416605737) (lf 35737416605737)) (lf 15906513101) (lf 68726792478821)) (node (node (lf 84628054252200188107210772) (lf 12080701492) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107875993) (lf 1777753) (lf 1693419987324829752)) (node (node (lf 53328528777241) (lf 17046839422) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956063) (lf 123709890978005) (lf 3326211))) (node (node (node (lf 303109) (lf 3408201) (lf 303109) (lf 303109)) (node (lf 58827831894059) (lf 123158187999296) (lf 58827831894059) (lf 58827831894059)) (lf 57729796874249) (lf 61029808136231)) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (node (lf 1387141674337476644) (lf 131957099724906) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 16040730831) (lf 132507057823949)) (node (node (lf 50031738724379) (lf 15301640199) (lf 50031738724379) (lf 50031738724379)) (lf 34638710399003) (lf 53332287234073) (lf 1144052859522465978)) (node (node (lf 11208532131) (lf 138548666662936) (lf 11208532131) (lf 11208532131)) (lf 1581121) (lf 53332690034775) (lf 3162383))) (node (node (node (lf 79790579942186610048679940) (lf 3539285) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4094009381) (lf 136352864600136) (lf 4094009381) (lf 4094009381)) (lf 8560226109437932765320) (lf 66527500738601)) (node (node (lf 83418980732527781374738436) (lf 13422362629) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 104465954168998) (lf 132505178579145) (lf 69826572574767)) (node (node (lf 85837127663781805736280084) (lf 11275477032) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221977645) (lf 136903762026697) (lf 2089151)) (node (node (lf 88255274414894044026257412) (lf 138549740404776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 5033746499) (lf 122610245099727) (lf 3490073))) (node (node (node (lf 1417373) (lf 3506533) (lf 1417373) (lf 1417373)) (node (lf 4228243499) (lf 14362132566) (lf 4228243499) (lf 4228243499)) (lf 1053955576194228418) (lf 1117024664621449416)) (node (node (lf 47832447000599) (lf 16107044869) (lf 47832447000599) (lf 47832447000599)) (lf 35737953542169) (lf 119311307415701) (lf 13577312604388730732592)) (node (node (lf 6375596055) (lf 14630920282) (lf 6375596055) (lf 6375596055)) (lf 139101174472885) (lf 14967070923) (lf 16980517089)) (node (node (lf 88859811084653856798556166) (lf 139650057355316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 97926090784102505085681668) (lf 12986944728738600517712) (lf 3424553)))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1335429) (lf 1335429)) (node (lf 128104447402121) (lf 123157785346106) (lf 128104447402121) (lf 128104447402121)) (lf 56630687899719) (lf 130307766132933)) (node (node (lf 139273) (lf 3539321) (lf 139273) (lf 139273)) (node (lf 91880723694654925561987088) (lf 139653010145376) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8707854109071898132676) (lf 68726792478765)) (node (node (lf 88520954929301) (lf 12885426183) (lf 88520954929301) (lf 88520954929301)) (lf 106115288703129) (lf 48934106603545) (lf 136904835801273)) (node (node (lf 87046200935750735069642768) (lf 102264782405656) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691372719) (lf 121510733455517) (lf 3514795))) (node (node (node (lf 1351813) (lf 3539273) (lf 1351813) (lf 1351813)) (node (lf 96218878664867) (lf 131954281152576) (lf 96218878664867) (lf 96218878664867)) (lf 99135754527527676485861384) (lf 66527500755045)) (node (node (lf 1220629) (lf 1089553) (lf 1220629) (lf 1220629)) (node (lf 11363464596172608667668) (lf 136355548954736) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040845519) (lf 9298240007368016167116)) (node (node (lf 10404224882845128286226) (lf 15704342535) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584834534455803985946) (lf 119311441764553) (lf 208915598639164)) (node (node (lf 1351717) (lf 102265856147496) (lf 1351717) (lf 1351717)) (lf 11806208975238511067168) (lf 53332690001999) (lf 3178773))) (node (node (node (lf 7379382255801213173892) (lf 3318163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234469) (lf 119860995244116) (lf 11611234469) (lf 11611234469)) (lf 1663051) (lf 62129453998121)) (node (node (lf 117108257235091) (lf 14362001413) (lf 117108257235091) (lf 117108257235091)) (lf 104465886920854) (lf 8855446076609906933904) (lf 1144046262788374734)) (node (node (lf 14832345243) (lf 12215001142) (lf 14832345243) (lf 14832345243)) (lf 68723839311901) (lf 136904298930329) (lf 17114833137)) (node (node (lf 125905692565667) (lf 105565196386356) (lf 125905692565667) (lf 125905692565667)) (lf 13624729795) (lf 140202699579551) (lf 3522845))) (node (node (node (lf 253969) (lf 3391851) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 138552827412566) (lf 11879702695) (lf 11879702695)) (lf 5167996997) (lf 1925227)) (node (node (lf 100615985504407) (lf 16912449541) (lf 100615985504407) (lf 100615985504407)) (lf 66524279119897) (lf 118761551593620) (lf 1040505)) (node (node (lf 12819112095) (lf 15302008932) (lf 12819112095) (lf 12819112095)) (lf 9298023808194401697948) (lf 53332555817045) (lf 1144052860462170336)) (node (node (lf 100617059360931) (lf 116560447045686) (lf 100617059360931) (lf 100617059360931)) (lf 125907571876035) (lf 12986944727638820388896) (lf 3195179)))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 1597575) (lf 1597575)) (node (lf 6789194545579406164104) (lf 131953878499386) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118211393167559) (lf 129757943210180)) (node (node (lf 1187977) (lf 3391869) (lf 1187977) (lf 1187977)) (node (lf 106114751766697) (lf 136354743648356) (lf 106114751766697) (lf 106114751766697)) (lf 7449747535) (lf 68727060930637)) (node (node (lf 6789122479188201341064) (lf 14227767303) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280857) (lf 48934106505241) (lf 2072795)) (node (node (lf 7084274890716363292816) (lf 117657945423896) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200551866551) (lf 139103053717709) (lf 3211529))) (node (node (node (lf 319495) (lf 3342667) (lf 319495) (lf 319495)) (node (lf 1053937981860438178) (lf 116561655005256) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128107132035271) (lf 62129454243913)) (node (node (lf 29139004465171) (lf 12080021509) (lf 29139004465171) (lf 29139004465171)) (node (lf 101167217803412) (lf 139654620758136) (lf 101167217803412) (lf 101167217803412)) (lf 62127843434569) (lf 62129856929895)) (node (node (lf 1286173) (lf 16644104312) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 136904298930391) (lf 2072813)) (node (node (lf 55528357404707) (lf 117659019165736) (lf 55528357404707) (lf 55528357404707)) (lf 12953575601) (lf 69825364451415) (lf 3326229))) (node (node (node (lf 630801) (lf 3473761) (lf 630801) (lf 630801)) (node (lf 15906218149) (lf 128657088397396) (lf 15906218149) (lf 15906218149)) (lf 50033081278531) (lf 132506789388457)) (node (node (lf 99516339658901) (lf 15033171973) (lf 99516339658901) (lf 99516339658901)) (lf 31339772813337) (lf 48933972254741) (lf 62129856946257)) (node (node (lf 12684861589) (lf 12886089792) (lf 12684861589) (lf 12684861589)) (lf 106115557187765) (lf 1794139) (lf 17114800353)) (node (node (lf 125906229502117) (lf 119858847760436) (lf 125906229502117) (lf 125906229502117)) (lf 55530236715075) (lf 9371950412022486253726) (lf 3178789))) (node (node (node (lf 9961593105864873607174) (lf 3408241) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12819226795) (lf 14630568026) (lf 12819226795) (lf 12819226795)) (lf 6241755205) (lf 1630362445917274154)) (node (node (lf 118209782210711) (lf 1187847) (lf 118209782210711) (lf 118209782210711)) (lf 66524279021593) (lf 122610110881943) (lf 1040487)) (node (node (lf 12819095703) (lf 15704662122) (lf 12819095703) (lf 12819095703)) (lf 35738356244535) (lf 51133398294557) (lf 1135043461647171776)) (node (node (lf 26940786663461) (lf 125356540198966) (lf 26940786663461) (lf 26940786663461)) (lf 125907840344261) (lf 15101305049) (lf 3211569)))) (node (node (node (node (lf 873787397950718084) (lf 3178821) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118009301034107016) (lf 109964048269376) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1646665) (lf 1062977070777794724)) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497287824) (lf 16107044966) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7449862223) (lf 132507057873125)) (node (node (lf 7969822190145161560200) (lf 14630469639) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614182553) (lf 66526426865737) (lf 2089147)) (node (node (lf 1335331) (lf 10201382936) (lf 1335331) (lf 1335331)) (lf 9371810785588751548590) (lf 9298167940976811344028) (lf 3244301))) (node (node (node (lf 1368199) (lf 3391829) (lf 1368199) (lf 1368199)) (node (lf 3020251173) (lf 125357748158536) (lf 3020251173) (lf 3020251173)) (lf 128107668906181) (lf 66528037642341)) (node (node (lf 46731190542357) (lf 12482723845) (lf 46731190542357) (lf 46731190542357)) (lf 11437260579666835849238) (lf 62128917192781) (lf 69826572574823)) (node (node (lf 2214830101) (lf 17046757502) (lf 2214830101) (lf 2214830101)) (lf 33539064504349) (lf 136903762043033) (lf 2089087)) (node (node (lf 55528894308389) (lf 11275124776) (lf 55528894308389) (lf 55528894308389)) (lf 7121298999747529801888) (lf 123710025195727) (lf 3277079))) (node (node (node (lf 1679505) (lf 3375461) (lf 1679505) (lf 1679505)) (node (lf 3288719403) (lf 139652204838996) (lf 3288719403) (lf 3288719403)) (lf 12175328513094859710530) (lf 136905372803273)) (node (node (lf 6641530511650192507012) (lf 835589) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 31339772715033) (lf 1531272257522401300) (lf 13577312605488510992464)) (node (node (lf 4228128799) (lf 14228267092) (lf 4228128799) (lf 4228128799)) (lf 103916399665309) (lf 1558297154291458074) (lf 17114603713)) (node (node (lf 1368103) (lf 128654940913716) (lf 1368103) (lf 1368103)) (lf 46734412161093) (lf 53332690018337) (lf 3162407))) (node (node (node (lf 1302663) (lf 3506545) (lf 1302663) (lf 1302663)) (node (lf 62125695688749) (lf 138553095848026) (lf 62125695688749) (lf 62125695688749)) (lf 14832738507) (lf 62129722712165)) (node (node (lf 1253401) (lf 10201653272) (lf 1253401) (lf 1253401)) (lf 136901614297269) (lf 122060287959190) (lf 843831)) (node (node (lf 35736342749209) (lf 16644186232) (lf 35736342749209) (lf 35736342749209)) (lf 35738356211759) (lf 68725987057741) (lf 3219847)) (node (node (lf 89464347826477860678582308) (lf 136351656640566) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8412634141899923931268) (lf 8302034753247350751392) (lf 3473717))))) (node (node (node (node (node (lf 548899) (lf 3391803) (lf 548899) (lf 548899)) (node (lf 92919941079177) (lf 116560715481146) (lf 92919941079177) (lf 92919941079177)) (lf 56629748359235) (lf 1603338648727093284)) (node (node (lf 1695919) (lf 3449251) (lf 1695919) (lf 1695919)) (node (lf 62125695672361) (lf 131956428636256) (lf 62125695672361) (lf 62125695672361)) (lf 14832738501) (lf 59930565189709)) (node (node (lf 84628054252196339615170568) (lf 12214255623) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614297257) (lf 53332287348821) (lf 16712016089)) (node (node (lf 53330676293661) (lf 92369177608216) (lf 53330676293661) (lf 53330676293661)) (lf 69823216705583) (lf 139103322218715) (lf 3416479))) (node (node (node (lf 565253) (lf 3424585) (lf 565253) (lf 565253)) (node (lf 58827831861283) (lf 125357211287616) (lf 58827831861283) (lf 58827831861283)) (lf 99135754527527676485877828) (lf 13208364209916567142438)) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (node (lf 1387141674337476628) (lf 136355146301546) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 13893198023) (lf 132507057823917)) (node (node (lf 50029859659795) (lf 15301927012) (lf 50029859659795) (lf 50029859659795)) (lf 34638576050203) (lf 66526963769369) (lf 2072701)) (node (node (lf 11476967587) (lf 139648178307096) (lf 11476967587) (lf 11476967587)) (lf 11806208975238779568176) (lf 53332690034767) (lf 3211535))) (node (node (node (lf 79791760605864921497911300) (lf 3359067) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315365933) (lf 138551887888456) (lf 7315365933) (lf 7315365933)) (lf 8560262138234951729288) (lf 57731139051561)) (node (node (lf 83418980840616371454885892) (lf 13422862408) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 104465954168982) (lf 132506252353737) (lf 69826438324327)) (node (node (lf 10805813403) (lf 12080021521) (lf 10805813403) (lf 10805813403)) (lf 35738221977629) (lf 119311307448473) (lf 17114718399)) (node (node (lf 99517145063587) (lf 139649252048936) (lf 99517145063587) (lf 99517145063587)) (lf 1450199766641705027) (lf 140202699612375) (lf 3522841))) (node (node (node (lf 1679517) (lf 3424615) (lf 1679517) (lf 1679517)) (node (lf 4228243495) (lf 128657222615126) (lf 4228243495) (lf 4228243495)) (lf 1053962173398221003) (lf 1117024664621449384)) (node (node (lf 84023517546408279781031942) (lf 16107217008) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524816023605) (lf 121510330671253) (lf 16175194345)) (node (node (lf 6375858207) (lf 15033171985) (lf 6375858207) (lf 6375858207)) (lf 139100905971885) (lf 14967070875) (lf 16712081633)) (node (node (lf 88859811120685952352403462) (lf 102266795671606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 97926681079912863791333380) (lf 12986944728738600517664) (lf 3457321)))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (node (lf 101716168319113) (lf 125356808634426) (lf 101716168319113) (lf 101716168319113)) (lf 98530627489893313900199942) (lf 130307766132901)) (node (node (lf 270353) (lf 3187075) (lf 270353) (lf 270353)) (node (lf 91882494582086001678942224) (lf 15301656676) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1695823) (lf 68727060930661)) (node (node (lf 119307280507029) (lf 12886007872) (lf 119307280507029) (lf 119307280507029)) (lf 136902151184565) (lf 53332287348809) (lf 136904768684216)) (node (node (lf 106113677910169) (lf 105563317338136) (lf 106113677910169) (lf 106113677910169)) (lf 106115691372703) (lf 123709890928845) (lf 3547567))) (node (node (node (lf 1613957) (lf 3162443) (lf 1613957) (lf 1613957)) (node (lf 129204227498147) (lf 136352327729216) (lf 129204227498147) (lf 129204227498147)) (lf 114912455614661) (lf 57731273498697)) (node (node (lf 15944596496403) (lf 1187973) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916265447573) (lf 138554572243056) (lf 103916265447573) (lf 103916265447573)) (lf 8781650092566125297862) (lf 9298240007368016167084)) (node (node (lf 10404368998033204142098) (lf 16107044871) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1414163272302936090) (lf 136903762043093) (lf 1711436585126035516)) (node (node (lf 29139809902627) (lf 105564391079976) (lf 29139809902627) (lf 29139809902627)) (lf 11806208974138999439392) (lf 69825498701911) (lf 3195157))) (node (node (node (lf 7379454313395251101828) (lf 3375457) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879686309) (lf 123159530176596) (lf 11879686309) (lf 11879686309)) (lf 50033081294923) (lf 66527500509225)) (node (node (lf 99516339626131) (lf 14362386518) (lf 99516339626131) (lf 99516339626131)) (lf 1515577) (lf 8855446076609772716176) (lf 1144046262788374702)) (node (node (lf 10805813397) (lf 12482723857) (lf 10805813397) (lf 10805813397)) (lf 68723570810925) (lf 136903761928345) (lf 17114833121)) (node (node (lf 125906229436579) (lf 109963242962996) (lf 125906229436579) (lf 125906229436579)) (lf 111063963566275) (lf 8265145767599913156766) (lf 3277089))) (node (node (node (lf 385041) (lf 3457387) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 139652339056726) (lf 12819243183) (lf 12819243183)) (lf 5436448837) (lf 61030211084363)) (node (node (lf 118208171548823) (lf 16912523388) (lf 118208171548823) (lf 118208171548823)) (lf 35737953443865) (lf 120960574849172) (lf 991335)) (node (node (lf 14966595743) (lf 835601) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401632412) (lf 68725987057755) (lf 1144052860462170304)) (node (node (lf 783718705347707014) (lf 117659958689846) (lf 783718705347707014) (lf 783718705347707014)) (lf 117111747289283) (lf 15101321437) (lf 3309867)))) (node (node (node (node (lf 1335443) (lf 3522881) (lf 1335443) (lf 1335443)) (node (lf 8560081976655523119240) (lf 136351925076026) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 118211393151171) (lf 129757943210148)) (node (node (lf 1319057) (lf 3416479) (lf 1319057) (lf 1319057)) (node (lf 132503030833321) (lf 138553766936676) (lf 132503030833321) (lf 132503030833321)) (lf 5302214727) (lf 68727060930605)) (node (node (lf 7969714099905612644488) (lf 14228185172) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288604825) (lf 53332287332425) (lf 2072763)) (node (node (lf 8264866511433774596240) (lf 119856968712216) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551866543) (lf 139103053717661) (lf 3227913))) (node (node (node (lf 581639) (lf 3178833) (lf 581639) (lf 581639)) (node (lf 1053944579064430763) (lf 117661166649416) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128107668906183) (lf 62129454243881)) (node (node (lf 46731190509587) (lf 12080685108) (lf 46731190509587) (lf 46731190509587)) (node (lf 103366241058964) (lf 139654889193596) (lf 103366241058964) (lf 103366241058964)) (lf 62128917192783) (lf 69826572574827)) (node (node (lf 1946378261) (lf 16912449543) (lf 1946378261) (lf 1946378261)) (lf 35738222026805) (lf 123709622509721) (lf 2072797)) (node (node (lf 55528894275619) (lf 119858042454056) (lf 55528894275619) (lf 55528894275619)) (lf 12953575585) (lf 69825364451407) (lf 3162391))) (node (node (node (lf 9887797121271134814212) (lf 3490145) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906349229) (lf 131955623329876) (lf 15906349229) (lf 15906349229)) (lf 58829979639883) (lf 136904835899593)) (node (node (lf 117108525703317) (lf 15033475168) (lf 117108525703317) (lf 117108525703317)) (lf 35737953558569) (lf 51132995510293) (lf 62129856946225)) (node (node (lf 14832345237) (lf 13422362641) (lf 14832345237) (lf 14832345237)) (lf 106115557187757) (lf 52233044189259) (lf 17114800321)) (node (node (lf 6641602578041397330052) (lf 123157382692916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 46734412128323) (lf 1843297) (lf 3195173))) (node (node (node (lf 1302673) (lf 3441009) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 128657491050586) (lf 12819226791) (lf 12819226791)) (lf 7315628109) (lf 15906726091)) (node (node (lf 6715326495144419672198) (lf 1105937) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115288719541) (lf 119311441649815) (lf 1040471)) (node (node (lf 14966579351) (lf 16107044881) (lf 14966579351) (lf 14966579351)) (lf 35738356244527) (lf 53332555767885) (lf 3162371)) (node (node (lf 26940786647049) (lf 12214648886) (lf 26940786647049) (lf 26940786647049)) (lf 125908377215173) (lf 15101305041) (lf 3309873)))) (node (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 58827026571307) (lf 116561118134336) (lf 58827026571307) (lf 58827026571307)) (lf 44535120453701) (lf 7449944167)) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 16643981414) (lf 1482805) (lf 1482805)) (lf 14027448523) (lf 139104127639781)) (node (node (lf 1269787) (lf 14630838362) (lf 1269787) (lf 1269787)) (lf 9150449853405433495704) (lf 48933972287513) (lf 1925339)) (node (node (lf 2617548835) (lf 128653061865496) (lf 2617548835) (lf 2617548835)) (lf 9371810785588751548574) (lf 9298167940976811278492) (lf 3260685))) (node (node (node (lf 1630343) (lf 3424597) (lf 1630343) (lf 1630343)) (node (lf 7315234859) (lf 13422608456) (lf 7315234859) (lf 7315234859)) (lf 119310502109321) (lf 62129454227529)) (node (node (lf 46732801155093) (lf 12483338298) (lf 46732801155093) (lf 46732801155093)) (lf 105015777091735) (lf 62128917192777) (lf 62129856897103)) (node (node (lf 4093911069) (lf 10200743953) (lf 4093911069) (lf 4093911069)) (lf 68723570860085) (lf 123709622493385) (lf 1720444884026638398)) (node (node (lf 55528894341157) (lf 128654135607336) (lf 55528894341157) (lf 55528894341157)) (lf 1597507) (lf 123710025162959) (lf 3408153))) (node (node (node (lf 1286277) (lf 3391845) (lf 1286277) (lf 1286277)) (node (lf 4228259887) (lf 119861129461846) (lf 4228259887) (lf 4228259887)) (lf 113813212455107) (lf 136905372803241)) (node (node (lf 7822122132367603810436) (lf 1089638) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 66524279136297) (lf 1531274456545656852) (lf 13577312605488510992432)) (node (node (lf 6375612447) (lf 14362001425) (lf 6375612447) (lf 6375612447)) (lf 139100906021045) (lf 12765570287955624935450) (lf 16980582641)) (node (node (lf 56627600613411) (lf 131953475846196) (lf 56627600613411) (lf 56627600613411)) (lf 55530505183301) (lf 53332689952801) (lf 3211559))) (node (node (node (lf 1433735) (lf 3539313) (lf 1433735) (lf 1433735)) (node (lf 35737416622121) (lf 139652607492186) (lf 35737416622121) (lf 35737416622121)) (lf 15906480331) (lf 68727060930667)) (node (node (lf 18143619768341) (lf 11274616839) (lf 18143619768341) (lf 18143619768341)) (lf 106115288719529) (lf 118761685827734) (lf 712759)) (node (node (lf 53328528793625) (lf 16912449553) (lf 53328528793625) (lf 53328528793625)) (lf 35738356211743) (lf 68725987057693) (lf 3227907)) (node (node (lf 89464347826474012186542088) (lf 138550679928886) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 8412670170696942895236) (lf 1876069) (lf 3506485))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277117) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104447402149) (lf 117660227125306) (lf 128104447402149) (lf 128104447402149)) (lf 47834058006599) (lf 1603340847750348836)) (node (node (lf 927837191354318982) (lf 3473785) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 62126769446957) (lf 136354475212896) (lf 62126769446957) (lf 62126769446957)) (lf 15906480325) (lf 59930565189677)) (node (node (lf 84628054252200188107210760) (lf 12214919222) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614297241) (lf 48934106603593) (lf 16712016057)) (node (node (lf 53330676293657) (lf 98966247473176) (lf 53330676293657) (lf 53330676293657)) (lf 69823216705567) (lf 121510733455565) (lf 3449251))) (node (node (node (lf 1122437) (lf 3457353) (lf 1122437) (lf 1122437)) (node (lf 10994520702001000833058) (lf 12885737536) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 99135754527523827993837576) (lf 1908841)) (node (node (lf 10403111059) (lf 1105925) (lf 10403111059) (lf 10403111059)) (node (lf 1387139475112755220) (lf 138554169589866) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14966972619) (lf 139104127590605)) (node (node (lf 50031738740763) (lf 835591) (lf 50031738740763) (lf 50031738740763)) (lf 1414164371881812010) (lf 66526426767385) (lf 208915598770268)) (node (node (lf 11476983971) (lf 98967321215016) (lf 11476983971) (lf 11476983971)) (lf 11806208975238779568160) (lf 69825498701915) (lf 3244303))) (node (node (node (lf 110512261243017) (lf 3391835) (lf 110512261243017) (lf 110512261243017)) (node (lf 90673421238059478307651620) (lf 139651399532616) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8560262142083443769480) (lf 66528037642313)) (node (node (lf 86321931657363) (lf 14227767301) (lf 86321931657363) (lf 86321931657363)) (lf 101167352037526) (lf 8855378520966094717072) (lf 61030076833871)) (node (node (lf 10537361557) (lf 12080783412) (lf 10537361557) (lf 10537361557)) (lf 68723839311925) (lf 136903762026649) (lf 17114587327)) (node (node (lf 125905424130211) (lf 100067638165556) (lf 125905424130211) (lf 125905424130211)) (lf 13356277955) (lf 122610245099679) (lf 3162395))) (node (node (node (lf 1679533) (lf 3457383) (lf 1679533) (lf 1679533)) (node (lf 7449600047) (lf 131955757547606) (lf 7449600047) (lf 7449600047)) (lf 1679437) (lf 1080992018976014504)) (node (node (lf 100615582834835) (lf 16643981317) (lf 100615582834835) (lf 100615582834835)) (lf 31339638497305) (lf 120960776315076) (lf 16175177961)) (node (node (lf 10805829787) (lf 15033573472) (lf 10805829787) (lf 10805829787)) (lf 139100905971869) (lf 999920078253801626) (lf 16712081601)) (node (node (lf 100616656707747) (lf 105565330604086) (lf 100616656707747) (lf 100616656707747)) (lf 97926681115943859833552900) (lf 12986944728738600452128) (lf 3506473)))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (node (lf 128105521160357) (lf 12483084346) (lf 128105521160357) (lf 128105521160357)) (lf 98531217821735768159698950) (lf 128108474179749)) (node (node (lf 401425) (lf 3219847) (lf 401425) (lf 401425)) (node (lf 106114751783081) (lf 128658162139236) (lf 106114751783081) (lf 106114751783081)) (lf 5436465227) (lf 62129722662989)) (node (node (lf 101715094446217) (lf 13422362631) (lf 101715094446217) (lf 101715094446217)) (lf 101716973658265) (lf 66526963769431) (lf 2089213)) (node (node (lf 106113677893785) (lf 109961363914776) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117047) (lf 139103322218709) (lf 3383707))) (node (node (node (lf 73735) (lf 3195211) (lf 73735) (lf 73735)) (node (lf 129204361715875) (lf 138551351017536) (lf 129204361715875) (lf 129204361715875)) (lf 128106595147973) (lf 57731273498665)) (node (node (lf 29138736029715) (lf 10201636888) (lf 29138736029715) (lf 29138736029715)) (node (lf 103366442524836) (lf 139654083887216) (lf 103366442524836) (lf 103366442524836)) (lf 1712209) (lf 9298240007368015970476)) (node (node (lf 837756402579759250) (lf 16107233392) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819341499) (lf 119311441764505) (lf 1711436585126035516)) (node (node (lf 55528088969251) (lf 109962437656616) (lf 55528088969251) (lf 55528088969251)) (lf 12953575613) (lf 53332690001951) (lf 3227925))) (node (node (node (lf 237585) (lf 3408225) (lf 237585) (lf 237585)) (node (lf 12685025453) (lf 125358553464916) (lf 12685025453) (lf 12685025453)) (lf 50032947060803) (lf 136905372803301)) (node (node (lf 117108525670547) (lf 14630469637) (lf 117108525670547) (lf 117108525670547)) (lf 35737953558581) (lf 1744981) (lf 1144046262788145326)) (node (node (lf 12684894365) (lf 12483436602) (lf 12684894365) (lf 12684894365)) (lf 68723570810909) (lf 8265118743802991411352) (lf 17114833089)) (node (node (lf 99517413531813) (lf 116560312827956) (lf 99517413531813) (lf 99517413531813)) (lf 1613893) (lf 9371954918371161129118) (lf 3359011))) (node (node (node (lf 647185) (lf 3285391) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 123159932829786) (lf 16040468655) (lf 16040468655)) (lf 6241787981) (lf 1630363545496281162)) (node (node (lf 118209782161559) (lf 17046683653) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023593) (lf 990910679573102740) (lf 991319)) (node (node (lf 10671579287) (lf 1187942) (lf 10671579287) (lf 10671579287)) (lf 9298010295745849426076) (lf 53332555816989) (lf 1144052860462039232)) (node (node (lf 819750800901554310) (lf 119858981978166) (lf 819750800901554310) (lf 819750800901554310)) (lf 125908377182403) (lf 15101321433) (lf 3457325)))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 8560118005452542083208) (lf 138550948364346) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 927851487757353094) (lf 127558718357668)) (node (node (lf 1450129) (lf 3441021) (lf 1450129) (lf 1450129)) (node (lf 8855234388183685070992) (lf 139653278580836) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7449731147) (lf 68726792429645)) (node (node (lf 7969822186296669536392) (lf 14362001415) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184553) (lf 66526963769429) (lf 2089195)) (node (node (lf 8265006124671624773776) (lf 123155503644696) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551833775) (lf 9298167940976811344076) (lf 3178765))) (node (node (node (lf 1122439) (lf 3211601) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 119860189937736) (lf 1417261) (lf 1417261)) (lf 128106595147913) (lf 66527500754985)) (node (node (lf 46732801122323) (lf 12214255621) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163456660) (lf 53331750395977) (lf 62129856929871)) (node (node (lf 4093878299) (lf 16912539772) (lf 4093878299) (lf 4093878299)) (lf 68723839311931) (lf 136903762043081) (lf 16980484285)) (node (node (lf 29140078370853) (lf 123156577386536) (lf 29140078370853) (lf 29140078370853)) (lf 12953559217) (lf 69825364451359) (lf 3211543))) (node (node (node (lf 1286289) (lf 3514795) (lf 1286289) (lf 1286289)) (node (lf 8707709976289488486564) (lf 136353669906516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829979607107) (lf 136904835899561)) (node (node (lf 117110136316053) (lf 15301640197) (lf 117110136316053) (lf 117110136316053)) (lf 35737953558553) (lf 1531274456747122756) (lf 62129856716849)) (node (node (lf 14832607389) (lf 13422960712) (lf 14832607389) (lf 14832607389)) (lf 106115557187741) (lf 52233044189211) (lf 17114734817)) (node (node (lf 8412490009117514285188) (lf 125356405981236) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55530505150531) (lf 53332690051153) (lf 3227941))) (node (node (node (lf 1433745) (lf 3457393) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 131956025983066) (lf 16040452263) (lf 16040452263)) (lf 14027432139) (lf 1071986469458493610)) (node (node (lf 7895918115861830975622) (lf 1187975) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107974313) (lf 122609976533143) (lf 1040439)) (node (node (lf 14966841503) (lf 16107315312) (lf 14966841503) (lf 14966841503)) (lf 35738356244511) (lf 68725987057749) (lf 3187075)) (node (node (lf 57727649128485) (lf 128655075131446) (lf 57727649128485) (lf 57727649128485)) (lf 125908377247941) (lf 15101304993) (lf 3391797)))) (node (node (node (node (lf 73733) (lf 3342661) (lf 73733) (lf 73733)) (node (lf 58827831877675) (lf 117660629778496) (lf 58827831877675) (lf 58827831877675)) (lf 57729796874309) (lf 7449927751)) (node (node (lf 1812111379) (lf 3359103) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286629) (lf 16912449638) (lf 33538930286629) (lf 33538930286629)) (lf 14027448519) (lf 130307900350669)) (node (node (lf 32437673631771) (lf 15033171975) (lf 32437673631771) (lf 32437673631771)) (lf 9150449853405299277976) (lf 66526426865689) (lf 1925307)) (node (node (lf 2885984291) (lf 131951596797976) (lf 2885984291) (lf 2885984291)) (lf 9371810785588751483038) (lf 9298167940976408625308) (lf 3293453))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (node (lf 3288703013) (lf 128656283091016) (lf 3288703013) (lf 3288703013)) (lf 128106595131529) (lf 62129454227497)) (node (node (lf 46732801187861) (lf 12885426181) (lf 46732801187861) (lf 46732801187861)) (lf 101717107859607) (lf 101553310987325458780586000) (lf 62129856897071)) (node (node (lf 6241361941) (lf 10201735192) (lf 6241361941) (lf 6241361941)) (lf 68723570860077) (lf 136904298930389) (lf 2089199)) (node (node (lf 88253503491431971867082756) (lf 131952670539816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4765294659) (lf 140202833862871) (lf 3424537))) (node (node (node (lf 1417349) (lf 3424613) (lf 1417349) (lf 1417349)) (node (lf 7449485359) (lf 123159664394326) (lf 7449485359) (lf 7449485359)) (lf 120410416455883) (lf 132506789159081)) (node (node (lf 7822230220957683957892) (lf 15704342533) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524279136281) (lf 12544200349672429617172) (lf 13577312605488510795824)) (node (node (lf 2080595991) (lf 14362484822) (lf 2080595991) (lf 2080595991)) (lf 106115557138605) (lf 1558296054712582170) (lf 16980582625)) (node (node (lf 56628540153895) (lf 136351522422836) (lf 56628540153895) (lf 56628540153895)) (lf 55531042054213) (lf 53332555800609) (lf 3227943))) (node (node (node (lf 1695879) (lf 3252619) (lf 1695879) (lf 1695879)) (node (lf 62125695688745) (lf 125359358771296) (lf 62125695688745) (lf 62125695688745)) (lf 14027432133) (lf 62129722712141)) (node (node (lf 84626873552489231146975240) (lf 11275395112) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 106115288719513) (lf 999917878962077846) (lf 2039929)) (node (node (lf 53330676293663) (lf 16912621692) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956087) (lf 68725718556749) (lf 3252619)) (node (node (lf 89464347826477860678582280) (lf 139650191573046) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 8412670172895966150788) (lf 59930162274341) (lf 3522869))))) (node (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 128105521160359) (lf 119859250413626) (lf 128105521160359) (lf 128105521160359)) (lf 56630151028807) (lf 13134568226422339960868)) (node (node (lf 1187857) (lf 3506553) (lf 1187857) (lf 1187857)) (node (lf 62126769446953) (lf 138553498501216) (lf 62126769446953) (lf 62126769446953)) (lf 15906611405) (lf 68726792478797)) (node (node (lf 84628054252200188107194376) (lf 12482723847) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115288703145) (lf 66526426882133) (lf 16711884985)) (node (node (lf 87045020344130017658339344) (lf 100065759117336) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691405495) (lf 139103053766869) (lf 3482023))) (node (node (node (lf 1220741) (lf 3490121) (lf 1220741) (lf 1220741)) (node (lf 10994736874783114616866) (lf 128655746220096) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 99135754527527676485877768) (lf 62129454243941)) (node (node (lf 84672462880915) (lf 1187845) (lf 84672462880915) (lf 84672462880915)) (node (lf 1387141674136010772) (lf 139653681234026) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14966972615) (lf 139104127590573)) (node (node (lf 50031738707987) (lf 1106022) (lf 50031738707987) (lf 50031738707987)) (lf 1414164371881811994) (lf 123709622509781) (lf 208915598770236)) (node (node (lf 93469629776035) (lf 100066832859176) (lf 93469629776035) (lf 93469629776035)) (lf 11806208975238779502624) (lf 53332690034719) (lf 3260687))) (node (node (node (lf 6198790635083801870468) (lf 3440987) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686315) (lf 117661971955796) (lf 11879686315) (lf 11879686315)) (lf 8560262142083443753096) (lf 66528037642281)) (node (node (lf 99516071190675) (lf 14228168788) (lf 99516071190675) (lf 99516071190675)) (lf 855785096552431766) (lf 8855446076609906966672) (lf 61030076833839)) (node (node (lf 12684861595) (lf 12214255633) (lf 12684861595) (lf 12684861595)) (lf 68723839311917) (lf 136904298930377) (lf 17114833145)) (node (node (lf 99517413499043) (lf 102266661453876) (lf 99517413499043) (lf 99517413499043)) (lf 13624713411) (lf 140202699579599) (lf 3490077))) (node (node (node (lf 918828892453732484) (lf 3359083) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879702699) (lf 136353804124246) (lf 11879702699) (lf 11879702699)) (lf 5436448843) (lf 1117024664621220008)) (node (node (lf 118207768879251) (lf 16644087928) (lf 118207768879251) (lf 118207768879251)) (lf 66524279119913) (lf 120960776315028) (lf 16175177937)) (node (node (lf 10805829783) (lf 15301640209) (lf 10805829783) (lf 10805829783)) (lf 9298023808194401697964) (lf 1810525) (lf 16711950529)) (node (node (lf 100617059377319) (lf 109963377180726) (lf 100617059377319) (lf 100617059377319)) (lf 117111478853827) (lf 12986944728738332016672) (lf 3162411)))) (node (node (node (node (lf 1335431) (lf 3473729) (lf 1335431) (lf 1335431)) (node (lf 128104447385737) (lf 128655343566906) (lf 128104447385737) (lf 128104447385737)) (lf 118210990497987) (lf 130307497435301)) (node (node (lf 663569) (lf 3375485) (lf 663569) (lf 663569)) (node (lf 132503030849705) (lf 131956697071716) (lf 132503030849705) (lf 132503030849705)) (lf 6376005711) (lf 62129722662957)) (node (node (lf 119307280490633) (lf 13422878792) (lf 119307280490633) (lf 119307280490633)) (lf 136901614280873) (lf 53332287348761) (lf 2072811)) (node (node (lf 123705863938201) (lf 116558433779736) (lf 123705863938201) (lf 123705863938201)) (lf 105015911309487) (lf 123709890928797) (lf 3178761))) (node (node (node (lf 188423) (lf 3244363) (lf 188423) (lf 188423)) (node (lf 837765199746654370) (lf 139650862661696) (lf 837765199746654370) (lf 837765199746654370)) (lf 110514274869385) (lf 66528037642343)) (node (node (lf 46730922074131) (lf 11275378728) (lf 46730922074131) (lf 46730922074131)) (node (lf 103366442524820) (lf 138555109113976) (lf 103366442524820) (lf 103366442524820)) (lf 53331750412361) (lf 9298240007367613317292)) (node (node (lf 981871590655615122) (lf 16643981319) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844155546) (lf 123709622509769) (lf 1711436585126035516)) (node (node (lf 29140078338083) (lf 116559507521576) (lf 29140078338083) (lf 29140078338083)) (lf 12953575609) (lf 69825498701855) (lf 3277077))) (node (node (node (lf 368657) (lf 3440993) (lf 368657) (lf 368657)) (node (lf 12684992677) (lf 14227914836) (lf 12684992677) (lf 12684992677)) (lf 58829979623499) (lf 132506789388489)) (node (node (lf 117110136283283) (lf 14630821978) (lf 117110136283283) (lf 117110136283283)) (lf 31339772813353) (lf 51133264076821) (lf 1974385)) (node (node (lf 14832378013) (lf 12885426193) (lf 14832378013) (lf 14832378013)) (lf 95507501207548606221221916) (lf 9150593986187708924056) (lf 17114800369)) (node (node (lf 125906229469349) (lf 117659824472116) (lf 125906229469349) (lf 125906229469349)) (lf 46734143692867) (lf 9371954918370892693662) (lf 3424547))) (node (node (node (lf 385055) (lf 3375473) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 125358956118106) (lf 11745452199) (lf 11745452199)) (lf 7315529805) (lf 1630363545496281130)) (node (node (lf 118209782145171) (lf 17046741118) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023577) (lf 1761367) (lf 991287)) (node (node (lf 12819095707) (lf 15704342545) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 68725718605909) (lf 1144052859925168320)) (node (node (lf 1384489) (lf 123157516910646) (lf 1384489) (lf 1384489)) (lf 117111747322053) (lf 15101321377) (lf 3178801)))) (node (node (node (node (lf 1597603) (lf 3457347) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123400) (lf 139650460008506) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 963883583378350214) (lf 129757741613220)) (node (node (lf 1712273) (lf 3473789) (lf 1712273) (lf 1712273)) (node (lf 8855301943827497320592) (lf 15704342630) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6375989319) (lf 68726792429613)) (node (node (lf 7969822190145161576584) (lf 14362402902) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184537) (lf 53332287332377) (lf 2089179)) (node (node (lf 8265006124671624741008) (lf 125354526933016) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551833759) (lf 8265136760400524181660) (lf 3195149))) (node (node (node (lf 1237127) (lf 3375445) (lf 1237127) (lf 1237127)) (node (lf 3288703019) (lf 123158724870216) (lf 3288703019) (lf 3288703019)) (lf 128107132035269) (lf 57731273269289)) (node (node (lf 29139004497941) (lf 12214902838) (lf 29139004497941) (lf 29139004497941)) (lf 1499191) (lf 62127843418185) (lf 62129856929839)) (node (node (lf 6241361947) (lf 17046683655) (lf 6241361947) (lf 6241361947)) (lf 33539064504365) (lf 119311441666201) (lf 16980353213)) (node (node (lf 55528357437477) (lf 125355600674856) (lf 55528357437477) (lf 55528357437477)) (lf 12953526433) (lf 123710025195735) (lf 3227927))) (node (node (node (lf 1417361) (lf 3539297) (lf 1417361) (lf 1417361)) (node (lf 1433647) (lf 138552693194836) (lf 1433647) (lf 1433647)) (lf 12175256455500821782594) (lf 128108474212521)) (node (node (lf 117110136348821) (lf 15301910628) (lf 117110136348821) (lf 117110136348821)) (lf 66524816023607) (lf 1531274456747122708) (lf 62129454063665)) (node (node (lf 2214846491) (lf 14227767313) (lf 2214846491) (lf 2214846491)) (lf 103916399665325) (lf 1558297154291458122) (lf 17114734785)) (node (node (lf 8412526040113556504708) (lf 12080431156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55531042021443) (lf 53332690018385) (lf 3309861))) (node (node (node (lf 1695889) (lf 3482023) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 136354072559706) (lf 1450033) (lf 1450033)) (lf 13758980293) (lf 1941613)) (node (node (lf 7896026205551422750854) (lf 10200743943) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107974297) (lf 122060287959238) (lf 843863)) (node (node (lf 1318945) (lf 16643981329) (lf 1318945) (lf 1318945)) (lf 69823350956091) (lf 53332555767837) (lf 3195139)) (node (node (lf 57727649128457) (lf 131953610063926) (lf 57727649128457) (lf 57727649128457)) (lf 7822338331541218279556) (lf 15101272225) (lf 3424565)))) (node (node (node (node (lf 172037) (lf 3227975) (lf 172037) (lf 172037)) (node (lf 32438747488291) (lf 119859653066816) (lf 32438747488291) (lf 32438747488291)) (lf 44535120437257) (lf 7449927719)) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 17046683750) (lf 31339638464533) (lf 31339638464533)) (lf 14966989007) (lf 130307900350637)) (node (node (lf 50029859676187) (lf 15033491552) (lf 50029859676187) (lf 50029859676187)) (lf 1531963) (lf 66526963769417) (lf 1794235)) (node (node (lf 1306066984232058915) (lf 136349643374616) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 9371806279240076607646) (lf 1826911) (lf 3326221))) (node (node (node (lf 40134926082057) (lf 3490133) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315267629) (lf 131954818023496) (lf 7315267629) (lf 7315267629)) (lf 7969930299079227113608) (lf 66527500738633)) (node (node (lf 83417800140907063963435012) (lf 12885991488) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 105015642742935) (lf 101553901283135817486237712) (lf 69826572574799)) (node (node (lf 6241624093) (lf 11274616849) (lf 6241624093) (lf 6241624093)) (lf 68723570860061) (lf 123709622493337) (lf 2089183)) (node (node (lf 88255274378863047984037892) (lf 136350717116456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5033730115) (lf 123710025162911) (lf 3473689))) (node (node (node (lf 1679493) (lf 3457381) (lf 1679493) (lf 1679493)) (node (lf 3154468903) (lf 125358687682646) (lf 3154468903) (lf 3154468903)) (lf 129206509461699) (lf 136904835670185)) (node (node (lf 1237015) (lf 15704563818) (lf 1237015) (lf 1237015)) (lf 35737953542185) (lf 121510599237829) (lf 13577312605488242360368)) (node (node (lf 4228112407) (lf 14630469649) (lf 4228112407) (lf 4228112407)) (lf 106115557138589) (lf 14967087323) (lf 16980582593)) (node (node (lf 88858040197222780681601030) (lf 138550545711156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 55531042086981) (lf 53332555735073) (lf 3408169))) (node (node (node (lf 1433759) (lf 3408249) (lf 1433759) (lf 1433759)) (node (lf 62126769446959) (lf 15033221216) (lf 62126769446959) (lf 62126769446959)) (lf 14832771277) (lf 62129722712109)) (node (node (lf 84628054144109948558278664) (lf 12080021511) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 136902151184567) (lf 122060220711062) (lf 8121032761)) (node (node (lf 35736342732825) (lf 17046683665) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956079) (lf 68725718556701) (lf 3260675)) (node (node (lf 89464347826477860678565896) (lf 105565599039546) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8412670172896167501956) (lf 1603340847951945796) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p2464782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x262061c3db0bfd02665d78941176e25e40dc894512ba2e8c04c82f7172d02664ae8ba3176e25e45d789410372224442d81a912e2030c4ac809912fa1a045c989550a5e0c6e4b280af8aea1c9204cc1a910b62ebc4a081b9036e06b45db895d1746030c4ac89790c8220e44b8850100aa22ac05780a901b602641ad831b12c90d6e34188f1114e021c1ad83d7000a1dcc3ba879500a61d862bb84d686b713542b4871112c102be42d8bb7175e25040d481b912ba2e8c061895906b602bc4b2435b92f225c418dc52f12aa2e4c33c876112e902be4b8885b176e25e45d789410c8206a40dc81b712ba2e8c06189590d0624f416589450a0223c445380871786220444387850f1220343e082b306620d845e0835b12a20c6c05780b9129a061415b8053074a0eac3ca837503e61dd408287b301c5030e49e895d128225e43208501099a14a4293895512ca2f0c44088870f0a1e24406884f0f82030c5cb415f8ace0f34275413d8d021c9a061c03f0596251447888a7010e0adc1798951030a041c08280a901360acc19883a50756057c13d80e30f661edc3ba877d0f521e940618071027a12bc2f44bc385961c025d1cbaf128206e44a28891035225c45d1897d0d021c9c19882ac97472edc4bc88390a022e8c49e85370a5a25544ac83dd178602a426c4bc38126024408880ed172d2e8e5d78941176e25e432081b9128a216c0d4850112e22e8c2938965055a2ef45e0c33106c22f044a84ba38c8206e44a281a90a022564156833106c225445de8bc1178625944ba852f17451a0e34183df0bfd2f0e320850117821d844b24bc185e206143808881110e1e143c4880d0f820eac0f98106976f2ebc4a081b9128a216c41c81a9176e1c1c2808bc112b215044aa864312e217fc340867912fa1d6c4ba4bc189b22ef605482b0976f2ebc4a081b9128a06b40db88390352140447888a7010e01544558bbb12ba2edc4aa85410a8e152c4ac8965127a0f7c1eb8bc109ae15dc02987950eea1dcc002809901b60ac417c8bbc978323c44538087015e02e45634bbf8dee25b25dbcbaf12820f744ac8bbb12ba17f40dc8945112206a45db8bbd8df625225dbc54500e623d417c82b1055a033c19880f516362edc03a8073075a1d1c1ad839c975f2ebc4b64bbb8a6a14ac4aa83dd12b11dde4468776977306141d547a38f4601c25dbc72712f92ed6120823d07552ece37b895c975f06a45d7870717592ec60be837b07512ebe04a809104321c0c5d6c6eb12f12eae1878218975302dc1514ba786660e925d2c6eb12d92e8e4aa867917252e862b484d4973f1e540294b9d8e522e6e44a87850fee0a8a5ccc6ed12b92e5e3778948972b02ec26b4b938c7e2e461ee85fe971f0d141514b8d8dda25e2564c77515912e2e1a28728971302ec1514b8787ba2e162ff885f09a92e0e10e82230ab2155c090812708aa113c5634b7d83722df45c0caf70c012dfe1bb873a96fb02ec0dc82e5054920ae445882a86d30f1c23b83fc86cf0da4030836696f70bec1604b7989060fda5bbc5350a8e29725bac48307f92db65b68b75135a18f451c4b758c9218ec4db4b73948a190c54a4b6d96da2a3a5b8c2e5007e041a5b7ca6b0a5629625b6ca3f0c8626f25b5c52d09f52da60f282c4904b21dc4124b678cee18422f7c5ef022d2d962d085e296c707641624b618a721c2a5adc6250ca62d6a5afc8930fbd2d7614381fe96b72d0c46a4b59839e0ab258cc023003e2c625abc35105592d5619d832696a712ec2f34b519072224c4264b4f878a10525a6c2f90e152d2e35080668fc3220c3f04b4982ea09cc1ce4b47967e1ca25a2cb0115c92d0e01180210c052d061f98610961b0e345864b3f95721fda59ecab910752cee1c382c296730cec4004b3795ea212a59ac27301092cce37888d89663202c3fac8930fe92cbe2db84f8965b10042124b2b9126216a594c887164f21543e04b258f0a22023e2c88b0f892c8e440888310192c8632f8af8963f1a2c3138600963b0fd40334b1b85f20b0a3f1c3350e511e1e3c387e28d4f1a9c0334b198aea137258bc1a304612c5643f8b1391262242588c52b0e152c3e011801f09b12c3617982c296170bec1c682c69613149c2de84f895df2bbc0fd4b078b8a13fa3fec78b0ff92c1617a82c496071e2441f4b0189b2217e42f887710792bfe152883f15fb21543fd4afb912620e257cc30f0e152bde56587f895eb227c44e4af38b8613fa400c56b0e511f7643e87dc8f1b1e344004aef95de1f8a578c3f3088d209e3c4882695df1e1c442870095db1e9440fc87d103d2bae29484fa95d30be41624ae786760a82572c3dd0c052b8e1ae806695c314ac27c4adf84b2089256ec82b1116206256dc6150c2612141fb4ad98cf219ba56bc6810cd92b564478867913e219a569c6b114fd2b464ca8acf8176274a432c87710c92b3605484d695971e1c42f41d38c2e184432a81d2958b00140dd8ac48f471e8c3cbc0530ef31de43cb4ac98ee60012563c005158b014c3b9888b0f292b0e3458ac1868a1c9a55fc3dd146d2af600280710eee22343d14abb8f4601c255cc78511292ade07684fa956b035427446298a1a2a4454d8627155114362868a8b0c5e2a3a286c6290c722a62283cab50a0e291c2868a4a8a0f14542838a5c956b295453385031509) (ReplayFast.packedGroup 6 0xda263dc6550e15091e123829698f3061417083a498ef011408b486b90ee21aa63ac9e918e71be45274c7185421fde44187f690d3224c4344c6f87e218623d0c7a100e131b60bb85e898d7109c21483bd07c931a62bd834d0e51212605b834d05451e7602988490f39319e33d872698cb15ac5244c6384ee086243ac87510ee2142621cc430db131865b386d88eef1ddc00247f18ad62e623bcc28900a61de43f8481b90fa206a62fc0a90545317633c8a5098b7068c0eb4c598ad61c9262bc47b0d59315620784fa98a719ec5284c51839e2d5a627c40f09ed31363788a4e98971d9c5254c498de22962623c41309ed117e22f83ca988b1b6c621c72716972c4c43846ab87e21842351c6a316951aa635480650d55310631e8bb6987f30fc37a86fb14d530fe4f586f313f930f654f8c3b8de629821cdc17102ea2b821ccc39b00fe0e6209dc895109e15ec394813b0bc508362c9859100cd082e106820b088d30de18280ed186e045c61cc43509f530de0a5819502d613e261ac175073930ce25d86b10c6219ec36c4c318a061352617c2b1055a054406d4c2d8e2e1c7c50b4c2b94f61c645034c29941e0cd45134adb95b600ac30a4b858a262e12613c1c50c252cd601c8b34984b009c01584e89847144c5d74c218c9a186260fc52b09cd2bde0dc8af717851e8644587a095ef2bdc1504c1d878e118260dca770a8228d2275c027005613aa42fc4d510be180a60cc74f1301305e3408724982b0a1c3704783812e024420084090f052efe31385fe90bb220c1e6885d0bfd01665df805895e315045784be58d160f745efc725167a135241dc88310752f1e36c8891912221c2455c8810c011ef6441885c80b32e944bc8be500b1167644187bc80b301643ba458d8eca254202cc95d174a25e4604858d0ace01642c0853112b213e45f48767178e24f44a8897d00ae01542ce894505f20abc38f836a8b3b0d1405d82e117362e2a02cc95d174a25e4604858d00aa01642b3859d0a562b8427b80ef182622ac38b898091eb193438548ab92fa1ce42958be912a201d403988f500ee22ac385876f0cb6196420a801703d60b0438f839c915725b402a88ab11ea01dc17c8303128a03644a08b8b09d222541e68b4f11062bc442e89690c5a2f7a609c75317b9304638d89709047220c4114c0f8d162e4226ec3dd09b922464498890981b2fe44074bcb8a162f2a58ac5251629302e5928700962b2c543804c0980aa01645fd8c050b35301e1b782c0980b2f743a88812980714943804af18ca62bc2448c8910e492ffe317896c97f72f944094af1812e02445784bf990ee21d25f2c74717b92bf628584090976108a41fc83f15fa0a8a3d2c7a500e1214e42a8852973319ec39247758eea25223c1c43f12a9174633c86008b972b5433745978d1617fa2c6c56700e623d42cf859717ca25742e885cb12ea2e644bc8bfb12a2300c4a4858d05f2300449e85eb0e8a259458d850f17fe03d442680cf0f060abc4488bf88b1b17444a2858d0f0b1c644a6458d8b1a25f45fd8951068a300c4a48b9912f2165c2e5897517ca25742cf85670fc6224444a87830f0a21343fb8c050bd62592602c0930122301c2f085e3097606144aa893d0a823012603c09301221404287850b127a2554602c3050e16046432f80a912820b7c1514c0397ca1bec4ae4c0181260244188854517e12ffe04980910bc2178c25d818512aa24f42a0831117e12ff60d4860096bf2d7c4484bfb8ba22e643a9897897f30cc42c6897d17ef159c3944bf586761ca25cccbe51731172e2e88be512ba1d3c5c6458d97ca165c03b80730b0e16342e545d197ca165c03b80730b9e16042e84bf391361ff4150489d913a227c4374bf181aa04625f2cbe517b92fbe1a28bed8bc61ca45f5cb1310992fa6049809101da2f9e182811697cb016402a85bd0b86166c5f1c74710251e263c4885296d703b45b54bc3837218022cbc05900aa2f0c5ee85bd0b86165a5f0c53912792f7e0dc860297bb26045edc6f112d92f6637a898097af19dc2ff4aed95da01c25eac5350e152f4e28b8bd1830a178a5e7c0bb05492f362898bcb89761782431c88310c52f260768116978f015445580ed01de036a3c4c7950f1221e25e2c84d0bc52f0e4ae8b8d00ee01cc02c80550bd6173c3a3859c97830a1c0fe4bbb815202ec1578944976f0a1c36d4baf87ba13525d1c74f12e92e5e0c28b5290272e944bc478b8f16204a55cc6f313011dce2ba84d706c32cf43964099974a25e40d48971012a02443b9809912a20d844a281b912820c54381821886c30c2c3e0895d0a6214ac5dd8965055a2564198836112fa1a042ba85ff0e5a220655c885c8f831bcc3bec753130102663b98ba512f202643c1887112e21df43e0897490b70be415647c18cf21f044aa896d0dee1ac44ae853112ca20e625d86d88f8314d43d9cbbf12b91e5625d86e08efb2e944bc80990f061eec0d48501177e257429885350a7225944aa893d030a1df432d8709128206e401f82eb128a2ef4083477d974a25e45df895d0a7224f42988965030a14d44aa80990f061eec0d485010eea25243be8941037200fc1758945020e0be45de477d812a024418182188eeb1be44b64773974a25e45df895d0a6a2554315896c8c8326041adc6f5129102665db89790dda)) (q (ReplayFast.packedGroup 6 0x31962ba8c649a470fcc2744d218c5a180a68fc00f1005347600788549a37226442985e299a715e46694d1991021c9a68bc0a9183d345629585451321344e1f986189a2303b408a4d0f87e6139219bc2a1066e34360d58ac69a170fb42724d098a72335a683c0b509ad0f4e3d083d31575341605c81069a07100421143d3973e0f4c3bb45738ae6337204fc09f01c5177e3fd8b2716061fe441280bb0a2e00fc1ee8baf16e2177c2144d01834a08ba67fc3f70c2d33ce1998cf2907f20fc26b4cfd811202340ff43d387a6135267dc3cd0c2d2dd64a4893d16ea257267cc3dd0c0d33de35c8a2499eb14d4223427d8db61b6413e8c9499e702ec63c8cf196620a8a677c33302fa0e92676c33919d702f41514ce98022003401c4ce7807e10a2672c68d09721b622b9c5770ae61e5a57fc0bb15fe3372671c57319a52b963218ae499c32f344ce4cdf897614842f04cdd8a2e2e5266dc96b124a1e8a66cc52d19af03b427c4cd586660a8a669c4b50bc133460d48612999f0a1c1d14ccd85fa332e07682c2866f0cdc664c1b50541078e0ff81fd0336078a663c2871149331650c82ff13cd330e55084bb147933063268cb709762a6265fcb5109a932f665e8a4b0a0a28da65ec5030a1628c265dc56909ad228e3c588a299730a1c16f83a2996f194c51d4383870a0e0c3d1477f81821dfc3d74cb5824e2b1a659c4bb084d32c6047808b0bcd32be53e8a5f0b4229ba4b0c9610022003400787ec995b0f8c002881c99571f0c4338b830cdd32a637989ce994f29643798a46994b1bcc52d4ca3952a1bcc52f4ca18ae6327e1ef84d4993b27442d089ce99370ccc47945b19936327453685b114b932762d285ab14b5326e5448a6b0b4229ea64cca850ad629da64bc5c70b92004264ac4b909661e8a649ca6314ca2984358866e9923035c1af82ae991f0bc401f81fe991b2a242b58a7a991705ac0c94c89807600dc27d4c87933a2664619898c990b2a042b58a7299071bd4640c6f113e52fa65f48c7f954e1a0454a4c7d8d6219b25f4c5ff15292bde34085fe95a70cd409e492392462a843408a8e92732a7c366c6f913f912a625485cd00fe1b3249ac029004e0ac2498c07d00f2173a28fc931126a147c2928994926b28dc291898c92632a144cf8521148124b65698a80809702440254927924e269c16a8982924f0bac1698986924719ec3458a8c923f246c2cd84e4923713a40a984e4922f03bc16148fd802623f2482c33b0d162414489cb3f0e4d243e031812c9217261418289c4920b06e457349018c4e26e247ec0cf11f30ac4157824f03a923ce16f81b9054123ae1b882d30745233e2a088a98ca61c2a452c18505d60eaa44fc1b70c01224e3168af68ee7140c3b9401991c60062446c8cb1125222e463888c910722fc445487d916e220a43bc8eb10f921b6469887690ab239c436484591de2152421c8c3108920b64598842902f22b4416481591b6205a403c8d71029200e45788068fdb233c40147e991521fb201ac0250069006e00d87e8848f00a45f4408584ce091a025c0250095011e012804680930094024404181120102021c089008501060168040808700b4021401180220212007c00f010900360068084803324b400c4893922e0062446c9130031222e48580189107241400c487d926a006243bc91f003121b6498801890ab24e400c4845921e0062421c901003120b647c8018902f249c00c481592460062403c8fd0031200e48d80188fdb23cc00c407b80f6006203cc079003100ee01d8018807300e400c4035806a00623f4c8a5003101f603e8018806f00dc00c4053900e014a002c80700091ec640387b080e321b4038478190da1e023bfc86d0efd1dee43e877a8fab21f43ea47b790fa1eda3d6c87d0f591e4e43e87928fcf223441647d9911a1fa23e9c88d0fa51eae44687aa8f9f222c3f347cd91161f620cfc883033d1f2644988448f8f224c401479f913e1e7a3e1c89f1085050640a81408f4f20543e1479b90aa1e6a1e1c8770785091643b82448787205c1e142458fda09120cfc7cf033d1e7e3e6819e82831f240a0479b8f8e0502038c7a700e1014e3cf80528f331e6402947818f36014a002c78100091dfe3bf80048ef71dec0024b878c562e1a607c631181d316e3168bc28517023414541878116061a0c4c08b0311030600f80c08513023414441c1804207020dec021037906fe01081be81c700bc07141e1806207820efc03103bd078e01881e2881700cc205440d806610321f1c02307c50f8601183e087cb008c1f244bd811e12f2020c01d008112fe04784be8087007402140bf803e02fa628c65317a92fa61248c5a96f30c2c5ab4247812a091a183c30718a12dd629c8be8969f00ec5a74adf80562de2264c02b16e9025e04b84c8882f00ec20b4415807610521fdc02b07f5012e01a804a8997025c26544c7812e131a262c0970989036601380d881b7009c06d40dd804e037214ac09505290a6604a82988323024c0c841978126065a023c035008d012601a8048846f08dc56f41938126064a079c03701e503d601b80f481ef00dc07b43f780560fda14bc095052d0656049819483db00e40f641eb807207aa1fec02b07f90fe601583f887ff00ac1ff41d78052075a0eac02903a9307623b8c1c985730b461543698056) (ReplayFast.packedGroup 6 0x9401483030f2500a60148e2480570a040db81f880531fb438f88b7001600240038803004a22cc5b188bf117600ac46b802911261bc446f88ee8fdb002c0048007004a00a43f68935117622dc0058009000e1bac37888e711de0be41828df9105a205c4638df11b8d016e01f805a91270ccc44948b39a2222ca49ac007001600243f6802b11ae200c3168025005222dc6df882d126a1fec3fa8b0310fe1c0447383051bf2205c46380bb1c1a135c43b85691bc536fe003800b0012009445b8d1185f21e4a49ac00b0012001c4018b63117e0094014802b11ae22dc0dc8935060a37e440b88c701760aa41a2871310ed2d8e01288b70016002400382ff0f2524d60058009000e1e4a471c0f10591237e01588d70016002400387150e1a237c340887691a70d3405b82a8804b379401288e6919715d45f24025804a002c00480071bad230e06f8b6289d70614080405b88061092012c00b0012001c7018025004f377c46940258012001c0058935105a00ac46b84eb118e22fc2e98ddb11de009c456805d004a152c46588c307ba1d1c43b83450aea30c441d88951bee238a013cddb11de0024003800b126a20b427588c7117e00a46fe8dc6804b016c01380251b9513ae68884eb11de37e46df48af81be0dbc16144eb8016001c0048d11115e205c49a882d117e1d446e388d3068a13ac6128541118637546e088e29bab061444c88531bf5344600580070012379a457c5451849017602e88b68053002c00480070052375202ec5391a2100a6004800700160b2c6f288e7126a20b46f788bf05be0b8445788ad102a389c45b805b004e00941cb8029057e044471181148053017401280290422085432d8e1e9c4f22dc16180ed1c4b1bdc4654def9bca37ba711c549032938863ac831c9c3f09ac14b42fd85fa03b459d4ddd81da14cc597405f84e607aa015c02b0016001c00488151bca239c3a386f111dd00ae6ee8de511ce238c367802b0052017c30b427584ea07aa70ec287068a311202fc05d00be1c543564e1b850e0e8c3938e199626202a70bc6eb1029385635886da9c2717a424784be9c231a2c5c94dc19b821cba707c56f0e5138362b784d69c170a1c704c4bb0dbd33261a08cc89c0f0d04150823d074538162ba8bf49c071e4c40a48b7916e1be446d47938dd62152020c793008138064058b13171534360da8d0c99d70d0c6754ba7859a0dc45d34dff82ce03da6fec345017615d428b883e9bf717a425d88e38e9e238a275c4eb11a537e62958c249bef1a2c39744dd8a361372152c0bb05492b960dc8ae49beb1acc56c434b8696359a6f9c57d0e4920161df8456869f1e04402834e9be302ec6cd4def8ea6239a677c37519dd37b629b84f89bd716845e54de983ce0e241634dc1805600a46e044eb8016002400385670aea13ac4454de790aa379637588da9bc71d7446945df81d60652152c1b90bbe0a926f0c28703f1377e3a88ddd91de376e37888da9bb30d1414386b91889344601380251a21375e3a98dd59b9e23ba6e9c7030bf1244e48982a29ba3225439348eb850e23aa6e7c6f1102937360dc863d050e35ec40683a29b97046408a8167032937260c28b9516a2178a6e3c74710ed37161a285e917d61cba6e1c65f0e15370633b868b0c2e235a6dfc6f3119536f60b581949b77149c2734db9837618026dbc69f0d3a019a6dac3111b6703541574db18cb2111a1b2c36306ca019a261c4c3088936be0e786129b5b06e46bd4dab8c7a1acc2ff8da99882369e5958870913f12f444f88349b4b0d240bf83aa913b2dfc44e8c409b4711a41f0486d92ca003c006886c958b06cc5624da183b2301a6cfc34b0d2e1c9a6cec2f90581366601987971b31366e19d856f107d366624b8d9782c62aea648c0ad054531c61a282e118e12c7627384e902aa2c72571cc9115c536560078011006d364e27d84a7169d364604780890852254a6c7c0a101b136360ce8239044d362e3b38a1e9b131a2c36c4d87911e1f0c2ab4d85810203d25c4c2e11711360e2168d81878a0fe26bfc58109cd35f631e81b90ba11a9e047808d0dbd1a9635286a69af71ef43004d7990e21b626bbc6790bfd35d617382df145535ce1758d2c9ae31c0c3084d6f8af60cfc3944d6d87ca206c3cc4d6b85061b826b4c33d1acf1a4c3934d6597d61c926b1c2eb030a0ea26b0c3c708ee0fe244fc89f0f2d346e68d8bf49abf194c1f986148f271e4c3cc4d5d8bc2056c2f44cfb835233ea3e5c52909c906263e581889ab7152c4544d59897626b26abc6130c2e194c1fb4d55967e2fd26a9c2e517113546280870a9a9f0a0c34986da9a9b18943854d3f95c2307c0508d3e9a9715ac6a4cbf517d617826a3c08f192933ce1708cf29a8b12ec35c86d897cf03b429c8be69a870ddc65cc333197135062a08d0e9a7f14ac60f84e51a6603641e2856500c61c6c25184609a7312ec69c4d3b8ada34ea69ec3770cfb0ccc63c44b7896e19f436c4d3b8242156269cc64919cd061e0c387cb80e21f2a236c5e708da178a69bccd7133134d60f482c09a67051405180d899671f1c4054ba9806600b4659890c86730ce45d44d318b3a213a11dc33d0e4e08ec1924405895e10142134d2f8d2e227a696c3771a5134ae1e784d49a530cd40c283a49a4f25140068011001e20b2692cb1317e9))) (q (q (ReplayFast.packedGroup 6 0x23aa02ccba512f201644b68241183e2eca120cba512f20904465809500b225b402a80d917ba18d45d948cb813225a43bec6550b19025604c89690caa0254048877c91230354401c30d05611e0e1a28bf28c6b1cfc31a477d839e2eaa320c33b0e4d18d660f80a115c116362a2835b86321c2a120c941048225b404c89690c6a18dc4bc8af112a90906409894106b614ac4ae809912d22bc44aa8803127a2ae43a7875312ea2544175824086b702644b4894106b625b42c688f512e916366028965013225a45788955100624f4290803f00b212ec2c6882319ce109c1e6878316c625722c6cc0512ca12ec4398c150db2254435c877c848330144b284bb0a4200fc04388a704810d6e1658c0512ca02644b48af112aa2504401893d0a4200fc04388a706b625d425d858d12a209060c28287182a21cc43c887b0fc2208c429878b03fa07fc67384270bd2179c1d583a91b4a098c12084711b3116363a982ff0c810d6e3a7858d130222441ad8944912324f46028965030a0b2c04c896915e225542908941007e016456088950b3a041c05484e69007016403a807300ee30042a28d27100625d43b2895115820d1416f88950fee3914273480380ee01d40398c011a4e02644b48af112aa30144b284bb1006304c4a84803982a21c45898ac0813301d4039807717b6260404c893d102637443a78975112230046938c09112a200c60488950f7a204c4488bdb13021d1c4be874f12ea232c6e88059013224f418c870b0c4a17fc1e684e4981301dc03a8073013224f440988911802349c5ed89810ea630244a8489197b62604409874712fa1d3c4ba88cb1ba2026449e8c0512ca256472c83110e1622444a0865f12aa375c4b6489190262f6c4c0874712fa30144b289590aea3744448881317b626043a989510e9e25d46e88c4112da1ac44b8c71512e139665ed898110261d1c4be8c0512ca25642ba874f12ea232c3a989511ba2026449e807500e601dc6938e3f00ba0c6444a880390062502465c813013224f460289650a0215142a58959119625526e8c81317b626043a3897d0d162e8a64ace1911d530263a3874f12fa2b0c4ba4bfb8fea0a825d6c3451b5a37423c9cafb09a91e160f282c0813325b45ed898101321d1c5d6409981322b2c44b896d17b626044be86eb12f21d3c4ba868b0ea62544714878485170e941d5825b0515026604c897517b626043a78812813325b45fd897d0d16189c2ff83cd0f2630144b28bdb130223c4043807500e6229c03b87190e2a1c5c4a689710132258460486b109ca15ac4ac87250a2e225444b888f195620ec5fc886b0b4e383436d86d915b202e411e8221192939560098e549caf1a2c3924e5583421e42729c3dd1ca315d46ea4e4f871a2dea726c0a906620aba31cc5230c71392e00a80d88bfb190c01f82eb030a0a1c25d85e7109e21443f0882317f207fc67385fd0f2908fe11f8243075511be239846f0bd137f61708dfc9c931a0409e8601066206a41564e47834207521e4c3c90829391605482a301aa2512721c3490afe1ca2720c57d07b2135271fc0930122015408c81170142037271ec3050e15236e13f88da9c771a4c14286da9c7316f42fc4e3783521f840ff4e3581760aa2719c64916bb00fc1758b5c9c630f34308435b85f20d6a717c3cd16cd38b65c58e2b967a3832714c3350e4d389e1a383a29c4b123c24c86d89c470a1c1d54e1f81da044270bc2b101421e42701c17b0bc537ee1648207058537e634086009bef1a5439244bf906a12fa6eac68b1baa17fa6f7c57517bf19ec5ef4c198ade1c922e8cbdb183102664b880990ba1379e70c83a49bcb15d45cc4b918c762e426f1c6311071377e619857510e22c4c5cc4ddb89760f7436c8da70bfd375e2ba8513170d375656588970e49371e05481069b830d144894ac783662b1a58bc0d509cd099e1c382f300c237040a2814b065e0ee438e8267162e0ab26e0c2f3055d2e0632181b91702326a6dfc6790cd936de3788a169b2f1e2c1d14d95858a017c1614c8985620ab40a88c889aab0ab4688c35706b2019a674c2b1055a184c30a8151090a32261298066985f0c3c1888046984b14245ca4b918cf22e425b1c52b09c92c76243815500cd2c062b2871f02ca050c09640c38d2a030a572c949001e0034008887c95c716046dd4607804600843034817927a003c008800d102d2b160c185770bc524d635889d892631bec47348ef93ae1be44e248e78df2298246fc43915bd236e14287a2800f001c5714365800e0d9246bc0071b291a9600386a4918f001c6db48bf800e2c7245dc00719d101ee003807a916f001c4984079800e01e201bc007006d01f6003807c8073001c01c48ad800e322201dc00700750836003820c8d47001c3514791800e30ba0e9c00703a5019e00380668ae702ec0c28029020e15cc3c88042905b205470b88550e8e1bc442247ed849a0a5a3c9c68b0c0108be124822e81c3123c6cb405d868a1cba013c3df07ae2b12012c0e10201002e05d87ec801303c4161400791b6002c00480070f2620b40128027116e002c00480070a2e140c456888d060a0172416c02500160024003882d111522ce6aa8ae6905b140461248038c7a36b231cc6390e01009601288da8fdb0f745808ae480530d040dd82a8804b002c0048007116e) (ReplayFast.packedGroup 6 0xbdc6658397072a204c2e38cd9149e0e3451280ed00e6050c12f8cd709fe140429b8533082608bc51d8a7f007207940d089b900960bb4325870110fe2bec08880a901a2135c09685670ad215945384111856a04440a68194828739d417b801301ca031c58682c505860e5c6ca80a70286080c1584143822a04440a185f7032939d637586e9153d097e37586e90dda2a7c17b8391199629820f0c19b04be08e40f04e7395161bdc52f429584d20a52738c0d1055d39be1af835d00cd1f3660f8b6302a2121403341e183c21f340df4e6d87462cc41504e6b860a0c0c0234e698a5613da733c65f0a823996181870a9cc71bac37789f285bb0bd464442d785ba262c16b898685bb0bbc16e89e49cc3079401c4e5f8666397638c8a0c9cb72c4c3f14e5996262002729c2871ac508b6116800e9c8b29843788a6a86ab0794333435386aa0d4c0334e3f889e1e8a70fca650d6229826f4c13d0d02172a58ec3870581015602a8b1c985f01546174c8980aa32226aac0551aa933a602a8ce8800f0154003436580aa0d9246bc05511ad1a9602a86a4918f015446348bf80aa22fa007c055001d003602a800c802301540084c9780aa325a61bc055186d083602a820c8d470154351404780aa011a024c0550091019e02a8066869f090c1a74bc986022f226edc6f9153d162602a85890b0a019a6e8c52d09d137360a68db29b931bac54e4dab8602332a6d1c2e11921347602a80111a39215602a88550b92171c0064d2f8d022e1a42ac0550b92171c0078c9710a9347e02a81cf1b5e18542428c889a230a1c0fe87e1101a0902680c0551a21338e127815506d5336e1298251056933266968e191c5132fe2ba8c16991f01540088d1e9863140429785331476266432282ef0e01304e0e787909823028407944af880e12bc2134c09850e18f4370846b0bfd301602a858b0b1e019a600c05507e6343c30886151236121c128806697ff03bc1644acd82da2b325f9c14b03212f8e33d89d897c3104427b4bdd866a383a3e6c7cd0fa12f6e3a78baa97b314145f24bbb8dee273a5d9c3cd1ba92eae5d289e08fcf1bd44e247d983ce2dea3cdc3dd0a2632fc5e646838c76375219fc53109ed02ce2ba8c17112e21ac56c8ad7111e1f0c5fc88950f7a22643408dd50d06180436c86db07ae067411c84b304b2351c55d87d90fce1ddc11b8457024e02cc69d833f0bb61e6a5d2c6f113ad2e8e5068b8d8df2278a5bac2cd05be269a59aca110d16282a578c0bb11952b36052812c957327244e28985138e260616a83711a5125f63158627147d25e602a800d11ad25d6527897193ae29fc5128dfd133124d64ed893513ad25b66328a4b0ade29b24b4c8951046108a23ac49b08ea131a4b2c5171b9125860f382c089d702ec17084ea832f06540cb814b008a045243bc055001e0044006887692bb03c427c495993ca37f44c3477580aa1dd2365cc650e490a9617282a48d9319e46d546858d0a36e22ccc6c901061b2a2cac59500c6166244fc08f113d255631d8dda92a30b7c6e6494d8d1631124a4c63b1ca50a9632182a4804f008401341878116061a4a0c8d919b5224e16f8892927b0b7c66448f18a26338a202c50b0809230e3258c8e917718b469740e1811e0382453c2fb1bd105761df8da2813f057404f43c984de3402117c4a30791068e0d1822e91071d3c54c481380aa003c006801110291f0602a800f001a004444147b380aa2cd23bac00f117517463d38840865b0c146ad431b85e60e3416042db81de36520fdc5751861056e00981cb0f2102662ce87e1020a230c0fd4095868a024e16682a080ab2e944bc85d117ba25c44ba805517c625f202ac67b00a902462d2856b0bc1021e29c83110e1501de01f82eb03fd01d61c882c080e703b417b82c480b3004c06c40578f22385c0098d9480ab015c4ae8b8d00ae25743e0805480af01543ba8c0512ca01644ac8575013225a447880930122021c02b8979012a0c2c4a08c5112aa144c039831b112a225c44c882317f2214c3b289750c9212ec3ca8bcd0bd21b64141825d0b3e38940ad8abb00ea00fc49e8539023101d660289650a26021c4538427085210041ec879709ee06045f04073815201644ac8c0512ca02644b4805712f21dd402a830b18a225542898095128201d403980770ea61d9418d898112ea225444b8649097620ec5fc86d91c1a1acc608896080af01543ba805912b230144b285750a2a0c6c44a883b164a015c56682cb013225a404980910562073c4a082f105b624f470f894880af30144b285150e021ba44c08bff0eae25d202ac813063622542ce883b12da30144b2877500b225642ba872300ae01544a6894905f20cb43d9895c865b252417c80951282254404c8969180a259402b805509de31445ba89550a2e061401f8107020a2eec06f836b065a2c6a4a6c77512a20c6c44d878b012a25045ec8719129a09045d1496d980a25943ba805912b215d439187251026225441d82cb12a230144b2805700aa02544a082eb05a62dd43d9c50309ae02a4157836b0de61c644c0477580ee01d40398d2700b2256460289650aea2e944bc896d19ba24f43d98e3f060a1dd23d9c5390f6525b602c8959180a25942ba894590762254392431b80b22564602831a91970cec489463581760b441514241866a)) (q (ReplayFast.packedGroup 6 0x227c2e484f90a5e29fc1cb86ed0dd6298473a8dab122e266417d8a251bfa230e3868a9c913f003420886fe911b0e540f38bfe91131bb43758a611cea103c27d84ff04062bcc29b852f0b3e229c538899914fe28942b48964910f19ec6e040e981d20b1a442c0bb13fe366c51646ff8466171c00646ef8a3a14644c644d3872e238a088c6eb0dd2044454f42f1801a0044422429182fe3412119c0ef09fd07de148823282870e2c3d982f3071225e416241118dd6050c60580f1161a28940a18397181603c416182f505962c3408881f70e1a1bac54e80f10dfa26644dc82f10ee107de0a18397181603c416182f50dd626e43aa86eb0e3229fc08886eb13321bac38b8a7102860e5c605874901e20b0c16586eb153a1bac37786ed03ed0bbe6cb889a82871bac3768a6109a60bbc1ca839102862c3437f478f866a19ec39ec28718891bfe2de86eb144a2834409850d8a1a13fa356c74b153914361b784a30dd616f43a58a9d1612293c27c85bd0dd6143443f8c310eaa2a62286c33516261f1c3f18e0f064e159c538811b0ac9134e17781110dd626642698a7e88b70044006800f11190bbe0a182c305ea0b2c586811105de1bac4cc8a2513721d2c54e82f18dd61bb45308b09149e16f438c871709f22834538852f066a15bc51d87290c962c52177c14305860bd41658b0d02221bac37786ed133228944dc8a7f0e1a2a7438b8a710e3207de2b58523030a25ac4928a0d066a0704400837506e6225444c889b0b3a2c94429878b0e02178c1d585a303ee1e9408281070f6e066e04d80e282871c643758885033629fc0888999181603bc0a182cb0dfe0bbc17882c1144a26e43a68e8303ca2a7446b80370b8e104c3ab8a990e7a1c5454b878f112a1ef422d8e6f055a06a40e78df91515116e22d84ab08fa0f2a0a1c6eb028628943ab86eb0222066c0a18a2505e61d3454e899914fe148c54c86ad110e1c04286864716b226e2443c87f16261e3e38b8715152e1fc453846ad8dd62a64088819b02862894179874d153a266453f852306621ab44dc86470e0221fc589880108611ab63758a99022226640cd8a7f0a461c5454b8c67112a2c9438086251a3e14320a1c6eb141a04444cc819b14fe050c1ba8373008518e6506870d0e2e2a745388335100215ac44a889911362c94429878b0e0217a436b83aa808706143758a0d0a4625ac49280df0e2e29c43868a9d066a20042b588951132226c2ce8b2510a61e2c08287010bc617a41d585a3084207dc3d0878f0085050e375819b14fe04444cc80df0d5a2a640a189b905ea18e20a1c5230c8e050c7294639953206142918887101a0e94729833113720abc15681cf01522a2c0808b290c71221e54c859d164a040438080a90a1a191c15881cf13711ab650687490d592216375819b14fe04444cc84d38dd60e3451282ef072228341b7870d0e2e134c6e441c1866a070469446ad953a1c5c269c3351a5229c40e0ce591015066e3aa81110dd6266460580ef01be1bf454c819b0a0214bc2938a3b149e19140e0874b153a134c4dc866705e239dc60180a910fe2cac58986ad035222147088a8a910b0acc19887270fb719dc30946ad8c8a0bc460188850f0e00fc57781ff03b20a1c16082f31449134e3758a9918160444077819b0a0214bc293874b153a293c51d82f50f22073c5458be50ade10c638b8a708383012451d8a991332037c37e836f072a0e3415d82bf144a07044dc81e3182619820e0c64505de300c444878b110a1e1c01f82871cee07fc1d180a903520cc415a419b981616f40cd8be1038108a631287008383066c20c86eb1532302c2de85d3022226640778979072a1d2c7418a9d1372191c1788759144a0a1c0e08a8b04961c642698a0d0e2a0cd427b8a9718ce103c218842d112a226c01b8b250f16072c0d387010756185c114851d02ee1ab4527858b0bf11f4e5a586da89a71bac38c8a0d0e2a0cd46008a9718ce2c8c527424b92f203bc0f48c4f006d070634582f10c8e1bac46c82870382225444b889b0f7a2fe43c58c09182a31046d28491113d07067148e5c83371bac54c81111332302c06f86fd14760124292864503362a2c33081c112f20e543a58e83153a26e434582f11cee300c054887f16562c4c5c98725149e159c27341c18dd62a642de80ef049607044dc82f50582079462380368497020c3758a99071a0aec15f81e3038226e20f1c217042a092c14b419b822201243758a3b1532302c2de80ef0336020c0e089b905ea073c15684f7082601f40f282c104220e343f641c182221bac4cc80df007e0bc432285250b7a1bac3a58a9d1cee300c054887f110a221c5898825164e04140bb8715152e2e642b38dbb0bf2293c25684d319cd066e2fd86eb153228ec32281111332149406f829b0dde25e412b83950e962a7474189b905e200fc73b8c03015221fc4428b130f0e1d645128287118607f40f181a903361f6c15987d30662359c0e04e8385ea2582740ce8102a6301406d4e819cf6036c73fc06707ea139273dc063029639ea73ec36b00c605340aa8e7b898a17e273ccb1318b139de178803f0e022ca40814aef85e200fc5774c0b8dd61bb45304b23912a147460545f78a7e301427342ed83960ac212fc1d11912185a101cc9709fd050e591870082231bac3768a611cea) (q (ReplayFast.packedGroup 6 0x10c54c871714e215ac3aa8a7e80871bac0b18a9d022639d40218a250eb229fc2b5843080871bac73a811113ae058c54e834500862254109404382221bac4eb8163153a0d1402189b90c8e044c2b3820705ce1bb453087f7164a0a8c38080a9099e09645278dbb14fd084e6338715152d044e375821314fe39d435686eb042629fc08889d71cea044c43f8b1317161d6451241138dd6084c53f82070222275c02189b905ce1bb45308e7504522a6432387010a020a3c4cc80ed0eb228941a28b8b050e225444d87e10fee1e2c15183a3075602a41b781770592044c0ec803d03f90a3e4eb89b905ce1c0428086fd01f214746018a4f14762c2427b841101e2204c12583951c420b02114c7551ce9084e10381110dd6275c02189b905ce1bb45308e7504b20a3c1148a2505d221fc380864704250ba63758e75051e08a4512811113ae2c4c5fa8a0d0eae2a645cc871d152d08a637582070dda298412c811113ae010c4dc82e7068a2e2c44a889b0fee2c943c582a10e0207d4452822913310a3e37588c31ce908a607689b90c9608a212cc5010a4634da114cded1475081e08886eb13ae010c4dc82e70dda298473a859f0b7a17242e385c314fe204c5388257072a058c54e856b040e202c426887f045226646668a25068a2e2c44a888f0fee1f0c49e82a3054215642ab809d026606ac72e896b124a2364677825908a2112c19b425992d6249446c87a5128211343bd42298a46178c38081850c8e2894109c7571531081e5898bf51cb908062b48cdc82c71c3473a40439cea044437586ed03de275c53088d912d6010c2cf85bd0b92171c2e18a7f102629c41ca81e71b56393c4cc8a2511860d142b5846d0e51010e37686eb04b2293c530811113ae39d437e8cd9008628ec294820309ee13e407880ef1026092c7278a250e1a2a741a28715113e2a5c1e6842f07e610b45458681027a22543de8af70c0a18a40d4828f0425010e10086ed0dd6298420c8043010203c420a84fe80871bb43758a6104b2293c66c8419133214941008e75040e1054409825703ce393c38686eb0dda298412c8a4f19b2266427b852714fe28940c284ff0222275c1748e75153a1c6438b8a0d14e215ac0e0804302c6346a103c1110dd6275c3768a6104b2293c66c899905d2080473a8715152e081c584874b01de2a7440a81e51c9e1d545128e5f1532319c3228b14840f1bac53f8e751cba1bac73a8715152e04444eb86ed14c209645278cd913320ba40f7820715321914601887f162608a4512874d153a0aee19d8c6684530ba418f86eb0a4a061431c42078916149417486eb12d623643a48717153a29c43ab833b0ad6200451288b3112a226444d846d030a07043fb88530f16169c1b983390bd22ed425a8940840714a45f042018dd6096452786ed14c204444eb8e750402081c1b78391072a0e345068c97040628941998cd909ee0aec15f82e313321404293852914fe012433e880d0fee2c9415087010352189410a420784020eec3758259149e25ac49288d90dda298408889d71cea22244cc82e90e1a1c6438b8a9d141a29c419d863f09ee1404293852914fe28ec2b58207100222cc545889503520fb459282290c2918fe3758e750e1a2a7408889d70e32283419d871714e21bb45308259149e22244cc896b11b207bc2cf85bd192e29fc0f38e4f10022894236c1850a460ba444a889911361fdc59288530f160a8c150870108da179c5da83ab016e1e7436b87f30515081e19d863f05d2300c43f8b2b16261fd40618d9f06722b9c6488ac68403044437589d71cea1bb45308259149e104c577888913320ba42078a3b078a005444f870d09e6149c54e87190e2e0b0c1648a7f141a29c41008207067618544008a8b112a18fc5928c0295df0e541cb8010913f13a448d80d8911303b466c83010dff325c2f6c1e7058d14662f685eb09c9143660284e71cf6036212cc1110dd6275c12c82e905c639d437586ed14c228944cc84d3871a36aa12cc6eb1cea1bb4530825901da266428e850d0dd61bb453080ed133202ec28e80df1cea1d3451284d3141a0ccc15187fb164e13ac3a58a7e89a71c6473a42598dda1bac5308e7509a6223428c82591185146611985c90dfd09663758e750dda29844448a3b0a32134c44f8a7f0aea005426686fd082a122c2e384f90e32153c5068dab06762fd41b7838d112a223c44d8a2510761fdc3c6878b1c8233b4703832519de0e8c12c8940913f16f427c853313321d2c286c719153a28346f8843089a71bac4448a3b0a321bb453084cd1cea1bf428683970b92227c40a84ff078a13e426982c31b56080417d82071332153c51280bb0e962a741a28913054619dc3fa861910fe2a2c31f8700913f0794269450d8dd622243768a611cea227c2de8aef102a079458582c9144a0e441ca8a0d0a1a003a577c6ed0dd6298473a88d711c70e540f382c8913f1bb43758a61099a39d437e8a7f113e205446b839503ce229c1638a25060226642a784f90b3e170c4b2856914e1235e00884130405227e0f28b0b05920b14512836f07220c045068cf31331222637686eb14c239d4444889f102a079458584d305920b145128391072a0c04506800f13320ccc2e384110a3a02ec15184fd15e61fec2978a71160632ec53f489f8dda1bac5308e75111a) (ReplayFast.packedGroup 6 0x1b5c1c48e8b116e1d9c2dc83ae916f3a2c36b83cd0c4a3a1445b84390c7d22de74586d71d0a0f345c982ff09ce2c941f3865f1d1a22da742c3891d0a39ea747c5271b9d3a2e1c486d71d162b1a746c0a11b293a2e6e784390a561982744c56508ba139a72fc90f0e2e397a742c3890b8214ac0ea4e7b8b82398e008800d1159397e3b28c909b9f13e468ec4f712f230c607784130075243e38b86d7073a243c6f686d70e2e0e744878083073230c43b186d70e2e0e744878399010630c42db8b9298630f3431285cf0dd21db432c865b169e300e27d80ed0dda30b437889b9141a2a5c5458a2514fe2664175868119911b5e04086d6921f020c60e890f0ac9254660f85450e120b1405280f4921f05bc03f845d09ce1c5c48783890e06397a487c16f00fe117427387170dd214f42938b928dd31c0c3b646e3868a254232ec30d055d05be38f816e8ac7003400c44518a26297221bcdcf10890ebe178800d0dd234720eac00d08a105be0ea843704e20da40fb8c0302de158c6d5865d0956158c38b816f075e166232ec011001a243c1fe43af8e2e0e741cf865d00be0ebc37184aa98071c5c0ea836903ee15940ba839f073a300c17f8e630cbe365461889789cc707541b4856502ea0fec61880109a7f2a5452c8a4515662ab44a48a8898071c5c0ba839d073e300c3d983af92f20ebc162445d814611720eac71715a6075469f8717073209cc388843706d20f343128c2d1cf610e47318e849aef2a4c5528d7715553a1e49187269d0b15943b785f90e0a2c0405282c49cf718941e68711185a1c5c1cc807f06d236ac2b28e639cc616dc3804c2d8e221c5c6168e71956628bc63f8e71054b220471441d595a61c44139871700fe020c1b481f70cb2196c1ff8dab0eca1d8c3828065072615941cc82c503aa173c15680ed1cee1bc452789b9151628ec4eb8a7f054a266273bca9514b229145598a9f18fe375c5444e7197d22aca6d5c3fb07fe00544874437886e11f41ff439380c601941b54271885a0f141fd41f784e207dc36b83928c07288c1a289d484e307dc36b800f04e21ecc301860d034d369e37b8a68996728346668cb316a91b5e0ba816f1b561592301c71b0e2e01fc6d381f70026189460e860308721b5c569865f0cb21c447388ac69ceb0a1c5114e719ace16dc6418e6387121dba6b3ce4f1a7f0e247104ad38e2e324236bcd3f0ac9180e0fb8c1d0e2e369c00b83cd07f210540318d67192218947318701002614ac60f84fb0c06070c06c80ed1905180e0d487110c4a19943b286d71816180c56588970de2283454b8ad31449398e0d48711185a2a545538ab31bf21a0456588971c5228bc1c489389c0f248c7038a929cbf108c02186f513f1369e38f8da68727003c1c9838f1c41381e552867915551b2654c8a970d9228926d3c1f71b4e18346b38dab8e3630726d3c1f71b4e005c1fe83691b2e018c009812d0aca36ac7034e4f93862acc54a8a9f142e2a9c5178aad050e1ac419a894c9c0f003c7038e21990624e2708c6f513e5381e1c487111b9219646f6cdc10edd37263b68dc18b6e2b1a6d5c013025a1d142b24da7802e0fec1fb860d08ee359e6b38d9782ea05bc2b24d67801e1ecc13881a698270e5c1ca800e83ef1c5c0fb8439085a304a69fc45d09cd304e579866789ee2b1a0e3cced01ae071c033445d828a04b20fbc0810e3e020c38b839f073a1174609860d07ea33b4579871b158e0204041839f073a33640248d3703ee34fc73441f78cce0d5417d81a703ee084269bc64d1923010c322c6451535304e040871f0e2e005c00983f900c611dc6094c47940a1bdc5064bbb9776275a22ec017188e1834648845d094612946ab83f70872341627b8c4e81bb045408b814b01b9333653f8a0d144a275c33e8998989f010c6278a6699231c7c38b8c9115e63332676ce6f05e60ab2666c081002e004c38d85650b3204b403183f7085a10dc2554cb5887210b427b4c918e3e1c5c62380170c9e0fdc040801300c6304e0968c12989f010c37b8a9a988f1c7c040801700260ff41b48063025a30c2323c647149930c638b8c1395e61592605c6f1151530261848db2980717045c9c70108452c96312863f90fe18fc3808b2496530c3c1564b25951229145538a9f17d2369c6194b23953a2c5637c89fa96171bc453f85ab14c12c0e5568a650b562a0a579c5c1158f1c04498c74d14d5230e53288898dee2a6243fca690dee2a7240acc8713351fce54c8409147d1d3637b8a9e8e031bc461e46ed95661b5e3788a9c8d5b1bc454c464b94ce16ac54246478aea29f2322c6f1156118fe55686f314c918e631c863f131e143c525463f8a0614244ca463994ba291c28b89908c0b24c42e1c9eb0dee27ca267c9e713ee27d44f98c3313dd122e6e48aae88db010c4ee445180863472226ca9d0ade29c21b6c06300ca0db2225c11918f6012a0bdc17b0bc60584082442f8b7e16ec178c00f05e1108e0218ab08673019c7378e70866f120c73742e9975a27120e2c1c515b50b9e5fc88250db238bc21142c98a5a08a406a84e7090608341b2828f839a0ad2020c183030a010212cc52d162d08a606a8dd08427048465a40438086398a103c5c90b8e1dd20c4c1590311058e33d8e1c822735f433c8da8822315bc5c540439cea1bac0898163153a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4c0ba83fb08720ff4031827106d2132438b811b1c421c141618acd0aca3a6c563439f952a2acc5568a591ca22a2214ac30b1b3a391c77741758e222b4c326860d0e2e0f340ba83f5052a138c1cf8e210c9a16042b386530e36157c5638d0912d239a21cfc4a306160e7a251c5810edd0a560ba8ad30e2e046c14a84a31916139c5978e2095bf34cc56f85649b0b16dc0b24b2f8ca60bfc56382c3122e332c59780f11a6615942e08e9c89471c5c2518e20991714ac56344a395a61c5c32681750e362b1c251876e983b26a45068a171422271c4ff8a0f0d72058a597c22f0ac239a2251cb2f01e2128a14ac17507ea2b4c3068295061639bc156429582ea2b4c329864d0c1a1c5c08d82951c412b7e2e285c11822105427d449f898a020424f8e8887ef27d437c8a96852b2c6c17c82b109c20354067871b0ede0a5476084a301e90a5638d8561045e307427b8d8482eb2b4c329860d0e2e046c6ab8adf07ee018c032871b1dda0db40ba8e210caa193417f82c105860a5456683b90aca1d9c5638ccb191505d671081750e120b0c566856509e22b1a0bac64d0ca619540258ac712a217142cf85b7032a30c45f386f11dba05d2776c6550c1a3bb47788e2092a3254427c4ef186163bbe7688ac69ddb0e4c38282ac9dd72a2c4dc8a251936275a774c8810bfd3b9e37c89f09dcb1bdc52e4ee3944a0dc44f94ee18dee287276fc6f714c932f6345889288a332f45198451148d3b6e76d86f71dbb3aa45274edb9d6229a276cc6f913dd3b5e555857515053aa67548a9c9dab1ca436489c7171627fa75ac6c91d6a271a769c7290e4a30a433d8a110fc628a2768cccb00ad3b3e3ba8979058d3b362538414894716dc2938e89183a128c27b4ecb8cf61b6a052c0a5006d2f8e5f189da9d93209c43c4ec7942a28242ba8a029d8b28341bb8a249d8305cc7604ec3904a339a325c64b15613b060b6856499ef33dc5144ebf85ea0ab275ec6f714093aee37d8a609d73263c4d78cc714353ade5128e2313713ad61a289fe996332c44b14eb395361be44fc4eb194ba15d45234eaf94520dc44fb4eab9d5627a273ace75136d3ab605080369d570dc450d4ea98aea29fa753ca1117ea276a752c68b0c813a8e0e682ac9cc316dc27b4b7b9bf62dec0508e609d4337ec17a82c1040a079401c80a11acd3a7e27d80a111593a7616182c1006e07a44bc4e9b8b82171427d891712f234d44564e99950a267c28b8a549bff046447e8dff02293a5e37a89fa82cb15942fc81651d112cbe2938b2e9d2b28541bb8a2c9d2716042644e9188ba1ca460b8c2895732ae44e946c38d861ae43598a968d872a643618aa09d1b0c2c157411b8e3e046a72fc64d0cb20fe26f6c6b11c39046e38d811a9a6f284c5fa89dc82eb07dc3788a4f133229fc0ba89d683ef2a2452c89e1145e25944d1417592ca289208dc175023505be6f68e5f0e49046e0b7811b0ace0f340fb83c507d20fb438b87111a6e2b4c56384f70a0214c461886f10dda293c54c8bdf152d3a2e6268a589bdb2fd446fc9db17322762333c15302aa0aca0fbc16f0236120c2b388df0b020fcc26f85870e2e34dc6488ded03ee10543334ded87e618341e68ded158e13dc66b896988021bb474589690de232dc4cc852114fd25a63128e8b0de22a6454b8cb714fe33044b48b989d17285c5538a9f13c229145448aad1a0a2fd26f6c0070edd07de04081f69acf0bd41584d378e2e34dc0b74d05969630ca46fc16f0c1a046c56f88df085a120c6ab8d0495e70bdc158416f8e3605ba364c33b066a272222eca0b0fc6288a1cfce6f056905be0b781758abe046a0b7c11b02ea120c6c184df02dd07de041839e82eb1c4408d848307fe13241e6871703ee05d422e8af3002111763128c910cb2197c6b38e210de20e244dc86c9151507de08d848304e20ffc21c816f8e2e199a08dc71b0e3e046a096cae50df2204a08dc11b025a05bc0fb871708ba0fb41f98ad31bda0e7c041807b082a39ec74287670b9d3a1660f852b014213ea73dce69158d37b61c48ac70a5639ec6e742bb94262a8c5578aa905762772003c2f3000e0ab222ec71708ba38826e4c7290aea29446338a5298632a9c5598a59148a2ab454f8ddf15112e4e50b8ab313c237bc32046e994aa2a8c3748aae8b3336dc506445d82360e2438b812d02de07dc569865307ee117456383890b8211de17886f11025117632a864d0b320bfc3298ac70aca117457185311b2a2b342798063099612aa1fbc477078e0fda571c4f9186213da4a8cacd0ac911764bc8b4f09fd046e388811b0e2e05bc22e864d1bd91ba65208a851536377c554445d8e2e372408d43999c2e0b1208dc12d0e2e0e740418c1d04e60e642b2871108ba046c273895117262b8c3744e5f941e19ec5084def954e19ec5564d97948e1bdc5274cb3943a2c9637b8a24825b020460e8d9682371c5c0b781f7073a020c60e856502360054052812d158d22de1998326825b13fc216841482370e740418c1d0aca117408d860d079a01ec09683c5028e0acc563839906de13dc27f850101da32443268531116d243e4ed89d71396274c4ec8ddf139922de37688b70de232cc4eb48b794b22a9c5448def15591b5e3788a2482df1c7c0b745b98dea2b921d7c6f308b505be388816f03ee1c5c4878e5f1c42) (ReplayFast.packedGroup 6 0x10cc3764e9385f23a4a219c71708663a463788a9488671b945698db70866197c38d8e4f0ece0a943788aac9c9f1bc4618464787ba2912219c6471c421b9438d8ad30cca14d427b84330c4a1bc40788cc31c9d0a9634586f114b229141528a2e8c8f191c5698e898ea22b1a6ffc9af0e7a286a323cda71d7a1c6c3728ad30c8e197c6ff8a39151e29345468ddf14f937fe56986470cbe1b94744464795a61b94563871b1c0e18943238a8f151a26dc358873d0ea6288a323c6e515a62b1c38d8e070c4a1d4c32388950f7a18040d4860505f20ac415680a906623a4474d8e9d1bfe26c45318a1d1c3e1cf274ec9b5144224b439e4e9b94a226bc50d86b10e793a465328a530ee62a0a744c6f714ca29745198a470d16375a152c2a5181d37fe2ba85031bba22543de883b163e135c5dec1a917791b9638d86e497031d945124b4581aa0c442a28dfe91270f7415782ad015206a45a2414382863a72372cad30cb6193432c86251d121c0c3b286e50ec604244498a0d13722a2c53f8a9f152e28ec54e8a250d020cd45c08e29027a275c44d83dd0f16293c6b98ab51331224e74486ed0dca042456987630eca1c0c744864d0cb6196474884e509d2159c05486f11386291450b8a95154e31fc5448a2f182e224c44a89e10b3a2ad44d1803f0a420bac0c28106997f3ba465f4e939a12015a748cad30c9a3a2432c8e778de239da744c74f15a53a1619a8bb716961caa291c0bd0a4539ee433886e9ce309fc35e894c9cc328444d48bb713fd397e5408185133539460e78d66828f093c0a380669c9327bc4f489c519ba261a723c1cd1d7d389e514833313b537de5cc8a9688bb11746eec7250e522cd4345833514511c264b5840912a5191e7488ec70c8e1c243408e29143632fc5104dad8d921c9a073c0e7006d367e51087e31411357635e86d11aba2aea291c0b5004d1476291851d14950936127824d0421336e51282e313ad302666b8073199617042e287b28a87336c2c443378452150c19b8c08829b052c0a682ae8a87150c58b486d802221b2440c08f011617a2204c08f0112256c20484268d2f1a5c6d646858d0a22046cf4dc18af237da34bc697067a1c9a65aca0d0fc6289234ac695196a22040574c8f801a323a6d6cd6f070536ae06f810099870bcc208840f0286245c74e476d87421db265ec2811c4d076e29d81da97af18941e68bd7021132d61ef86950bfd300e0c185e896f72cac5898e488ddf06e46fc45258dde263c2928a30960f019412f4b019bba26d247ccaa11502330c36c473d866a1cf23cfc5431569039607280368abf182c34e8c88886713fc21984f889930cec19243ff8c12042219cc8690cd90c265218a310aea28da138c3090671076e2c084e482eb06ac0ed879e82131c5c26482710212120c0ba8b0107fd0a36515834513b905d63888717079a042424184c904e21c7c0ba83c507d22b4c2af8ac7067e1c6c146463f80863aca2e7ca4b097628c22b2c9d91716289a138c71715a6132408484830aca0fb413845659b0639ea2afc64d0cb20ffa264c55f021110e64de8aab151e28444ed899d03720b9445943c79b5a225208dc8531795042608d8271078e0f14569871b0e2204242b2871f0e2e10e42e7863f099223e4580ccb5158d23e638b8dab1d8219946fd8e208c7f1c5c19f8ac68b9f10e41e387170e3e005458083c5079a18941f683e71cd20fac31f853d093e17e221cc3c70e2e1c7c2b283c50c9a196421c8dab1d822c1c5634439878a39a414a439f8a8a2c5a14ac717158d042638b871f180609c438d8ad3078a005c00a811b079a1894723808300fe04246e085cf099232f421c865f09f60e7c5bd8e2101da388c3b782ff052a018406d88f89c471bb43788a0d0676275a65ec6651c463882264c3cd07d20a3661886ed0de232dc53f8a4f0a261322084ce4700fe020c1e28015079a18941f683e71b82173c2958c1f09f619943b78cbd00fe0c543ec828d021203ca723cac70b8217140084e2386062582699c9ef0aea27a2384c709150132f61988b7a98072b4c3ad8ad30e062b4c138871b1a661c7c3b2865b0c9a0f141e686250e2e388c60187011979388e6418cbc9b0b1d3c7104d338ec62b4a65ece71142d30b66058a9496f72dec37686f1152e04f45454b7b952a2a9c09e8ab284e31c7c1384b2f8e8e2b1a56fc6f714d5172e33d85cb18cd2b3676b8a5292d30d1463349519542289c71189ba8e1315d4528413d95ee220409e44e18dea27aa264ca99149e2a5c7548bde89472acc54f8aad138628bc1b6caa71bde0da6358873c84e31c44569827102ea1c5c08d83690cb2397c6b0806309060db438184e7158e25442e0841509f63a1406c842d81da38821b6c6591cbe1d9424180631ac20e4c1b684e10e120aba1b6cdb509ce033c56389510b8a170420a84fb01e60be474d436986d22b4c13881750e2e046c1e68625085a35841fc80630906128c1b6876f099214ac38d863e8993199418a862509ce1c6c5bd863f15be25442e285c108ee105414684fb021304241dc44a38cca3a84710442d8e2e2b4c08d8439085a128c5638e21196a0bfc74d44a38e2e0da43b743fd8e3630b21b4cad304e214f40ba8e930e2e0da46b083f908fa361456343fb9386278465e8a2e86d32b4c138853d085a1c5c7308ac684e3)) (q (ReplayFast.packedGroup 6 0x285c4d18def15e1051e0a38c5705fe1d4c7104c579b5a051c62b82f91b0934b63f18e191a5925d64ba8c4898af315c6d6c7170edd315e3a78147052a36b47108d090de2312677a8a58828f1c5c0a386ec96fb184462b83ca828f0a540a3800718921d9438d871718a230c43618b7d0e1614e40248e931dba29fc54c8a97147619ec25d8bc70c921bd44dc83b513e53a4e38b8147052a314462487651d510ed60e78ebf076a0862682cd050c6e18c44de4d05947e18cc4d64c498e2e1bb438b8e910e2e16640038147052a1c2c29c8c5100922df438b8e8b0aea34145128a9f1d8a26642c28cb5066a0614175889b13721e2c6244d058de2001c0a382950e1614e46288b7d0e2e3a2c2ba8501145e268c52287e3030a225444d878b130227f468f8e93138606a431b8c6385d600fc04c4c49874e073c6314b7d96fa1d4c3768295028e001c5be87650ea6314438d8c310e1614e46248d051def1bc453f4d058aea243c0b78895112e20ec5fc8cdd102931260a38b7d052a1d946288a03149e292c4e68a3106761c6c5298a511a0a37225bec295000e1c2c29c8c490e2e3bd477b8b7d14293bde77a89758de225d277aca2f13c22acc3cf8a889de728646ef8a269893293c38b8c4899d3072c6744ef18ea62b1a777ca3b097635221d8c3b1042d3bb62a48e3c9dd333cc16a898495b7072c56d4ed78622356a74ac6f713213a266a385e887f70c646ad4147828e0fec3a886ec87f7051c3b381470ea23b1c6168e89028e14c474a800707f62a645278a250d160cd471488950fee1d447108d0913322e245a689d687f73a240a385311d2a001c3a88e2107f61c2a763ca0d1d2f1d446db4e899d12051a1fdc30305f20fea74ac763028d354e0b3819099e70b34168898a975f226c3c58980828f1c5c5d781471d6633cc6d68ac699e73acc7488d53142a295c5598a2d1d2a3a5c1fd8cf313bd3a5e17c8e969aa73acc7488ec107f60c643788d529d830be47104147828e3a42759c2ff1c41051e5d78007028e2a745278a8b153230f43858535129228ea5d7c765175e2b1c6d68eb31bfd36b61658edd1b5a1612759cac7175e1d943768e210de2342417c8d5299e733cc18c89a09d2329fc6ffc6f1151135e6315813c9aa72964629ca2f0f3e27825d7c765000e051c54e8a4f153e2a2c76e8cb5112a20ec3798a610e16140429a8baf1475051e0038ac70e1614d438d8e768147028c15782b10726051a06dc24f00cd028e051814501b530763168df88f3f37f44d146e585ca268a2c2ca0d153a2a7c53f8a251d8a266465a8e191a51127e0dc8e6c84bf297c4e78a1d1362044c53141db93aa269462089c8800f1c4400341c793ae29fc4cc8a251d8a33ca057c6f513dd001e38b8ad3015e001c0e383ff03b6307461e41db838e2b4c00380af07fe2a7c37986f514c227cc5b182f90b0a097c2c441c78dca001c54e8a9f015e2a645068ad30c4a2a2c34581db14fe071c4eb8c530c82197c44b8a3b17f212ec36c871b0d85076e2c0853d1cfa076c6b08109090a059624f8164838f001c54e86e515322a2c3458a9f15a618940e3865f061e1c6c51d8a970d8612ec5bd8d78838f001c54e8a8b0dca2a643458a9f15a602bc50686250cca26e438d85410d861aa439e8109144a1e7c27284e9008e159c2c280cf178e12b437986f5087e29844f9840f038e22b2057c717000e2a745278a0d0dca2a645698a9f015e275c19d871b152e319c44a87f70dea27cc7488a8b0caa26e46a98dff18793a4654c833b18ce22543de86251722314c32f8a3a98a72a643458641112a1ef46294dff9a122662629cbc3137102be3728007153a2a7c5068a9915a6189438d8a970d8619ec0578c530caa37fa629cad3000e28343728a99153e2a7438d8a970d8602bc527862515163a4432f8a3b07ba04f419a8c529d232b4c0038a0d0dca2a6454f8a9d0e362a5c36180af0cf618946ffc9b90e7a314e3b38a24815f2a7433d8a4f0c4a29fc76e80af178e225466084bb0f7a2a2c51d8df90dea1bcc32f81a913e63a4c53044a398a637fa003c717000d0a964bc800d01b9001e56982a507fe001c56384a3183b14ac7488ae089471bb40038ad3054a195432986e50c4a3aa438d8767183a1b2437884a2854b1c5c56982a5052a2b8429580070dca1c6c35481091d2313a4050889f1b5b342471041db83b6042438d86a891fb1be44d342a58e2e3acc56988fd0cbe001c37286250e36381c3b386ed1b6e36b444a87bd1d220a942ff8a5307ba28fa759c6e515a623f432f8ea98e36393a1fdc6f10dda2ab450b83fb15293a8655586b915653a7650a8a5715662df654389a1145a277c74a8cf291fb388400386e515a6189437686f1158e2ab452c8a9513862784684868b16fa268a003c717000e3882219c6c30d622a9a003c43315a60be400383ff160e162438184e4800f2b4c21986e50e2e0be438d86a9021239f400385411cce1e7c27284e911fa16143b781c71b2a3a7407a8cc31cd13a7603f838b1d0307ac6ce40078e361aa40848e7d000e199273ec5810a7a1392003cac716c616142c4876f039a001a2b1c00f0ac510ce38b843295c71bdc53144339c422b4c563871b0866195432986e505f23424749815b03a236540778e4f1a120be43b3853115c639f474082ae9d371d9c51744338e2e) (q (ReplayFast.packedGroup 6 0x29041ee8a90957f292c55f8a7c9ee328244f7837114413c5e25b8f16992b0cd464a4f6f8086284a7b6c5cf14a53dae26b8a4a9ed30b844654f678d16276a63bca8f14fa265c4db8e75114a288a5dcca0913122ee44ff4313862631da743c1cb0c2d2b563368ad51d0d3d9633d889710d631f2012c18505aa0092402c15d15ba2012238c47108d61782220c663008e11027b1c4bb0d621b62149c293039a08620e4c1c90c2517b61ca85ec9ec32aac5528dbf15253d7e5518a910d022aba7aec04315513d6e0218a849df33be44e94f5983060e9277cc3451df13d5e16f89829eab12ec7a74f53986626ea7a8c34509e12e6e1a2805d059a2e6a7a7ca991a0a30544dc43698c060da279cc7bd163d053e0ca814b029e139a77ccb9b00b93bbe76c8a7e9dd718f46ea4ee795323b7637c89f6956b032427445438a8a2c5c06a83110a8615141888ab502121c2a767cee514fd3ae62a08b209cef225444d87f70f1639dc55c4eb39dd6283273bc3450541058e4ff8a111352283c50a8163138d39260a681949a7f292c75c8a529a672ab454a863b1489333e69f8a9280172a3c4ce89bd001628fa637ca2f18732ab44e18c41152925be52c8ef914d522ae6fc88aa885710ac2fc4929945e333c4e148dd9a663922455ccf91479044e0898a94828f051c3a880408e5f381c39788ab06d1051e0208ac70b6e1c7c0a346ab8c662eda2e2c7ed043117067738a8a84a30944308847b00cd16163458b8684a3185412886108ac332044fe44f1859a2e7223ac31918f5010638b8040886f1be41d8c9fb13ca27dc4d38d330d561cba1b4ce0706d22a3a020c2950e3e051c2e285c10b0a1c6c02085350eca0ec473b84770d523acc582870b0212388461c82db0712011c69a8437081e10fc23a83ca8763161414a88dd008316143b2871b0b0a01043af8c6e808338842c2875f0e360a5438f81470b8a17042cf82ff0762012c16d8f391252010479b84f109ea1c2c2b083ff079524a66188ef70dda1bc47a3890f1532283476e8eee87630bfc63d86550a7213c402488a71d9e1dd41d848dd9d6631423d1c8dd125225bc3d14f3d91aa24844b387a29cef1d7c2c24b058a6a370a4bacf4d13451f3607683050072332a2c2ce211e7a25d43ad82950e3e051c2e285c105f22c1438d8f4f0f9a3cdc278870b0cb239dc51289b913323b7417585848f9b14e43e64f4f85f21934674870b09e23652582c65b15f213c4582497592ea388274ec65b1e8525d638f8f3d052a3d4474e86ed12ea3d3a74ec65b1d393d463ad8f3c92eb30e44ba4f4f8dda0a5402589751e7314e479c4e9d9e8625d474e4f4d8de226627a5c75b1565315645680f318a93d2605d81069e8f3d1c518851713193d1e2898521131d131e3518610888b1114221847d098d3d1632f8f4386322d827a0ca1b131e0b544f44f3f8caa0c3c7804f3d8e221dba61cc53501da0c145b08c391e713cde79b8ae89e7719943854f398f9a03b418282db01b92c165828f378f662c6a79ac77503c53c961818dc29a0b341454c89b90c9228ea727ca191866289a69fcaa513be28b45558113138131be7458d3f1e4a393c3618c6e92ab255452c45738a2e15ca4b0c38f12c13cce54c89b91e6319e46204f2f859a0b4c4d24af194522bc45114955953e2a545448aad148a25545534f2d98f63cae1818e2096d303b45b440398f660b1201bc03700720b12449c62b1125309641d8c249e530c5c6ad4b29839e2ca2793ce19114925465138e5f12a10da65458a23136e2a4c546863306d13c965478a8b14fa2a4c51c8ddf15191aae5a58c408d431a843554f238dee29fa790c655061e347a704c6311c113c7e228832d0c713c76196899886830d046a34f1b8752351a3cfc79f15653c661a28cc687530de413f83a89e2f12ec46d86de9e2b0f342124f13935a0cb44d34f118e9e2a0a2eac3450756202c4078b1317f201742ea86dc9e1f1b6c60683aa9807300c3cb4da99b52316a786cc150db21ac44dd4f0b84fe1b6a784c71713c13c1e2a5835b8cbe0d6a782c54b0cb21c2a6d7c6551b5d3c0e3b18a989e03073c67481ed8432085413481ec9dff1be44f245ed860217b277eca950d362a9a77dc74715393be661289a29ce31bec4fe4e238e8e28524aac6b112a9210e0068011001e210a3bfc2cd01260a8c0d9877e9b731ac452844818902131a24cc499091e1b72688c375116d1d8605e87608d4f02f426b45fd8d1e36e2219c7391c45092e078824a86b314842fe42db80260b6a00ec08b00390b2618682c884a71b3c219405580aa094a133c35904cd15ce170857284fb1a9c13e4c378a9630da1dac2f3076930261698d108287189c738404185e6050a00ec01d0081112e6ad844a80b718dc02d400b8a36002a275c51709d51f3617b8c0884a7094c3e64ddb8dea376a774c3a11dd13bd62c384e4885f16f4217480588d22012380c7390e01015612980549d53022c04683aa9d271e140f2839503c537be2d68dad82fa178a684c6bb157531be53f8a99152e255451d47358e6a31bc1b241478e22051a578ca21144e28644aac67912a9051e0038295028e14c43a8870b1d820a5400381470a621c2c16587630ece1d446d68d090e361bb457886f1149e28944eb8a9913322a5c443c0bb110d36b60a38c578ea23882578ca5913c2) (ReplayFast.packedGroup 6 0x2fe4412880d109e1e547058427114a394c2f3846f048609941a18d98832b003c731403b80761d3c0ca42498a5622b20cac24905e20044007800d0e0e22b41d740358022003c00681d5006a205c0ca8305006d06560ca856303aa00ee2dc874f05e100d60ca8563001a003c008850103aa22b422d803b006a14442878843098621b2124c011001e09220cac19510861404008800f001a22b422d850b10da0a940ea41958d9e0754280800f0022003401d8035032a1c1422282a58ea211da0cac1d5032a1f043a98476832b0044007800d03aa0a9446788070d9e25e43ba83a10a12323c0ca887d15d20b1c693882d06de1b8c43b45098022003c00680350cbe3cd20cac195102e3f8415281d5001e0044006803b12f21d44575886d0a1e116a0cac3a103aa1404008800f001a00d44bc8117022a052c7ee8194854b0754280800f0022003401a897911163f6c22d85030a1221b440b8fdf054a3cdc7ee8ae49fc31bd41784fdf83aa003c008800d11163f6c22d8509102e0c14572850310da3f7637a875105e1130e32c84c29fb70044280800d001e22b21a0cbb107520d041d54fd986323f5e385865b0edd3f562748483183d091e2a2835a810b091c04282109c9329642ba8ab29ad734f426a43099432272c26685d3131a35ac38b8747146a290c1848201167a2e2a6b5ca4513962864266898d028e28d42b485a512c919fe33f8d6a8bbf14ac188842901aa3eec08a81190ebe177a0b4c31117ce332c0b48e489fa72924536894914f13f2e7e58fd194ea3f3e538874f1f9b1bc453d4fcb94e218cc31889b3146a0c3c5824fc98de229c267acc51185e33d27e3ca891f6214843104fc5860631ea362c4530d8a19b27e1c95f0e2e25fa7e0c5ab0b4227f438b89ec9f7f15ac2b489fb01b227a2310c2870c6212ec01f81850bd2213c42887e110462fe45e084270c4238227dec3ff1cf93eee2a284290a8608a458b8fb98906166a371c68b0dc53ede3a78a889f6b01842cd4e5f9cbe289a7d9cbbd020d3ec66468ab29f5f2974534856b14b53eb637d8a5a9e97208c6734c7f98fe2aca77ace0d09b234f652183dd15250df64f6837d143d2f464c88a5d17a22872698c2f9187d340e19a872a8ba317440834cf18de6297266ac65b15f10e6e6c98b4f0102304201cc30519b2332c0768b6b094e0e6c01c48a3826a0d3a2c8c52b0b2202a427385671daa228c44d4c358dea27925d0ca2f13c22e3c55945918b22203437a87f7138a279466a89e291471e2c2c8c6f50b211cce5d08c108cfb0ccc6788ba681b30364295870b06060d922c8c9ef138a261c4f28d3d13c503663ae875f0e8e14ac32f870501b20d940768cd916d6364c253891b1dea36f42e68be707360824163439d9a0639a21b2c7471c4103ce2b38b6281b3197c3a3852b01b22d8c050820d0e6e073475f8e2081b31c1432f86551b2603cc06c8365041a1cdc75143658a561d1c3af865f0e0a364c07780f1073a13dc3ae8c1f01ae16441b28ea300cd164624283eb02121c4c01b85cd0f0a020c61a439d878a2d3c01d80830f0a1c4c1ce40d98cbe364c32a80f301de19f47348d8300c6164406c8c1e8cfb14ac32f8d930eba1d7c3a3875b0b3e19f439984e68cfb037c05487130e1e34c436186d70de226647628a7f13ae283439d88a30cf934c65568a2f151229144d189e10a4212ec17081851a61364e2958d9315c103ce29580f3174302040b9889f969e39a2079cc1101e6139c00a859107f10286274889f014200545708ecd09f52ad62a28ab48b2f108c41d8a590832191c7d6859717422a2426a85751e952e863b185979f5a10643238a950f7a2ab46998ba115121d742cb8ab29743296441d8147174229ea7d6c7bd1f5e3ec47d68ab29f6329642898f909f5f2964289876315113eb652c8a95155a303c54f43b397ce0ecc66541c98392019a7d5c765145d3ea60e880669af706e431e868b1af5101e3fb8b8914b1100e201840715793e9e3af8ab29f4b2934537856914f93e8e4b68a79150e15a452b4fa19e8e28dc28d89948dff1d1437f4f9f886a012a6dacdb501aa1cdc1b283ef09d93e7626b896d0ad229e27cdc1c303ca085268cc68b1a322c7a13dc27b06e6358a7ccc32d1c413e5e7ca893901ae0be45a682b1055e18340aa84ec9f2b13343a68b6e9b9b1df4025842981ae0c442a28dcd0231007641e8afb104a2134214801d0bd131b64268c6d17cd3e4e26a8a589f231d7454444f1828e0c3c4f08a59060627f418c89a301760c5451782cb14f63a24544875d15660d142b784f09d13278451789a314b224dc47685d3030a37f42b482010a2e2acc0fb8aff10822bec3ad85a70ffa1e2c4268aad19d60ea45da8e889a63040469885e69f1f29645358b6f16c60ffc3854e01868a0a1c70083a29f1b284c46589dc8c8f29643238a949ee73dcc52a44a38946294a7c5c2d5133d158e00885629f1321c43704f87895a30526f9c6911be51b2636489c69f0b0cd41208e190e553e067c08a0a8947128c52b42b986e20b3415c4f83981a394a7c0cc4113513dfe05d8b9c9ecb3d946f2451d944a28ec70589b88a2b14744c7851513293df67718ccc9ef707740fe40c7818e3942577c39715de09260068036846309241184f798172135a0fcc1a903f13dde507837113e93dd60c2898c9ee7)))) (q (q (ReplayFast.packedGroup 6 0x31727fdc0d9028e15a47f986f11ff52fbe3ad85691ff616944b28bef14513fee06c875b1b731d1c6dc4ff98e8e22327fbca271502266c53989d90ad225942d28747154d3fd64cd8a73040227627f9c99914e229fc10089d69fe3281c50189890402271a71fc4531c7d3fbe2b18a2e9fdb26242908a089fd71bc44e14c138b3a0412577cc1315dd3fa637b89b8814f029c03c4fe792ca26627f2ca0d14022e1c5014fe3861e0aba784c75d14111a8632786a0854b0a944c747898f121cc264ec9cf193a16ac7844fe18fc2208c5fc8b0e9f973f2c3854adb802e2b6a7bacf7514313f7e06580789fbb1d1c7d14e0b8c92382a7edc7390edd3f2e298876e89431cc40c285530bcd025e2ca8489012e020c25081a3834619d27a5cf4b109d03a618080e89f3f196c1818c8b0e153e7670c83aa9dfb2acc5448a7b1f623164731cbeb1bd5072679b8a45142e17ec33484cd1e5a270c0e486771dfa1a64463869f15662ab448d833b0c8219241e688950fee208c37284e7180a2a243b784bb1cc6268c2908ce68dcb02a406986e5054507260e4870f1565072630981a91e5a270c50b84cd1f3a268c7318a2f05be22cc2b384e701a603240e44f9d942e0cec391861303523cb44e18f37148a0b9415088b30ff21e1c7c7871b1f613e3e3b18767155a38cc5174f378a82300279ac70b0cb21dba74ccac716930c146658073169200da6c3cd870e493a262a3876e8eef1bd44f643d58eee0f543cb4e35868a38d2740c0d302aa139a73fc5450622035408a4e6394b239362a28845862e1c2a0e4c4e51a160fd446381c9108932362b38f8f191938be3af8ca19c1628ba190ca2f050e061428b85d314f616c42f1884d10ae1f243c58559114a0c847294b0f850e192460a867700ed23c62b48a7a911b223452c8e6701b230fa446c4cd09e22232451c75f145d22365828ac680f701ec525434f909e213441d8b131dea39347074297852e0d3c0a388ff1162250c4e889db13aa27843a389df025a225444c889b1076214c3c58c2313963c1c29a8b05130a1d4c79282cb0a2e27244e284d71942398c0c280b90b46169c2f483a911b6351c1a383aa852f1c4c14b8303061e23ba416c6f913ad0a5e32a8f43069e051c5828049105a1dbc4518b29039e0d5c3c882191e7e223414b48a39e8e277c57f884f109a20ec58984d51c5e1b2a416c3070ea627821a7c147063e3a041d083150ebe2c144168655060e31ec5b088b1128627444ed89df139614044c285a5179a213c426883b1626135c72087251c1e02e41a7482d8ebe0e840a3831f191e20b42898e7f11462f344788cb111c22aac631883b112a04ec392834f1c1d228e289884f109a20ec58987c91ad6308c5878e410e4a383c2ac8967114520b639c85a5105a29d47e98a349d031ce4389876e9cff29d47e98a6e9cc72f344e58f0717a6261261acb0500912fbe57d884d179a0c2429a8f25186a1bd45f74db9945e29ec55689a305c208047448afb13fa21341818731160a0c226a8c5a51f91349e346801c99f71bc43cdca9914761e6c5454c8f8de228ea631ca3f18462a3a62ec7471d152fbe4e28965130d2f264e88a1f14da25944c94b7d9dfe289257fc9db130a274c4e4873113952bae5448a2f155a1cc625d803a819b14f445684e71a16033403c4673880e2252279c83b08a23b3c7ce8d9688f729645258a491eda024207ac6110cee0be467481cf02e236540e881a9169a140407a80790a6214d429584f3028e0f2c39884490ce611ec5be87650e9e1c8468082af01523a445e48aff1386270457589b29793291451a8aeb14852bfe0a382f915fe3f2c31b8a9d149e2e5e7158c1895ff3e8c57f8a2f10da268c0c28c6311292bfe3788a71153a2bae2d288d482e30be46ca807f02e23a02085cce9056236540858ead1c2e0fb430a41938ea62a220a6c14d03252b96748841903de012c32487e10ea628844bc89ef02d20be44ca803f05d62f040ec8741058125e637c8a7e855702a41558d5109ad23562b58d8718b122b66028e7e9117184c30881d107ea019a43ec0d70b1e139a28ac5151d3121de37989908a4b14944cf8a550a362902436c7251565210e51b85a5148920b654a8a7d0b4a29ba1b0c60711a901f6706856f06c101ee7b685e080f301e403e807b001d205e52a856f14ed204e38b8a5a900f29a47d78991139e26c43f4cb8b1c323c623e0ca6f0c7a26ca3baca7514ca276c4ce8a831556143c2d081850ad62fba371c2f7199517ce27284e707de035c03345c9829a06420cbca2f0e2e287a022c04519ae03b45e4816b032d16e62e485c7001d158e3798a1c8a1312ec2b58bc68987194c46783f3185e111c2f98d40890b27dc4f8862713e511de4dd830313e9116e36983aa888b2e2431a89e4875f0e5c00742f19b72294a163c48509c90a961ee898c85170be4157424993322a6453f8b97147507563a381958dae28ba096c68b18b101de03b8cfb19cd00ee0c285210bd100de043853902d201cc07682091f3e13f201acc5d1499006e35886aa803305fc14540118ad22bfa007c1d5001b204c00686f708b50036096800f0022003401b81950a72205c0078011001a092444589790eea2ba469380bb0a6221b401d80190a6a210c25d80350fd2006c17f83030f82323c0c28287007e19245b887bf0b3a) (ReplayFast.packedGroup 6 0x15cc0ed83e113b62d343298747167f1c54703457380862aa43a88572959b0f3469048f38ad6190a2b9ca8315321bdc532804315521be44fb85351e4a26f438b8a750e8e1d4c5558a290ad615cc3128653151e190c4ed88f3112a1ef438a8aa1183a2bdc0d483cd10b62d8c48d859b0e320e4a479c56b0e323772321c34517162cfc479457395061c5c53a804315521d1c555856b0ea628a454c86f714ca1be44fb85351e4a26f45a6870b13b60b2c182834517162e7444a889b01521fdc3c584e911e60fcc63b43e180862aa452987470ea61d445558acd14522a0c1a28b8b1bfa22544ce87f700862aa454c86f91e0e27dc4de832d11e62a3a0edc0431552294c3a387530ea215cc5558acd14522a0c44a88990fee214c0ed89bd07c237f41a2899d11e62a3c1968ee687c3010c55488c313b60f8417c8ee687c31c5c53a8043155231441f041db88321c5c53a80431552076c4ed8f07061e2c844ce8b050a0206145b28a648ae7010c55487470ea22aac566872487c30f844de8a8f13b6294c3a88a830ad215cc51f85350ea61c2c312874715322aac37c872513ee225416d87bd0c0206a41588c370f2115ce2b483dd0c862e121f0c9db14a60c3c5828751150615a4631883b112a1d1c62c8aaa84bf03647ff41db8e2e29d451f8c59112a20ec0ed865f0e160c0c77341db8a9615044ce820114a5058e7038725112e2fe40b1893503b5058e7038725112a1ef41b485ff0c020d8444787c3112e21ac5fc87f70b3a20ec0dc81b3037626cc4d589bb137223ec49f86c51e1a0d1463e86b1097231142e5814308aa16241f085730166148c4c185a717062e6c3b98163134e097c1c88cca8b13206440e87cf0f42014c11b85a71a7505be0a3870b0c4a1c4438b8fbd119e19341ff84e50ace05bc5538ab3153e29145448aad0cf612ec1298bc682df051c38583ff09ca159c38887171f7a19344678c7b009616248038ef70e3e001c563859f01422f9c0bb900302de1bb2801c89910a617943788cc08b13051c38583ff09ca16243888717200619343b7835d03a2216c710500b9ec61992801c1471f7a400c3b18664a01303546e550078e2e3882802c5411e69400e3b18f629ffb14ac66a4f63828e1c4435490030c4a197c08487170e2239f47488e071ffa40147228b630ace1c9444b8bf9200e2a9c5568a9f1ec62912803ce070d86323c41c86aca00b1bcc3a650038e2e3cac38881470e2e400c7ff8ac6a007051c29e870a9fff14ac38583150edd3ff638887170dd933ce6798987138a0b844f24fc193de3f044f54ffb945e278463f8ac09fef307c5634ff584a62a7a7e6ca3d1c1626ea7dfc9ef0ea215827abcac31af622520e2c655038938b64b68e2c9bff1e7c51740119512296453d801113450a967a38cdd09aa0a944cb4db994ea28fc4ce89db1422146c6f84c619016350a62ec0bb1716225441d84d70a36323c5224bef97fe1bb4745867d12ea2fbc76a88950fee2eac62ac34517112ffe5ff898b1eae26125ffcbff05ca0b844d54bff93920bac4d24bef8ade3f34226467d9436262c50c851b0cf92f3e42788951daa2212364cfa313a2273457f89df0d922fac70748f19436288466e898a910b2aac51689a1150e1cc452144b7896e2a0233eca1b131627244428a1e8bcf19ec28444d9933a377c4cd44b79fea2942173c8f114b101de25d82871c1621cc3f0882300ed085e37889a282e719547a1821702e61c3c1734173802e00545828535081e0c0c27b84fb02e63152173c0d918ba19547a180d90eba3e843af875b028e3c847fb8b3705ce12dc2f384d91ff6264a26cc20109b2287a2f3c9db126a27444e58569097618c457f84d510a20f345fc8c6089b3080405d82e114ea28d426c86b1097618c41e686150c2206a433b86d910e61fdc5e744b78eb6036432a875d1e861d7c0a38f210cfa2cda173c75b01b219543ae8f430ebe051c7908ff703de17ec41b884110ce1ff41738a83132a2884468896314da24b44e982e1096e06a430986770d4a19bc3368239033a06fc3ea8131089e1e6225bcbcf13a50b9e57d884d10821e9c41e8bf90caa3d0c06c875d1f421d7c3ad81471e423fdc59b8bef14ea233448c895f143e264c51a89d10d6213ac0c284bb0c621cc470485e7096e0b9c2bb849702c2236a5f7cafb109a19547a18f2101b21d6c0a3875f0eba15a457f8bef133a26345e685a51b712fbe3af875b0caa3d0c7908afb109a1d742b48aff01b2051c5f74b37944a26645388a99149e29fc51d8ff30ad220b210bc36517fe085c06c875b028e1d7c32a8f430eba13bc1818fc503ca1d1c582850100f2245c387836f166e1bc45b78a7b134629142b48aeb109e20ec10084d713c234d60548e50966f289451d899914e22a645278a97153e12ec0c285a50ad21acc2f48b370e752ffe3ae8b5194fe19f63a38dfe842f1d7c32a875d042e19f477742179e861d6c1818b050092085c0f1826b1a6a2ffc03c467d81b21d6c0a3875f0caa3d0c61a8ffd1ffe19f44fb89e513da261c4e289e71f7e0804416cb510e6119f632a8f430ebe30d467987131ffa03640a38ee9105a19f4800c6f9133119f60c280bb200219f45035001830a080442086f90f162e9c5064ee98df22892679cee919e627227ffcc831ff130d632a8f431e7e0c3c61a4ffd81b2)) (q (ReplayFast.packedGroup 6 0x1e2068c1cb05da33a41aa870d055a0344351839319fd0d06208853709f90a5e2b48dac82c3058408c8ac6826329ec4fe8a59145e15bc1668782823319dc34c869b118e04c438d80cb007204640b087511b2e3bc40c68fa3052e0d043928895112e226441d8bf910a60e6c1fd8cb308a2135c00f86091e4622042d685a10b5229c448c850d1469182652d8a6112b6245452e8a330b4e168c286c6311c82236c3ca439b8c72135c5688c9d19ba264464e8cdd0b42264a1a0ca79150e168453442979f460a5c392887e852f3bc40c68fa31132214c3028f1f052e0cb47678bcd057b28cc37b8a3a852f2264429889510763fcc37b8bd0831b059c3ba4161823200e432a80cb0e36231c098869b0d3219dc7a1818d1f46058414b8fc50a0214d43928895112e226441d8bf910a618243a9847b01ea0af47068acf04022eaa15ec2bd14f503d607a89a282c33e8c4748aab126625ec4ef8a7914ae2a1c4d085170402210457d87a70f1621343768753145a3b7c44282e109d625942f485351e4a05842d184b913f6236c1a042978d361c6c08c818d1f4600e432a8f4301961a6433b839b0ea633cc2868ef90c1e274414b8c591c322ae2307ccf31df21a7430789708d3b23c450f460f9bfa1be44c3450d823231d21cdcfa30caa3d0c3928895113220ec429876f062a31447d0847b1186278453d89a304022a2215eca7514e229b451a86b91bc5063601c87510a623cb208cc0390caa032c4638699023206347a1852b01423f146c9871504be163c6dd839b182216fc734418d80720af429e818c857b3bc434e422d94e2063e37b8a5a831b3f14302414b8e3a177a08cc6551e6d00e608c8e490d32231c38a8fed0232063c065869f158e38f411680130a7a163c6dd818d007239a4286814b093a2fc2116cfed118e1c5408c818f0b1e2b1c0c68b630b7e16ec3078d93045a0af40d3418f831e1a7634c869b0c131c543b7418f918e1c547f6811905fe2b1c0c6c52b1236182438541198d361c54376818901962e940c48fed01961c6c34d867702320cb4329818d0de229c44dc8b031332306405d82e5112a20ec3fb84db1fe60f343b38615144a06a471a418d8e2a3a2a08cc1890e361a6433b8d050232294c5278a49135e28c435c8e1d0a12312c50d41198d32341402581891fda1a6c38d8715118e19dc08c818d0de2063a0e4c1671339063e4cc818f17ce30ea0c6c6770d321a6c463871b0e2a3fb40c4804b1a0a046405d818d172e29d44d98a710d7238746c5418d9a0a146c3b38a3f147626b46ec8a1882333e8c3928895112e20ec5fc811901f202ec7d08e0d031a29d208ccfa30e4a2264429889717f203d40b38119031b29c46a28a6c81eb26344ca80f519c1046644a883b060a07243b7818d17ce046478f80a91c19072629c8ac683133fb434d871b0e2a032c46381310d3219dc5598a9f13c229ec0e48efd14b215bc0c485010e4a225441d8e0d0176268c248c5391261062653d8ab30ade29144f08a9f155a1c9444a88991076214c0c48a8915be2f34100859f19ae268a0c4cab30e4a226c3c5889717f22ab454f89c30c6625fc49b85d30ece28bc34e83451c3a0b7c1438e0109221af462e818907553bf64f081c9148a1a6c34c871b118e19dc7e386091236133477e8aac9f8f13344f081c9148a1a6c34c8aad0e3619dc7e3870b1dfb14f477e8b6e9f8f27840e48a4513861a6c34c8aad0e360b2c18282ff0e3a268c51785df0a7a3f1a0e4c71b14f61a6c33b86532006150438e81c8a0070cb44d18ab314b215bc4a28a2f0e4a0d143394945865a0bfc628894512dd3ffe05d851b1c1935166a28a349fdb1c5471048eb93e626e451288eb14193d3e32989d7144a330402e8b4b1e9d3e867a38fa114953be64e98995144202ec77c48f198b22cf44784c97992e13da786cb4b0f293b7e5438a2d030a268276ec8950fc22f02757c839176e28623bac775145139fe4da8e1d144139263298f369c7b163c066492786e2070216cc927131626ac16c89e49a432aac5418a11133a28a475781c114e9032e38a80ca99ef072c0d34c8994ae2924501898f143607045254bf18e0e17e234ec633182a2f1c67b8a2e84e318cc60a40f5932a16944c940cb8d361a7c463869d0d323b042af8c890c1e2fc47378271055e032c07a8e2097e33b047e58ac6968b3e3c4d14b03889a293a55ace49151123762ba8cdc91871bd446e48899fda28022fac9170f0a01e22efc1c913c10b6e27785d30b42177c58141679532059c29c8ede82cf17d454c81670df238f44fb416791862a6476e83e10ea20f843a98a290c4a059c0a38a7514a62aac2b781db147e2a0c28980dd1f8a2a3c63183dd1076217c44a81a91c1e2e2c198885b13b50376076830500960b6c0b480dc8bbf1c5c53a416791123b9a07bc42900cd036e06a8311009610a407b85df168a0fd46d980db056103de73f83110a8a2fc40b38ab5045203da444cf0d060a15140ed888914ca03b466b8ab71a42246c253841507c21d4c37f8dbd00962f9a579c0d515e53c360ed8a991dbe37760768d929a43146466b4d178e2e1d4453a856b150517d63a383e08bbf0c4429c8b170bbe17d45f84b47968e0a825c2c5671a2d1e0e3c18b8a8ae71d4c2e641db83b60f863568aac83b7010c5548a990dee1be453289f70a6a) (q (ReplayFast.packedGroup 6 0x2226295830505f202823d9c52b0e162d3418280a08b2331fc378859084cf1c8c491874f04cd17462dd85bf001d16465458681152d0e2e2958e650b210b0605d85d084cf010c7af423187120e2c007416d81aa151421487631b9502961a8826705e60e1c59d82c1014a0cbc13781a504622d5a052c0a502da004a052c0a502da0052397c6bb0da2300c6ae469d81e2330a310c0bb1c59183e5a381a91abd16be309888b03a2072c71e45998c923052221c4431406051c50385af0d3a16643298443028e281c50185fb141a1cbc4c48ec71412145c3788a170c42213c426883b16261d1c3074621941a110c0a38a070c421ecc7638a0914061cbc4c4851713fe06143788a170d3a166432988b9120e230c2f185e90e16169c1658747142a2224420883b0f16225476a8e431c1e2d341a38f1b13c522262218147140e3b1c50487b313fe1cbc4c481851406145c2f185a1140a17a4256869d0b32194c7f884d5079a33d23c1cc51158d1cbe2cc869d065a2e8a310c62114211a661968d848b33110c0a38a07140616642d7c56f0ad23c2450a45998c4228445d187b313fe280422181470d3a28347638a090dee28142cc878301bb14e406e45999406144c4c487310736213c4d4883b1fe234d426b4443941a1a6422142998ca62d0212ac22b04aa069c13482988887283474b89ff17461a742cc84430c9a231c5a6444397460be434e8a0d08861c6c75e852b02dd110e5088a0908861cbc50a88f1009628044d48a0d140e15ac37b8a051f762624444839a8b3323c44ff844300962e8c4d489c705be18845088287188e166438b8a071c4627fc5048eb51002226c3c58bb9075612760bb8be6890303bc6c94443974623c434e8a0d065a15041f98653008e111c221849d0b5e120248bc44708861274240c481168123c65068b8d0d3a3f14463c52b188d1a86096869f97d61cc234ec5990e9e1ecc4ff86a10b321c5c503869f141628443c189890ea21d1c5048a150d3a04b42b589c711323ae4429873114011a862cc874f0f6627fc50689a90b321a845c64817879a0282374c3031fad16462958e9d19aa1d9467987630b211a7e5068db70ea6051c5038a030e8e28542b786e9141a282c4ff87511412205c3a78a11166a1174313889711322fe442988c316421a7c73048c38a02152c29a8989140a06145b2481793fe051c4e3874f0d391ba60a38a0714061d3c3748e231406282c59a856f1fc91ba650085130dd11ece34c8a0c8f23151438547838e5e3b1c5048783140e28542b587b3112a1e423d9c783140e3b1c5048a150ad628444ff8a0d0f7a20ec3d98a0b166a1a744e38f07177e28041e686f7184628141148a028f6719547a18ebc8f233b54392845d039e19dc32a86128f07283438b8db68e5f28343a38db68d3b28345088a151b6e2b0c7ab8895135220ec34e875114123c1c14d8ff11cce2e3234eca0d142a2844561889717f236dc500869d0dd31d44504469d942a30cc34e468f8b7a13da142c5130c760f7434782850f2621c43ca46a19416284431381ef050e1a8439789c70dd2285459a8f81188a21cc19887bd163e010c0d4885b14251cbe5088a0b1b522cd450a86e98e8e3dba350ca110d3f1ac434ec715141d1a663a98db68c4316bc506460f94162854504856b09aa0f345b387248b5f1d3c6db43018b5e380a022c3010a6e01121eac6010bfe06cc1ea46098cf61acc28444c5898a12742dd84f68a6714cc66b45fd951628ec54e8a4f129229fa2e8c5d109ad171654384bb155516b66608a7e8a9f1c8c39745258cd22b52286ccf31ced13667be8a0c8497341412543698e460da2251c2df1c01118e3198dec88a3402c56941c5802e0712097c2e11c6900962878024819f189c2fe4079819e01e2077c0ef00f1031606280788193032403c4015802a04ba009c013025d092e4dc899914762a645ae8a24846713644ca4207949e280c17884a281331cfc0ec80c70e2e081c119805703521c64386824b08c611443ab87550e9e3e8c0218a2b153626fc509899f14822abc54287e3030a0bac31b803f01322252228c0c708c6010c22844638a4a1d447d044518e2a1c34063845108c6153c4cc4463818e1c3422885ad1a0a1c542318a97137228ec54d8a99173214343a98895112e12ec7f08a248b5b1c5c40b875112d9153e682899f131e260c4cd898d133a377c28644639a0a118c55489bd147e1d443a9803f15063b4c5148895030a13f6175809888c7341423184fd0a1a1ba45098aa30eb21ac433d873d145514363a8875314122a04496878f144113f64df87511369118e68285d30dd21d4c7698895112e22643f08bf910a6393c39889ad05d63782228c717155e2a744d08aab1382290c3a887531f462a1c516839b85d61882125c20707360b0c48b87150e1a031c0ad80790e2e3144207824b07d214bc1e5844908c61a840218a5515362a145548aaf1eca2a8a1cdc3970f6508ce0e781e71c2e2bbc1614207818e056c0418207082208cc1cd8790840f020c063815b040e385c1cdc1cf03d50d564d9856f135d081e06380490106056c58684f91b2a073c15682070e9e1c0c2e24207839e0ab41988e510152140438b854f0e96010c53b8a55155e03467158e0e818f1b8c0768073071a0e5c1ca839111ae1ecc10384f9068214e406881eb018e) (ReplayFast.packedGroup 6 0x6a44ec83f70ea60be415880a910b60cc432f89bb144e0a1c452899b15e629443b98c3714c50d7e3298e0704a21b0c32f86250d621ad435b8a9f151626e438b875114e224b42b5812d1baa225444b889b0f7a2fe43c586ef1bf224d40d481b706be27cc3a989b9124a236451282d3050e30545d88d4703060d2475b435f8e2e29c43298a8b025a226c3c5889910a61d4432f89b905f2216c158833106be29843a98a25050e229461b899886bf0be415880a910b60cc438b8a710ad624944b584190b421dcc46a8a4f02ba2bcc40c875313321e84512850f1bdd094654e8aab0d622a92121c0a50e4104ee7508a9c812314ac29a8723186100060008fc914f5000629c897507c2140429585350a7214c43578779000211ec1e6809114b2191c1ec83dd0046167c09d88950e4a19dc6b8413b9386192401f852b14b212ec29c850110761f8441182011c1a109c4f080a908020be40ad828b056206a427f8e3301de28bc1e5870306be0942011ccdf109e213441d882316261f2439487251732090c011409189761694048884f109a20ec4118b130f921ca43928b99025a090c34880238662008c2ac8557026a0efc09d89571ad904ee25d82011c1a02a41458943134a014c01f86491062109c249845880031c8c2ca8a3f108629144d68a31131a000409d884f109a20ec58982011c1a1ca44e58351815210e209dc2b70bc604ec0c28cc4800328c451f8bdf000104ee2f18185143217842568953118224341e6813b1076080470689cb01520a2c158833106a239bc0d48e0f0886223c3e185570892122433b83830d6632aa1c1c13b0f7a237431e86008277211c44a8b99025a2372000c47b121a28fc42188c112a62914518898d09aa20dc57d883b15ea1f0c4268895027615642ab85e106021ca43928df3091a1b441218b9f0e761f14415838308b20004094447b93d6263c7b68a53135e11ec3248f4a93d7135441e8afb104a213407a89eb138634e455649eb8b4a337c1f0492395d6291246ec5a50aae024466f8471077e12341f188bf95ba11623bcc5311d211abe2958531008225b221cc331051507d60e4844314520f843a88a831bfa294c0c2834505361c8c4b988e102ce0b2c53a87751a4220042b581c10606225444c889b11662e741b989bd087214ac41188530f1606a40da80a9016e22946af84e903e607d451f83cd0a4200ec2128d1b096a3662352c345173a1a9453a871707c11a962b58a830bd71d441f041d38a561c8c0e986a51a163ab427341d383a60fcc6c941d38a5613e4272891b0bd6166c032848703a51a9635284e91236392c75646a58ace0fb40778b7d11de0fcc5c5889717f23b9c62b84cf0df216fe53f899913ae2a5c51d85210976061433d8dc48b770ac40e888bf055d164e36c86e1047a09743bc41978b4216ac0cb458f87e6194c2a089168a330be45a68665078b1c6c0b74363841a0d8c10681d106d20aca1d8c3ed0c2d0da610681d10b261a942718616867f269c4f38e0b13c9058e53a81c90402276a042c34507420a6c39186cf067e19ec2318c670d6224fc47d89af13660d5444a80850f7a20ec1b486eb0de2189c58f8c0f0bfe26fc4e185230ea22e6c70689b50762145c0b1830513050cfe3678345074226ec319833f0de20db219fc6cf14a226ec1a283a114e6383c0218aa3112a20ec14d8f5706d21d440eb84b684db26ec3198287147a3f343ca86bb0d7a1a4434987a283af1be437b89f514c60cb406e4085912a1bac44b8bf91076118c4df86f113861d444da88dd1866260c37c8f1280c7294c2318a5080b325c429883eb00b217ac2c5858f15c239a46c78d8109d101661f5897116c636ec04283c507f2018c02c8ead1b2502164b883eb1b7602a45b18d610eba1d9c2988751067e13ec28c85bb0b7e018c030800f18221abc1fc801703ae02143858303175625d40f386ed0dae09b44db8369151e0a1c38e89eb088509b635682118de23d5c4dc41e7956628bc54a89231559021605480490e0a19944b081e704222eac4ba8443010a09dc13686751c0e27ac5598f69145d27ae36b833306ee0b841518b310745146672580591d3d0fae298887d12e201244f5833f09f616ec2df85eb0a32003c6dd8c1105f22d34332826b83ce3a0c1358211039a070c03383eb01dd27ae298875113d62d3471049eb8a6225c4024870513d614642728c0518ae230c3328ea3049a079c0f28e8e93d725c46c183c50b1611f44e385bb0829278e3a88a45168a270a4e3c53110fa1d9c5708d531ba50db651789c306da2a7a4d4cab3152a191c53d89898ade37524b8c7510a62376c2b088c30a6616ec3e6495d8d861cea491cf57138517be2f78eed18ad17be298847500961c142f780ed18ad17be2f784f888c719ec231490b8d7a3422483c68b1c5123c633d801a8b23275c5388a4f1be22662174c9a5136626bc6f88982848f1bc44fe40f396562c4c2ff8725079a03ca0cac74f0ac105b6133816d13e2065417489f3048e18b44d342e98eca279478280f906320c444d38bad121506560b689e713e2099c4f9862b0eca279437b89eb1d3a036c17489a682db151418287650e163c143a7865b009605b45d5819504ce30b42a283050e1618945d68feb1371099e39182670b21231e2dd8202918716fc4ae48b985ee36ca445cde70e51)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c942b7814714f50bc63ae8ab284db1d4c51042538ea62792128c7170e222aca120c74714f107d637d89ec83af19ec136415f85d600fc32481850a4212ec593882710a6041c67387310152057a0e9c3050f2105e65138a3d15021cc44cd413d95f620ec42688950e4a221208dc1f50d863fd408d874704a1046e0fa86c31fea04f43a9811a827b07d43618ff50ea61b0c0fa8ff50d6219fc3a8892d027a05e412082f103a63c1c0eb840c83a704f40fa86b10bfa19fc3618ff502f2090438b808503a624d2120c791060a0fda0ebc489129214e423a842883a7021c244417983ea1ac44cd86c31fea1c5c3a8866b03a624b40eb85fd0e6228f472f8a730cfe110c6148179126a09041788dc90a2e226c2f485e30f161b542d08981114a298c23b8b05137509062a08b4d07ed05e60fa86b11336075c61484430d863fd438b87510cd6074c49685fd0e6228f453986bd0d760b843f48179038226ec1788e671eed075e361825303e9074e0fa86c31fea1d4c0fa86c31fea1d4449687170d6229cc4268b13025a10a442b878b133619ac33f85fd1cbe13f449a87250da604f4614845b114a0b2c68f89ba827b07d436187191fe9046e2fe81f50d863fd43a8892d0e2e19ac54b8a710cf6046c4cc813d030a298428785a10bc6213458985be823707d42fe86c31fea1d4438b866b02362e2c0eb88990632214c1208f0703a5090636181f51fea19fc38b8a71152e1d44496866b1bd62d8470f411b83ea2a5c33d86c31fea1c5c53887510cd624b433f89350622021c3c8870b14c21b2c2a585a11132046c20641d7937207d454b867b0bfa1b0c7fa8751125a1c5c335834517163d5c44b889b08522fe43c581d7065a3d5420641d78e3223aa09ec5fd0d8607d47fa87170d6219ec3a8892d0cd6266409e89b90fd224d40eb82f9048216fe6818e5c848327cc0fa86c31fea226c3c582411cb904f60fa86b1133219ec2df81f50d863fd438b830f160a1034790813c8b7f19fc7a189990bfa1b0c0fa8ff50e2e29c43a8892d0cd624d438c85bf05c2110c29a8f251dc607020ebc1f50d6226e43618ff50e2e29c435a86b70ea224b433f870b0a0214d42068d0503ad19ae4968c850ad61ac453844fd971625a4642441d86622ca20fac6c30cfe072455687170ea22a0c3a38aab083a276c27e866b0ea628a46fe8a5316221c640fa466b8d862ab43a387170ea207240b387530e321a7a27ec7470e2e1d440b387530ee910763618aad0e2e29d43a88a830cfe2a843a38aab0ad607243a98a29030a3b9c5a68501083a29942d085e3109a2c4c3e485570cd6340c38c8a10883b19fc7738b4d0a020be40e486c3155a1d445418753145206143a38aab0e2e29d42b58b110a6a294c51f87191da6225444c883b10a6135426b85950bd2107420f80a9056239440d484fd13791a7e4fb8a2905aa34820bcc0bb05c22e2446587f510161b4c348869308b636940bc87a28507192414186930f2919fe36180628bfb28a451386b114490bc61788a4e8b2b15a4631440d83a628fa031c40d0e8e018a244c6b115c510a65458a8d0d622a3a206cff51559075e01f84bb0ad62e6444a88991046214c2138ce7175237ac66f8881077a075c206440387ba146c26a438380b230fa1afca1f0ad628b2136cf0d1731075e2d38aec82730c442a284292011018e1af86250d86094403181d3070619540258ff50e2e1d44201892d0976075c54b89b914e2289433d86b50d6e15ac14387891e9e04e4244899883af012c35889bb144e321421c899b04da276424481d684db26ec1438b8b068a0b7c44b889b17f21e2c1d5818302fa09b2244c5450622373480444398a420e6a201c0630d86094a09cca710ad619ec52786cb0a26225444b889917be20ec5fc885307b2383433f8bcd0bd2169c09c894087070d7c03186c30c4a1994228838304a7100c3a9825288071d4c54f43839c0e074c12886c3027a100c3588253151a289c4cd8751063224b464289491baa0bc41e686f714c6374411480a9126a3d441c189f488071b0c12881d31c0e04f454f8a8b14e228944cc8751063224b42fe8c590ad6225c44c8dd517f2214c1e68deb14c2374411480a9126a3d44267838396d203b466c86ff019104f609e8a9f14e228943a8892d18b215ac34f413d8d62094c3a8813d1259074e51d86b1147904f65468c8514e61a84513406384a21b0c1af862502ce07245508aad147e2a6438b875114ea2a0c2b585211dce1c642218063151e1d4c514845d1a5e0cd444a8a530dee04f43de8a65079a37e4295819981422d8c48d81a910b60e4c2cd40638d862ab43a981c906be28fc32a89bd007e09443618aad1dce1c6422187511506148438b8a750ad62a640b386251452061417586f714ca07d403180551b2a037c0828e5b0f7501560ad81cb05da14ac42d80a900aa041c39f86170f7e13dc1e688251659018e3618aad0ea22a0c38b8a750ad6072451f8521153228a40c286f714ca0bac01f844315421b1c0b3897311c224ac49a8db91d4e074c03186a51a3622540cc852b014202b42d3882308063c520fac1f505f2276a0e9c6c3155a1c5c0e48a9914521bdc53282eb02ce24d46dc81d300c50d7e0ed86531c0e0944361865f0c4a0d7c5538a8d152e26ec38b875114e624b4096889511361ef43c5860118b6) (ReplayFast.packedGroup 6 0x2a9c5568a9517221032183c2370e22195410b4237926200dc11b8113154e000c44a87bd0fee0c1c4f08a4500b21d9c5178ab3068a14c45568a9f0c623cb41b643078ece2ab44f08ab30852268c298867b145e0d1417083071e4a27f45d08093015206a42748d5f079a2a545df8a9e860f28bc5598307155910a63b38f07145e0c1e4e18463153d08de0898aa7155a2acc33d803713c2000c44a87bd028e29ec11b8a45060e10a454a9003127110a62988aad1afa0d6c4e14307956627844d18767145e0d142034237828e29ec52c89e1107610642cb85ef1ffe268a089caa7155a2acc001889717f22a240898a4518662a7a089c1131386197c11b825f1cce30fa11bc11313862a2401b89e10006225441d8a59156a08dc7b18a7b04023c1c4d1423787f625bc2788b04822700dc4f08aa7155a000c44a87bd1afa2a540488ab515661dbc556867b128a24e2048c2371e521dba01bc003111e1f0c44b886b17f222543de897f11da24dc5538aad023602444e18307152a19e456c8dbf0c7a00dc55984291bf22fa40d481ad036e11a45bc844304421d9c54484571d961b642598113099a20142c4815c82272a24559867912fe23b449b8a59156a02cc0a38a7b0b4e32aa01bc75d0e26110c08d8aa7155a0c1c54a87110122270c31e8113099a1d7c01b8e20860f02444e18003112e2fe45538aad02360c1c522864908ee13ac7178a8889d7046c5538003112e2fe404889c3060e29143ae8477955a192423b445788ae2ab223bcab30cf610a43b3845790722a22214caad176e28ba206c75d02250c1e3298a9f0df227f4128cb4d03ef14d4563409184a20c840fb87110696024449841f784a20c841a5865503ee0c1a1a5c53112610c1e5538aad156619ec53d82510642000c447897f11da24dc08d8fb10ede0c1c22180910b6232aa048c091156509461878003112a1ef45538aad02362a547b1867914f62b1c5828a451a662e4452c80d900b22acc2848a88842f1d740fbc1f70225000e1a58251042e29640018767081a3ae41f58930881b10345598a2f155a09445538a950cf20d2c10b8a590236270c61c863d10e203cc6988b7a869710345598aa7155a0d2c001440d8eba000a128c0030eba000c5538aad156609441a5c9e112d23a6a128c21714b2000c29e825106430c3c63d42518006085c52c853d09862ab454f8ab30ece28bc7cb8aa70cf6046c4e189390d561bdc5a6887314d63ef43f0897113c622b40d4872106ae216a001c21714b22a2408983211346000c11b834b0852291455689c30236296454f874d0df22dbc4fe8519048609421a5c21714b2044c1908003046e29142fd89a3154e2ab4559867b151225fc476811b13c20d2c63487250af2014c40e840d138610a632a825f1261103629084bb0c9200fc41c8ec918d508de467876f062a0426023858e80070c844d18aa7155a085c0898ab30cf62a2452c897f11da046c54a86a9025a305c53d85670af615e47b189c30c7a1034522854109ca0f3408485ff10b22cac433887115ae2b646a78ecb0db231043ce8053096628bc3f5883108ae000c11b831f17260c2c385440d8c7a19ec128883910e621c43de8d7d13c20c2c5bd4321954e2ab410b8113156619ec5448a5902360c844e1840d148a192441c88730f7a10a454a8c171afa159c1cf89e08853046c556821702262acc553867b0642270c2068a450c9210a418b8311145e38744f04429842e29642a28aa7155a044c5598a8902de1fc453d440d842e044c52c840d0ca639343b7440d842e29642a28aa7155a044c5598a89152a1aa40968c1714f6159c1cf84e51ff604244224321842e044c5598a8914b22ab418c8321119e2a547b1812d14f50c865538a9f155a19ec522874d186618c4535887101e61df454a411394b22a7c1908113081a270a089caa7153e046c56f8545153e2ab43af8a2f0852044c0868a950cf236a46da89e0821b194c1f98b11021a3742089ca2f155a04e44f0858f022510a654f81ef0a8a012c37c89fd1bba33645f3891b1b790c8654f8a8914b22ab408d89a3081a270c1908a450ebe0942190ca59153e046c5568aa7134610344e183210dee2dbc023842913c21d7c2c78113145d10a654f8aad138618cc5448aa702361d7c5178e2105d606145a68653152a19e436d8f0f10e60cc43de8bfd10b5103606c8ade86432ab414388a284a328bc3248ca102be21e210bcaa7081a10a4128847703ef133410b888d03ee2a543af8aa7155a19e454f89c30c66046c5178e211b5227843898037088507de10b888d1386133454482e7155a07dc3af8e21065a268c19085be83ef2a2426685350ebe28bc7108b4d065a27844d181f719ba167c42087a709d6122606f84f8842f2a7c266895515be05cc10b447795122ab46f28ab284a310345448aa7155a37941284429899a051c553840d08522a5455686791512133408d86cb1566122423b89388b7f1c4c2214489899a10a432f895488ef133454a8aad0cf2189454f847713c21c4c221875f006f0be44e18a8905ce29ec556867912fe23b449b8a2f188221cc43787bd195618042cf85b1035200dc02b447793862a5462d8b2b10e21d7c6374429899a19543298a9f1862051c49882178d9a1d7c54482e7148a270c5568a2f01ba10e410b440d85e22a9c556867b099a)) (q (ReplayFast.packedGroup 6 0x2eb20f3c11513c20a44001870f03cd0a467d3811513c21d940018aad153e270c54a81b9002e2a240a6830684c7270c54a811513c2005c13182551565098e544814714f62a7c0dc814d04c62ab20a6c14d0259098e544814705ce190c7d54115822a008c00b8e21158e0be429a8f3504ab1d6c3878002822b2a5454f8023002e2a244e1830b158e14d43b2875f155a2acc710811514f63ec40968eeb112a0f343de8b1f03520ab467683ad16361b8c76880f1008e1394661817b88fe10fa0a6cf39112904563b280978e36000a011c023158d00ae06a85ba8047012c011853900562964710805b96d62f9c66b816b094e1f32015c023002e13340158023062e13343b280171512291455684bb00b62ad455985130096133429c814714f6025c70680a9085a045204bcafb18da3882038c14705cd016e011875f002e1334015c0dd1c41008e015875f1c42016c00b8ab5156600ac52c8a89148a268c29089c305fe01c41e6864707ba0f643b28aad000605ec4f0814702b629ec00080230e161c742cf855f00ae05c46ca84f7029a03bc1178413012e003c1188e6f1b3a09a41dc417b9566268c17280bb0e3a038e221833b1739026e0d4885e80e300ac02d8017156a2acc5448a45134614840a38a7b0eca11ea015c05b14b2005c5448a451346148427789c312fe23b449b8a2f00e21d6c5598ab51c420adc04d8a9516e6191c0d1802a8137005c4e182eb1512061452c8a45007e148432681a30f76060408380df0176278417c8adb1b2901c64d18a2f148a2ab4001870f1512148455a839b153d00ae1758185007e14843dd87df1016208442682910302041c0bd842519ce178c04d80e3092e12d43da87b90f2e01c401582631979068e3ad8ab314b22bec5898dfd13c2051c53d81039c1e0d44706405b938629144d1803f002e2a24290897f11da24dc2958939020613ec73480df0b3e068c517818505d606043dd87bf0b3a1fd4412884f04aa1d6c5598cd30bc62a7c2b38fb10af618dc5b18c1f079a02a402d82f10c9a2d344f083450552368c68642f1879a0ff212aca8916a62ab20d1ce690a5613ec07884cd05fe1d943af8b111566005c5448a45155a12ec31280030b3e148427789c30cca0624646871d0bc2110c4278d49104627846738519079a17342548617010612940d14103927213344e18a45134600fc00b8a890a4213bc2008103079a2a7c6c9863701be1094410882916261e9c0c08a2f05fe1d943af8b1100062acc332871d191a0fd4306844319da089e5fa89e0830306141758104820714ac27480a916c6159c49c89c3148a268c01f80171512148454f87b31112028431b8103152a19943ad8765156628bc0c282eb020e1eec5898b7b0fc62a9c08ec71d0885040e2958889148a270c54f86370f662d8c2b3891b09d2100401f8017151214844bf88ed126e19341b48b07155a000c28c8ab300ce12ec0c48a7b08ca109c30b88251046072c428887302e2365466f85e9050613d42d385a303021e5c6e782571575005e00b80d38ec62ab200bc34b0d9e000c38e80170eba034c3b3811d153e051c5f7897115bd034e3678003044e2a543ae8ab30ece28bc00b89e1068a270c16f82f1050e062406981a903421c7449c85df1cda1c1460340d38d9e000c38e82f10ece089c54a86cf0006184c3ae8939002e0d9c2218705156628bc4f0834513860b7c08e8a450c9209544568c0509ce034c37289a30ff21fd401f878710162f046d08cb8802f0bc43b38a2f0d9e000c1138a950eba047452289c30c920db40e586130c2e1c1417682ad01520cc40a8801707ea035427188ad134624e4115803f05d633dc0ec81e917821f943c38b27101e24a41b78b1b01be040c2888a6b098a10bc4e34017802e355c38e839285e3089c54a82f106da11ac0a3840c88d73e5c2d788ad0e0a07442dd84578c2e0fb403c440d94f61b3c001875d05e2270c3b38a2f050e2acc08e8a450c9229642b7840d0e0a0ca44d1803f05d61c74221893917ba015c71b8894881b29641b68227152a047452289c3169a184430983cd03521034214c971187d10364d18b450a361e4c3ef436d8d9e000c113818915290bc63678003044e2a540c482f1065325c456342f1844e2a543ae8ab30ece28bc4f0834513860b7c08e8a4513460bc430b81a91f1e2fec3ef42f193461b3c001871d05e1034652c81470176146c0688a7a85e31b3c001875d15661d9c51789e113860b7c08e8a4508860bc452c80bb0a36366c183c71b14f50bc608e8227152a0fb47108481158d089e178811d148a270c32487230bf6089c52c81471351089e367811d0bf60164498411d953e0c1c3b1875d0ece24dc476897f1386174c20c8a95156628bc55680030cd21c74143868b0c5a110c19a8e290e7a050c44a8897111e1aec3de8bf90f1a2c7c45d85ff0dc206b423584bd106620d43e787a10f2e089c1ba811d06510c1e2a3875d0ece1d8c5598a2f0006062414c814714b229ec2b789390ca62d3419689e113460d143398b8a846f29e450f89b30d16387210bc2170ace350210bc345059a183a01bc32d1905000e5568aa7000622543de803713c208dc3888307148a22344e18d7d152a194c10b430780062ab418389c30c9208dc44b8bf902360db46508f9086db1d7c11b4307860e08dc00188950f7a) (ReplayFast.packedGroup 6 0x4ee4d18a5905362a246298ab30eb6051c17389228023140409d8ac713fa1c8c55a8a5915120a6c32a8f431346314c05d82d10eca0ab453d80111c1a06a441d8613112a19dc436413b8e462ad452c850115120a6c32a8303158e2d844d180bb09ae37fc41d8765112a000c38e813a81a701bc64880431626034c391806f05360c7c38a82ba826f24bc4728abc81a71d5404bc71700de2c4c19d872900863262037c06f0ea2025c0898b130c821d3c154868b14fa2ce4537406f812e044c0378b1306761c8c54a8641036e1a2c0694097822601bc38b8a95012e1fd4595833b028e085c2728bd7026d085e089806f152a2c4c10b8ea51559085e2668b6f06aa005a089c06f0e4608ec10b8717002e34943578a6b028e14f438d811306ab3e7c7384217847601bc589833b0e46085c53d81b71c1e14f452c421796260cec3a88355042e1ca21aac75116261d3c154ca83167229d211dc7f5162608ec38582cb0c822b9c33b8cd0847701bc589833b0c9a195400b82a90e521d4468b821798ce1c54642412b862a31ea037c12b0ece01bc36b412b82561b3c03780c082573bdc356833b1626200463386f114e21c6c54b40c18e721bc45c083e080df01bc09580c1189904de38584e70596317a060c0c1074204dc2fd87f505360c7c3788eb2826f01bc18f87010cb60e2a095cb13067613347028e0f028e1d8c53640c196262e2c39180c1099a051c3788b0281832c4c5c587f501820cec15180a90ace1ce43788ac7183e293a060c06f16262e2c1d0829b05960b7c060812b135e2ffc4db854511e904ae5898b8b00de030417082cd05961c8c32d812b0ec62d843c88eda8257261c4c789971f8a1bcc68a40c18e4613343b181471f4501be5898b8b0f8e0ddc5aa8137158211cc264823b07421ce41b487f506760a6c10b801f013a1e743cc8b9f0fae1fac3d687c506da04ac561806f05420b2c16f82e101822f7470286f307720d545ba8bff160226c21dcc3b91d6230fc65189910a923f121dcc6af18f6051c537406f833a01bc0df412b94a62e240e4406f971604dc1bb86ad12d232e46c6880900de1b0457a812b0aaa2dfa1b6cb1315822e2c23987c706ee2d5409b823b06d20cec3fa84c9042e02a42b387391fed085e15182a705be0b84010819d03921e74561821686d32c4c021897706a225fc7e187511672258a1a8c06d00d601a4028804d009e1bc44a04307808625dc036806b00d20144026804f0ea62504178c6f112fd05d6111817480bf01cc02f8cca812f1c5c04b8e2085230f9c72584e8812f1c5c00b80971f3e051a04bc717012e005c131c71b1ec5025e38b900705220aa413180171f8a17c404b8717002e1d9418389e105e20d2e7a18ac6860f0c0c68f42f1802e0a6c7cf8c4885531c5c56982a9002d0ab638b81470ed10aa632a8ad2852f138c26f85ba8523160c38b85870082108a131c7170845094625985a30bc105ee29482290f9613a448d804700f2019c207817a844f0efc1f142258b4e0a5a10bc7d7037d079e3ce87990fd61dec1df8dbf0ce21adc11241b79f621ca455940c9819213a209dc227142d0216042876f0ba6021401c8419002e051c36b8e8b036e0f8409d86f10dda26e454582870c7a1a2c3e981ac82773a2c359813b0d7e1ae422689b914e22a2c31e868b035a361c44b8bf9182a119c25e88331baa20ac0f341b787c200e47458017010a1b5c0a385d308321bb40db844d137229c44b58925151618f42da85b30d1606b444b8bf9176e305436087a1106612f41ef8eea836f1bc400b40858ece02120d6c6f10d16113439240858072005c0428625028e1d7c7458e911f46071c37683e11816051c378868b137229c446c896b124a1c9444a888f0f7a1f0c2ac86951baa18041eb81a9035a06dc5bc82130885079e1eb8458838f3544748408586162f5438080168073008c00b8c8305fe1e0a011c0230ca6005c7cc81c717fe021401c81470dda184c38e81a908863a2c5d288b30de21132042c023038e3e6400b814703ce1bb45ff83e104a2085c50d8085149d09465138085152d085e36b8085110e26620f3c9df139226944ed89cd13a22f8c4ec89d718322d2c00d41c78ca6008c71081a39d122d32011c7130045062637889b8822b20ec01bc6f11fe5008e3af8023088600dc3ae80170de2071c7454037806e005a011c65304a2388200bc1a300061c3c08a80230ca6068c00181890c2606a400b81e713862acc55a821713c2098c4d182e511660472131c00303ce2acc329861303520cb40a38f290261085e0118115042e0cb449c4217802e008c08a81a30006079c52c8a891346145c32981890c220fa41f8861303a2019c0e58fdf15662ad41e684d51076225439483311d1a1dba0c4c1150346062400141e78ca6024434d8b408347008c08a865303ce27840d1854107e6233c7cb8c2f0d46111c61084c11f51068e00b8023022a079c4f08765145e1d6c3298a89156a051c710832d05f22d344d18c510a0206142d881a31789079e7d5875b156604540118017068a079c55a8b8b112a101c34c89a283cf1d6c55981e7042e27f20f3c8cf07e615043298e6b088e1b9c14c411593862a5408a89e103722a7c3168263052228bc16f81e70eb62acc154871d08862b9c4598ac70ff2159c5658acd16c50aa65598a9518fe))) (q (q (ReplayFast.packedGroup 6 0x25dc00b893f011a01b4035806900a20134027816112c6023c58880d90a562c1431286550cb625ec7eb89531e7a25cc39c868b1f861e545a58c58811f05844b18307129e010c4bb8017127e255c0a3895f0ad205ac4a98513011e22044b3884f109a05cc41d8b1312f638347078b8b01520cc47f1894282d7010c4bb8017160a24fa0b0c04312ee01a4035804f00da013402882ab1281023e1ee806900d6013c036804d00a225043158017011e15a4289801d1845053e609884e8297246c14840d185ea195c68f408b81aa22440e685f6802f005c4bb806900d6013c036804d00a21bac4a040898a8a33645f3816b029d01c637b895a802f005c4bd835101a1016e044808b12ae15a428b82c0802f005c4ad806900d6013c036804d00a21bdc4a0401780d201ac027806d009a01444a082ab00d201ac027806d009a01444a082f112c6016c4a181b712e601a4035804f00da013402889410c661c8c0f7808d011e1ce47e1856b00e2005c440885117f2052c36f407192c61ce47e1856b00e21f840b081b712e601a4035804f00da013402889410c66023c6288f3d0d16052c5e3416180b6250c034806b009e01b40268051128206dc4b98633011a022416582f903fa07744a3414b836e025638a811a802f254c025801680e306dc4b9806900d6013c036804d00a22504319808d011e21cc36f811b0d721c544bf405b836e25cc034806b009e01b40268051128218cc046808f00b621cc44a86df0d7225fc7e1875112c615ac5c58753129d016e0f780710096254c0db897300d201ac027806d009a01444a086330fc2208c0fb89470296095402d8957028e058466b897117ce2adc25380dd02d615ca02dc1b712e601a4035804f00da013402889410c6601c4411895300b6256c04a84090a16258a04ac7510129016e034806b009e01b40268051128206dc4b986330fc207dc4a3825500e2052c0f7804b00b50956034806b009e01b40268051128206dc4b9863300e2052c411859d12a60a6c045893b04aa255c137852112c60aae3a882f084df364440b870884ab02ec28d8b708297208c2ce80890116140438485390a5624ec4ab82e51e9101c6391814b0a6a15042a5854700e2256c4ab814712763e8c612884e829706dc4b9814b12ce194c034806b009e01b40268051128218cc12a81a904de21cc43d87e10f1607dc4a388a905960bfc4a78289868a3aa2137c973011a023c3ed86e084ab06dc4b9814b12ce194c034806b009e01b40268051128218cc046808f04aa1f7c3f080d310e6252c36f871d0235095667e82cb0e15052e034806b009e01b40268051128218cc046808f03721a2c0a58b1e83ef01a4035804f00da01340288941011a02241678f7a802b216c1458d9d163606840f581711d5a09bc197871f028a00520dbc74f06a225fa038c9630e46022c047850100e215042f487171f45042e17c810b169905864ad85050811052e5958f8882631d744b140d18e8e25fa065c74700710256379897e80e314044b1897f196222042d586af12b5005e4b185130a42142c4ab893b1f76256a008ce130bc5000e00880030a8e025400b8767145e22345598071068a29640a38a7b1c1e2254203835b1345025600b80030cbe07da038c017000600442a38b2113c1000e0088017012a1d8c001807113c2032c6d74071812a00443b180030ece01c400b865504aa2acc06889a31dda051c098816119a103460088767145e0954559834500e20344522409580221d8c5568a95148a2a7c3158071028e2964008875d135101c60088767145e1d74559807100062ab429e801705122be44f080951586052c54a4095802e004429e82890e160c0c4fe8af913c21d9c517875d156601c40db88950fee02540d486130022005c29e82890e160c0c03883828513004403880170caa097a0dbc1b70bf6004412fc059158d07de008853d002e3cac38541b7952a01c40b0800280e31d8c008cac7153e07dc001871b03ee2ab4544801700e2097c32f8a450976195454a80d915661a2c31280030cd200440f788ed126e25fc53d8fb1025a05342848dd501e6223c35e86bb07b60f4442688710f861e5411d83a10e6206da11dc23d0b260a243f7882b0f42116408f85a70ab501c60fb8aad00222a2400b81ef14b2051c1738071153e11d454a8627047622343af8a450c8e28bc28984bb18462e1c1428d26847707dc5568a9f0022005c038893108ea2a543138319028e296458289a880e3268c54482ab00e208ea155c011002e13c4385423b83ee2ab454480170caa197c54a8a45028e165c53d884f112a248c0968fa683ef004454480170eb61d9411d8a5903ee37fc66a89e085530c6406a8db3162e150c2748e811f7108ee00b8f9f1c4107de00b865b069506de7ec89a28277195468f40119f2a07dc248813b0ebe012400b813b062a296455981b70caa00444f08217876a3c020dbcab3148a2a2454a876512922ab209dca590a022a2400b813b13c206dc187884f109a20ec58984910a9a085c5598ab50e520cc40a38b29069e29ea10bc01702e6191c0388f92827712445178a4514b22a2400b854d0276213c2cb81730f3d06de52285011c4212444d189e114b22a2400b8a9f028e0b9c575875b0cb6085c19881b7112a20ec61182ab1ca22a5210bc01713c20c3c4498b291529) (ReplayFast.packedGroup 6 0xfbc02a842280630bac01f82870c62077401881fc821701dc4e8811d07de264c4d9803f1f92000c3a78a7514e218c43a88a6d0e8e29e408589ed03ba30240d5c7190885042e08581a9006238ca08ecfc900061d3c53a83a10e8e01dc4e88419012626cc1438a790ea23e8c536864903ae119a087c6f913d9024e0e281cf064207b4024810f100501de7e480030e8e29e43a78a750ea2024c4c9811d14b614e423a89b300ee057c0868897146a2fe438a827480ef09a47e480030e9e29d40498993023a296c29c847513660a1c03b89ed059a1d1c53c83450ea229b44668a491f462e2c5a38f510946225444b8899113606a40d581b5015202f405a837906f620ec5fc88530f160aac14b83ab0bc205dc24c844b0cee1c1430942699f92000c3a78a750126264c08e8a5b0a7211d44d9828700ee27b4166874714f21d44536826909460dc46154269868a17747ce815e823b01dc0fa409380ee27b47d68fc900061d44536874714f201dc4f68dfd14920b341a2874f14ea14ac08e885302be22543fb8b8f012602a40d484e71abe159c3988a3482bf1d4438a84fc823b0b341a288990ff61ca45c28b8e80ef3f24001875114da1d1c53c83a100ee296c04b8993023a37f4524411d87423f240018751012e264c3a78a7514da1d1c53c852b1f8a26cc0238f190b1e20440af8a34812f0cb429c8fc50096022406e407784d2292403b83f3146a0f347e480030e9e29d43a88a6d0e8e29e4538863115fa20845898097023a13f203bc26914923f24001874f0dfa29c42358993012a01dc51a8c1b089901de7e480030e9e29d43188fc900061d3c53a875114da12ec3a38a79068a310c33b861100ee19544d9446b94e23f24001874f14ea1d1c53c877d1366118c233c71514e509a67e480030e8e29e43a78a750ea229b446685750a062e2c44a8897113220ec5fc88531bfa1d846f78993065a28d47208bcb0b520b4453886311c121e543498368842b05ac07040238ec6392401141ed839e19541878215043209a43f6885b03d911960c28bec87e305cc3ad802306c635021e4c1730eb60fc40114109865a042213aca7314da29d408d86490cf620e20efc2550fba077a0cdc3c904ea19d20c8c1911c721daa083c18505d606040cd810688c3088410e834a889b194c6004165877e11a445f8164885f1ccc6c9442d8e2a2fe47a940778a4201da212c2f903a23552129c43904a5108e0778d94882b307c5b180a91b56364a206c3af0e861d1425543ef8a8a0c4401540f786221e441f7843d01ed102643a8838880f15046da43fd8b9a227a1f8c0d90eb61d742c7810d008d0fa619f89f6851f060c0be834a841b03541068737051d0f9e25d84a08407171c101430d80ca3ed20e1c1c31acd0a3e186828e85b70b6c53243df87be26aa086c10d0b1d0f961f2863d12010f964de862d15310ed63be8315119e01241da8f3e87bf28643248a2887b326944e5864913b5082e1f9848708fe082c68943d781aa0bdc29685ba87ab19441e9c2f51a3d0f067d48cec875f0e541d743b98c9e344a1dbc17d05a1059623483e4810316040b28461093602042fc83b717e505962c081648717099c392438381da17b442a436d8d7a3c2a09aca8514ce192c2d0871714ed016e3e48b131f462e6439287290ab2155c3498691026a0f04249805300b50d0e048803884770d0c7ac402d8512058200bc02d002e08ea09bc017026d079e00b802d03cd0da600b802d0e5d0d56016801712150d4601680170b110d2e00b802d1c7d0c7e00b802d07a90c1e00b802d1a190bc601680171e2d0b9e016877e85cb00b465642d1805a005c46d42cf802e00b434b42c1802e00b42914213805a005c10940b3802e00b405942ad805a005c6554027805a005c01340e1805a038213ec02d04f9061e0168186855700b400b83d2852f00b46a34005805a0012148c02d0ef50a260168ac884df00b400b8aba84ab00b400b87a483ef005c01687a0839b005c3c041b7802e1e72029c01700a5065e00b879882d7005c3cb4161802e2e7a098c02d002e2e0a082ca21032e2872047c8f9152e18c451e4071980a14ec2f9403383a20a5c30b403182be1f92016c925005a010c497402d80e200b4490803100661c5c3a387510e9e2464499891d1256189c096889510c6023604a8622805f129c37f8414805b00c4016802f11f6023447f86f1126e1c5c3a387510e9e1d4c48c8933123a24ac484856b0c660b7c76e8b8a811b0234499874700e1023604680710e2e1d4448c856b1239023601788fb0dee245437886f9126e240c3a8874f0ea6023417c891d1256242447b8c5108722432046c02f0ea61d4437b89151dae012c0b486f9120500be01780718de224da017c6f7122a19547a188f702e624cc016802f0e2e1d443a787531232247449589090ad6061479088ff17160b8444a889910761674429820101fa0414398891101521404691890c80db2a745818cb480d732744e9406994ea1d6c53b405b90621162028c68b14f9013e37a8002809b15f464f401780d201ac027806d009a01444a08071008625dc00b893f011a0b2c1878319128624ec047897b01b2051c4af805b0261023e00b893f008625dc046830f12860c6449d82cb060e253c1a28289101a202c3fb8b1305462e24054895717ee307a046c3070086)) (q (ReplayFast.packedGroup 6 0x2aac31883a10ea2171411a8237812e2c5211acaa502361d445438aab0e2e00944748a931c0e1b64439887110f21ef443488531ec22b646bb8601079a08e45b18567046a167c2dc85e504ae0a3a11ac54519ae2c52116c87f07421d4404b8b22837b06f44e0875113421d4c5168edf05d61d445438a430a422aac32485c50e2e2a741cd86f70ace3e8c534841516c61efc1e68ec2837f1d4c51641bd8caa21fc7a189a1037a295c3a887171f461d4c54380251e42277c1008afb109a1d3c44241bd90fe19545888303164506de0db89a50e7a27220dbc0d310e207f473f418f955e2a8c5548a9b0d62172a0a9c0671cde054c157406b80d604163a9824080d70a542d8871500d5023621e84ec80d70a542d8874f00d60b6c541406b852a0094046855300d608dc0828633042d04160358237020a0a54116867b0b621d3c08d8bb7067221c2046c22d00d608dc082867b1732225c5fc801b042d01ae10b86f7052a16c438a818f052a009452e85a30b4e16c43a78a65119202346578217020a046c116867b18b2225444b87f717f221ac6198c7d1466113c7838991037a01ac0e781b6837b061417085d511a60b420dbc655061e0c8467481ed087618520c7c2950b621d3c532808d195e19540d4818d045a19ec14a85b1011a32bc32a81a9031a08b43a7811b004a29742d185a70e463ebc5328217020a1c9446481ef112e226c5fc886b0f1631f4337819d1866113c11c8a33037e3c1c3e887d7132207dc0db818504fe09841a483a6831b0464309408d842e07bc14a80250b621d3c0828723031e0634035868b0c4e2b0c1a28895112e050c3de886317f22efc58f8e2503661bdc52e85a704aa207c0de86f9042e077c04641bd877a102c30e8508831f085c14a80250b621d3c082818f035206ac0de85a11a322a0a0deca5d029a29920d5c3350355063e10b86f70536085c2fd81ef052a00942d8874f020a1c8c52e8a650b4e168c0c7868b0c4e053444b8bf910d60db412a87d504ca3f0442d8d6702a208d40de819d0e2a324a11ac723046a1c641b542658df2085a120cb0b0005085e53f821714c108de4da8217136108b65408a63042f16ac2d080030e2e0092085c03f04f6042c08341fd9d5e20e44d641f58826117a0c7ca6914be2994722812d1025042e3db825481c31ac463e866f19ca1b6c1a8815c80ef00940218a76804b01dc012824080630bac5e980291b4a358c1a3816b04ca0382012c0770e2a0092014cf270e4d00967e78a75006229bc34580770ea2063c5368029136629cc08d81f513a2042c50f8287176e3114439887106621ef42ce8b1316f637e4365831105f206a4079899313da0acc52d80a9004907d67e7811b14ea00c453780770e46063c0148753046d063e01880290f823f420aac68b078e3a9202ac68b1c3500a610b8a7100aa00a40aa8fa280ab29c402a8a6d02ab1d440e2405594e2071402a89930b1a196c53a803114de29c43128319045a00a42b3874714f21a2c0aa86f71072296c439885d16c5055602a89930b1a196c04a405582aa07f402a89d1061e08b429080f91d720124538818f006229bc187822d14e218ac75c80290ace03647fe8b63183e364c53c8a75079a035c25d868b0de22efc135800310c216e4413839c82ab01544e88eb901f200a42b381f514b6043e5b1842f183d01763a381c480ab29c40c781fd0ba600a42b380d90a562d8c53c83cd14e2015453a87650e9e000c374877680ab00c4537868b0de22efc0018acb0ea6225c5618a1e805305544e88029149201543ad865b0eca1d3c3b18a79143e000c53683451716226444d88530f1616344c9818518f20df418186e9162214042d885e280ab00a4524805d14f203643a3805480bb29c453a803114de1a2c0aa89d10052292437880030ea6287c02e889717f209d451a8e67021d09d653a86f100061d445368c3308cd08b637e8a351836370a107c52b16c6246c2cd4155805229240188a6f061e3ae451a822d01b23ff41f58b1114f229d45368a710de2000c3a98a1f04ea1cc44c98139045203541cf820f0906166c0aa82b484eb1a2c6b2402994e200a453a81d78e9e0712014c21714f2075c5368029132600c4537868b14e2375c7838a34842f1d1c03b402994e20714120802913a2085c51a8b210a6a08b2134c6f30005085e7e8803114de085c39184cd1fa600c4537853117b2296a10bc02913a2085c0188a6f19aa29d42c28a70842f140428d8b21146900a6014851703fb29b40ebc75100ed0716378800280d302ec41f4029817600c453786fd005228d426e8afb109a075c50f81c514f201a4398875d14d9075e0188a6f017600a451a84dd0ebe071453c402983ae29e43af81d714f202ec14d80f9006229bc50f82e1172a210457d87fd0f16213401481fd0e8e1d742d88bc883fb287c17086fd00d223343ae8ff9160a29b41808303030a27b41be83a90bd208ec14b41d78176135c0e2c83b112a07143b28b8b143d07160188a6f1cae29d208ec30b18a219547a18049042d00c60188a1f02171d4c03bcfc9000501566528002806301dc4e8803105f227b437c8a70806300c451a865317aa08b2018c07713a23c847e480030e9e29d453886310ea229b403b89d1023a0fbc4c98521030a26cc01f82eb0736159c08587030e0a342c01889ed031e) (q (ReplayFast.packedGroup 6 0x1c54231899a80eb02bc1d0809b00021c5c01284cd1e420be402b81ab18a202640d48e0f00ea367444a844306de1f840e08715022a092a07ac0010e3203d208ec3a10136000438b8025099a2cdc38e890f0c420456119898c81eb02bc1d0809b00021c5c2ba84cd08863b542c88895112e226441d8bf910a6058c07a83030caa2c141848aff186622cc25b81a9031903d61d080af0aea000438b8ed511361e2c44a883b099a110c2c88eb505d2331c38a898508c612da04dc74f000302bc2ba84cd0006388400086f10eca026c07a81470e02289453889d7137216944b286431332025c54540f5813602bc2ba800300021d9432d86f1099a051c3808a2514e2275c7a185a51fcd026e05785750006388400087650de21c8c26682f9028e1c045128a710b4a026c32d8cd5160a3d0c280899917a606141a7841d17d9026e05780030de213347108001028e29c42d285750eca289438082f91372026c326809718a233a47a38999147636545e9818505d600fc06f814e813702bc00186f1099a3884000814714e216942ba8765144a1c0417c87231516026c5a68b6117aa14044cc834f17a5026e17c84cd0c4a196451d80dd0a260f7404d8056806f2254447889910761f0c42984d70ab22f4c562809d017d000600187011c4202bc00184cd0aea00dc17c8147004a16940008b0519f604740494001828e0be439180850002012c5a686650ede0ecc0ad805703a2182c306824300b70be421181710e3a07d411885cd1b3a13dc117819a806f016c44c8853112a20ec3de80f51c4202bc00184cd0aea051c01281630b4a2f3401b8003060a2d8431286f11372275c65b8a8b0d162f0a02dc0f51c4202bc00187230aea1ca402d876f05fa10ca02dc0af000615d439184cd0e52016c01c838b0e3a10ca02dc4cd028e0094057800300b6045451f40f59c4202bc001857506062c1407a8133191e04560578003099a051c01285a50aea0f845e68115109d04ce39184cd0006059c29c8147035a11d460540f58006133444c885301ea059c0a38c8f038e2f3207ac89910a6225441d8003099a051c012816301ea16941008bcd139504a604e81330251068e2668146832727145c589e4815f02bc0d1872303261dba0d1c1a313a6099411c84cd0e2e00944b682450ea60fec510899515a218847a885011e4a27ba122c1a313a602bc54189b514fe1c54540846304d9068e77782650472194c0578723048a064c0d14245899a08e413282f918a201ac3298b4d0a0202bc76b89950bf62a0c20c88d10e2e1d4c012896d144206ac7078895112e223c44d883b0f861e2c26a8f6b0aae15641df84690152027409983e30562394440c881d035226d43e28053050e0bac3498cbd048a0eac0ac8323025109960578a83047229f413286250cbe26d47488753144206ac143894d0e2a24b2132ca7d14fe3a4476c823904ca2d3437b8b7684cb02bc541868b0472274c7728265112a2b0c13642658a6a274c3de8c5b1e4a26d2057c4cd028e08e413285350cb21d3c3918765015e1ba44da8bd505f2274c1828ad1132a39ac51084cd004a25b4088889510761fdc26d812f079a06a40dc8db114fa1b9c30c40af8e9e02bc001426599e23eda120c147004908e60c984cd144209044e982391f422b440a384cd1c5a009211cc24104722a0c3a784cd0e46000c67885390dea27bc37480dc848313340a38a7f004a090478881c4847328844e9823914fa2b0c44a87bd04c908e611c8ecf012e3bba132ca3714fa303c53f42418ade28dc26682650d9e3bdc544856f146e133404989b51d9e2b9444a87191b3d08e677b8a89099a26547d08241136a08e453f426594fa2afc34141939dee064a130cef70005090638b8a6d099a25b451b8be514fa1b3c0218a850ea62884049862113a508e67ad8ee50e2e13347d0896d146e2f9453e824104723b62120c9950e2e29b426689d30c4209b211cc1ef132a1c5c4b682f90132015c18d8075035228846cf8b5f1c65016e2b78b330d9e34142668fa10aa21c8c2d286f1133228ec4dc84bb179a00fc427884d1046016c213423793a6276c4c289cb139a27542b4882d184508d63ae801c845b1154227821d005906fe2a08dc2837b14ac43e82f9115a108c1f68b06803b0074376412b8ece1d9409583428203152c600401d953a2c540df81bd003a1d445438717004a0cb43a989a1145a3b7c3a7887f17aa14d41658e6b05f2277c2c78fa314ae145c4b282010176167c42087a7091204020dfc715153a00740df85351b4d06fe54e81bd0e1606fc1818b14837f06f43a9874f02362a746678b4d162906f654e8b150ea62a740de8da6834306840f541bd8e2a1c1400e8659145a2a743298a931556197c4e086250ea22a1c5528e07037a006c439887b0f7a1e2c30081a910b60ac41988cc7186e26820dec11b199d00763a7801c830300fc0c0401d8ea61c5c3a8801d037a28b45558a43152618ec54389a10a4217140128095167e1b64438887910d2214c1f387151ec100760df8aab14861d44543871711d22a7411a8fa314ae144c00e822d152635ac5c3828515f61a344268368803b2a745218751150e2aac38b823514ae1bdc5348fa30b8a08dc52185130c622a4c6b58d3d170e0a1441e868d17f2382c00e423787421d4411b4235953a369c54e87151486) (ReplayFast.packedGroup 6 0xdc1aa8a3a80a7001405780010e2e009446a848d0972110c2ba84cd0d96223c3e18559024a049c69d88950f7a145c303805302c20a5c4158dd5077e116435b82ac80a7000438b80af099a1b2c44a87bd0c0e20ec04d8031053615d419e80530f5202fc26d83bf0c0208f40d88c450522046c417866908b1014e3038dd50c020efc0d88288806f356c2e0400580021d4c22180af013600c414d80010e2e00942ba808f179a178412884b900da225444b888f107621ac3e18b1909aa155c2ac8d3b077e049c09280f50d1600dc08d866908b220c40028052806f15d444787c30aae225441d84d5077e34ec58c803702c220ac1568458806f15d444787c30ab2049c2ab8895107613541df8b19067a00144188459026237a2002c5fb0aea223c3e18557112a20ec26a83bf16321ec400280370362028a07ac3bf07c6206440e882b03ee014c22c86b704361a4c337406d8886002c0008717004a13343918bdd1dfe01b2047c84d1626023a03ac983124e26aa018c07501ea018c0058001015e15d408f89f311b200c45128b8b068a0b347a88dfd112e226c5a380bd13322fe43c585390e9e11d40b389b91d6e128c14381b502fa0de414b8715152e046c33d86dc823f000437c8753001603d40318001015e25644f285390e9e11d44fb89a708c6047638a89f481eb018c0058001015e01d404d87530b8203d437c89f712b227944a485391eae279c1ad89a681eb02bc54c8a2512923d5c6fe8a3b13723d144cc4075801623ba031c00b0c0900c63a98000804f28641ef85e7144d002e013800b000202bc0188e7300ea152c03182bc80eb01d400080270a02002c03580af0aea1d4c6598bed030a027674a899880eb002c04e800080c725240314031815e000438b8025001601ac01385010bf601d4018809d8ea606ac65940758002009c00584cd00c615343a781da80c71d3c0b340318aea383c5f68895111e226441d87c310a62c6426b84d50aae15641288471179a02741df815707c60b9440c87c5105607dc09484590d6e087c2e54027801601ac0008717004a02bc2ba809b0ea603d4707889910a600c45e6802700c603e428b8bd3164a2f42031c0750dee3c7451d402780c6002c73980270e4600043a9871906cd018e0578575001601ac04d80010ea61c8c38b802501ea383c44c8853006239cc345889717f222543de8739099a0be45a686250c0206a415880a909e61dcc7928a61143a26c4355871500c5009e0578575001601ac04d80010ea61c5c01280f51c1e226442980310d16223c3e18559112a20ec3de8719088634ec093802717762d3442d862517f9009e2ba868b023a009c45986010596353208ec68b03f62efc53040f58002002c3a9809b015e03d408a87191d6904561988717004a06ac42d81a9014503d6000875300d602bc2ba80f5109a00c45e6871908863ad419a82f91152286207acb130e32023e38a8ed280eb26441968a32806307245e98a28801700043a78001011e1d4c07a80750e2e00940578575099a002c792803105f22d3402b862503520454051ca2914460534512403180021c5c01280af006228a45118a25139226ac0dc814c8063000438b8025015e15d40518895112e226444d883b17f2214c3c581631fe600c41a28dfd18ee35ec4c140318aea26144d288b113aa145c0c28633050e1a2c02685e900621b6a051cc590e522e2c7b3860280170004047875301ea01d438b8025015e15d42668f470146002c08e8237054a2cf4088411d86061c2c0008717004a02bc2ba81ab1c1e225441d84d70152359c0e1820515d2367407783af072a104c64b400b8002023c3a980f500ea19945a6800a811f03d403a8001015e15d426685350e9e1d4c383808f16da002c02b81a9014604560d587150a9d028e5148a2312922862005c0010e2e0094266800b046e2722005c0af0aea1334152811500162104345878b0c0631da047c0010e0e1d3c3a980f50a6a01243818e930a0201d40578575099a1c8c0478391072a0e5c22e81e3112a226415f883b10a6235c15284d715fe02a405180a6811f1c1c00087530e9e14d428080f500ea1c5c01280af0aea133439182c30e2a099c1c5811b022a04f444a889711322bc448785950f7a2fe442981ab1c2e023c0d48525190e0f9c51c8a3b12fa22aa08ac0010e2e02bc2ba84cd054a20ec44a86ca81eb000429c875301da0c1426680f501ba00be55b802f19ad03d6000874f02ce0c145b0875301da01d4783871500021d3c3128717004a02bc2ba811b0716099c44a8897111e2f1c3de886317f221ac3e184ad09722d6c36d8e750c02375411e80f5176e26ec33780b3033a169c2ac81310246047c0f340f58e9e046c51289ab144e316c0f88ad71392188c2248b1b0802103203ac00100ea1d4c04b40758136000438b8025015e01d407a8c510ea60be4514898b13921c541008a27107622546f240f580021c5403a809b000202bc3a98a251de628a203ac09b00021c5c01280af0aea13341d08075059631447a380f51e42015c0d581a91c1e225444c87e110a6092c38a8115030a0bac2f48d59137903d605784cd00ea0b2c6288f470742026c0008717004a15d43918bff166e047432a86c9179e0c24310883b0466135408c8e3080eb026c00080af00ea03d428085171f8a26140e489991306))))) (q (q (q (ReplayFast.packedGroup 6 0x28ec65b8c0080db1d4453f818515320004527806d0bc617a4398806b0b5a28ec2958c0080db2a640008a4f109e213442887e110462c4c5fc8b8b13ae37dc3a88a7f02320a646d78a3b137212ec587406380ae1c8c3748e20804b005c0eb8a24802f289445e805714421c8c5148063145e1c5c012835f010a01b451180a3025a1a2c3138dd50372225c44789ab17f21f0c0478a19097614243ca83db07a230cc35e86bb002d023e7928efe80db015c51280850002286c5be8fc50212015c5128063145e28840428b7d0002286c14d8ee100da025c05040858002286c2958ee080db1c5c0128a29144a000450d83f3143218c438a8a270236179a031c7231fb6015e3a8800300721b5a011c53d1f8a1d4401140398ea2000c3788751000600e4545805704223c0a02bc039006e1d8c3a880030de61bd472285611cce016201cc751006e14f4796875100061bc462b80370ec61d44001853d153226e41438053088600e42b3871d17161b0c54b88970cf62fe470e86dd0c4a34146a684ad07e639ac22340398ea2000c01b8763153226e402984430e3a00e2029c11318c100e64dc8a990d862a5c33d8e1d1a82341201bc7510033000c005c001189900161a288950fee368c17087bd18b6226c3c5862b0bfe31c406183d1037606cc14487ef00320582000c0010ece13341208001001625c402b8751000600dc44a883b181600140008751000615bc7a68403191d00de2b7805300ae0e2c38e845c8017015c029800b000a00e417c803714ca297c51981a30d1618ec1ee8025183215bc44a87bd107633e45de84da80af015c62b800080af00043a8832900a600043a883e100021d4400186d7099a051c012856f000a015c589806317322f74221871d147a146c4cd40578016133417c800500a6024c02b81a900021d4400187df0de2092a031c00b15f62c4c081400b800a018c00580010ea2000c2668723028e00947a68c8f175615bc05d851b1dea20ec44a8b8b0ece1b5a031c0010ea20ca2005c0010ea2002c71040538ec6000201cc03700021d442708002801700043a88ac70016195432681a3004a001400084cd0e461d9c4b88bff00a6018c33e898b01761c7401c40638c9a15bc0028111112a20ec031899d147e02ec28d84d680c7044444d878b112e2fe444a87f7068a195432686250ade001400087510006018c38e867f1c76062425182871c3a0dfc1c08ecb0dbe0eac3488a3d133612c40bf87a280c700043a88003088631546a1898280a700043a880528017068c012856f000a00043a880030e461d9c00585310ec63f2c7e282cb00c626944e489db07b20a1c036871d08863b5475a837705dd01b64ed80010ea2000c36189d911be2d2c7654039943228a401c8a2680c700043b187670e461d447e582cb1dda15bc00280030de20f844cc80bb01c62e7438e8345144e286401cc67b0a362e5a005c0010ece3bb40d18751000600e4005856305c221da01cc0010ea232a4001400b804a15bc000875100061bcc7f78991068a3dfa002c4cd04821c8c00085470ea200140958763099a002c1f0856f00723b545cc871d0ac900e6000875100061c8c26680050a8e1d8c01c812b1e4a002c78387e7112a1fdc37a89e5130e0d142224053974a000a002c0010ea20014563401b8036273a01bc00100631d44134401b94be26c47ab8a1c80172c84042400580021d8c39184cd000200140a380250ade151c3a8800300161d9c5d586d717160d1444a87f71e4a3d142b0863512e9002e39184cd000200140a380250ade1d440018bab0ece1b5c5c588950fee002c0b3899d151e26f40dc812e8017084460540058a8e1d44590876301090006005809b1dce000438a800b07ee026c08d8005015e018c018800b00021c5c012867b1bca225c5fc84cf0df228ec4a48509151630d46824005801600043a98b7d0062000403185350ea62c84057809b001615d40298729112e226c5fc878b000a3b5c16c871512a2006c4cc81851d6d006e33d801b11f9001605785750002014c39488951076226c3c587e10062018c29a8753000a2c8404d800b00da135c054803718ee2a2c4f88e75136e0c4431982d303ba07e415840378aea1ca444a889717f21ef434583e5006e176c04782cb17fa0ac2047c5750e52225c5fc80370d16226c3c584cd0e460eac75b86d5086d01b62ba872911361e2c44b8bf90bb2175c01b89f11cea26dc16983aa806f1a2c1f28c15006d014e0d58000806f269c37c89b8800b001438c8000800b02bc031809b00620a6c00580010e2e00942ba8443000a144c28b8753006e1a2c349869100a6021c0368bdd08ba3b5c50c406d912a223c3de883b0f8601b42ab85591a76049c0e681970f5e206c05f822709b5014e8008986806f00c400080050a021d4c05785170886002c2ba84cd006e3d1c4c3898b16423e144c1403780021c5c0128443015e15d426686cb111e1f0c2ac8125024e34ec44c8853112e2fe444a883b0f7a235400285170a26018c018829b010e1894036808f01ea00dc0298d890bca1b84168825d030d03d62ba808f08d212e426d8bc70dc202fc12e87ad04a9023e2468495178d01b65ad88c0806f00c403180870c4a0c440008717015e1334365889710d6225441d829b001615d407a84db017e1ea43d787ab03ee073413c833d188a) (ReplayFast.packedGroup 6 0x14f4019802300ee3ef45a68c56806702043a883e1006600e44d240338016110c11a80810ea2000c02a80531749008e2a8875100aa008c62b8033158d020604080f700ed020602a80230ea23fbc29e8fbd0e1639f41fa85811a1635fc00589710b6e1c6c04040f7804601543a880030aa203dc50e8013046a00cc01289c8806725c429e82350e461d44005887d115a019426280330e4103de277856280ab008c3a880591fde17ac07b802300b2002c22182350ea2000c1bb83350de626c402a8a5e81ef008c29e82cb1e75008e29e82350e461d44001800b00ae008c36b818905a60bac01e897515e622e406a8ce3049e03dc276415b83920bac4de40238046002c22182350ea2000c36b83e1066a0ddc0c48055181501fe17c801280af08d43a8807e804714f411a84c300ae008c47740338a6221f445681d111860be45a6855f0b9206f4019822b034e17e40f485d082af046c3a8871700ee289c5148025135619ec4e48f2102ad04be097801c82b3000409e411f9f4200747d18001023e293a065c75b0195002e38c800a829f21340a74157944628645108a290c7614220a7c5e10bc612ec7ba4145836600b209ec747003900de01b823482671be401e4131943615a4510412f8e8e0422072ca5f1bd628e2066c0130005030624382c681471d9c74840838a563f5203fc0571755002e001800b00271bd401e400b8e3e1c64005400d965e0072005c00b0e260072005c00b01820bfc1c38b1d1676028c06688cf001a069403f8ac70a5603c405083f506a60cbc00981450292307a03fc2fd158d003606082ff00160334467800d16762c7409780a30e4607ac041807f0262151417e80e5082e0fb468583cb08f2247a098c0030e0214ac1fe80a0825f322c63d40cd81821d9406080a305fe003403b8003001613340e38e91175615ac5638b110c4a1c74133811b07160f846058e79178e1bc444a8897111e14246ea8871114212cc25c88d511b22a5c3de886b0f86057436d895d1bea1a146fc825b033a0d42060c00d0e461dbc060800d000601dc00582b70e3a05b4563852b1dee169400186f115162a5c03b856b0e461ba40018c171132214c0c486f1144a26640c285e30a4228ec80282f911e6275a060c723001a1dbc006800b019a030413040cd8c9a3cda060c00300ee16942b5800b0c9a074c3678ac70a562d3437880c1133228ec4eb83450a421192038c521030100564e98a7d136a2eb4510400d8ece000c02b800d174a002c29e82f9002a301406682ed01ae22b200ac065084900360068c0b0005003600585fb001a399c3b1825e801b1d8c005876700ae17ec29e800317561bcc5a68e450cca230c03888c706ae00341c7801482531d4c74541238e9e042200cc0190039047e50d89af14a6292c518839b131d002e389800a823b1d3c0e28a4e80171bf400587190211002e005801c823310043f98e6914c9044e2218a128213000c558402d88aa113c0164103858a39546ca410182d612fa07ac5291a45038637183af01da171c1a040db8822003a05dc0d50cb9029625886bb0db100ae29f82f70055028e38e80a48137180414e872681271c5c03b406388622a7a01ecc8113fa1d4c64089fd01ea27ec01e8063134e028c4f8403d9c42040401e8063008e1d4404989e70ca615041f9874f122d024e049874f00c6269c4f989fb0ea227bc38b89ed0ad600f44c3825313ed024e3868e2080c73efc04d860500c6159c2e98101007a036405d810e80c7174c080809313f6026c2e1852b0176279c07089c501b6018a070c5d30126026c2e180bb13f6040461a8ffd13e203844fb40bb820214ac4fd81bf0cbe3ae44e280630e2e02ec68783f30416083a06dc9e5012627ec01e8987032622643a788530e6227da049c10101b2181201ec03d138a024c04d89e4807b00f4382810101aa150c1f789ed13e2040c06d89f30cb2101c4fb82b113f615840d48751029a27ba081c10107de27c406a803d0c4a151432d89f7162e13a42b3820d079a37544fd4093807a1c1408080930caa196c0df89f113ee27cc01c89ef01c227ec3a38246812700f438281010206233c32689f300720d944fb89e713de12ec5ba89a7074222d44fd876f068a1c5c4f6856b1716225c44d8bf90f160fa4141827108b6024c348818302d5040e4d389f106ca27ec7ab8d8513ed00f60808545007a1c2a080c9e900020d944fd403da00e00f43a88428807b0c644d38311138a0c5c4f2836513f606544fb8f5713e20a1c4f68345059627bc3b7856b0e52225444b87e117f204042c7803d1abe06a44f9863303fd04064fb8095067d03d63a3856081c7196c2c640e193ce1b3c345863b0ac21c5c4f680bf812a142205dc71713da1d444f789f1000227a43a789f7025a223c3e1889710d62fe444a87bd0d1610644f288b513e612141b6814d177e028c4d38eb9138a06ec0d9811d015f1b1407040a38e2e27b43a889ef0e9e27dc096889717f21a2c4f280951881026e3a9856081271b4c1aa83a302b20eaa047c3a10e02025c6414039807208d2036c06d010b293c0008efa80db289404289990e8e1d4453f871714e22a742b5806c810b1d1c51283ef13ae1df44dc8a990ea229fc38b8a71153a15ac5c5889717f2021451d80951c150216329810080db1d4453f8a9d0002293c03685010a42)) (q (ReplayFast.packedGroup 6 0x8c005844305f200a475c8b05028e293c10b8077023215a45e9875b1096046c54c8679055900a617c8a8b144a030c00a80230016110c4dc8037003a000413383350052293c1438883200900de4dc80c3152e289400a875b02362a6401b8f328083010403b80950002017400e404180461c5c0208711000601fc802409581860054011800b0aa204cc04a80fb0a822d343128659038a1d1c00e8e070ad60454395889511361ef43c58c770c0217fc0d483cd10b60e4c48f40fb85f2030c00a8a511436263c52689af02321d6c08d8a530cf2310401bcc0d006d025609982f90aa23ae458280950231030e08180fb028e047c1b2801d018600047a0411f8016110c081814700ee03ec00a802302463d1c08f875b003a3e8c0008a1b131e0cd40c2874f17da04fe2d28002823f048c0058103028e03ec00a8023023e04bc7ee8747003a000422e8a1b131e294c51885cf1132214c01d412f828e01dc00a8003027e04ba08fc1230206051c07d80231e421c3c08f413f8ad23132097c015028e01dc00185a519f63132091c0fb0206051c17c870f0233008c0058443003a3e8c0008a1b066a1f8c44d878b02322c145ea86591a7d046601180010016110c50d87e31132214c00a898f030a18e403585e282070464081802305f21c54387900482331c5406641038e1e040a02cc015144a26e451d8a9900b22662081c0230e2a1dbc760810300de00c2081c715158d03ee38a80ce81ab03542a283110f22008c09c800b087a36cc1588ce309d903de0c183b681c708341cf40cf958e002c00180231692320a064c66f08c219b203ac01d002a15ac16c803d0046002c2218d2100ea32543f140c3803a0004011800b08863aac64440958e8e329a046c6fb00790206011876e802b1bf40118a21002a26d40468a8314fe1bc408486330102008c5a8408d80461d3c1304081803a1c54541800b08862a0408d878e802b008c00a826080df008c06c852b1fad00563a38717011a008c0408a7d00de005407c8a210016110c00e8001066a292c2958b11037e189432d8a7f167e2a0c37c8727007a22543de85ff163e0f340cc408d80460c0c4bc803c810301bc0f7801501f2008c510800b08861bf42fd81730caa00740008335149614ac5888fc515f20b2c01e8f7113a6034c3ff880b0dea2e9c08487170e9e2a0c0af8895111e14343fb878d05460c9407d82b90df20782037c0231d9d00560118b5100290146143849e802b008c028801514fd01460118995003a000452585450632038c7eb81c90552008c0008a4b1e0e28dc3be8a7d0d1629fc00584431442241c44a87bd177e0f441e6858d0c4a030c58f888f0f1a1c5c03b83190a8a23444e980cf0366084c45b836f1ee21bdc3c28a5d0192336407686fe802b008c4ca801d0002292c777830503a601bc00a804b01123b9200ac6250046265432c8d5b0392014400a406f83a61514011800b02720354579804b0516338c046405780463b3c38b80770046002c2218057042e26e45308a3b13ae2664285818500b22a643ad801d0ad6346a02cc6cf06b201b454540578e2e008c37b874f14ca1d1c403405597fe14ac0508d9301be009400986f9007a00c401180390016110c54189bd039228fc4ed80710f76034c09e40538062008c1658bff012e0374332879080731c5c03b80130096008c02980890e8e007401c89a513a6272c4c2856b0871014e38b8031004603743a3811e8073002c221801d066a00c4682806f10161c5400584430046046c0db867b12a100964e480250279009e018802707c200c40138a290392061451f815b137a012c01181690026341438b80390e8e0e9408f836f1b3a2c6c0ec80df00e21c5439f87bf023604644328622804f00c402980550e2e01dc3a3801d0e2a046c0134055838a004a029c01300a60714025802302d2260c4d680130e2e01dc3a3801d0ad61cc4216885080a7012c0118169002600c437e8037131a1bc408480390e8e007404a86fd0de2042438b8077050e382472c88708073002c2218335027900de143800b08861bf472988a506ee0cd409740138062012c011800b0886289453f89b9153228ec25d8287002600e402989d702d200dc4cc884f10e60bac72981850a4200ec452827b0b320dd41bb823f08de092409f80630b462502029c023137229fc512800b08860ccc16f8cc71d6e12744cc4039804600c454c8a7f1a0a002c221880d1016203c5fc851d023600dc4eb80d30e1e007201bc7e10b3a004c51d89b9004629fc5128031009605a417c899904960bac0c28521007e3eca009c02300622a644dc8a7f144a002c22186fd1dc6004c084806d0cca2a2c01b880b1626241c09e4037850e002c2218cb91ac6275c04389988063002c3ad801d006219340eb874f00063b147108001149e14ac011800b0886025c5a689d700673334069880a80631d6c00e80010096008c00584430062286c52589af028e293c5188a4d18ca1f8c44a859d0fee326c37c89cd007a05a417c8103131e037c03840318eb6007402580230dfa00c47dd81d7144a29fc4dc899914761484091818505d6002c2218d731a5a20342b3859d082900c65ed875b003a012c011800b08860094069880b0e9e000c1bb86f1190602246664023806e1d8c011803100ae14f43a88eb906420164722402380aa) (q (ReplayFast.packedGroup 6 0x1d1c04040178392276c7138068800b00145278031002e001400d8027001a0054005844313ae28940368333005e26640c282e1006a0c0c7338b111476189401940359d6e2cc4759402f8036009c0e98035005e1992018c0050036009c011800b00063b1401481d3012e0c1401a806f0cc900a600689d7004e008c0058443199a203440587f701a6007406c80470026163c7594017800a009c54c40058036009c00680150016110c00b8029038a1c5c03b8031145207244ed8e2711c2294c29580d91f8a007459f8a8f000a2002018c1c50052005c0068631006627340188a1a8067006c38b8077004e005429580d91f8a007459f80be8063005400b84bb0036106401481c5005e1c5c011800b0886263c3a3801d1f46034c426803a805f0c0c0768539005d00a60e280170832006c0068053004e009401c816700aa294a00bc0270dfa1bc408480370066076c0068029006a2ffc01889c9002e04f2014c0270dfa1bc40848037006600a40ed4031803614d438b8077004e008c01a80470b1e04f4013800d002a008c00584431d6a15ac400889b0f1631dc313868b1baa0f3427480a9119600c201bc6fd0de2042438b80770036009c00680150016110c1818b05139628c450c8a3f11820ccc29580d916223f1400e8625147215ac0698ac3028605343458dd510e2225c44781b3037621ac3e180af0e2a28f201ac01b0046074c044843516d500ce00d8027001a286451f8053007100a64d786330e8e009c0058715040d006e563801b02b2365a00dc00d1776009c00680230dfa006c0b38a650de6042438b87470ee9006e563801b00521634312877d0066399c01380150046002c221871700ee1d1c00e806b0ad6005c0698bf5109a21c444a80e50f7a1bdc5a1868b1baa28cc3ca80a507b612ec07b85e48053006c7338ac7002a00a4011800b08861c5c03b8747003a01ac2b580d3029d00ce013800d1532275c00d8e67002a008c10b8a61147612ec2858ac70016110c38b80770e8e352c00e401b804e00340058443006615140b38cb3158e1c5c03b8747003a006c4eb89b900da0b7c4828a8a8037005400e856b001a002c75a8443004e059c18287e311361e2c37b89cf1362006c14382df07562e740bb80a9089500ce659800d177600cc5638fe90066003401380571c9202740ed80150016110c199800d198e20343fb86f71d6500ce013800d002a002c22186fd14c2273c4c88a1d1362299437883330212331c02b880d1c921fdc64d8a5e806326946638984805300a401b89908053142c0204027804e1d3c01480031c421c04181806e8053008c3a78003004e1d6c00e800d0016110c01486f11c423b144eb81d3006500a63a780030cb200c438040278eb60074000811c801b009c188800d0eb63c1400e80290002293c37b8a471d3a00c2006c027001a00d420380d4806b009c011800b006a000400e874700061bd474c803c806b051c03b8027062200342a5870b0c4a3c1c6ad80c30236059c00a800b0886286c1038a4d006a26bc3a380030b4a2272006c029004e01640438d970002003202cc0290186002c312805900ba0074000820680bb0164332802903aa01740138023010a023c00140598c4a195400a80c3004e059c014814700ee01643a380cf004d016608d801d1c0e00042848a308053009c01181390a8a012c07182a8804f030c00a80230016110c014802703de0c3c02c807f0236018c7b18077010201ec26680d91622007459f862502ae15ac19a8d03112a225c447889911361ef44318bf910d61f0c429878b06c2205447c866d0cde2604229821d0446088404a8a3b147e28e40578bbe812b06142b585090076148454c8a8f0bc635e42d3841b03be188a03dc027018601fc0318f6300ee046c01480150046002c2218f47012a01ec2d185a7019615a47d2856d149e28c452888c514a618ac33c82f11cf60322065c023018600a403f8063004e3d8c00a8f47012a046c0658a4f14623db4528898f149a294c01d862b0cf21022065c02700fe018c014830f00b20564040409580ee289450c8a1b0262289c5118a290cf22e1a03dc02700520c3c02c807f00c602040618f63002a3d1c3a38077002a008c00e8e071f46000473c884d00f50206037812e80ff0164013875b0e9e3ff400c405980b22b1a031c027061e00a4024865519d207b202cc027061e00a4061801500461c5c03b874f19661d1c00e806b0ad604ec7038e79109a21c440a81850bc6143c01bc5211465009e013874f0052009c0188ac6804f00dc011876f0052008c0138013042e0162013c037003a005438b80770016000406180291a0a081c09982f900c628a40e48a3f137a056c0c2803f0a421bdc53280270a562c4440686650b3a371c2dd4063806e007400a856b00523414061811b00461bdc0318027101e20445fc885303fa19ec0bc4063996628cc4d8843913210106287898c806f00a43a380030de2004c38040298052010401b82f9119e051c0658118808300a4329830f1d722d640e781470e6a046201bc133005200dc036860507e2020201bc75b003a00047248a4e8053030c00a800b088601045128a8b133200a401e8ee305aa00dc4dc807f0eb600741338cc9124e018a03fca9702362a647c18f30806f0c3c5828eba8053030c0208a9713322a2c46c8a25002a) (ReplayFast.packedGroup 6 0x38c426a402180c2144c02d807f00d62e2c41f8b47112a02f405a883b1a560082073c73900f503961f68610803303e402d801905d60f5403140658a520fcc3e58e8712360d8c0bd80650195038e2808cd700790206040807a81bb088c04740d98aee3de2040c5fb01b21d2404040b98172040206cc05900aa19e401740d780b219ec02a40d586ea049419340cf8b7203c468e400f8a5e17445f0800e819b01cc13986e2819715442cd40538c62174c36787230d62179c0498052818b181c18f40c3898a132a05fc681197d017e17b805e8043008418340bb87121f62053c2f51f3502962b48c228147010c02e40a199b600ca04ec9df00a20b8c516401381ce004a000c0010269025e000818e812b00040c8409180020e0a047c001026d02360008514811300047c6408780023dca042c0010881020e0008f5c810300047af407f80020a3203dc001192101de000864480eb000415d406f800234da036c00108d901ae0008d7480d3000428f406780020c72031c001137d01860008a8480bb0004472405b800228aa02cc0011545015e00089f880ab0004554405380021da2028c001155d013e00087708097000452040418002299a01ec0010a0d00e60008a54806f00044ee40358002267a019c001153500c60008660805f000454840298002198a013c0010c51009600087150ed9008e00089bf133e0bac00fc001150a2abc50981c1133d0076000863e803738a462c8a088033000416b89f91f1628aa00bc0010e2e01dc09a8aaf1932155a00ac001189d004e06280a6801b0004245400b800223945098aa3024e048401640078452120c05d889105923404671400580022a14515899f13ba2abc17081c080071dac000c001001601da000c019004a0004545800314c2004c54c80050ece29fc00a856b1cc604b2000c02500062984002800d00021d9c53f80150a16004c54c84bb000e133420c85fb07de006c01189991a0a26e400e803f0ad637ac427884d10461f2473c8ce7080a155c33d81648017009438b8c3d0007004c002800d00020c2c00a84191622000c00f82630cc9000e01280131532001400680010ece29fc295875f003a1d4c001830b162218940038015083201dc2b58609152e005c0058229041e26640608cdf109a2c4c0968e111516006c30b81cb00b5005e002800d000214ac3af830b1622004c3b3801508320194030835d061a2c5c08783c11c8e1992005c005001a0c2c005848302a5002e002800d000214ac3af801d0ece009453f856b00262a640038015162e307c4cc80d719be019c42683f5162604b4545400780020014006830b0016167c00b802716221d4c00185a5000e01da013c0050ece041200dc6550769004e3b28004801b00143b2800d0e36003438b80030e0200340a3801508320014295801308a205bc1ff83170141004e0068717000600140a38b1105fe320a006c00d000300140008128801b001437e80130e02005c2e98077002a1064002800b088614ac00680030b4a006c17f875f0eca2c4400e856b004a275c54c80d30976213466f85e5133205dc0768b6b19b2045c253804b041208c407485cc804b00340e2401b807a0034027400180020066011801c802b00143a98015000a1d7c00c4015802a006c0068003004a1bc401380cd005200143af87650ece0244748800311b22a6454589b90062002c2218385000a1d7c00e868b06162c4431280f3005e21c456588971b8235a46b782cf0d7e09f2018c0050eca2a64013875f003a1d9c0488a8b0d1603341858b110c4a3a44001800b01e622840178acb112e04b403b80070e36167c4ae402f800a0c2c588862500520cdc02385410c0217fc0d483cd19da216c3e5847f075a10fc34e8b1a804f00a400287650a82008c002812b004d00a60028315037d009e5d5801d0006001400584430d5a320c378818905fe2a2c6a68154804b003472240238ebe001200dc0050ea6006a00fc52b000a0c2c1e2401b991e000a00bc0050ea6028a00ac00d04d1004e3a98108801b1d4c002c00d000a00f4473800501190036002803d0df2006c00b8027001a00540118147149e004c59b80770ad214e423a8085027e1e6a00dc02f000a00f437c8005007a002c22183710a56005c00d801308ea00a200dc00d13ae005c0098015000a00f4166800b08860ccc1b8852b099a005c37e80d9003a034c40586f51a5208ec084871700ee15ac4008f51112a223c00f80a90fee1e3404184e916aa0fe409383bb05ce2a2a00bc00d0036001401e8017004a00bc797800b08860dc438b80770a6a009c00a80230e8e007403a88ef1d6a15ac5ce8167021a128c05489b709d20f945d9402f800a3ba401e4025802e00940ac8a1a804b006c00b871700ee04f4002803d0016110c1b88027001a0054000856b14a6273425189ae8037005c39c8005007a3fe400e800118e6005400580170e723fe4006801d1d6a1c5c03b880111361e2c32f8005007a008c2c686f909b1005e0668005804e0034005844300360014000801d002e14d4792802500060f2435686f113ae289454589b91d8a0ccc16f8050804b056400240178036003437e802f0026014c00b86f1021200e40124017800a133400a801b004600bc06e8f47001a014c0a380770ad2009c0058017088500be0028001003a006c0b98303004e)))) (q (q (ReplayFast.packedGroup 6 0x6c00e838d059617d4294814a803701ec3ac8043006601ec049800100aa00dc02e804f00c215ac00b80d700b21c6462c80890d62044c44b888f067621ac156807518fa1b142d38221043a088c22784550161005e38a807a801709dc3ca400598b21c942b78a4a800301ec3aa8001003a01ec38a871900da024c06d8043012a0284035805b00fe017403080590042044c03182e1100215ac01a8895112e223c41d886b0f1a1b14079810100961bdc02080910046038c01c8d0700fa03dc26a829f01920f3c30f86c7011e088c0cf400180f61d54021800100f601b40058035009e1c5438c811301a62134405833b002a008402e809300c215ac396889510761fdc66e82a10546212401c80a901ea012c034875700b600140c2803b06e62fb45da801680171d54021801d002a1d5c02d804f0e2a1c6408980d310160cec019802100b2017404980610036244c2b58cef112a225c44780a9168e20ec3fb886b0d8a002c01c8ceb016a032430e86c704de007c03180450122012c07184d51c820f3c0b581af011d007e12a80b502ea24f414882ab069613441e1400b9ba233640058b6b0b8e2d3a00bc4b50429002e32783f30a5a246c2634001819a010c030804f00f6024c2b58037005e009400587150716225444b888f0fee21ac3c687c30002007c02d807f11e62d1c03181b300b20084049804f00660074362861b0e32008c3378ad7022600d4110845501e6368c047400180b2018402780930ad6017400080170ab21c640898ae70242049c0dd8144803f1d5c013400b80860184027807b012615ac01b802f004a027402d807f17162d1c44781bb03661f0c38a801f0002005c2ac87190015007e0278061012615ac5a381bb00b200840278061012615ac5c5889710d622543fb87bd11e6018c019801d0d8a008c38c8035003e044c6d1884906e60dd4062409d80860184027807b012615ac01780250e2a0e2c44a8897111e1ef45fc886b0f8600dc38a80210c0206cc2ff804f00b21a14266875700aa01640108093009e017401980530d621c64057866f0442044a009c0e70025025e07380ca812b039c04e401f81ce007a00bc0e7002d0016073800480eb039c04b407181ce0252028c0e700e90036073800c8007039c001404f81ce014201ec0e7009d00b6073836a804b0094021802f006e015403b8027005a007407382cb00a200e4049856f005e00cc3458dd50e4a021c44a87bd10762c7c62d829f00c60054706803d00b60b8401a80910a66011201ec501071a01c42fa808d081e1a3a016c05501ce014401c80930ade00cc34580371baa1c9444a87bd10762c7c62d82c100c6022400e802d00fe244a016c0e700a2024c01c8e0d0a020bec4b08759007a02342dc8cd6804b039c066804300a200bc01b803900c215d4012801d01b6016c03580ed05c22e2c0318093006a225441d80a4804b039c0218051007203340308575006e00bc02e80db00b601fc0128b8b00b2225c43580ed012602f45ce8b47016a0b040d981bb017e00b456b861b006503b6073804300b603340308051006e00e42ba8b8b112a37f401a87bd004a008401781090066375c62d86f31c42012c03180450081036e3ab807a819b1d5403d40bd869a15fc05e8b9c807b018401c803d197501ce06681a100e501c6076810300e2229c06d41038a6e2ada052c0a500960406022801481f7008470a805881f30bd40e7809900e60e6207bc5710d4d03ce0928d10818b031413740ef8842107c2ff40eb885613da061c47d0185039e02180e681d30124018821881cf1c3403b40e58cd2008402e866d045a19ba038c18b00e1026e029809a8173142404d40b180ba07dc04780b102c1026e3ac806081032cac589809a80e303ac29b831280bf18cc31780628043017c01080d700a21d2c03b405f80be01ea033c6f70081017e3aa80208047024466c402181ce042401080d7004500fe38c811280471c3402840218042039c3ab8108804300540738109010200843a4805100b21a1c34486770045004e11483ed0a5a08a458b84830196199c0a481cb0025008e00e809300c200bc3a480510ad6016c02e871902261f8c44a88990fee214c011865107aa0394613803701de238c2dc8cd909f200d40028501030a0b8442483731a3608542f4402380c201442b5805b02261f8c44a859d066a00cc0318023006e01ac5a381a907720ec4025803f006a001403388af00e100fe5b58ecd19b1008e031806100a215ac08987e311361e2c44a88230b3a0adc27783d700ca00d40118069009600fc1ba8637095e042a010c0e7021200843a480508043005433b808101ce042402c86890d0e008401b86cf005e03cc01b80590d0e1a2403080e70212024c01c856900b60204017805d0cee007438c81130fc6225444c883b10a603dc074805f006a02340c28bd309ae17a42d180b880bf0bdc674805e81ef00dc1e9802e81e7018402d86510c9e012c00e80e98072144c03184ef012615a415b871902261f8c44a8899113620ec2ce88530f16135411283cd1d0e017c01a810b0076123c5e9402180c2024c01c856900b60164017805d05362e2c44780150f86007438c811301e603a4328864f00c6008402540f3812615a42cf85b90ab2155c69d8257024a0d2a074c0610072016c6fe80351716225441d802f01c6) (ReplayFast.packedGroup 5 0x1574191867080070074021800d00f61c540108033005e018400180391bae012c38c8113000e009400a400780860034051807b0e2a0084019802f00c2036c00180391bae024c02c856b0e4a225c43586c51132214c44a883b00b61b3c01a805d030a036402682250022032441986c703ed000e00e80150086003406d805b00f61c5438c8113066a0adc2668021012600cc02c80610ad61c9444b886b0d8a226c3c5888f0f861e3444a859d0f7a00bc277800700c6000c3168c1d006a2bdc175818504f622941e680d504aa07cc3db881b020e140429084e902ba02a42ae809f01f9001e021800d01b6016c03d87150e32044c19a8021012601842b587251132214c44a859d0f7a00bc02c8033000e01b401a818500aa012c02480690c5600ec5f68df901de167c0d4808100e20544054802d01fe023c12680df03ca37ec27f807908260eba02ac06d0a520152003c0070141000e001801c80a3149c048805080d7149c048809700d601bc028400181f2000200cc01900010196032800081430964000401380260002003c007000100ae0158000813b054c000409981a20002045c08b0001025e2dd8000812b029c000407980f20002048c87d0001023e1498000811b2c1c000408999860002040cebf000101fe16e800080fb3a0c0004075961a0002039c2f3000101c6158800080df0744000406d85ea0002035c457000101763aa808c80ab000410183af0f0a3a0c06782c280a3149c456404f80020bcc04c831a808b00042938b0901e2139443e80c300e100de29d85bd161203c43e58dbb17e603aa012c0e10001008e1ea80008017000417b80930026031a001c00100e62bca000c01d002a010c027800b00fe016c001806d0126000401c8111112a1fdc01285bd0a662e2401a40018016010c02d800300da000403582e100c6008c01a4001808600cc0008055009e002c03f800300da024c01287190b7a044c66c80350e2a035c02c807500a202243588223112e02b405b886b01c90096000800b0079000e00580010005006e2de85271186373a005c04300161d6403b400b802a006c00e807b071a0b2c021800b0072332c0218061009e024c2b58037006a080441d8719112a01ba005c07b00860184027803300020154005804b00a6007e38a80588017010c027806100f6024c2b5800b0e3201bc44a87f7006e044c19d80f507e614a405487cb12360a9c04b81a9090e185a005c04300c2013c03d80930ad6000400d8055006e00bc013868b1baa02041e68871002a010c01b802f00020154049804f006605340dc806303521a2c01380250036007416584d3003e012c00580e8803f)) (q (ReplayFast.packedGroup 4 0x26021807700160054008806d001e0e5c0044011872a01f2005c003007a001600e800d000e010c00b805900f600cc002809b0095001603d8759000a01ec00a80730132024c027806507e614a468780c1011a0272002c015001a001c0018043004e00cc00b80590d62035c03d809300160074002807b00ea009407880890eb2010c003800d0006018c013802f0066005c02c86b101ae01ec04980610ad62f1c77584ad079a0212002c00d000e010c001807b004e00cc00b80590d62035c0498005001702e40254005800e000c0218027005e00cc00b80590d6201ec00e80430006003400380a300b2035c049871900ea02ec02a811301e200e4007856f00c20014059888f0b4e0ab2003c083000701ec3aa8015003a010c006807b0e2a0084049803300b2004406d8005112e21ac362889b0f162264429888f0f861e3401c800300c215ac02d87190046002c0898063006a017419a82eb04f622940c28225000e222a008c043001a01ec001809300c215ac06d805b0e2a008400980350022015c01f800d175e340a008c043001a036c02d8061030a000c00c807b012615ac019871500b2008438c80230226018c6818335112e223c44d886b0f1a1f0c3c586c51a5209ec45280d5000f0a040518043000e11541a5812102820cac05580dc800f) (q (ReplayFast.packedGroup 3 0x1fc3c2806a8017001c006804300f60024002805b00660264031805f050e002c38a80fb10e22c4c38c80128017010c001800d0e2a035a004c003001a001c0218005004e00cc017807701260024008800b00c61a2c02d87190226003c39e401180860034003802f0072021c4c4400b8006010c03b801100160024018808b0092025400d8014802738a40894009802a000c021800d000e0024031800b005201dc049802f0d16009c002805b004a14bc0238013007215bc3928dd5112e0f345fc8f87088d004e001800d000e010c0048063001601dc012802f0d16009c002805b00661c6401b81130ace3a14007c6b1003d) (ReplayFast.packedGroup 2 0xe807b0e320034003804300f6024c004800500b600cc089800300722f7444b8bf9002e016437b88f10082000403140038006003400380430226002c0258033002e035c02c86b100a60184033800d000e000c0218009005601ec019800b009618c4002805b008a01442b3858b00de3a14031874100da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464782 : (runProg 6 (evenMask 217) (s2464782,get4 s2464782 0) p2464782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  intro h58 h59 h115 h122 h125 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464782 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3589,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z979,Z4078,Z979,Z979⟩,Z1746,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u71 Z312 71),Z3860,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1174,Z4142,Z1174,Z1174⟩,(R u70 Z1947 70),Z2758⟩,⟨⟨Z550,Z3948,Z550,Z550⟩,Z1409,Z2223,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z752,Z4014,Z752,Z752⟩,Z1544,Z2356,Z3327⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3653,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1019,Z4094,Z1019,Z1019⟩,Z1818,Z2613⟩,⟨⟨(R u65 Z396 65),Z3882,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R (R Z1291 u25 25) u58 58),Z4158,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u71 Z1994 71),Z2791⟩,⟨⟨Z590,Z3965,Z590,Z590⟩,Z1431,Z2241,(R u125 Z3155 125)⟩,⟨⟨(R u65 Z821 65),Z4030,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1587,Z2383,Z3382⟩⟩,⟨⟨⟨Z162,Z3715,Z162,Z162⟩,⟨(R u6 Z1074 6),Z4110,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1848,Z2662⟩,⟨⟨Z443,Z3915,Z443,Z443⟩,(R (R Z1370 u89 89) u123 123),Z2049,Z2815⟩,⟨⟨Z656,Z3982,Z656,Z656⟩,Z1492,Z2263,(R u128 (R u125 Z3241 125) 128)⟩,⟨⟨Z870,Z4046,Z870,Z870⟩,(R u1 Z1653 1),Z2419,Z3437⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3782,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1124 7),(R Z4126 u115 115),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1901 u69 69),(R Z2694 u115 115)⟩,⟨⟨Z484,Z3931,Z484,Z484⟩,Z1387,Z2158,(R Z2885 u64 64)⟩,⟨⟨(R u7 Z704 7),Z3998,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1520,(R u125 Z2316 125),(R u128 Z3304 128)⟩,⟨⟨Z921,Z4062,Z921,Z921⟩,Z1715,(R Z2456 u64 64),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z987,Z4082,Z987,Z987⟩,Z1754,Z2579⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3864,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1184,Z4146,Z1184,Z1184⟩,Z1952,Z2762⟩,⟨⟨Z554,Z3953,Z554,Z554⟩,Z1413,Z2227,Z3098⟩,⟨⟨Z761,Z4018,Z761,Z761⟩,Z1565,Z2362,Z3337⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3660,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1031,Z4098,Z1031,Z1031⟩,Z1825,Z2649⟩,⟨⟨Z421,Z3901,Z421,Z421⟩,⟨(R Z1295 u58 58),Z4162,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z2004 71),Z2800⟩,⟨⟨(R Z601 u5 5),Z3969,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1452 u61 61),Z2251,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z845,Z4034,Z845,Z845⟩,(R Z1612 u64 64),Z2387,Z3412⟩⟩,⟨⟨⟨Z189,Z3756,Z189,Z189⟩,⟨(R u70 Z1089 70),Z4114,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1852,Z2666⟩,⟨⟨Z451,Z3919,Z451,Z451⟩,(R (R Z1374 u89 89) u123 123),Z2062,(R Z2853 u115 115)⟩,⟨⟨(R u70 Z668 70),Z3986,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1497,Z2268,(R u128 Z3292 128)⟩,⟨⟨Z878,Z4050,Z878,Z878⟩,(R u65 Z1679 65),Z2427,Z3458⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3803,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1142 71),Z4130,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1912 6),Z2700⟩,⟨⟨Z506,Z3935,Z506,Z506⟩,Z1391,(R (R Z2167 u105 105) u122 122),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R u71 Z720 71),Z4002,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1530,Z2330,(R u128 Z3311 128)⟩,⟨⟨Z935,Z4066,Z935,Z935⟩,Z1722,(R Z2461 u64 64),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z998,Z4086,Z998,Z998⟩,Z1777,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3874,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1200,Z4150,Z1200,Z1200⟩,(R u7 Z1968 7),Z2767⟩,⟨⟨Z574,Z3957,Z574,Z574⟩,Z1417,Z2232,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z786,Z4022,Z786,Z786⟩,Z1573,Z2372,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3670,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1053 u69 69),Z4102,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1831,Z2653⟩,⟨⟨Z427,Z3907,Z427,Z427⟩,⟨(R (R Z1319 u89 89) u122 122),Z4166,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2017,Z2807⟩,⟨⟨Z633,Z3974,Z633,Z633⟩,Z1481,Z2255,(R u128 (R u125 Z3186 125) 128)⟩,⟨⟨Z852,Z4038,Z852,Z852⟩,(R u128 Z1622 128),Z2394,Z3420⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3761,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1102 70),Z4118,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1863,Z2686⟩,⟨⟨Z459,Z3923,Z459,Z459⟩,Z1378,Z2132,Z2862⟩,⟨⟨(R u70 Z676 70),Z3990,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1508,Z2276,(R u128 Z3296 128)⟩,⟨⟨Z889,Z4054,Z889,Z889⟩,Z1696,Z2434,Z3488⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3827,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1150 71),(R Z4134 u115 115),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1923 6),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z519,Z3940,Z519,Z519⟩,Z1395,Z2203,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R u71 Z729 71),Z4006,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1535,Z2336,(R u128 Z3316 128)⟩,⟨⟨Z952,Z4070,Z952,Z952⟩,Z1731,(R u128 Z2473 128),Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3632,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1003,Z4090,Z1003,Z1003⟩,Z1799,(R Z2593 u122 122)⟩,⟨⟨Z368,Z3878,Z368,Z368⟩,⟨Z1214,(R Z4154 u115 115),Z1214,Z1214⟩,(R u7 Z1978 7),Z2780⟩,⟨⟨Z579,Z3961,Z579,Z579⟩,Z1421,Z2237,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z792,(R Z4026 u115 115),Z792,Z792⟩,Z1582,Z2378,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3708,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1063 6),Z4106,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1839,Z2658⟩,⟨⟨Z434,Z3911,Z434,Z434⟩,(R Z1343 u25 25),Z2025,Z2811⟩,⟨⟨(R u6 Z644 6),Z3978,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1487,Z2259,Z3211⟩,⟨⟨Z860,(R Z4042 u115 115),Z860,Z860⟩,Z1634,Z2410,Z3427⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3775,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1113 7),Z4122,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1875 u5 5),Z2690⟩,⟨⟨Z468,(R Z3927 u115 115),Z468,Z468⟩,Z1383,(R (R Z2141 u41 41) u58 58),(R Z2880 u64 64)⟩,⟨⟨(R u7 Z694 7),Z3994,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1513,(R (R Z2299 u41 41) u61 61),(R u128 Z3300 128)⟩,⟨⟨Z898,Z4058,Z898,Z898⟩,Z1704,Z2442,Z3498⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3831,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1167,Z4138,Z1167,Z1167⟩,(R u70 Z1940 70),Z2754⟩,⟨⟨Z527,Z3944,Z527,Z527⟩,Z1405,(R (R Z2219 u105 105) u123 123),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z745,Z4010,Z745,Z745⟩,Z1539,Z2343,Z3320⟩,⟨⟨Z973,Z4074,Z973,Z973⟩,Z1742,Z2483,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3591,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z980,Z4079,Z980,Z980⟩,Z1749,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u71 Z313 71),Z3861,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1176,Z4143,Z1176,Z1176⟩,(R u70 Z1949 70),Z2759⟩,⟨⟨Z551,Z3949,Z551,Z551⟩,Z1410,Z2224,(R u128 Z3095 128)⟩,⟨⟨Z755,Z4015,Z755,Z755⟩,Z1549,Z2358,Z3331⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3654,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1022,Z4095,Z1022,Z1022⟩,Z1820,(R Z2617 u49 49)⟩,⟨⟨(R u65 Z399 65),Z3886,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4159,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u71 Z1997 71),Z2792⟩,⟨⟨Z593,Z3966,Z593,Z593⟩,Z1442,Z2242,Z3158⟩,⟨⟨(R u65 Z824 65),Z4031,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1609 u64 64),Z2384,Z3384⟩⟩,⟨⟨⟨Z164,Z3733,Z164,Z164⟩,⟨(R u6 Z1077 6),Z4111,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1849,Z2663⟩,⟨⟨Z446,Z3916,Z446,Z446⟩,(R (R Z1371 u89 89) u123 123),Z2054,Z2817⟩,⟨⟨(R u70 Z661 70),Z3983,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1493,Z2264,(R u128 Z3246 128)⟩,⟨⟨Z873,Z4047,Z873,Z873⟩,(R (R Z1661 u41 41) u49 49),Z2420,Z3439⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3787,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1127 7),Z4127,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1902 u69 69),(R Z2695 u115 115)⟩,⟨⟨Z500,Z3932,Z500,Z500⟩,Z1388,Z2161,(R u128 Z2890 128)⟩,⟨⟨(R u7 Z706 7),Z3999,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1525,(R u125 Z2318 125),(R u128 Z3307 128)⟩,⟨⟨Z924,Z4063,Z924,Z924⟩,Z1716,(R Z2458 u64 64),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z991,Z4083,Z991,Z991⟩,Z1768,Z2580⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3866,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1186,(R Z4147 u115 115),Z1186,Z1186⟩,Z1958,Z2764⟩,⟨⟨Z557,Z3954,Z557,Z557⟩,Z1414,Z2228,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z771,Z4019,Z771,Z771⟩,Z1566,Z2366,Z3339⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3661,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1037,Z4099,Z1037,Z1037⟩,Z1826,Z2650⟩,⟨⟨Z422,Z3902,Z422,Z422⟩,⟨Z1307,Z4163,Z1307,Z1307⟩,Z2005,Z2801⟩,⟨⟨(R Z602 u5 5),Z3971,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1453 u25 25) u61 61),Z2252,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z847,Z4035,Z847,Z847⟩,(R Z1613 u64 64),Z2388,Z3413⟩⟩,⟨⟨⟨Z190,Z3758,Z190,Z190⟩,⟨(R u70 Z1095 70),Z4115,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1854,Z2667⟩,⟨⟨Z453,Z3920,Z453,Z453⟩,Z1375,Z2063,(R Z2854 u115 115)⟩,⟨⟨(R u70 Z670 70),Z3987,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1499,Z2269,(R u128 Z3293 128)⟩,⟨⟨Z880,Z4051,Z880,Z880⟩,(R (R Z1687 u105 105) u113 113),Z2430,Z3472⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3806,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1144 71),Z4131,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1918 6),Z2703⟩,⟨⟨Z507,Z3936,Z507,Z507⟩,Z1392,(R (R Z2168 u105 105) u122 122),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R u71 Z721 71),(R Z4003 u115 115),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1531,Z2332,(R u128 Z3312 128)⟩,⟨⟨(R Z947 u115 115),Z4067,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1724,(R u128 Z2464 128),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3619,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1000,Z4087,Z1000,Z1000⟩,Z1783,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3875,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1202,Z4151,Z1202,Z1202⟩,(R u7 Z1971 7),Z2768⟩,⟨⟨Z575,Z3958,Z575,Z575⟩,Z1418,Z2234,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z787,Z4023,Z787,Z787⟩,Z1575,Z2374,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3689,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1054 u69 69),Z4103,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1833,Z2654⟩,⟨⟨Z428,Z3908,Z428,Z428⟩,⟨(R (R Z1320 u89 89) u122 122),Z4167,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2019,Z2808⟩,⟨⟨(R u6 Z638 6),Z3975,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1482,Z2256,(R u128 (R u125 Z3187 125) 128)⟩,⟨⟨Z854,Z4039,Z854,Z854⟩,(R u128 Z1623 128),Z2396,Z3422⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3762,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1103 70),Z4119,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1866,Z2687⟩,⟨⟨Z460,Z3924,Z460,Z460⟩,Z1380,Z2135,Z2863⟩,⟨⟨(R u70 Z677 70),Z3991,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1509,Z2278,(R u128 Z3297 128)⟩,⟨⟨Z892,Z4055,Z892,Z892⟩,Z1698,Z2435,Z3489⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3828,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1153 71),Z4135,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1925 6),(R u125 Z2734 125)⟩,⟨⟨Z521,Z3941,Z521,Z521⟩,Z1402,Z2205,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R u71 Z730 71),Z4007,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1536,Z2340,Z3317⟩,⟨⟨Z963,(R Z4071 u115 115),Z963,Z963⟩,Z1733,(R u128 Z2475 128),Z3550⟩⟩⟩,⟨⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨Z1008,Z4091,Z1008,Z1008⟩,Z1800,(R u59 Z2599 59)⟩,⟨⟨(R u1 Z370 1),Z3879,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1269,(R Z4155 u115 115),Z1269,Z1269⟩,(R u71 Z1988 71),Z2784⟩,⟨⟨Z580,Z3962,Z580,Z580⟩,Z1426,Z2238,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u1 Z795 1),Z4027,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1583,Z2379,Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3710,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1067 6),(R Z4107 u115 115),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1840,Z2659⟩,⟨⟨Z437,Z3912,Z437,Z437⟩,Z1354,Z2028,Z2812⟩,⟨⟨(R u6 Z647 6),Z3979,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1488,Z2260,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z863,Z4043,Z863,Z863⟩,Z1640,Z2413,Z3433⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3776,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u7 Z1118 7),Z4123,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1879,Z2691⟩,⟨⟨Z469,(R Z3928 u115 115),Z469,Z469⟩,Z1384,(R (R Z2142 u41 41) u58 58),(R Z2881 u64 64)⟩,⟨⟨(R u7 Z695 7),Z3995,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1514,(R Z2300 u61 61),(R u128 Z3301 128)⟩,⟨⟨Z902,Z4059,Z902,Z902⟩,Z1705,Z2444,Z3500⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3832,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1168,Z4139,Z1168,Z1168⟩,(R u70 Z1941 70),Z2755⟩,⟨⟨Z528,Z3945,Z528,Z528⟩,Z1406,(R (R Z2220 u105 105) u123 123),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z746,Z4011,Z746,Z746⟩,Z1540,Z2345,Z3321⟩,⟨⟨Z975,Z4075,Z975,Z975⟩,Z1743,Z2541,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3602,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z981,Z4080,Z981,Z981⟩,Z1751,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3862,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1178,Z4144,Z1178,Z1178⟩,(R u70 Z1950 70),Z2760⟩,⟨⟨Z552,Z3950,Z552,Z552⟩,Z1411,Z2225,(R u128 Z3096 128)⟩,⟨⟨Z758,Z4016,Z758,Z758⟩,Z1550,Z2360,Z3333⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3656,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1025 u5 5),(R Z4096 u115 115),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1823,Z2647⟩,⟨⟨(R u65 Z405 65),Z3896,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R (R Z1293 u25 25) u58 58),Z4160,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u71 Z1999 71),Z2796⟩,⟨⟨Z596,(R Z3967 u115 115),Z596,Z596⟩,(R (R Z1450 u25 25) u61 61),Z2243,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4032,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1610 u64 64),Z2385,Z3385⟩⟩,⟨⟨⟨Z187,Z3735,Z187,Z187⟩,⟨Z1079,Z4112,Z1079,Z1079⟩,Z1850,Z2664⟩,⟨⟨Z448,Z3917,Z448,Z448⟩,(R (R Z1372 u89 89) u123 123),Z2060,Z2818⟩,⟨⟨(R u70 Z664 70),Z3984,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1494,Z2265,(R u128 Z3247 128)⟩,⟨⟨Z875,Z4048,Z875,Z875⟩,(R u65 Z1670 65),Z2421,Z3441⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3789,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1130 7),Z4128,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1905,(R Z2696 u115 115)⟩,⟨⟨Z503,Z3933,Z503,Z503⟩,Z1389,(R (R Z2164 u105 105) u122 122),(R u128 Z2896 128)⟩,⟨⟨(R u71 Z714 71),Z4000,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1526,(R Z2324 u105 105),(R u128 Z3308 128)⟩,⟨⟨Z926,Z4064,Z926,Z926⟩,Z1718,(R Z2459 u64 64),Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,(R Z4084 u115 115),Z992,Z992⟩,Z1772,Z2583⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3868,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1194,Z4148,Z1194,Z1194⟩,(R u7 Z1962 7),Z2765⟩,⟨⟨Z567,Z3955,Z567,Z567⟩,Z1415,Z2229,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z777,Z4020,Z777,Z777⟩,Z1567,Z2367,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3663,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1043,Z4100,Z1043,Z1043⟩,Z1828,Z2651⟩,⟨⟨Z424,Z3904,Z424,Z424⟩,⟨(R (R Z1317 u89 89) u122 122),Z4164,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2011,Z2803⟩,⟨⟨(R Z627 u69 69),Z3972,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u125 Z1458 125),Z2253,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z849,Z4036,Z849,Z849⟩,(R u128 Z1617 128),Z2389,Z3415⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3759,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1097 70),Z4116,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1857,Z2684⟩,⟨⟨Z454,Z3921,Z454,Z454⟩,Z1376,Z2117,(R Z2857 u115 115)⟩,⟨⟨(R u70 Z673 70),Z3988,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1500,Z2271,(R u128 Z3294 128)⟩,⟨⟨Z882,Z4052,Z882,Z882⟩,Z1693,Z2432,Z3477⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3823,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1146 71),Z4132,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1920 6),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z510,Z3937,Z510,Z510⟩,Z1393,(R Z2169 u122 122),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R u71 Z723 71),(R Z4004 u115 115),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1532,Z2333,(R u128 Z3313 128)⟩,⟨⟨(R Z950 u115 115),Z4068,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1727,(R u128 Z2467 128),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1001,Z4088,Z1001,Z1001⟩,(R Z1795 u115 115),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3876,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1212,Z4152,Z1212,Z1212⟩,(R u7 Z1974 7),Z2770⟩,⟨⟨Z577,Z3959,Z577,Z577⟩,Z1419,Z2235,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z789,Z4024,Z789,Z789⟩,Z1578,Z2376,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3690,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1057,Z4104,Z1057,Z1057⟩,Z1835,Z2656⟩,⟨⟨Z431,Z3909,Z431,Z431⟩,(R Z1321 u122 122),Z2022,Z2809⟩,⟨⟨(R u6 Z641 6),Z3976,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1485,Z2257,(R u128 Z3199 128)⟩,⟨⟨Z856,Z4040,Z856,Z856⟩,(R u128 Z1628 128),Z2398,Z3424⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3763,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1105,Z4120,Z1105,Z1105⟩,Z1869,Z2688⟩,⟨⟨Z463,Z3925,Z463,Z463⟩,Z1381,(R (R Z2138 u41 41) u58 58),Z2869⟩,⟨⟨(R u70 Z679 70),Z3992,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1510,Z2280,(R u128 Z3298 128)⟩,⟨⟨Z894,Z4056,Z894,Z894⟩,Z1699,Z2437,Z3491⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3829,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1155 71),Z4136,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1935 70),(R Z2749 u113 113)⟩,⟨⟨Z522,Z3942,Z522,Z522⟩,Z1403,Z2214,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨(R u71 Z732 71),Z4008,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1537,Z2341,Z3318⟩,⟨⟨Z964,Z4072,Z964,Z964⟩,Z1736,(R u128 Z2477 128),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3641,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1013,Z4092,Z1013,Z1013⟩,Z1811,(R u59 Z2611 59)⟩,⟨⟨(R u1 Z373 1),Z3880,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1280,(R Z4156 u115 115),Z1280,Z1280⟩,(R u71 Z1991 71),Z2785⟩,⟨⟨Z583,Z3963,Z583,Z583⟩,Z1427,Z2239,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u1 Z798 1),Z4028,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1584,Z2381,Z3378⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,⟨(R u6 Z1069 6),Z4108,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1841,Z2660⟩,⟨⟨Z440,Z3913,Z440,Z440⟩,Z1356,Z2033,Z2813⟩,⟨⟨(R u6 Z651 6),Z3980,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1490,Z2261,(R u128 (R u125 Z3239 125) 128)⟩,⟨⟨Z866,Z4044,Z866,Z866⟩,(R u1 Z1644 1),Z2414,Z3434⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3778,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u7 Z1120 7),Z4124,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1880,Z2692⟩,⟨⟨Z472,Z3929,Z472,Z472⟩,Z1385,(R Z2143 u58 58),(R Z2883 u64 64)⟩,⟨⟨(R u7 Z697 7),Z3996,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1518,(R (R Z2301 u41 41) u61 61),(R u128 Z3302 128)⟩,⟨⟨Z907,Z4060,Z907,Z907⟩,Z1707,Z2448,Z3501⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3854,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1170,Z4140,Z1170,Z1170⟩,(R u70 Z1944 70),Z2756⟩,⟨⟨Z548,Z3946,Z548,Z548⟩,Z1407,(R Z2221 u123 123),Z3052⟩,⟨⟨Z749,Z4012,Z749,Z749⟩,Z1541,Z2346,Z3322⟩,⟨⟨Z976,Z4076,Z976,Z976⟩,Z1744,Z2560,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,Z4081,Z986,Z986⟩,Z1752,(R Z2567 u58 58)⟩,⟨⟨Z315,Z3863,Z315,Z315⟩,⟨Z1181,Z4145,Z1181,Z1181⟩,(R u70 Z1951 70),Z2761⟩,⟨⟨Z553,Z3951,Z553,Z553⟩,Z1412,Z2226,(R u128 Z3097 128)⟩,⟨⟨Z760,Z4017,Z760,Z760⟩,Z1561,Z2361,Z3335⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3658,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1027 u5 5),Z4097,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1824,Z2648⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3900,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R (R Z1294 u25 25) u58 58),Z4161,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u71 Z2002 71),Z2797⟩,⟨⟨Z599,(R Z3968 u115 115),Z599,Z599⟩,(R (R Z1451 u25 25) u61 61),Z2250,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4033,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1611 u64 64),Z2386,Z3386⟩⟩,⟨⟨⟨Z188,Z3737,Z188,Z188⟩,⟨(R u70 Z1086 70),Z4113,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1851,Z2665⟩,⟨⟨Z450,Z3918,Z450,Z450⟩,(R Z1373 u123 123),Z2061,Z2819⟩,⟨⟨(R u70 Z667 70),Z3985,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1496,Z2266,(R u128 Z3291 128)⟩,⟨⟨Z876,Z4049,Z876,Z876⟩,(R u65 Z1673 65),Z2425,Z3456⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3801,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1139 71),Z4129,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1909 6),(R Z2698 u115 115)⟩,⟨⟨Z504,Z3934,Z504,Z504⟩,Z1390,(R (R Z2166 u105 105) u122 122),(R u128 Z2899 128)⟩,⟨⟨(R u71 Z717 71),Z4001,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1529,Z2329,(R u128 Z3309 128)⟩,⟨⟨Z929,Z4065,Z929,Z929⟩,Z1721,(R Z2460 u64 64),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3617,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z993,Z4085,Z993,Z993⟩,Z1774,Z2586⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3873,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1196,Z4149,Z1196,Z1196⟩,(R u7 Z1967 7),Z2766⟩,⟨⟨Z568,Z3956,Z568,Z568⟩,Z1416,Z2230,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z778,Z4021,Z778,Z778⟩,Z1571,Z2368,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3665,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1051 u69 69),Z4101,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1829,Z2652⟩,⟨⟨Z425,Z3906,Z425,Z425⟩,⟨(R (R Z1318 u89 89) u122 122),Z4165,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2016,Z2805⟩,⟨⟨(R Z628 u69 69),Z3973,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1475 u89 89),Z2254,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z850,Z4037,Z850,Z850⟩,(R u128 Z1620 128),Z2392,Z3417⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3760,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1100 70),(R Z4117 u115 115),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1860,Z2685⟩,⟨⟨Z457,Z3922,Z457,Z457⟩,Z1377,Z2130,Z2859⟩,⟨⟨(R u70 Z674 70),Z3989,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1502,Z2275,(R u128 Z3295 128)⟩,⟨⟨Z886,Z4053,Z886,Z886⟩,Z1695,Z2433,Z3481⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3826,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u71 Z1148 71),Z4133,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1921 6),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z516,Z3938,Z516,Z516⟩,Z1394,Z2170,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R u71 Z726 71),Z4005,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1534,Z2335,(R u128 Z3314 128)⟩,⟨⟨Z951,Z4069,Z951,Z951⟩,Z1730,(R u128 Z2471 128),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3627,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1002,Z4089,Z1002,Z1002⟩,(R Z1797 u115 115),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3877,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1213,(R Z4153 u115 115),Z1213,Z1213⟩,(R u7 Z1976 7),Z2771⟩,⟨⟨Z578,Z3960,Z578,Z578⟩,Z1420,Z2236,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z790,Z4025,Z790,Z790⟩,Z1579,Z2377,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3707,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1060 6),Z4105,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1837,Z2657⟩,⟨⟨Z433,Z3910,Z433,Z433⟩,Z1322,Z2023,Z2810⟩,⟨⟨(R u6 Z642 6),Z3977,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1486,Z2258,(R u128 Z3200 128)⟩,⟨⟨Z858,Z4041,Z858,Z858⟩,(R u128 Z1632 128),Z2409,Z3425⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3764,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1110,Z4121,Z1110,Z1110⟩,(R Z1874 u5 5),Z2689⟩,⟨⟨Z466,Z3926,Z466,Z466⟩,Z1382,(R (R Z2140 u41 41) u58 58),Z2878⟩,⟨⟨(R u7 Z688 7),Z3993,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1512,(R (R Z2297 u41 41) u61 61),(R u128 Z3299 128)⟩,⟨⟨Z896,(R Z4057 u115 115),Z896,Z896⟩,Z1701,Z2440,Z3495⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3830,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1163,Z4137,Z1163,Z1163⟩,(R u70 Z1938 70),Z2753⟩,⟨⟨Z526,Z3943,Z526,Z526⟩,Z1404,(R (R Z2217 u105 105) u123 123),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z739,Z4009,Z739,Z739⟩,Z1538,Z2342,Z3319⟩,⟨⟨Z970,Z4073,Z970,Z970⟩,Z1741,(R u128 Z2480 128),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3645,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1015,Z4093,Z1015,Z1015⟩,Z1812,(R u59 Z2612 59)⟩,⟨⟨(R u1 Z379 1),Z3881,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1283,(R Z4157 u115 115),Z1283,Z1283⟩,(R u71 Z1993 71),Z2786⟩,⟨⟨Z584,Z3964,Z584,Z584⟩,Z1428,Z2240,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4029,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1586,Z2382,Z3380⟩⟩,⟨⟨⟨Z161,Z3713,Z161,Z161⟩,⟨(R u6 Z1073 6),Z4109,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1847,Z2661⟩,⟨⟨Z442,Z3914,Z442,Z442⟩,Z1365,Z2034,Z2814⟩,⟨⟨(R u6 Z653 6),Z3981,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1491,Z2262,(R u128 (R u125 Z3240 125) 128)⟩,⟨⟨Z868,Z4045,Z868,Z868⟩,(R u1 Z1647 1),Z2415,Z3436⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3780,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1122 7),Z4125,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1890,Z2693⟩,⟨⟨Z474,Z3930,Z474,Z474⟩,Z1386,Z2154,(R Z2884 u64 64)⟩,⟨⟨(R u7 Z703 7),Z3997,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1519,(R u125 Z2305 125),(R u128 Z3303 128)⟩,⟨⟨Z919,Z4061,Z919,Z919⟩,Z1710,Z2450,Z3509⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3859,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1172,(R Z4141 u115 115),Z1172,Z1172⟩,(R u70 Z1946 70),Z2757⟩,⟨⟨Z549,Z3947,Z549,Z549⟩,Z1408,(R (R Z2222 u105 105) u123 123),(R u59 Z3061 59)⟩,⟨⟨Z751,Z4013,Z751,Z751⟩,Z1543,Z2348,Z3323⟩,⟨⟨Z977,Z4077,Z977,Z977⟩,Z1745,(R (R Z2562 u49 49) u58 58),Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464782 ok2464782)
