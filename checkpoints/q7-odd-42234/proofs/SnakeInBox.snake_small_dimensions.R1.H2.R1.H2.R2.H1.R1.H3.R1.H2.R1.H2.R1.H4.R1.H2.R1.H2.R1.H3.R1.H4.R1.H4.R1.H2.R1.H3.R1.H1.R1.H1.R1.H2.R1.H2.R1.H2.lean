import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3506497) (lf 286739) (lf 286739)) (node (lf 8560118009301034107016) (lf 123159664394326) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 118211393167559) (lf 7584161895)) (node (node (lf 927837191354318982) (lf 3219847) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751766697) (lf 15906611405) (lf 62129856897103)) (node (node (lf 7969822190145161576584) (lf 16912449543) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105016045559979) (lf 122060287959190) (lf 141303956185305)) (node (node (lf 8265006124671624741008) (lf 14631206964) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551866527) (lf 1826911) (lf 3482023))) (node (node (node (lf 172037) (lf 3195211) (lf 172037) (lf 172037)) (node (lf 1053944578930204834) (lf 138553498501216) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 99135754527527676485861384) (lf 136905372803241)) (node (node (lf 84672462880915) (lf 1089553) (lf 84672462880915) (lf 84672462880915)) (lf 846777897163456660) (lf 14966972615) (lf 140203907735727)) (node (node (lf 2214830101) (lf 1785873) (lf 2214830101) (lf 2214830101)) (lf 35738221977629) (lf 123709622509769) (lf 141304224653533)) (node (node (lf 99517413531813) (lf 128655075131446) (lf 99517413531813) (lf 99517413531813)) (lf 106115691389105) (lf 140202699612375) (lf 3260687))) (node (node (node (lf 1122313) (lf 3277149) (lf 1122313) (lf 1122313)) (node (lf 15906218149) (lf 139654889193596) (lf 15906218149) (lf 15906218149)) (lf 8560262142083443769480) (lf 1071986469458493610)) (node (node (lf 47832447000599) (lf 15704563818) (lf 47832447000599) (lf 47832447000599)) (lf 35737953558581) (lf 132506252353741) (lf 62129722499121)) (node (node (lf 8117414157133615939732) (lf 102264782405656) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557138589) (lf 8265118743802991411352) (lf 1153061708313116862)) (node (node (lf 127004935774371) (lf 139650460008506) (lf 127004935774371) (lf 127004935774371)) (lf 9445602263833815416992) (lf 12986944727638820388896) (lf 3375401))) (node (node (node (lf 1417349) (lf 3457383) (lf 1417349) (lf 1417349)) (lf 16040452267) (lf 1053962173398212802) (lf 110016824881924623630434348)) (node (node (lf 7896026205551422750854) (lf 12483354682) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107875993) (lf 14832804037) (lf 9445818464107209818288)) (node (node (lf 14966579351) (lf 105564391079976) (lf 14966579351) (lf 14966579351)) (lf 69823216705591) (lf 12839492374438441746460) (lf 141303956250849)) (node (node (lf 89464347826477860678582280) (lf 126457259802696) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 117111747322053) (lf 1892455) (lf 3408183)))) (node (node (node (node (lf 1204357) (lf 3391811) (lf 1204357) (lf 1204357)) (node (lf 102816082665643) (lf 139652339056726) (lf 102816082665643) (lf 102816082665643)) (lf 127007486173379) (lf 62129454243881)) (node (node (lf 401425) (lf 3473789) (lf 401425) (lf 401425)) (lf 7084346957107568115856) (lf 5302214727) (lf 69826438324327)) (node (node (lf 1270046982769180699) (lf 10201735192) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 104466222637226) (lf 1777753) (lf 1153058409375531192)) (node (node (lf 2886000675) (lf 131953475846196) (lf 2886000675) (lf 2886000675)) (lf 9371810785588483047582) (lf 69825498701903) (lf 3178761))) (node (node (node (lf 1220741) (lf 3375445) (lf 1220741) (lf 1220741)) (node (lf 4094042157) (lf 16644882534) (lf 4094042157) (lf 4094042157)) (lf 128107132035271) (lf 1117024664621465768)) (node (node (lf 46732801155093) (lf 12080021509) (lf 46732801155093) (lf 46732801155093)) (lf 1396149973103861782) (lf 1712209) (lf 140203773485263)) (node (node (lf 6241361941) (lf 15704342545) (lf 6241361941) (lf 6241361941)) (lf 68723570810909) (lf 119311441666201) (lf 1153060608667254972)) (node (node (lf 810742502202318980) (lf 139650191573046) (lf 810742502202318980) (lf 810742502202318980)) (lf 141300197744817) (lf 140202699579599) (lf 3211543))) (node (node (node (lf 79791760605864921497911300) (lf 3473761) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719399) (lf 1486246156383649867) (lf 7584194667)) (node (node (lf 84022336846697872777953286) (lf 16912449541) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737953558553) (lf 8855446076609906966672) (lf 13577312604388730732592)) (node (node (lf 4228112411) (lf 117657945423896) (lf 4228112411) (lf 4228112411)) (lf 9298010295745849426076) (lf 121510733373595) (lf 141304359002337)) (node (node (lf 100617059360931) (lf 14631305280) (lf 100617059360931) (lf 100617059360931)) (lf 13356277955) (lf 123709622460577) (lf 3506473))) (node (node (node (lf 918828892453732484) (lf 3506539) (lf 918828892453732484) (lf 918828892453732484)) (lf 8781505959783715651750) (lf 7315529805) (lf 139104127639757)) (node (node (lf 84628054252196339615170568) (lf 14227767303) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 101716973658265) (lf 52232775721031) (lf 2040021)) (node (node (lf 53330676293663) (lf 126455112319016) (lf 53330676293663) (lf 53330676293663)) (lf 106115691405495) (lf 123709890977949) (lf 9482770506747171700960)) (node (node (lf 128104984289447) (lf 138551887888456) (lf 128104984289447) (lf 128104984289447)) (lf 954875284611965060) (lf 1612345848116068390) (lf 3522871)))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 129205167038635) (lf 16107913328) (lf 129205167038635) (lf 129205167038635)) (lf 8486430125394151096454) (lf 7047028777)) (node (node (lf 1450129) (lf 3408255) (lf 1450129) (lf 1450129)) (lf 1482805) (lf 7449862223) (lf 132507192090855)) (node (node (lf 120407060603027) (lf 12482723857) (lf 120407060603027) (lf 120407060603027)) (lf 104466155389082) (lf 53332287348809) (lf 1040491)) (node (node (lf 93469629776035) (lf 102266795671606) (lf 93469629776035) (lf 93469629776035)) (lf 35738356162593) (lf 123710025195735) (lf 3195149))) (node (node (node (lf 73735) (lf 3490133) (lf 73735) (lf 73735)) (node (lf 11879686315) (lf 16644915306) (lf 11879686315) (lf 11879686315)) (lf 128107132035269) (lf 1925227)) (node (node (lf 99516339658901) (lf 12483338298) (lf 99516339658901) (lf 99516339658901)) (lf 105015777091735) (lf 62128917192777) (lf 9372026984762366017742)) (node (node (lf 12684861595) (lf 2031633) (lf 12684861595) (lf 12684861595)) (lf 106115557187741) (lf 123709622493337) (lf 141304358887647)) (node (node (lf 56628540153895) (lf 117660227125306) (lf 56628540153895) (lf 56628540153895)) (lf 141300197728433) (lf 1843297) (lf 3473689))) (node (node (node (lf 7379454313395251101828) (lf 3391845) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449468967) (lf 129206375243971) (lf 8389501035)) (node (node (lf 100615985504407) (lf 1105937) (lf 100615985504407) (lf 100615985504407)) (lf 31339638497305) (lf 48933972254741) (lf 141303419363537)) (node (node (lf 10805829787) (lf 128653061865496) (lf 10805829787) (lf 10805829787)) (lf 35738356244527) (lf 122060556427418) (lf 141304358969537)) (node (node (lf 6715398561535624495238) (lf 131954281152576) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1613893) (lf 9445746397716005126304) (lf 3309867))) (node (node (node (lf 1433745) (lf 3408241) (lf 1433745) (lf 1433745)) (lf 62126769446957) (lf 13758980293) (lf 1080994218401956012)) (node (node (lf 119307817394327) (lf 1785991) (lf 119307817394327) (lf 119307817394327)) (lf 136902151184553) (lf 1540282755513507862) (lf 1745077)) (node (node (lf 87045020344130017658339344) (lf 138549740404776) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691372719) (lf 139103053766861) (lf 9482761497348356702400)) (node (node (lf 101716705222793) (lf 123159530176596) (lf 101716705222793) (lf 101716705222793)) (lf 56630687899719) (lf 128108608413863) (lf 3178813)))) (node (node (node (node (lf 1597603) (lf 3457353) (lf 1597603) (lf 1597603)) (node (lf 129205167022243) (lf 126458870415456) (lf 129205167022243) (lf 129205167022243)) (lf 1646665) (lf 136904835915977)) (node (node (lf 1234000593027235859) (lf 3539327) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1387139475112755220) (lf 16040730831) (lf 140203907735783)) (node (node (lf 120409073901723) (lf 13422960712) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311931) (lf 53332287332377) (lf 1711436585126035516)) (node (node (lf 3557105701) (lf 117659958689846) (lf 3557105701) (lf 3557105701)) (lf 11806208975238511067168) (lf 140202833862871) (lf 3326221))) (node (node (node (lf 1122439) (lf 3424599) (lf 1122439) (lf 1122439)) (node (lf 11879686309) (lf 138554572243056) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443769540) (lf 130307900137643)) (node (node (lf 7822230220957885309060) (lf 14362386518) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101167352037526) (lf 123709085573321) (lf 9372026984762097385646)) (node (node (lf 14832378013) (lf 17046683665) (lf 14832378013) (lf 14832378013)) (lf 139100906021045) (lf 123709622395033) (lf 140754603065566)) (node (node (lf 56628540203047) (lf 128655343566906) (lf 56628540203047) (lf 56628540203047)) (lf 9445602264933595545776) (lf 53332555735073) (lf 3277083))) (node (node (node (lf 1286289) (lf 3539301) (lf 1286289) (lf 1286289)) (lf 12819243183) (lf 129207314800843) (lf 7584194637)) (node (node (lf 118209782145171) (lf 12080021511) (lf 118209782145171) (lf 118209782145171)) (lf 136901614297269) (lf 1531272257522401300) (lf 132506789224625)) (node (node (lf 10671579287) (lf 139648178307096) (lf 10671579287) (lf 10671579287)) (lf 35738356211743) (lf 1810525) (lf 141304224751809)) (node (node (lf 1384489) (lf 116561655005256) (lf 1384489) (lf 1384489)) (lf 5704851525) (lf 195720318353476) (lf 3473717))) (node (node (node (lf 1695879) (lf 3506545) (lf 1695879) (lf 1695879)) (lf 132503030849709) (lf 14832771277) (lf 62129856929895)) (node (node (lf 6789122479188201341064) (lf 15704580202) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9150449853405433594024) (lf 122610110881991) (lf 17249018041)) (node (node (lf 123708011454617) (lf 105565196386356) (lf 123708011454617) (lf 123708011454617)) (lf 105015911309487) (lf 9298167940976811344076) (lf 3219847)) (node (node (lf 8560118009301034123428) (lf 16644735060) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 98531217785703672605851654) (lf 1071984270166769830) (lf 3375425))))) (node (node (node (node (node (lf 548883) (lf 3522881) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 128657222615126) (lf 1400875) (lf 1400875)) (lf 127007486189767) (lf 7047274569)) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (lf 132503030833321) (lf 8707854109071898132676) (lf 62129856897071)) (node (node (lf 7969822190145161560200) (lf 16912539772) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105016045559963) (lf 118761685827734) (lf 141303956185273)) (node (node (lf 1335331) (lf 123157382692916) (lf 1335331) (lf 1335331)) (lf 140200551833775) (lf 53332690001999) (lf 3514795))) (node (node (node (lf 303109) (lf 3342667) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 139653010145376) (lf 1417261) (lf 1417261)) (lf 128106595147973) (lf 132506789159081)) (node (node (lf 1220629) (lf 1187973) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 16040714439) (lf 140203773485287)) (node (node (lf 4093911069) (lf 1786001) (lf 4093911069) (lf 4093911069)) (lf 68723839311925) (lf 136904298930391) (lf 141304224522429)) (node (node (lf 6641602578041397330052) (lf 131953610063926) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691389089) (lf 122610245099679) (lf 3293455))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (lf 15906349229) (lf 8560262142083443753096) (lf 129758144315562)) (node (node (lf 47830836371475) (lf 16107217008) (lf 47830836371475) (lf 47830836371475)) (lf 31339772813353) (lf 132506252353737) (lf 13577312605488510992464)) (node (node (lf 1302559) (lf 105563317338136) (lf 1302559) (lf 1302559)) (lf 139101174472877) (lf 9150593986187708924056) (lf 140203706269886)) (node (node (lf 100617059377319) (lf 109964048269376) (lf 100617059377319) (lf 100617059377319)) (lf 1597507) (lf 123710025113761) (lf 3408169))) (node (node (node (lf 1417373) (lf 3506535) (lf 1417373) (lf 1417373)) (lf 12819226791) (lf 5167996997) (lf 139104396091627)) (node (node (lf 1253401) (lf 12885426183) (lf 1253401) (lf 1253401)) (lf 136901614297257) (lf 14295802005) (lf 9445818464106941382832)) (node (node (lf 14966841503) (lf 109962437656616) (lf 14966841503) (lf 14966841503)) (lf 69823216672815) (lf 123709890978005) (lf 141303956250817)) (node (node (lf 89464347826477860678565896) (lf 128656283091016) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 918844288368394372) (lf 1612349146718330950) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3424579) (lf 1335429) (lf 1335429)) (node (lf 129204361732267) (lf 15034171488) (lf 129204361732267) (lf 129204361732267)) (lf 127008023044291) (lf 57731273269289)) (node (node (lf 663569) (lf 3506557) (lf 663569) (lf 663569)) (lf 8855234388183685070992) (lf 6375989323) (lf 61030076833839)) (node (node (lf 102815008792731) (lf 11275477032) (lf 102815008792731) (lf 102815008792731)) (lf 104466222637210) (lf 53332287348821) (lf 1040509)) (node (node (lf 11208532131) (lf 16644472884) (lf 11208532131) (lf 11208532131)) (lf 1581121) (lf 69825498701855) (lf 3211529))) (node (node (node (lf 1351813) (lf 3391829) (lf 1351813) (lf 1351813)) (node (lf 7315267629) (lf 138553901154406) (lf 7315267629) (lf 7315267629)) (lf 114912455614601) (lf 1080992019110232232)) (node (node (lf 46732801187861) (lf 12080685108) (lf 46732801187861) (lf 46732801187861)) (lf 1396146674501730326) (lf 62128917192783) (lf 140203773485231)) (node (node (lf 6241624093) (lf 15704662122) (lf 6241624093) (lf 6241624093)) (lf 95509714830349899919622172) (lf 136903762043033) (lf 2089087)) (node (node (lf 1368103) (lf 105565599039546) (lf 1368103) (lf 1368103)) (lf 141300197744801) (lf 140202699579551) (lf 3375385))) (node (node (node (lf 110512261243017) (lf 3490145) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 120410416455883) (lf 68727060930667)) (node (node (lf 87421443301523) (lf 16912523388) (lf 87421443301523) (lf 87421443301523)) (lf 31339772715033) (lf 8855446076609906933904) (lf 141303419363561)) (node (node (lf 4228112407) (lf 14630977560) (lf 4228112407) (lf 4228112407)) (lf 9298023808193998979228) (lf 122610245001371) (lf 141304359002305)) (node (node (lf 127005338427555) (lf 123158187999296) (lf 127005338427555) (lf 127005338427555)) (lf 13624713411) (lf 9445746397716005191888) (lf 3522857))) (node (node (node (lf 647215) (lf 3342701) (lf 647215) (lf 647215)) (lf 1450033) (lf 6241755205) (lf 139104127639725)) (node (node (lf 84628054252200188107210760) (lf 14228185172) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614280873) (lf 52232641372183) (lf 2039989)) (node (node (lf 35736342732825) (lf 128654135607336) (lf 35736342732825) (lf 35736342732825)) (lf 106115691405487) (lf 121510733455565) (lf 9482770506747171569856)) (node (node (lf 128105521160359) (lf 139651399532616) (lf 128105521160359) (lf 128105521160359)) (lf 1630279) (lf 13208364209916567142438) (lf 3359035)))) (node (node (node (node (lf 1597575) (lf 3375433) (lf 1597575) (lf 1597575)) (node (lf 102816082649251) (lf 2031834) (lf 102816082649251) (lf 102816082649251)) (lf 8486466154191170060422) (lf 136905372803303)) (node (node (lf 1712273) (lf 3441023) (lf 1712273) (lf 1712273)) (lf 31339638464533) (lf 14027448523) (lf 140203907735787)) (node (node (lf 120409073885339) (lf 12483436602) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 53332287348761) (lf 1040443)) (node (node (lf 1351717) (lf 105565330604086) (lf 1351717) (lf 1351717)) (lf 11806208975238779568176) (lf 123710025195727) (lf 3244301))) (node (node (node (lf 188423) (lf 3539285) (lf 188423) (lf 188423)) (node (lf 11611234469) (lf 138554169589866) (lf 11611234469) (lf 11611234469)) (lf 128107668906181) (lf 13355938164705535279146)) (node (node (lf 117108525703317) (lf 12885991488) (lf 117108525703317) (lf 117108525703317)) (lf 105015642742935) (lf 101553310987325458780586000) (lf 9372026984762366017710)) (node (node (lf 14832345243) (lf 2031761) (lf 14832345243) (lf 14832345243)) (lf 139101174472891) (lf 119311307448473) (lf 141304358887615)) (node (node (lf 30239724199971) (lf 14631256122) (lf 30239724199971) (lf 30239724199971)) (lf 141300197728417) (lf 53332690051153) (lf 3490073))) (node (node (node (lf 630813) (lf 3424613) (lf 630813) (lf 630813)) (lf 7449600047) (lf 129207314784459) (lf 7315742797)) (node (node (lf 118208171548823) (lf 1187975) (lf 118208171548823) (lf 118208171548823)) (lf 35737953443865) (lf 51132995510293) (lf 141303419347177)) (node (node (lf 10805829783) (lf 131951596797976) (lf 10805829783) (lf 10805829783)) (lf 35738356244511) (lf 999920078253801626) (lf 141304358904033)) (node (node (lf 8486285992611741450374) (lf 16644571200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 46734412128323) (lf 9445746397715736690848) (lf 3375413))) (node (node (node (lf 1695889) (lf 3441009) (lf 1695889) (lf 1695889)) (lf 62126769446953) (lf 14832738507) (lf 1135037413930401964)) (node (node (lf 119307280507017) (lf 15033491552) (lf 119307280507017) (lf 119307280507017)) (lf 136902151184537) (lf 1540279456911376406) (lf 138555109834932)) (node (node (lf 106113677910169) (lf 139649252048936) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117047) (lf 139103053766813) (lf 3162371)) (node (node (lf 128105521225897) (lf 126458065109076) (lf 128105521225897) (lf 128105521225897)) (lf 47834057990211) (lf 131407143297191) (lf 3277117)))) (node (node (node (node (lf 873787397950718084) (lf 3490121) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 837765199746654370) (lf 128657893703776) (lf 837765199746654370) (lf 837765199746654370)) (lf 99135754527527676485877828) (lf 136904835915945)) (node (node (lf 10134659219) (lf 1089543) (lf 10134659219) (lf 10134659219)) (lf 1387141674136010772) (lf 13893198023) (lf 132507192058063)) (node (node (lf 120409073868947) (lf 14227767313) (lf 120409073868947) (lf 120409073868947)) (lf 33539064504349) (lf 48933972287513) (lf 17249050861)) (node (node (lf 3557138469) (lf 14631223350) (lf 3557138469) (lf 3557138469)) (lf 11806208974138999439392) (lf 140202833862863) (lf 3162383))) (node (node (node (lf 1237127) (lf 3473751) (lf 1237127) (lf 1237127)) (node (lf 12685025453) (lf 139654083887216) (lf 12685025453) (lf 12685025453)) (lf 7969930299079227113608) (lf 131407411765419)) (node (node (lf 1237015) (lf 1785989) (lf 1237015) (lf 1237015)) (lf 855785096552431766) (lf 132505178595529) (lf 9372022478413690945710)) (node (node (lf 12684861589) (lf 17046839422) (lf 12684861589) (lf 12684861589)) (lf 139100906021037) (lf 136904298930329) (lf 140754603065534)) (node (node (lf 88858040197222780681601030) (lf 131953878499386) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9445602264933595545760) (lf 12986944728738600517712) (lf 3277089))) (node (node (node (lf 1417361) (lf 3359079) (lf 1417361) (lf 1417361)) (lf 16040468655) (lf 129207314768067) (lf 7584194605)) (node (node (lf 118209782210711) (lf 12080701492) (lf 118209782210711) (lf 118209782210711)) (lf 106115288719529) (lf 1531274456545656852) (lf 9445818464107210014928)) (node (node (lf 12819095707) (lf 98967321215016) (lf 12819095707) (lf 12819095707)) (lf 69823350956087) (lf 53332555767885) (lf 141304224686305)) (node (node (lf 26940786663461) (lf 117661166649416) (lf 26940786663461) (lf 26940786663461)) (lf 5704884293) (lf 195720318353444) (lf 3506485))) (node (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (lf 106114751783081) (lf 15906513101) (lf 69826572574827)) (node (node (lf 7969714099905612644488) (lf 16107233392) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9150449853405299277976) (lf 122610110881943) (lf 16712016089)) (node (node (lf 7084274890716363292816) (lf 109963242962996) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105015911309471) (lf 9298167940976811344028) (lf 3227907)) (node (node (lf 8560081976655523119240) (lf 138552693194836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 113812943986883) (lf 127558852591782) (lf 3408193))))) (node (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (node (lf 10994520702001000833058) (lf 16644751446) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127008023060679) (lf 7047274537)) (node (node (lf 139273) (lf 3416479) (lf 139273) (lf 139273)) (lf 132504104607917) (lf 1695823) (lf 69826572574799)) (node (node (lf 1269787) (lf 17046683655) (lf 1269787) (lf 1269787)) (lf 103916399583387) (lf 999917878962077846) (lf 141303956054201)) (node (node (lf 2617548835) (lf 126455917625396) (lf 2617548835) (lf 2617548835)) (lf 140200551833759) (lf 69825498701911) (lf 3547567))) (node (node (node (lf 565253) (lf 3178833) (lf 565253) (lf 565253)) (node (lf 3020251173) (lf 128658296356966) (lf 3020251173) (lf 3020251173)) (lf 110514274869385) (lf 136904835670185)) (node (node (lf 46732801122323) (lf 10201636888) (lf 46732801122323) (lf 46732801122323)) (lf 34638441930775) (lf 16040845519) (lf 131407411994831)) (node (node (lf 6241394717) (lf 15033573472) (lf 6241394717) (lf 6241394717)) (lf 68723839311917) (lf 123709622509721) (lf 16980484317)) (node (node (lf 810740302977712260) (lf 16644489270) (lf 810740302977712260) (lf 810740302977712260)) (lf 141300197744825) (lf 140202699612367) (lf 3391763))) (node (node (node (lf 79790579942186610048679940) (lf 3408225) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8707709976289488486564) (lf 1663051) (lf 130857655943338)) (node (node (lf 47832446984211) (lf 2031621) (lf 47832446984211) (lf 47832446984211)) (lf 31339772813337) (lf 8265082710607389065360) (lf 13577312605488510992432)) (node (node (lf 2214846487) (lf 109961363914776) (lf 2214846487) (lf 2214846487)) (lf 139101174472861) (lf 122610379350219) (lf 141304359002361)) (node (node (lf 127005338443943) (lf 116561118134336) (lf 127005338443943) (lf 127005338443943)) (lf 5033730115) (lf 141302345474265) (lf 3424553))) (node (node (node (lf 1679517) (lf 3539303) (lf 1679517) (lf 1679517)) (lf 16040452263) (lf 5436448837) (lf 132507057873101)) (node (node (lf 18143619768341) (lf 12886007872) (lf 18143619768341) (lf 18143619768341)) (lf 136901614297241) (lf 990910679573102740) (lf 9445818463007429755056)) (node (node (lf 1318945) (lf 116559507521576) (lf 1318945) (lf 1318945)) (lf 69823216672799) (lf 123709890977997) (lf 141303956119745)) (node (node (lf 101716168335525) (lf 131954818023496) (lf 101716168335525) (lf 101716168335525)) (lf 954873085387358340) (lf 1612349146718330918) (lf 3473719)))) (node (node (node (node (lf 1597573) (lf 3457347) (lf 1597573) (lf 1597573)) (node (lf 102815948431523) (lf 15436824678) (lf 102815948431523) (lf 102815948431523)) (lf 127008023109831) (lf 7584161865)) (node (node (lf 1187977) (lf 3539325) (lf 1187977) (lf 1187977)) (lf 8855301943827497320592) (lf 6375989319) (lf 69826438291535)) (node (node (lf 120407194837147) (lf 12080783412) (lf 120407194837147) (lf 120407194837147)) (lf 855787295844155546) (lf 48934106603593) (lf 1024107)) (node (node (lf 11476967587) (lf 138550545711156) (lf 11476967587) (lf 11476967587)) (lf 35738356260913) (lf 69825364418639) (lf 3227913))) (node (node (node (lf 1613957) (lf 3424597) (lf 1613957) (lf 1613957)) (node (lf 7315234853) (lf 139653412798566) (lf 7315234853) (lf 7315234853)) (lf 128107668906183) (lf 1117020816129196200)) (node (node (lf 86321931657363) (lf 12214902838) (lf 86321931657363) (lf 86321931657363)) (lf 11437260579666835849238) (lf 53331750395977) (lf 140203773452495)) (node (node (lf 10805813403) (lf 16107044881) (lf 10805813403) (lf 10805813403)) (lf 106115557187765) (lf 123709622493385) (lf 8523604031)) (node (node (lf 56627600613411) (lf 109963645616186) (lf 56627600613411) (lf 56627600613411)) (lf 106115557171377) (lf 8265145767599913156766) (lf 3408153))) (node (node (node (lf 6198790635083801870468) (lf 3514795) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3154468903) (lf 129206509478091) (lf 62129722712141)) (node (node (lf 100615582834835) (lf 17046683653) (lf 100615582834835) (lf 100615582834835)) (lf 35737953542185) (lf 8855446076609772716176) (lf 132507192074449)) (node (node (lf 6375596055) (lf 123155503644696) (lf 6375596055) (lf 6375596055)) (lf 1564735) (lf 122060556427466) (lf 141304358969585)) (node (node (lf 127005875298467) (lf 126456722931776) (lf 127005875298467) (lf 127005875298467)) (lf 13624729795) (lf 8302034753247350751392) (lf 3162411))) (node (node (node (lf 9961593105864873607174) (lf 3285391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446959) (lf 7315628109) (lf 1135039063399416012)) (node (node (lf 84628054252200188107194376) (lf 14362402902) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614280857) (lf 1540282755513507910) (lf 2072789)) (node (node (lf 53330676293661) (lf 131952670539816) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405471) (lf 139103053766869) (lf 9482770506746634698944)) (node (node (lf 101716168319113) (lf 117661971955796) (lf 101716168319113) (lf 101716168319113)) (lf 47833655337027) (lf 131407277777095) (lf 3391803)))) (node (node (node (node (lf 1335443) (lf 3408201) (lf 1335443) (lf 1335443)) (node (lf 129204361715875) (lf 16913219708) (lf 129204361715875) (lf 129204361715875)) (lf 8486466157489772093574) (lf 132506789404873)) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (lf 1387141674337476644) (lf 14027448519) (lf 132507192090831)) (node (node (lf 102815008776339) (lf 12885426193) (lf 102815008776339) (lf 102815008776339)) (lf 35738222026805) (lf 48934106505241) (lf 876603)) (node (node (lf 3557072931) (lf 109963377180726) (lf 3557072931) (lf 3557072931)) (lf 11806208975238779568160) (lf 140202833862875) (lf 3260685))) (node (node (node (lf 319495) (lf 3359063) (lf 319495) (lf 319495)) (node (lf 12684992683) (lf 139653681234026) (lf 12684992683) (lf 12684992683)) (lf 128106595131529) (lf 131407546245323)) (node (node (lf 117110136316053) (lf 13422862408) (lf 117110136316053) (lf 117110136316053)) (lf 104465954168998) (lf 101553901283135817486237712) (lf 8855513644349823500462)) (node (node (lf 10805813397) (lf 16912449553) (lf 10805813397) (lf 10805813397)) (lf 103916399665325) (lf 136903762026649) (lf 141304358756543)) (node (node (lf 56628003266595) (lf 123157785346106) (lf 56628003266595) (lf 56628003266595)) (lf 141300197630113) (lf 53332690051105) (lf 3522841))) (node (node (node (lf 630829) (lf 3457381) (lf 630829) (lf 630829)) (lf 11879702699) (lf 120410416439491) (lf 7315742765)) (node (node (lf 118209782161559) (lf 10201653272) (lf 118209782161559) (lf 118209782161559)) (lf 101717107974313) (lf 1531274456747122756) (lf 141303419314385)) (node (node (lf 12819112095) (lf 16644243480) (lf 12819112095) (lf 12819112095)) (lf 69823350956091) (lf 120960977551514) (lf 141304358904001)) (node (node (lf 8486322024707362447494) (lf 138551351017536) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 5704818755) (lf 9445746396616225063072) (lf 3391797))) (node (node (node (lf 1302663) (lf 3457393) (lf 1302663) (lf 1302663)) (lf 97318524526761) (lf 15906480331) (lf 1135039063399170220)) (node (node (lf 119309428007063) (lf 15436144742) (lf 119309428007063) (lf 119309428007063)) (lf 136901614182553) (lf 12617996333166656798742) (lf 17249018089)) (node (node (lf 123705863954585) (lf 100067638165556) (lf 123705863954585) (lf 123705863954585)) (lf 140200686117039) (lf 139103322218701) (lf 3187075)) (node (node (lf 128104984289417) (lf 128657088397396) (lf 128104984289417) (lf 128104984289417)) (lf 56630687883331) (lf 130857454854342) (lf 3277119)))) (node (node (node (node (lf 1089541) (lf 3539273) (lf 1089541) (lf 1089541)) (node (lf 1053937981860438178) (lf 131956428636256) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 99135754527523827993837576) (lf 128108608430249)) (node (node (lf 10403094675) (lf 1106053) (lf 10403094675) (lf 10403094675)) (lf 11363464596172608667668) (lf 14966972619) (lf 132507192058031)) (node (node (lf 837756402579759250) (lf 14228267092) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860085) (lf 53332287234073) (lf 17249050845)) (node (node (lf 95119098552483) (lf 123157516910646) (lf 95119098552483) (lf 95119098552483)) (lf 106115691421881) (lf 140202833862815) (lf 3211535))) (node (node (node (lf 1368199) (lf 3490135) (lf 1368199) (lf 1368199)) (node (lf 15906250925) (lf 16913465468) (lf 15906250925) (lf 15906250925)) (lf 8560226109437932765320) (lf 130857723322570)) (node (node (lf 47830433718291) (lf 15033475168) (lf 47830433718291) (lf 47830433718291)) (lf 104465886920854) (lf 123709085556937) (lf 1974385)) (node (node (lf 14832345237) (lf 98966247473176) (lf 14832345237) (lf 14832345237)) (lf 139100906021021) (lf 136903761928345) (lf 140754602934462)) (node (node (lf 96218610196643) (lf 16644522042) (lf 96218610196643) (lf 96218610196643)) (lf 9445602264933595480224) (lf 12986944728738600517664) (lf 3227943))) (node (node (node (lf 1679505) (lf 3408231) (lf 1679505) (lf 1679505)) (lf 11745452199) (lf 981897982156300482) (lf 68727060930605)) (node (node (lf 6715326495144419672198) (lf 12214919222) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115288719513) (lf 12544200349672429617172) (lf 9445818464107210014896)) (node (node (lf 14966579355) (lf 100066832859176) (lf 14966579355) (lf 14966579355)) (lf 69823350956079) (lf 68725987057749) (lf 141304224686273)) (node (node (lf 89464347826477860678582308) (lf 14631370824) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 112713432342723) (lf 195720049623076) (lf 3522869))) (node (node (node (lf 1695903) (lf 3449251) (lf 1695903) (lf 1695903)) (lf 132503030849705) (lf 14832738501) (lf 62129856929839)) (node (node (lf 7969822190145161576596) (lf 2031623) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1531963) (lf 122609976533143) (lf 16712016057)) (node (node (lf 8264866511433774596240) (lf 116560312827956) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551866551) (lf 9298154428528259072156) (lf 3416479)) (node (node (lf 8560118005452542083208) (lf 139652204838996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118210990497987) (lf 130857387475110) (lf 3440961))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359043) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10994736874783114616866) (lf 138552827412566) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 118211393151171) (lf 62129454243913)) (node (node (lf 270353) (lf 3441021) (lf 270353) (lf 270353)) (lf 132504104607913) (lf 5436465223) (lf 69826572574767)) (node (node (lf 1270031589472165906) (lf 17046757502) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 105015911211163) (lf 122060220711062) (lf 136904835801273)) (node (node (lf 2885984291) (lf 128654940913716) (lf 2885984291) (lf 2885984291)) (lf 7084410014100092207262) (lf 53332690001951) (lf 3383707))) (node (node (node (lf 1122437) (lf 3342673) (lf 1122437) (lf 1122437)) (node (lf 3288703013) (lf 131956831289446) (lf 3288703013) (lf 3288703013)) (lf 119311039013063) (lf 1117024664621465800)) (node (node (lf 29139004497941) (lf 11275378728) (lf 29139004497941) (lf 29139004497941)) (lf 1396149973103861798) (lf 8781650092566125297862) (lf 131407411994799)) (node (node (lf 4093878293) (lf 15436226662) (lf 4093878293) (lf 4093878293)) (lf 68723570810925) (lf 136903762043081) (lf 16980353213)) (node (node (lf 810742502000967812) (lf 138550679928886) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115691323553) (lf 140202699612319) (lf 3522835))) (node (node (node (lf 79791760533807327459983364) (lf 3440993) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433647) (lf 1486230763086635074) (lf 1941613)) (node (node (lf 47832447049751) (lf 2031749) (lf 47832447049751) (lf 47832447049751)) (lf 35737953558569) (lf 8855378520966094717072) (lf 13577312605488242360368)) (node (node (lf 2080595991) (lf 116558433779736) (lf 2080595991) (lf 2080595991)) (lf 7084401006900703232156) (lf 122610379350171) (lf 141304359002353)) (node (node (lf 127005875314855) (lf 117660629778496) (lf 127005875314855) (lf 127005875314855)) (lf 1450199766641705027) (lf 141302345474209) (lf 3457321))) (node (node (node (lf 1679533) (lf 3391851) (lf 1679533) (lf 1679533)) (lf 16040583343) (lf 6241787981) (lf 132507057873069)) (node (node (lf 84628054252200188107210772) (lf 13422878792) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136902151184565) (lf 1761367) (lf 2072825)) (node (node (lf 53328528793625) (lf 14631108648) (lf 53328528793625) (lf 53328528793625)) (lf 96114251527134608856825886) (lf 139103322218715) (lf 141303419248833)) (node (node (lf 128104447402149) (lf 16644636744) (lf 128104447402149) (lf 128104447402149)) (lf 954875284410613892) (lf 13208364209916567142438) (lf 3506487)))) (node (node (node (node (lf 1204359) (lf 3490115) (lf 1204359) (lf 1204359)) (node (lf 129204227498147) (lf 15705260138) (lf 129204227498147) (lf 129204227498147)) (lf 7896134315035445444742) (lf 7584161833)) (node (node (lf 1319057) (lf 3383707) (lf 1319057) (lf 1319057)) (lf 8855301943827497287824) (lf 7449731143) (lf 69826438291503)) (node (node (lf 102814874558611) (lf 12215001142) (lf 102814874558611) (lf 102814874558611)) (lf 103366643761306) (lf 48934106603545) (lf 1024059)) (node (node (lf 11476983971) (lf 139650057355316) (lf 11476983971) (lf 11476983971)) (lf 35738356228145) (lf 69825364418591) (lf 3178765))) (node (node (node (lf 1105927) (lf 3473749) (lf 1105927) (lf 1105927)) (node (lf 7315365933) (lf 131957099724906) (lf 7315365933) (lf 7315365933)) (lf 128106595147913) (lf 1117024664621220008)) (node (node (lf 99516071190675) (lf 12482723845) (lf 99516071190675) (lf 99516071190675)) (lf 1396149973036613654) (lf 62128917192781) (lf 140203773452463)) (node (node (lf 10537361557) (lf 16107315312) (lf 10537361557) (lf 10537361557)) (lf 106115557187757) (lf 136904298930389) (lf 1720444884026638398)) (node (node (lf 56628003282983) (lf 116560715481146) (lf 56628003282983) (lf 56628003282983)) (lf 106115557171361) (lf 9371954918370892693662) (lf 3424537))) (node (node (node (lf 7379382255801213173892) (lf 3375461) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228243495) (lf 120410282221763) (lf 62129722712109)) (node (node (lf 118207768879251) (lf 17046741118) (lf 118207768879251) (lf 118207768879251)) (lf 35737953542169) (lf 1744981) (lf 132507192074417)) (node (node (lf 6375858207) (lf 126454038577176) (lf 6375858207) (lf 6375858207)) (lf 35738356244535) (lf 999920078253801626) (lf 141304358969569)) (node (node (lf 127005875364007) (lf 128655746220096) (lf 127005875364007) (lf 127005875364007)) (lf 111063963566275) (lf 9445746397716005191840) (lf 3195179))) (node (node (node (lf 1302673) (lf 3375473) (lf 1302673) (lf 1302673)) (lf 62125695672361) (lf 14027432139) (lf 1135039063399415980)) (node (node (lf 88520954929301) (lf 1785863) (lf 88520954929301) (lf 88520954929301)) (lf 106115288604825) (lf 12617996333166656798742) (lf 2072757)) (node (node (lf 53330676293657) (lf 16644374568) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117051) (lf 121510733455517) (lf 9482770504547611443392)) (node (node (lf 128105521160357) (lf 14631469140) (lf 128105521160357) (lf 128105521160357)) (lf 47834058006599) (lf 131407277777063) (lf 3473723)))) (node (node (node (node (lf 1597587) (lf 3424585) (lf 1597587) (lf 1597587)) (node (lf 129205167055019) (lf 17047437438) (lf 129205167055019) (lf 129205167055019)) (lf 8486466157489704943750) (lf 132506789404841)) (node (node (lf 1812127763) (lf 3506559) (lf 1812127763) (lf 1812127763)) (lf 1387141674337476628) (lf 14966989007) (lf 132507192090799)) (node (node (lf 120407194820755) (lf 12886089792) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026797) (lf 53332287332425) (lf 2072701)) (node (node (lf 29140078370853) (lf 116560447045686) (lf 29140078370853) (lf 29140078370853)) (lf 11806208975238779502624) (lf 123710025195679) (lf 3293453))) (node (node (node (lf 581639) (lf 3408215) (lf 581639) (lf 581639)) (node (lf 15906218155) (lf 16644964464) (lf 15906218155) (lf 15906218155)) (lf 128107668971721) (lf 131407546245291)) (node (node (lf 7822230220957683957892) (lf 14228168788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465954168982) (lf 114912858317001) (lf 9372026984762365821102)) (node (node (lf 12684894365) (lf 16912621692) (lf 12684894365) (lf 12684894365)) (lf 103916399665309) (lf 136904298930377) (lf 140203773386943)) (node (node (lf 56628540137507) (lf 126456320278586) (lf 56628540137507) (lf 56628540137507)) (lf 7121298999747529801888) (lf 53332689952801) (lf 3162395))) (node (node (node (lf 9887797121271134814212) (lf 3506533) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879702695) (lf 129206509461699) (lf 8389533805)) (node (node (lf 118208171532435) (lf 11275395112) (lf 118208171532435) (lf 118208171532435)) (lf 101717107974297) (lf 1531274456747122708) (lf 141303419314353)) (node (node (lf 14966595743) (lf 138548666662936) (lf 14966595743) (lf 14966595743)) (lf 35738356211759) (lf 122060489179290) (lf 141304358772929)) (node (node (lf 8486322024707295297670) (lf 139650862661696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5167980613) (lf 7315431461) (lf 3424565))) (node (node (node (lf 1433735) (lf 3482023) (lf 1433735) (lf 1433735)) (lf 106114751783085) (lf 14027432133) (lf 1957999)) (node (node (lf 101715631349897) (lf 15704342535) (lf 101715631349897) (lf 101715631349897)) (lf 7084382990303170461848) (lf 1540282755446259734) (lf 17249018073)) (node (node (lf 106113677893785) (lf 102266661453876) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117023) (lf 139103322218653) (lf 3195139)) (node (node (lf 6789194545579406164104) (lf 131955623329876) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687948871) (lf 130857454854310) (lf 3350935)))) (node (node (node (node (lf 73733) (lf 3162443) (lf 73733) (lf 73733)) (node (lf 1053944579064430763) (lf 16644833376) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 99135754527527676485877768) (lf 136905372803273)) (node (node (lf 10403111059) (lf 1187845) (lf 10403111059) (lf 10403111059)) (lf 12148056213) (lf 16040714443) (lf 140203907735759)) (node (node (lf 1286173) (lf 14362484822) (lf 1286173) (lf 1286173)) (lf 35738221977645) (lf 136903762043093) (lf 17249050813)) (node (node (lf 99517145063587) (lf 126456051843126) (lf 99517145063587) (lf 99517145063587)) (lf 106115691421873) (lf 122610245099727) (lf 3244303))) (node (node (node (lf 1630343) (lf 3539287) (lf 1630343) (lf 1630343)) (node (lf 12684992677) (lf 17047683198) (lf 12684992677) (lf 12684992677)) (lf 8560262138234951729288) (lf 130857723322538)) (node (node (lf 47830836387863) (lf 15436128358) (lf 47830836387863) (lf 47830836387863)) (lf 1515577) (lf 132505178579145) (lf 62129856946225)) (node (node (lf 14832607389) (lf 100065759117336) (lf 14832607389) (lf 14832607389)) (lf 106115557138605) (lf 9150593986187843240136) (lf 1153061708313116862)) (node (node (lf 100616656707747) (lf 138550948364346) (lf 100616656707747) (lf 100616656707747)) (lf 9445602264933327044768) (lf 12986944728738332016672) (lf 3309863))) (node (node (node (lf 1286277) (lf 3424615) (lf 1286277) (lf 1286277)) (lf 12819226795) (lf 1053955576194228418) (lf 8389500973)) (node (node (lf 7895918115861830975622) (lf 12482723847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136902151184567) (lf 14564368581) (lf 8892402629997261095088)) (node (node (lf 12819095703) (lf 102265856147496) (lf 12819095703) (lf 12819095703)) (lf 69823350956063) (lf 53332555767837) (lf 141304224555201)) (node (node (lf 89464347826474012186542088) (lf 123158724870216) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 117111478853827) (lf 1603340847951675428) (lf 3359031))) (node (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (lf 132504104607919) (lf 15906480325) (lf 69826572574823)) (node (node (lf 7969822186296669536392) (lf 2031751) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11584834534455803985946) (lf 122060287959238) (lf 16711884985)) (node (node (lf 8265006124671624773776) (lf 117659824472116) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551866543) (lf 9298167940976408625308) (lf 3449251)) (node (node (lf 8560118009301034123400) (lf 14631485526) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007083520195) (lf 1908841) (lf 3473729))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19e42f14b8f8d8a19dc39d4b8d8332176a5c5c1990bb92e2630986e2970f2a9c4144b858126023420286190a4e11025c1c0a905312e060d885e496ff145c5bec4b10b751f8e43e87e296f7224c42fc87d10bd2de60cc8295155a2a925bbc0d5020120ae41e884d0fcd1df6415877d108a16f25bac3f107b213b453c84d48afb24cc02e80590dce24dc2bf857d0b2a2dce385893a96072c0c26b4b0183322c025b8c6eb12192dbe1ec891896db1bac4994b6b818213c25b4cb5f052d2d9e13986c496cb1424049808f0e9e14dc2e889190ab22d8e1ec84d496c316542e84b2d812202341718b2c96bf20d43e94b5d8cee1ce20b3c1670b7d2d6e0e685fc96b307342fd4b5788be1532401c45f0aad1e163c2880296ab117c2aa4a499492214a5a9c4b10d911f7e06087ab869e0aa2329c65307b617620b5c7df111e1eaa053c16b014e039a3c8c79100d92d4657d841a969f05a41ac8398969b02a426c4b4b862a0e523c7c78f00ad2cfe5a38b3e969316042e84b478dce24ca5a2c91d16871ba44994b4186de0ef259fc937167b1c344954b3b8152135a59cc3d90bb11dd655d85d88ee71dd43b94b3787e213b259ac0a9052d2cce1ec85d910aa1352598caad0bb5207e43f881e965f0f2c23883e6965b071c0ff4343868a0d0a595c69d039617da594c7390e7a0ddc54e4b0d881a2c32593c47d07cd2c9634e86e29647023c049891f124a148c2e94b2180b6017404986730dc92c7e168804301d92c7628084270a0d2c6e0a9815f077929ce2b98a728e831a843a04b1986e61cf258bc2ef02f2040258ac5390ba52c4e20185f495431a745504b118c2a17da587c1bd03f9206643b8818961b1a6c2fa4b0b87d617f2584c24b07312c1e0d585f6960b1a4c54d483990fa20e2581ca7909d920d64478834960309cc0f14aff954e213a3fac7a110da1fd257ec3f10bc52bee42d888f10252b7656e84dc95f320ac44288448eff1dfc40b4af78792104257ac11b06211f2e3c287ca8f8b21f43e24af394921f5a578ca4910592bbe33f85e295db19fc30085e495d70da415b4ae9838e17da573c8510f852b962d48ae38d5a1ce2570c4050be92b7e131808095bb20b42e0877f8efe211a56dc7d50ff51fc63f8832a8fab22143ea4ad98b221402428c88510a12b5e53187c095ab21343d94ad38b321cf2568c7df111e1fe23dbc87f0f6d2b3e0b18388959b16842a84acb8cae18042ed4ac985be0ada3e3c33906150086012802109b11e063c087c6958f167c22c8556958b0ccc1854883910a220a561ca630fa52b0617182b8957f116c2ab47dd8f0a1f721a1c34300d11e0e3c18830957b1df442885dc9577136442ac85510ee20ba55cc299156f20c455ac84d0fb52ace40a8ab1910a20aa557c5dd155b2a243ec47eb8b42141a3dec87b0f791e1e3c387ea90371e0c40d449187ee13b424885e295570c7414a4aa98fa62a9e447885a954b0f642ee4a9d89462a72551c2190c892a8634d8080953f1a443224a9d84ce020254dc74d0e712a6623a8554952f0b043008273036206642f281dd10b6223c3e04a5184120c32180c30114a2286a54ac69f15271d1c39c4a518e1a29445104a8f818e0314546486190ee2182546c1b703721dde3bb800694db0c1c2ab479d870216ac3a14301860229b43ce8a8d151e2882546c79d14da085c10c8211124a23cc45e870b1446282c22d845908a6006c0408069151a046c1c08a91827e0c2a547c211124a22f423980690ae6282a180ca6d0f3a085c10c892511e622f41808a0b08b6116400d808102360c2c0b18550951b1e7453682170432249447988bd0e16288c505845b1502006c545c11b0aa129be1b6830a860329b43ce863b042e2494479830114de288c3a18a8114152a263c08854950f03041544a7d83620a9a53cca7d10691e7653682170422249447988bd14f21e74511870b1442282c08c811301022964034863d0ae212942a6479d94f229b410b8211124a23cc45e8a0b0232044c540879d00d21534542c4810c7929e653c855714152a0e38e873894f329b410b82111416249447988bd0aaa2a04511870b144229e42b980689503169c2d2808094ff1df43ea829694fb1e1c4144a65800e066c5324a798ae21552539c57100d129b6479892514e6288c53c879d0c8a29b45058459010229ee1bf831094f329cc5118a6d07020c4253bc33d14b129ce5368925117a1c2c5108a73061e29be3858a21067a29ba539c64314b20cf41874a6d924a23cc45e8a6d0262282c08c8a710f3a288c3858a6f144229643214a718c7e1914121847500d129b653688bd11e62494184815b14e218fc322847514e6006c505811308b201a4040824114eb098c0c84a7388b6282a538c15b124a23cc45e826701021aa424f8a230c861c2c5108a0b02262962537c925117a1c2c5108a0b0676114c0344a6d8236282a3cec6ab0d5202023c8c79d0ef3015c3bc879094d719e42f247738ee6001a534c45b0c85299e0038a6580ae1dcc43f878e94c7223c3ef4a618e8a1ce252fc237061129763a2873a94b71e1c1f8885b0bc52966335866900d1295e22c8a558b4a1532529c32d061529463738a1e949f11541e74a4d8e3a1cf23bbc06d0eee22043ce4a4b8f3a01b2524c77f110d291e1e5863c948b28a43008a36948727e4502850b143d) (q (ReplayFast.packedGroup 6 0x105601f8414882300fc20843e5805a0f92028c03900a1133604984cc898b024c26244c981261322263c093098d02de01480b685170244145428981220a22147c091051d05ee047817a8303023c0c0404d80720132027c039009d05f6047817c953b00fc54e40dd8076037206fc03b01bd075601e81d483a300f40e840e18076038205cc02901710a36048828c835300ac0d4417f811e05fa0ebc03d03ad074e01e81d287cf00b41f343e3805a0f8a1f4c02d07d1069e01581a6834b00ac0d241a38056068a608c08f182130b60148c2c97b711c45ed4b2f805a2cba624c52309fd310e118828c988305bc1678394984704fc2bf8c1b80ce0d2a60bc04b02010eb61d689fb0dce27e25fcc4590c790eb61d6836f17f12ffe25284970dc52ff636e84990dc92a8622c854c95031164352863c8f671164253466f858a2a1a1d6c66f150227641d682870c1a27da1d6c9f917fa2a044ec87b313e60eb433785ff11d6247445b82f107720efc375832f0c1a27dc550815102e6308a5feca8113b219bc3068c408b93012c08143ad8cde305c1d689d90f6627cc4fc89d90bfe247417887090bea18344fb82870dba1b8c1df85c9092a2fb23d9c6030cdd0eb660b866f0bfe2ffc4cb8bfd065a25f43d98287075a312439d89fd13f230643848c2f13da142429b89470bee17d44f881ab07d6310a3d9cc1713f20bc460c87b297fb19bc2ff88eb123a22dc60d828717fa312260dcc17183531264fb866f0c0227ca623c6390aa9311608c830a8faf21f43eb4bfd8bee07145fe4867910a219a621c58509e91ece4f68c2f0f65306e60d83b8988327dc3b189f897fb17dc2fa8c2708060ffc5fe4c3f82ba0c2a337c66f13f130f6332866700d130ee10883088f371e6c0364c398b2a1cf261bc581095216fa61ac6930e7530ce1298251054d2ff60408bfd06151e5e02b88430f2d2ff608a801a97d7172437248758dba11ec371466f8dce27ec3378bf890b721d443b88488cdf2ff433789ed05e22a044ec88eb0e761cf4252885b13ee0a1c5f5886f82ae0efa42dc73b0dce27ec42d89f30d461c344fa485b87e21b9c4fd86570e761cf433b85e310b6223c43786c3096227c42ca89ee89eb030416282ab105613d2618c883106d308e027831118560802337c6e713f62fe45fe866e95032a0460dc2f113f1301e10b8308980b0c4c1844a81980a27e413d8c1711d6247437389fb0e162a044fe4c05980e30c460b89f90f672ffc4cb894707720cb44be82c5077e059419783130182247445b8625180a1c2461185370082304407583110f6630ac42681f90fce306a618cc17185e27e2540ca810e7930be312853d0e1130b604e812f016d30ae0c681a69853012c07c4c27831e0c22612c04b0a7a0402540ca8113dd308e10081ff032606ac14a8ac3055530861558193035607e2602c8b7180a1bac4a3804b040207fc0c581a7047e08cc1844c1f8d461d0a60ec6770e85306e0d582aa8feb06dc2f243678d021a0c03687f506cd306631285270e11305e5fe89f8982b08641844c07980e27e2337c66f0e79304e2d08742980f27b43128527180d303e1f58c0e98230544096817c981f12a421d4bff85b62bac15a89f9123a23ac0e18bff181b27f43738c0b8e1627ea604c6c3172f2e5c42d4c0797fa1c22602c5090a2614544f889d918071d94600c6250e112ffe3a8873b0e7a12940b0808094e30c44184813114e119be2d089ee8cdb19b4033866e902321fc4084bfd8eb21d445fdc9fb17f31c2c4fe4bf7838e0ad25fac1cd057919c603280630ce12fce060851509e52fc6207849509461b7a2bbc5750aee01a20f6c1ef03da110a243c5830b7e121c276434780ca019c1a34bef8a1613525f6c47b09892fae34986a1167e02025f4c34f054d2b7e01e8ade97cf1a841bf873a97cb09f435086e297c723c40404be1870a16ac39e4bdd83322f745c64bdf91fe0202573cae703bd1e6e43f879a97bb2ab414a4bdb8796117a57fc5e315fe17625ecc699125d2f462be89329797135442a85dc978f0df415e4b73976e13b25b2c60107b2106c55984d481cb039426b4b2384e61b2252dc6010bb115f65918bc7124e15f402c805d0dce1ba449b857f16e61ba448e8093011e1d3c2e98739167e14dc5b286770d262464414892f0c1a296a5e3c05900ba2f1c3738bca978f15f45e88923178e24ec2b38bd78e1624da416c87d10592f1e3a78bc697ab21542ec4bd38dd224725e8c92b0dce1c3449b4bcd84e6183c3624a499492176a429c87d10a52c8e49986e716451ebe43e87ae964724dc499857d179a16c45918bcf8e9e2dca5e6c93300b201745e5c6e90afd2f263028b8a902f21f440b47e9900a1fa2401c017013e200a5e3c6a30e712f1632b8b3897870f6426e4bc185de0eda5dfc09f06152ef60cc829897771d1c34c8738977313b42f18bb790c220ea5bec51116f92ed604980910c8e194436f869112552ece33b863c97630fac2764baf90ee21d25d6c3f1156b12c420d483190622ad414b4bab8c92176a5d4c0c105922dac1ad8ba790560aa25d2c2a9151e0a9a3cfc79f00d92e8e3a58b18909721344254ba1802e046c4014b9f8cae17622becb430af92e763a88091011e0dcc16f83be97370df439d4b9992561a4c3704b97911e21ba5cac6b90c792e4e30d890a9723) (ReplayFast.packedGroup 6 0x34464928011001e21f2687c5510aae04fc239806894cb0654532414f806e1de40a74d0d82b203720a7c48d029e292a685c2a9049e0aaa0e3c1c705c607f2491c011002600ea45dc179020515de34885f6844b159c49188bb0aed081e14286e0830f061c11282068f6f1ed441f40978f6e025a59ac2cf1669342621183c907c5341e3078bab83322eaa682c6bf03b9022e04580890d8d00ce01b803309e5340e3cd8789006134062b385910b9d33fe02b882699fb19242ec4cfb8c5e17d267cc2cd13a533de18a8c9081cb20e441680e509e133d632c86c899e70b4c0b7839899e3196c3624cef879611c41f14ced87e2106a675c78d0f253396672841a99d305b409485bc99cf220c3f04af395e60a5a637c08b18dd339641a881299770b3c65d4ce38c322b82670c7d910c2232a642c31519091eee3dd854c99bf157c66ec0ab09ad31f625785ba82e316f42dd814502e212bc63e4c41862a310220ec04308391eee0ae85548f2b05c43ca87ba99b716fc23385bc99b3072415a4cd79936292a66ac71d0aa1334e18c816f0729051e486800f0026004442141078aba27ba04bc147012e041a668c011101d333e008887a999b0a143724ccb81aa03fa65cccb905fa2dd2664c52b1929331e05284d6998b187c3844cc38b0a13c265cccb919831c4c5204cbf993621aa5b1c7db15aa1e0c3ec88190152146402183d916c62c7c2dc842087a71e6c525879f000e1e3c64d83d2997b063c10d4cb98e2632e265dc315196132e63738a3e996f275c1a789a884a320c426b424b849609440ee4cb58f36292c3c78c9b07b613721e9c3d309a932ce28584d68bbf0f642ef4cb18152310456d8296995f083c31f4cad862a05a41ca431b863632ae05582969953055c1de4ca78026003c01e4ca580861082651c659095e1b0a650c1990bbd327e24e8bda993b1a442fa4c9b8abe156c3bc4ac39586239255cc0a9157221aa64cc6e71425324e2ad8c92992f1844552486b8a322cea330c66100ae21aa64ac0d50a0106b60d781ad0eed324e25685ba992309cc1c94c8f81aa0ada646c1970529322e51784b113c5277e64589f10a1a277a645c50b0a222762644c2c7054d321e1f88bb8990b09cc166839299070d841544c818c9e1de263fc08b010e16fa5f1c92317c5235e13988d698fb1dec3dd4c7b8dce285263cc55b07b61352472c31511c931de50b8a0b0b0a27fa63ac20b0c8131ce24b84a1088131c610c8a7098df12bc255879098db0984132819098d7072c2fe4c69987a18f2633c07f093a191446e821a98cb18542fa4c638e1e1c344dc4c61894212741e74c5f807e00ec2814c5d892e132a62dc4a1082d31663868a0e98af03742814c558ca228d2629c15d0239314632885d8989f195c3288a2e989b129435c8c4380f616ba615c07900ea16ba5eec6cb0da618f25bac70f15df1c2c4e04ac582c2037a483c4f110560aaa481c16101c1013e046804e91ff252c060899a91f7036415b48f98e1e26ca47ac28b047a23ce118863e89cb00a401684e491e3019408e48ed807e00f42fe48eb8c7a237433a41a3831a068a473c1991555239616681990529238622d83ce91bb18f411b864491b705bc169839a834708cc0d148d7869e0b1c0d882a711ab2b441c948d38c0a2f72468c50d16e9232e3008aee8037230c00d48a391722342447c8b7111d22164598884910322b4440487f919621fa43ec8bd10f921ee463887a90ef233c43b486d918221b2426c8b51099210e4558842907b229441e4821917e2082407c8a7101d2036458880c901722ec405489d86d22b12040c8a30101202645188088fef22843fb4039804e00e2017c89b005d02160158c2a80a30954621404f804e0142026c02700990126013804e806302140184045810a0112023c085009100c60188046808b00c4022404980620122040c89d0101004e009808080230044040400f801e020200dc8fb00352346476801a911f23ac00d488591ca006a440c8dd003521fe481801a90fb23cc00d487b91fe006a43bc907003521b647c801a909b239c00d484391b6006a41ec8d50035208647a801a901f235c00d480d91c2006a405c8f100352026469801a8fef234400d407780ee006a03ac075003500fe01f801a807b00f400d40398072006a017c02f003501e603c801a807700ec00d40578fee015a036c84300d91e5643687948ef721b43bd400790f6001a3c6c87b0f19201644088208f9f22043e747cd90fe1f323d2c87d0f491e9e44287a68133221404c47ed910a1fb23d0c88f0f411e6640287988f6b20143da47a3909a1e8a403c84d10790f1e43b880d078d1e9e40483c68f4b202c1e347a3901e0f1a3d0c807078d02663d280988f331e9c04c406d8f4601b23cac7a100d9015e3cc80568f271e4c02b477b8f2a015a003c77b000d0d9e33f836696f318445bc4c4b8c062cca547c033151d2a3601a8a8c97e300fc5f84bc58c0e2f12594c03f1651029e16780a6964302445904c2f85ea30ba612c2f518492e363028b8c82e3021c0b840c9806603220ddc03503750fe601b83f88967022c2594047803e011a022c01f008912d604584b48093007c0244c2b846630aa621c09118852fb60498bec95ef00fc57b4b2d8c362cb2593c02d164d132e04984ca882f00fc20b440f807e103a209c03f0825))) (q (q (ReplayFast.packedGroup 6 0x36d46ca8009001a002c6b4880d1922111c148890302b2367439e4d959b3e1f9c4038447052236ac004800d001635a44068d751a76324445c8d2b114a00a401380e101f603e4284853d0e0a22d439d873d1afe16046ca4d9f888e0a446d58009001a002c6b4880d1aea34ec69588a50052009c6cf8db581f61bfc07c4d9f9aea002464888b90522111c030805f01c2240c0af8d9f1b6a1cf269dc06100be05fc0aa81511b6e34ea6ddc8ad1b5634ac452844711660b0402f8029004e0aa405d8dbb01f5323618f8c8c9b7b0dfc1844227863e0a5411383928f3302943cc4dbb82ca05fc0aa8db982a22d2a6b4c8c7001a002c00486e70e1e21fa648cd2b114a003400580091ad232426cec06100be0034005800906160d2c3a2887a9697111c45988ad058200340058009072a2d2c1898d9c9923111c69588a51b563244069805f004e00a407d8d390a013246006800b001221ec64888cf1a7b003400580090dce369a648c00d0016002469e8c909b6f0c2c6dac7450695369610b83109b4313f421d4ceb99d60112648cda5088e36ac02f817f1a5622941488061001a002c004887f069636846488d698a5621ea648c4471b5634ac4528029004e003400580091ad203ec05d887b088e22cc1918d2b114a22b4160800d0016002417a880f0e1a0aa443687e3160a1ff4648801a9aff1ab46bf4da1888e22cc4568061001a002c004834d069e20341848da10e8536ce3a788c69b63097431f4daf842e19126d6c267071136ae6ba86e71b5529ee10b8a7a9b5735d46d488cf0e9e0034005800910fe1c3c386880d10da202c2ca87390e7a1aa43558381010136a6006800b001236946d3c70b10fd36963738d7486b30b041ac80c7055132ae1908caa9b4716341f784ec96970b041a78b4a9b43098404086a90439367e45684e7088e22cc160800d0016002405d80e102b20aa40af834f1b3b0c2c4064d75801a002c004887a908300b401386231ae915863bd88410ac1357e0148027001203fc081815301c134ae004800b001a21ec456844711660b04006800b001234ac45e86e710fe354459dc3230152157428c8250906302a42878831167534ae4568d5f1172030422388b30582003400580090dce1ba443f88b7064602a42878d2b16d20a5c2c087d30fb6298c3c18ad505522cec073835b0ab20594467874f0b9d357e071800d0016002429186e9116e36742ac8d5f1015367622388b30012002c00686e710fe0c8c45682c101520a5c3ed87d70f06221c006800b00122f0c4268d9b1186148630f85209b37195c38c4bc38a362f0a223c00d0016002446384471b312d8e0548b629b1703a40b582aa888f111c6b04d6f8a76362a662c7631989325e0cc8c968fe718846b7477783a217da290c02d004e130c290844286570cac3bd87f287db0fb43bb4d998dce21fa6c5c2f3117534ae006800b0012148c29d8537117220f445a83d91a55230646088aa9aa703040548d229aa31ba444748bb8052009c45d48c1801a002c00486eb10f5111e006800b0012354c6a88009001600344608d8b0e750f161e284469aa30dd41bb8d510101354e4608d529b2f0e8c2e74d95966e20826c9c0c709e13646184863f0626191c38c4d53801600240068d8b0e712306006800b001223046a9887a9adb04646b685569b1f04642a84d6d8c760c426a9c377001a002c00487511aa523066b682610d562304006800b00121c3438a887f1b1220326c6c88f0dd221ea6c5c75110f536261b78d8786660c226c2c36f0e7935b60408009093e129402f88c70ea21cf46b6836f023935b6006800b001235b26c1c25b051532b61a98cac8d0b1d2c59444678d0a163439741238732048c1c9412b8e921ce2092c46508ce1352090c12b072a049409084d6825704ac09384d69b0314a42804d7f8d5e02026bec1c306e20aea6bdc2170c7d35e6004800b001a202a6bbc35b054d354e6a9873c9adf009c0158d6e9aeb130c2214d738b3a020269dcd391a7605fa6b8cccb114535be14382009adb155c4054d6b8d421a7c0404d6980be00a4013810301fe034c0bf4b6383322d8c14c4d6780c2009c01581fd0402095c1464d65801a002c00486130c4220845e4880e9ac71d3c6b0c70b119d332e01480271995357e2c885511a1a2b626aec1b10bd1356e1f88b9096d3143c0548b6916d52ea62878ba89a2f066430782731a2e1ff41c94d59820603fc0a9817e9aaf142c3bec16f0efa2cea6aac3d903322f2a6a9c5a7101535462d2880a9a9f18642074d4d86de352e3a8873c9a932df4423883909d9351e32b801a9a8b0f6c1ea8a6694f3142c5b58a7910d5350e24e85549a8300a4013817301a203e269fc15b070d34f62d0880a9a77055439e4d3982ae05fa32fc65f064a1c6269bc19b0bb534d603280630ce5182e2798bb70bd10ab60d880c107e2182c0218bf3107620fc3c087b50fd207840758391055934ce30f84429a630fd41fb87769a5f02a455884d89a5b044c2aa4d2b8a1e02a441884d89a530f2420b4d2789861752692c50f1675348e1548a7f94fe1f82690c30b046a0c421b3c601171a234c0d8884f06462a9c53185e505560a9c0a58366849b0c6446b4189849a06241024d1f8332345a68ec60f0cf6176468dcbcd1a3321444384d1790a6176a68ac37d0611344e38783011369) (ReplayFast.packedGroup 6 0x215c3c18b8f09a9071e45e800b001200340e387f31042006c2588dbb07b2002c004800d0dd6210c42b87831036106c1f888a3199620f405484dd171f15746cc4b8b8016002400686eb108622d46b7883d0dd222dc1ec80a915760034004800b0dd6210c37488b707b2359400d8c97114e071c6dd8820805722d4014800d0016002446386eb108600ac40786110dd222dc1ec8b8f117a35bc41e80a9171613625c7c0290dd222dc1ec800900160034373887f0dd6210c015880f033218442ae8bca971720bc5448b8a80570fb4013800d0016002401581c70fe60804410801b04d6180c3ac86e70dd221fc45b86570e162f14467885106e621c45c74d3b87da0dec1bc808099db12a426188b507b233b25cdc3ed001a002c00480bb01aa34ec41e480182de039a014c00d0012002c43d800d001600246cc8029117a35843a780f10e1e22c2078c3ed06fa1cec15a873d04ca2002014c00b00120034375884307da352c45b88b30052009c2d88d3d119e36ac4528ccb1ab214f407888b9116a03e41ec80d10dce21fc191855d17de20b44438d9b0e1e230c406874d1ad62e6a6d5c00b0012003437588431a9622dc45981e91b1b2cec6cc4d7f958a1cf26bac3ed069a0df465d88b09ab3017c01480271ab1352e3748d749a831d1c39e40f187da017c078817f02aa0ada0f4c00d001600240f48d8c8eb3003400580090eb21d446b0887e9997332c1f641e9857e0fb4006800b0012231c37588431a8221740f488cf1a9620f416882cf114e22140e387f31042006c57681ab056a1c4c1b4880c9a9707a44678d4110ba20dc46383ed1a9636ac6bf4ccb8a56332a6d5c3690e2622c26bfc00b0012003415f86eb10860fb402f8029004e22cc16688a71b9636aa6a5c00b0012003415f86eb10860fb415b82b5017603540d588b9198622f46b788b3059a229c0e388211b8a2bb431088c283d3350441b800b0012003415f88c70dd6210c0f488b3059a0b3c45388a5038e20846df8d4b1afe18944264dbf87da017c0148027070a36ac15980f91b9203fa6d5c061004e00ac0fb81fd0c4236aa6bfc60307da0adc15a80bb01aa06ac45c83f10c1507a66a08837057e231c1f683730ea20adc05d81e901aa370c45c41e987da0afc1b982b5056e1d440058009001a1bac421805f107a0b4445381c31a9607a41df815301be05f404085a91892128c39f4d418016002400682bf118e1bac42183ed1b52233c6df888506e61d4415b8d41107a0b444538dcf02c21cf26a0c3ed057e002c00680091b7e22141b982b50ea235046e7873b1a57002c6bf8d2a9ba30fb46a08373056e1d44030870901e21cec1df8d6b1b05373e1f682bf001600340048dbf110a0dcc15a875103861cf439d84a5010136fe558800b0012003415f86eb10860b3416788a7114a36fc6498709185e1b9c29d88b510fe22f41ec8dcd8aba13526e5c2b301f203fc0aa8dc98a7605fa6e3c4590d2a18f26e2c02d004e00340058009198613cc45e83eb07e2213429b843e9a970afc1f682b70176352c45c8dc319271d346494d4b87da0afc15a81c3056e002c004800d0dd6210c06a80db107a020416785a91a9622126e1c4f11b83160439e4dbf801a002400581c7104221443108625003622d46ddcbc51b31071e1f680270056186c0e34db98a9a36de252863c9b231aac12e8d909b6b1aa42d287429b5709641464d9f8e861b2c39e452581aa149456c4d9586fa1d0a6b9c17b0ba535a61c987851065357e13181d29a7705bc05480e69a5709940e94c938ea2359a648c1ab05792d2e0e982bc849f093c5a54c33830a0a525a5c24907252d26377887e87db0034005800907da21ea584c6c1073522b60b28b489003166c6b944478a1e2daa1f6c3ed0dd622aa1f6c447116622b469d88cf06b60fb4584880111321e146dd480187da34ac4528027005222b464888b9088e22cc1608d3b119e0d6c58482a9017603ec0b283591abe36ac45e85851142226c006800b003a0024397870b186636ec43f87fd10021bb43eb8839109622dc28588c7090e16f417a8a4b101e323464d4b0987da365464888b91b5622f469d88cf0b0a111c45988ad06b634ac452805f0052009c006800b00121f9c3f1870b100e1ff443f86ed116e142c27880bb1b3e03ea1f6cc91117236ac45e8d3b119e161422388b3115a0d6c69588a50582228444d8029004e00742848d69118e14d429e88b7116a0fb43f087e70fc62ac43ea880710961ff4449812109e2368c64982270e5e02ec063877901f2292c0b28b0887db22b46d58d2b114a111c4598d691a76233c6ca835b0582017c0148027055202ec07c816502fe05441f688990f0a2d2a1f6c4471b56017c6b480291a56229401388ad192222e445982c11a76233c1ad82a9017603e40bf815102ca03141538359117a231c29e88b50a1236542c288a111360034005801d00121c4c397880d18660c2c5a583130ffa1f5c41c82951b4613b40c283ec9b3f05946dc817e9b2b367c0aa8d2b114a009c014815f1b29367e2238dab192234ac452805f0052009c004817f01c2365607d80f91ad31bfc6ba4d3b992236ac69588a50522111c0148027001a002c0048d69101a35d469d8d95070203846da4d9d89621b1a6cac447052236ac004800d001635a44068d751a7634ac4528029004e)) (q (ReplayFast.packedGroup 6 0x1e201ec009007922ae0048c5e807f002401f48a7801223b2452c00914e122860048c3c868700241a1489b801229ca034c00900d121060048a588f87002453b4759815205bc03080ed197e1e2c023470797c6024c0478b608a6304fc099830c86cf0b0c1b3452f8a6603ea292c1310239148632b85da89d708cc10d44e5826a0ef2246c58f06be1cba20ec5850b750fb6191871884970f6c1ea8a64835f13cc24684f081e306bc12585e4805313c445680e6804f065414c401d85b60aea006c0a9004d002e31087088013230400e8509001a002c0048029057e231c1f688a50dd222dc27280f1109a22f445d88b3059a229c42086251acd0fb61f688b9118e003400580090a1e35421f6c8c7057e1424006800b00121ba466588b7107a139407882d1059e213445e88a718062212014c00d0016002443d841d003a14241f6800d0016002407888bd0052229c17184e5109a21043128d670eb21c22078c3ed001a002c00485190a16229445182e5199500a6006800b001200a4373887f1ac61c2c467870f01e22032272c50907da003400580090a3614346b888a48053107400e83ed001a002c00482e505be20f4459851b0a1e02a442688a30a421394410401d87da003400580090052007464888a489531a9c6bd41e98d461cea074c7470e750076006800b001200a41f688ab00120034005801d01d102060ac80de805b183c68f401d80520fb4006800b001200745c58884803b0e2c054829101c600a40f4800d0016002427581d903320bec00e88330fba0a741918d98803b02a400e84d8804f0f6455d8c96803b13ac1c580290522038c0ec82fb0dfe02a40f484eb0332007445f838b00520a4407181d905f60034004800b07b2213430c808110e21f0c0168027088612a429288c30986363445e45258332007445f81e904e6183c36381dd0cee2c1a290c619005a009c2028527087d13ae453800d001600241f684eb0051007601483ed001a002c004801d09d70b8c43d4061863e066c14e405f8822141a00ec00d0016002443d80611172107402f88bd001a002c004880f171e22cc01481e907da0b641728843107a02a40b78b490f5a20dc4228b1f109a0074275855d0b0a21fc4678d750e8a3702275c029005a009c27685bf07d612a421d87070879007603088b9001a002400583ed00520b9441e841d05b2210c05481e900be22f45c788b302de203c5a487ad01ce02f405f860510ba20dc24881991142226c00e8d57179613ac1ea81ad0bd11076006800b001203a66a5888e80bf00340058009101600340058009171e00a41f680e9116e3244006800b001200a41f68c1d001a0024005883d00c222e44078b8f005207a442182fb01522d2440a841d109a14dc02f441d8c0a0fc41ec841c80bf07a45c788b3001a002c004880f108620f40548b4910e2205401482fb00c222e430285e10a42006c139805f09521b1c36486770cfe195c467887f0b2a298202fc05f005a009c006844308761c0c20b8c5b00fa35ca290c02d004e33b469944e5833218140168027001a002c00486e70dfe21fc191829d0fb22a245c68aa50cae213446184c31a6503a62b184e50a5e14c437882fa80c30034005800900520fb40f48b8f1af2018446788b1117a16442928c1d001a0024005883d101e210c17d86e90a4622dc28084ff015202ec1f58b490f5a217407488cb0086230c290884c9163018446783ed001a002c004880f171e22cc01481e9005a009c458867f118622d442188c705ca1ba441e88b702de02a45a487ad108a2e6c58f884d0a4e140461b8d32916b00a41f6800d0016002460e48b180520fb4006800b001230744588d79116a167c69d8b8f001a002c004802903d20fb45a58c9185ca21ea45ac8b107da00340058009101e181401481e9192234ec1588507080222d446382d905ca1ba4421883d16c622da648c3ed001a002c0048b8f0bc200a40f48c9100fe074c15e80d51a5532462f083ed001a002c0048b8f005207a46488d2b983a2d2a648c3ed001a035464a85070a5210425a5c00b0012003442183ed101e1814459883d05f61ba445b80a916921eb442e8b9b192217925a4c19901031f5414c40619af222c41f6800d001600244078b8f116617840f4806106fa16845a5873d0e8619dc6b58d2b00360af406a883d1b6622f469e8b490626345413080811b6a087269ec00d001600243ff8baf179a231c32b874510fd22c66bc83ed001a002c004880f005222c4455c8ab183b0b6443d4b49801a002c004880f02de236c1ca8273069a230c5a58d6b0e8522c645881e90c0a2e3c45988e5118e0034004800b16921ba445b8b79109a149c01487d910c2307438988ce983b0fb42d084ff0a020fac1588c1d0bc52d2618a88ab001a002c00483191691324e18a88d296970fb4005807b01b62d2a5c7c00d0016002401483ed17170b7c43d402b81b60af2014c029001a002c004802b1b52233c5c5887b00160fb41b982b50ea22e3c30c81d304ca1cea5c7c75107da0dcc15b80091ba21c242938d7e97170fb40148da9119e0dcc15b802b0012231c3128c93185e30646bf41c7838e074a015c00d00160024015887a8fe704742a844dd843618fa0e3c2651b6100ae01588b50052003400580091716354445e800b0012003437588430bfe0f640e3880f192e) (ReplayFast.packedGroup 6 0x177e0168011001e004c442458f962615f2040c09f010115f6016800f002600444534535934e1b9c4d24521805a2b7a20fc01111690f5e4fd8a411986281a1b3c55d17dd0b4e191814f85820a52039c4b10c0e19e46048d5a80e30df415a406f81aa0b5c15c405d8d06335a02dc017023901661ad84ae805b24cc37489330dd62f3c49d893300ba1d1449b857d124a24742ae874d125e0b4c3a88917029e016c484807100de01cc0a3805907da0bd4443802d121501765e7893b12660d9c2c78927168e017430f8919126e053c2be8925168630ac48e436792661ba45a38937125e24cc169807300e201bc5b68147029e016c484857d124a247402c855d05e60bd448b890b07da06643078a4885a7053c499805b121215f449285090a6a14f448e89190aba1834599414f92660b4c0a78cfe85a724cc5e7893b0e8a1d34634893684a7086431f41e1956213520edc1bf056902461748533016a172202dc05b062602445a38937179e24ec499870f12262d0465f891680b702445a38937029e15f4492805b151224cc44487190aba2f4a0a7cbcf1276195c5cc892e8127195c1b34091979e24ec0488745126502465e7893b0afa2494038806f00e624dc4998751122e1bac0a382cf16762f4a047c54b06150236349875501070dbc39d405b96862d1c48e805b125e2f3c49d893712661d345cc805d0bfe187c5b785d880bb2f3c49d809301221b8c3498b2080b72d0c5a3893700b6249c30085210326195c2be892501220234038806f00e624746158919010624cc37586ff00ba051c1008b8d1215020e2be8925168e24dc02d89270c02195c61589190bb20f442908093011a110c499805d80e201bc03986250dd6325c485405b92662dc42be89251686247428c805b1232076c5e7893b167e1a8c4998b850c32247c2fa805d12162cb4487890d01820aac4158d6680bb2f3c49d8b3f0d46016c48c89330c3217d41f58b85123e2d0c48e82d1033202a42be89250a320a6455c87d30aba20d449b84ed0b02298202dc1db17a22f3c49d805b00ba10642ef8b11125e24cc04789170106242c30d8b47126e19d459e807100b601cc02e86a30c7e18f42fb85f5079a070465e840f1012117408d8acc810715f4492816f09621474041889f05a6010c1398d6303c21f243c087c515aa206c3ff887301da329420f88db19e61b24363812707ae08bc129814e811f24cc588892f0bbe076c5e7893b173a243c4868b931216010c4738b9312162f3c49d87510122023c038806f00e607a41df892b05ce051c0cc8ae71755239e4998b9312162f3c49d8b9d121e24342ef81db069a0dbc4898b4511cd2e4e048808d00b6186c1788d3b1abe0802473c8e716e12d163e98a63054d2c465e7893b0b1e24ca2efcbcf12761834499892f0b1f1d342c741db979e24ec0d58b111232076c2ff860d17b217da0edc1ab168a17dc0ed86131265076e499892f172621cc2be89251622246425881ab168a17f41f585f70a3a186c4858043083e205442881db176a33fa0edc1ab0bee186c485857d124a246425886c903b6177c5e94b938afa24945888919096206ac5a285fd07d617dc28e8817083e010c5c98932968b2f3c49d8b11123215f449286770d321a8c497892b09621924361887310a62aec5a248e78afa24944738b63199624da6b3c3eb080a13cc48f490d858a2db44864b11835624cc5e7893b0c3217dc3518b3e95af1a6458841df85562b5c0ef4d6596f61cba6b1c61100860b4c0b78273096216fc42388490f8a205c5d781e3194a175c5a94d6181be2d2a694cd331a5211026afc6eb034d35660d481909a970b3c59d4bb58cae24bc3098bb49987142c6614d438cb61e3a69ec2c70c0a06c42f288650fd235da69dc091011a08040c581fe9a5708040ff818b034d343e1e6841099ff1b9c49b478b99361e2a02cc08f011a01640818101013602da45cc26d117133b6323863c9713028c07c458f8126024434c8b888afb24cc5e7893b0b1e01c403780730af932fe1918b7097af0b24054832314fe32fa5e7cb4717ad163e5a38937179e24ca05fc0bf0b1e13c2665c6ed123932fe1ad8a86994f116c2a64c978332051a584cb090b7d08ae115839283d70af40f582b69923046c1874c718ca2176a634c657125d317e67f84b49577183455d4c3d8236155261bc4b107b21b0c68c85d89857157428b8c4a9733024c04886470ca22e625a0c091011e2d0260ec2c311a51c1e42888368afb15f43834c03984e0742343c3630d0e1cba5cdc1030202026c0704b8f888234a42214b8b850e1b725b0c34510812cc63088199166223925a5c2b91abe0ada19bc2190c850cd619a833700d129d631a824114ea22925a4c37f0d561d0a59cc3310226050258fc541009a10f2583c515190d2aee3248b3894ef120409f806894e707142fb4a718b5629961bb873c94b31d2c491c6af06ea1cea440c90f0022003c009888091db27544df8be9134d233e1ff803e918f350c2a848c38a1602ac45f8af909ad230648480110026003c41e44af85820a9a20ec4af0ab6107245fc16d0abe16f245ec679130d22ee4ad898512ea26244bc88d712ed22e613887908013002468748b78012248a45ac009194d22ce0048c7080ef002403b48b1801230aa456c00918d101d600480748077002401d40798012)))) (q (q (q (ReplayFast.packedGroup 6 0x27a428589d50dd6263415b853505822b345198679152e28544b885a7030230944ab80c1015205bc5b587b701cd06060bf8181026a012c07f4acd8dce1ba44fd86eb131a28844ea8a390b020adc29a8b0713d20a9459f8adf150e26fc18a834f1976235c4ab8971184a012c0bf813501fd2a1e01682171149249e09d834a854b128424b849d087223ac23f863c82d71b9c0148a2b02d60a9439d873d094a1a845a0492585c60c440c781d2854b1b9c375898d054a2d1c49289d506ea249a492cb47062a26fc1bf8926854b1b9c4928a33054a1ce4133869f15be0e0459642a582c62a1c1528ade950f2f9c59649258dce2a1c29a86eb131a1ba44fd8b0502c62b3456f8be706ea24944ea4acd8dce0a92492cb0502c61604349838b05820e1c03f825f0c7e191c46989710c422f945f68b3b12492a1e37383850706249e56f869f0e720a962d28a1482d71b9c0148a210dd626345158a39150e05ac4d38b21124e0a941b9837d16890a963738a2b0052288451c8a8702d6269c59089270626207415286eb131a1cec39e86770d522b3456f81d302c2309c15b89bf05be2d0a590c2e316421cec39e82b5056e1aa40b089169643207437382a5140e1bac4c686e913f60d341c2837306fa2b7c4ea89bf0d521ce465d858112ae2c1c59049278dce28ac0148a2114722a1c0b589a70dd626344b88927069a0dcc1be89d5137e0b345a8c8e515b633da493c6e70dd626344b88199150e28ac0148a21147205ac4d3881d054a180439d873d0cee1aa45668adf035605842f282b710ba0afc3ea8294903b0e0c3f242a5967a24ac39d86ab124d05ae37386010dd6263437489fb02d6281c40e82a512e206c4161819911a60a543ec878110c2077435f85e4903b2cf437586e7131a20744938adf168f0ddc1c08b4593aa0c544df481d8d56207439d89bf06ea2d0e18a89d4854b1b9c37489fb0dd626340b58a07167a2d0c355881d0e7626fc1ba82a513a92d0e37586e7131a1ba44fd892715be0ddc1c089d5054a26fa59ec5a915cf1aa439c49278dce1cf449385ab15bd20761bf87e58d561cea152c2c1069e32ec4ab852b185e27a428b83d909620a941f5891f09fd0a96300841b102a204c40e8851154e1e142ec85e30d7e0e4a0b5c6010a160a9439e8739069a19dc13386a915be0ddc1c089d5137e05ac18a895711ae25c461789e907e20f642588b510bc50a9628586010b022c1c4f48b3d07ee0fd45a187d90fca20ec5738b6b09e20d3415289570e7630bc33b86ab0d5225c456f8199152e055c14a89d506260bcc1dd4b438b022c1c4f4850b0c0224d44648a890f0221845a18b6b09e2255c5478c2f0bca25c416181991a0a2e325a1c83f0fd22b9c1a6873b0d561aa45a0cadf167f169c50a4ae7926a24044648ba50cde0b0c5734b3d977213b433b883b107e1cec43087e9069a35743378ae795ce25c2583c50b0c020fc41ec84b119ca2cda543c6e7145628e4300802914421bac4c686e913f628cc33c8649150e1cec39e8581094a1ad41308265160e281c566850b0a6a2ee459e83f1167627a259ec6e706260c245964b3b9216255c6178c1d12e12c1e48f873c950f1b9c51c8a330c9228ac33c802914421bac4c686e913f62c1c29a8a87140e244c4f4852716262ccc48f87389667099c35a4b138b522c4620084fe950f0d3454389d506de2cb2543c6490cf2244c4f4816b12ae30bc588416b8582142c06080a902de2a1c0b580e6960f0d34324867906e60df44ea89bf1212244c65d897113d22b9e617895680531b9c51586eb131a1ba44fd874f0b32281c583834d15ce1ce433b826716262b7c24286a90d3e12645198a390052269c1be8b2d8e2a26fa014c601126a2404464802912ae14ec2e9817913aa0b04596884f154e298c2f183f517492cb66838abb12e22c8661789e880530304054850f058a2a1c3f087e715622b5440384d70ab200a2589c74f15ce1ce433b834d0dce166450386eb131a1ba44fd8377070a057c0aa838113aa14d44df82c1062a2c4c6a9895694ff29fc5434b138a76173c2e98559162627a41f8850d0c060f642f18b8709a92c4e2618c2514722c4654b897095cf1b9c5734b078dce1d3c39e8ae78b2a285256fc02d0022004c007887e959b00b42c086e90dce281c51582b5057a0b8c37f86fd05ca25c40268957158a1814583801713d2252620b893b887e110423b83e68b331d3c2cc8ad2926f191c31e8c4e8b3300b429185990a021ce427f893382be2a72497c74f0e7124ae0168385070614840088013001e22ac45b86ff0571249e2d4873d0e861bdc25184fe924b281c48fc5a11429247602582009233012c0ff491784ca107a359c6b30a02036c0698975133a265c4c98d4b127d1ace4cc89ed12fe28044e382b701a2352c4a4441f805a107a28acb8d12cd092e168824a855b145415646b18c92347232ac6551a6d15ee358807f0d6515e62bc80650af505c663f81709227183461b4611859a345a125c61116c5008e011824a855b0b1c156490f806e34c2072c50f01c924363958cb8835b00d40d6490b858a2da23cac0870f2924261668c9291cf0b3464648b5894a319a44fc6071ab5221635185fc85b70b6c6be482184ba32f2275c49b1a1d06360c684ea9013027c68647ff887e125422147c9805a004400780131041) (ReplayFast.packedGroup 6 0x2c4e385898e9613263c2ca89809603116c2074af78dd61b9c385898c959b00b430f84c30a6e33142e582f305e20134699844107922c9a50cc3d907e2180c57f49e18a1a312a4aec61f0a6e10e249bc70d130d24ce239845e8f570b043d5492b9376257c4db89111322237c04948bd8332257a45dc2c1059a25723bec97912ee0c6445d463782be0e1a0b5c5570a9a04cc08e40eb965e1e8421c83cd082d00a637486e70dd613fc28084250dea00a40738a6702d6126c27583cd088603ac3a1815f0a4224ac2bc825f04b21df4067804b115606440d48067048218dc22f477d805a13fc1e6849b0a02109437c86f50dd21b9c375877d009a202400a81f90aa2069c23988b780c615fa399c70f12ed03ae01686e70dd213fc28084250052039c37a8a6702d613ac2218041079a126c37c875101760fac27380270dd619dc39988b700f6036c06981590d6a01342a884530c7615642bf831100c60a3407587c18e1e1ace32b89ba81d703ac443870f12ee0fb44d540eb8f5e217c3e086b312f225f44ba893d0a3205bc16480ea8d671acc45e870f135522f63f187d706460b04610814e916f15e4355826108be01940338473069615441848461813e0472212c02d0e7a24cc39c40298dd2009c08384ff07d61b9c37587510996221c2308029126e128c21244618a0213fc24d83cd08c21174032806708ea0d2c31b87330c760c2447c46378e8618fc0af825f0af1132e28a8657142110962808027189e132c2bc80d30c8e1ba432b842513ed00a6374802702d6041c28086f90dea1d441f586e70dd614544438853102e217c014866d099618dc2bc84a3162619140428051116e22f44f98a19144e278455ac60d07b2145c55a48bd971a22f44b4c6030c02279245ec5d90bd206ac0fc896307b2259245bc98912fa26145e2897a8c6f14040af81590e8618dc18888f88af300b400788b689971aac3a181ad84be1912014c1ad0dd6009c3a8816b0dd2041c28a888710be1be437a83eb005210041fe84c907ce110c26589f313ee18042f18b910cee18f44fa451593020fb44e444cb8dd61ba401387510dea1be4083802910a61f5c42f8425192a012c2658985139a267c4b483230332053a265cacd0cee18f428a442590be009c3a886eb16022c2430085e30cee18f462c41ad8dd2009c0b586e70af214043a886eb00ca019c1a581ad09960ff421288bd02be056457b4b21961227ca45ec02d00ca1bac373875100ce0d2c37485010df205fc215877d013e22f40074b09930a28644e68d4b129d2c064c48a1d13a2352c4a948bd804e2c041bf88f88a2b14544c488bd1309145628a8a0c9603009c57bc30b11f12b362f186050c0225b23e0ca19143a18042f14107820e282a3bec02d116e22ac3be80dc8857033c05b8102884b109421584828efb24ac66c44cb89962bdc24141ad9626125420383e5090505ae01685010dea1d4401386e90dce1bac0738a670aae15340ac809f02661564611857f023a12040b581ad088610041fe8b01116d06b637c86f50ea20fac01386e90dd600a60148a27143a27dc61589e482d700b46278937066e2d242518013115500a632b8029130a27cc50c89cd13c20fb428b84b10c1a0f644438817083500a632b8601005205ac4be89f1138a0fb4443888910a6217c68f8baf159617a44b28b53032606ac13581f882d7195c6158d12805325ec4e183ed110e217c5c885e31766278a013c6e90dce1bac51589fb131a23244808935005228840b5874d0dee28e43008027142a06b44f4851707b212c43be8a0709fe0fac275841b0a9a20542ac81e0835b1b9c374802902d61d3451580270dea1bdc3a88a39142a299c07386eb0872110c0d6849b079a105c2808b090aa2056404f8adf00721f040328067023a0d2c56647c182b22b7c04f845f0d561d0c3e0837f0cea018c08e4b098dee1404373875113aa1d3451086eb131a1ba44fd84730afe117c03186750f821ccc355863b0a622b7c4df80db01a60c5429a895705820d3c65847c18e8618fc0af825f15bd06b61f58a2b0c022754510898d13f6155c2a68559184604cc2bf84810f82128c589863d140e28cc33c864917222bfc42e83d5156206b23e0c7c10a020ff40ac809f15be0474580c039159b0dfc54bc21306111f061f58a2b0c02281c20b83c3035a20a45538b910bc62ecc51941ad8a16010430089351202232443584d717de331c4ab80ab0046012c4b88273059a078c3e08aa7106a17a427684910b0e06b2533c7a10aae1534099891f88f215fa3d0c49308de13223bec50b0c020fc41ec84b108362d9440a88130ab2157c2ad8851156215342ee84d9088a06540cd80a50f42299a073cb2f0aae1534099847d0afd009e373874d0ea21bdc37c86f50e6a1cc448f8026812b14643be40278b021b9c51c860113aa2884375898d0dd227ec503850b160e27a407380bb02c213c441b883b107e20e44288ab10faa1e043da8785108e22fc3db8957152e009c04a816502fe04dc2de812d0616134c4df85d9062a2c2254bc2c1059a269c4b882b50096070c6398ade812b009c05185c9020625c40208b00804f0584503850b126a240446484d709b2009c030855b07aa28545de878f0b4a25c43b98adf012a0384400c1c305691ede05482cf1001039e37386e913f6288451c8581160e)) (q (ReplayFast.packedGroup 6 0x28f20f7c0190b4a35ec0f786e90b4a2cbc2a64d7b8a9a112c6bd41ef83de0c0c46341ef83de16942a6849f0e7114b6627852c9afb1f844d289550cde2812296c8510bb107be2d2836f06fa01f400c80150ee21534225849b09262cbc1f188c70a5a13fc37884e3086a0c1c08985cd01c201a40bd80ff05f207cc0f782449af71bb41f34d79867a01a26bac11302760c3a546ca8d054d22b60348453115935ce31f866511420cd45b64d7182be05641884d6f84c60e226b5c159013e03821a4c06500ce0d22676c01119d9359e13d8371077d3596143861703fd357e4638bdb0aa9357634a86970af1356e1ee843d08de0f3a5b1c19f16c52c562618b14854306841504ceb82da05bc6754d53965e10f269dc0a9127d34c668386491a3534a60ae8311024e08d410e42dd85ba0aea074c6a101d134760e182ba9a2f09ec0fb4d0f88b618f2686c40b007d00ae1c2802a872b0c8c1ca4d0585c2013c07d4cff922e17ea67bc369061533ce1a1872899e309643704ced801e004c43b4ce9894a058c133801099cb1b8c36d823d05112fde2d580db0be6141a16ac2d517ed338e205840d19af003c01f4cd18026003c00888a2808f1e6c3c48046847307fc0fe82390519333e24a840e9997073c1c182b4997f1ab43578578997b1dc439c4ca5809e14fc07f4b7f8b2e2dfa195ca7901822e0c485855d0abe156c3db819b0655325e5f3873b0d3e15e21a0c6d70da6091219fc341067e01a2649c5510a9a044c229806895b70e4c56d829498770cec61d4c8d8e922b4a5a7cb4f18dd31a61398cf2842b08540084c678c3a103a62fc6af0e7530fe36a85ce86630cc41978068845f0cf419d8068845708bc1154c37841a0c225b0c73b0e7a0984252800e805b00b45b04a75805a29d253bc02d14ed1a160168684801300b400448b3805a22ca456c02d115900460168010801f00b40074013805a004a452c02d1149228601688a0965300b45944343805a0d0a44dc02d11350136016804c809300b40244a9d805a2a72034c02d00d1210601688408f8700b43e14c21805a0c241858211022601a25bbc02d083e003c0098011007e17e22b7c2e116ed15ae016856f0ad601a260ec23f034d30260168013199d2f7e01685a50b4e2f7a5f7c73b122e0af25f2ca3b06b627425ecc5cf0ba611e42634335805a0cd25e9c5bb19d2317a5e8c02d0c3210f421c853d00992f3e01688410c7d2ef627f85070a5203723f8c02d00263342247c49f0453155c3f5854d029704cc230412782c630fa078c2c3036218140cc85dd109e21645538a630f961f742f285e9054e0aac07881dd052a0a64247814b04520e34093879b0fe12ed600b801507ce019c0d3473382c60d3451c8a410e2626fc3888a33142e25c42c0836906f2275456f8273093a128439985fd145619fc304872f112a2ebc67686c48e672a8c1bc81d31502191418387330aa92dee3978b7b0bc92ece33f8d6515d92eae1ad872e974f1c2c51f4a17942e2e963858a14973b28e43858a3a9733190c31e826104352e4e1388cf0970f00b4008800f002620325c2c863100e14442c28b3680170bc43b1800a88bb126c1e6845c88af006422b821c96ff00b422980690ad204342a84b718c3617da5b7c6af0e8511860ac846096db044c1874b478c4624625a2c16302b615425a1c49117492c7e34f8738962709e43704af786ee0dd40a3497981ca262a152c15f0141039637586e7131a2d144c380e5054a26245828b1291b334a401681f1009922a617a85c8908b0d845d342a58d7a1bac5a289870dce2634387870b12ee263c4c082a507020dfc0a386a914ae116431e8733890223aa152c6eb0dce26344c0870b131e1c3c4bb80e5168a261c3a18d6d1b6a0a940a3465f819601d228ac2df01d5039637586e7131a2d144c380e5054a12940a3870b168e263a152c6ab162503ae0b08163056d039637586e7131a2c4c3758b45130e1b9c4c680eb0e9a1cec0b1865f12f6211432386670cca0a944bf88a901ca051c5f3873281cb1bac57b89830dce2634374897d0a16187c3a68b430b0201fc2d28bff0a2a0a24443888b185e212c49e80e50b7922a6016861f02c61d3457b86eb168a261c374836f06ea051c250849717fe22d41d0828700321c241f3853d163d21160b186eb168a261c31e863f093a097c0a3465f8dd603ac3a6873b099626145a185810dd225f44688b6d12fd132e3098b4081d71bac57b898316861604374897d131203ac4bd83d90a2e2dfc0f0c1e1108903ae37580eb02c6132c2d2898089971bac373898d028e0dfc39942a58dd62db2075c6eb15ee1cec3a886f50dee25e42658b6d0dd626244c286010dce2d144c382a513062d0c2c0898d11521ba44be88d912fe03ac285863d11d611ec23f843907d62ee42768683106e20e444188470cbe16ec2de88bf02d231ba265c6e70dd62d144c3873b0dea1bdc152875115ee260c5a18581131a1ba44be8ce30bee17d44bf83eb0a1613b441b88830e1e132c4bb85a71b22051a5b6c5a113012da629384ea96c707040fe4b49839e17da5a1c6eb0dce2634374897d0aba2d0a5a3c5a713012d1637586e70e1a26325a1caf713052d060b185f70bea12842904b3f805a116c2298113023601a453a807696771a2469e4b2d8dd62602584c1cb03212bde3758af71611) (ReplayFast.packedGroup 6 0x13544fc4737965e2c9c00b81ef8aae016e099815b023900be70886ed005e38445a288f11c163824702805b03de1cdc1ef87f79b4e21da39bccef1c1d00be7088b4511e2382c7048e0505fa016c0f7837d0e6e16842d28881148e18f436b852119de22143e486ed005e1fdc56f887b0c3e189400d880f012637c26d5cdab1475382e70881ef00b623c45458ca700ee2d147054e1191e2016c5978e0f8c860c1c2aa4e0d8c3e186435c4aa19542003a478ce0903de016c5a28e0d1c1e23c445a800e9c1f153422c8b87121a33b2478ce0903de016c4788b451c1e0f7c705c0791c15383e6778555023a018c5cc4e0d9c1207bc02d88f1168a295c0078e0b8dd23022704ccd300b532f63858a3c91e32cbc65e8e0711e222d42a648f1965e23c2703c2670c7937be5458def0a993816007849d1879380e51a870d1481380628384ff0a5620226ffc70d147937f635b857c9b2f0e946cb4dfb921a28fa6fcc9eb0a1a28226fbca350c9628ea158c0fb0562040a6f6c07f070d016e02d8ded03de357c08d8def0dda2d146d4837f14aa004c6facadf1be71c344364df18de2051a6f7cbdb079601e26f6c05b0dda375a6f5c8bd12ed37a64de8de78e1e28f26f0c3f115fd37762cf8013001e22aa697c407007d1b5e21183c9081d037e04f80de8d970c8c308439d886211dc262405b965e016c6f08db30dea016c5978de10a9a36cc39a86ef1bba32f40f7834d07a21b2c4fc86d706d20e743af83ab12f2155408d8c2d1bce004c2cf8d6b148634bc07e84330a7d379e1f288b1086622aa36bc54d1b661cd465e876f0b26378a365c05b165e37842a68db30e6a16043778ddd197a07bc3ae86cb0dae1d6c1c48de7002615542cf83070606044c616817f12f237a41ee862300d206941224de994862af42ff853f1bd228fc5148a3113ce28143448c869bd3185c2fe804f056603ec4fc89e712de00344aa4de7965e0f9421985550236379645588b09b6736cc3944de19bba016c0f78de11b51280628b8a009bc7003c6044de1965e32f41e885ff06fa29544408013001e2b7c1f2886d0ca217644278aa71812187c30c862500361fc43e48ddf836229aa6eec05b06fe376e6d486e71af537664d282c113a5016e02d8dd9068d0e761d2839d0e5137665978cbd14aa23c62aa86b18026003c47883e68a5f1d74370405b965e15546eb854d00b60d1e1a387130e2226e21a3c9c10e2a28d2098c6b1147d016e03d83750e6a1ca437783470262016c1f3409d813a14ba6ebcc63137e1c545194dd59b6228f262ac9fd13d629045168c551856288a6e9c3e507d2005c4784dd1886211dc1f44abd88460f241f241ef83de2d140088cd3157932864c789a912e628b44eb8c5505860c8c4694b7b833a091255ecabd03de2dec5a2801106fe314255ec1ef168a00446698b7b0dd235ec66981ef1942097c131807b16f6006400a834d07a217fc5ed8d5f0a9a0474297812d0b42019407083e3086610d407d86f10dd225e455e81909b9f098c6bfc213032135661bf838100212dee5bd81ef00320f9c59783e500ce0cdc2a6816300221484109837f1afe18946d486ef1ab136fe6278a330c9228e26bfc16300220dfc6bf4ba993f228fc4e98a05134a2ea44aa4db386061552358ca3712de28c435889d29b5336cc6df4d7d997226f2674cb750e2626fa669c26704be18fa5bdc01907ce2cbc0328b7b197b058c0ad854e96f700545bd4ca1870a0e0c00841ef9b5207bc62884590c7a33a42a64c518dd235ea463cb75043d14be097811c843f32e44df41ef9b5207bc03f807d002a0d341e885ff0b4a295c2a688c70896126c24f8493023a018c097812d0dda373c219843509fe173437886e912f21ce4650821f197a1dc431483a50b9235f44288a3d189e176210fc21f069a17fc311875503520e1c0c882b30a5e28f462887fb12de26f450f895513a633e46694c5190a23142650c0150bfe185430e8b5b01c214bc6be8851147a313c3878ca112bd373e00c83e29b9303fc0808135016d28764dd89d11312287465d8952997b0dcc65e4dc58866108c27f4da983de01f4597801500320f9c0328b7b823a15522a9c5a50aa507be5bd86e903dd31462ee8c51130e06644b541ef96f61bb46d4849d066e07bc6e48dc49b5307bc5bd8dc91b5215326e5c71114613726463811300fe01f400c85ff06fa169452a844b0936124c1f18433086a185431184ff03aa37243a985ca9b9300541be80e100320f8c1b78307069a0f440bf86f109c625e40c8852f157b064c55e8d7c96f707bc00c8b7b0c3e0f925bdc1ef003217fc1f38b2f07ca019c30a8623066e15542a683070b0216945bd819103521bbc6e2cdb314792dee1a681ab147e28a45bd8689146136366288a308ed70a243b586e083df363437481ee9b87240449a8a2b12e2269c078898c9b8329045038585144136ae49c890512e628b44c7809313511cce1f88a0283df36340f7801907ce2cbc1f2806708ee108c30c86250e6636aa6dfca410e2228ca399c3370aaa0c1c39986eb03511cce03f87329b77288c4fe850b14111cce2bd819103aa1b9c3998db38e161c3451a4db18e1a28c26d5c3370af6129a6c6c1ef1b1a36a622c8d7a9b3328142c28a1e9b230a041224d8d83de35fe19b8d7b94621c4451f4d2f92aa34bc6be4ba7974e))) (q (q (ReplayFast.packedGroup 6 0x1cec2d28c6d0d69079e0f382688e4f1c9c4b84dcd80ee01e403a8dfc97cb2f944d14bd584320c42378c6f117a91dae3b5862e97ab2c9c3758e6e911336fc2ec8a8910a222244388bd512e228ac51c8a3313aa19e45e64bd58e1a1c64180855d13e9228e447801b10fe21f445186570a162f546e64e738dde2e9a738c011039235fa737c3490dde2cbc61e887b066e3752736c1190b2e153a735c70d144935fe6bf80109cd31a4c4564e67866e01e4370c63d1c861ae21a4c6e10dce0d22621c07f188539965158a3912e227544d38deb8cfe34f2126c24d14812abe4b9898f155e275a1a4c349118d2e565ba8a409403390c6dc8b94849b27045168a3b12e6275c12689a886931b8450083491b07186437483e494031b9c37043498dc21ba41a4492b925625da1a4c02f0dc230e41e885ff07ce0f9455e806500ce10cc30f86251c2a28043a886eb0e7a1cec1a485a71b060ee41de82f302f9280661c8a0113db1bac4f68deb136a26bc55989b093db27b4731c70f13f527b64f6870f12e2281c4c681991567142c5e54a019872397c3758a0113f627cc4fb8965138a25f4557c657121128064f6855d12e227544c68199155e23924f6c70f1441277e4ed89ad137e26d44db89af13762acc4d849db93be276c50089ec91af235c4ea4c398e9e30e25d6ca2b140e28e45108bad13d11b6636c83be9cc3107c2bc82ba90f3206c43c4cb7996e270272fc9bf136a15744d74e5d936e0d544e64e5b86b626aa72ccd99147d395e38589be9b7311646dc4e5584ee091200ec03b007a00726dbc4591b6d38be03e8e2f0b461542645c8b50b2e38bc2a848b588b2164c2a647338c7e245c45a86b8883728944f18c8b0e66106a5edc5510aaa16945ed4e5385fe1e1c4094e51940a27e42878954956712c41f88dcd1566106a720c00f02223902272c13b09c9393e1dc83bd05de3042725ce4b132d39362be8e1f98d6229a370ce471bd21bb4370409b813600ea370c6e1165e387c2a64e4b869e2712724c90b12a9391e4de8e458e2a28c2721c63d04c2190a720ce2b00d138fe71d867f1c7b1c4c4dd4e3b8e2626da71ccadf1c6f1c2c6764e35841638d403b4e1f964e0f9c597806500ce387a63ac6ab18e938d60de81909c6727ec4c68b4d12ad38c60ce81909c5f01ec35c8e1c8f831f0438c4e2d8e1e26ea715c6ab041618fa158c11700e9037e15881c3056a0af417080de9c531abc0e285fc9c4f1d0c711854c9c4b37644c54e23893e2f6a3f6c7ed05fd38864d5835b1321085610a863e9c3f155462980151731387608681171c3a01a204ec54d013a155270eccaf00e9386e5038a2b166e27a2709c2b7056a00ec0e4857886c30d844cb409d82ba02726b0c713137933c64de8a3113ce25bc51e89d3131619445984a2799de0f8c39bc47d0a991c9e0cc898c8dc315b4593468984fe1b822b1c00f02390d062b18b268563107c2bc82bc80b7016c33f867b1449016e5138689145d00be01784e100b6384c39b872707960ac4017847d07d2187c31283410a5f1b9c6d444cd8b26129a1a0c01906fe0dbc1a0828f0aae04cc183830300d2091437581a487bf187c1f142b180b6384c39b872707920f2c017847d056214bc2b1856d07be13343138cf11b511cde1e5864319a6291c183855702c61cda297c02f08fa0fa42198dd10562384c1e483cb00b615641e885ff0e4e14bc2b38d611c3a15ec70d8df11c3e0dac009859f094d387e44d833b0712097c27f8547061d386e1bc8e1b1be1387670a8df09ac317fc6b08df1948633f643b8a3119fa28da6b0cdf109fd33c61bf80130b4a1ab4253452f80b6384c393802f08fa374415883c907960f4429780e70ad201a46d4855706060c1c2ff837f0026129c33b86ad0c521bcc0d0824504d636fc2ec885110e21b1451c870d145d2cee6df88770bb114be6d4834186fe169400942b18562138401742b19c260f2c02d802f19e2226c15882fb8422190a158ccf100b600bc44d833b0ae6159c23e83e90c46185421a84331ba2384c1e483cb00321c9c158836b0a5e004c37784a5034a155c18383408563387c59d8e1d0712006400b837b02fe1bbc05b82b105f6358259dc379147e28c44b78a29134a2cec4e94cf180b6384c1e583c91ba2387c7108557060e29a46bd43418682091467886cf094e004a710c05b1c260f2c1e48dd11c3e058c6d48cd3148e1a540094e1f86fe0e0400985a50d3e129a709c02f09c2384a5cfca3b173e2902393c1630e4d387670d838902be058c2824e1b86f613fc2cf8e198022377270bc5a11c2a2a7439c4e158b4213fa709cb27005d384666982111c1f18fc32184590d71382e2a2863d094a1ae23bec77d1319382638789bc83df005c22d81ee812b288c4fe898f13ae02544ac4e078ad201a26f8c1630b3e148400982670bf9369e3868a02913f28cc4f48a071456227c51c43a387460e942e948b5832201da39bc4a50025016e02d802f0e6e1514703816309c22c9c00c88b500251cde01784e10e6d235e18a88d680b700bc270805a99e3099c67848f18326177246bc9bf134e27545158a3911ae25c2393c07d02b62f6c2ab405b805e0f445978b27002e016c6eb85570bfe1c9c1a3452f850a14ba393c1630ace226c2ac85a10b4a004c12f82590e4e09140c986e71486177443bc8570f06) (ReplayFast.packedGroup 6 0x2b4c2e28e1493c71a7c39f86d5094d254601f803b0a0917361988211182a069414283310489108e30c83e88693187c1f4427984f2023c2a3847d005e0d242c885a10b3e168c2e689510866108c281857913c627b637388c693c7278c1ce889a93c72a442bf49518b9a023c344c47d07d114b6198830c869309e43738349005e09e461c808f0a8e11f42ac83d10bfe17342bf813f07d2189418589ec869309e4373834904f2023c23e852d188617341f486191c1636a22e6c6e904f114b60478545068217341f0434984f2023c23e861f0a5909e61a4868904f10f2e2d285a718be004a13cc08f0796159c1968a4304f20d242ac83d10bfe33f21cec33b14a109e613c808f0796226c1a48547005e254213cc08f0796159c44d82790b4a169c3a3839d00261a8458949519a420d1a44fc0f113490f2e1a483cb0d1316846bd43cb811e0cb41e583490ab2290c1e885ff147a21dc6c643cb869216546d4434984f2023c2a28a691b6e390c00985a7069235f20e9cb9900c62f7434886ef077a0fa405b8433086a188c07d81d3057a2ea21a4c5a70422226c5d3432d89c2023a13cc08f005e0d2423e83e70a8e34842b5408f811e0f2c13c86e7065a1532296c6e907d10cb6196808f079604c46eb441b8b3e168c00943e18b26165c009432d92a2023c1e5855502261eec344813104f200bc1e885ff065a289c2d285a100261ba41f086250c36276c44f852d102a0c04386841a87c30f442ff83e10c56222637a8c5e87c30f7430c806911120824602432d92a2023c1e5855502261eec3448581026209e401783d10bfe289c2d285a10ea21cec009832d18be19dc37483e10c4a276c44f8da71cd62ee41f8870d13c50f8600c81a50c560f741f04a27811e0f2c0988da8865b0cb4173873092a3023c1e58131005e09e461c8da88e630c2412a83b88d63278c4b58a03130e27d44a885ef8bde00321f0c33107c201a2344c08f07961a2413c861f002e1ac41f4806518a61552344c2790dce09e404783cb02621eec3448da88d631ba413c46898b4a10c400945ef8a1a143c4a245cd9c8636a213cc08f079609e42a644e3987e173213cc08f07920f2c00b802f0b0217bc13c85550f7604c404e8c530a4a04b439486ed0dde374c21984350d1235ec2d285a10e961cc43588a270bfa073c2714a278c52037c271c4e3131626f418a89d28d131d1c6be45ef811e0f2c2aa811304f21bbc00b86ed016e1eec2c083c9003200bc2f785a50b42165400980e9144e1abc52c8e290bfa34e431781a504ba095c0e78433086a0f74271868900d1289e07486270c520f74034833b04ea1ca439881e69147087443fc25d04c217f23b5ce290c5d1bc61918b788d130c4c12245ef811e0f2c0988d7a87cb0cbc1f0c2091ca90f7e4d2835b13a5079e10481e7048909e604783cb026237520efc209061104c63dd8db91c86004a047c131011e09e42a6408f82621b9c1a481df011e327c3dd81310de200bc1ef83e10b4a00442188d830dea39bc374823f07ca18940d444318e9a2f9a1f0c08f1b510f7e64f8c3d07bd077e0478131069200bc37383e11bde30dc0ef43e1993e30f43dd8da90b4a0f7c54b801087bf21b4386887e811f023c1a484df026209e63748b2e811f04c41a4802f0dce023c2f7854c811f09e40178349182a04c41e885ff011e30e42d083e10dd2228a047c02f069230540478c3d0fed09e60178349182a04c430f83e50dda09e21d7c74d186909e609883490c3e33bc61e887f00f201dc3dd83df00ce0194344413182620d240178279075e137c23884308daf0cdc2a58bd4875f04c41a4802f182a0eba344ce691c6d0ebe0988349005e0ebc2f7c471184110c626f854b17aa0c44108821700d204ec43d84311c09137e2aa83050c8510c60b080a087c3169c08d8a7b1c0909e60988349192608442a881190a9a11640178309151608fc43d88b318da0042098cd7b09be0d240178bdb02320f84098862319de295400886a1042606f413e826882630f841a48bdb0232137c09886f1005e18b421885ef0b4a09e4074801084f32f6c08982fd07a22f7c350821306121a241a5827904d207246d88dc28d131a843aa86888bdf00bc71343e186922f6c089811909be005409886f1005e18a43138433086a108c70a8e270b0216942ca801104260c241898dd506763624034817f07c202dc06f84e39ad6262c07d89f9134a392450244df869237bc64f83ae83bf15342a88471022601a2098c349005e04c454084a903be086400883e382320c421d7cc3d10f5077e09883490952077c43d811b187a3814597816109c602820efca8b10f504c6098861507ca1bb41a481310c2a289c67787bb0bfe1bc430b83e5187a00bc2f7887b07c6019c0d48e750b261a6c03f84770ed6167c2508cef0f7630f40278abd16b606ac61384df09c603840ef80ff075e03ea0efc9a5140a262c4b789e712aa066416180430182077a2f7c61519de30f452a86990b421b5c70f8bde82630d2401781311abe046408d85ef18a12af625084a50bf917be71385a10b4a1b5c43d80110d5e3932098c3490de200bc1e883e707ca2cbc55e80670c3a30f43dd854d035217bc43d8e75094a37542fe8c27066604c273acd7f039600422f7c5a510f635fc2f78e4c95f708340c8489f975a2bec44f4e6f8e7a)) (q (ReplayFast.packedGroup 6 0x5dc0818101016604bc6d04e0386660d0c1a284530aaa027423080fe89bb069c0fb827b07521ae467b84dc9b432b1c26485550aa22cbc6d04d67823601e2680c483096e1b82311c2ef0096159c3af81790a722c5c3118d010b26165c5cd8d670af137be6e58ba7086a189c6f78d610f8610a6017822f0ae2114c3f38c71187a10a41e7887a9bdf10d45d38def0ede374442085731be3311c6b04dd1886a2e9c3948dd11ac137be5d385671bde21043358d610226324c2c985971bc6085c1874def974e159c21a8627005e371454888b51916374e6f184e11ac1311e0898c4716d9303e33f85db109e214455388710bc6303c3614dd1913619ac2b88e1119ed371625e8c7080df32540378c8f0b3e168c290456b91ba15aa608cc11061536de47d81db0fed345e0de8d169b6702140fb4d8d847e138269ec565097a172a688c70b140d343e199836b1c9e0c2a21ac435147d33ce33287e6997b08441874aad8bba2ab40a74ca982c632a2569cb6d02261b5612f830a89bf198c6e386d50e5215543dd84df1c860d142b146d58cc6114c67946cd802634421dec33106d60ef221acdcb197a10d46b08663005e3634569845318e230f436a86cd1b66343a569c663045e30846e38ad2886b10d465e8d611a7a33ba6c6c89b0a8a0bea6c4c22f0e5134f614186630b9a0cec657c2111922067443d420f9b8e004434b8214833b06741078244993f0bbc0bc83c097a71c3c4db4a6d8e1e26b23f3c453066d18b6447855d10f90a9645b82a5001d173622d8dc706920cb225fc1130aad10d621a8cbd0cc6372a21acdcb197a1bb43168cbd005e12fc21a875d06861bbc3948dc7113624342e64435886a358225dc6ef131510d63168cbd097600bc25f871708321af417e86ef13161f9c5368a1f086a33dc0b183791b8e378a536c5970b2636223f3ccbd0c5a00bc25f86ef13160bf425d871708321af464f8a1f086a29b467b443592de33e40cc89d313f228a449888c5134a0f7c21a81b11a7a12bc1ed868d0fc21f9c3ea884b0532239c26984d117a512ee2c08c9f1cb212ec01784bf195e1d741a186ef0e5232e444d85cd8b9a26f2657c581193e39640178a471afa33bc19d8211192221ec60a8caf14da0c3c08c8dac9a1f22cc687887a94db0dec1bc8de308b21a5453686409b130d246f14d83823622dc56383110b46085c0074d7b866e305422983308b9b1ecc2e6416780ae1de44138166896b1a341fb85e282cf292c25a81668f670dac1b68de289771a5425d84010f6515ae2b58c92948f116c5234d798062078a6afc33118413426043808907311fc600787f0897f198c22984bf0ae2120a67bcc21187635e2236cc3b113500de23685d8806b00dc01a85e899df226c6494c9f8cc6159c3ad84c30e52188c2e581370a7215442a6815108a60d0c0bd4c7188a6120a0b6cc9b02da1702245c48b0789314e0a88c51825a05ea61fc19918e130de06c8c3587fa00fa604c5970aa102f605e890e8393071c60481c91c1d10b6283842d0a01044608885509813063c0e34aa995520a5a603c33119ed2f6e31c830e97932e743858a2b134e275433f8baa94bf0cbc52f43df87be28fa5d4c45f18792e662a583cf00ed2cee7028a8a9627169458f4afb86f60de40084ad399a6058c6f14a9188b60f3c31e84a30dc1294619b82190322116431f82650d71291e1fe83ce93c715442a68113089e01a245bc11b1516348418585570ad6108c09f84730afd227e08c86cf9a421b3a3a0c32f184e2bea367c0090615188e2e884370b9d17162118c9289c3334c60344238aca381a1a4ccd305b90d1e275850685bb1a5c543405f802615e402f427986d20b72106c4550025079e03388b683a708fc1a5408f8aae046c1068209007e101c196402f811e11f40e9802f09c2108a017c1d304f2023c23e8559005e0f442ff81e7183e367c1a385670ada0fa46e28df0868f00bc0e9827903ce307c3a18e230d5a2dbc0478dd708fa2e842ab811918110cb600981190aad079e6be808f03ce15b42b3889b03a609e423e855907a217fc6848b2f07d20bec219861509fe37c20f3c1e716ea28f20f3c08f09c2079a174c853108d079e047847d04f22cbc0738a3d0ad201a417d870b1c05074e17486e7011e09e4174802f149a0cb4597808f08fa0f9c13c82e90aae159c2b9801707d210cc684855907a217fc0f384ff023a290c03e81d30dc233f20e9c32d165e023c23e83e704f20ba42ab80170ae6079c08e815100f6159c68483e9086613fc230889b003200bc1a38a4714d21b3c11a8e5903a5079e1968b2f011e11f41f3827905d2155c44d8dd11a1200bc19d82fb02320d24314857b094e004c13a81e686930cb4047847d04f20ba42b383e9086634242ac83d10c461bbc27f8a43069110d647e89311452227c4b7434990ee28a44b78bc913150ba61968279005e0ba41a48c3901cd0d2621a832d011e11f4174834907ce005c597827901ce155c2b4811d00fa1b841a34435865a023c23e8b2f04f2039c2b4806905f636a2174cde9005e023c23e832d07ce09e40738d09174e17142b48069165e155c1f484350ab20f442ff811905f61d043148dbf00d228f459d8e510de60cd40d082e9061208c43a181f70cee06ac2ec884f154e1794735474193c61d4c3a08012944f27c425889d88b8b) (ReplayFast.packedGroup 6 0x274c4c58315126223f446285ff0ab215b42b389f91486287c3e689a51bb20d3c17f40979bd21bbc04b4117994e0ac42a840979bd2061c03086ab0d52378c4e98a29192e18a451b898b0f5628144de89d313160c5432c865b0d561aa46f181430cee24c447e88c50bfe025c65385510a9a2d1408b8159088a21ec0c181eb134a37641a786ed13f20f1c3f7890f0bc621743ea814f0636175c3c987a7000d1fbe13681b90726179455387f8812f28144de89d313160c5432c865b0c6224c447e88c50bfe15642b6856713f2290c50f87cd134a37641a783c71cd6025c2eb826d1ad213523e6c6ab0d52378c1c28a4c8f57061c64b8627137a01847038e03085a034c646856d01b6255450f89f9134a1e1e1a78cba8d7f1c544de446189ae10d60558344830f26f472280611bd238bc0c343c7818a029469141879bd201843c38ca714ae15442a684530dde10d4030878714ae37a42a88841021a378c123864713a626f464b812b0f5626941a7854d088a041465386ed13f2287c3188a290c4e28dc49888fd118a17fc4c58dd9062a32ec4aa83c7140a290c18a834f05fe11843ba8aad014a066c0c3446187aa134c14b87d916861f4a17fc251014a0bfa21ace1d1c3e378a1e3c5ff1c9210b421a82150176118432382a9023e1f8442887d50bb2176c1a28296830f0d3c0c382ff0abe156c3c783a5109e2a9c531883509220d643cd42ff84a239ac0558023036f21dc1d24187869e196404b855f0f261e3c3e681b7155a06540c3800705fe0fd41e387ee836f134c1ea8023052e001c56d87d9036e1afc43085e4812f0d3c1288e6b0156008c3c780970f9a061a3d5ce4119151e1e6f48a8300c1025e18a834f10ee13542ec88290cb2298c3c3878f0f56025c17f4e6b829e2acc3ec87d307aa2d0e4308a63106a2d0a734c37506ee378a645cc8b0e85395624f845e9c9f04ac2b387490a9a127c599873c9bdb01f46f64e49980e304a720c3850e8538de03e801708aa04742ab4e2f8e961ce201bc46b006d389e251849f079e01e2711c07d00f61ad2532c75714c92fe670a84230a992dfe3548bf89007108c5bf854c891f128c247409f813e200c2ab84730aa1387e10a8e4100ed385622c88dc988f1cf41338c469c1f11644754e0784ce301c2168a9d091e15e2702c15502be0402701c55102b210b26a3c00f0022351a542c453150937c61ba837715bd37be14083b69ba712042a64db993f6281c692898c8ac70e0445b807482a305440968562870f05541c34d9f88e6155a64bc0611b72367c64b8bdf1ba30dfc0744dcb8a8e348264bc7470e7a0dfc1c08c969b3f01846dc8d9f17be37541a488a1022629ea6cfc0611b3e01846dc837f0702378c6e58b128ad711642b54dcb80c236e41bf83811bc628f43698dc71b6136e60308de91b72367c0748bde9b7301846f489bd1b722f7c7228dc58cc6334a6dcc0611c8e29b63a38a6c9b430ddc1ba8c969b3322846e34cf78d421cea657c3850706325e5898de299170e0c6f14bef86fa325c5f74c71802e117a623c38515bd301e2d0815f02b6155c216834696730dfc459807694db1a4c39c413188b604c2435ca6d13d11f0e38c870f1cbd1ece2d087388c470ddc2d3873e89bb0e046ac8013001e223a21ac5a10a522544067842c849321845d786830bca092436244298532175c26c4345814a008a030ca3f00c2372a059cab110d501865d380611ac221042b984dc80c310d43148ba71ce600bc03080b3068a35821d2c5db004617621a2cdd308b6374c22983a4816701840178435174e02cc314406180c210d45d386270ede37442148d60816732bc6b04061945210d451b8e73131602cc5d386230cd61ecc3768a051082047c32385670b62255449888fd118a1c5c2ff89f91ca201844e983451be10186054877507b619fc030883710ba21c405f8aed0d8a0924138878f096a1e6a030c2cf01522ac43ea8d2500c215823d9c59119de3582311cba70ace10d4313802f1b8a2a446dc8c8b1bc6334c67b8d6089bb1f0c62343a59b720d0c610836d06861ca461084e1074a14847088011167600e426e44378f42132424c863c8293084464840b38166372a097c25d031e075a059ca29086a28dc33f8e73131624c447e88c50c52189c5d38def0c46287c2ff812f1b32281421b86470cd2210408f857302ee02cc284853313f22ee438983f507ee26f40898b39180e028c4d28775029220dc42e84f1151e2bb20a4c3db0e2621442ed819b00461dec06280990f72330c08488390292224c39740b39bde2e9c514812f086e21040bb85730cd6191c50284350c52189c3118d99146e19fc177804b0bfe040c08080a301661c4c4fc8a43177226f43ba83eb19260f4421d849702c216ba21bc4350c52189c5d38623009617fc0178da1086e1c4c4de8333195e31c46e98c2108b21eca657c33311360a045488cae9b4328146cc8a29146e19fc6d086ed14862ee41f5843b0f4235846e9cc3d066e2a4443d4da1940a366451b867f0ada15c444d8a4317720fac21d87a1099212643208713042226f2097c4350c52189c5d38def0c460bbc0258529025e10d431385290c522e9c6f782ef009600bc6d08e03086a18a43138ba71bde00bc6d08a47140236e42298e2f1ba53686523857111360d0c1408caf1ac104be33488410ae6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x390c0c68642855b37b43a141538ec2130c0a9870882f705ec10f802702f72c640bd8c490a46140438782ac845b148c280822d18910ab6577822d8e9e10920bdcb19045a1d940bd805d0e1e26dc4d786b315de26c439c82ad0cee15b2175c7650a760bcc38442ad8eca14dc38482f305e2013461c8b2914ca0dd46cb83a3087e12e40098340845b08b40bd8b1900ba1c3c4db86b315de26c44d58c390e9e1ce433b8267143226b429b82ad070e2bbc3a787090b9e0afc37580e50ab224ac191883105ea2502173c2c90fbd0ab60bd8b1900ba1c2437582e3155e30e41a686ca82f72c643b0860b045a05ec56682e705e20bcc311870f136225dc4af89410bde26b20bdc60b16321d8402e82ad0a46140431184c302a70f242e985cb0272054c0bd42ad9632182c116805d055a0b6417182e50e1e26c44bb895f1282143c00689ad0a6e1fcc35d42ad9632182c11682bf00ba1c3c4d58991055a14ec17682f5079225dc4af86f113590ab64d589b1136e1d8402e8941055a26b429b84c30d76174c61c8a9b162605543508b86855b143c1ec83f1055a2fcc4af883705d62ac45a6897687931d842618b150b9603dc699844107920d0235dc7610986174c2e58139084605ec03e807b11b21b9437186670d75182e58c876100ba1c2428485370a76012438789b7135e25044d6860b13561bac0728bd3001a257a305c7610e1214dc4d68523136214ec4a080490a12182c4c887f316e9182e30183f101822fcc156860b106e257c0d58851179607f25e9c28703fe08040c58c1d034e0f041208bea96cb1c2c51647f38ec230e45828a9b16260e0c1c287f292870b0416289429633231c01388c716ca1c3c58c8dd696cb2d9401388c69797064c5524b658dd6344c5e98b6500ba1c3c4dd89af0d66397c4d589770c020fb46158d4b110e26b44a08d1f14ce257a1a3c52700be056c0af83470aad2d964638b051bad1fce007801302d6395403284730fe52d76510870b1445299e29e804b01ce299c2214b4f94822d0e4eb89591a96263a599ca071b8227546ab89569587395c4e04a4d949a2b0c2bf4a4d89022932561c13f02720f02526c4790dc9287661680f893bf370470d497f87e212c45b2497b930a25f44bf89e112f5025e50e89f680bb025c373805c925f03645a5490993ee2f9450e48ed9bd6380a46dc98f13d625cc125895891af263c4f589fd13ae288c4ac83d9096202a40b78adc91ab263c4f58d5512e51f361ec8bca8f5727ac4fe891314451e065a78b228efb09cc56d405d80ba26dc3878a2a885b235425741878af2003c6e4405d812e1ba43d587cd012e231c0c3805d11b61894216852709fe10943a8877d0f02235c4df48db9686025a02ec7ab030e231c3e6809700ba189446d89bf12e2269c4c682c30362375c59989d5158623b246dc0970c4a1e06387892a80bb231c04b87cd0bfe1e044648935147227ec4f48a0700ba16c43a78b5d05fd1e0646380970f9a17fc71686570e1e26c44d789ad07b2277c6f08677125d061e46380970f561f342ff8a4d030e1e042d88c390e9e0d3439c88db0c4a1b2c4df8971131a275462389090d5236fa365ce2d0cae1c3c4af89ab0d9625da46dc6771a4619dc1168e2d0cae1c3c4d8856d943226b20c3c097030e10b429380d901b613fc20083fd084a15e44a88703070633620c3c097030e15b4380873d103a2cf41c2805e8f0317fc60784190c4a38744df8901126a28e44fd89711442281c4c6872713aa142c47282cd04e60c543ec87d30faa2b6c3c08861106a1fec1a9835103c6124446d8d029c3b18942ff8e2d0cae1c3c72f895f135625dc68f888707d9303e2ff8c0f045a38b432b870f136a30ac4d64e078aa215342758e00955f380c10f8aef0e162aba701ce3d147536e64648935147227a450382ff1ad328e433f8a409a47232449a8a3913f627a417f8a0699d31d941dc4c8d9b72255a645c4810ce9303e02e89fa980f29043938c0e85170a2c1df4bad80b619e451a4187812e15b43808186968715b4380873d030e1ce46038b3d04ce017a17fc3d90a1a2bf46f0885d0cb6196417f422d8e1e26ba02eca21140e142c51c8935120223244f483d907e212c45838bad16ca160c2c38815102621445538aa50bb22bf4116805c96671d4439e87390d5237c258cc7510e7a1ce41ba83770d522e1a526c751163121de65c89b68f9b025c6eb8b050f9a2e52271c4e30db31d8430f8621009e0bcc0bc853b0202174c5cd815f0db1138e16f861f0c42013c0bc853b0202040c27180cd0ad202da3f7c18b007915b62b685008f9b025c6eb8b0519d11eae37580968c5328943868a2a85ff2ac417f84d486c30d844d742ff85fe1362311c52315b215b627f84eb0295123e2b2844b0a990f5671781eb0d5239a20c3c739030e1cf218dca951bc50bfe09485608563388c31142238586262a0c3c48f1665052e2a6814b0aad025e7238097030e018435486ab1bc60ddc6f481eb8e961cf2086cc9b198d025e7238de90dde025c6f4818700c21aac3548de313a628a464b8629137a28dc4c587ab140a0ac44e9898b062a1aac3548de3028619dc49888fd118a17fc2a8854d168a045c086815908a6060c0f58069134a376411186ed069e1fbc4fc83c7121e2bfc2f183d507b6217400387d506361e4a158ca05137a) (ReplayFast.packedGroup 6 0x1d340138b13167216042d3800f0f9202f4009801119a200e43f98c5b0c5a23441a2861f0a7a24ea59cc74d08621cf45828d590702003c0098df296531c2c4d34b198a762e6a58ac6ef14792bbe3aa8aef16262f7c7348cf695df1d546d0873c95cb2b9401b8aef13792bf610081fd04ae075a57bc54511361c8463a4aef93161bbc6f34ae5806e03923f2c5a50b4e1d4457b87e5028d2b5632386dc88930e0c2e74037814e00dc22485951af9112605389bd006e11246fd85a517be39a46f3874b0e2a1f945184acd85c23472224c0a713f2287c50289bd13a600dc6fd870f147a2b342c0881f17be290c38a8449057e0b346ec896f07062002566cbdf0e2a28c4561cdc501d12a361788c008f8318841a840a7806e029c2ca8a8d0dce1f02552c5371a4d1f0601b80a70b2a1f02272c04d171d0dc63b282eb02f20bcc29d87db0c42013c5cd8103020203342bc80b704fe0dc4272476785e21d9c005405d84fa0172437c76305e20a1c5ff85af02c621ba550c6e317da1b72541c31512151fce2ef86cd1182352c56f40a7814e26dc38786e71455029e01b80a70fe62a0c546c6e715852a0e3f986e70f811fce2d385a50fe62e1c3a883750e761aac4a1c6e71bad23661ba87e48fe7169c2d286e70ea21c3c56f8df10e761aac6eb47db85e614f466247c18e1e3302359c3750b9d02f600780130179173e3a68cf687ab14f4025862518e616bc0b0815718490e6e33c860a868b003c009801110990bfe5af84ec83070b3c49f40bd8022223a053c037014e02f437389be817b00dc05380bd0dce330205ec037004e029e2c08717014e1c3c4d889af136a26ac72f850b103e0c8c4dd891111be1acc3e08601110e214c4168cc70749029e38b870f136226bc4d58e5f158626d42c08d5712820c8c2d285a70e9a2e1c350873b04b20e0c4c882c111a226b430f8c2f0dba257c32388d280bb188436e4037806e05ec1ea89bc806f01743f985670e2e05ec4de89d3062a16c450289f9145224c4462839b146e291435f8a311ac228fc09587490cee1aac35482ff1bc6279c0a181170306173c4aa8e5101522cd416787d90fb61f541288a8910c22b543fd8037036e178c1a28561017a029a2e7c53902ea173a02ec17b137a01741eac70f07aa28f246bcc79036e1de464d8cdc836f196c69b405d82f626f4387817b145228144de829100ba279c1f889d31486287c4fc88fd1262231451e88d9146e235c303863107b22ad44a1881510a22ac455284d9014a04a414981b691b305ec46c89bc8657142c1954a7f8a3a358a497c015125d021e2d18ddc803f021c00f491d82c6247253bc60315f929d63048dde8d071af434144758d461ecc0f48ae50e7216ac23a4a658d461d3c39c85950b361cec0b184758a4217f42be825f0c8a334c23a845c92ff0aa406380c515191d66167875882cf31fc0b3432b858a0caa17fc60d05fd14462888d488ecf1d9c5e942a582360a924aec2cf1961250e28b897e885b0b0421647c38e2e1f0a495c27b1a1d1a0628586808493180412446d98db20baa398c36b0e61007e00f8cea923b01ec69446398c722cfa2ccc763159900a62cc80289187086453a481f8abe230a20ec50b0839146e0098d46801b146c00647b79a0a03f216bc5190f6d08a62d0822880df0b5c03744df8eba137a3d2c6ab16711e8e2ce8a648d0717845d641ef83de329a245c4c312b90b261c582c8845b1644116412b8b2a04aa231c4630915115e03f8456878b118c1e24491848629da1eac71514621c4c1ea8a3e836b1de43c78a4b036a1dca1cdc7150e2628c45368a3e86830bbc48e4151895616ea044c08701120e6a02ec92b0fe605ec521805d118a23f449889f9143e28144c589d31bf628dc18a834112aa235c0a884910d0302ac2af825082a3262c15f8cf91bb225bc025868102a2033415b82b9070a0e0c2908aa10d522a0a0a8c87b194e116c2b9889b0aae052c42080b71c6e38ac0a88c288d03076c0df8383047117a62c381690b7906d634181b50bc912463188449946e0c544fc8a05145224c447e88c5148a06dc05282970fb21f4c3ed87d51512218441a87830ff6124426c8cad0892176c32d8345196911260cd85d7049232d20dbc315036e1f643e987db0faa2a2443088350f061fec1d2849118f232b432d878f0f360d16341824f0bc906de18a8297052a066c0ca8345089219642ad81b688930c543c78779103e1dcc1fa87a50ffa32b422488630bd2178c12786811495112640387a309da160c22447a587ea20e442f87a50922112249eca37126223f45228649074924ae0bd892b13791a3e1ae868f0e5d24ae0bd87f311b323645368dfa91b305ec46b89bc8d171a2c0dc85e491af05ec72248a98e8e32bc6a047f382f626f46f3817b8dce05ea04bc09713751f7e2808b690a0d1bc62938501186e13fa311c9fd0c4628ea1aac9cb139e182c4e1409793a20d5404b46cb91ae28ea35dc959131e32ec4eb4623941228b4511897f13d5182e32489128bdf1b945fe84c48ba31ce439e8b130d420d1a2b6c91703fd121e719846b0ac1109605482c514fd0f2629e88a8870f14ec1a843538ba231442a7435185ea1c22164c943059224f21a0c3150a1605bc05482cf19762cd4128835306a21f4c3ed87d5106a212c3fd84870736292c1388c9a85db)) (q (ReplayFast.packedGroup 6 0x24da019c6e71b521b9c5fd8ae506022b9404480310dce00cc137817d01ca0bf428580390aba1c2c063417d8dce1d8c143862105e221bc52684bf1926154403380630cce0cbc08c83490dca0f0420f84c5168e05f2137ca2d028b1c2c51540c792e626a40cc86050586235455c87db12b100e62858763131a23246e0826f0fb627a44ef83d90c0620dc6e18c8710a20a1c310867715aa1762019c08915ca0da416f82b5056e357c03280670cca1f9c45681c71aba18844378d6c80631bac0448ae5006200e43a8836f0e7a0ac439d85a5122e1ad4063824704c21b9c0a2803314361c34510414585fa27cc48d88e9075a25f44fb89fb12ca024c4cb40339b7e1d441b7873d0b020e2c31480e5004e0c24189855d0a161c64443888b105a20e44258cdf1a4a00cc27884ed0b7a05141fb879484df24d44d3832b12ad00e6297803181122b9437380310ea20dbc39e84dd0a3624a44028a250b021f945a680130d9a02f42bc8a030aba003c4688a7900720d1446082f30a7a3722018c6e715ca0bf45ae8bfb0a1600c42ae80e50e1628b44668905127228ec31186010cae09bc6d589a907ae0c9a137ca3b0cae28b404486e716ba2fec2ae850b15ca0da416f8aeb056a357c05d806708a628d4137897303922e34645884f0a9a20d42c084f0864f256405482c514f234943ba82510b06161c41783db06520c9c124879084df2bac1b481db003a03345df895906263494578871880632fec5ae808915ca0bf4515898d119229046e08935120228e46b48b0713d209bc594832b12ae00c44b883d78c4a0f54533432b888e20dc41f87d50f6a0caa137ca4106d20b7c57582b5017606ac1eb8bb715d9031e16f80708063142c16181b10c12241c2f28c8717720304063885d10c6219443083f71562212c3e5889519be1074343879b006209bc3c740898dd60222341c68314590cd610c8b7f1ae61a540088119061e33cc19a4b9382360e240078b3b061612446e34b7f8d2e085c6b94b4d8a3600446ac8562953339945204a85950a01a253ac67519162a6251ac45b140219d4645847f194e1eec63085ae9403116c5008a911c86382c073468393ae290451d8a35135225cc6fb86830c1229d45cb8b669667146c6da856319a129ee3038d9c944b146c6da85630f91280e20f8579178e22022d9c4310e9a2c4c47b85b30bbd1ee619087788f13348410e41e386ae09b41cc41978962065a084c7b90211065e45c86c680631e243c78031032e078a4f0c3f50bc524de4a984310e9a2c4c40288c0925b044c18848d7931210c43a68b13028e20162d383810e791f3e218874d1626118405e85b38b4e1cf2255c8b90f0a0e620b6c84710e61b1c13683910b161624525816d11710e464498873108e0e442df446382d216fa1c8c72f07221b1a0b3c8511562235a023c2cf0c021b0c36285b304da011a0a6c16f19b6059a076cd1b171902ce1ad82c112fd02263738088808f05bc05480b30b7a1eb416b80ed029a011a04ac82d0f5e1f5c3ac4089812a2b94044898d0e16263c49b851b09ba249c0a34189895619e4300850b149631bc3e788050156207c66f877508c620a43198aa7031229aa494c4dd0a362b7c493c3810ac5146e28d811b14f5158e08c8bd500f6169c3d2856291ef0dfc1c085de8f4b116c196451b8d56085c3d2845b0c8913762d28db508b21aa452a855703ce322c183864088c30dfc26e4089812a02245038a21145627ec4ea88c9120224d40138d691472142c5208dc10c02207c5dc83f707ea0a4c3eb883910be0f5c57680bb03562a3c29a82b9057e0b9417189570e4e2e0a149c50b0c022ee41fb884710e6224c20e868f091a1e6c5c9878e81130254044870b16ba28b44fe8905127236ec4eb8a3b0aba0c8c32b86010e32221c429882d173e11845654089812a2d340448b7f189e344c386855d145e28944e78a0311ee24a41f6850b110e214c4168acb08c2296a044cb4d012a2b94689870d124e146c149808914062ccc6684293939e2ccc2ef4089924e15741918d4b05260224443451b944a2ccc3e442939b361c645178b330a350226191850b0aba214c41687d710720d9c66f84d7198e00cc0448953145e24b4599837d05ca278415b40898646195c3008d9b15960e9444682930f0a0222496c9a3125a10d40a74b4d812a2b9438689f516662d345bfca5716fe2da60f38c8a969b249c05e4b3386fe1aac54349e18af2249e2d38b38924b049c690892701411fce15b8925057918b621a8294812b1b9c072862d0fe62d3424b84a1012a344437380e50c5a2d343f984970942025424e8ae51b5236646e381130c8e15542ac870b144228ac4fd8b3313c227a430f853d07aa10e44b8872707a22da204ac581145a27f45048a2314821574468809513d614f430f83d5087225cc1e8819916d318145594b4d8dce18b43f98ae51b5212fe22c84bf1b311fce31686e715ca2d342d78c43024e05740b0816318460c4469085550696019409d80a10fe52d36373862d15ca2ce45a68b3916d233b25a6cb4d16d336a45afc3490cce22846498c2315a52d363858ade826f05fc09b8ad2967f275c4d482c1064628b44b98ca111a6191c1a44b3980f604642a8855708e6308c0f3857f061e04f415287f38fe6117c00c821c8fe7116c10c80748c5b03943738ae50862) (ReplayFast.packedGroup 6 0x2544ae884711260c4c18f832101ae1604347872f0d1a053206bc501018e254406b8d831726097c64840978dd6007c37380971482288c4fe8a2d13d630ac3238c55006209341a48dc70b4633b204bc6eb012d05167008556812f0e4400f86e71b52188437380310c620394126859f0b46302c0a2842905ea01bc385809688531c2c4ea89a713d22b7c30183d905ba085c13e83490a4222840fc8b6d03260c4c556424d96be093204bc0970d7a23244ab898d13aa269c4f48935085202a41ad860307b2156c2af895d063e19843ba44299192255c4c689d5134e27a449a80a907b205bc1ad860317862b744ae882f095a0c7c1908a890cc217621c8c031003e0b8c19386e70dd6087c1268da886c3087c1718ac10a0e1f7c15b81bf0aae0dec290811b1a5d087e1718327043e0d52126c4bf1672017a10fc2e3064e10a207ec4ff0a02031c2008588812f025c4ec85191289025e28b851d128d021e27f850109d6021a037c70b144100e638589568067110421f84770991007e00f806f006600e400f806f0066179465c887712be23b44c840398dce093200fc06f006605ec2c08031003e149c375821f121211ec1c8889311321ebc3eb87e310be1e142178097057e00e460c409786c2025c46583eb0a0602ec07e82a91906396a23dc9c1196e27f435d8a22885f26d44f889cb129a260c18a8b3486c30d844e2894712fa31044d743919c7e1c4c710872e843f30bc01cc6e70ed9007e01986e7172a1b9c018803302f61604037803917f62d740ec886b0dd6242404b860d003d00e63b681d901c614ac17a870916ba17fc01c8b94812f16f44e6401f812e1c4c33f89ad1322145c1ec84b117560e444898897102e196432d884b003e108201cc039012f1c4c4d5403980721c4c4d740399c7638f43898038803f007c2df40398cfe22bc46f8911007226b2037c03300621b9c3b6847b012e1bac10f806f155e2c82037c52701aa0b940378503085e1c2204bc0310c4614ac23d803302f6160437580968c4711ec027803302f6160401886eb00de025a23dc6e70eda00c4019817b0b46167c171847b1c7236a40e182b901aa012415a825f04b2099c669864503ee09042a58a7480df01bc06a82e5125e372211cc41f0471179665c89aa812f025c4fe88db1445025e04b8cb9136a26ac4d6895f14fe25022dece5d129e261465d89b68b13202427dc55712661542137c5190129027e2808b11013e09ba019c0330a5d11ee1718c18888f19241cd8bcd12c510a62cf85a309f6107c56043d78a321d621aac59f0b463862193c379100108ae16082c712b507b64d0899f133a268c1cd899482db0d544e840fd92ea264c4ce82d7127d031e27f8501079a021e404855680671bac0198c0c808b0de41bd8e38806700cc022871705fa00c4063852701fa07b43fb80870561036652884e1047e06a2043c0310a4e021c5b483d70a022c442a6855101b618e42bc40c78066011438b8031018e08ac06c87f70dfe05b42cf85a3064e2bec709416d80621074528816d0352079c703441d96d215442a6811908b218e402f416d8432072419b863f056a116413386b881b300c402280c700661c5c17e8d8302362b1c37f80d90561031e01980450e2e00c40f6816d018e2da4193832907af167c2d18e71069709040d4432989fe13ac2a6432785fa0ac63858daa83db011411580308067011438b876d006200cc2938c2f18320b8c11580fd11560864137859f0b4600440de8e3103220ac433a847b08fe07b2158ccd30dad09be2808b111672037207ecd8302362b1c13785a301fa003a137c11b158e14045458b3918462da427085788067011438b8b5d0aba00c40198049045609bc15885090e161b2a161c25b03fd0ac600a8031018e2da41588e070b3e168c2088c56856308641718db7037e2bec718859f192509be3fb816d1b06046c56386ff0df6036457e8085183a324206cc0d906f20dec20f82b884571c5c22d8a0116d2329c2aa841b0226085c322826703c70c240bec243069505b63fb8d8302362b1c20884ff0a06168c2bc80fd842e334c6488047848629d2019c0450e2e2d74018852b05ea011c01980c70c8e1c2c5168c2b13d5031e10c83370c7e116427586b904ce1b5c27f404788b628045b48ca70aaa1eec20d8c2d026e03f427e88e108fe0fa2019c0330fed011601880450dce2d744ea8a2b131a23245208935120228e454c89710c0235a416680ed0c8e011c4ab80a90a32031c4f4808780622804043821914a20cdc31f81a908b2363435c40878a4e1fdc378808706f2360a023ccc901aa0b94647859f15f62d2a022c03103b201143738b5d0eda2754515898d1192290449a89011472255c3008d6901520b3c28c816f018e27a404a8c190ffa211c439889305c6328c5e485350b1616241ad81e31496011c4ae822b0f71031e25889130cb2196c0b6882d0fae10a2044c03b007a0ae2022c1d901c60bd4373876d13aa28ac4648a41126a240451c8c190c0235a44f48b5d00730f6428b84b11226196432d816d105a205c21080450f161352019c0cf0236140c563841080632b94044803100660dbc3738a071666369a019c03114121b9c68840318dd6022401886e70ec61af4572803306de1f3c3598b130e7a235c40287c915be160450186cd0aba234453c83450fb6))) (q (q (ReplayFast.packedGroup 6 0x26344ab835b0cde143c190831f0fc22ac42438c8c80b736fc02d870b085d03b60768972885f28ac51c89d5131a03b44b8435b93aa0d6c21744cd89720fec10684cc8c0728ac51c8c8d10aa296a2f2c597018d174645b807f049601dc2e6cd7f0b7b068c49681d2808702f44608cd1068a1f240a388810fe2030428780a9058a010c0d88d8a8b131b642cb83b28adb1d843108767070e0122115c9fd13d6275c4d4898f12e60c8c1158b788ac7164c293c5971c7114764fd89e9131a25c40068956899327144e689c71432270a256ca0713f628ac50c89e8847723043f88345017a00340a34231851208c411d8308894f077c034447b82fa077a22ac07b00fe098448b8311061207ec08981d2885f281c4fd898d084a255a214c2590dc510764fe8a091352263c485895884132a2c109820913c601da20dc5df15be334405e8ced110223045eb814684ef09dc1de44078c5607d41df43b385e605e458c4391945a28246fc89eb14762cdc3838bc486c30b8c5608521056d0d1e2d88bfb028a15942118331066a0db41b58e3903b72fec7088e0f0c8e19dc38581da866b108c0a48c15041d0c9e545854d116a324c10780111186138411f8a508497116c653842309220bea10fc6571895083e3fb845b194e15941f488eb11c2389c20a41db945a282450c89ea83ab0b9404041c79c220844248830e828b28ac4b48144830f2ca44d441459b7228aa063c031023222dc5ea8074806301ec03e87a4805304641bd8d210846302200fc031001216840bd8d4d0dce1bac00f809f0e9a174470b873c803f16843738029018e1bdc3d9873d06fe0df454e801f068d03664fa870d13f5031e03e879d0702158c711409f80fa2ce200fc49f0289002e3b182f100160a1c310852b154201242b640098dce231c37380091b51007601f803b0a0d0026373801d003e00c4004852701b21f6c063859f0b46061c04f81d51155031e2808b11018e20240e386cf002a0db406e40d98062002429386e703b6007c06c859f0b46027c3758e3906d6085c5438d5f122e019c22981a90c8635fc23f8a471bc9036629384ff0a0210041fe81c7043235c43758e3906d603645438a5f035231b20e3c9510136360c1b582a480131b9c0ed801d003e00c40e380090b3e168c0c3809f0dd602240eac01106d60b72044cde50a56022204fc5a30b3e360c1b5800e8113223c407884d10fa20f41258842801300c470381e7013e022400c8219066a12fc0d48411032238040ea800903790226018808908a619940a285cd007d071e373801f00622fec10786e7038d022601880891c0d076e37586e71b5200c40ed85a30b3e007c37382f1075a007410f85270c4a30646628b5d1c720dac13d8217150e0c246af8311122e0c4c1d98453185a07e41e486e103262024323850307d60c9c2ae8719110e214c5b2870b159628ea193ca2b148228e46708326843f00c40ed85a30b3e007c37382f1075a083c00582870c42061c295804903fe08042908d830fdd083e2d1859f16ba38e410f836b150e083c36b41db8dce0d840ed8da886c300c400f86e705e200742938625162233142808a6710121b3c1b6835586d638e20edc031003e1b9c178801d1c0e076c0e3c01f0062071c20e8219066e35ec31f845906d61ae2193c98d134e255c126c2c51705087e5ae8e3906d6085c6c187f708b629a4322820f8c8e19dc107870b0f5628ea107ca39122627a20edc763050e188452641d980fa01ec08c8075065a0874239852c838f00c4073801d003e381c5b48a910fee027e6c1811b06da0dac563805e811315fc08985570fbe116c01d401d803e0da4373803105be2bac06d82b5003a167c7308917150e36a200ec01d003e0da437382df056a36a46af806708a6324c2408337038d0076018801f05be2bac06d836911f60ad410f832703b6107c00e8455080e155c2a681130dce15fc23c847d0902129c470857b0ec60a1c31086e4803f007c4f6406f838607fa00fc01f006201bc37380e50dd60764044859f0b46053404f8da8829b0534520409f8c620bf435e870b13aa22ec04f40898dce1bac01880890a4e007c1b08da883b31b9c375801f011200c42938da9012e0d541b041bd8daa0c3a0c3c45b08361a5c6d7409f93f628ac464898d13aa25c449a89a71b8606c41ed8d770fc221443ea8b8d1956239c330408980de007c01886e701ca1bac0448da905fa0254126859f0b46027c0a6cb3f19d9027e17e870b01290226373801f1b521bac3738031049a167c2d1809706aa106c008800f0dfe022204bc37905b902564fd89e907b2370a037c01f0062025c375806f13fa288c0a686e701ae290404a8b430b3e168c04f414d80de288c4fe8031003e025c37586e7029a2d3a037c06f0a5d027e29386eb05ea012c0c3827d026e2d1c612810304ba033c6ba80b6812b1b9c29386eb013e2c4427f850105ea2ce41fe80cf0af222ac13e81bd168d01be018801f012e149c375841903b21b9c07280d7029a01bc1b085a318161c2c4ab89d5134e02541ad8219041e2574450831316d90d865af8b110a022ce42bc414d8dce149c37582f5009605345af8b111672061a0a6c04b0b3e168c0c382dd04fa14845a340d78a4e0b8c10f8361064e2c4406d8578812b1af44fd8a2b1192255c4c689d5134e24d4480851906b6) (ReplayFast.packedGroup 6 0x30e41be834d1a9a08b402480450d52127c24c853b1b7e19b42a685570ba613242ac85650846046c183830302ca0c8c1f48e2707da22343c28395072e22ec1358b7a809b36fc524871880930e041bf83451ab21184009800f0f922b7c668801b0cae2862022c37d0b2a1ce433b838100861aa424f84991b7e19b41a984c9095a1564211897b06460fb4443888d0fae1e1402480d90aae0d341838303008901261648182808b0e4c13582450326053c69d829c80870e041bf834d028e118447b8a0315be334421288c080730e041bf834d028e356447b8a030026003c3e48adf0fe210b400d4029803e039401480a70b2205ea014c6eb0dce007c01485910a463124280804d00721d940218b110b3234f42bc836b0091010e2c88501009a0ca4275856508460cc4047830906d20dac043805f02f212542e94039803e00a42c885230a02010c01c861f02a500e6014801f0a4616440218b110a0201342bc80450dd61b9c01c8d6f1b5a096402e80fd00b6189417a891880bb03b42e28e1111d6018c0be81d48073164401c404d8232057c36740458dd61b9c37880d701b62bec73881a30b7a0c22021c01f0052164462484eb0aae046429183290846023c2b485010dce010c2668da88087007c0148591189213ac2ab81190a460ca421186e700862a7446e8da880871b9c2c886eb007307246d440298dd60394373801f00521d9402280430b02164c2cb804d0a6e2fec0c38e3904ee107437e873106260cc42b285d502f200e2026c6e706aa1bac373804d0ada0dc411d82dd1b5101362d88bfb066a0512021c029008a007c3b282fd0dd61b9c0218537151a166469e804906da0dac71c84b90746172c2e98709084605e4026404986621b3c45b808106120464089857b0cda0f92021c029008a1bac373801f0092013c02e85891b5212fc2e2866701020d241b68042810303b46af405d85fa00a402286eb0dce01241588094809300a437586e7003e15b4024836d1b520d1c1934049803e00a437382f10d9e044c024833100d20a04674404981da36a2022c01f0eca0da416f8aeb056a012402285930b2e3982022c2df06d2007c3b281ad008a05e429c8d3d06620eea024c25d04ae0c441df81790101011616f8369003e1d9437586cf035a30b417581790a76138c203810280531bac373801f008a1d8401485930b2e025c02485370c3e130c3848b8f0852017417b80f7154a372c211405d8c3e10a431481f08093025c00f80290b2e164c02282fd0dd603943738049012a1c2c0a64049812e007c01485970b2601143b086eb0dce16c431081c70092106c13e813103b610a46b78dad098207ec02e82410ce5076e13e86210dd61b9c22a81db1a6a0172098c13105b9025e00f8029008a1b9c2b180970a5d00a637380291b51076e13e84550dba21d423d8672835b1b3c04082b68053011417e86eb0dce007c25f80ed00521714108866705f629a41a48b2f082e122c0d681c7012a1c2c11541c78ec218841c341ad897e106c2d880c702630d341ad870b090d00a6375801f012e00a40098579083e105c1f383610572122c172823a808b1b9c00f80451b52165c37385931c721bac1078217026206b43118dad03b504c618483110226151c2a5817d026101163738da90dd61b9c00f804501da07240e3862304ce076e33a824311d6075631c81bc839303b436788b702263084125817d03a629443fb40ed80ce159464940df80960bd46e44045803e076c29b86e717f6039401481c901be011425c88b508b215642b2842311d6384433b8a9d0c8e07543858a2d147603b44eb41d58c4a1104025870b1412275c4ac8323059e20c206fc01f0dce00a40ed86eb0d9e044c61680df03aa22d422c8565084630840be82fa83ab38e410b8a870612245c2e841c9803e1b9c01481db0a6e1bac5158d690392011425c88b508b215642b2842311d6384454e8647085e189421c844107a2012c30141c98dce28ac6b4801f0052076c37586cf185a037c217864703920af40ea82b481bf14dc31282e301be1c2415b88b50b8e0f2404041db8dce2fec00f85b1028a076c2c083358e160e42107c379150e085c48b8af5057a0ad41728ac483b71b9c6d4801f0b621b9c5fd81450dd60cd41078413082a076c653420f89ca083c0d681c70c460fa410b86750482090c4708dcf19221fda107c8b70bca083c1938c151166076c48b85cc89cb13940d681c70c460fa410b86750482090c4708c911c69139645b85e5041e0c9c10c88b30846076c48b8e30866b007c2d886e717f605143758029064e15a4211821103b6011419a88b702fa074c125873283b7108c10885690aca076c22c833502fa190a266cd5d1142190202dc05b0d0501362ff804d0c8e38446df441d8eca14dc54682eb09c909de25e85c3066209dc569806887cb0214034874107ca1fdc2668e3880731074688890b0071013602682b1145628e46e183d1180d07c630f8c2f03e2106c37186e504c2078e69a81e2885336b421483888c53187c61781f108361a5c37141ad8aca114c7368dad035a0e22098cc3d0262399a304c60916cd071e1c485970232363c0e388028c47334c70883890846165c649444f889e120a216c32304e606c4216448793fa28244eb89a9131e2564212c32308490d6e50389fb1192290449a89d5134e)) (q (ReplayFast.packedGroup 6 0x7c02d81031b51016e00f86eb0062128425285f5093a164c03f807d0df6016c54088eb16d211fc59d80a71bc9016e2cf859300fe01f4336802f014e22c459d81e718460874648400d931227dc4a9896d001a2792018c05b0dce007c0188da908b21a945fc405d823213ea018c01f0062016c29786910b8a013610886670c7d011600c801500f60db435b8044806314bc02d801f0062013430c86e700ba171437a86fb17b205540088e75048212a202ec0c700bd0136018821900b61b9c00f85c50dd60394026834d01b20dec1b68119061e0c4c11f8191038204fa026c0c700ba090473a4031803e027c30c805b0dce03b42e284c7006201345458149001e1244254404d809a229c22d88ea8063171403186eb0dce01ec01885e500ea0a940aa80b90dea14ec2e9409f80b61b9c00f80ed0b8a1bac03180fd00f600c42f28075054a057c1b680b9013e14ac56c40fd81b222dc07b845b00261a9c475409f803e016c37380ed0dd61714031809f00f600c42f28075168a0a941a6815f02aa05242ac80a301720c4c07280fd0bf6103c612813f827e1c2c51d89d712e6195c308413f947214d44b889d50e4e0b043be40fd81ca06ac0e88c2501fa1c2c51d89d71352195c2578ce707d903f650389fb0a6a27544f482c10a1a094204fc09f01b201740be8c20813f0dec2f240818236027c545405b803e016c3098081027e005400c8b2b01fa01f434d8b0d0052163c2fa81c1039a063c667804f0712038437587630dc60e9c1d0839f0e120c3c50e8540828b05144fd414780ca306a0a2ca210a16281a09fc01f00b6184c07e869b007217d42ab84091acd03f602d86e70102007c30980fc8263079c2bf821d027e3242081c4590261016e373805b020636a2098c6a51545040e00f8a8108b22da42a6409f9b3e2e8202dc08100b6027c1b6836b0021027e373801f0206186c02d81310032007c375809f1cea06a403381e716ad04c600f81030c36016c373801f0dd6027c0088e75069612a2081c0810dce007c07ec0d906da027e3758b3880b7020400f809f06da0dac06c805b1bf9027e373809f1b52016e00f86190dce020407e811902360c1c02d8ca716d229a207ec01f0c321b9c04085570aa211cc22d8b690afe334c09e82a500ea016e00e805a813f1b9c040801f01b21bac04f40d98086148454e85f681af099c35b409584c617f2040c01f0102184c06b8b0d0129035e04086e7116e007c30980d700fa01fc34d80290072163c2fa8409092a01e40e0818f184e0c4408980d90ec60cc46e986da81b3184c1188bf10dd605f206bc01f0c26025604a80fd0ec61b9c45b801f0c26035c07b80d903ce0764021801307fe09fc34e8aa0812b007c309809501fb2cac44f8010812b1b9c45b801f0c26035c07b80d9012a0f3419685570d3a044c2fb857f04ae120423c86de81ef00f401f85fa81b315342a8811900860f3401f40d7916e017434888a1114e044c55f40958dce079c00f86130bf617d434e8917043a0464375808f98460c32040c01f01021b9c45b808f012a01f420684ff0a0e14ac06e82df056a1bec0e680e71c4e17d204ac6e7011e36a445b801f01b22da42a68ca70c6a22cc00e408f803e1b9c04a80d7011d037e37a83b8814f1024527408f8dce36a404a801f0dce22dc0638b6900ba12a430c808e812b020400f8a8b014e025404b8dcd0a9a01fc24f80390896126c5ad861b0662300c2fe40a78dce36a42a8811901021b9c545801f194e324c1978c15007a00fc45380770bf6383402d4081803e020405386e7116e2da407380f700fa103454084ff0a0e037c29580dd0df62d6207bc01f01021b9c45b80e7014e2da406c80df0dd62ce46118a971bf9037e0f38dcd1a1a0f3c239857f114614c206cc8b7018e12a400980110039029e545854d0aa2029c2068097093e38045ad801c814f2a2c2a886eb0dce044c08c80a71bfa082418481d31cea343427f86fb010d029e2a88113023215345458ca708a6007461081d31ce90206040801f0dce029c06bc0d71b51029e37380a681af2a042368b68814f007c04080951b51025e03f807d041a153204aca8b0d4a329c45980788103007c37386eb116e2ce404a861901022da4611805d061237f40438213119d020600f80950c321b3c08986e70dd62ce445b80811bfa021c10483ff007e0c240e98b08812b1b9c04b8b69012a36a204bc6e7010236a202ec8b7018e12a40098011007e017204ac8b7003e031c254808f8026016a043c5fb0bea099435b4081916e007c0638ca700b6186402e803f00bf22cc353801080bb33fc726405b881e3934026c6a71c7101262fb81cb031e0f8c5bb40458bfa39340c783e2808717ec48b85f48073127c24d85f4805317dc25185fa803f007c014822d0e9e165461c817b1a9a0dfc1c086e701ca1bac01380390b662c4c58283231ab2280c009800f0f92010c43682c1038e194446987f0807300a401386eb01ca1b9c00f859502f60bf461c83810e9e1ce454e837d06fe353411680450a6e34f401c84b90d52127c2e585d30cda155c2ac842302360c1c6b5830318a6037c14782450326069400c83e7087217fc02489cd11c624544b0899301262742024c323009900e61c0837f0af2003c01c80df0085011601480270dd60394373801f0b2a1d3c39c867702f6) (ReplayFast.packedGroup 6 0x1554134811d00c6088209fc6af14e5029e053801282771ab46f1413782e62f02098c8530bb606644c540498b4a169c02441038d5a0ab207ec699153503ee4ea8971137e2d444c640f78b4a169c00940ed86460fb41608af281bf1694354856a81af08e448b82c281730aa45688394812b1694571408f86e62b2202fc6a714e501363528e0e8093103c02140458d4e1912014c00b0052169c1c0889e8053002c00f80290c261d342188b130d322dda014c00b003e0124022802905460df402f804d002e046c05c8af5061616945b08a030e8a332c28d82d90061017e1be8bf5039a32fc03885f70e061cea026c00b009200a41be82a3003e013406f85a51406332c3818c5e809b012401482a30016007c02685a514061abc5a440498016007c3a8836f0dce353462f83cb03d21694008800f1be900a6005801f005216842d280490c32022402f800f06fe2222044c0190022103c3578c6a80bf002c01485a101c2007c02486190c36013c2ff85a5008a02241bf851b18be1d1438087030dd6017a044c0130d9a107c05e85df068a1fc400d803f09622214436805b8c922aec68c8b228093002c01485a5003e012402d800f06fe035a024c0111ab21abc024405b801600a42d2801f00b61d14076837f18bd016e022800b0052168407b80e10b4a007c07686af06fe146c03b85f50e760f342fb809f0dd60714027808f0112016a047c08f0aa902260898c2d011234e404a40f7801600a42d2801f01ce03b600980f681cf1abc03b83ff0be900a6022800b003e021c05c802901be004437a8ae281bf007c30c80450172007c005808701be004c366857d017a0d1400d86770d46182c43640df8016007c3568079014e298407340b9803e002c043801502362a2c00785570d5a11642258a610261021e1bf8b6e80531bac0268011003e002c35685f5081a038401481c10b1e2984081808715c5025638280f88113044c616817f01f5021e02786f70df2017e6e4805b8a3a1c34358404d8016007c07b804701b22dbc00940478d5a10242fa40458016007c532874f0b2a30e439c8ae30dce0dfc33b8d5908c223dc56f8013001e21b400d864b008a186c30c87f1068a2f3468c8aba808b002c61c801f0b2a1d3c571837f1ab2004c07e4031828e308c5d4400b8062002c2cb801f008a184c02685a310de058c08c807b0a2a14bc3488bd50eed002e00f8031008a184c043800b16560042005c04d003e011430987630062021c02180470b5e1014005840b01b21bac0bd80d70111011e0438047002204fa023c69d04fe2c9443a85c307790116018804702c6046400f804d02ae01ec022861b1a421bd437e828a808b00c402385a3009a058c373811914a6055c0b0859700fa160402d804507d6103c1e687bb0ab2025402f40458062011c2cb85a300b6276c026851502c604640228bd5003e1b9c0b0807b0b0217d42fd81d1075a02e403a8af5014218ec05187bb0ab203b43858a09144628ec06f89ea81db28e450389e91442037e26b8af916f902e622d83cf0d121eea02dc031008e168c0268163023201145ea801f0dce294c2cb81610b02016c03a80a1024e357c051813b08a602e43dd83d50ab22c9c23c8bd107d6037c38589fd141236ec58140df93f6281c0a28b0280bf013c4ed805f0e1627ec503851d16060bcc5c44095875a017c3858a39140e27a45108ab50efe2df202fca09144628ec28889ea80b7011422d8031008e007c02681630f760ffc1e7847d1abd0116018804702c604642d1807b009a007c0a9807b00fa1adc00c80451a9e0122023c52f0dce00c400f804700b6040c008405b803e00c4026852f0dce016c02f80471c721b9c023861b157a12742528a811c2a074432288f514ea0da416f830501bd017e04380d9008616bc20584f91b0622ac023801080b7007c37586e70b22164c02d861b0c32011c027841f0af208ec13c83b280b7164c06c804300be164c0a4813e809b00c400f805b0c261b9c043804d00322cac00885970232058c0938bd50dd6308c0a38b54809b007c018805b0c26021c37386eb012a1a4464e804d115a044c0768597030503b606c814916ed025600f803100b6025403d8154812b184c37580870dce036404a80f7001e035e04f8af4812b184c04380d9002e004c0a6869d013e03b43b081e30db9021e25084a50be9016e3738031010e016c08c816317aa36a202dc01f0062016c0438011008e36a2043c01f0dd6016c018808701ae02540238e39023205f403a845b0f762da431e802f0bda238204ac0d7010e00c4336802f123a007c30c861b009e1bac02d80310b5e37f404a84f91a1a13f408d80a10dfa04dc0de813b020202e204ac095003d035e00f805b006236a4293804789521a9c10b86450a96011c0de409580b600c443f809515ea2e64188409581ae02520a6c5af1a1a010a043c14d00b600c400f8087030e16bc02180d91b0634320c3c087029a007c37580310232060e0b1817d01ee116c3dd8c23061505f60b08163124905ee2d78ce30085021e0a6805b0062007c043817b00f6310c04f80d915ea34320bdc01f00b600c46fe81558232058c0a9c7890621053600f805b0062165c02180d9027e36a40a4c6a7042e191457a845b007d04fe2cb83e101fb003c07b40ed84b6095c2fb409f84ba09842fb405b8dce)))) (q (q (q (ReplayFast.packedGroup 6 0x269404389bd177628dc276883b107e20643c2871514620474074896e80b718fc5e787210221010e1e6816a801b037c2d285a7001a03dc20f800f002200fc021801f005222145c3871510d9010e5ef800d8b42037c006851b013a007c07381e90e8a04b402d8043034a1c3c0a2405b81be007c07381e90d56073c37a85f6808703ec06f85810b4216942d38247001a146c04e801f01ce173c0f487510e8a04b438789b511be24444dd89ab1362397c02183eb09da20dc41c8ab11106211c0a8805a808726ec0218619135a0f640f08b7c81f7003404e80df003e017c07381e90e8a1d4428d89d5137e269c4b8834f058e039c2e780df003e07a43a28a3900be1d4428d86eb01f504b606f809d003e003407381e90a3626bc3a28e6280bf186c02f40e781be007c35585a70b4a1684131825f01b22214322861916010276006809d01ce28f428d8e0881cf1d2c46c409d81be1684006851b013a2b9202dc021136a26ec4df8e5f117e0d9c2f485bb03a231bc02d865d0f850276006851b013a2b0c6f4409d801a037c2d08a430a36160404e877103d2098c66988850c8e0fac50289d3137a28f4276831918621f0a04ec0df0b42281451b800d0a3626f44e98a1f14861aac2c080e7103a073c2fe8af707d602744b786ef13160bfc472409d801a073c35585fd07d617dc1c1851b137a037c4fc85a1140a287c52185a50b020b5408e861d1316205440988190a7e279c20783150faa20d442484b108b62cd427785bf013a255405d81650f6d039e06f89f90b42146c4de8581134a039c3fc8813025a25bc71483eb023904b628d80e91379047602f861d156a279a074c34f190a12ea073c83514c628144d284ed069e0fac4428e29035632244b740318e3618fa006c0df001a00c400f8751124500c600685a101be00c45728dd50e960dd4199830904c21cea018c00d14b23752006c0df001a1a84018801f0996173a02dc55d117e17a43cd83250f1d013e06f89f88063168401880df15ca00346e88dd48063047400685a5009e077c59580e71c8e005c06f837f023603a401881bc809f037c006805b027e013c1c180e90291013e06f89bd0b420be402787150d61013e02785a101be14fc2d385a5173605fc096813500ca04e4652855518e2240a09fc37f01d21bca02dc617027d003606f800d0052061c00680df003e016c01486eb02fa1c540a3860f12bd016e00680df0052016c0c3ca2f0e2a26ea02dc0df001a00a400f805b0dd605f64dc89cf0d5e261c0be818712d505f6139831503320b343878adb14660d343a28c5e80b705f406f800d0052007c2d086eb00b61c540d2c9b50a1626c202dc05b0e2a18643578581135626c44bb8649028e22f44af85db059a09cc4278859106a1f2c0ee81ab176217e202dc14700b61c544d6405b80b61c544d5405b8e2a26d44af84b100b505f606f800d0052007c4fa89af0dd625f44e286af0c9205f44ec8619169227144be83151c9618444b28187838a2dc20becb3112ca051e30d813e801b003408eca310e1a2c52017ca31146e19244fc8a0513a6287c49888fd118a290c20c8abb005e213c42b88510ab6157c41a884b10e213b425883ef16a606a42df400d81be1684521800d146228dc50f898b13a628a4572860106fe0bf451b8a290cf2037c4fc85810b42281440f82471772000404fc67917720fd41fb8931118a20dc42e84f1034a29aa000ca370c9228a433c8931118a2144433893d0caa194c00080570f2e208c3e88205030d0036357800d01be16845218581146228dc4c58a0513a60474307809e823b1abc0e6896e813f341c0cc82cd04e6213c42c88350f9607740d58b0b09d9003606f85a1013e2b9406f85a10b0200342ac802e8093289c4fb402f93ce28c451b8a1f140a27e45be82e91575003606f86f3013e003401787350b4a16842d3817d081e0f3400b8555023a14943388728801b168409f804f0b4e1abc06f853f0b0217dc02481cf002e038417c8dc903960032017c5a50b42169c04486af013e037c62e85810c5e07140f8802f0bfa103c0a383cd089e09d42aa8069025a074a0f8c62f038a1abc2c086711a72074c13482370441074e317853f03e607d46658b9b131626f450289d313f226945418954813f168404f86af00e5061e31981d30bb1027e1bf873b0ee207c404f818683e3226c2a3839c830f1684039409f830e0dfc39d8771013e1c7c18441cb93ce287c4e9896f14fe25520c3c37f030e0dfc39d8c5d03e200bc0e584830a961c7c0de41cb845e072a0f8c37f0e361cea0f2c07b00fe036460f41e387021d0a0efc615192d076e1778c1683b30dfc0ef41d5841236f20e9c4890789074623584650b75073630e8a7283972b4c25341878ee21cea06fc6e90dda28f470481870dd2146c06f86ed0393249c6f14159994e154420881590fd5071e14181a1040106b61bf873c835305a445c41878dda061a0d2c0bb03562a3c15e89a483470a0c10082410dbd063e00882131ab20c22039ca31146e19244f38a051462287c51b80731451061e3748dd483070ddc2be40458d46011422d840f110a148412e81e90da618fa022c04517ba097c0f4417d8ed6010a0bdc743020603620aac281076e0794122415392de274c698898a829b1abc5b7873906ea1dc20a4caef19e1051e00b83cd0be2) (ReplayFast.packedGroup 6 0x1034205805d1bc503764508a6881af2ef44048a8b0aae1c7424f87b2814f127c0534097881a13fc3f586ad152a01f40678529012e33ea05ec0bd0e79031e0698d80817b1c740ac4073983e01cc23a4071939603744e84001801a037c0008071143e2b9460f86a30e7202f422c8a811c2a031c3228dd3146e20842fe83eb0806279c33a84590c8a080c1a689bd01be27e471786ef0e42274c55a898b0aa6205418a81050fd902f60008071001a037c57289bd143e290c0118de7017a022c60f8de302b607bc1a686a3137a037c4fc8a6d0aae28dc22286ef131626944e98a051bb20c5434080e7078e0c543ea8295052e2ac449888fd118a31e4472896f01ae066c0ca84350ab21e3c08b877303822c2c3d340e78fc21fec5f48c85035625bc2fb8c670bf9035e55887d50c5a1352063c459153e38545ee88210bed02f660f86a30305026642086428117307c35183850af9020639c80738e3a2d12038c0010046003406f802f00e20722017c02f1bc60e046b681e280e31aa422c8a550aae079c0898a84809f0a8c1be8db5018e280a017c6a90e72116452a8cef0e420844320401b8682062c0eb40078f261e3c003802f018a342a000cdd501be003400d800115ca000e3a58d848003006c0068003145222a451b860101be000c00d8ae5001a365445486ef131619dc4fc89d3148628dc1be8a291462281450f8931118a01cc00084190c9234c4136824912de1b1441787b10fb221cc1eb885f12aa29ac17081ab00e100866ca837d1a821ad2001c01b0046003406f8ae5000628dc002c747100a0c6a001c0031bb212ea001c00d0046006c06f8ae50d7a021c50289a51462290c00287e1106e217443884bb146228a450f80df13f2013c00680230d7a021c24289d3126223f4462800310661f7465586010cf202043458c6f14961b0c32687788007121435e8a4519be013c33c80210005001604584ba800719e44bf82a7000600144f081b907a6217c4398080811728a43008ab1090a28a433c89d3140a037c4fc8a1f126223f44628a43011620ec41f8baf10c21fa40408b910d161fd41ac890f021a292a045ca0501be27e45588a43143e337c57282fd009e214435e8931118a24f40db8653018a02943bd81090131021e35a81e31bc50206138864f0d8900860458021009e0d5c525805b0c9a320202dc08b00421b1436181251171006e006801b0e961cf45718e68805f1e6c3b980c5035d006e723800d0046006c1518d9506fa1ab444f8a02803702041c08023027600345dd8a370dde016c0408381003600bc0a98a3080b700345dd8a3701020e0400d802f069a021c50f8a3113a619f432486ef12de09cc4d282c711fa23144c581310c221ff4439831f06421e02017c0230c3a163a00dc081070200345dd802301be00bc33b86ad001e006a017c6ef017a00345dd8a3701be008c0068bbb01020d341c089f916ee1214521805b118a23f44988a1f140a28c44e989e71316010c0178abb1bb233f42c388590abe156c2da84aa817b037c011800d177602042ff89f90c5e290c05e85510ab2010c67e40bd8702046c6f180978e72025c03c81c10bfa126c053c71d0a99025e06f80970d12029a04fca37010f183c4b74081801a1d0c011889f0275016e30689e680870f644f3401b817a1b340098011068a21b4305801a8047037c011801f001a00a403d86af16de1ce41c183750dea05ea011c00d0046010c1ba87430d563752021c023147a0034021837f1c11010e39e87430d421dc2018c955197612ea011c00d0086281401186ab0062304a011c0231c8d01161f58ab4804700341bf873d0e860984011871f1a29008e06f89f9001a016c4c58043013e274c502809d143e376406b882f0f621f646558087134a037c4fc8a371452146c518867900fe020449888fd118a01ec5228649073634c44f383d7008a2ef44aa84fb00ee0fac2948105031e2e4457f85010626219405d814f0f32008a06bc00d010e010c514809f140a027406f89f9143e2ebc43080d680631ce412f803081bb2ad44e140d786fe304c33b807f001a146c040808700f629142f183eb0fd613fc5de80dd03da05b431380f301ea2e0406b896b088e25b2022c3fd1779010e06f84e700860114572851b1ba9013e2c38d92808b010c273800d029a021c6eb8b6f04c601ec03f81e515ae0112021c04309ce037c572800d013a013c4e9809f86fe07aa027c04309ce037c572804f0086037c2738a43048e003428d837f143e28c402d898b000328a451b8679126223f446282fd148a192400085870b06292c0b3887119461b0c36282711172062466f878310d100065228a29146e19e417e8bb90002027a02dc33900b500065588a4519be000204ec6a1152502263d08d5280b707540ec889a808729644e980df09ce1abc0068b6f04c601ec0438043009e097c39c8bbb1486287c04e89bd146e022402d8e448113160c2c3824711fa24c43cf878d149601fc27386af04c60e0c4d288c504be0d3403d807701b202242ff8419039a25bc13982c701d21fec4388399024616dc67a80e681d30b1c13988fd118a2ac463c80e90ffa1f143f1819105ce064c6bc40e98242039e68488b90ef20c5c1c94043802e010c2fe409d943e013c273800d16de098c04380df148626f404e83eb110a391204ecb6f0706)) (q (ReplayFast.packedGroup 6 0x6e50a8651141d006647f89fe802f19646a1400d82c200ea004c04b05de01cc00685090a6614a429c8008801b110470283ff19ad002600e804b05de01cc004802f083e05cc0068281068208fc1e0400d8012069c1a0839f00960bbc039802f083e0db410d815f02e603e40ad816306ee0074617801b002e003409e83ff0112153c50940178146056c0b1834d00d202dc00b80190de62f3c72340198cee17cc044843d08fe2c9c394854f18ee0064015402f83fe07f414081a6801b107c006803c805722443978a3e803b006c02582ef00e600241d483ab03fe0d0420f8e0502be0db41bb816302b614f429c853301f206343b481a700ce018c05b8017176a10f42f98bcf08be155c509401b80960bbc0398009050e35941a0841f02e6006c0318241046608fc0aa83c11c0a057c29980f9016e2ed400e85f3084e068a00ec43d0da2319200dc04b00120a1c1778d65068207040d3400d85de02b400640098dde002200ac2ef0096006c0ff4009801214f45098001174d002600a82ef009603fc58b802f03b602d405781730056013c030806f003a01f403d80010012008c019407d803a013c00a81db02e6012c17780ff016a18740398013127501ee03e8033971e10fc0198477038e01a200ec01500960bbc07f80af0056076c0b9804f00c201bc37780b5005e2c5c01f83ff079a01ec00e807d8c4a284a00ec01503b6012c17780ff015e013c0b98061007e0ffc00982db003901ee00080090046153448f8b8e80df14141fe8950809f01bc015804b05de005407f80b5005e2c5c02780010012008c03d828100d212dc2258737088501ee037801500962c5c17780ff016a00040048023015e00bc0ff8341031600f40d083fb1ab601a2037c02f009618742018441096e01a40d082810681013e14880e5142500ae025804f18e61874015404f802a076c0b9804b05de03fc0578b170076018461a804b002a076c0b98b17009d01860cf8d170021013e281803b8b5a00042d7402f85de02c40bb85c8802b01ec00a802b8c4a284c011c00100c1006655889ef009a135a00ac07b009e012c00a807d01a605cc048802300322522011c04f05de00540b985c900f60344025801d853e2bf200ac07b009e0bbc025803b0b9200bc375801d0af2100463983fb094600ac00a80cd0dde075c0ff83b5074e1cfc5d3401d809e00bc03d82ef009609ec1a081ff033e070c01180cf07fa13f400e403b80f6013c177804b016a02bc05880ef00fe026c01d843f07f60ff42bc80e104f601ba03fc019033e2c3c008802b080224ea01dc09b07ba0cfc0348281007501ee02782ef00961874039807b0af2100c0178441015e12645748ae101c101ee30e82ef00962d8c02780cb02be05cc03a85c907fe02c4220843f08ee0cfc6f7806880e7071413d81fe809f013c000853d142501760008a12809f14f4739404d820e285201dc03103fe0edc15981d6806301fc03d827b03fe14841db402f85de012c2e48441087e05dc23b833f054201a2011c1d700fe01ec011402b807603840cf81bf03f9008e20b801701c1003606581731851001600089b28007010c4fc40018002000c06f801f005229944a1400380021654001800d0d5204ac24780050e71003601180010b2a000c39c873d0d56378c1c0800d1bd1008e0008749147a3824001851b0391008633388f30db900360068000800b1d4c7074003800600140108b13146d0086518800500061af46ff8095000216547274005800a378c00188051bae00042ca873d001b159c5a24005801a0014631400d947a00042ca812b013a1abc7274005800600042ca81ac800700043a48dd48003000400680df003e001435187390ea2307c07e80030052008c0158d3f0c6e00842a88501005e1c042fb402181be00040148023001a007c0028c1f0d461ce43a8800301fa00ac69f80210c3217dc2a8802f83ce2da4410863e8057022c22c8a811ba60132010c0df0002003400f80050d461ce40148c1f03de008420786f50be9008606f8029003e02543a88102800b000c00080df0052375a001c6e70003000451e80031c11000600189bd01be27e450f8001001a00145368a37004236d43548459167a2b1c52b86ef069a38bc11481050e42262c4e983eb0802190418a89e70406394c55a4021800a000c50f8001004600346f1802101160e14609867701b61fac1f58a291746274c53689bd01be27e4522802f018e2554377802b056e262c0d582bf062a02a455485e6805f0e1405e40219bc626f406f89f9134a00843f580d302be25540f586ef13a61e1c4c54021934a26f434289d3069e0fac0108a291bc629b451b80df13f2291401786770bc6218c40d8ab513ce031c018402f9bc60204609402180e6378a002ca310d7e000e0008023001a000c0028a3d009e36c2002c37d0e7a365401780a71b2a378c0108bf70055000e00180010046037c00281c90d5211645638db509ba2a8c089811b060e037443d4005946237fc001ca1f0002008c0068005005e28c406f89f9146e192402e87eb09fe000c6f1808714520e6c4f3852901ad021e6f18095012e202466a40038176000c4e980df13f20e043ce8119100a034c33b85570aa21f1c4aa84450e46262c18682d704061eb4433863280bb28dc0178a3101be27e402e8a29010e0e6c20089e680bb) (ReplayFast.packedGroup 6 0x252c00e8c2f13ba145c64c8a15003614ac3e0802b01c5006e64c8a1506460334505807d026200644a5801d185e27741ec851713fe1354414882d106a221c6cd83ed0e1e284400d80dd0027004c2c0803c80fb32645d2401d803a28443a68c99142d007664c8a15019a282c00c894b099e195c00e8a0d0e1630ac09889dd0ea2272407283ed110e214c4168acb14b6024c076807d0102266a00cc01901c9038e508821f1419006600c85191416033601380a98dce2e94098401981c6133c3738a1501de0064189831d000a02a4013812481530bc4054875106de30441dd40a9942a133c09240198dce285407782f101520b144cd86e701c2285c00c80270ea203546a680cd01d602f2054c0a904a103be071870b0262009c0778a0a81bb001421880dd0e7103e61be873b094a11245f7816102ba1fca006c07b004e0dcc006405180a21ef40dd40f186863642073c1b114fa35dc1a683af026101de07080771461017602e8e5881bf25bc11189a4807b283459b89dc802f00f400b4029805200f46a240d9807a03e2003c029007a001a02dc02900b5035e01e832a817300a401e8196806b00f401a40b3805200f414940a3807a02ca050c03d04dd026e014803d1171024e01e80290869022e01e8560811300f401483a480e300f401480f080db00a401e809280bf00a46374057805200f45254051805200f43cf4049807a00a43cd4047805200f40364039807a015a01bc03d0ef100ce01e878e805323f409c8028803b0074070402b8c360d42011c219042203d4085845100d100863ae86630dce1bbc4c58021004600ac39486ed007218f432180b51932226c019810f01be00dc0a58b1c807332643ae86630dce1bbc4c58021004600ac39486ed113615cc6cc81350066151414280111636043c58e803680431d7433180210d2218f4015872908e63264540889b0ace131410340238dce1d74331802b0e52326401185711136159c06b40338eba1b9c0118ccd11350086348802080570d0c64c857109bd00863ae86150cc62e2c010401d8052004e30d86a30112004c000801991f22852009c0190c361a8c17a802b00a21ba4044805f023a039c2fb81c10136009c00080e50dd6046c37b8013142a276c00089ff0002013435185f7035617d41f580490b0200cc60f8657069a0e040088039008e1914183801d0146028405d84f310560aba00ec0ed003a0c02024c4ed106e20ec41c88831032211c02480710646366a009c04b0116004c7028085114900ae3a6811a8033186c35180890002285401580270c361a8c08e80e70bea0fac2fb81ab00be026c00089c9141627fc00c899b165a05bc06c80b90b020d3460f40898bea045c04440d98a2613d204dc6a3013611d437b80d88027012c00940b9858202e201ec03d020a1c2c49a407580ea01a2082c6e71261008634886630c7e18f436e86db00420954249846f051200441a180690e5204cc5378104816f04c451f40298dd200a2047c75711b21d5c04787a30d520042047c73b0e720dd405b400d8e76023c354800c8273000447740298dce00a209ac6970c7e082c4564029942e00a44634125824a2dd2098c6e714822dd40868a16825b0c24095c37b06f20042092c029142d0226530808914b904763a8811b8e762d0439c41178942298206cc5f5081a14043a1815f01b1045637489ee80ff1c3c002401d8b0a0072013c02700fe0382013c0e10002299447c80268223243400240e78c362ba206ec69f01ce1cf204dc5a9013500fe35980dd14e200fa087c36d1889043637480288213168c2cf8010820f32e400240838eaa1a6404141058d2215dc01088208207162c23140ff817613da07dc0a3014100160028b7501f502061708529010103f6052829881f726fc37389bc806b00d40da40f98c02059a07bc601036d01d6087807481eb045403a40ad815a01d2079c11b00e903be4e48d4b1295002e3a888d90e721cf43548377001501fe3a780ef07020dfc03f40ef8e9e1cf439d86ab016d03a60de801081170044352858e80a3022c028408982c60362028c6e71739004e10081fd00a2095c146801300ce190c22e808880672674019899881c30384000852e81c31b9c07040e787020042070cc591429037e1428235195103762d48b1e81b715d41a140d7850a17ba050c0a100e903563a88082819f05e429c85d4819b2cf440e8be10021030606082cb108a2daa065cb81133502de2cd80b6817b129401d40b78b3a004205ac6950d2e0042058c63f093e190a057c7390e762f9c0b18010814f0de46d24049809227c204ec30f0612056c1c4409b8b56004204bc219061d012602485ba812b1a94353801081230db400840798a0e1404202854280ef19ec51b407580ea01e403b80108117000450840878c1e259a040c04b192a03542b78157030101fe008859b15cd01f64f78cb313fd01ee3a888d9167a29c403e4013847a0a32008c00b1bc5003e5b985ea80170044009800f1aa200440078013099e202c000800b19da1c4c406403f80f61bec0088013001e01fc01f407b802601ea01fcbe30022004c007803f083e17ec00f407f8a3e22aa03ec00117c501ee0078011115501be0318211179d01861f88b851195013e042805103ed00f64908001127100ce2c289a90002266a015c001129500764eb80011391))) (q (q (ReplayFast.packedGroup 6 0x44c07440778d4e1a9403b807280b7005c02d4077821a004200ec01d0d8d006e080807300de006a039c6a70d4a019e00881150235019600b84b301361b22017c841029900b6082801b820204fc07880f3045e01a409e8113012d0066082813e802b02fc043400d81e202d400540098cee02a403b867f0036004a001c07b0032000c6ed80210001000e000813b01be000c025802d00320afc00a834300121ca43a580b7001a00bc0418107015a01a46f78211016200f2006c019005a00541a180090e521d2c6ed400980f602dc00c80df002a046403482810e560d0c09d802d0006003402582bf025a06740048107010a0106058803e8013012c30e8073028a10dc0088009026d005609d800301be005400c802d0c3a01043a580b700960afc0968067005203c403f4015821e0064020874b016e00542c080ed01e204b200ac10f003201043a580b70276037c001804b005a0afc00a80cf00ca0f7423884330e22020c0608b9b03b6041c19b865e819f1d2c38880c101e23402041c0190e96037c15f83ab076a02146c3810680cb019402586ed01060eac1da80851b0e0442042c12f1b65020e294804b0856052a00ac01900821d2c05b80a9002619fc033806501be04ec0168003001a012c15f80ef1a560ea41d883b5002a1bb4049809117721c4408383eb01820c2c60a8d5b00d90106087804080ff0bb4321882103f9010600c802d0e520ccc03f400d8ebe053c06d80cf097a0d0a001c02d0276037c00c800100f602dc00180d5001a053a001c001000604c201fc21105f600f408b852c8007000c03d80b7000200b400c802f00f602dc054809d018201dc305402f822200a6199801b09521a9401e8134800701ec05b8001013a02a401680190026000c3af80d50e26001419986ed011a00a41cd80610182024c27080eb01da046c07c86b9007d00a628b8607005a037c00c85590e22030408c810f00d2084401481930f99000e03d80b700020064001800d86660442001c07b016e0444054809d0032037c09d802d0002053c06a84b10e52156403d80b7002619fc30382bf0dda023404180030736145c0608151007a02c40978219010a07e4017826b0082003407341518152027406a84b107760ee40b2826b0b82216c073401b8952094c31e80f901e603c401e80110662006a0a2c6a5028905360a6863c829f1d7c64f8729050208920a6c0f100d102d608a80b5007d00b6016813b815e04ec4bc402d80f6006405b80010e221c4c0608005108200b40a0c177023202b60898097028202b4079800a829714a40ed414981f203b20a3c0f9021203b2018c0f101d9005629481db01a6012c018801500220a043ff840100d211dc220414581f218f209fc10101d904f6036811a825304a40454135826a004209dc2c5010d04e608c8068826b04541854079899e0354043807901760b5a099c0c100f61c4405b41318dda0232096c7110181049636284690d8d047629c804b087612f425c804f045e04b2059c585016500fe129803e80171554005411b8aa2002a08cc5730015045e2a4800a8227044c00541158232002a087c571001504362cb800a8213164c00541058b22002a080c567001503e622c800a81eb167c00540f388b6002a078c453001503be35e8080816719fc059401f8b0a007a004c61d001100a603380f0804b009401440238432008a076c54d001503ae084800a81cf02a406a801314f6027200cc0191c49037e00c80de813f006404f405d8032017203cc01900f1000e00c80028087006402140e580320f7a071c0191bb1038600c8e5081bb006467c40d7803225ba06ac019143d034600c88c4819b00644e940cb80321dba060c019146102be00c89a48153006451b409d8032279a049c0191409024600c8a42811b00644fc408780322552041c0190c4d020600c8a44807f00fc31f400180160004040870b016d020600c8a3c80ff0014389807d816e01ee000800a80eb34b4005406d81e6002a026c4e10c8618fc04e849f025900fe31e8023842e08440118011089a115c03a403d86d60242005c00b142500e610b80108027004c514402b82ea034408040278332093200fc50f0182035a00dc0f50615004e00986e9003500762598039104d006e00f80a880330064088810d0015006609880138002002a006c8790841002e63d80e500fe0384054801900161d4400d8a110026259c17e80d50d462834006806d1335006637480a9004e1c5c02680191392006c5088657110e0fb407240198036284432b80190026259c68f80e48037038400989670dd6260400d89c9059a06643738a1501521d343498b050e761c3c0028be7015e0df424b899b19ca0b4c30987d3141a298c073401b8dce2854054801b141e023403f401b8dd6260400989670036252c16881990dce2854054874d003230fc4278859154e1f74555800501ba020c06a80f9141a19dc065401b81521d3401f87db13ba02a437489ef07b2009c373804d0026259c3758981033200645058ab313fd00660098087142202a44b3874d0bfe181450686990235004e64c86e90026013401381251429004e08a8b2d0036272403e81310032252c00e8c2f13ba0f640668a0b0a2e326450a802b13fe135441488350e1e1c340028a0f00263612015c01b139201f4098807b01c1006e0668a0b0032) (ReplayFast.packedGroup 6 0xe4bc800701ae066405b80d501520344002838b0e2e000c0578cb90dda023400d8013036201c4576885d10c6219442887d510961fa407b8027053229f415580ab09a2134c39681708037006c0834007816e001c0884011811e0012005c00506d2227461d8d87042e008c08a811300222104034863d094a002a00ac84100520012006c00506660502003c0050666007400a84e1001a03ac09380bd000e01bc017400d8292019a003c0050666018c0898075000e03e40064015803a001438d88411256005403a80f9002100760028119021e210403482110081006e002801b0232043c3928069028a00fa00dc00500521c6c00a809500390066002875f007a30ec6c38225002a00e200bc101028d0056002833306da1ca4185810b1081001603d8004801b049c01d40059bb6001405b800d002a0442006c0b7022200146ed8663001a376c0028663016a005c00c8cd3159d0066117830a802f198c05a822f197a001a00ac663016a0054006c10f00190056053822f06160c3c1bd8211002201a407c811900e9001e0058139023500160028107000e376c00a80cb003a00641178017023201d431a8728803319a4078800b01ea1b8200bc22f1bb6210400b400b821e00c2002c0070026020401586ed011a02a400a80d5019a03446ed80cb016e0244049805d17721bbc1fa83f712f2207c38980b3000a214c07b801b189a002c44a889711322ebc425878500320d7c1ae8076803302a4376808d01a20334059885f15da06ac41c8cc3017625e43f180a3015e018404e8019010e009415f80dd0576035c095804b01f205240278119013100960598839198620b463c885301ee217c01281690206030c1cc86c10111009604d803507321b1c2dc8cc6803331a4050400b891a1a3c03b40079bb61bb404680a9002a035406680cb016e1bbc01b897911261ebc40b801b0d4e02540218015016e034406680d5015200ac01b8893107222545d78ddb0196006c04a81430dda0244049808d112e212c01688bf105a31e40228713000a330c05d803301ca1f5c44c87850dde25e400182270032204405780c50fc6016427681150bc2001c03581b3049e0fe401283130786136404b80fa800f005401680cd01aa02a4376808d006e225c42580d10122376c05b8713000a032c00d88931072024c01980e50fae22643c286ef12f2000c11380190fc602bc02c84ed105a31e445f8095022a050c353805f009216ec1f98559000e01cc0058c33159e18ec60240458c1a368c05c404381d6010c03c4033812a1a9408a812b0065010e06980c70a0e011404e40379bb600ac00a80cb016e00b43978713069a001400d86a70d4a004408a803386160c44117863b021e002a016cddb002a032c05b85810e26006c00280730232043c420822f002f005c034402b802a02dc0658ddb0cee006e389801b00090076037802f02320cf4089811b037a03aa00dc06f005e046419e811300ea2f6c3944019917e00cc2ad8c7c802f08440264015802a02dc6ed81110cc61d6c080800d1b11005605b8111002a00646ed4015816e04446ed802d01a20334054809300da1bbc4bc80171126225444c88530fc6217c5d787850036020400985e315da278425a83eb0356028c057801512f2033437682bf059e037404380d70096047402783d1165e17643238642802b0344049885f0026278406689790fc612d405180af01522bb40d585e307d6214c07b88390fae1bb404684190b6200ac6558077003a09ac13980d7002a0b84025811d03ee0f4447840158126038400a401b8036376a015c35d04da048c362865b0039005e4bc86ed011a02a406680d11bb600b400d80810026005c15f82cf01c6037404380d70a72012c0158037090a163425a83f7025600444318acd100e03fa01bc02d1bb60afc0718539009600ac01b80dd0036020408084190b621bb4021885d0bc62bb41f581ab023a2cbc09f8075021221043704043891a21443ea8042806f040412380370d1d010e07b82c1057e011c02480770f7e20940298321015612cc14d8193032a06ec576885f10e61b1c135838f03ee1cbc0e180378b02052400840178036004c24680d10b621c5c00b858d08ce12d41fb8bab10ba218c42f8bb910a22ac43ea880710e6143c07b84f7010632ac01b808b0f52032407e80a5052e136c1c685d70d89005e068801b002610642d8871700fe1f843fd885d10e2178c57689e10146005c1ae826d049e048c18f801c802f123420c85b10092010c397834d1876015442c87dd1956005c30486c500ca014202ac049104a040420c85b101ee01dc029811f0966210403486c7097a03c4241827307a201440c285dc8087012439684e9010a010c02d8055105e2a2403b408599562adc090407f891a214455887d501ee32ac03b826d0d1e0074439885f0bc62784274807f01070f6c32c85d880ff022c6638034803b049400e407780ae012401b801707b6296a036c0a91bb619fc00d801280cb0e346194043904a0192016c043016e376c3898005003301dc0808019005a041408d814901e60cec1088115002201b41848267042901de335802c80871bb4046809d0126143402180a9016e03442d8871700ee004c33f8a771432217432d86591562135409484d880ef376c05b81110037040403b806f003600bc0868109067a)) (q (ReplayFast.packedGroup 2 0x1bb403d8007012200146ed80210005001e03d808d12f2035400380d7001602bc0688005016e376c01080030152027c049805d020e007c043800d10820054004801303622ecc576800f06c60d9442e83f701b2015a005c07b016e002c096400780fa04b403e872b000e005c00c81108007000c005c00b020d) (ReplayFast.packedGroup 0 0x204cc00180170032004408340038dde))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h45 h50 h58 h59 h60 h61 h64 h122 h188
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3618,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1003,Z4124,Z1003,Z1003⟩,Z1777,(R u50 Z2648 50)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3868,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1200,(R u70 Z1951 70),Z2812⟩,⟨⟨Z578,Z3975,Z578,Z578⟩,Z1456,(R (R Z2219 u105 105) u123 123),Z3095⟩,⟨⟨Z790,(R Z4054 u45 45),Z790,Z790⟩,Z1576,Z2382,Z3335⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3663,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1055 u69 69),Z4145,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1825,Z2691⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3901,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1316 u89 89),(R u71 Z2002 71),Z2841⟩,⟨⟨(R u6 Z644 6),(R Z3997 u45 45),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1493,Z2254,Z3198⟩,⟨⟨Z882,Z4072,Z882,Z882⟩,Z1618,Z2420,Z3386⟩⟩,⟨⟨⟨Z141,Z3746,Z141,Z141⟩,⟨(R u70 Z1102 70),Z4167,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1850,(R Z2750 u125 125)⟩,⟨⟨Z484,Z3930,Z484,Z484⟩,Z1376,Z2051,Z2875⟩,⟨⟨Z682,Z4018,Z682,Z682⟩,Z1519,Z2271,(R Z3262 u123 123)⟩,⟨⟨Z928,Z4089,Z928,Z928⟩,Z1639,(R Z2461 u64 64),Z3508⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3789,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1152 71),(R Z1904 u69 69),Z2777⟩,⟨⟨Z526,Z3952,Z526,Z526⟩,Z1409,(R u122 Z2160 122),Z2909⟩,⟨⟨(R u71 Z730 71),Z4035,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1547,(R Z2353 u45 45),Z3307⟩,⟨⟨Z976,Z4107,Z976,Z976⟩,Z1730,Z2594,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3623,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,Z4131,Z1032,Z1032⟩,Z1784,Z2654⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3877,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1210,(R u7 Z1971 7),Z2817⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3980,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R (R Z1476 u89 89) u125 125),Z2223,(R Z3103 u123 123)⟩,⟨⟨(R u1 Z804 1),Z4059,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1585,Z2390,Z3351⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3707,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1071 6),(R Z4155 u60 60),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1831,(R Z2695 u114 114)⟩,⟨⟨Z437,Z3907,Z437,Z437⟩,(R (R Z1345 u25 25) u59 59),Z2011,Z2846⟩,⟨⟨(R u6 Z651 6),Z4005,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1500,Z2258,(R Z3208 u125 125)⟩,⟨⟨(R Z897 u114 114),Z4076,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1622,Z2425,Z3424⟩⟩,⟨⟨⟨Z164,Z3761,Z164,Z164⟩,(R u7 Z1116 7),(R (R Z1876 u5 5) u45 45),(R u50 Z2754 50)⟩,⟨⟨Z495,Z3935,Z495,Z495⟩,Z1381,Z2061,(R Z2885 u64 64)⟩,⟨⟨(R u7 Z700 7),Z4022,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1532,Z2311,Z3293⟩,⟨⟨Z935,(R Z4093 u45 45),Z935,Z935⟩,(R u65 Z1670 65),Z2479,Z3514⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3808,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1158,(R u6 Z1921 6),Z2787⟩,⟨⟨Z551,Z3957,Z551,Z551⟩,Z1415,Z2175,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z749,Z4042,Z749,Z749⟩,Z1561,Z2359,Z3311⟩,⟨⟨Z984,Z4111,Z984,Z984⟩,(R Z1745 u114 114),(R (R Z2618 u49 49) u59 59),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1039,(R Z4136 u45 45),Z1039,Z1039⟩,Z1795,(R u50 Z2663 50)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3882,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1269,(R u7 Z1978 7),Z2833⟩,⟨⟨Z613,Z3987,Z613,Z613⟩,(R (R Z1480 u89 89) u125 125),Z2228,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4063,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1595,Z2409,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3713,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1086 70),(R Z4159 u60 60),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1837,Z2700⟩,⟨⟨Z459,Z3912,Z459,Z459⟩,Z1354,Z2028,Z2853⟩,⟨⟨(R u70 Z667 70),(R Z4009 u60 60),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1510,Z2262,Z3245⟩,⟨⟨Z907,Z4080,Z907,Z907⟩,Z1628,Z2435,Z3436⟩⟩,⟨⟨⟨Z190,Z3776,Z190,Z190⟩,(R u7 Z1129 7),Z1884,(R u50 Z2758 50)⟩,⟨⟨Z506,Z3941,Z506,Z506⟩,Z1389,Z2132,Z2893⟩,⟨⟨(R u71 Z714 71),Z4027,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1536,(R (R Z2325 u105 105) u125 125),Z3297⟩,⟨⟨Z945,Z4098,Z945,Z945⟩,Z1693,Z2485,Z3524⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3827,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1178,(R u70 Z1938 70),(R Z2802 u114 114)⟩,⟨⟨Z560,(R Z3962 u45 45),Z560,Z560⟩,Z1419,(R (R Z2193 u41 41) u59 59),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z760,Z4046,Z760,Z760⟩,Z1565,Z2363,Z3316⟩,⟨⟨Z994,Z4115,Z994,Z994⟩,Z1754,Z2630,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3656,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1048,Z4141,Z1048,Z1048⟩,Z1799,Z2681⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3886,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z1994 71),Z2837⟩,⟨⟨Z622,Z3992,Z622,Z622⟩,Z1485,Z2236,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u50 Z860 50),Z4067,(R u50 Z860 50),(R u50 Z860 50)⟩,(R Z1612 u64 64),Z2414,Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3719,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1095 70),Z4163,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1846,Z2736⟩,⟨⟨Z473,Z3920,Z473,Z473⟩,(R (R Z1372 u89 89) u123 123),Z2042,Z2857⟩,⟨⟨(R u70 Z674 70),Z4013,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1514,Z2267,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z916,Z4085,Z916,Z916⟩,Z1635,Z2450,Z3446⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3783,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1144 71),Z1892,(R u50 Z2765 50)⟩,⟨⟨Z516,Z3947,Z516,Z516⟩,Z1405,(R (R Z2141 u41 41) u58 58),Z2904⟩,⟨⟨(R u71 Z723 71),Z4031,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1540,Z2329,Z3303⟩,⟨⟨Z951,Z4102,Z951,Z951⟩,(R u50 Z1707 50),(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3568⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3831,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1193,(R u70 Z1946 70),Z2807⟩,⟨⟨Z574,Z3970,Z574,Z574⟩,Z1423,Z2201,(R u122 Z3091 122)⟩,⟨⟨Z784,Z4050,Z784,Z784⟩,Z1571,Z2376,Z3320⟩,⟨⟨Z999,(R Z4120 u60 60),Z999,Z999⟩,Z1769,(R Z2643 u113 113),Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1004,Z4127,Z1004,Z1004⟩,Z1778,(R u50 Z2650 50)⟩,⟨⟨Z315,Z3874,Z315,Z315⟩,Z1202,Z1952,Z2813⟩,⟨⟨Z579,Z3976,Z579,Z579⟩,Z1457,(R (R Z2220 u105 105) u123 123),Z3096⟩,⟨⟨Z792,Z4055,Z792,Z792⟩,Z1578,Z2387,Z3337⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3670,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1057,Z4146,Z1057,Z1057⟩,Z1828,Z2692⟩,⟨⟨Z421,Z3902,Z421,Z421⟩,Z1322,(R u71 Z2003 71),Z2843⟩,⟨⟨(R u6 Z647 6),(R Z3998 u45 45),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1494,Z2255,Z3200⟩,⟨⟨Z892,Z4073,Z892,Z892⟩,Z1619,Z2421,Z3388⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,(R u70 Z1103 70),Z1851,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z487,Z3932,Z487,Z487⟩,Z1377,Z2054,(R Z2880 u64 64)⟩,⟨⟨Z686,Z4019,Z686,Z686⟩,Z1522,Z2275,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z929,Z4090,Z929,Z929⟩,Z1640,Z2470,Z3509⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3791,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1153 71),(R u6 Z1912 6),Z2781⟩,⟨⟨Z527,Z3953,Z527,Z527⟩,Z1410,(R u122 Z2163 122),Z2910⟩,⟨⟨(R u71 Z732 71),Z4036,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1552,Z2356,Z3308⟩,⟨⟨Z977,Z4108,Z977,Z977⟩,(R Z1742 u114 114),(R (R Z2615 u49 49) u59 59),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3625,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1034,(R Z4132 u45 45),Z1034,Z1034⟩,Z1786,Z2657⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3878,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1212,(R u7 Z1973 7),Z2819⟩,⟨⟨Z609,Z3982,Z609,Z609⟩,(R (R Z1477 u89 89) u125 125),Z2224,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u65 Z821 65),(R Z4060 u60 60),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1587,Z2392,Z3352⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3708,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1073 6),Z4156,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1832,(R Z2696 u114 114)⟩,⟨⟨Z440,Z3908,Z440,Z440⟩,(R (R Z1346 u25 25) u59 59),Z2019,Z2847⟩,⟨⟨(R u6 Z653 6),Z4006,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1505,Z2259,Z3211⟩,⟨⟨Z898,Z4077,Z898,Z898⟩,Z1623,Z2427,Z3432⟩⟩,⟨⟨⟨Z187,Z3762,Z187,Z187⟩,(R u7 Z1120 7),Z1880,Z2755⟩,⟨⟨Z501,Z3936,Z501,Z501⟩,Z1383,Z2062,Z2890⟩,⟨⟨(R u7 Z703 7),(R Z4023 u45 45),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1533,Z2317,Z3294⟩,⟨⟨Z937,Z4094,Z937,Z937⟩,(R u65 Z1673 65),Z2482,Z3515⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3817,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1163,(R u6 Z1923 6),Z2788⟩,⟨⟨Z552,Z3958,Z552,Z552⟩,Z1416,Z2188,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z751,Z4043,Z751,Z751⟩,Z1562,Z2360,Z3313⟩,⟨⟨Z986,Z4112,Z986,Z986⟩,Z1746,(R Z2619 u59 59),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3652,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1041,(R (R Z4137 u45 45) u60 60),Z1041,Z1041⟩,Z1796,Z2678⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3883,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1283,(R u71 Z1988 71),Z2834⟩,⟨⟨Z616,Z3988,Z616,Z616⟩,Z1481,Z2230,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z845,Z4064,Z845,Z845⟩,(R Z1609 u64 64),Z2410,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3715,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1089 70),Z4160,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1839,(R Z2723 u49 49)⟩,⟨⟨Z460,Z3914,Z460,Z460⟩,Z1365,Z2033,Z2854⟩,⟨⟨(R u70 Z668 70),(R Z4010 u60 60),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1511,Z2264,Z3246⟩,⟨⟨Z909,(R Z4081 u45 45),Z909,Z909⟩,Z1629,Z2437,Z3437⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3778,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1130 7),Z1886,(R u50 Z2759 50)⟩,⟨⟨Z507,Z3942,Z507,Z507⟩,Z1392,Z2135,Z2896⟩,⟨⟨(R u71 Z717 71),Z4028,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1537,(R Z2326 u125 125),Z3298⟩,⟨⟨Z947,(R Z4099 u60 60),Z947,Z947⟩,Z1698,Z2486,Z3563⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3828,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1181,(R u70 Z1940 70),(R Z2804 u114 114)⟩,⟨⟨Z562,Z3964,Z562,Z562⟩,Z1420,(R (R Z2194 u41 41) u59 59),(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨Z771,Z4047,Z771,Z771⟩,Z1567,Z2365,Z3317⟩,⟨⟨Z995,Z4117,Z995,Z995⟩,Z1757,Z2639,Z3602⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3658,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1051 u69 69),Z4142,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1820,Z2682⟩,⟨⟨(R u65 Z396 65),Z3897,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1294 u25 25) u58 58),(R u71 Z1997 71),Z2838⟩,⟨⟨Z625,Z3993,Z625,Z625⟩,Z1487,Z2238,(R u122 Z3195 122)⟩,⟨⟨(R u50 Z863 50),(R Z4068 u45 45),(R u50 Z863 50),(R u50 Z863 50)⟩,(R Z1613 u64 64),Z2416,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3721,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1097 70),Z4164,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1847,Z2742⟩,⟨⟨Z474,(R Z3922 u45 45),Z474,Z474⟩,(R Z1373 u123 123),Z2043,Z2858⟩,⟨⟨(R u70 Z676 70),Z4014,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1516,Z2268,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z919,Z4086,Z919,Z919⟩,Z1636,(R Z2456 u64 64),Z3472⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3784,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1146 71),Z1895,(R u50 Z2766 50)⟩,⟨⟨Z519,Z3948,Z519,Z519⟩,Z1406,(R (R Z2142 u41 41) u58 58),Z2906⟩,⟨⟨(R u71 Z726 71),Z4032,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1541,Z2340,Z3304⟩,⟨⟨Z952,Z4103,Z952,Z952⟩,(R u50 Z1710 50),(R (R u50 (R Z2563 u49 49) 50) u58 58),Z3569⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3854,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1194,(R u70 Z1947 70),Z2808⟩,⟨⟨Z575,Z3972,Z575,Z575⟩,Z1427,Z2203,(R u122 Z3092 122)⟩,⟨⟨Z786,Z4051,Z786,Z786⟩,Z1572,Z2378,Z3321⟩,⟨⟨Z1000,Z4121,Z1000,Z1000⟩,Z1773,(R (R Z2644 u113 113) u123 123),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1025 u5 5),(R Z4129 u60 60),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1780,(R u50 Z2651 50)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3875,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1204,Z1958,Z2814⟩,⟨⟨Z580,Z3977,Z580,Z580⟩,Z1462,(R Z2221 u123 123),Z3097⟩,⟨⟨(R u1 Z795 1),Z4057,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1579,Z2388,Z3339⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3689,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1063 6),Z4153,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1829,Z2693⟩,⟨⟨Z431,Z3904,Z431,Z431⟩,Z1328,(R u71 Z2004 71),Z2844⟩,⟨⟨(R u6 Z648 6),Z4000,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1496,Z2256,(R u122 Z3201 122)⟩,⟨⟨(R Z895 u114 114),(R Z4074 u60 60),(R Z895 u114 114),(R Z895 u114 114)⟩,Z1620,Z2422,Z3403⟩⟩,⟨⟨⟨Z162,Z3759,Z162,Z162⟩,Z1105,Z1852,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z490,(R Z3933 u60 60),Z490,Z490⟩,Z1378,Z2059,(R Z2881 u64 64)⟩,⟨⟨(R u7 Z691 7),Z4020,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1523,Z2304,Z3291⟩,⟨⟨Z931,Z4091,Z931,Z931⟩,(R u1 Z1647 1),Z2473,Z3510⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3792,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1155 71),(R u6 Z1918 6),Z2782⟩,⟨⟨Z528,Z3954,Z528,Z528⟩,Z1411,(R Z2165 u105 105),Z2911⟩,⟨⟨Z739,Z4037,Z739,Z739⟩,Z1553,Z2357,Z3309⟩,⟨⟨Z979,Z4109,Z979,Z979⟩,(R Z1743 u114 114),(R (R Z2616 u49 49) u59 59),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3627,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1035,(R Z4134 u45 45),Z1035,Z1035⟩,Z1789,(R u50 Z2659 50)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3879,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1213,(R u7 Z1976 7),Z2823⟩,⟨⟨Z610,Z3984,Z610,Z610⟩,(R Z1478 u125 125),Z2225,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R u65 Z824 65),Z4061,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1589,Z2399,Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3710,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1076 6),Z4157,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1833,(R Z2697 u114 114)⟩,⟨⟨Z448,Z3910,Z448,Z448⟩,(R Z1347 u59 59),Z2022,Z2849⟩,⟨⟨(R u70 Z661 70),Z4007,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1508,Z2260,(R u61 Z3227 61)⟩,⟨⟨Z902,Z4078,Z902,Z902⟩,Z1624,Z2430,Z3433⟩⟩,⟨⟨⟨Z188,Z3763,Z188,Z188⟩,(R u7 Z1122 7),Z1881,Z2756⟩,⟨⟨Z503,Z3937,Z503,Z503⟩,Z1386,Z2063,Z2891⟩,⟨⟨(R u7 Z704 7),Z4024,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1534,(R (R Z2323 u105 105) u125 125),Z3295⟩,⟨⟨Z939,Z4096,Z939,Z939⟩,(R u65 Z1679 65),Z2483,Z3517⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3823,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1172,(R u6 Z1925 6),(R Z2800 u114 114)⟩,⟨⟨Z553,Z3960,Z553,Z553⟩,Z1417,(R (R Z2191 u41 41) u59 59),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z755,Z4044,Z755,Z755⟩,Z1563,Z2361,Z3314⟩,⟨⟨Z991,Z4113,Z991,Z991⟩,Z1748,Z2626,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3653,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1043,(R Z4138 u45 45),Z1043,Z1043⟩,Z1797,Z2679⟩,⟨⟨Z368,Z3884,Z368,Z368⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z1991 71),Z2835⟩,⟨⟨Z618,Z3989,Z618,Z618⟩,Z1482,Z2232,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u50 Z854 50),Z4065,(R u50 Z854 50),(R u50 Z854 50)⟩,(R Z1610 u64 64),Z2411,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3716,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1091 70),Z4161,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1841,Z2729⟩,⟨⟨Z463,Z3916,Z463,Z463⟩,(R (R Z1370 u89 89) u123 123),Z2034,Z2855⟩,⟨⟨(R u70 Z670 70),Z4011,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1512,Z2265,Z3247⟩,⟨⟨Z911,Z4082,Z911,Z911⟩,Z1633,Z2439,Z3439⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3780,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1139 71),Z1889,(R u50 Z2760 50)⟩,⟨⟨Z510,Z3944,Z510,Z510⟩,Z1403,(R (R Z2138 u41 41) u58 58),Z2902⟩,⟨⟨(R u71 Z720 71),(R Z4029 u60 60),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1538,(R (R Z2327 u105 105) u125 125),Z3299⟩,⟨⟨Z949,Z4100,Z949,Z949⟩,(R u50 Z1701 50),Z2487,Z3564⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3829,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1190,(R u70 Z1941 70),(R Z2805 u114 114)⟩,⟨⟨Z563,Z3968,Z563,Z563⟩,Z1421,(R Z2195 u59 59),(R u122 Z3089 122)⟩,⟨⟨Z772,Z4048,Z772,Z772⟩,Z1569,Z2369,Z3318⟩,⟨⟨Z996,Z4118,Z996,Z996⟩,Z1760,(R (R Z2641 u113 113) u123 123),Z3610⟩⟩⟩,⟨⟨⟨⟨Z35,Z3660,Z35,Z35⟩,⟨(R Z1053 u69 69),Z4143,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1823,Z2683⟩,⟨⟨(R u65 Z399 65),Z3898,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1295 u58 58),(R u71 Z1999 71),Z2839⟩,⟨⟨(R Z627 u69 69),Z3994,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1488,Z2241,(R u122 Z3196 122)⟩,⟨⟨Z872,Z4069,Z872,Z872⟩,Z1614,Z2418,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3722,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1099 70),(R Z4165 u60 60),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1848,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z478,Z3924,Z478,Z478⟩,(R (R Z1374 u89 89) u123 123),Z2048,Z2859⟩,⟨⟨(R u70 Z677 70),Z4016,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1517,Z2269,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z925,(R Z4087 u60 60),Z925,Z925⟩,Z1637,(R Z2458 u64 64),Z3501⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3786,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1148 71),(R Z1900 u69 69),Z2768⟩,⟨⟨Z521,Z3950,Z521,Z521⟩,Z1407,(R Z2143 u58 58),Z2907⟩,⟨⟨(R u71 Z727 71),Z4033,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1543,Z2341,Z3305⟩,⟨⟨Z973,(R Z4104 u45 45),Z973,Z973⟩,Z1720,(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3570⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3861,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1196,(R u70 Z1949 70),Z2810⟩,⟨⟨Z576,(R Z3973 u60 60),Z576,Z576⟩,Z1428,Z2214,(R u122 Z3093 122)⟩,⟨⟨Z787,Z4052,Z787,Z787⟩,Z1573,Z2380,Z3331⟩,⟨⟨Z1001,Z4122,Z1001,Z1001⟩,Z1774,(R (R Z2646 u113 113) u123 123),Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3621,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1027 u5 5),Z4130,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1783,Z2653⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3876,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1207,(R u7 Z1965 7),Z2815⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3978,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1468,(R (R Z2222 u105 105) u123 123),Z3098⟩,⟨⟨(R u1 Z798 1),Z4058,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1581,Z2389,Z3341⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3696,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1069 6),Z4154,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1830,(R Z2694 u114 114)⟩,⟨⟨Z433,Z3906,Z433,Z433⟩,(R (R Z1344 u25 25) u59 59),Z2005,Z2845⟩,⟨⟨(R u6 Z650 6),Z4004,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1499,Z2257,(R u122 Z3203 122)⟩,⟨⟨(R Z896 u114 114),Z4075,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1621,Z2424,Z3410⟩⟩,⟨⟨⟨Z163,Z3760,Z163,Z163⟩,Z1110,(R (R Z1874 u5 5) u45 45),Z2753⟩,⟨⟨Z493,(R Z3934 u60 60),Z493,Z493⟩,Z1380,Z2060,(R Z2884 u64 64)⟩,⟨⟨(R u7 Z697 7),Z4021,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1528,Z2306,Z3292⟩,⟨⟨Z933,Z4092,Z933,Z933⟩,(R (R Z1661 u41 41) u49 49),Z2477,Z3512⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3803,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1156 71),(R u6 Z1920 6),Z2783⟩,⟨⟨Z550,Z3956,Z550,Z550⟩,Z1414,Z2170,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z746,(R Z4039 u45 45),Z746,Z746⟩,Z1558,Z2358,Z3310⟩,⟨⟨Z981,(R Z4110 u60 60),Z981,Z981⟩,(R Z1744 u114 114),(R Z2617 u49 49),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3629,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1037,(R Z4135 u45 45),Z1037,Z1037⟩,Z1794,(R u50 Z2660 50)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3881,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1214,(R u7 Z1977 7),Z2824⟩,⟨⟨Z612,Z3986,Z612,Z612⟩,(R (R Z1479 u89 89) u125 125),Z2227,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u65 Z830 65),Z4062,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1592,Z2401,Z3372⟩⟩,⟨⟨⟨Z88,Z3712,Z88,Z88⟩,⟨(R u6 Z1077 6),Z4158,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1835,(R Z2699 u114 114)⟩,⟨⟨Z450,Z3911,Z450,Z450⟩,(R (R Z1348 u25 25) u59 59),Z2025,Z2850⟩,⟨⟨(R u70 Z664 70),Z4008,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1509,Z2261,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z905,Z4079,Z905,Z905⟩,Z1625,Z2433,Z3434⟩⟩,⟨⟨⟨Z189,Z3775,Z189,Z189⟩,(R u7 Z1127 7),Z1883,Z2757⟩,⟨⟨Z504,Z3938,Z504,Z504⟩,Z1387,Z2117,Z2892⟩,⟨⟨(R u7 Z706 7),Z4026,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1535,(R Z2324 u105 105),Z3296⟩,⟨⟨Z942,Z4097,Z942,Z942⟩,(R (R Z1687 u105 105) u113 113),Z2484,Z3519⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3826,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1176,(R u70 Z1935 70),(R Z2801 u114 114)⟩,⟨⟨Z554,(R Z3961 u45 45),Z554,Z554⟩,Z1418,(R Z2192 u41 41),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z758,(R Z4045 u60 60),Z758,Z758⟩,Z1564,Z2362,Z3315⟩,⟨⟨Z992,(R Z4114 u45 45),Z992,Z992⟩,Z1751,Z2627,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3654,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1045,(R Z4139 u45 45),Z1045,Z1045⟩,Z1798,Z2680⟩,⟨⟨(R u1 Z379 1),Z3885,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z1993 71),Z2836⟩,⟨⟨Z619,Z3990,Z619,Z619⟩,Z1483,Z2234,Z3158⟩,⟨⟨Z856,Z4066,Z856,Z856⟩,(R Z1611 u64 64),Z2412,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3718,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1093 70),(R Z4162 u60 60),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1842,Z2730⟩,⟨⟨Z472,Z3918,Z472,Z472⟩,(R (R Z1371 u89 89) u123 123),Z2038,Z2856⟩,⟨⟨(R u70 Z673 70),Z4012,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1513,Z2266,Z3257⟩,⟨⟨Z913,Z4084,Z913,Z913⟩,Z1634,Z2444,Z3441⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3782,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1142 71),Z1890,(R u50 Z2764 50)⟩,⟨⟨Z513,Z3946,Z513,Z513⟩,Z1404,(R (R Z2140 u41 41) u58 58),Z2903⟩,⟨⟨(R u71 Z721 71),Z4030,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1539,(R (R Z2328 u105 105) u125 125),Z3300⟩,⟨⟨Z950,Z4101,Z950,Z950⟩,(R u50 Z1705 50),(R u50 Z2560 50),Z3566⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3830,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1191,(R u70 Z1944 70),Z2806⟩,⟨⟨Z570,Z3969,Z570,Z570⟩,Z1422,(R (R Z2196 u41 41) u59 59),(R u122 Z3090 122)⟩,⟨⟨Z777,Z4049,Z777,Z777⟩,Z1570,Z2371,Z3319⟩,⟨⟨Z998,Z4119,Z998,Z998⟩,Z1763,(R (R Z2642 u113 113) u123 123),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3661,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1054 u69 69),(R Z4144 u60 60),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1824,Z2690⟩,⟨⟨(R u65 Z405 65),Z3900,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u122 Z1315 122),(R u71 Z2000 71),Z2840⟩,⟨⟨Z633,Z3996,Z633,Z633⟩,Z1492,Z2252,(R u122 Z3197 122)⟩,⟨⟨Z873,Z4071,Z873,Z873⟩,Z1615,Z2419,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3724,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1100 70),(R Z4166 u60 60),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1849,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z481,Z3928,Z481,Z481⟩,Z1375,Z2049,Z2863⟩,⟨⟨(R u70 Z679 70),Z4017,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1518,Z2270,(R Z3261 u125 125)⟩,⟨⟨Z926,Z4088,Z926,Z926⟩,Z1638,(R Z2460 u64 64),Z3505⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3787,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1150 71),(R Z1901 u69 69),(R u50 Z2771 50)⟩,⟨⟨Z522,Z3951,Z522,Z522⟩,Z1408,(R u122 Z2157 122),Z2908⟩,⟨⟨(R u71 Z729 71),Z4034,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1544,Z2342,Z3306⟩,⟨⟨Z975,Z4105,Z975,Z975⟩,Z1721,(R (R u50 Z2567 50) u58 58),Z3572⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3866,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1198,(R u70 Z1950 70),Z2811⟩,⟨⟨Z577,(R Z3974 u60 60),Z577,Z577⟩,(R Z1449 u25 25),(R (R Z2217 u105 105) u123 123),(R u122 Z3094 122)⟩,⟨⟨Z789,Z4053,Z789,Z789⟩,Z1575,Z2381,Z3333⟩,⟨⟨Z1002,(R Z4123 u45 45),Z1002,Z1002⟩,Z1775,Z2647,Z3617⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
