import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2477812 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3408215) (lf 286739) (lf 286739)) (node (lf 89464347826477860678565896) (lf 16107044950) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 44535120453701) (lf 16175145161)) (node (node (lf 927837191354318982) (lf 704517) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446959) (lf 14027448523) (lf 16040943823)) (node (node (lf 84628054252196339615170568) (lf 12885426193) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115288719529) (lf 66526426767385) (lf 17114587327)) (node (node (lf 53330676293663) (lf 128654940913716) (lf 53330676293663) (lf 53330676293663)) (lf 106115691405495) (lf 69825364451415) (lf 3522845))) (node (node (node (lf 565253) (lf 3424613) (lf 565253) (lf 565253)) (node (lf 58827831894059) (lf 139653010145376) (lf 58827831894059) (lf 58827831894059)) (lf 128107668906183) (lf 1630363545496281162)) (node (node (lf 10403111059) (lf 17046683653) (lf 10403111059) (lf 10403111059)) (lf 1387141674337476644) (lf 62128917192777) (lf 132507192107217)) (node (node (lf 50031738740763) (lf 16107044881) (lf 50031738740763) (lf 50031738740763)) (lf 9150449853405299277976) (lf 52233044189259) (lf 16712081601)) (node (node (lf 11476983971) (lf 138550679928886) (lf 11476983971) (lf 11476983971)) (lf 12953575613) (lf 12986944728738600517664) (lf 3506473))) (node (node (node (lf 6198790635083801870468) (lf 3252619) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4094009381) (lf 12175256455500821782594) (lf 68727060930637)) (node (node (lf 99516071190675) (lf 13422362631) (lf 99516071190675) (lf 99516071190675)) (lf 101717107859607) (lf 121510599237781) (lf 16711884985)) (node (node (lf 2214830101) (lf 119856968712216) (lf 2214830101) (lf 2214830101)) (lf 68723570860077) (lf 68725718605901) (lf 3449251)) (node (node (lf 125906229436579) (lf 12885606464) (lf 125906229436579) (lf 125906229436579)) (lf 55530236715075) (lf 13134568226422339960868) (lf 3522875))) (node (node (node (lf 918828892453732484) (lf 3359103) (lf 918828892453732484) (lf 918828892453732484)) (lf 3154468903) (lf 13758980293) (lf 9298240007368016167084)) (node (node (lf 84023517438318590189256710) (lf 16643981319) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 66524279136297) (lf 48934106603545) (lf 208915598770236)) (node (node (lf 4228128799) (lf 123156577386536) (lf 4228128799) (lf 4228128799)) (lf 139100905971885) (lf 123709890928797) (lf 3326223)) (node (node (lf 12282306727) (lf 136352864600136) (lf 12282306727) (lf 12282306727)) (lf 125908377215173) (lf 1908841) (lf 3457353)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 6789194545579406164104) (lf 123159932829786) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 57729796874309) (lf 15638012073)) (node (node (lf 401425) (lf 15033171973) (lf 401425) (lf 401425)) (lf 62126769446953) (lf 13893198023) (lf 1974385)) (node (node (lf 119307280507029) (lf 14227767313) (lf 119307280507029) (lf 119307280507029)) (lf 136901614297257) (lf 136903762026697) (lf 17114833089)) (node (node (lf 53330676293657) (lf 139650057355316) (lf 53330676293657) (lf 53330676293657)) (lf 105015911309471) (lf 123710025195679) (lf 3211553))) (node (node (node (lf 1613957) (lf 3359083) (lf 1613957) (lf 1613957)) (node (lf 102815948431523) (lf 138553766936676) (lf 102815948431523) (lf 102815948431523)) (lf 119310502109321) (lf 131407546245291)) (node (node (lf 29138736029715) (lf 10200743943) (lf 29138736029715) (lf 29138736029715)) (lf 11363464596172608667668) (lf 132506252353737) (lf 1040505)) (node (node (lf 87421711769747) (lf 16912449553) (lf 87421711769747) (lf 87421711769747)) (lf 1414164371881812010) (lf 1558297154291458074) (lf 1144052860462170304)) (node (node (lf 55528088969251) (lf 116560715481146) (lf 55528088969251) (lf 55528088969251)) (lf 12953559225) (lf 15101305049) (lf 3309867))) (node (node (node (lf 368657) (lf 3473785) (lf 368657) (lf 368657)) (lf 11879686315) (lf 129206509461699) (lf 110016382146554406048989228)) (node (node (lf 117110136283283) (lf 704519) (lf 117110136283283) (lf 117110136283283)) (lf 101167352037526) (lf 120960776315028) (lf 2072811)) (node (node (lf 85837127663781805736280084) (lf 131951596797976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311925) (lf 53332555767837) (lf 3383707)) (node (node (lf 125906229502117) (lf 128655746220096) (lf 125906229502117) (lf 125906229502117)) (lf 55530505183301) (lf 129757943210148) (lf 3375425))) (node (node (node (lf 385055) (lf 1187973) (lf 385055) (lf 385055)) (lf 7449600047) (lf 15906513101) (lf 69826572574827)) (node (node (lf 100615985504407) (lf 17046683655) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023605) (lf 66526426882121) (lf 1711436585126035516)) (node (node (lf 6375858207) (lf 136350717116456) (lf 6375858207) (lf 6375858207)) (lf 9298023808194401632412) (lf 9298167940976408625308) (lf 3227925)) (node (node (lf 6715398561535624495238) (lf 119860995244116) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8412670170696942895236) (lf 66527500738633) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123400) (lf 136354072559706) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 99135754527523827993837576) (lf 136904835899561)) (node (node (lf 1450129) (lf 15704342533) (lf 1450129) (lf 1450129)) (lf 132503030833321) (lf 16040845519) (lf 62129722499121)) (node (node (lf 7969822190145161576596) (lf 14630469649) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184565) (lf 123709622395033) (lf 17114734817)) (node (node (lf 8264866511433774596240) (lf 116560447045686) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9371810785588751483038) (lf 1144037465621381278) (lf 3309861))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 1053944579064422562) (lf 138554169589866) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8560226109437932765320) (lf 68727060930667)) (node (node (lf 46732801122323) (lf 12080021511) (lf 46732801122323) (lf 46732801122323)) (lf 103366442524820) (lf 8855446076609772716176) (lf 1040439)) (node (node (lf 120407194820755) (lf 92369177608216) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 999920078253801626) (lf 3162371)) (node (node (lf 55528357437477) (lf 125356808634426) (lf 55528357437477) (lf 55528357437477)) (lf 4765294659) (lf 8302034753247350751392) (lf 3391797))) (node (node (node (lf 1417361) (lf 3219847) (lf 1417361) (lf 1417361)) (lf 15906250925) (lf 5167996997) (lf 130307900350669)) (node (node (lf 117110136348821) (lf 15033171975) (lf 117110136348821) (lf 117110136348821)) (lf 35737953558581) (lf 52232641372183) (lf 2089179)) (node (node (lf 14832345243) (lf 98967321215016) (lf 14832345243) (lf 14832345243)) (lf 68723570810909) (lf 68725718556701) (lf 3260685)) (node (node (lf 8412526040113556504708) (lf 139650862661696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 97926681079912863791333380) (lf 16040927399) (lf 3522881))) (node (node (node (lf 1433745) (lf 12214255621) (lf 1433745) (lf 1433745)) (lf 16040468655) (lf 1695823) (lf 69826438324303)) (node (node (lf 819742003734659206) (lf 11274616849) (lf 819742003734659206) (lf 819742003734659206)) (lf 35737953443865) (lf 66526963769429) (lf 16980353213)) (node (node (lf 10671579287) (lf 102266661453876) (lf 10671579287) (lf 10671579287)) (lf 35738356244511) (lf 69825498701915) (lf 3375385)) (node (node (lf 26940786647049) (lf 131955623329876) (lf 26940786647049) (lf 26940786647049)) (lf 47833655337027) (lf 66528037642281) (lf 3342673)))) (node (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 32438613270563) (lf 128657893703776) (lf 32438613270563) (lf 32438613270563)) (lf 119310502125765) (lf 136904835670185)) (node (node (lf 1812111379) (lf 16643981317) (lf 1812111379) (lf 1812111379)) (lf 8855301943827497320592) (lf 62128917192783) (lf 13577312605488510795824)) (node (node (lf 1269787) (lf 15301640209) (lf 1269787) (lf 1269787)) (lf 136902151184553) (lf 1008925627771322520) (lf 16980582625)) (node (node (lf 2885984291) (lf 125356540198966) (lf 2885984291) (lf 2885984291)) (lf 11806208975238779568176) (lf 53332690018337) (lf 3309863))) (node (node (node (lf 1630343) (lf 3457393) (lf 1630343) (lf 1630343)) (node (lf 7315234859) (lf 139654083887216) (lf 7315234859) (lf 7315234859)) (lf 1663051) (lf 59930565189677)) (node (node (lf 46732801187861) (lf 12482723847) (lf 46732801187861) (lf 46732801187861)) (lf 1499191) (lf 1531272257522401300) (lf 8120901689)) (node (node (lf 1286173) (lf 105563317338136) (lf 1286173) (lf 1286173)) (lf 68723839311931) (lf 68725987057755) (lf 3260675)) (node (node (lf 99517145063587) (lf 138550948364346) (lf 99517145063587) (lf 99517145063587)) (lf 13624729795) (lf 1603340847951945796) (lf 3522869))) (node (node (node (lf 1679493) (lf 3441021) (lf 1679493) (lf 1679493)) (lf 8707709976289488486564) (lf 6241755205) (lf 132507057823917)) (node (node (lf 1237015) (lf 15704342535) (lf 1237015) (lf 1237015)) (lf 35737953558569) (lf 1777753) (lf 1794235)) (node (node (lf 14832345237) (lf 109962437656616) (lf 14832345237) (lf 14832345237)) (lf 139100906021045) (lf 139103053766869) (lf 3211535)) (node (node (lf 10846928735012546469894) (lf 123158724870216) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 117111747289283) (lf 15973810342) (lf 3342661))) (node (node (node (lf 1695879) (lf 12885991488) (lf 1695879) (lf 1695879)) (lf 16040452263) (lf 6375989323) (lf 16175194319)) (node (node (lf 48930482233365) (lf 12214255633) (lf 48930482233365) (lf 48930482233365)) (lf 106115288719541) (lf 66526426865689) (lf 2089199)) (node (node (lf 14966841503) (lf 12080300084) (lf 14966841503) (lf 14966841503)) (lf 69823350956087) (lf 53332690001951) (lf 3490073)) (node (node (lf 89464347826477860678582308) (lf 14630469718) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13893181639) (lf 16712016101) (lf 3473749))))) (node (node (node (node (node (lf 548883) (lf 3424599) (lf 548883) (lf 548883)) (node (lf 97318121824421) (lf 16643981398) (lf 97318121824421) (lf 97318121824421)) (lf 48933166964805) (lf 16175145129)) (node (node (lf 1187857) (lf 1089622) (lf 1187857) (lf 1187857)) (lf 35737416605737) (lf 14027448519) (lf 17114718415)) (node (node (lf 84628054252200188107210760) (lf 12886089792) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288719513) (lf 123709622493385) (lf 17114833145)) (node (node (lf 35736342732825) (lf 131953475846196) (lf 35736342732825) (lf 35736342732825)) (lf 106115691372719) (lf 52232909938719) (lf 3408159))) (node (node (node (lf 1122437) (lf 3457381) (lf 1122437) (lf 1122437)) (node (lf 58827831861283) (lf 128658162139236) (lf 58827831861283) (lf 58827831861283)) (lf 119310502125705) (lf 1630363545496281130)) (node (node (lf 84672462880915) (lf 17046741118) (lf 84672462880915) (lf 84672462880915)) (lf 1387141674337476628) (lf 101553310987325458780586000) (lf 16175177937)) (node (node (lf 50031738707987) (lf 16107315312) (lf 50031738707987) (lf 50031738707987)) (lf 1531963) (lf 52233044189211) (lf 16711950529)) (node (node (lf 93469629776035) (lf 139650191573046) (lf 93469629776035) (lf 93469629776035)) (lf 12953575609) (lf 12986944728738332016672) (lf 3522857))) (node (node (node (lf 7379382255801213173892) (lf 3408249) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315234853) (lf 12175328513094859710530) (lf 68727060930605)) (node (node (lf 117108257235091) (lf 13422878792) (lf 117108257235091) (lf 117108257235091)) (lf 105015642742935) (lf 119311307415701) (lf 136904835801273)) (node (node (lf 6241394717) (lf 123155503644696) (lf 6241394717) (lf 6241394717)) (lf 68723570860061) (lf 68725718605853) (lf 3482023)) (node (node (lf 99517413531813) (lf 119859653066816) (lf 99517413531813) (lf 99517413531813)) (lf 46734412128323) (lf 128108474179749) (lf 3244351))) (node (node (node (lf 253969) (lf 3383707) (lf 253969) (lf 253969)) (lf 4228243499) (lf 14832738507) (lf 9298240007368015970476)) (node (node (lf 84023517546408279781031942) (lf 16644104312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524279136281) (lf 53332287348809) (lf 208915598639164)) (node (node (lf 2080595991) (lf 125355600674856) (lf 2080595991) (lf 2080595991)) (lf 139100905971869) (lf 139103053717709) (lf 3358995)) (node (node (lf 11745419427) (lf 138551887888456) (lf 11745419427) (lf 11745419427)) (lf 125908377247941) (lf 66528037642341) (lf 3490121)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034123428) (lf 125358956118106) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 44535120437257) (lf 136905372803301)) (node (node (lf 663569) (lf 15033475168) (lf 663569) (lf 663569)) (lf 91882494582086001678942224) (lf 16040714443) (lf 62129856913489)) (node (node (lf 119307280507017) (lf 14228267092) (lf 119307280507017) (lf 119307280507017)) (lf 136901614297241) (lf 119311307448473) (lf 17114800369)) (node (node (lf 87045020344130017658339344) (lf 102266795671606) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200551866551) (lf 140202833862863) (lf 3277089))) (node (node (node (lf 73735) (lf 3391851) (lf 73735) (lf 73735)) (node (lf 129204227498147) (lf 139653278580836) (lf 129204227498147) (lf 129204227498147)) (lf 128106595131529) (lf 1071986469458493610)) (node (node (lf 46730922074131) (lf 10201653272) (lf 46730922074131) (lf 46730922074131)) (lf 101716973625493) (lf 8265082710607389065360) (lf 991319)) (node (node (lf 102814874558611) (lf 16912621692) (lf 102814874558611) (lf 102814874558611)) (lf 1414164371881811994) (lf 1558296054712582170) (lf 1144052860462039232)) (node (node (lf 29140078338083) (lf 12482953274) (lf 29140078338083) (lf 29140078338083)) (lf 12953559217) (lf 15101305041) (lf 3457325))) (node (node (node (lf 630801) (lf 3506553) (lf 630801) (lf 630801)) (lf 11611234469) (lf 981897982156300482) (lf 132507057873125)) (node (node (lf 99516339658901) (lf 1106006) (lf 99516339658901) (lf 99516339658901)) (lf 855785096552431766) (lf 118761551593620) (lf 2072795)) (node (node (lf 10805813403) (lf 136349643374616) (lf 10805813403) (lf 10805813403)) (lf 68723839311917) (lf 68725987057741) (lf 3178765)) (node (node (lf 6641602578041397330052) (lf 131954281152576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55531042054213) (lf 127558718357668) (lf 3408193))) (node (node (node (lf 647199) (lf 10201636888) (lf 647199) (lf 647199)) (lf 11879702699) (lf 14832738501) (lf 62129856929871)) (node (node (lf 100615985488019) (lf 17046757502) (lf 100615985488019) (lf 100615985488019)) (lf 31339638497305) (lf 48934106505241) (lf 2072813)) (node (node (lf 86441664369572614550798358) (lf 138549740404776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1564735) (lf 1826911) (lf 3277077)) (node (node (lf 1384489) (lf 123159530176596) (lf 1384489) (lf 1384489)) (lf 8412670172895966150788) (lf 66527500738601) (lf 3342667)))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034107016) (lf 138553095848026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 99135754527527676485877768) (lf 128108474212521)) (node (node (lf 1712273) (lf 15704563818) (lf 1712273) (lf 1712273)) (lf 132504104607913) (lf 8781650092566125297862) (lf 13577312605488510992464)) (node (node (lf 7969822186296669536392) (lf 14630920282) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973658265) (lf 136904298930329) (lf 17114734785)) (node (node (lf 8265006124671624773776) (lf 12214517814) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9371806279240076607646) (lf 1843297) (lf 3162407))) (node (node (node (lf 1122439) (lf 3375473) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 139653681234026) (lf 1417261) (lf 1417261)) (lf 8560262138234951729288) (lf 62129722712109)) (node (node (lf 29139004497941) (lf 12080701492) (lf 29139004497941) (lf 29139004497941)) (lf 101167217803412) (lf 1744981) (lf 712759)) (node (node (lf 837756402579759250) (lf 98966247473176) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738222026805) (lf 1810525) (lf 3187075)) (node (node (lf 55528894308389) (lf 128655343566906) (lf 55528894308389) (lf 55528894308389)) (lf 5033730115) (lf 1876069) (lf 3424565))) (node (node (node (lf 1679505) (lf 3375485) (lf 1679505) (lf 1679505)) (lf 12684992677) (lf 5436448837) (lf 130307900350637)) (node (node (lf 6641530511650192507012) (lf 15033491552) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 31339772813353) (lf 6376054807) (lf 2089147)) (node (node (lf 10805813397) (lf 100066832859176) (lf 10805813397) (lf 10805813397)) (lf 106115557187765) (lf 123709890978005) (lf 3293453)) (node (node (lf 1368103) (lf 116561655005256) (lf 1368103) (lf 1368103)) (lf 112713432342723) (lf 15637995687) (lf 3547567))) (node (node (node (lf 1695889) (lf 12214902838) (lf 1695889) (lf 1695889)) (lf 11745452199) (lf 5436465227) (lf 69826438324271)) (node (node (lf 1253401) (lf 11275477032) (lf 1253401) (lf 1253401)) (lf 66524816023593) (lf 53332287332377) (lf 2089087)) (node (node (lf 12819095707) (lf 105565196386356) (lf 12819095707) (lf 12819095707)) (lf 69823350956091) (lf 53332690034719) (lf 3408153)) (node (node (lf 57727649128485) (lf 136353669906516) (lf 57727649128485) (lf 57727649128485)) (lf 47834058006599) (lf 62129453998121) (lf 3375445)))) (node (node (node (node (lf 873787397950718084) (lf 3539297) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58826892337187) (lf 131956428636256) (lf 58826892337187) (lf 58826892337187)) (lf 128106595147973) (lf 9150666052578913616040)) (node (node (lf 1234000593027235859) (lf 16644087928) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1482805) (lf 53331750395977) (lf 13577312605488242360368)) (node (node (lf 32437539397651) (lf 15302008932) (lf 32437539397651) (lf 32437539397651)) (lf 136902151184537) (lf 1117015867454554264) (lf 16980582593)) (node (node (lf 1306066984232058915) (lf 128655075131446) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 11806208975238779568160) (lf 53332689952801) (lf 3408169))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 3288703013) (lf 138555109113976) (lf 3288703013) (lf 3288703013)) (lf 58829979623499) (lf 68726792478797)) (node (node (lf 83417800140907063963435012) (lf 12483354682) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11437260579666835849238) (lf 1531274456545656852) (lf 1693419987324829752)) (node (node (lf 2214830107) (lf 109961363914776) (lf 2214830107) (lf 2214830107)) (lf 33539064504365) (lf 53332555816989) (lf 3326211)) (node (node (lf 125905424130211) (lf 139650460008506) (lf 125905424130211) (lf 125905424130211)) (lf 111063963566275) (lf 1603340847951945764) (lf 3408183))) (node (node (node (lf 1417373) (lf 3473789) (lf 1417373) (lf 1417373)) (lf 3288719403) (lf 7315497029) (lf 139104127590605)) (node (node (lf 47830433718291) (lf 15704580202) (lf 47830433718291) (lf 47830433718291)) (lf 35737953558553) (lf 53332287348821) (lf 1144052859522465978)) (node (node (lf 14832607389) (lf 116559507521576) (lf 14832607389) (lf 14832607389)) (lf 106115557138605) (lf 121510733455517) (lf 3244303)) (node (node (lf 10846928735012479320070) (lf 125357748158536) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 125907840311491) (lf 15570878630) (lf 3227975))) (node (node (node (lf 1433759) (lf 13422362629) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 7449731147) (lf 16175194287)) (node (node (lf 48930482233353) (lf 12215001142) (lf 48930482233353) (lf 48930482233353)) (lf 101717107974313) (lf 66526963769417) (lf 2089151)) (node (node (lf 1318945) (lf 119858847760436) (lf 1318945) (lf 1318945)) (lf 69823350956063) (lf 69825498701903) (lf 3522841)) (node (node (lf 89464347790445215167578120) (lf 15033172054) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 13893165251) (lf 15638241481) (lf 3490133))))) (node (node (node (node (node (lf 548899) (lf 3473751) (lf 548899) (lf 548899)) (node (lf 92919941079177) (lf 16912449622) (lf 92919941079177) (lf 92919941079177)) (lf 57729259987013) (lf 16712016073)) (node (node (lf 139273) (lf 14630469637) (lf 139273) (lf 139273)) (lf 62125695672361) (lf 14966989007) (lf 17114718383)) (node (node (lf 84628054252200188107194376) (lf 13422362641) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136902151184567) (lf 136904298930389) (lf 17114833137)) (node (node (lf 53328528777241) (lf 136351522422836) (lf 53328528777241) (lf 53328528777241)) (lf 106115691372703) (lf 123710025195727) (lf 3522847))) (node (node (node (lf 1220741) (lf 3506533) (lf 1220741) (lf 1220741)) (node (lf 10994520702001000833058) (lf 131956697071716) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 128107132035269) (lf 1630362445917274154)) (node (node (lf 1220629) (lf 1187847) (lf 1220629) (lf 1220629)) (lf 1387139475112755220) (lf 101553901283135817486237712) (lf 16175145169)) (node (node (lf 10404224882845128286226) (lf 16643981329) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638710399003) (lf 52232909840411) (lf 16175079617)) (node (node (lf 1351717) (lf 105565599039546) (lf 1351717) (lf 1351717)) (lf 12953575601) (lf 12986944727638820388896) (lf 3162411))) (node (node (node (lf 7379454313395251101828) (lf 3424633) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315365933) (lf 113813212455107) (lf 68726792429645)) (node (node (lf 99516339626131) (lf 14227767303) (lf 99516339626131) (lf 99516339626131)) (lf 104465954168998) (lf 121510330671253) (lf 136904768684216)) (node (node (lf 4093878293) (lf 125354526933016) (lf 4093878293) (lf 4093878293)) (lf 35738221977645) (lf 53332555767885) (lf 3514795)) (node (node (lf 125905692598437) (lf 123158187999296) (lf 125905692598437) (lf 125905692598437)) (lf 55531042021443) (lf 130307497435301) (lf 3277119))) (node (node (node (lf 385041) (lf 3408255) (lf 385041) (lf 385041)) (lf 7449468971) (lf 15906480331) (lf 9298226494919463764140)) (node (node (lf 87421443301523) (lf 16912449543) (lf 87421443301523) (lf 87421443301523)) (lf 35737953542185) (lf 66526963769431) (lf 1711436585126035516)) (node (node (lf 4228112411) (lf 128654135607336) (lf 4228112411) (lf 4228112411)) (lf 9298023808194401697964) (lf 139103053717661) (lf 3522835)) (node (node (lf 12282290339) (lf 139651399532616) (lf 12282290339) (lf 12282290339)) (lf 7822338331541218279556) (lf 62129454227529) (lf 3539273)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 8560081976655523119240) (lf 128657491050586) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 99135754527527676485877828) (lf 132506789388489)) (node (node (lf 1187977) (lf 15301640197) (lf 1187977) (lf 1187977)) (lf 106114751783081) (lf 14966972615) (lf 62129856716849)) (node (node (lf 6789122479188201341064) (lf 704529) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288703145) (lf 136903762026649) (lf 17114800353)) (node (node (lf 87046200935750735069642768) (lf 105565330604086) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551833775) (lf 140202699612367) (lf 3457315))) (node (node (node (lf 188423) (lf 3457387) (lf 188423) (lf 188423)) (node (lf 837765199746654370) (lf 131957099724906) (lf 837765199746654370) (lf 837765199746654370)) (lf 8560262142083443769540) (lf 1941613)) (node (node (lf 29139004465171) (lf 11274616839) (lf 29139004465171) (lf 29139004465171)) (lf 103915996881045) (lf 8855378520966094717072) (lf 991287)) (node (node (lf 120407060603027) (lf 17046683665) (lf 120407060603027) (lf 120407060603027)) (lf 1414163272302936090) (lf 14832853195) (lf 1144052859925168320)) (node (node (lf 55528894275619) (lf 119859250413626) (lf 55528894275619) (lf 55528894275619)) (lf 12953559201) (lf 15101272225) (lf 3178801))) (node (node (node (lf 9887797121271134814212) (lf 3539321) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992683) (lf 1053955576194228418) (lf 132507057873101)) (node (node (lf 117108525703317) (lf 14630469639) (lf 117108525703317) (lf 117108525703317)) (lf 104465886920854) (lf 120960574849172) (lf 2072763)) (node (node (lf 10537361557) (lf 138548666662936) (lf 10537361557) (lf 10537361557)) (lf 68723839311901) (lf 68725987057693) (lf 3195149)) (node (node (lf 8412490009117514285188) (lf 136352327729216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55531042086981) (lf 129757741613220) (lf 3473729))) (node (node (node (lf 9961593105864873607174) (lf 11275378728) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702695) (lf 15906480325) (lf 62129856929839)) (node (node (lf 711652314142883974) (lf 10200743953) (lf 711652314142883974) (lf 711652314142883974)) (lf 66524279119913) (lf 66526426882073) (lf 2072797)) (node (node (lf 10805829787) (lf 139649252048936) (lf 10805829787) (lf 10805829787)) (lf 35738356244535) (lf 53332690034775) (lf 3162391)) (node (node (lf 57728185999399) (lf 125358553464916) (lf 57728185999399) (lf 57728185999399)) (lf 8412670172896167501956) (lf 57731139051561) (lf 3178833)))) (node (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 139652607492186) (lf 1400875) (lf 1400875)) (lf 99135754527527676485861384) (lf 136905372803273)) (node (node (lf 1204243) (lf 16107044869) (lf 1204243) (lf 1204243)) (lf 7084346957107568115856) (lf 1712209) (lf 13577312605488510992432)) (node (node (lf 7969822190145161576584) (lf 15033171985) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280873) (lf 136903761928345) (lf 17114603713)) (node (node (lf 1335331) (lf 119858981978166) (lf 1335331) (lf 1335331)) (lf 1581121) (lf 53332690051161) (lf 3211559))) (node (node (node (lf 1237127) (lf 3408241) (lf 1237127) (lf 1237127)) (node (lf 3288703019) (lf 136355548954736) (lf 3288703019) (lf 3288703019)) (lf 8560262142083443769480) (lf 68726792478821)) (node (node (lf 46731190542357) (lf 12214255623) (lf 46731190542357) (lf 46731190542357)) (lf 103366241058964) (lf 1531274456747122756) (lf 2039929)) (node (node (lf 981871590655615122) (lf 100065759117336) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026797) (lf 53332555817045) (lf 3195139)) (node (node (lf 55528894341157) (lf 131953878499386) (lf 55528894341157) (lf 55528894341157)) (lf 13356277955) (lf 57731139018789) (lf 3473717))) (node (node (node (lf 1286277) (lf 3391869) (lf 1286277) (lf 1286277)) (lf 15906218149) (lf 6241787981) (lf 139104396091621)) (node (node (lf 7822122132367603810436) (lf 15301640199) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 31339772813337) (lf 5839052823) (lf 1925339)) (node (node (lf 12684894365) (lf 102265856147496) (lf 12684894365) (lf 12684894365)) (lf 103916399665325) (lf 139103322218715) (lf 3326221)) (node (node (lf 25841275035683) (lf 13422477384) (lf 25841275035683) (lf 25841275035683)) (lf 117111478853827) (lf 16040648871) (lf 3178821))) (node (node (node (lf 1302663) (lf 12482723845) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 6376005711) (lf 16175194347)) (node (node (lf 18143619768341) (lf 12080021521) (lf 18143619768341) (lf 18143619768341)) (lf 66524816023577) (lf 66526426865737) (lf 8523735135)) (node (node (lf 12819095703) (lf 109963242962996) (lf 12819095703) (lf 12819095703)) (lf 35738356211759) (lf 53332690001999) (lf 3424537)) (node (node (lf 57727649128457) (lf 138552693194836) (lf 57727649128457) (lf 57727649128457)) (lf 12027664488512300269574) (lf 66527500509225) (lf 3391829)))) (node (node (node (node (lf 172037) (lf 3375461) (lf 172037) (lf 172037)) (node (lf 58827831877675) (lf 136354475212896) (lf 58827831877675) (lf 58827831877675)) (lf 119311039013063) (lf 1925227)) (node (node (lf 10134659219) (lf 16912449541) (lf 10134659219) (lf 10134659219)) (lf 31339638464533) (lf 62127843418185) (lf 13577312604388730732592)) (node (node (lf 50031738724379) (lf 15704342545) (lf 50031738724379) (lf 50031738724379)) (lf 136901614182553) (lf 1117015867454455960) (lf 16980385985)) (node (node (lf 11208532131) (lf 131953610063926) (lf 11208532131) (lf 11208532131)) (lf 11806208975238511067168) (lf 12986944728738600517712) (lf 3424553))) (node (node (node (lf 40134926082057) (lf 3506545) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094042157) (lf 139654620758136) (lf 4094042157) (lf 4094042157)) (lf 58829979639883) (lf 68726792478765)) (node (node (lf 83418980732527781374738436) (lf 12885426183) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 105015777091751) (lf 12544200349672429617172) (lf 16712016089)) (node (node (lf 1946378261) (lf 116558433779736) (lf 1946378261) (lf 1946378261)) (lf 33539064504349) (lf 51133398294605) (lf 3350935)) (node (node (lf 99517413499043) (lf 109964048269376) (lf 99517413499043) (lf 99517413499043)) (lf 1613893) (lf 1603338648727093284) (lf 3359035))) (node (node (node (lf 1679517) (lf 3506557) (lf 1679517) (lf 1679517)) (lf 4228259887) (lf 7315628109) (lf 139104127590573)) (node (node (lf 47830836387863) (lf 16107044871) (lf 47830836387863) (lf 47830836387863)) (lf 66524816023607) (lf 48934106603593) (lf 2072701)) (node (node (lf 1302559) (lf 11274993704) (lf 1302559) (lf 1302559)) (lf 106115557138589) (lf 123709890928845) (lf 3260687)) (node (node (lf 11342766243) (lf 128656283091016) (lf 11342766243) (lf 11342766243)) (lf 125908377182403) (lf 130857454583974) (lf 3408201))) (node (node (node (lf 1695903) (lf 13422862408) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 6375989319) (lf 140203907735759)) (node (node (lf 84628054144109948558278664) (lf 12482723857) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 101717107974297) (lf 53332287234073) (lf 17114718399)) (node (node (lf 35736342749209) (lf 123157382692916) (lf 35736342749209) (lf 35736342749209)) (lf 69823216705591) (lf 69825498701855) (lf 3162395)) (node (node (lf 89464347826474012186542088) (lf 15301640278) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 927851487757353094) (lf 15638241449) (lf 3539285))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539287) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716705222823) (lf 17046683734) (lf 101716705222823) (lf 101716705222823)) (lf 48933703852101) (lf 16712016041)) (node (node (lf 270353) (lf 14630821978) (lf 270353) (lf 270353)) (lf 62126769446957) (lf 16040730831) (lf 9372026984762365821102)) (node (node (lf 84122774184073) (lf 13422960712) (lf 84122774184073) (lf 84122774184073)) (lf 101717107875993) (lf 123709622493337) (lf 17114833121)) (node (node (lf 53330676293661) (lf 138550545711156) (lf 53330676293661) (lf 53330676293661)) (lf 140200686117047) (lf 140202833862875) (lf 3178785))) (node (node (node (lf 1351813) (lf 3539301) (lf 1351813) (lf 1351813)) (node (lf 10994736874783114616866) (lf 136354743648356) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 128107668906181) (lf 16040960235)) (node (node (lf 15944596496403) (lf 1187975) (lf 15944596496403) (lf 15944596496403)) (lf 1387141674136010772) (lf 123709085573321) (lf 8892402629997261095088)) (node (node (lf 10404368998033204142098) (lf 16644186232) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638576050203) (lf 1558297154291458122) (lf 1144052860462170336)) (node (node (lf 29139809902627) (lf 109963645616186) (lf 29139809902627) (lf 29139809902627)) (lf 12953575585) (lf 15101321433) (lf 3195179))) (node (node (node (lf 237585) (lf 3449251) (lf 237585) (lf 237585)) (lf 90673421238059478307651620) (lf 120410416439491) (lf 68726792429613)) (node (node (lf 117108525670547) (lf 14228185172) (lf 117108525670547) (lf 117108525670547)) (lf 104465954168982) (lf 120960776315076) (lf 2089213)) (node (node (lf 6241624093) (lf 128653061865496) (lf 6241624093) (lf 6241624093)) (lf 35738221977629) (lf 68725987057749) (lf 3547567)) (node (node (lf 125906229469349) (lf 125357211287616) (lf 125906229469349) (lf 125906229469349)) (lf 46734412161093) (lf 129757943210180) (lf 3350935))) (node (node (node (lf 647185) (lf 1187845) (lf 647185) (lf 647185)) (lf 4228243495) (lf 14027432133) (lf 1957999)) (node (node (lf 100615582834835) (lf 16912539772) (lf 100615582834835) (lf 100615582834835)) (lf 35737953542169) (lf 53332287348761) (lf 1711436585126035516)) (node (node (lf 6375596055) (lf 131952670539816) (lf 6375596055) (lf 6375596055)) (lf 9298023808194401697948) (lf 9298167940976811278492) (lf 3178773)) (node (node (lf 12282355879) (lf 14227783764) (lf 12282355879) (lf 12282355879)) (lf 8412634141899923931268) (lf 62129454227497) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 8560118005452542083208) (lf 131956025983066) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 99135164195684672269221896) (lf 136904835899593)) (node (node (lf 1319057) (lf 15301910628) (lf 1319057) (lf 1319057)) (lf 106114751766697) (lf 16040714439) (lf 62129722695761)) (node (node (lf 7969714099905612644488) (lf 1187926) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288703129) (lf 136904298930377) (lf 17114800321)) (node (node (lf 88521357631641) (lf 109963377180726) (lf 88521357631641) (lf 88521357631641)) (lf 140200551833759) (lf 1008928926708908190) (lf 3178789))) (node (node (node (lf 319495) (lf 3309933) (lf 319495) (lf 319495)) (node (lf 1053937981860438178) (lf 136355146301546) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7969930299079227113608) (lf 62129722712165)) (node (node (lf 46731190509587) (lf 11275395112) (lf 46731190509587) (lf 46731190509587)) (lf 103366442524836) (lf 8855446076609906966672) (lf 1040471)) (node (node (lf 102815008776339) (lf 17046839422) (lf 102815008776339) (lf 102815008776339)) (lf 855787295844155546) (lf 14967070875) (lf 1135043461647171776)) (node (node (lf 29140078370853) (lf 123157785346106) (lf 29140078370853) (lf 29140078370853)) (lf 7121298999747529801888) (lf 15101206689) (lf 3375413))) (node (node (node (lf 1286289) (lf 3187075) (lf 1286289) (lf 1286289)) (lf 11879686309) (lf 1053962173398221003) (lf 139104127639781)) (node (node (lf 117110136316053) (lf 14630838362) (lf 117110136316053) (lf 117110136316053)) (lf 1515577) (lf 990910679573102740) (lf 2089195)) (node (node (lf 12684861595) (lf 139648178307096) (lf 12684861595) (lf 12684861595)) (lf 68723570810925) (lf 68725718556749) (lf 3244301)) (node (node (lf 8412526037914533249156) (lf 138551351017536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 97926090784102505085681668) (lf 16040927431) (lf 3506497))) (node (node (node (lf 1302673) (lf 12080685108) (lf 1302673) (lf 1302673)) (lf 12819243183) (lf 15906611405) (lf 69826572574767)) (node (node (lf 819742003801809030) (lf 10201735192) (lf 819742003801809030) (lf 819742003801809030)) (lf 66524279119897) (lf 53332287332425) (lf 2072765)) (node (node (lf 10805829783) (lf 100067638165556) (lf 10805829783) (lf 10805829783)) (lf 35738356244527) (lf 53332690034767) (lf 3227927)) (node (node (lf 31339370061861) (lf 128657088397396) (lf 31339370061861) (lf 31339370061861)) (lf 1630279) (lf 66528037642313) (lf 3211601)))) (node (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 58827026571307) (lf 125359358771296) (lf 58827026571307) (lf 58827026571307)) (lf 114912455614661) (lf 136905372803241)) (node (node (lf 1543675923) (lf 16107217008) (lf 1543675923) (lf 1543675923)) (lf 8855234388183685070992) (lf 53331750412361) (lf 111225344864161882050265136)) (node (node (lf 7969822190145161560200) (lf 15033573472) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280857) (lf 1117015867454554312) (lf 16980582641)) (node (node (lf 2617548835) (lf 123157516910646) (lf 2617548835) (lf 2617548835)) (lf 35738222010417) (lf 53332690051153) (lf 3227943))) (node (node (node (lf 1368199) (lf 3441009) (lf 1368199) (lf 1368199)) (node (lf 3020251173) (lf 138554572243056) (lf 3020251173) (lf 3020251173)) (lf 8560262142083443753096) (lf 59930565189709)) (node (node (lf 46732801155093) (lf 12214919222) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163456660) (lf 1531274456747122708) (lf 8121032793)) (node (node (lf 981886983952629915) (lf 102264782405656) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738222026781) (lf 53332555817037) (lf 3219847)) (node (node (lf 88255274378863047984037892) (lf 136351925076026) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13624713411) (lf 59930162274341) (lf 3506485))) (node (node (node (lf 1417349) (lf 3416479) (lf 1417349) (lf 1417349)) (lf 15906349229) (lf 7315529805) (lf 132507057823949)) (node (node (lf 7822230220957683957892) (lf 15301927012) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524279136309) (lf 12617996333166656798742) (lf 1925307)) (node (node (lf 12684861589) (lf 105564391079976) (lf 12684861589) (lf 12684861589)) (lf 103916399665309) (lf 121510733455565) (lf 3162383)) (node (node (lf 10846892702916925472774) (lf 119860189937736) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 125907571876035) (lf 15973810374) (lf 3195205))) (node (node (node (lf 1433735) (lf 12483338298) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 7449747535) (lf 17114734831)) (node (node (lf 18143619751945) (lf 12080783412) (lf 18143619751945) (lf 18143619751945)) (lf 66524279021593) (lf 48933972287513) (lf 1720444884026638398)) (node (node (lf 14966579351) (lf 116560312827956) (lf 14966579351) (lf 14966579351)) (lf 35738356211743) (lf 69825498701911) (lf 3473689)) (node (node (lf 89462576903014139050622984) (lf 139652204838996) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13490512067) (lf 16175145189) (lf 3424597)))) (node (node (node (node (lf 303109) (lf 3391845) (lf 303109) (lf 303109)) (node (lf 32438747488291) (lf 138553498501216) (lf 32438747488291) (lf 32438747488291)) (lf 128107132035271) (lf 61030211084363)) (node (node (lf 10403094675) (lf 16912523388) (lf 10403094675) (lf 10403094675)) (lf 33538661720085) (lf 62128917192781) (lf 16175194349)) (node (node (lf 32437673615379) (lf 15704662122) (lf 32437673615379) (lf 32437673615379)) (lf 9150449853405433495704) (lf 1794139) (lf 16712081633)) (node (node (lf 11476967587) (lf 136351656640566) (lf 11476967587) (lf 11476967587)) (lf 11806208974138999439392) (lf 106389051217826615441096736) (lf 3457321))) (node (node (node (lf 110512261243017) (lf 3539313) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315267629) (lf 139654889193596) (lf 7315267629) (lf 7315267629)) (lf 58829979607107) (lf 68727060930661)) (node (node (lf 83418980840616371454885892) (lf 12886007872) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 105015777091735) (lf 121510599237829) (lf 16712016057)) (node (node (lf 6241361947) (lf 10201251864) (lf 6241361947) (lf 6241361947)) (lf 68723570860085) (lf 68725718605909) (lf 3416479)) (node (node (lf 125905692565667) (lf 116561118134336) (lf 125905692565667) (lf 125905692565667)) (lf 46734143692867) (lf 1603340847750348836) (lf 3391803))) (node (node (node (lf 1679533) (lf 3539325) (lf 1679533) (lf 1679533)) (lf 7449485359) (lf 14027432139) (lf 9298240007368016167116)) (node (node (lf 47832447000599) (lf 16107233392) (lf 47832447000599) (lf 47832447000599)) (lf 31339772715033) (lf 66526426882133) (lf 208915598770268)) (node (node (lf 2214846491) (lf 119858042454056) (lf 2214846491) (lf 2214846491)) (lf 139101174472885) (lf 139103322218709) (lf 3293455)) (node (node (lf 11745435815) (lf 131954818023496) (lf 11745435815) (lf 11745435815)) (lf 125907840344261) (lf 15973531814) (lf 3424585))) (node (node (node (lf 1695919) (lf 14228168788) (lf 1695919) (lf 1695919)) (lf 35737416622121) (lf 7449862223) (lf 17114718443)) (node (node (lf 84628054252200188107210772) (lf 12483436602) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614297269) (lf 66526963769369) (lf 17114587327)) (node (node (lf 53328528793625) (lf 125356405981236) (lf 53328528793625) (lf 53328528793625)) (lf 96114251522628260181950494) (lf 52232909938767) (lf 3490077)) (node (node (lf 89464347826477860678582280) (lf 15704342614) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1646665) (lf 16712081641) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p2477812 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x203c40e8b8b14aa249a5c5c4d90e361424481890715cf06245734b89964a240c354871b124d20a629a84b70fe61d244048829164e29b25c3c91f0c6a18bc49589230e0a24bc5c2c71717071aa44934b738e0a24ba5b3cb6716dd2cee59d83cb15312d9e5b9890e8fa318bc5b347478e8e1f425b9c33116e62e063818b7f8d5e24ba5b9c0a506b2247c2d984d9125618d45ba891716e6242c28489070fea21643a088210b7617945bccb6112452dce2a38b73096d2dd626c850f0a0a241c48583cb153216fa5b9cad10dcd0d665a3892706b2240c5b8c3f1121d291e523882087e31abc387892e86b32dc45a3892706b21cfc41a87dd0f961dcc0d2891f16e6248c3178b7916ea23cc0d9828907e223dc483850f0a2a245c48788ef03121acc178839f11f60cc45bec2ff055d2dd65ba8b5896f71acc4874b798c5e181448383f116c7181c47944d589421a4a1f8c1b103520a2426c8b77122e1414289890f121623bc1e5803d082210541f884d5093a2d8c178810096ef128434e4b73968e249c2d98b7296eb0244046830904252dc65a38927034a16cc5b8892316e72d844874b718bc2024404685e711e6084c1848b5996b2243a332c5e10bc619921acc35916df2d1c4934b6d879216e21f8c3c107e210425b5c9170a8e1b7a5b2c549096d2d7e29983bd09991fd631a86e08c6f18dc1e685b886b32d7c47981b311ee207c3fa81a506b21b0426c8b651216142448385ed123e16e45b4c6350c5e24ac5b3c71712452d9625c8731814a0aca332c66512450d665af88f3036623dc0d481b10fea069426c88a510ce020c0278869121e0d6448385090a1e1454485891711de0f341e28b63096e1524026874b0e661cc4003809501aa0acc17f8b5896c722944338083015602d452c4b618d5e24bc2ff866486b32d7c47983cb1216243c2db81b311ee21540d2835916b31acc47d43598a1a01bc45382ff05660abc064833101da2acc5ac807100de0e84381835907212d7e0d28091011a2d1c49386070d82084a5aec183016603fa39ac8510e692d6e0c4839e8e9b1d340364b598dc224aa332c0930122014c02886770e0a19943534b57848208ec1cf4b5581660a8a5a9c0b709712d46174833305412d3e3828922969b1d2c0264b4b8dc62d2642c87410f660a8a5a3c6ab121d2d1610881e111f52d0e2ec81e10d5a23ea5a0c387167f078458c4b3d816e12da59dc5e916730f2c2dc4b3786920a8a59ac6ab124d2cce354892e96632a642dc4a5b8e66296a597c85d153612da596c3490dc52cae05b82a296530f2c54bc5b9152e12d2593c21d044614a4293811d024610fc21d8a58964b0dcc37b4b23816e06cc17582a48fcf213c3f34367876e11841f5436586ce016c1b24b21833a0b041594b1f86022c760f08210963711a423385c683c719ec0f185d896330c041624b1788d60f9258ac9d51627143c4fd4b1188d60faa584cb09162225642f389da962317cc2f28962961f27942f68a2a96132c245124b0d8bc2009c014887d0bda172c4474b0b85d600f40824b0993be17b44b34b0786be0ac2582c3f90bad2c0e30085d88fc320ec3f04b018c5a171a575caeb0d752bfe2b685a095fb0fbc2ef4afb8d762a3c4214af983a6176257bc7fb0b7e1d144124af583a607ea579c1d305912bc6316869895df18143624803908e200a3ffc8630ffd2bb614482008f8b1d7441887c495d7210c39f87f5097112f6010801d09791d861a982ae8e7b01b439e876095d30cfc1954ae78942168a572cac108292b8e3fa885710212b8656287de95bf0bfc3624add8cae01823d1c7470f451e76423879c95b72b4c3714ad9953229e256bc3e10b8d2b561c38aa295a7291c3d94ad1948e1fda567c381058d2b360f085d895970cfc5434ac983c22a72563c27701012b163a0881295871f2c3d8c8570f612b063ee8ab790ae207a3bcc8190ef11e7e3cf8ab707392afe1f085ca957b1d04422477d909e1df255dc61915192ae622283ba956f1d0c3e64ab587c60182559c2ff058d2ac619c86e2955f1d0c3cf4aad8cba018225ec54709792aae0cf822e9553210c553c85710a92a962fc86c495470be41634aa186020e1c16547b98e8e1ee254fc8570f620a9254ec2fb05912a6e3a287fa953312e454bc82310761fe254ac2a515271fec548c8190f6d2a3e42b87f4951b0c543624a8b94ba1ed2544c86310c12a1e29c86e28f2f21043cb47bd8e921ef2542c01f003a0a92541c3e1086d2a063d087e38e8a1f8a53fc8490d751f6e3ad88410fb529f617f82c894f70cfc1504a79879616f253bc35b00c1089612d822494eb1f9c42787d494e7172c2e4846d0cb20182538c5cb0b9211b41f24a63891e298a537c685091e0202536c62f0c4529ae0ee86070bb529a631a862094cf214c532c8631051298e13d808094c3207c42b884294bf250c05b897c94bb1d0c4114a57800e06d452b4759834a068a3a6c7590e6f013439b874c94b71cc40034a59800e295e0268731109e1d2a52ac5e30b75294e31f8a5186921b82527c3cb13b1293622383ba9497001c036873510a21d62524c75900d9291e3a08858948b07842ed4a43819e132a520c2e9131913ee52089fb09f62752520c4e509d2276216ec2d705ba25ca278ca4109e2279c27289ea89e313c426f89fa948327cc50184db1439) (ReplayFast.packedGroup 6 0x2c5e1868bf8962300a458b473f8c0e1cfa258c02916210ff601c83fc87d300a41f4404580660112257c093096112ae04984aa895b024c2574297812612b2069c02501a5035601280d481af009406b429581220a5a11ac091052901060198040808700cc0214225846a08920c8c08f0321298e01c8a6281db00d407640ef806a03ba0f4c03703d103c601a80f087cb00a41f2429981220a620c9c08f03250fae01483ea87cf00a41f343ed80520fb20e8c02703a1073601381cc839f009c0e741cb804e072a5e3c461178d2f465e98bd086cf00a41b34c0f8c221b12606c18905ce0e6a416c83b1059302e1028430908f074c1f785da8f67211c3d9482b90ae20aa3abc75700d930262a683510dc5301e059835105451d4e026880d0ea5301631886e0980714e44f44839907220ec40a4bf597ea1a4a3e2c7c500d91cd639a8006980314e45c847d78fde21443eb4bff8a721b7a5fec6b313212fee00a80a1065e1b5c1174bf9838e1d825fbc69517eb1b845f9caa710692b761ef85c68cc3196456e465f8cbe017c3304bf183c20b125f7c5e704bd2fb65f486b117d71acc5034be993262f9e35789a297cb262c5f1c6b313552f8635586ad13252f7e0f282cc97bb0ff4241848f0d4d158e2b2856300c12f6e0bc839097b3136c25a4bd785660abc0ab80d497ab0e1407482c697a71b4436c89ba97a3285436989ac979f26cc19c89c894e329c401485ca952f13bc54b4ac7806e2b1a5e6c4ef04792f2e21e843b04421d323abc84f0ead2f2654582a0978f0edc2264bc5942214244eb4bbd804a00a42664bb7897e2dba5d5c38b05992e9e31a86de974b12843168b9585121a72594c2ab0b952a0e19886e690ab142454148218c7e0f2c3fbc6df0fbf2b4425a4775908e1fda25fc4bf0daa2eaa3a0c6930aab2e9441a44bf921e2eac299891f097e1d042f085f90c0e17fc302891b11e6248c483862f0eea15542ac89171216138c59447758c5e24ac2f0890f175614cc36f885910b62154423883b10ae20843ba87df107220442dc85bb077a0f2c0d9890b11ee154c5c58917099623bc27184a10fa22ddc052803d03de040426884128e83243c3a0891f097e2e5449589230c62243c5d58533174e242c2a989170d8a0b3c5bf86d30e1e23fc48183390dca215442b87cb176e2ef447d873f061623cc477828916b52e9e5ca8053121e013c2598ba70ad12f0e2f28bc30dbd12fe35e890f0e82013c0298b950b5215a42848907097e24ac48f80510a66248c3318ba10c62171c369870f123623fc48183590bca2ac45e1ca470b752f064238820977f211c3ba4bbd86da1c3c4814bbb8c161b125dcc8470fbd2e9642b8ba497572eac5b74bb7859e0e6c1cc8189051223bc18e88f29757243c5c08baa8fa3138c3e84bb58126024431686350d4e19d448f4bab809e014c5d54bb194a614045d84bb3957a1aea5d8caa90d752ebe2fc85d8975b140435d4bab8ace2ea64878ba78d561abc493870d125d2a0e3078a82974b215436f4a83812602345414ba3907620e25d0cb7f121d2e7e250840c973b071c2fe85ca95f72bec25b4a9190861aea3fdc7fb15220a8a5cdc3bd09691d6e3ad806c973317dc2e34b97924e2e565c0890e97271abc487474b831216843a586ba90c30bdc43088f2902f206440b4b918c621b7a5c7c62f0b752e3653386228b9f0f742e385cf07752e2e047808d062e14345b44b89968e2e1e3878926970718b42e44b79867e1b8a5bac85f0f720a825b4c0cf022d2d9e1a48b618b422d163718b3b954e204257bc6c5158b0c1439647458e8a205a530c79d102529560d985ba8fb71f6c036484589e6208e0c485a0854b02dc152481f89de1f46250859c8e8b2ddc3a2883c8e972b144224749807a06cc5764743851207fa3a0c70b16fd097e1448694847b0f2c25a414784be08f428a88ef123e2dfc381892b0c6a051a12fcb7f0e162dfc48f89230c5e1c0c12f892a8e7f0244046873386122c72332c70b12450e5e381892a847b241c48f84d906b219944858397047a248c5bf891f0c5e14344778703028d19961e584b90ff21d0c4118b690b7d10261ac891f09b2029420488ef0cca24ac399890b16de145448383cb09721fe43a188230fa216fa332c6350cca242c399c50d16dd199626c8665124e1ccc48b85111676241a399c4d90a8e2cbc36f466589b22dd428a8917120e151c1e58af7096d1026052835909b22d9c5c3874912561994493814704bf0d644878b75122e097c2a3890b0a12241c1cbc5e5047a248a12fc90f16ea245c26c86df10aa216439f874110221fdc41085bf096e242c28489070bca1024491859d0e1615dc497423d8b662d820a3c91f06b22dd448b892b0b6613642dd881f10421cfc3a08773102220d442c87f50dbe051c2a3854b12161424483890f16f22294433808309422ddc349825f047a19ac334804d125e1d2c387873312061d5c0c4839700da03fc0b385a28ccb199459948618122023416782e3168919962d986650122023c2dd881f0e7e210c35d86ad059e0bd447d8903070e0eba3a4cb8706b213643a48703124e1c24382890312460bd42f186bb14c216ea414c1e50bb51d2648f892f170e02941ac86cd0d9623fc4898749122e1c645c1474989b2229443380830ae22e1449186691052242c5c488610e92)) (q (ReplayFast.packedGroup 6 0x1a721a0c34119fb190c3704cfb96761b7a67cc5f90b9133de1788189073933d61db846107cd33ce428873699e317ec56b4cef99622de255fc60f157d33b624f845b0d2533ae05284cc81c3025c0704cc5998a0632674c51510ed339e5698b7899cb0f842654ce3850a190c34a4ce18a72337e5bc8b3b0b3930960458c2499230b9c6484cdd8a2a2bba66dc77b101d33661b98c5f8666317a63cc5a318f2335e0bf874c99ab120c2564cd38a1232a2668c64b0b8d332629d8cc8999f0dcc666c3331819332e27184a10fa2050c2d14cc9823a14a2663c18b198b1d443c54cc38b4611542d04cc183ce177a65fc14d013e034a65ec77f0f950ec601e841307621052628c031005631444604b55867a2d5211cc3410dc208e41944cbb86e632e619c8189073532de47b800f002600443e34c03954e2de224bc54718050fce24b83f3081d32d600887aa996700444054cb190ba205c2d04c778a9631da657ca470dc132b624b85a29957143449f4ca987c2131a653c2a10676069e0d38a58994b0f742634ca3816212da1e1c75707862922650c9810cd2260a1e1cb4d07861cd264fca1b0cd2286264ec3bd0b9508b60d0822c99230ccc6484c9b93a20db44d14c998ff612da64bc085011208021e1c3c3096932561e585c0992728943348a22992302dc6068ac30545323e19981810735323605c82a29917004c0078036991300f420a4c878bee1722642c1b30b81320e33a85d699030bb419d4c7f816e2a541fa4c7d8bf2172a53cc5ed14f11dbe25084fd0b390fd62798b3c81c7040c3ad876f01c50ec61d883f498f712843348692880706240814401880610042ce4c798a6e31de24d859c98eb172c2e38255039512ae58d84aa86770cec639c1af0541076e10081ff032e076a638c28910d131be0af8a4a98db28b425089dc98d72b8c25a4c69877a319e0d285ca98cb31944f584dd13b1319626d84e313a5318e29a84b698c3182c2e44c5f85120b941cc4c5d891e0ff262dc5f90bad31661448b76987b0f741dd433583620cd4141821d1879315e06c82c698ab048c52c4c538ed21d3a628c4a10825313e04580870b45313650b89fd0ada282a489c9130026003c00887a4800f0f4400387d898971dec5328b270c4531263578978988f27dc622c6af13cd310e35789f8988328ac61fc6af13f930f631c82469877074c0ff4c3983161cec3c54c3792f615b44bc4c3593d627a42b689e6986719fc4ff4c318666227a616cc2d185e28242c089fa985f15c42bb89f8985b2884503856d142930ae50e8539142130a61b683390731309e4ab85e71395309624f84990e99308e068835d0561308617b803d0401307e51085391429307630085d69837286429c8a0c86fb0dcc1be898c982f305c60cca330c6a28aa60bc5b914553056204891a98271ac44c548df91be28b431a8a249823128401e841297bb01ec2c848eb804e009415948d382ee03b2463c8d3118d239e2f385f1144d0116046804491c7238c4a982db1261238e17882d91269237e318863f1445236e27385a091af250406f899491a7234c4fd84ed128505662658159098d234e27284ff127d233e3d28539101922be00a88ae91972de436f863f12fd231e50e8a0309ce252a461c33f0c7e22cc45fcad30dc122ee02e813290c700e401b85de833f067c43148b792660c2c4b748b3836629ea457c0c911570acc15882530399229e2848aee913f0b940d982a091270db416c8398910f142443bc60f0d8921a60c482f1073d218e12581ca90af14e44d64851836216ea00dc8970035213e4418850908321fc427483b90f22102418c8731075206644f8830901b222c40c480b91362032404c8a310151fa644988088fa721f43f447c790de1f4a3e0c86b0f8d1efe44787c08f5721b43df47a790ee1eaa3d2c8870f4d020643487a48067008c019404580460112020c0230081010e01180428027004c040401180220202007c00f0101006e46f801a90a3232c00d484f918e006a420c8bf003520ee45b801a9063239c00d481991a6006a406c8e30035202e475801a9013236c00d47e99186006a3e9c8b300351f1e455801a8f83235c00d47bf915e006a3d5c8bb00351e9e467801a8f4b229c00d407780ee006a03ac075003500e601c801a806f00dc00d40338066006a03cc079003500d601a801a809b1f1c02640078f8e001a036c80d00d91d4641887508e7720c439d473990621ce23b7c8410edd1da642087688f2721443f4478d90a21e9a3c2c84f0f491e0e42787928edb213c3b6478190ae202a3bfc8570f7d1d5643187548ef7218c404416b8fa605aa0a4c7d30291026e3e9809a8ecb1f4c3e047638fa61dea3aec8190eb9091e41d8246833720ec0cd42478f56091a0cdc78d033505ae3c2816a8ebf1e0c0b541498f0205223aec77f0291026e3b2809a8eab1d8c04d406d8ebe01b23a8c75d00d901363aa804c8e9f1d3c026473b8ea20132003c73b000d1ce639c8006978718fc5e14bd580722f725aec2e716b90c0e1818bd494df00e453740e1805a0382145c0890515062e043818a831b021c0c640bd803a02f205fc01d017d06de00f81b681c700b407141d7805e075a0ecc02f03b1076e01781da87eb00c41fa43d180420f421e7c021079d128e04584a2894b022c25240bb803a02ea5fcc3110ec1) (ReplayFast.packedGroup 6 0x213a0fcc0fb073d00960118009001a002c012884080af339c53d402589b235da011c009001a002c4398025004621ac1858d94804700340058009004a21cc011886f05fe3652013c64706961b82011c009001a002c011884101e6226c0fc8057103221e43ce8d6700120034005884100b2223c013855f0f561c5c00d85e70e921f4c2848d4c90f307e4004800d0016008c42080f300ae2064441881310fa21e244bc17101d921f6004800d001621044418d730f4a00942af888b0ada06245de4057872a0a6c012805710fa2164528487d804a0a6c1ca8057001a002c0048d6700b2223c006800b0012009c3d58d2f161a14246bb486d8bce34ba254c5e30d75015e02c888f10e6003400580090c5a18fc31a88970fd219d402b83218c062b3202bc67510e6015c00683210bfe320c2ec81e7046a1a9c5ea841d1aed07e6006800b00120094439883b060a202c43e889b001a002c004802510e60c144058059111e0c043d585eb0d76210c3d88ab7036623ac2dd402380b2223c012889b10e600340058009004620ec182830110161eac2f586bb10861ec45914023816e0164447889b10da06cc54a80b7004612e2014c3cb153229e2011c86d072a009414d80f303d60c8436080b700b2223c44d886d03660e54012829b01e607ac190800d0012002c1e587d30c0a2a7c41a879b0052008c21b849503f2225c254888b1932346a0fcc059111e06cc44d82890bce1a6c0fc866715f1346e38b881890db21b4006800b001221cc01283091acd2ef62d085330d82346a3e2c7c506fd05ae090837102d52bce14181b103f123ae02c888f001a002c00488b30c6a1e9c36b87e891470d4405982a8804b00944398d3d11460e1c006800b001223ac387880b1b3e210c5538059111e1c4c38a801b0c7e3642475c025001a002c00488190e12228c38d8d6490ff151c410487d9ab62062012c00d00160024427800d0016002401288798d56202a3e3c0d915e501560c480fe804b00340058009004a222c6be80251116002c004800d11d61f1c43c8059111e1c7c6ab801b1abe01542f387aa80ab0164447800d0016002431f8a5310b2009c6aa40258016002400688eb0f8e01644478bbd10fe21e42c98d3d1146015443580250a2a220c43e83cb0e0620641a4854717b21dd442c8d7b1b01015669e88a30016002400688eb0f8e2ef443f8879113632646a4402580aa00940118d4e977b35b40068009001636846ce87c111d61f1c43c870d1a92222c1a48bbd1aee142443e8d831a7e36026c1c18910ba205c6c14da1801a00240058d959b2a202a6cfc89b00b2223c43986bb0bd62fc44364d9d8a1a35da44dc89b1adb34f4451489b8016002400682cf1b2a226c47587c71ada21e4172802710d935b66ca8d6c804f21cc01180271a43181c690426f84de0a6202cc059113600a40138c7c9b370a241a48bf69b330a241cc8d978dc2364e55387ca80b301643638d9280b300a401385cd0b9617dc02b80590cc61aa436788a29b2b1aac4414d938d52228a6c8cbbd0dbd34fe69f86e89b1f14fc3714d8d8a7e12da639c28909421a6a1a2c34518e5362e2a38b789b13180c2ec4c8d8f962a9c59641a7835e069a1a3c3471919361e0b780f09b0b181c3624c99869202dc2a384f31931360e2d284a11b031c2c44b4bbd977a222a6bfc575195935f638c88189af718fc3744d7983662f0a6bbc029004a132a53cc1b314f135d60f485de99fb0d3c67e4d73805200942ac84cc8abf00340058009108214142af4d7187661102693c0b71a4d08261d582089adf23ac4374d6d8e1e226a647c371191d11562298455096935ae0a084b69ad315b43e84d5b8d52356a69fc029004e34fa5dec00d001600242998547177a21026b3c80b0d56213a6b2c6a91015358e0bd810c9ac30a4c1094d5f80ae008c0138d5d841e084c13682989a9b18146a64d5b8e12228a6acc28903f1355e2f0800d00160024391871f10f2006c31f8a5110b2181c6aacd2f0f55354e35e85b0917f22fc1514d5190b21b82449c2891125353e08b811302de064a6a6c029004601642198cd5086d352e26d8ae383122cf457185a09a931c0c40c4d4783120d242d28b3b0dd1351631f801a9a8718643624d41879a0f1452c487390e61acc4414d3f8c5a18fc2e6888e9a7b1abc4414d3b8ca619440304d39862e34de06782b09a6b185421b436186c20d8c0304d3389c22d4a3fdc4e1016e1fec25c4d31838e1722697c1b31a0934b65f78d2b956e20d2679c4a319e61fba1a6c34d03060e7a1e7c451079d203648b8011001e203252bc1ad14ad34a617f82c49a4b00c439b8d249a4f0cfc29f8c989a4b11f4691c169149134860f08309041d02a605482a2956b1324265815b156929de6118a769a3f004400980349a3b19d42ec4d1b804a00a426745018a0213ac5014b9987c62e6268cc09d01a5345e0cc8237044d34562f18962970706945c14d138e462402688c63f0d25343e429877b0a4d1d963b2885e9a1b0a041cc4b2b85ce2caa685c41b076a0f9a684c5e71a0f06cc5c74aad8116022434d465b8cb62ab2682cbc10b75157e012802910fe157c2674d0385da0b944e64d018bfe1b1267fc2f119750ec627e83b086830d0467f8b4d0a96190436f4cff8a9a0d0c3714cd7894213f43b78c770b46153466b4285850a))) (q (q (ReplayFast.packedGroup 6 0x24ac049808d086e0ef438589231752245c038806f00e605a447985e71a9214e4134c6d1122505a639f8b5881ff05a42d98bb7172624bc5d4891707fe13f41ac837f124612841d489270cca240c0c4826911e6181c39f88fb1b4e0a2c3ca892b0d9e1eb4485890f01be21842eb86670d2620dc5e08bbf171e03fc05284c890c301cc1fe83b50f87131c60a84cc8f5b0f2c2a38d488f2b0ea45cb42699752245c0c484a109fa020c43382f1007a0a242db81ff0f422abc3ce87790fc61f3441b81051912104c4348cf70d3a1a6c0a283c9048a09a46924665972624bc5c383a9972624bc3638ba906fe1ad439785b30d6a0ffc1bf83a90c362e4c49786ad168223ea1d4c37f124624ac31f8ba9122e12841ac84fd10c22eb44248ba30fc21a4c33385d707de104c01e8b4311e50dfe5c9892f0cee1c2c493837f11e6180c5a1437f86b22e4c497870b124e1c4c48182f5175a212c3bc8849155e210c5538a8f1752245c0c48705125613f40b4803d15e6040c08281fd012e06cc1bf83a9174e11f6367891e87532ea448b808310ce152c2a6873b0ed602fa1bfcba9122e13f42a3823c86b32e4c49785e90bca1994493428b972624bc5da839682d32d645d489171b5a241c27e8bb7172624bc0b489270e1e1cfc48188f3031217b4178803d0516199c33b867f1246247c25082890d3620dc5e08bbf0f3a29dc0828201121602941ac84c8851736b44838169124e1cfc479803d0bda2e4c497870f12062ea448b84fd03a6177c2ec83ef0bfe248c250841317721c0c41b892b0c7e2e520b4cb93125e36b44838daf0bd22ea448b84fd152205a4039807100de0a2c48181d3172624bc1c382c505f232dc6d780f30f620dfc47f83a9172624bc1c382cd00e201bc0288bfa86ff2e4c49788b31ab50a2e6d6890702d200f45c9892f1b5e17a45d4891709fa074c0c48bad109621343bc874702060364166836b07160e6c1ce88ff06720a245a7892a82d323cc0e98b93125e05a448181d9870e2c620b4c07300e201bc4798a9d196e2e4c4978daf1b5a241c2f482b91752245c27e81d3114a020c4338189175a210c424884b109a2adc3d88ba30fc21de440b87471b620b3406c810316ba36cc13381d90f2a1e643c187970f5a1f0c661816906fe01b41998b5108fe11f423a839f16ae10341458ced0e6d330e2f48ba9122e020c43385a31986102c3a781b50b7936ce5c9892f1b622ea448b818901e601c40378051199a0e6c47f833117f72fec0764db19752245c1b5838b199a23fa54ecb93125e36bc5d489171b5a241c27e81d30122023454e82fb01b20844162860306d60e1c49189031b520624425884d0ef21d1c07f839b014a0cc41584daf859e0bdc17a88f312060e1c5f84dad83a62dec47d8dab96de2e4c4978b0312462ea448b807100de01cc387873f0c0a240c47985d90512179c333867f123e18bc34a8837107e2f043a38cf706d60b1417f8d07196d36a627f84a89b4f0b6c1718b8712052c0e33b8b029b4b10d41da83ea8b6f17b401e82f103120a2425085a3102620543ce8bb91746080464485b716ed368e2868d00847f08fc122839e995b15ec6564da18a6a08f26cfc773020932661738c98976b18fc49185ff1769367631a87f50b760cc40d282ae9b2b06740e64d91814a0a8c06788f69b071484310454f85fe2a9206bc54f078e12d2047c08f011a013c08b8115013a035a6c0c30b0d89223e140888e9afb02dc1544aed8be600f41788aec9af70ef42e34b018dbe0ef45804d77965a35ce5688d8c9adf06940fe4d6d86721b826b3c34b073135962fe8a449abf0a241cf4d5b8e1224aa6abc2b3013a21ca6aac17f0b41353631a85ba9a9318fc65e85b89a7f151c69ec6310fed34ee29f86de971f247c1ac8b8e9a472e044954d1f9b260e6a68dc547172129de2f28a7699cf12841e586931a5616e265eca5d1917216c36f4bd7869222fa555c0cf099109ae1c082f900b62f5c0a68153065e0ebc36b826b15560aba5ebc2f905612ef6317862096db1d1c1cc4b0d997a0ca20abc2b3055e055c5864b3986aa0d5c0304b2385660abc2e485cb02ae11b4586c25700c12ad63038a8c953f0c5418b80409533138459e4a7984f60e4c03e868694ef18bc59c4a7388de056c0304a598a621b640b6814b0265295e30181df0bb119163228b6c91d723ec008800f002620c244dc021003e17023e0c5d90bae0fdc0f280388a9323bc0088013001e1f020c3c1870a921682447c2870e9900260048a7686c300241b0488b8012347a32dc0090cb5220e0048d3a90fb002455a48798012322a03bc00900ed01d60048074806b002401a4079801201e201bc009006d00e6004803890c7002443145638012158a330c0090cc121ce0048bd690df0024539406180120182435c7d507a1202e0a781328e9311d469146478cfe177a2afc2b1056a0c540e643cd8aee167202cc3490dd100a61e683c514ad00960d881a914b1008e180838117e1003606f80fe801702dc014400990e60034005800900460094437805905fe0bf440587c109da213a02ccd6f004b008c006800b0012009402c880b09be213a02cc0250046157c02c888a8abf0034005800909b6213a02cc02309b2157c02c888f001a002c00486c50e32355c40c455f804a008c439800d0016002418587c109c2) (ReplayFast.packedGroup 6 0x9cc11648979042263a41dc04f0022003c009883a90f32c143e348558142225a3e3c04f001e004c008886287e307844b4439786160c1c4ae86ab12d105a60278ac681ff004443c4073947e01463578a04809f03fc48d8051120e17ec4878b7f168e249c027839680df1d8c3fe404f96b2013c31687c7121601bc4778b6f00a2241c07f891b00e30c2c674406f87e201cc038806f02d232dc5d48c99122d1f1e028890701fe2b5c48d47c387c213320b4c16907e30fc4481473f85f20e1c162447d814a0ac2134c54717b105a65ac8051120e03fc48d826909b205a449382ff10ed09a64878b3501fe246c02889071752245c42a860f05fe242c674890f11de062413488130eea348c07f891b1752245c02785470c5a35ec5ec42699752245c038806f00e609a42d085470a6a24ac365891284d32ea448b857704d224ba120cbbf0f3a040c3e381fc81270d24048c2d105410146048892704820142048c0510f8603fc48d8093012211f42fb88a488fb0fc45d4847d0d6a1caa23ec05116e62e14028c47d00a2249a23ec47d1665014607f891b00a21cfc1ee847d07e20ffc5d4807100e61cb4364868707fa316a39fc47d125e2ea448b89230942014448584ef077a2ea448b807100de01cc47d892b0e7e247c36a88f691f72ea448b807100de01cc36588f7922615c429a8c6b0b3911f623e89230e7e24ac3818b6e91e7199c2eb473f8c62013a1f8cb891741080631d874c80a301444874053807a0bc410040518e7e03fc48d805100a6171c3e183f10cc62e0459a48a58cee1a9a39fc0ff12362d1c39f42699752245c038806f00e615b413443f181fe246c316864f07e1219e1c582c481a7005406947c381fe246c316865507e11cfe2fc892687e3013c495408f802e04ca027c90f166a243c1f8804e811b05043a640818be631ea027cb6f0f8621643ba8ba9122e0234040890b0a8e1b74028804f16f623ec17f890f09b612dc05282b106d21abc369892e811b023c039807100de32dc07f891b0122023439f892705da0b5c17488f311f6240c2fe8b1e8e7f01cc038806f196e2dc448182e505a223cc39f88fa811f01cc038806f196e02044858ba9122e151c5a3892710ce0fd447787c310b21ecc5b8890306920a840d288a5011e0c2c5ac48a581fe246c26c84b5077a31f2433c08112162ea448b854710c31dd442c86de8f8702044858ba916d51e5619f88be8c030ce444944e58e162fb2133c61106fd020e067831305650206041826709ca005c0408b6e89cb099c04184e503c22d622aac34916e9139607f891b0bfa01cc1fe85da897f0cfc370408181fe246c03984bf09ca13341ee808107fa29aa272c0ff1236013c272850d09862e7406944e581fe246c2fe804f154a2a3418e80d286ff1434145c31d0d89099e07f891b10aa2dba041cb6f11e6020c07f891b10aa241c2f9892304831c2c5d0408396de23cc48780ff12362154483828b11de2dfc385870f1246240c1788ba9122e128427e803d0106219c0c48289172a20dc41e883f0f3a2ee440b874703fe080464484130b4a168c1cf839d069a099c12084591a490a2e25f807100de01cc5c5850d196e0a2c4918721120629441a482e510b21ecc6c884c8851701cc038806f171632dc28680ff123621544838ba9122e1284145890306362a92145cb95106a2a9c52840ff80e201bc0398b93125e03fc4778b6f05161c2c4918555171632dc1bf88590c022dbc5c9892f0e0624ac385892309ca03fc4778665863a36121bfc07300e201bc07f88ef16de15545c58cb7172624bc387837f120515565c9892f16de1c0c495870b1246139407f88ef0cca0c5c3628b6316de19945c9892f0e0624ac5d489171216151c145855516de2e4c497870f12061c2c49182890e0624ac27280ff11de0c5c36285e105162ea448b8b770c0a241a332cb93125e2dbc381892b1752245c48585470e16248c272870f12060a2c07f88ef00e201bc0398cb7011e016418e88590c0321b447944e596de03fc4778ba9122e13642868515121621fc483428b85162dba204c3391ada364c44943a985a606cc5e48c8486ff1c0c385892b14a6248a1acc7b1054105a65d4891709ca243a0a3c3491a5e354209bc015033a21ca07fcb6f02d203fc4838137172624bc1bf867f028e02941ac88f70b662d646d581e505fe22aa1bfc13701fe241c302835911ee16cc049808d00a6175c1fb83eb086e05a41bf8605172624bc2ec85b300a2013c38781e505fe073445582af08121b5c381836886ff18142ec80f300e207a400a819d0d8221ca1acc359124e0dfc0b488f286ff2e4c4978359124e04dc48582eb03662ea448b8c7f0a8e0e5a1accb93125e0d6433f813712162ea448b80ff120e03cc2d986b505de0dfc304860111e6248c0d98da910861ec4152437f9752024c04680530bae0fdc28d83eb086d0d6609b890b016e03fc4838b6f028f16cc049808d00a6181448781471b4a10da09bc0ff120e2edc5c9892f1752245c038806f00e60d6449384ff06fe247c5ac8dab1b5e07940f088f30bd604dc65b83a914ba29fa1d4c1b3172624bc04980911a0e16ec491862d0cee18043534137972624bc2d9806f009e0ea404088af01920b0436986d1026e028a1d4c3d50f850dfe5c986cf125d0d665c9892f01fe241c30285090e06)) (q (ReplayFast.packedGroup 6 0x16b42d783f9083e1d7449145af8d56111c4ea85ad020e03b404e8015089333042ef8b970582078445544478d5616b4083893f05ea1b4c4d580ed002e0ffc5d68843154e1b3c22389ff0892175c3638a05067230143528a008893120c1fe4447820e1aac49f82f5175a212c3bc8843154e1ad428080ed013a036436789ff088e0acc15a82fb0662257401e86c7020628140c48c0513f61c4450044478d56041c07686cf13fe24fc2d682f5175a212c3bc8849155e210c5538ab707fe0e5404e8017034a11245e482b112460cc41298493088e129e3638a0488931ad428082f501b20bec4ae88ef007a0a240818a0103122e22223cd9d0dc230144fe862d1402071c2fb814b846a2f52083c2fd04c2052c22380e91792222c083807903ca2fea222c1c10565075e36889f8820f111c074814b05fa09845e4888b0b5a1aac1fd81d70bae177c05280cb019e042408385e103c2257438089c105e611142c5858d089227e2222c6ab12ba0bcc4f383fb0bae178435a86d113f2112425389d5088a13d42d747018d56279c35a87090da21b3c50287150e2627fc24b84f1140212dc5688b9083af098422380e90b5a177c0f081d68b5b1a0c342892283af006422380e9029609840eb82fd0bae177c0f3888b0b5a0acc15888ab06ba170c55c45ad8bc21aac4ae801913821c0417989e700321aac36386d1056222ac50289f906622e5c29f86e313aa216427a8bb2888f052c13081d705fa1aac56a82c9058e32a40e981e703ca0dac1c7803702d20fec34185d7088e16b4380cd37056622ac12986c70b860da40ad84cc8b5b1ad42d68701172e22aa380c0450a2e044a2d6c95d13821ad42d682f30bae178460e85111402044c0888289007605ec3cf81fe88931aac4f386b513f613c429a8afa888f098417e82c70e021aac067826105fa0b240f3814b03ca00dc163838f02d20fec4f380cb014a2b544e08ca912ba0bcc34185d7089213645758c1d0a222e5c2138a0113f627f41dd84a9088e210c4fc8a8f18c52bae26c86ab13ce257417985e10d6a145c22285af87760ef4575444984c20bf465482c903a6079c163838f0296079401b816907f61aac0eb89ab15aa2704067844901961a0c2eb86b5022a064c25384450b5e124a222c3b7088a0184388861b198707240ab85cc894f2e5c253849306ce10ba224c6ab12ba0bcc34183fb0bae178435a803b008a10ac60e8b97077628044fe8449051227fc0ff862f0f362abc55388491ada1aec502870709e1052e0a582608b5b0114089810d0b5a145a0a5c2fd01ce0b24163838f02d2078456a80c10146052c66183f90089330e06080e701462b5417e82c9058e0e3c0b4868303c200540a580450bae17ec455414b822604340a585ad0325098635486ab140d075e35486ab0da6281a0cbc19704c208dc0eb4cb584da0a52659c0cb056132a60f082c88f0714fc295435d86ba0d6c03041d783ae1e0c0db4c7f873231f656182a098f70c2c184804098d7186428483090d89308629a83cb18d62b1a522c1e1154203a45228a6f159930566848a8b11652fee37d82c497930e345dbc1e705892ed60dd85ca97532a9c5434ba1851233da5cfc5d918ba176a5ccc21503452d460d281b916a225e25cbc5fb10f12e4e1f089d4971f10ec3a64b8b877a133a5c4c71113f529ce3fa86351719013e0278a72953f013c54f4157809e055a591c04f16450d8602783609117013c445465b809e196a441c04f110521f6027887c8023013c008400f809e003a009c04f0025158e02785628cc3013c3304a6f809e29ba437c04f10dd010602780408087013c0214a63809e298a030c04f00c12e1e1fc85dc970b1abc51f42658502099434c4b81809e156c2ab806096ff055469b400985fa033c00440a985ce02a25bdc04f002632ca5bac04f0ac6198a5b9c04f038e34c42e5846d02ad2ce60278b388013013c69b82b300122dc61298b6f82b60da25b5c25704aa0ada5b1ccbb16bb364c6b64b598a8e2e9a216c04f0c0a10c4216851500812d5e02780131969245e02782c90bb6245c2ec4b4f84f207a25a3c4530b712d0e027855d0ac2018259ac04f07c232a42e385cb02b211bc12a8060823712241dc844a815f181c2ec409b8e6e1cd4057811b01352cce00b80ec94af05c452b4b1f8c622602582c5f70bb12bce2fd85d885c70b8c4b747838f061e3a143c34b050e0e62571c4dd1041092612482348f270f2c2778c6b103d1e362f28d488ebb079c2ec43438a8e2e9c42d882d14da29a4429877b174621645e0885d0c6a352431b85bb0d261a541e28199046e126412d8c2514921e343c98735044a110409180af19920d0c2cd875c958f136c2b6859c953b26c40d9895495230b4417289528ad3016c2b44a7f936a18fc4d84a6b816e1e5252bc0a1026524be31f892b92fe2cb44e349278bca0f2c2778b9e9247013c007888a892f125c4f5853f1411247e240845f0959246e2798ae280ab02dc17380549033013c0088013001e206248bc17514c5243e13c80ff809e03fa3a5c4970dbd13fe27f874a9217022c67949078bca339a481c63f17ed1eb62f287ac804b007c0124029803e00a247fc087198d1d2e17a874a91f7138c6bf434585ca0d1247bc65717310fce27183f291df17d461048a58cf6295a3a4c08b0e910f3e1d983ce845b) (ReplayFast.packedGroup 6 0x12a63fa8c0508e327f42fb8a00873725ac4a68a371822287a1cbc53f16590ba63b2832a857f14d41fa4265867e30120a1c3070f310256355826103c2076404a89c081c71824206409584c212a435586c7140a07843848a0101c607ac1748349012a2fc41cb893f0286176c5668c3314de301427a807510b20fdc55e89d50bde2eb20a1c2e90bc217f430489fd1762275204ac4a906920ba413086ab03c21c2450088c9121a22041b5838b071a0e3c4d581f908e21a0c2ef85d907f60fe42f085fd10c627544fe80950c7e294c42c885b10a6217c5e08abd1a0a2e8c3de87470b721aec0d6832906560e6c20383c104ca31ba071c6ab04c22324486888103c207ac35b86c7140a038c1648aa1059a0b3c1cb89c106d60e2c1c7893f135607e423886830286177c2ec83f90bc21632071c26109521aac3638a0503c21c2450080e306d60e2c1c382bf1356270448b83330bfa27f4529885910a61ecc3de8b5117320ca2071c26109521aac3638a0503c21c245008b3f1382038c4148d650c8e177c2f089fd13fe199c35c40e3802a098407184a903d62fc41cb80ed00fa1aac59f89c113ce1b1c0f087091402006435a83fd0c122b343338c330e5e1aac1308503166a27f42f186b90e0e281235cc62f0692294c5398859042a1d6468246b7802a01ec1c68bc917be0e5c07644a980da1aac4bc40e38d5601b44bc82610d56038c16786b905d20bbc0f089c1127e2a843cc8a450b5a182435b89d481c7098435581e101c6182420687010d0a07e41c782cd04c21aac07181e10c121034380868503f20e3c33b8a011866036407480eb127e02dc2ed83f7109e2c644e08691140a02dc27c86ab0e0e27ec02a84a90ee627f454781bb193a12e23cfc631117d1c060f080e30c121762348c63117ad12a627c805519321de4502884b0e0a12a450044f5871e03ac166440d8d062e1a071c1e104c21aac4ea84f50e022704206838f059a03a4071440d8d56275438089c109ea07840f58261081a0b141cb80e3927e02dc3848a010bde1aec42187b105460ccc071440d8d561c044e081e104c20dac1c5838d135607e4199868309ea1aac38485df0bb228041f785e10bfa1aec4fe8843109221341e58ab70fc21d1c2dc840d0d220e623ccc38f01d20b2a384c6771b111c0627a81e104c21aac550802313561adc33b8c330b5a28040748709127e281405b86310f291ade2ec86030bfa1c2438a8a0113fa281443f89fa8d5b0d241cd46a5860e011408744a78bfa176a224c301195101b635486ab00da281a17ac439077507d600780131011075e1c2816905f20e0c49182c8820f19e433d892280db1aac25381d7071e1aac2d7810700da270455182f902de0b140fa83310e261aac49f895d05ee1ad450085f10e2a231c35d8843154e301436789fe83eb0ebc3898cb5049e0aba036c6ab03ae0e3c2d7895d00da03ee35586670cee30cc50085f10c620a245fb833901c71b4c4d5406d820e1aac49f82f503ae0e3c2d7895d119224340ae86ad0da61b4436789ab13f227fc19c86a506de01b42f086b70be2112450089d50e221f044fd809503122a1c29c885910ba217c5df88170e8e16841cf856f03ea038a036c6ab135624fc17a86a506de0ce4464890d0d6a01b45008711118e27ec35d8aa9150d01b617a86ad180a18c4144885910be2fdc3ce8abd0e8e19ac35d839f00da03ec3cc81da8d4b26ac19c858713f61c445008c0505122db442f45af85f62fc22c6cbad13a9050e19c8843109a2a9c3bf8747156235b411c832907320e6c0a1845d04b605f43a6458b85122fda0ebc6fb03ad07e6009800f0022213a0ebc1d7058e0bec16782cd03a62b5408386ab0b161b4c36789ab0e0e1c444ff893f138225745028a010c620ce42f882891ada216442f879d157a1d1c0ff81f90d75162e0eb82c705f60b3c1668ad5020e1aac35a81e701fe1a0c36986c70da226ac4fc895d0b16281446386bb157a27ec42c8a87067227022c5c5e10bea21e44ea4587867232e45d487ca85330844107824f053113fe03083e3098d111e43980d500b60732210caa717fd075e35585ad03ae178422489d5083f17640f3887883af041c355893f088e270420f80ed013a005c2d6858d05821b1c50281d713f6162c27f82f50d561b4c2ef85d913560ff4210841b1562132c2d744ff8b0e27e4299853f13ce169c26441d78ad613fc29c81d68b1b15ac5e489230b1616344fd89f909fe14e42534447883e15ac08380ed013a1aac49f86b5070e2cfc17c8b0712ba2f2450282f71246162c2c688c713f627e429c86bb1086212c55388170dc61684198817b056e0ebc3898295849e0a5220fc10701da027400a86ab127e1ad4223841f13820e1c59f82f9160e257450286cf0e2a1c4c17b82b113fe231c50083310d762aa460244478b5a178422489d50eba111c1fc8922889317842f485f513fa257417d8b72883f041c076809d002e1aac49f841f0892122435283fc88931aac2d68107127e0bd4076809d002a111c4ea8bad10922abc2ef81d3058207844ae803d1ade0aca223c5ad0891107e08380ed013a1aac2d6893f088e275420f86a50926330449146a58d5616b417a86d313560fe449181e70d8e1b3c2ec8b03140a27fc210841b14020ce42658c050b5f279c42c84f91765107e355844713aa)))) (q (q (q (ReplayFast.packedGroup 6 0x1f8c41e4ac1958226ea64dcc9b137534b64dc89af0a8e26a20bbc1771a59213e4278a3c9a7f26ec51f89d1083635b2696c1710a61137e49e895b18e226fa131c263140627cc270894a84c7137c4f384ed1279089e196832b04c6089a691c3491349313e62789149a1727ec2a389e696a32d444b14d07813a00d216bc2d705de24d2679c9b516f2260a676c63f097d339e52384be99cb070c1574cc7897e25f2660c48b178d0de64d28379131532d619f832c99671abc4ff44e9927e13a449d4ca1822e22bc6c38112975328ac5198a3f1752291c5d3416d8a6216c40b68b7a990326e41b989ce98df06cc4c344b18aa612c2118c2310dc62e9c5e741158db2045262ac31105610fb630283ec9867281460ac6b3134130464cd863113392fee35789aa971329e45c44be1944227dc4c489d11236253a213cbe1084e1b7a5f0cb7913062e444c041158d52045227cc2fb0565137e27c84df127d02564b48a35130a02544e64bb185fa0aca08ac6d502292eb619f8b8996f21d941944a79867e0ce44b9423193622ac44e341cf86ba0ac208acbd70c0a2f5c5d6811508d6342c5c486d10ab22e04262855307ce00642ff872d0462181c0e78a790a5d073e5b683a50742073a5d6c11508d6342c13b827b0bbd2e2608a846b07da18145eb41158daa04525b1cb39056909964db8a2f147628d4132898495cb26ec51f8ac19312106c25f4abd8c6202023e3c6870f8d2a7630d89f6917732844c446b9865626da08ac1150d5317e45eb461b93ca13745034449818a028a1cdc39b13c5109e4d986311369106e519863114710fa6199832a822b1b6408a43678d5e07e208ac6cb06ce1b4420d8b63022a2fb21d3c6b10b72266208ac8bb0706112408a87230b0a0fa208ac3bd0bc204542138bb30a1a181c2574115889222ec2c8848d09220ef45d98305074e178430286070bbe01141618115095d174654e8970895f12bc35789d513fa25745028a0113f624fc01e88df0b72128457244af940e28844f2894f147225b45d484a109c62b046444449917612bc39185d1084e141c30d8cf50a621aa422445d191762dec5e38481157912be1c188bb1766181467a853116f61ae407f85d30ba2124c23384ae96f714c457584c896db0be44554b6388361b443908bb288371b4445d839100fe09ec13b85df08361b0a520c2f10c6a2d8a45dc07d16d91b0e1da83fc8d73143436182c90d53028407641cf839e09621b3c6d906cd14be3038d7487d713bc4fd43e983ea003c3548b7a8747003c35c43938d6607e216ec2dd133e0b444e642dd85ba29021b3c6cb175a10945c4836707d205cc2978b99084e10ac1f584930a5e1b440b98391072617441d182c9014229645d843eb8026003c45d83ea87d32f5c3028bad0da20d9c298817907220e4c5eb8b89077a0fa400985850e422f7c0398be109b21e625f0c6d10a6216140398bdf09220c1430385df074e011416181150fbe1e66357879897bf28ac4fb89e5147e28e43d68a2097af1b445d9c03b176628f2575c09f15d52ece3578a0290e713c44398a3a976302840768aeb022d2eb613b827b1712177a370c8df0dc12ea660b8a3e97330fa41f6801711751096212846707d92e4e02e805f06d12e2620d83b507d12e1e4ce86b314012db60bc81730a621b545e34b518512271a583c8df160e28a2572c4fd15c92c1e518862f146d2bee0bc81730a612bae0a6813289f713ec4f08a0309c628721d4c33f07512af61d385b095730d74554c2f9055d20a641489ec954328fc5028577143d212642489fc91df28e45008577143522ce30283e8911728844fb84db140d21fe43f8a0690e721cc51a487f944209a44fb4873945e27cc69f8a1c90c700ec51d484f940615dc50e484d99322512425c1e517d921262bb8a1690871abc51c48298a8e285a3efc7df105224f427389ea9053136c27089428fbf27ec4f384f3127d1e664fd89e7140234fc4ff47598076267c383c6b314051c0601d89848d77119c1f246b980762dea35bc117181e01120b3c17f0b42059c08141f5802207d2355c03b14790f4e1e9843108be0eea2fac06106ba32ca2c6c503011912a61de8b9c856f070c15b44718bfa1762130c11d18a900ee01d8be0821f0d9c21840fb87961f7a04ac6311b3502362fd8b3480db34243178d2c80771aac13086cf13fe1b4c4d586c7140a02544ae806d12f20bb401d86830d0a19dc07d81f9140227042f88c150c620c0c4fe84bf0f2a24fc42c80a5016e2af44f386bb175a136467289d480771aac036897904c21b4c4d586c7140a0cfc36789ff012a257417688c9121a220401d85e10952216442d885f0f662af45d187471166320415186bb13fa17ec2fb89d509f6280438a86311382366c2388289172a19b43358371073e1274046403b84c21aac2ec85d703ca043c3888715140200ec4e0410f8d5601b44bc82610da626ac3638a05067e1b444fc809512ba0bb44fd8539150e015c42c81b30eea2af44fe8c75077a043c35d84b50bea2e4c4f3410f8d6a136427d8b3509e100ee0f281d30d5601b44bc82610da626ac3638a05067e1b3c4ff809512ba0bb42f888c3180a0a2434889fd10b2217c0528c750f3a2af43a383b503fe1aec1cf80370076136407c817b127e039c0874471867e12a442c885f0f661d1c4598c5f08e1) (ReplayFast.packedGroup 6 0x13f449e4435886a10cc23384ac9c2726bc4f589c5128625f41998b2a9c23285c50d89d914ee2862707ca7d02d22aca706c0ff0531382e1848d429c1328c44c389cf146e01b44b54e07943228b44ee89470b6e2592702c2d105b22542701c6dd0e59380613882109aff0c6c67443a9939235fc1d44dff97e62fba6fec38901d62aca072c0c101ca028a32bc65715b937ee02e805b0cc537e602d81c910dd37de308831516e52eae2e681150b9115d62ba85790e7a1fac6b8862091d703fc4918bab11d52a4e1a48c7085030dd4140839c81230d242e485c7077a06941348a93012137d64d0807113c537ce4f28071134537c63058cd09bdf1abc4a74ded8e16286a2cbc349073e1f2c3e68aa7174601642cb8698830b06142d0428b8a2a18641454deb8a2a185436248778a1e21da580c547151e2a9c58082689bd31acc4cd4de79676207a658c18919613796515864f1465378e4e88b2b129d378654c894e9bbf1acc4d14ddd8e0626e26edc70314091f4e007801300221f4a6eccac31861375e23484ac88eb11fc23a869898430dc41f44b6581722d925c4c4db1841242e14d8b888b6f13f42db46858d0a1d72135c35704d5226e44d890a8d6f33a435b4d4580263512005c4f700151a96352811080ab13cc02a4ac78a6a2b1a5bac46f16e90df6191837c85bb0a6c16e44e98d6a13a26eac48d07f935c62288d70809f095c0274dd3810e02241cf4dd183021682113c099044d373e1b98c90920f18bc4834c91992225e2348c0b70d2132ee5588d93197536f66de89f687570eac1094dbd93a2262451f8dbd144137360e08b229b972de45688a9896a702dc27087750f662d4c63482a89b93144c6c04dc78f4620fa6e2c31719d1370e18e8ce897fb2ff44f34dc198ca35b2426c84d12fd36fe2bc8a489acf035415882b31726359a0a6c25300c1035604f814d01a936f664c894e9b770bac4a74c919356279c4fd89c1192224fa6dcc97f12a22fbc4b94db78e8e137a6dacd2b0b7536ce60989ba9b631ac44cb4d519aa2104a640c9b913ea28fc50f894d139e261c6408c908aa7154c28284c69b5f1c8c4e84d079a0e22aa6d6c3cb13c936ae0d287309943033c18b850d19412b661e582b1055e02940d28ad89b53067401b4da78d5e25726d2c33904be2fcc3724029817200a26c4c71514390ba619c8d6d06da0ba26bfca190312251a27cc1c709f1359e129814f00c1354e4cb899112de0fd449a4d45801e00446a287be839f0c340e74d2d829e0da25acc9e713f62d645024cc3899a22ac15981bd17010e9e1d38a30846308c46968829074e18d46b689bf16b22712262c05b098931be5028d7b13822ac44d54b6b938a2ac44d74029816200a20aacb6b1701054e0a9815505612036009880c98db27542bb89d897bb022c04385a496af003c5ab4b99872a1caa5bdc2831acd2b1655b8aa71b392b060d98d4c83af075c1634a5980be330a2fac0c9099916c65168a1918da1a4a2c5c3390b15039e0738034898b03442624569867e0ca217bc2ed05ee24ca2acc82b0c4113165c084cc861f0c3c2fa43e7898e1334067851c87b3017c2b441158bc20ef408a853308d62f5c2fc86050bfe181c1ec83e7098a15642a980190da21b5436c85850b122b040288ba88b130c4445545858da21cb22afc9cd06922612297c57713cd0df61be8c9a884b27ac25089d287db1ecc04943d98bf20fb21dbc96313b62f7450b42978d6626620bbca471a9905b66978858822b04540b6801700320edc1da8bd70daa1b2c2c285310db217fc14b83d90bf2181436883bd17322f7c03e807b02ee162434385e115822acc29743d994b2354c2fc8424852f17fc1db86d100321b6400b8a59076a0f541ec82970b6104ce0998aeb1016016c2af45b18b6201f403d81770d0e14bc56282c68b631af45bd42978a0a0a5c2d847998a1a2aaa2c2c6d10db236240b686d517ae04542c24589960e31bc51b45859afe16142c485f90c0a0ef43cc80728b1316141da83b70032005c1de83dd0e5a16242f0852f060a0b1c35e87c7155601cc560cb07188216e452e885b15821abc4d584bf12f1162624886868b0b16142c480129b23265c2a3899098df28c44f189f5145231bc50f43a7874e28623cccbdf07d61e626c4c5ff17ad361e26e84e11275357e4ed89ed09ee2512673c62f18df19a4483416d8db205b2114c22903452e363188b8d180922ce637896a8d5328dc3348a3e895f0d2460243a9945a27246af8964874f151c4f7416d8d961aa43688bd7022a0ef42f088b302da18142ff860707ce11ac25786bd09921b54583872d1b0e0ea435883a7134225bc673898a9b0f0c1416382c503ca341a257c60507ce11ac2ff8607077a178435e84ae97bb020451144af8daa2aac25747c782ee03b2258c07f17b905b65eb88b30d521b4408a84b10a0a18142ff8cf507ce119c36a816d0b0a16243e38d7f97da1afc5db43a9945626ec51f8a3912da26241d489a291671aa44598bd6890b36545c982ae852f0a5c03e848516f50ea631f83a898cb291c2dc44098c7e10221f5cc6513aa0fac4f34d7b9a16281253cc6e314f225c459689a49a4729e46918970979f03a449144ed8dc61b7c5e78631136a2ac44e544e989d2140427689d49aeb141c5554d5b8c621a52050c0a100692c7e58f89829aa3)) (q (ReplayFast.packedGroup 6 0xf5c28c413181d604c455980a315f6031423580609d931abc5104ec7932e15c44ca4ce599ca0182758c9af134e1dbc4da4e4796761f4270ac50d1c8d1aae355877513ee0ffc6d68eb11d8e3b2451084b50a8e3852764c71f1d8f0ffc6d68a2b147238cc5e089f714ee28cc5e085b90c7e3b163648a3e9d630ffc5e08ec71d6238cc7628a3e9d6327dc2778eb09d8f27dc277871f14413b164fb84f7129e13641ff8dad145628e431f8c850cca25b2761c6dd0b261cb430586c51d830c2c5f641bf837e018275fc72113a1014e2f982890f6a2abc0294ebd8392018275dc0191d7306745cf4eb787c2142426780a50b9606941544d058366179c31f8d049d6b1ecc59589f696172c2c14180b30e6d061629d81849cf7125c5098a1f0a6a27d26d0c46713b213dc4a14d9d8c0e186a11ec23d145a1abc3678a389953029445548438c0e38f211ec23d151e3684553830b156e1b142f08d9d146e1c0c421423d8d5e28e438186af1472204430e830b0b662c1c51b8e7b047a1c3c6c281e11952181c0858298847b38d418580451c6a277c27185390ada2ffc2d0885902f61dd411e8da116d227c26d0c4d90a2a14344ef8da113e12dfe6d584b895bb1224226428f8422083c14781d094c72b346b2838514c510c61fb83d70861196e030865b15b92cc63688a838d5e07d22c8c9f5140a284c29a8afe8b1f163c3688590851b2a0c25b41df83be0a341084a83892e14d450943d387ee0f4a30dcbf103c2245a1b0c5fb0b8d056e51589f71b5a186c5984107820e14241f08158820f041c71780d105fe2b7c15982b10b86056c267410786c214145108a0702962dfc4a781070e590d86068805d06c21b04158414b8622308a083c9e509fa182c0688a830b8e17241ee81c110122fb43058d310e42016c17f82b1029e028c0758e3f020e01fc0a58c5a95071c844e881890b2603443168655147e3ad42e284c5142a30b429c86b30b42268c40882ff154e2a0c1584eb580ba055c759c2ff1bbd2dfe1338045022f034418b850d16fe045a758c71914413abe6c28ead861238ba1ccc349051232341cc4a79872a0a6c53c4eab8da226b2754c9ad097e25ea3cac9b70f2a26126d6c9f71b5a28aa747ce8f13e53a9e6b6858b10b225944b18959178229da752c1c90b9133162fe8d308277057c09d8cc49d4718c431b8e8b0b713a865d18e9f892a2e523f4c013001e00443f443ed87da216274ec6b312b93a6e4fa89a9132227c44ad8e99867218046c986e49d2f004c71f4e958c0a0fdc71e842c85770db416882ba9d271acc4c74e91816e2d2a1f4c77f07d139be32c86a6961b17dc2eb45ef8bde26d2125c24b045d29be199836f04422c3462f41439aca0784238814314dd11c60f084709cc703a473140e383c2038a72cc189127534564738a351cde2892473c8e71a2a25a22f1c5e31cb22782747c9e10796289a527c9eb149e285a48fc6b3138117be4d489af1362249c4d345e38bc617ba087c91f021d3a36387883a891717e42454e8b878a179c0128d4c9d13151c53c4e8787de135a742cad104d13a0e01d89b69d0327f42f3895c9cff0c2c66e4c27984e271a695cd2b16ed39f638189a09cf70bfc5e44e799432285c4be8d0912c139de21289f09c2338444f54e75896e27aa739c24f0d4d39c60f0840c9607079c5814e6f8bd6259a736ca25142e25144b18b5110d2271a5adc9af126e2d6c4d24bb58c262ed2171c9790d6625ba16bc2d705c624ca735c5fb19e5299e5338a689cd3188453386e0801b062416d800c82ff05fc6124d71879e29d46b8445988b2114c2ce4e6787ee0eea732c981130630144c34e6385fa0b1a730c045021906fe0df85c89cbf0c4c5b94e5d89122f1c2e38dfb1bfd17be2f789da9cb700ec4f08a351cb317945134e57937a263c4498958998f331c4d74e558fa218c467d4e53945e289c31a8a3a9ca300ec51a4a8b98622a2c6844e4f8772175a726c3fd0bad392e0f082989c93230c4ab4e0d85ca24c248ec34912392d261a4805905a22d22700c5e71a91243e706890f1c01391e06184ca82ab143455580cf062e05542868317148604543624e4593f6390e35989969c83142455d4e3f87fa122a538ca7118ea072c02f83e49c7b0784184891717e138ee4d389b50be62552057c60703c20c2405785db14c62fc2223c4471155169e2d386c49c7318b42e38b069c0f381c4e44e37939e25ac4f18a1f0b6e253271ac31719b9108e18a842289bf27ac26f89f089230fec2eb41e383c60042246c48d0922175a719ca39145617944f24e3184e209b42ec427584e609d42ec4e2f9bbe281a704ce091451002e512894912ce002c4ef4d879b0e12d2716ca3912da2fbc5154de193ee37845034c93992628aa715c31b19b938a63578d7a82d3122c0b48a630bb1389e01b80390bb538961fc842c949b0fec5264e2393ee27944c4896d129e002c5154c9f993e2882211c6c508460842710c30917e1122e2ed890f0bad122624584890bad123e2ec848f0bb5387e4e08e1d8d66263270dc6b31409386600c8c749bff33cc2e3846500c133ce2e582550b8d24761688b4a91b30c7460746e9934226344ce89531b2237fc37448cb919633ca448c89111b224743a6488d911a235448c874c9c2f11bc3314e158e2e28fa233c46713a613cc49d446789de) (ReplayFast.packedGroup 6 0x4c008800f0b26233c0fc89130ada07d43e9892301fe1454284854910821acc48d883114fa32da0fac011001e004c0fa87ab0c0e389a0fac011001e004c405801b0072122c3df81f907260d9c0fa86d1122615b42db8e8c87270044009800f0f4a21042a487c70022004c0078039091607ac4258cb70f7e202c00d80ff0c8e1c3c1c987e9107623ac54587a69097004c008800f0066248c7078ca08f4b004400780131016006c01c848b0f7e12840fc8b8916621e92414c5ff1905202e38587c786ce07d2319c6c50c2e1cb22e7c9f70a8e28fa2c7c5cf096914be2b8891a850b18cc14244b1862234a455181e5013912465ae8c2888f3316c5a785da889b071c2e28041086d112e1848c0e888f2444368892c8007000c04c87830a5211e4221437d8aee15b44d186d11329090636f8a47190904ce09880e481f7112c072c71f0e160904616871f0e1603941208ecf01f614bc4fb40fb8e16111c38b871f04822a8439080ef006e039476781331c6a0df42bb80fa82671c5c385871f04822a8439080371a0203942238ecf0a3211342bb89d113762ac442c87750265113638f87170e16090455085ff0e4200dc2238ecf140e27044d5893f19760b6c17889931c7a2572099c5ff0e421c7c01b8d010e161c5c0728241088e3b3c2b584d90aee09a425b89d1129e0ef405281890d66268c09982b31ace0ac42d28b9304a62dbc24a861b0a623a5471286d50899111e120870b0e3e1b64616424181ca09044f382410e3e111c4fd44858db22852223c7210e3e1c5c0728241088e1dd442c8c6f01de1c7c38b80e504821dd442c89fd16b21b5c4ff44478e4203bc38f80371a021c5c0728241140a13644fe84470db212d414683cb014a27541588e3506622d1413b444798de217440b80fb1c6a09da120c7170e162e141208e3501de1c5c072870b006e1c7c3908ec90d5e27dc6d6837d17b21dd442c86df0dae23da120c70b0e3e3b24390870b088e00dc38587171a0213645c281330b4206246f7413381de1c2c01b8811154e2ac43578a2b13762e9c36b8a3281cb1c2c5f681090e161c7c767872101de1c7c01b8d010e16368c45380e517da30b426c824113fa27044ae8cab13aa09dc178803d031217b409942418e421c2c12084478d5e2742120c0ef0e3e00dc680870b1b46229c0728bed185a1364357896d161e253c4f282f1031200f42d0813390262efc1208dab020903966808da30bfe1c2c38f80ef01ca04cc33c867b088e006400988af115613042428bec888f229c4578e2710962e7a099c8af114e04cc2ec85d71b5237541fe82af00fa0acc36c880b098214c2099c0190bae17641da83fb088e163c4578cc309821b640998530888f22bc03d81e9090a130466140e5914e17fc0728e4f09123932072c0ef1a02368c38b870b0e3e1c8433a88a719ea330c05286d9092100de38f80ef0bfe1c8429984e515be0bfc385871701ca368c4538173115e00dc03e84470db21b542428491178e33aa248c4d9092228844e8896d14562c3c51f894f13ca28cc1788189007a2b146cf449198821abc4fd89c112ba32ac50289ff148226aa242c7c715f62aca223c7170e161c7c0f186af074f307c51f41e393f6281429c89f8806f139417f80ef01ca05cc45785ff1b4603b470782c90cf20794248803682e71394084c5ff1c79039627287170e1617fc38f80ef0e42078c71e8e7b0db20bfc56f83a702120b2455980e503ce05cc1c843a79c6a0bfc1598ebb115503966bd8e7b0db20bfc29982c91566079c0f28bdb072214c407286d5087200dc1dc85d70cce2e141d3882914ce08c20f1c71f09ca0bfc38b8e7b0db21c2c2ff80ef0e42186c25885ff0e3e14cc27282ff0e2e39ec36c87211ace186c07785310daa12240f182c903ca111c00b8add00be12120f1c2ff01de17fc04e81e303ca05d4694409d9156027422344b185fe12c45ed8d2915660794683801711a530666c889a09673265435989f895a31ac44dd40fb87d628144fe8d0b13ce275407d8c6e86fb36b44e889bb10fe2b44558437999360df41bc48f7983228fa46bc8d713f117566c684b90b9f278c1e58a2881df03bc2ff8dcd08970bfc27240ef8bfe03bc00b871f0896139456f82ff1c7a173c62d8b050f820ed41fd81e70a3201142e38e97031e19822e7c71f01de1a7c2e7444b81de17fc6fc88f707ba01842e3815901a21b04224c4cd009e0ac213bc93f13f6208c4e0414f939e14fc4df413185fe2fb2077c70b0bfe389c0778131089203ac5f6413181de01ec03e870b0e2e17fc7138df71bf2198403085c707be11841fe8c830bb607a46fe81310db503be2ff8e271bee37e4390812d029e03bc33080610b8e0f7c3618bd500fe08d20a7c5d9091e19ec007412d961a19e424540ef8bfe389c062805d0e161c5c6fb85d5029e0bfc18b81e901de01fc13a80a3025604b422586db0c9618aa0a7c5d5018a017438587171bee17fc6fc872105622ce40a78b6f01463b4c6e2887901de09dc5db4ed387fa375403f84890a6208d436d864b17a93b4619c86e486af0d5c197444982521122766c6b11441330603781048b9f19d42ff85c7198219ec33c8d311bf20ed41eb83db0026176c022806103d22b7c17f81530b9e03a47664ecf9d9628820c7c0e9031e3b36065810c9d971abc4fd45cf8b9e))) (q (q (ReplayFast.packedGroup 6 0x2b2656482eb05ce255a564c97305e22542561cccd18be24c2550ca37139e253450f85f513c5186630c89f6953f26b44d48937057e25c2541c9cf137e3a244e24a67887a2e3a523c42f13a1290649b84fd135d24ae4a28931127230c4499492396162922489cc311586333a051c0a300e903ae3598978806b03ac01a46579cc21462306c60d0cad046655387810dc614a41988119065d1d163a285f4921f35a441c884a82ff16840bf859c91d725e461b85770da22622469c0430a321c8c109c315038e33141098251038e3572467ce59137922be11a86a68197032c17e82b0818b031403a465d8cba3a9235dc4170d75212e2f98c7290130c5c2898aa48f8f17d40c485210b4512b649e89bf13d6062426f872d0f9e1b4440b89e91cf62bfa243c43107ee12b42438c5a8f6b192c63045658c1e196a2adc31d1b450bbe00c8b9e847f1c7c39089d10e2e185c18486c5140e13640798c6b00860bbc6908a21031228fc1a48c6b13ca156c2a6854b047d156e51086e310b221743d988170b42156c616423f9442062451f8349125a23a44508c1f0ab61edc3d887b3102e1f2c42c88fb181a0e7c12e86d91376323c25f8757047e2d322adc1a514f62f4a177c2ef05ce3afc51e41bf947e288450a83a717fe033659d8d68817f211c4f289bb0b66187425980bf12da06fc3168de50c96220c3298a3f1472056419f84bf0be60ef442c87b3177203342648b4314421cb42508809129e13f464440cd814a03346dd82a2837f3b142e481a5017e25b44dd84b30ab6253c40489d105ca015c29984c9019a030c0df455b93760cfc36e85c9034a02fc4b6884713ca0bac15080570f6a2abc06381bb8daa0e9a063c71f0e4628e457689d0817f26ec259844b134602fc2e385c907c60f740d281c50376018403a80c7099214cc2b28a3f00ae1f1c42540bf8896268c42389e5137616cc30e862d1bca192c4418a3f14720cfc25f885910ba1ecc40b80bf0ab6132405280cd0546212e16a894e908f142459a40bf9d5a303c2828a0714420e9c61687d0812f040c0828097017d210624785db173e1b0c70c483b9a1e1b7a418c60906121b1440cc50f0e5920361a48d7c9017143418b80cf022520264fb87e98a1a1f4a3e3c9f70a1a1f1c3e9c31b0d891f1e28685611d8628820dfc4c7194a0f8c44181bf10111f0638d87bf98e62742192c96d0d9a26ec4a786cb13a20a240c484f30b26285461685a11022206c3c087470a5221a41928ba08c3314d450a427b84f627dc211cc6b17d909ee75686cb0e3230b413d83918e36274213dc3950966337438c8a2104f62f8429a86cb142909ee3668e2f0387039471a8619159216bc0f08d5702ea070c1c8826f04f6108c2ee415b947228ac519862f02b51c964ef8bcd14491c766248c47185a3b2c35789c10c9b246c49f46298e062fb2301c8390b3917d625080328a3b205c3b7435f8a0a0d7c2648ca50a03031c03a44ff9ae634ea0c8c153032113a629c8d0f17fd117e36a811b0c550a6614c807b121d0f9e1f08bb487571e5451d430d861a252c13184d9011a14044f0435f968613fa186c26309b2023427442938b92171c0e483e300c1082e2fe8b7284131abc49f41cf8dbe28fa0dcc8390d31020e3878bec80f31764247868680ef0c3403c846d08ca11bc2fa807706be0abc0dc80751cce1c7438d83e680ef01e4236846f0bea2e741868077039e07740dc80830346082c32f86290bb2182402182088417180c149820a839f01dc03c846d173a119418680751cce073c06782ad00860eac28e86031ac10eae1868607075501de03c846d173a0c3415882af019206e403a845f0c06181c28e407580ea01da22fc30d1a6e01e42368b9d08de119473384c708be197c367864d1c7a2fb2326c07908da2e741868d3708ca399c23784c708be147632f86cf1765117e18680e50e4a147203cc30d18460d74672407780f201dc00741cf861a0ac40e7804f08da1332116c67500be1934353845f0dae18ac1168d1c8f5707843018d1c8f4f27cc29f8a108cf719ec33c800e8ebf2c1c2138ea90a72331a347c3f91839178e50281e3127e25e44ae8b2d1b262a4a071c5e1159a1d7c58487c110f2038c1c780eb058e2acc182830b184e1b44386870309ea17a42f5868f1d021e9429c84e70bc51e964a285e712611a3e50b85e712c117ae50585e712bd178e2b685e310b2216c42e87b31746205c2ce85a10d161a3c0c48db9128a24c41a4889e8bd328a42f3896a8bc700e449544f5941e28044c18949143628dc273856d031214e45b340e38bd2178c47381e101c613d400745e9946a28942f585e912ce003c0f084f48bd317ac2f4896701c6277a3afc5e10d09191e42c880309ad16ae0ce81e88a93274436889c289170e341c78e71001d10d63bd8852885f1abc4e043e9894214e43a043a38be62abc3f08743108e10421c9c60f110e0f8454f84370b562ca42674367871e003a0fcc2ff056107d609882b081ff17e42e340398c7e2ffa019c18909fa169200dc9db0c5e2772009c4590969003e1d181f91506003c386880c802304840be83710b0603741f4875e801f1f1c368891303ea1f4c2c98011001e004c405801b007200cc3818819119e1c3c41d80ff086a178430786190f7e35145ab8bff1a92216c1de8ba31d3e10ba07fc7c70da2) (ReplayFast.packedGroup 6 0xd1e2bb89aa860715f46aa43018bfa298c59f426391060a4a07bc4bf0eca15a2059cd45147a1b1c51d83010da217846958d4f146a351451e86c714761b3c517863106021b443d386df10a61dec3de88590f6627cc0598a11140634ac44c88e1124a25a42f989e101ee26146e5833f1296098c1a38b270a52149c2b48123023a10fc21d836b194e0b3c169899f06060b1c5db85ad172d0d1e3688a110ada3622131c33f1b9618c436f885f0e8e214c3bd88590f6622644708925139a340c144813514de0d141a3839f06e2299c3c185270ada15fc09d40f7946a25a42f989e11a8a28f43638a3b0d9e28bc31883010da21e9c36f885f0e8e21643ce877513e602cc2f08d2b0756252c1318d3d096e0ef41b085cb034a11344e6828905e20ce41cf80f703ee074c37c8af2875702cc6a28a3d0d8e1b3c2f08e5d146a17cc4f0851b147628bc31883010da21e9c36f885f0e8e21643ba89f3142234ac19183ab139a18044cf82fd1b9a2c8c47380e703920ac469680a28757351451e83011a560eac51a451b87ae399a1d5c6c714761b3c51786310da21e9c36f8a111406226447089250e2a287427883aa889b28d44b485f313c2351451e86c714761b3c51783010da21e9c4f980b30bc2098c69e83bd19e6172c3318469089a1c5428d48e7814a03041318d8c8d8701d4266461b80ee34c2180c7590166280c51a8d45147a1b1c51d86cf145e18c43688a110bc234ac191889911c2249472e830112d217cc4f08b3507c22b5c2c684d919e6172c7338e17143a30ac26683ab04ca070403a43ab8ada216c429885d105a1dec40b8b270b3a1a2c31143018166351451e86c714761b3c2f08d2b06462b346b2861b06021a0c16782fb1a46261413288590f660a840d285cb07c21b0a059ca03146a351451e86c714761b3c51786310da228442f08d2b064622644708925144e239c359899f159a186c1808667059e0c1c17d89cd1a460eac4a5898500220e6453980b3043a2f2a6a7ca110eb227cc30d82cf060e0bec131894b1a4e26126a2c6f3176504a601a812901450c06180861a9a5726dc3698bb29a4318c433483e89983330425b4d0f943e128451b480d95da17d44b043998c3a39a20e1cc6b03850a36259828c84631b74118413585ca0e62064c2e710190036273800c80eb032403a412b825601d2094c12900e904be09780748187030c03a40c1818201d204fc09f00e9005e00b8134802b005409a40ed802a03b2675c2f11ab1053e0a789c29293252449c893118be24da673c5351ba1339650a89a313ee274429f82d10aa913fe4bc89f9127e02dc27f4ccd9426287c2b68a04998f08f427a4cc38ada12846b485a30a72320265dc6d7101532de11e8948995f28e42828ca5837e281a05fc6d5142a193c316860f194a142436b80be994b28fc4fb853f00e221846f0446788ce36844f543ed939e27047428bfe80b325ec509899513860fb402c4c5992a631644c74ca18512323a64dc85f014a1d1c35b817b073d323e5f98b769903287c4e78189129931ce26a825f137913d627a89ca8ac325846cd89c486bf15841af458786da161a471c8e31272255c16f898c965f28144fc89e7165e2ffa637ce57134d318649b89490b1624c261bc0c7129d30a62e78a2094d726ec4fb894f12da26241758a6a97af1b445eb8a419c561cb214cc48f0531289652089a691df0314158480b817e2622392c5930ada23bc3688a0e829b033c18b8045022e03c465083e31a6e053415940f190160c5c2868b6902de38540784665819e2ec2200c2d9185108f60bc86d30da2283c3818a370e1a286c29c8a010ada1c3c4e589b5047a136428a86c10a1a277c4f88ab110b221743ba8803102e12d414687250b421004052817b170e135c0a180d90cad08f611e8a25154a0c2c5c3423d8da2283c3818a370e1e272c3868a1b0a7226d411e8b2d10b21ecc618866512cd08f65008983062e2a94512823d170d30a60d9855495b72b6c15045558aaa2cb20bccc27147105a60bc816895a714e444fc349165a2b4c44f4c278d5e280254bc535079617b454b4bdb8faa1f643c28757009a08942b98cc88feb033c6a74291815e1b2c368860717a62f6c284850500860a440b983150e5a0bbc5f643a5995e17020bbca33145628fc71981770fe90bbe58e83a50b5d0a460578bd317b61424021860703a20c64148828f85de0a3a0e8c0af17a62f6c28480430a0a1b2c36882910d82181c0e8872c852307845ac41d18422083c177829103a10df64cb837d132530764e8898911ee29425edc6d117692f4e2868664971f1b2c39640af8da22fb4057831d1b3902be0578721171e181c3688bd300862fb418481e11a422c74177824f03a12f4e3658b8f17a602bc36886d90e3e32041048c470d5e27ec4e08c9912f12f4e3688eaf0a1e36f25e3c6cb0b091a1e4218bec815f1b445f686070da202bc566807d00f61a1a5dacb4f17d92e3e30383150da2186c5f64b85864a28825b7c5f90cb92d9e4ea89fd13f627fc6738a0096bb2744510896d18b227925acc6d117d92d5e7608cdc969f0c246c24b458be60a243178d2b1a112cee51c8a3f13ca28ac2778820848317cc1e582409663286c3858ecc9653294c6828858848318fc1204afb892e35da21ac4350a512b763e58cd895932b2449c8e0d1265)) (q (ReplayFast.packedGroup 6 0x1c0c38c871b137626bc0a289a512e21eac29789ac85df2fec4dd870d000618145f1898b17f626ec38789a50da226b44dc8071126e00cc4d489af09e60bbc56f897106f702dc57d42ef800618145fd89bb0e1e269436889ad137200cc4d4857f094a26ac155cb01102107463028af680071e0c38686d1135a269c07c89b5006626a44d787031372000c2b689aa828b01c42fc8b6f05fe2dcc2b28dcd008201741b1848711dd044e5808811079903e64d5870b0fad00ce2bf887511fa22e40898971055624dc17789a505ce05144aa80f90e2e26e4691871f135e062453c885910ba217c5df88170e8e2d6c606827f0066136428485a50b42269c24d8b0b0e9100ce17789a5028a25541558937022625c417380f90e3e26bc38b89b91a4615fc53c885f0e8e2d6c13f8c0d10ba205c42c8bbf031201040e8887511fa22e438589bb06f610044d38a25006632b424d892288030f8467886a31a6903e60e885f9055624dc089897105de2694173857f080226bc38c89b9165a348c42c87b301f211361f08eb71cd62d0a07cc14512aa0bbc4d289b5051207442fc8401135e1c641558937022625c417389b91a4615fc596885f0e8e0e7c42c87b310b6269c1d180f9054510064da82ab028a01044aa81d10bf20bbc4d289370afe164c1b889a7144a0b362fa8299874620520a2c1d10bf20bbc15581450e2e26ac359898b18d60784238830900860a620a2c2ef134a0aac49b811312e215fc4dc8d23089a26bc0c48a7910ba217c40b8747181a10044da82cd09b216844d585770ada0512166cb4f059910064dc857f05de26940898971089a26bc53c885d102e07442fc82ab126e11dc2fa8b35134d074620081d1089b14143868b4f1b6507461778113077626e42008971134a15fc4d78a7903a231ac5f241d1937226c422681d114fd100608985d10802217c1dd846288ef0bbc4d282ab126e15fc28285090a3626ba231c2ef134a044c4b8857f165a26e2200c11312e20aac49b82ef134a0b9c3dc83bb1372348c15043bb8e061e0a1b8c5f90a120d1e1f085ac85df1c3c3c1416d82da1b7a155c1130afe2f4c28682ab0616368c4538aa5135626d44d382ef0e1e1c8c38d89bb135e26e41a38e4706e10bbe4b889b1136a26ac4aa89a505de1c0c3eb42ef965226e2155cbd312aa044c4b8857f13160b4c1778e2b134a0aac4dc84011a4626c41cecadb034a2afa177c98b05de1c3c56842ef934e2f4c4aa811312e2262c169857f134a1e9c4d782ab1372100469186b115b62cb44d889bb034a216c2fc870b0b922e8c4da8e3b17490aae60985ee84ab2f4c115ce350299073628282ab039217145a184ce837b11dc140839f14920d2c5a3873682b30ddc0be839c82272f942bf82ff01ca26d40ac83bd037a130c55a8aa512aa26c40898b7d0dde38044dc411385fe05640de84c3154a26c445380e5156a38ec4aa8adf01d224dc1de89a7136a15fc0d2811304aa04544d6822b135e28940e684a1191226ec3ee86cf0d8e2adc4d98d4d137108ae45389a7136a15fc3918719134a26e4576879b154e0dc2089c159037a130c17f8ab5154a03a408941cd926e269c4d78a25094215c46448ae10edd06f617f88a701d2010c49b815901ca15fc15882b304a6064c26c8505034606f430385af163a0bbc13741bd934e26d44d784a1034a094c1de89551c76073464483e30fca1f841ae87a3102a20344d2419385fe0acc1588253156a2a94089c1a3039903a617f88a717a6143406786651a7201140898253022e2da40748061075a064c38c8b9282b305642868a4282b30bfc45389a701ca26d42bf893702b214144d789ab0d5e26ec5e886cf0d8e15b44d989b90c6233ec3b741a385fe079457e4159926e0bfc45389a701ca26d42bf8ab5154a38ec26384cb0dda26e453f86df10b621745d1881702b201d40f282c50df626ec0d189af1d621bd426a41a38aa62d0c36d81bd0456068a0acc2ff154a131c56f86ed137215fc0728a7f0dbe21643ce8159126e229c4d38ab512aa00f471d89b502ea074c2e983bb0a5a118c2b38723134a0bc43a1417585fe0b1453e817516652bf61628a7d10af05d4076457f9356215c2bf4a6f89d60e8a2bfc783135e1b442bf89ac94c717cc5ca48e7833a072a1d1c2f1007a2abc1d18c6915d9215e38687d6897307fc20881d315f901be25c806f02011f5e35789ba8f571b443c147a793161c34568478397f626ea001c4ef0a6a207c40988110eea2a9c3c080028ecb183c56b45ef8e0626ea2d6c4370866120c6eb8ad68aff14e46ee451b8bea269a252c4d90a2a24dc4d5818915fd116e28686c4889b269c4b889b914a2216401d89b710ba205c5dc83490b2616cc30381d1136a12842f28bf50cce175c56683ef131617bc3588bd3137624dc3688857006507464d38859007626dc3ba85930b6607444d68539089a2f34512855b135107461ca86d103a226ec3d58c12889b216401d89b710ba205c3ba8539179a26a45e98937031211342d042cd8e160de2122c1e10599051675589ba800721d429a84b70dc6051425a86df08b623f41228b4d0fce1df4294852701320ecc092800302ca057c5c8861f0b4226d44078a890dee26ec3858e8280d70f443eb84a4800714a42938003024a01ac221444d8ae21c2c4dd43ab83ca00d21b8ca7f0dbd) (ReplayFast.packedGroup 6 0x3c60b880f10e1e1aa2181c4fd0ada332c63c40f182e21c3c0b885f90c0e18142f080f10cd219cc3388cb713be259c50787231242225446e8c93160e327c29c8bff0ae213f42e985ef10ba2f040d888170c8a0c0c0c2874c81e317e46498171160e181430380450bc228e4474892d01b625b44f2866b0cda1c8c60f8bdf193e06fc5d38ba91786128442c885b10ba0ef40d98bbf17722e8c40b88bb16ee03c40f881ef129e13f41d881670fb505c60b8870d02f205c4386839b0cd2036c212c70d17d90e6e3868273996628ca0b8c5f9160e181c30285e102e228b45188a2313ba259450689c91432328401c41718bf22c1c30386050bc209cc0b8835b143e258450b89c5165225f21adc35b12d6257c4ac853917fe217440b8d6912b90d6e1ad840707360bbc29c8a0b168a25ea203c9c30a72273a1adc35b138e273c4de8d7912e50d6e144835b073728a44f18b45130d0d6e1778355991e2e42139ccb7146e277c50789cb1436062427e8bff0a72217440b85a102ef1c9450041718bf22c1c3028607008a178433586690cda009c50f8a2112c2276450b89c502e2250c08b8e7b149e38020b8c60712c217e450b8a0911a2222448a829b0bc2047c29f85430a82025c1dd86d30afd025e01e82f110b2216c5e08bbf174635342dc80971729047e01e82f1051238045d383c90796216442d885f17822efc5d187471a9a2e541a680978362101c39d87370ed629240be8096804f0114013896b12be25644b189570a721eb401c895b10ba045c40b85f51261009e5838045004e22744948a131452278c4e78a970942298c4fa8837107a20fc08b879d1772205c3a38e37129a2bb45508ba10b2a06c429d85371a4a0e6a013c29b008a047c24b85390a9a152c2a38117122222144e189d7141625042508a6305e2062401e84fd106e20d45df8aa7004e314c04b411f808a047c4e389c3137a240445e8a97007212844df885910ba045c5dc8817127235a43b783b10ae61f6a08fc289023e05c417887451182275c43d89db0072216442d885f17822e8c3a38d4d172a2e84434834d034a06c41988c2516fa0ddc62c4171928a250449d803909422fcc531411f8512011418b81170e96216442d8bc10eea2e8c5ca8b77084a275c4ed8d4d034a0fac39885d4822f0c5c28681170fe9036e08f8a33147217e430289e5147e18c45ef80db1949047e2fc8c930c0a181c51f85e1023e14cc0ad830b0e460f3445d817104e6199419881a502ed05c651989e5147227dc54e8a7715b22974198885b0dc1056e0b88e2302b60bfc0d18ca882e3253c4f28a0709d625b401e8c93147228fc51986670e4614144e883cd05120bc445d82ff098e2b141de879b0fba12e208fca33147217e4649865f0c0e25b43028a3f0c6217845d38ba910b20ef46d68bc102e2141456085571176131c5a183550db5036e5ac835b0da228e430289e5192628cc148896d0d9628fc32f81150bc22c1c0b884cd098e327c50380a509b21434250894f007a036c5d38bc310b2216c42e8bbf17722e8c40b841316ee1f440f784d10201036e3688a39146619b43358c93052225b43658a3f125a22844748b070a3e15342a586a30b7216ec2ab83c103620094198873701b61b845248bd110a6047c3aa46a38a9615342508825156e205c41a82850e6e36fc66b45578b762b040d28b7d11750d6e3688a390c0a27946498a33052225b43658a3f0bc22c1c32f85330aae1a8c0b88b81174e2f0c42d81a503662e8c45d8b5d06b60c4415746a38da20a4436586d917be000c39184088aaf14cc36886050d9617846498b070cbe0a442ab8dad1751155e29986d1147218144f28a3312da1b2c51f85e102e2155c5d38bc310b606940d98ba311762ae45ae45ef960e28b451b8cbd1a99174e40985d28b5b02942d645d38ae21dbc0bc45d194ea110a2d6c33103f1077e18481e10e5a077c36a80788acf182458e4549941e14be36881788a5b1c340bc451b8566072443e82b0844f15b42bb8548800302f40008226849309d412486a6894b31d42e585c7033a1a7c5d7449b938a1b444e189cb094213f44ab803d01e6316c1f784130fc2205466189c088ef199c3468c3b0bbd08364a9898f109626320e2c1c504190f3651f89d114560f3451c4409881228e2231c53f1a91102651f89d11456268c204896c879b2ca44b643bb8c7e35b21c2ca0d13de251c4c0896507070bac6934381984e000c3798073187e312431f84bf0d5e2164436895c86a7181c566414781e60c7418b8953028e22da177c9db12b226f40a3897484e70bf469b41a19a3e1b8a0b8c1150aa502860b886dd03421b7446f870b014104be097832e84d70bfc072424b8c7a18d444641a18d5e23da0b8c9ff0c6a27f20a2c6d1147d028601d8e52802f0e0c1c2800e802b0d4c13582f907022b3c1628015065e09cc0d0824b0ec1005600b81710029005e0508171002d00ce48b82c48007000c30280f90afe05141dd89b914fe1b7c42e88170f5626b401989af0f060bbc38786c5094a2692019c033077626e42bf814501f229fc36f88590f662f8c4c580031cfe24dc30289a90a1e1c8c7058adf134a25c42e880c885df00cc4d48be31316000c73f89370a3e051416782ff061225c42e88a9f016e2a520a2c00317c6262c07c8033135215fc038893705de))))) (q (q (q (q (ReplayFast.packedGroup 6 0x594192870314621c3c38189cf1cfe320429d88a718d60bfc63d896b130e0dc45148a8b06b514ee50f8e7f129a139c66689f51cf616446a588131036261c3ba8747096e02940fc833118e225ac29bc48b0b5d0c96139849b02ca009c25c8c9f147e09ec38d8e7f0a6e27dc30c83248a6f09cc38d89d1004e09ec4b68e7f0972010451988a705fe22ec1b88c9315161b34001449b8da21b2c51f42ab8e06284a0b2c629182903c6284808c819b35a4749405993aa28144f3882113f9009e0a280db097203c401387030da201644ff89f913aa27ec4c98a0503c6270431884a102ca25e40668043127e17d44088815154e2e8c01c8a6313fa084c4ae416593f6275425089c103c628144ff84d106920b4442e8adb02ca205c0d283eb13ce167469e8821193a3132066c1e3140a27ec4ea89ff062e116c1f580cd13ce34f441083bd173a27f202cc0f1004e1c0c60a8059004e391202cc0271d2612e40a280f10da2009c06d87031c3a126c27180590a7235a440886b3154e30445ff4059941a0aac3188e7b019a27a469e8821077a282c2e58b9d034a016224dc0f1004e1c0c60a80f1004e1b441aa84b9028a03c401387031d26126c29b8539172237a229bc0271c85126e368885d102e0d5472184e319850d563598994855728343188a0913ae12845e9814d12be25ec5318bf309a105964ff89d513f628140f189c1094218c45c8885b10ba2e8c40b8a630bea25745e9893e804f03c4381866701b60514013835307d603c436884b91cf6033450f8a19138a27644f589610c622e4469e82890be6216442d83bd149e1e745d18a630b96176420581a515e9033673d80cd139227044de89cf044e3952066ce7b07d6059406689ef141a28c44ff88211ad20aac51140cd9cf60d544ad895d12be25ac0668d1a86ab128414485f302e228145098ccd1ad2204440a87811746149c30f8a6282e318c41aa416593ba230448289d313aa25644eb89e30cda19ac69e856d0c62346c41d885910a6217421f843b17821dd43bd8817096e14a4563818719ce026434580978eae3a8c435402781e21b440a284b901b6199c2a083530e06009c4ec89dd137a230443d8905127627544ac89d713c619b4273818905120bc42b686310a721684408881b154e1e043a386e50a52149c67b834d069605945334027828a199c06d80f10e0615041a984b9004e287c50c89fb138a250c4b086310cda19ac2758171093a025c1d1885b023f1b4c6b68002812f25842f986310da228244a188d1111224542598a171652047c2a1809707760d6e369800282e315044a1853712c1009e0a2866701b603c4381854106a61b4425c84a1004e14ec4a38931127e25044a684e3198618c40b88814804f051449c84b9028a255c2f989c90cd619b407886d10cce126c0138b0706b514ee27e84b90942199c1a986d1031214ec4b2895d12be15b42d18811154e1b444af8c010e0625aa29dc4b909fa128406d86670a6f00f4178829889eb0bc401e85f3031213f425087790fc6205c0828c890bea02945af42998be6175c27a85d881e3051425c827301b627444f28c9f140e128427185370a7625b45f68541129e062439686cb142a30b407885a3053228aa27ac3ef03a613d22a0c30b08b514ee139866706a638ba29bc27313ca327c50384b90942199c4fb85370a821b2c50a8b890a7628aa2a0c1450e5914de64f8273028a28cc25c8b8f13ca25b42f98a07142a30b430c8d69102220543c08ba30a4e187c5ae4145897209cc06d8667072a05141f585370e1e28cc4748c9f13ee25b4503866d0cd615044f284a10be61c6c62d85cf147e2c041f78b910fba204442c8413103e16943ba803d0af235ac47f454184e60514387871b17bd14de0a282730e3614dc33384710105051613981450e1e279438d8273147e106c25c8a070cce06fc148853b88e22fb20a2c145060a020a142c5cb033a31d20a2c0db0cce1fa40a28c5b07de12e4139871b154a1c3c51f84d9146623a4450892d13ca327c4a7896d140e19b433584a10be600f420987dd0fc22ee45538815106e0a141818cd70af21d5c1a08bd0828b09cc0a2870f129d051629d8273028a1c3c4b6453b84e61c3c4f24145961212e413980db0cce00f40a2853b0e1e28cc64f8989094213f438d8311147e175c1f78413158a1f720a2c273028a14ee3878a2a828b1c6c3878c9f03662c2425c8273028a14ec29c8bc28a771c3c51f4145888e14ec0a28a128a7706cc3878a3311d22284503866d0cd634243518bc28a6f1c3c5ef451d8c623a6227ac41315021d0a268cb2d095e306a25cc273147212e438186d10e1a08f438784f4897309cc51c86d1141e1c3450d80db145a1c0c51b8539196e1c3c4e58189170e2b7c26c8a010ada16844088aa70f02149c30f8ed10da626d21d8cab7151e2dfc2de40db81b609ce37981790d5e19a44ff41719746298a06dc1710e06036a0b5c0dd02d505c606d8719146628e42fc8c930c5e18144f2860712da011406d86cb142a327c54b89f702e2253c50380f18ada03c20b8c71b13a2045c5a2898881e328e44b685b70721036e07886d102e2036c5ac417182e219a429780f082e303c4368827281e317e4583860502e203c4518870f145a28344ee8723193e306c36f885d102e35a44ff439b8a721b7c2b8851d10b9) (ReplayFast.packedGroup 6 0x2f4208ac8870e5a0c640208370800b08c44a78a331472051c0368a3f0c6228844fb892d1142036c515865f00722e9c50a85330a9a152c148896d0bce073c4f28509098e0ef408a85b9103a2adc532883514d229b46718d5b0d262fbc3a9804d093227443d487eb08820014112832315ca0c4436241cf8bce18c40e784d5106e20d45e08d0913120c445624231946628e40a3806d147e18c451089f701b608c44b6827113ca17cc26a8837178209ec5158ba71a1214cc3cc898884f7036c51c814700da28fc5198631046225b413889e50be609ec18d831713a2366c4c4427b828e27dc2868aa484e3051c03689f704e2183c3f4872c84e3051c4fb850d146628e40368a3f144228ac32f8039174e28542998799098e307408a87d28463051c5e989f680db27dc38d8a21147201b430289e5094217e45158607008a25b42f086cb142a24b445088e91466036c4e887bf168a20d441e89891056205c366811714da2ef4001894f043a088421e8303140d01b651980db0e3601b413d8bd30086281c35989a3061202361a98b1d04e2392a036ca21147225b45f68541129e27440e789e50a12023456f8a2b00da26220e7c9d10be61efc0dec4f51079056e27a87ce828f28cc0a3815b037a058e2598a210c3228cc51c80db046228ac0e789e5144213bc25084b30c32285449688a111d2281c616871b1ad227444098811102a1dd44018781174612d425b85270a520ef41e3843d027a03fc31684d50d321014447816309ad0b6e1de80fe839f036c51c8a330966288430c82311456073c38d82db06ab01c45f642db944218646168be08463288448389e504f625b40e7898900da0e420e7c27b0e3638d45c241bd944228e468d8a3e82b7051c5108a331472346c24d4147812228cc51c86310dba1b7c29f8a150db21c8c69f40db84e6009c3868beb004e1c8c013870d04e6268c0a386dd146612e406d866713a206f44c48dc915be253c26c85050a1e16a44fb89e506a625b42f9815b0746216c5c88d3f0a7e12120dec70d13a2268c36e84af0692216442d81bd07fe20c41e68df301e23ad44a741bd8e1a274450389e5037a14142a08b4f129e0f34537896c837b1c344f28a9d0d5611c46e4896d0746253a0a3c273004e1c34048c719147d009e1398091140e376c0488273140e1b444fc89fb13fe009c25c80db0dba18c429c870f1382051c4c98e7f012e178c49f895d05fe2b7c45384d90e962cbc42f80a50e8e07e41988c70828f02444e081bd12ba0b6425c828904e6281c0a389fe837b024413984b9004e0a2c4e089fb140e1b444fc853913fe18c436e88c91102243449f818905b6073c72089e70e961f7c69e885910ba217c59783bd1782205c3a380b5173a169413b89fd0d1a1a2c2b981bc839f0b6c4fd81890da227e429c8979069206841b6835a8123073c33380db004e059436e809117da20c40f08b3f0bba0fe400b41cf839e02440b280270972036c368870f012e08c418e86b3131a265449a8539070908c606d80270122073c0b284b90462036c0138091012e1c3c70e42318da2229c24b809705160e2a0e7c091004e036c64f8e43012f122c710409182ca02440e78097193e074638789c4839f12e4139841b0c62103204bc0db04e612e40138165012208c41aa84270dba199c336866b03a20fb4474892d13a230a40e789f711162164429885d1a7a2f043ba88030ef6205c1de84b7014a025c36c83250af21d443c583ab092a16940a0818b01e629ac0d18adf0b12107462d43ab860a10b471283f7002e2edc16282c70756003a192c3050b3a12542168e2507de005c62b84d6812f34f449688e90cd619b41ff8325185a13a456384590a52168421f868b013204f40af809687db1b74368870f064a101c3a58e7f044e26fc42c885d12721f7c1f687751006205c1de84b7158e168424a80f51d0e10b20e8c6dd114e1424078830505fe07444e389730da234241928a5d10b62ffa1aac09104e61acc1aa44279466103638789c886ab268c387898c864b285438789c2846325b438789568123059401384b904e602444b2896d12c218c4368895f0ada14e435989531cfe24c427381890b42204455380390e9603c44b1409182ca12e4013828904620c941aa8e35012225f450c89971522051e318849106b5024601383551c6a08c40b286dd0972036c20681470c5a18c45838c11163e02444f7414784620d5420680271c6a059425c814702ca0c94368874b10b21dd424b86dd004e036c333829715e60a141de8bd90da63a6a0a3c5e7028e3372206c16509721b7401388a701e22c1c14b85e7028f1acc0a3435584620c943688165084e0d5420644278462390a1aac53906a9103625c81651c861acc49a838589ce0e121c5c7df0d660e164cd837d126a32c45c8432582ca0e547014231872a059436e858502ca0e5436e872d02ca12e41ca86dd004e036c3338e7f00820c941c5838d071e003c5cb83f9081a038c58382bd114e08c408786ff10b63a842494325804e199c06d8e7f02ca12e41ca86dd0da6175c2ec875d10f2000c1fb81e5006a0ce4559832501e21d7c42c885f17821ecc3a38e7918e224aa192c16500060ce406d86670bb212e41ca86dd092e1f7c21384ad070a216442f8d3d0f661d1c1de8e1318e20a144954165804e12e413980db0936)) (q (ReplayFast.packedGroup 6 0xf941428d9b0cce2eba0d8c1570186024451580bf0bf217240ce884082cf1a24002809102ae28ac2fc8cba82af030c0488a2b018e070467c40c3812228ac06185f902cd031e39189d10d1200140488a2b0e3228fc05f89e512da18b444186d50bf220240838a15129e27dc27b853f0746322a061c96d0e4627441448689000a02445158719147e02fc4f285f313120d24061862d1106194c2fc835f14e231d45fb83b511e5030e3448005012228ac38c896d0e462744144898905ca031c0ab86d7147e1c8c4e88989069206c42e48bab0d7e28540618b2d19362d2a061c5330a7e27dc1ee80c3099106c60d285c318fe37241bc4157812203fc51540c7812228ac38c8a3f0e4627444c4834912da0b9405f89e5129e055c2e681a5018e0d643cd4157929e1a2400286d7077a1c6451f872313a226241a4896d05ca055c4fb87fb140d055e3448005012228ac2fc880a8123024405f868913ca00140ab89f7140e2b8c0c9c53f0daa28520abc1b1000602fc34489e512da17cc31f86dd0b66001428281cf077a33d439189d1079a102419c858b13120bfc1d28667034a03a40c982af01a22e4c1b4824d02ae18aa0e7c5530a0a06c400180bf0d1227944b685f30c7e1b742d980050e4627441e684091ada162c4c482ff10b2216c333879d174603a461b8a63129e131c0d282f1007a2d0c2ae82af02ae11dc08d824d0c5506c63448162817f02fc0d8871f0e321c8c1e641b18a1e18140d840bf8a1e181405f81b19312059e56f8bec817f1c8c4e8871f000a181438c8a3f02ce01c405f894f06c21d942e483bd13ee069406487b7153634cc50341678a1e181438c8a3f0e4627441a48aa5059e25b438f8a390512268c0b3800306f212445c18c7e82cf1c7c0b1c6d70009051e50989c312be18fc6cd40f780e21392036c06d0a66334a036c34905a20e72002c0050d96058a002c06d1312001442d8ba310b228cc51c80db147e18c407b8a07036227dc0b386ab0bf2051c39189d106923ab45528513129e0b9c5a9414792da1c8c0a3416781ee1c8c4f281b1140e01b44c48a3f000a21644e883491d6a253c0b383cd0d6637ca0b3c1b1000a2164036898913a228fc1a48eb502cd06c607b806d1312001442c87b30a0a06c44f281cf03df382c5f641cf947e1c8c4e8834912da0f3430282e5089906c607b8723147228cc00280f70a0a28fc318885b1746036c0a38bb512d9051e51c85f3039d04c63918de281ef28cc51c8a3f0c6201b44c4800510ba205c42d882d174621643ba80db144204c44f284a10d32051c4fb8c29103e27dc510892d11d2281c43f8c2d158e1b642ba800304b6097407b41478262036c002885b174628cc51c8a3f0c62279411285f312da2884250869904fa17845e980430e662fb2098c13112da108c098896d144201b44c4800510b21dd44fb8c29028e0a4450a82bf02cf0a2c4a741479b863782098c06d131228cc51c800510b21dd45e08d0914560454614872d1afe378208ac1151afe1cb2036c00510ba205c429877b10b620b45d18859177e2f0449688a111d228cc51c80db026225b40a38a2b0c5e29b45de85e700da28fc0e78d4d182e0c440d281a9036211445fc800304421c8c51082251ab61a4c4f281f103de12640b384b31ae22f6c1e74167944228fc49688a111d227dc614834315de136428a8167129d01b638c88a10d9a000c06d8a33000a216c4168a39028e28ac536821d0d9628545de843f11d210ec496822304c2214c3bd8a2100da14d46168528828f04c44b6800510b62e8c5198a3901b6051c4f285f3045208c43e08a208463036c519800510b62e8c098896d028e279438c8229947217cc1144225844a28e2114ca3f0c62073c391822589aa28820e7ca3904be27420a3cdc5028e12cc284839300da04520a3c9f7026237144a7860f000a217440b885910061dd40e78a0709c2051c38d8723147e0e9c5108c2d10fe377c1de8324828f2fb456f850f028e1cb20e7ca071d66126c36581310c1e001442c877510ee21fc39683bd01fe33cc3318469039b0eac5f641318262073c0e686cb000a2164114849b0eea0894254887e839b04c40e78229028e0732114c6110a0a143c28988d2839b28cc51c8a3f0c622854098800510a624b445088e901b60e9c3968b17000630b462541318522036c519800510b620b451c8a2b14da214c3bd8859178204c451f81638e32051e0b1806c82632ad451c862f0dba04c44f28a77195e27da098cab5140e285449688a111d239042878c29185a1cb45938ddf0046000a002c229028e27dc00285050e462ad41188a3f13a228e40e68a33145618bc11480db12da38b42f3883502622b12114c231147e28cc51c8229000908c638c8004839b001438c8005146628e451f81cd045326242578dae839b28cc51c8a3f0c62051c4fb80050a0a036c083839313ca1c8c4e881cf12da17cc12f85f9154a202441b883f05262b7c167894f0f3a1d1c0e689a3007a18042e5874300060f741f181d30cc62d8c1148074839f0c546074005828e27dc510806d0462253c0028115039e08944f28a3912da17cc250803d09fa036c5198a3f0c62135441b8bb908260fbc20a83bd13ee17e472e85cb01fe33cc61e81c11c2e1b0a112c6110c361cb20e7c14700da28cc51c8a3f0c6228844c484bf17fe) (ReplayFast.packedGroup 6 0xc21783730d5e2fb40388c908033183c00c86eb0b910066307865d0aca01746e2804100321c6424340198c1e19740e0856506c603140fa400580da001436480ab01ba183c036800501ee17240d28019016a25b451f8c2901f22624081894f05d6015c36b80028207001405a8a3f0c1e17240d2807117ae35fc67240f981ba38d400c80dd015601b400280b513ee28844a784f30c1e03dc2e383d707be17240e480610382031451f8c29077a12d43ba88590dc60cc462a872c81ef006406e80ab00da001405a89f7144218b432786d5148228fc614894f0e9613cc42c885d140e30b43ba8803102e21fc6ef83bd064a1cb205ac60f022a193c56b406d815601b4077898880db3afc38b8a3f0156037400c834900da30a459688591d6a03dc4a7406d8e2e28fc05a806d134502d6443850918f61002055c96d145602ac4c48019016a274407c8717147e040c614889e820702ac4c480b513a203e438b8a3f069225b417280dd145606cc284810311ee307442c8bc10f6616fc15483bd014a132a081c0f9003202d438b8a3f015626244b689d105ca28ac0d986d7000606ec02b40f9800a1b2405a80190e5902d606e860512da28ac0558989003202d4390871b0fd228e451f8c290bce18fc0b640b58e42253c38d8a3912da02ac4c482eb145628fc4618163000502ae51580dd003228844b6892d114223a43028e35129e281c07c84e70e360c443908a3f114e28e431f89f71852179c36f885910b61dd45d184b710fe029405a80ab0b12065409b8d410bb2199c67140f9803238bc135823081bf1b2439640dd8032089406e898901be03e418880e5000a279451c8a2b140e1c6c0f88a3e81f30c4407785f9154a0014083851881bf03744c48225129e00644f2896d13a2037c07c80ef0bf228e40028103020f041c13140f98032037c51f80dd131208944a7896d14562c3c07c80fb147218fc1bc40f9944227dc61481331675037e38b822881bb25b44f28225129e00f400c8a21140e138c17580dd13ee02dc1ac89d10312330430c86cb185103764b68225129e0bac4f28019140e06fc0028a330e2e28fc06f8a2b161e02840d98ac1104e1ee445180dc81bf06fc0028717044a253c4f28019140e03e406f862d0cc204e406ec721147e25b4175803d1442138c49688a111d227440c4834914a2216442e885f177e205c3a380bf11f61ab443480dd04ba0a0c3ab8b4d09a631da07cc1bf000a1c5c51f8a3312da08944a782eb13ca00f400c8a21140e138c49688a111d21e6c3d08aaf154e1de440b87cd0e4227440c4834914a202fc60488fb0d5a21a431d863d01ba09743a640df837e00143058717147e28cc4b68225129e0bac14d89e5007a00645108a07125a228447480df10be1f9407f8841190e0ef41ee81d3033a06941f981cb03ee08cc1278bd50e4204b460489d102ba294413f820081bf06fc0028717147e25b4112894f13ca00645108a07125a23a43b187b90e8e1c844e880f905d60624356834910d2097414d803d09c603fc1af83bd03e60fcc53d80de81f31f743dc81bf000a182c38b8a3f12da08944a782eb0536006407f8841190e0f740ce81a5033e072c53d824f01f22f5409684790db22f441c48c2d074e04620dfc96d044a253c175829b13ca00f400c8a21140e138c0df81cf147e1c5c38d864f1472274412481890fca1d8c3d18747020a2bb414f8c70839f06fc4b68225129e0bac14d89e5007a073c31682490fba1f943d887a303fa28e42f9835f8bf221042e481d31add0926112894f003228844f28a0709c625b41248a390be6128416d8c888493182c12441cf8dba06fc14d89e50032281c0e7860b0c9609263da8df1033e0f8c33a845f1905073e0e78a3883fb06fc4b68225129e0bac3da81a514f61b5c07c41bf92da08944a782eb13ca00f4503801914562c3c0d9835f037e09243d081fd03a617fc68e424993ca281c4b68019044a253c5158b0f03660d7c0df838b007a288427187e3082612541c8862d140e1acc4d185ff0cea1c8464186a70eba092411a805f08bd0e464f2896d161e08944a78a07003228ac0d9835f037e25b40d98225129e0bac4f2803d0bfe34740e981fd0f362adc52a438b87de20a20dfca3f05d628e431f88c3037e0e1636c800286f32794510896d13a206f45ae435f94421c5c38d8a3913a209ee57684f50f41037e1a480bf181a037406f87c4844b2fb400c822504f60d6639089f7140e27945108a39000a1c6c51f8c29167617e45808811103e0c0e36a8c2c84f7006411289d10462006438b8a3f185217fc1358989069209ec42c86e284f726244f280190eea1aac43f8271877a09361428840844b0c2c6d18019044a08c639682298d920012112c541140e279400c87210e3628e40028a3f0bf228ac0f8c63f039f1b540df41b1819e146a0c9c65111060d740628c5482cf000c0abc33f1695040e14485f3144213f451f8c290e8a18fc51585f90599031e6c785ad1b19030e05281f8817f0624178810280330064048c71f1471006605f89e512da1a24002809114561c6451f872313a2006426c85050a261af44fb894f07461fe406180c70b8e0ef40c984b48187281c4c488411a660ef414240198e4627443448005012228ac38c8a3f017e27944b685f3018600640ab898902ce06c431686510bf2))) (q (q (ReplayFast.packedGroup 6 0x1f345d181ce81fb00ec49281cd11da03f426c810506221c8c362813f0c0a2412082c19501f62484082883f0e8e24041788dd306622df40b140fd807624940ca80fd039f041407d8920820b0124033804b00ca011c03188910d12036c0e740fd839a23b40528085010e20dc5df810501fa0b3c16f82f101b20abc47c890107422a8a0e7c08901161a64556862d0c5e17842e48918839b065401d89250092019c0258065008e018c448808901160c5c66e80cf01ca2414484892101b617cc34d8837178229dc48c85f9164506fe47e86d9122106ee16782f10d8a144c47641958d9e04dc49641938366022404281f705ca0bb448087211249046e325811b19a105a631385d8823719d436a862b08c2046c641413f922a138c48641318d620012093c03b1249044631682da821b04cc3964005800a281c4218dde820f04340888511008902460008bb300762a9c04886dd00020a6c19186cf04c903de4f6853f1415037647088991495024638880698da20004553833f0dc600ec615400180021c3407b805f154e12fc38580690c7e285c5658a0a800303dc02f8001154e0cfc36e8a2b097e037431f8090817b03dc0008aa7067e02f450a8d8f13ed02f607b8aa70dba1c3405e40f780be0004083405f81ee1b44000805f1806281c00286110f620cfc36e81270a0a14242868043129e377c3688005047e077a093c9f71852144c0984115891a05a207bc05f00022a9c19f86dd01ee285406e8d8f0a0a27da07bcaa7067e1c3407b86e3180a1b3c60d40f78e1a2a9c385806994362b2c507405f8f622a9c2fc86c5059e12fc5c18a7a80030004391805f085d0006000805f0e4210ba000caa7067e00046768a1b150e1522000caa70dba0cfc371805f000227144e580f7080d0006553833f00d2049c543800114161b5437040018dba1bcc03485f9022a1fa40218c2700d20cfc3d88aa70dba1bcc25f862d0bf217240d282a1054e007408a86e30a9a2a1c22e84b302da1dfc6028cfd06821cec3c2876b00020bac16a813f183630440ef8964827f17e407f83dd173e1bcc5f681e10daa257a093caa7097e18b43d8833f142e17e42e487e9034a250c15082eb05aa2584421899680d32a9c19f8069024e04fc6228d8b0e42286c60286d5143104fe391812780d2017c55386dd05360c8c5418aa7067e1c7c4e580f7980a1b544e4406980be2a9c03489c30e461b7405ece7b16f101a602f8aa7067e01a44df86dd0dc61c8c73d4069954e0cfc6c7405f8efe2a9c5288373165a18b42b4821500d202f42d980a1072a1b742ff86751a3a320c31586d50772117c244805f045a09b411a871f040e39ec45383fc817b01a43448aa7165a1dfc1b98ae9027e294422e862d047205b43d880bd150a29ec3a981a5105e192430e8c87014102f60348aa714a218b4596839505360b3c17280bd01ee256c56489630a1a2eea07bcaa7165a29443168069017a0b9c16882cf0c2e049c07b845b132103de145845b01ee27b2093c935127a251422586af195502f617382d1154e1b742598d8b017a049c38f8942824f1c7c50b8c1900e203de6b2847101fe0ed462e40bd85ca1c7c4b04069954e2cb43bf837315d204fc528845d0ad208e4379816d0f620cfc07b801d01321d4c5a687910f521df405e812714a601a415082e505ce1abc4ae8d0b17da310449f8513089501a60cc8069036d049e4f88b2b196d01a6596813f06e6309c2578c5f1a2e1f24034866f1512049c2918b24817b2a9c5288b2d08ba1dfc1b98ae9027e08e40b6833f0f6215a407b801d0e9e1da43a98791013218b437984b3017a0b9c53d81a50332064c6188cf9187d064e0db863f02f103de15182a705ca0b9c00f8199196e1d4c52980f682db2a9c01d8925026e24b4223870d159624520b1c8f90d66243209bc6af121904666e48bec821f1b4446641078da2001436a8290820712642b7859c81f3171c679866281ef1e440db40dd874e1b8c51f409d976e2f3c163405180a2181406e40518e46181418886c50a2a014400c809d0d022fb406ac0170961027618886c50bae106420e81cc80a3001400c871b062238ac02080f700a215ac358837d034612c45b6809d002e0e8406a8a7d07f20abc6ca810f07b214c2028c00504e603e44328051154e2c1c71486de81f3001437b8bed06d612c207bc005003238ac3ef8b071cf6014462386df10b21dd425b80a517da068c2c4401981ee041c00c80f917da183c1888b230392040c1b083ab08d2198a083c01901f20d5400281070db2000c0398c270d5e311c4bc895d127e27fc19f82eb016e1e7a083cc47003203e41aa80f70e461f7c00280510d5e309c4ff863109fd03e607c801900e503e636a80f701f2183c1888dcd154a041c23c83f70832064c1b041078c1e0c4459181c90e462a940818361075610746eb868118b5040e30783111b9a0f7c1eb835d00c203140fc40f981ee001471587230fbe1b5c00186af188e25e44ae893f070627e207bc35501ee006400280f915921abc6138a47188e28144bc89ff0d2224fa07cc6d501ee006400286d7000601cc613842f06e61abc623897913f2257429f813481ef183c00c80dd97da01b640c8ade8033001400c806d0e321c6c1aa871d1d96311c29a8c42816b19344bc40ab8d5e373c217406d8032001438d87190db2) (ReplayFast.packedGroup 6 0xae07b88c5072a1dc401788c10c0a2324015802d11a2136c02a88b11c6a0bfc45480bf115a025c08686cd0385015607b88c50ee200bc460802d00aa39fc45440f78ee200bc4608605119200ac0168c6b0a1215044568adf115222c407b88d109ce02fa07bc02f1182229c16788ad0f5e214c302871f0e3223744728b2906922cb446a85331d6d00be4648127021e00bc1ff88c9005600b401886d10e1a2334468808b09c6135c40288070fc21d8c62885e50be6235445680f704ce1c3c45888a9117a0b9c201410f91ba00dc38588e8806f1abc464402f919204fc462802f11aa0f2c46484dd005a00c401b88dd0e2e239413487f30ffe039626b86af0116043a01bc0310942053c493402f9192231426e802f117a1c8439188dd11a21284089402f919200bc46e870b024d00be01b88a90bf200bc468870d023100be07288b11192231426e802f115a049c46480371152050c0b1c6b31169053e3f088150d5e2b1c087c10f11d100be1ff802f00560a24172814e81cb00dc45488c9118a13741ff802f005603bc40488dd11a2128408988bd00de03944568289029f17cc0ff8a8118a1044e2fc88c511921c6c38788e511d2151c089410190221672072c0371152202446880ef11ba17e446488c509ba0ffc017802b00de22b414482d90be622d462880870fca06943d181fa80df17e472f403787fe03cc0218037059e01bc2fc8aa50a321c7c39188bd05e20b9c4568213116101be01b82cf07fe03cc02188d500de22c417382eb05aa22f445688b50c0e0784147406f918a0f2c01b82cf11921374015803101ca053a01bc8c9118a13741ff802b005a00c401b88bd020223541e5806f016e22c41888721029f23742f2841107621f72080c0f3118a17e408088b106221c8c28c8aa4806f0ffc07980431192231426e802b005a0e5401b88d50bf2040445880ef0426237445683a30eee02fc09fc13711a10406015802d016e04040378773077a1ec42e581a5054900de07988c9118a13741ff802b005a0f2c03780b7116200dc4568607151a146409bc70d024f1abc4744037918a0f2c46484dd07fe00bc01580310bda10443ee87e5151e1e8c6c38743006e237207bc02b006203bc46e85f3094222b4254840e81ab00ec470408b8b0215b4002870d11a102264f3853513f50216475897c80cf18fc1cd406380c62682032c065029e294c07b4065925e1b7a031c8971331012e49f80498d6624d2023c1370076249449680470e0624a2023c127120224b401d89250e1a2454223853900921c2c02340498076249404288f1059e0c5447a8c8d01a9011e223803b124a24b438689150a722484023803b124a0214478890d0d660d4c47c4047807624943868915010a23c4044806700ca018c025804701160124333867f112218c434c883d102e2f7426c8d84824f24b401d870f124904160f0870881fb184c5b940d58692374a043c2ff1645021609381950092012c031806500ce011c043888d01fa0694448808501aa179c49087171252092c38b89290e4203ec480813f11e903560248067009601940238063112202240458c970f361e7455b88371a9a24a438b892101b618bc34b40858092019c0258065008e018c0ca8891010e223407e81a50112022c04285e10bfe248406d862f1b6a1a5a042c2cf0092012c031806500ce011c043888d01fa06940ca88910d8a05b426c8915010a1e6c3d08ab7102e313c06a8d4d12521b2c38189110ae224b206ac2cf03d6179c2f68921120a03943908deb1591021616780490096018c0328067008e021c44680850bce07b4490819301ca23d2042c0fd034a022404281fb03a60b3c36284d90092012c031806500ce011c043888d01fa06940ca889103d6021404585db0bb2123c1f78667020a104c48288a719ba23b417582df05e223d447c80d512010416044808b0fba2ee455b88371a9a1a6c49487171241021e07e81a5032a0224042808b010e241401d89250bf2041449080db0be6058c64b81fb059e074c36285db09b20fbc6a88aac82db06ec6894105807624940b680fd034a04120b6c0ef11ea0b943908900820b03bc47a871712521c84480834918fa374a043c0fd010e05b40938c5b020a24320b6c5fb034a07ac0448085011605b44928c5b0bb609e40e980f10b56242400c870f00e21bcc386890d120223b4223891505e22b1c53081f682db24842fd85f1011202142ed85d703a6199c0fd81639b8e2ab2043c19503d6058c0b68127121224844868089010e022c00c80db0de61c3422389150a6a15b426d859f102620543ba8ba3096a0ef4578836082db05b4078892482db33c4316816312420fe407e81a50112022c2f8816d0f3a20dc34e416d8112021464b81fb059e0b8417981d311f2240400b82c482c724341fb85fb01fa07ac01d892501de03c408285d9050a06742e286bb1ce6072a082c67702c503f609380fd125224343578703125903f60ca80fd11ea0124033804b00ca011c0318891020a04fc48081cd122a1c840ca804900ce012c032804700c62244044808b1242036c34c8835154e05b460081be839b0124033804b00ca011c03181951122041409f8d1282c71abc496413f86920b946cb8dd2820b019c03280630096011c3168cf9049503f60ca803b124a03f415982b5059e0c4419889011ba6)) (q (ReplayFast.packedGroup 6 0x154058825305120004616870b01b62e4442d885f17461d1c34c8d5b005a083c2cd81fd027602146e2893f02ce31c209dc28905ca165a016c0b104a617cc02a86311722216c5d1828908ea217c3a388530ef61ecc3ba8001001a30b4385888913f607d42c1802d01e638d473f8ce9010a0df41678349026a24741cf8375068a050409d802b0a5500b6000800d13f6160c058825300aa18c45c8885b174617e4144847510be1d1c616870b0dba010412582f1069a00b40cac3e10a12072a016c9fb111200b43ef84b508aa0ef425185cb0fda1fbc0d280ed01820d2c10b824682cf0ce41ad40b1800230b438580b1027e059c626413f838e04fa0b3c001185a1b3c1088635001a1c2c06d805502160df42d9824f06b504fe3038a8d0426172c214812c8163000461686cf0dba1c2c6638055001a021426888590f66042c1be82d1150a2cdc049885f0e8e216c4168349042218c406d86070d6618845c689fb087a10ec21f8237033215cc05889e706fe24fc0c48c07032a0e7a058c0b1017206fa085c6070e160c2434281e1169e025c725804302160d4c37e82ca80031b445f680010daa0842000c84304a6015436880050db2000c1b986dd0e5a17fc1358085027e000417285410f961abc4fd8cb9127d04fe12980550da21b6400280031a460dcc3578c47110227ec4bc8d0b1b1615f42bd800105ca059c0d0890b10b21f2c5bd81410162166411082230eea04fa129c961041e2572127c33905d214941cc4211943227fc107c5770ada0014368800c82b331cc26a8958828f02945c54137841e093c10840bf801a00ec508400d826e0aac09b86cf04c6283c05f8a0b0c7e04dc38682671412094c4af8a0d01b6051c4bd815913860a2412f8bf7106e20d41988bc1177e2b146a6831705fe06944a08995056a27e4052800c828f098c06d8a0f017e282c09b86dd04ce094c387814684cf02fc12985eb141e098e385813684c318fc6cc425390862ce2126c70f02e1067e38181718d5e001205fc0bf1386056638781379886001205fc6b518860014386870b00d225ec05f89d70c1e37140b88041026e2f141a3413798860014385817100d225ec05f89d71b8a0104307870d0e06067c3608137077a072a09bc885188600143818a130e1a28243858a0f00d225ec05f89d71b8a25040b8895f1cf627a4279819f05fe265425a82f1051206243fe8a8f0e8e2044638834d02b20a042d2834b026d072e67985c7086e072c58d86628397171c21b84330ca233520cfc19f18861b3c002419f817e275c30789f9188600143868a0900d225ec6e2894113d213cc3818e7b02e2257c3858a0f142628345808b910f9621646388775066211f4146417180d225ec05f89d70c1e310c002870b072a2aec0e382610852172a097c087034a09ea05fcc43000a1c34504806912f604bc11a894109fa0ffc021870b141e12841ca85f90426257c01e82f107460a643bb86fd017e036455988d6825f310c002870b141e0e54381806912f60ffc096895f0512284c3868e7b141217cc0b886cf141904b6130806f008501a659c89f9025a27a42fc80690a822502034cc43000a1c2c507870d0bf238f4034895e825b310c002870314260a6c3858a0f0e1a28242a384db165a216442e8775102e32645ec828d12820ef405280710616275c25085a502f61adc35e80710286093208dc60b01e203bc643819f02361b6c0ed80ef190e067c0e58253049e04b41c4812e825b182c5ea812c84c31844109425d83122d82034ca090de61b1c5e88a1300d21f2c54941db9d72172208dc5f70235034e06984cc830b332466d818481ef03dc0ed425184420874015424b928215b44a142278c62089a124c993138228144ae89ff03c6147211fc04d0fb108e63878004846b143418b81b0845b033c2b186f1045908c625087c680ff01fc33e88ae845b0c4c15b422980fe01ec71f42278942180c26a4225927e270457389d4837306e42d1420780060dcc667894883ef07dc4ab420192ba179c50041ff819e0c4c0e382b283fb27542f98a0083ef26f42f989ca83eb27644b085f31435071612881c483e70b04051405b80b639bc127886e83e3071c55a8315173a130c15941ed9d7a2ae20f5c38d06cd073e05086de839b2874501884f0ada1b4450840f78f2e03da0dfc11301150376076808a808f011c06e41bb808e30e2015c0470056299a0bfc02b02fd069e023802b034d04ee015804702750676023802b1d15001e0158006832b00ac023888e8053011c0158028832700ac023826082db011c0158342813700ac023809a82c700ac0238c4a804b00ac0238024829f00ac47f413f8056011c1e1413780563092093c02b0e7104660158734822700ac52d410f8056011c52440f78056011c3ad40ed808e00ac3ab40e58056011c39e40d5808e1cea026c0470099030602387368117011c5a64055938a089c4e040378592215c162403194fa34a41c780ec805f0304158402d93d215b44f5402b81aa00b401888c900561ffc02a88d1005e231426d80e4805f0154468802b0ffe00bc4608605119200b4018803711d21b44466808b09ae139c35988a90a8222d202ac137119100ae01588bd0e1e049c464402b9192058c429802f1182181407b802b0e1a143c38c8adf169e2394458871f0032294446e863f11a9) (ReplayFast.packedGroup 6 0x1340028db1019601a405784b3009a006436e83010e590136026897d019601a425986d1001a125c027870f1b8627144a18a5f06f6247426c8e0b132d013e02789970d9e01b450c404f8da20034026897d00d2032c30784b3009e1c3c52f89c50fbe2bea036c0af143618c44b086d1001a12cc24b804d12fa2224169870f138a2d241a48135005a02e456d837506ee20ec0d7802a809b391406580690c1e02bc25986dd009a0144180806c809b12cc03480cb05fe00b43078adf09b202bc6e289430b66286c1ff88890da21c3c0068497138a059c6c7885910b6214c42f87750ef61d1c25a8e750a4e14a41d98451014a026409e83d1056613e43ea87d9034a25843be804d05120bc43218b7b048e0e7c0b083270249032e0348605015e286c50b863f00d212cc065849701f22c4c28a894301fe25f44308a9881ff02bc50d8a170c7e12cc065849700d203e458985150d66265c26c86dd05fe068c36f88590eea39d405281f91156025c2d783a1021903e64fd8171142e02bc50d80691c8a2b7c04b897d12c22ca40e840cb815e1b743688005096601ec034c9fb049a01a2042c6d102e101a60428069143602be385809f9d960012047c5850019021604286d1001a023c6f640858dba0432034c9c50d121b744be8069142e294c42c8bc1013e1cb2034c97d138a1a2436e80850b0a01a2042cecb14422714047897d072e21645e0809f0f661dd4042853f015e17e425983eb04e212d2057c5f911b2050c26c84b5132e0ef46338092813f1a2425986cf1c21023e29f89d90966023c4e286891d96288429f84b3025a25840fa83eb013e216442d8775174612d41de80ff0c5a1b3c06d825e813f1b4c5b540859d960214510408f942e293c3c640858da212cc233849713b2208450b80850a3227ec359854f132d02163688a090966119c4a1897d06f60742040cba301b6212a03ec719004d01ee36c807900a20e0203cc6d5015d01ce0ba8d0680ab14246a14027804e01ca027c5151b01009e01380791c6a1c3c385828b0d9e0154027407980f2009c03d807d0a122b7c619407d8e1a009c03c870b140a1c3c64089cf146e1b4429d8c3280f71c343688a0500f639ec013870f0e1601e407886b31342025c367804e80f71c3450f894d140a139c3688ccd0e1e32044e7870b146e01e401385a11866204c04b853b0f3a25ac02083711452013c2f488b30cfe2be467540798c0a009a027c0db1c11009e3858a3713c6009c03c8a290bca1c3450f894d09fa343c368800d0e1e273c3678a3101b62c1c3498835107a20ac40b82311779009e03d870d143e28dc1ca89e3009e2f4c013896b008a28a408b8987168a1b3c518404f8e1a287c51b89e313ea01f44b5804f0d9e28a451880db120d01f64f1870d143e27d427786d11cf628dc687800d00fa35a4502407d93c617cc40988150eea2e8c25a858f02222e5203cca37009e25ac4f1870d143e1b444a684fd0e1e273c2fc80271cf60b32013c04f12d6278c51b85f30e1a343c01389870bf2287c502884109c6074c14283bd00f2253401e82eb19121f943d1874300f71c3c4e740798bf228142a08c14804f17e4027896b13c61c3450f870f01de273c51b8027046a25340978c32804f03bc51b870f139e013c4b589e30e1a287c368800d1cf6281448786cf004d013e502870d0da2333402789f5143e39ec38789cf0e1604fc4c3891b129a050c60a404f8e1e18443868a0500f21c2c3678e39146e0594027407987ba28143088b9f03c2305202ac3ff1c3637d2027c70d143e278c25086d106fe010c4a68c8109fa333450281b904fa1ccc60a402f805e25442c58972805f024441a81590ac100b636e856b00020154027807d005a05b461686d90bf239740408085062237343628df70032146404f80ff0b9603e46fd846f0a62295c0178a57149a023c0eb807b0b5601e204fc5f906221b1428c8dcd0db2027c1ec8b1108d60ed41ae8061019611e204fc5191b9a14c459181c9061e01741ed8a57005f027c01783ad0cad02060b680050d620df4421816d000a013c61686d90006024441a802d00aa084403e813b0c62094c00c86af18da02044fd402d80fa0004016823880fb1c84000404f80021c8408f8055000215ac0b68c2d000a00b436c83110bf21b146e681f102aa052c149804f0982130c6ff853110aa2bac03e807b03ae07a403c404f86223154159804f0b8a1332016c055005905b63878000823f000408f870f1859047e3688005023e1ac4421837c823f1b4408f8384805b00b4424411f84a6001404280550422000404888350d5e2fb44fd8305114e1c846368abd02750156000870f060500b63798c2d070a0c8c09d86f3185a0a4412985e701b6084431f80010dba1abc5f6888113f60c141c0857d158a05b441a8c470102229c6364001800200b442c8055185a047c0008c2d0e1604ec31886cf042100b60008c2d0d9e00b2058c42b099d00b60008c2d0e1604ec0588253001a015406d82110c6200b46268bef106a2a9c4158d830dbd04ee0bb8a1a805b08440008c2d0e16036c3d980b104a6003402a8631005a14cc24b85390a4204ec042834905ca366c2f08eb703e904ee36e8001185a1c2c0588235008204ec2f0819503e904ee058825300aa00041088631185a1c2c06d825f0ab220d2016c2110c62)))) (q (q (q (ReplayFast.packedGroup 6 0x1b7429c803907d2216c42e80db1746205c53185f51ad2254c49a8cab063a1b3c3194025931a24d4386899703121b444ca853913321c2c4ce803910ba205c1be88db1325006621d853d0a4d003602f8adc80170094391804d0126002c00c805105fe018c50089c113fa2754032863f0bca0f2c0068d3b0a7e21645e08775192a36ac25d4065809a024c00c80250e1a001425986d900f2000c36a8b09014209cc753404d80a2002c012880900160bfc36e80190966024c09680250b2617e45528b230b4e13642d481a500ca0034026879b00c628044e08b15127e2bb44ae40658bf20bfc36c86d51ace3974298404d80162a3c55380c68017009438f804d004a1c3400286dd00e2002c36c83808017013400c80711612009400589df13b618fc39182ee8017003429f807100da013400c84b30016357c27b89331262090465b400b801a14fc038806d009a006401280650e46002a032c53f12fe20844c1400b89661b740058065104221644a28775167901b602880250a262d3c012871f047a1c8c026806c81271c7c012404d80a217e401287231b92013438680050176024c21782e7041102ee012870d013b31240024093801a14fc012870d000a1abc523893f06923a42026c0250e461c7c36a86d9004a1c340028071184e000c691804d0f9601ee3578a4712f233644ae4071908601462128024809b12cc36e8aa7017a399200cc4b3004a1c34287804d0e3e07bc00c404d804a1c7c36e84b3004a1c342878051009a2ed4034c381000901360128723004a1c342878bb5004a1c3436e84b30e3e143c02886d9001a14fc034806d130601344e5406d804a1c3400286af00b301644bc4069804a1c345ab4063804a1c340b8405993fa257459489c080a32aec028404d965a21643ba87b300962a6406489fd03662572025ccb7126234144a2404988e611ec3a0402580da1c3c036870b0092012c02c84b30fbe00b4012806d0da2003402685470d9e073c42c885310ba2f043ba877b102e12dc25a8e1f0a5209dc42281870176026422c8de9052e0674498404980da1b3c03685f900c61c3c077805909661f7c0168025009a151c02483bd096a2a3c3ba881110b209dc05d8d1b1bd1012636e84b30fbe151c71c86df10ba205c70f8277108a0122031c06d0e1e16cc02c84b30fbe00b4012806d0da2003402682e31c3e0d243858069170d012e02c84b30fbe009403686d1001a018c38780711c3e0b8c1bd804a80e303bc09f406380da1b3c02c84b30fbe00b401286d1001a01342a380a100c60a6c0b9870f01b6073c274885910b6214c42e8775105a1dec40b84bd096e12d470f852904ee061c05d8459076601ec04c8de9052e1d9c3b58a6d0226086c06a406380da1b3c02c84b30fbe00b4012804d0a8e018c70f884d039e216442e87750f66205c25b84b51aa6211449980290125018e387806c80b301b402c870f051600b4026806d00b21c2c11e80250d9e036c71a86d1001a12cc36e86d30006348c12484db0d6601a460886e880b301b4061802500da1b44006804d0a8e1a2436986cf00e21c3c276805910ba04fc40b80cd00c501c603686d300061b3c0268689004a1b4400685470dba1c3c276824910ba205c06640598a8e0162031c02d00da1c3c4e089d512f20d24065405989660fac36e80630d660162035c1eb0139009601286fb00d9009603686d3004a00b418586d1001a01342a384b30e161c3c0358e7f013a0b1c162885910a60fac0f287750ef612d40738527077a0fec17a402580da01342a3870f004a1c2c369806b8d9e13b2012c85d102e12cc036870f0fbe00b4368800d009a151c36e8277004a330c07a4025896601b438780250b6601342a3885d102e1f7c01686d1001a214c3bd85270b3a11cc42c8775096a0ecc228806b0d1201c40344025809a151c016885d102e01b401280f58e1602ea012c04d0a8e217440b84b30fbe00b413b859d092a168403686d1001a21643ba84b710a61dec294813d0a4e12d41d98451077a02644018bc1094200940c480f5137a03e426b4025928a24ec31f8605012e1e9449880250b7503e61f78605012e10b2065c06d0da2003402685470e16363c6f3823c81871c2c11e40698a8e363c5b0885910a621743ba877b102e12f425b84b50a4e14a40818459103e02641d9815f07a2001c3ea877d0fce03b403484430cda087c5c64071866200b403686d1001a01342a380bb103e030c15f8349127201c44de40c3819613cc42284b7018625ca065c0cb09b612dc05281f912ea01c449940cb927e01c44ea40bb996e21144e5406d80da17fc06580bb009a151c0028bed0e421abc259802d148e25e44ae8b2d1236227c42c893f18821dd473f84a507d62e6a065cbed021201b205dcbed04d601b203dc85910a621743ba877b102e12dc2948845030e026405d406d800a01b42fc860500f61abc5b3407b80da2fb436e8005019603e42fc86d7070101b636e872d17da1b742598005019603e418286c509b201b400c8e2b00f61abc50084ff0c7e27f2036cbed0966013401683050d8a136428c806d047903e636e81e10e5a2c6430381e1091e005a065cbed108612cc36e805107d600b4026817900db001436e84b30a8e1abc02c89d5103e204c4088775154e12d408886de80d3026409e8124809f25bc596898c809b) (ReplayFast.packedGroup 6 0x34065800d128627140008003004e002c4f5850d0222258408687cb016225f41728113004a0c2c6d18aa5196e230c50b411392c200040018601166102c671a80b1029904460068943004e002c5e989ea81631504286800d0002045c0678665008a07e45b880b0821b00344a1800b13d614344e2800100062a9c048897d062e045c11a86c5008a285c30a83bb196d040e273825c81470244066407d8002000c00680db005e18c41d4400d81461c7c006870d0d0d003638680050d5e0444386817912ba0004001807d021a1c340028103001a25e2088c1030a0a153c212410d8e1a0426217800482071c34523852d02060004001807d0e1a00141b983390d5e257413089fc82071c34523870d000a369c000807d0e1a001436e82d905e200941c080e9041103e665b8001000602442108b1f0c6203e207fc00b019903e65118235128d030e00580c281eb076c420822903d1000600080250da604c2078c1f7137a27244e5893909fa089a077c9c7137a27144e585e507d103562ce85a10942233a069c1ad01310336381802681871c6c01340a38e1a001403e800b1889017638180ba809f0014011c6b10049000636c86d30002030a00ac95d13aa212c500400181aa1b7405f8005019a005402685f90a8238f436b80231c0609ac000884103ca0a141ee811b0c5a1964330850102563b2c0f980a30a72340402784d900ba0cc4372885d102e1abc13b4023819a01342fc86d71c7a001439086af13f628044ae89ff13aa07f4690401581aa02fc00280cd01a600540778023060a1c8445386d7028a3b2c584800517fe216442d817917822e8c1f485b1076e25d4684895881df02fc00280d5002a210c35789fb138227f44bc8ad312b9005606a86dd04d6005439640d5800a035461f80cd0e461c7c2828b4f000a01342fc8adf0dae036c0bc8da701de1abc0fe40ef9b4e291c0778631196503be6cd8c4881ab1b5c391800510861c7c06a86af1382036c2d980a1140225744ff8bef00b220d417f8ac481ab0014357820081a71b5c05040cd8d9a009c00586d3188d032e381809e818f28044fd89fd13ce02243c989d481871b3401340bd800626da05dc0051479026621f843b037d024e0a082a2811f0d3c0dd40838a0e0bf40d840158dae005200bc2f9002e0ebc0c8816f03ad01e634d86950486115c0604071824e1e2a036c6d1017d01362fd8b350a121d6402680550bf62b5c313847080bb023c197404d8bf62cd4284804d00ba1b4c2c6807907c239ac02a8ad716ea1f0c1f385010cb61c9a02ec5fb07c2015403c85cb07ee020c10284a6809b01542fd8ad707c239ac03c8b750f860f9c02e806d0bf6045459a850b07c201545ce8ad71cd601e45ba87c3197e0294284862d1bfe196c29886db09160132036c0550bf62b5c1f08e6b00f22dd43e183e700da017602e8dfb0a021b2c0388e6680db17ec59a850b07c201545ce8ad71cd601e45ba87c3014a1424316865b1a320914026c04d10c601b416b870680f317ec56b80550cc22cd428483e7114a01e404983f70a0204a43ac409380aa17ec1f085cb15ae2c3425386a1181501e633d8b9680e3122422740558bf62cd428487590bf62b5c038866107c2015403c8677160631d4586868f001e03441fb812880ab17ec56b80710c96198432a83e11cd6015403c8c7501a2131426686db02a2023c1ab82bd071219ec582408f84ea08ba03cc5fb15ae01c40f2869f160901c62fd8ad70dd617ec59a85090b1a01c403c86cf0e4d020e2c683e10bf62b5c2188e670902375a03cc5fb07c2172c0e08e6b15ae2dd46fd84cd1bfe399c03a40718bf62cd428583e11cd6172c56b88e718ea01c45ba8dfb01a501c62fd816915ad01b601d879480c7373403a844880ab17ec01983e11cd617ec2e58ad703c207944738b350a16010422480d100ea0f4c030404f8586245a026c0250076267a012c425009a1a245f68083004a39f2026c4e5133900964cb804d009e238c4c6899d0082254c49a86dd0016264401285f9032a263c01e84fd09420a6433381bd0419009636e804f004901360268173133901360318689132610944cb806d13320154026870f17cd015600589910dba1094027805506320096012872c80db002c4c8860700da211c4c7406d801626440f8896f0d1210944cb84a117da013c49a8425132e264c27386d10d9e1c3c4ca8c11131a14e46a3405f82320f042dc404f809e25bc02f898d0e1e2fa2032c43909d1013e032822b00ca08d44cc80cf009e17842868617133a2aac2658533045a0ef46a489a080bf013c35f80650a1a361402786bf00ca14345528953009e266402f89a1165217fc4ce404f80ca143402786c480cb2644005806380be2682027c31d12a60c6c4c6831712de18a44d0804f0da2018c272872c80c71b444d1871f133a2ca44cc800d0709013e212831d12a60c5c4b7831b131a18a44d0804f133a2ca44cc89950692265c39685390dc6216c5d180f1133a083436780da80bf1c0c5f4404f8e2e268400589910ab6254c4ca872108b61c2c4c682cf062e1c7c4d1896f132e3b1c29c804f10a61dec2aa805f0366266202fc1a50e2e26844c6834910e21ed44cd8c8710de18b409c88bf00a314a42938099087e10ec0d3404d931e1a242c986dd011e12842f2863f0d12164c4c6800b1322)) (q (ReplayFast.packedGroup 6 0x77c4ff8abd1b4d01560258026806300343878031001a1c6c005c0270016311a018c031002a0014006872100020134453871b06320c441c0404b8e360032018c9d5005f00540b84017801a0c1461187210bf204440f680870526079c1f182950892119403182ad187a0fec00b401b8e1e02ea00ac70f001b0034012891f00361ad401780bb00960054381802700162f4c4f34015809600c40008003001a1ad401780bb002a0ccc012836d127e0164606404b801a027a017c00d004500560068025002a03aa00dc01b005e003403e80150062000436880bf170e012c2d9804d0bf221043818285004e0f74691853901ea18b421087cb102231bc6b4897900aa2702025c001000601f400a800d170e0094025897312ae271c16988c30199012e03e8015001a2e1c0128e0500ba25fc4a8804b0199017603e8001000600345c38025066601744498e9c80bb0004001805981461f2a017c01b0da202fc3818027001600bc4df40558002000c006802505a20ccc1b6807d0062024429c858703421eec3e5891d15b62eb465b818111260a1c0cc8197036e0aec3c7876d01c1012e00680250002000c1b680151a460982017c00d004a0004001836d00fa0054018800b0a7227c44bb813512b5006e027800d8062006c02c89e7041e015403e800d1cee0fac025802f0036311c02cc05500fa002c0138059047a03fc421800500fa00540188001000610bc357807b12ba27543e686c90101016600d800b004e1c0c00a800d0002000c055800480ab006c02a80bf0da20014622800b0d96009a02ac51f0036003435a80551cf602bc04440558036003473f87df0a3e1814025807d0062000400186b500aa27c44df89e7186a24f419981890d5e168405d881b012e36da02ace7f00360174013800d0a3e00540188703000a30b408486af0169012e00d801512ee002c0138703002a027200dc01b18d62f4c021830900fa181c046402f8002000c36880bf0e063384013401b80fa0054018800100360014025802f0bf215040b88979127e27544e0895d1402056c103402f8002000c00d800500fa0054017823d0d5e25e44e0895d13fa376466c402f800200540028031005e000a025c01b000a00540188001000639fc02a802f82e225e449f89c112ba244c4fe401b80fa0054018800d0002000c36880bf003639fc02a8ac90e06009c6638d23005a14e4465805910a6217c3bd8747199239b40178e4912e500be000800300fa0054465885f0e8e348c018802f12a231c4499402f801a00540008d2300fa000c465885f0e8e39b442e881710b21ecc564803115b6012c5428ac3036a139c1b7817e8037006c2fc86cf0bc21c0c03e80db0002000c3688015001a009c6638b07005d006e36880bf00fa0054018800d0a821c0c0138cc7005a14e436780db003603c42f184e300e5006e03e80db0da202fc00a8031001a00040018027198e348c016853901e2006c06a85b31022206c07c80910e8e31c44a8407d8e161c5c013800b188e001435880250d0e17fc38b8027002a00c400080030a821abc523897912ba24fc04887cb19fd01ce273893a80bb00340058001000626fc558885d102e00c449e81890fbe00b42d0401b803620e406a401b9612056400d84a10d362d443178e06802b01f435a801500b901be31182510c410056039806f12ba2704018807d0e2e2804006800100061bcc1b98015127e1b2c5d08c2d0f922a240428b24802b1bcc037807300fa1c5c4e08031001a0004001801510662a2436486cb01b630b459240158e2e38d400a80858d92036a037c07d00020c54381800500de070c011406f80e6021403e8ab500621c5c006851900de02c406386cb017d02c638180b10009021603e8703000a2ad426c871700e600c400080531c820214058c6cb185d02164e08031140200040018225101e2a243588b25004a199c1a9407d80e600c400680010006009c005807d13aa279c4e0802d00a603ec19c893f140213f4112881110362a9c3a383bb18e227f40f8895c80fb38d4013800b00e600c400680010006279c4e0893f114e03ec16782ff0e5a00943688587017d01ce018800d0002000c0398085017e067c0138e7b001603ec4df89f106722ac442e885f102e1d1c6b489d31c6a01f426f810b17f902be357805c80fb04cc03e407381f601cc0068bc680e701cc04fc6b3004901f6006872c80e701cc006826b0d9e037a039c0bf000200c410786b50d5e1acc05d802505fe09ac0398aa50d8e136437c86fb004e316c559853909da0fbc06c864680e70004029826b01b60bfc453810b000600c4107800d16121b1c0138b070a7203bc63083390205014e074825480830f742e540318062010417f800d1c89010600689fb02e20004001800d138a25f419980cb016203cc4fd8053143625841788041013e17e4039837113b207d427583a30f9a1b1c01386cf00f9027e4be8a1716520332029c00d015d00c6006809f021a02c400689c501962584178870b114e286c0fa89d9051200f401881d30e861e7441b8703004e1b3c50c80db1ab500c6006810d114e27643858a1b13f6032c4b080b101e6271400080030d6600940888a17006225f461881b300a504462fc8b9f02ea2102086c00d00e703fc4f5403194fa00c403940cb801a032c4fd810b1c85032e006809e8163) (ReplayFast.packedGroup 6 0x10fc1a7800703562b6a038c53919460fd405c84a1103e035c03885a50ae6023c15040f9803a00ec02a80ab00da042405080d3009a03d2038c539094213bc40f80d70b4a12d42b981bb03160efc0d58070808f10fc02340df846606d45a182a7028e1702054c53f086a1b7a02ec01d00b9025e17b80fb0059007600e8125007603e200ec0a9015601b43678097007601a402d80df013a1b4c04a80bd0e22015419f807d01aa14e4373885910a61ecc3bd82a10546332400e40a9823e034a02fc07b0a0e140c013804f0152017a069c03b00fa0154055806d0a7200b401286cf039e216442987b30ef601a403e805500da14e403d80d5002e14a436980bd14f6047409181b501a5040622883b30ba20f3a07ac0f50201022e07a808a804703d4011401781ea005a00ac0f5002904b607a8dfa801303d400440af81ea02ba04fc0f5013d002e07a800a800703d4001405981ea016202ac0f500a9014e07a8052825303d41b2412781ea0da2064c0f50cbd00a607a803b004a015409380630c7e00a4017807d0a8e1b7c42c87750f5a013c01680ab00da0afc01380c900e62ca409480808193027407a803b005201f4017802500aa049c031863f0a8e1b7c42c8775005a02ac03682bf004e1eb402780c90102000469740c98c122912014c029013a00ec01681270192000406681e10162076405540c980520324095c7150155032607a803b004a015409380630c7e00b403980b114a6031c632402981ea00ec0128055024e018c31f802f005a02ac036853f0dbe21643ba87b300520004066871500e603240138129807e0272014c0f50076009402a812700c618fc01780ab00da14fc36f8859178200b46a485bb005222fc38a80b4819314fc05b80c90b6a12ea02ec0f500b9049e01d8127024a03e6055867701f1049e07a803b00aa00bc08f807d0a8e00b4012812500e602d459688590eea2d2c56d8029006212d2092c713015502e61a8855101722d2a08fc7110155046e03680aa817f01f4017803118c5004e29a84b70b2601ec02580d51ad2004c05f411985f6082a009c5450025045e31c8850816301cc17380b1011a009c01f8080822b00ec0344093867a024a089c121184104461b78d0c821b025c167809d05ca0254433403f860e00fa085c0ef0001042636780aa81eb00ec36380f4806f079401b40ad817a01a402d862100f601bc0028337065501d60688cc50bfa2e741f183dd00c201d40ee81c48117015401680bd067e01b454380fe808f01ec0768047015a022a080c055009e018c03e80d50132128429c8421020103fe38a807c81e300ec02dc10b00b603c407f41038d5e03fe38880ba817f149c294843f07a204f411f408585620ad40e3808480b702fc01280ff017618b4081810b0bee321c06f86770b8e2c3402d84830211016e02d86a70406239a085c0ff01760284363805480ff33142fb8c8701be19dc2e381c103d22c3403f8e310d4e042620b84aa820703fc05d829b018a027207fc6f3015503f6111804681f70bac01340f9805a02c40468321010102fe05f80f5817603c6357804a817f16cc0788705017d01fe341807f1619031604b86cf0d8e00ec3168055017e028433b80df161a17dc3ae81e50b8e37e41da807f07fa003c3068061018a04a203fc4830e2601fa078c06900c618bc012407f998a17dc6fc807e814301a4318806280f302846b6403383ca00ca010c17d0041014617e818e803b0074028401f803e01e2010c58302d5001e010800681df182429b40eb85f603f2074c2f903ad038633c868e81bf19dc58240db807601ea01fc03f0c1207842b3813704de2fc2000c0011a29035600081cc808f000402340b3800202ca066c0011cb5032e000830c818f000474740c38002394205fc0011ca502d6000855e8163000416e40af800221ca055c0011765028e00086b8813f0004132409d80021d6204cc00109f5025e0008700812b00041f8408d8002340a044c001118d021e0008516810b000418f4081800225a203ec001143901ee000889880e700044e64069800228ba033c001133d018e0008a3480bb0004393405980021caa02ac0011475014e000872e809f00044f0404b8002280a018c00109e100be00089f2805b00044c240278002252a012c001144d008e00086cf1731006e6b68bff135d005e00086d1017e073451d8c2b0a4d00560008a3b145e29cc513400d80020254517400b8002218a002c001113226dc5178123023a0262001c72900031ad4006801b0046003400580250e36009c00a80bf0006000402980550e4600c41ff8843002e1b3c002802d005e280449f806713f900b601286cf000a00343918eca804b0054000800d00961c3c36d4015801a1c8c36880051d960154297800d0da2002c01883ff000a000c00080530e4600540128843002e30fa012c6d1009d005636a80150da232cc0024015801a1c6c013863f0062179425080030da2001433486b117ea00b40128331034a2aa2005c00d0186003435a8c450035000e006871b002a002c00680030e1e1a1a001c00300ab1c84006402d9b6a1352001c003001a000402a86dd0e1e01a2001c00d0e1e00143918ecb001a17e401883ff0e461fa438d80270e1e00143588025060a2a9426c802d0e42010c0008003005e25e45008091094220d466f81e30daa))) (q (q (ReplayFast.packedGroup 6 0x424055803b003a006c005811b01b6000401780250a7e073c42c8bc114ee013c42f866d0cd618dc6a48d4d078a012c04e86d300ea02f404081170352064c054802389a6160c04d810e8003000c0558001000602ac002800b0036046c00e803b004601cc012802d009e012c04e80f50da6002405e802707760ce401f885b10a6217c1e4882d0f7a1dec010802b066a0874040807f065100ae00280db0016046c00d801d0cd619b408783390182150c08e818300560caa016c0ab003a00ec002800b0036008c039866b004a0ffc04e86d300ea02f404083bb067200fc144885910b6217c5e08ba30e8e00b45ca802708a631c4178834d1135008e00e80050cda008c42c885d1782205c01a80ab00760074005811b000a036c0128d4d034a02743698b410e2a01ac05e808100fa03540448027030a045c29c817e806b000c055800180020334019c0750139008e01d80050016046c0558025007203fa00ec1090229006e08480f0802f1c5407a40118bae107c1fc83f7006a01ba004c6d30022157400440078076002c0028025005e031c23140058186000e08f800b007604940398005000600bc03e80230a8e016c36f885910ba1dd44018817009201b433b8b0d07de012c06a8031010602fc26b85a1014a036404e817b000e021c3524005813a002c01d8003005e046c29f8005002e013c063804b09ba1fda00bc005024a046c005803b009601cc001802f0a7e1b7c42e88170206001e04180ab003e0072002c0050155000e08f803b024a01cc00b85f7000e0124036867700362c3404e803b00160fbc03e8539009a000c022804b01aa026421088011022135c01985a101b2007c6b14049824a016200bc03b001602ac03680170e2601cc36786d3017a01e442e88170e2200ce01d800b00fa14e4041401781561b4c08f800b007602ac367805b00d201b4092801710b22f04042809d005b00ec005802d004a01ac00f8049034a00cc2f08d4c810b02ac082809c810700ec06a807d004e0224411402b81b600ec041843f005604740a4832d014e03f2041c52b064e189201fcdc10015001e01f800680ff0dac02940038232000a03dc10b0005001600280c480ef020c001407581de000a038c0eb000501be074800280d71994001405180a2000a031ce63000501860a9800280130024001405f9a0e000a02eca590005015e5d8800280ab111400140538b5e000a024c8ab0005011e5ce800280872a8c001404185f2000a01fc0d1000500b6067800280530ac4001401f85fa000a00ec0e100d5003600680028033000c66280770031006e00280030c5a0314388807e8033000c08c8cc5173a07fc096846d0086018403a82570109005e00d8bff138900466ba8002801b1cfc56a8003019e2c845b640078006198414940058536000e003803b00e6000c002810d0155001601d8007005a000c0468081013a01cc1738027003a02c402782cf00c6015405a807b017a005c036814300520094066863f14a603d442c88530a0e2f043d987bd01be16ec2dc8645035a0f040c980a306d62fc2001c09d0076000c05d801d0da602cc002803b000602ec036801d00c6015400380b500e600b403d80bd01221f2c41a8111001a00bc6c7853f01722164429815700ae1ecc3de80b70226009c0a1808105120cec1cf80190b2606343c3878901da007c060847b08fe190441d400d8076015400380b5017a01cc00e8063005a02443e58111106a001400180bb00da01ec026804f00220284034809f10b2214c3d987bd14f6044c0d2803f010200341448b95067619ac1cf849d021e024c060403f809a17f40f08041173d004601d80030d9e02ea002c03b000602ec036801d00c601540038073005a01ec012863f1652294c040885910b61ecc416804b000a0334367803f00d21b4c01380bd00222d54037866701c5001601d800301761b4c003803b00e60074031802d00aa00945298859000602ec05a87b305460a840da81ad034a1b3c01d8055000e02d4039801d00c600b40128a5310be1d1c05e811110a61ef400180bb00da044c0948859178218fc2dc83bd014a216c41687b301a600a403480c9009209f4023866b021e017c2678b4304b2085431280051969011e003803b00e60074031802d00aa294c42d882d174634445de8453087a011a024c03b00aa001c05a8073003a018c0168a5310be1d1c08888530f7a000c05d806d0226216c5d188590f6618fc03d8903073e1a74335809308a60372001c01d000e1bcc0014019803a001c0294017800e007400140078256006404e803b003a005c02e80490602001c038404980aa01b407a86cf0141001e02e86d3072a00ec016801d00c6005c2d9805d00da03cc1ff804d006200bc00c809d0286020402580d500fa015429c807b017a022c66f8cef10b2216c429849f09321dd43bd826916ca363465185290a4e0ecc14e8121000e053c0dd81d50432066a00bc03b00fa007404e806300aa0094055806d0a7200e442c885310ba2f043bd88170096005c6b48b4100aa007403180250c7e00a4259802d010200046848c8500920402047c3fb01cd01c604b8080803302ac38a80ab00da007401d8063005a01ec02a839500fa034c29c85b3021202840348bff10b2214c42e87750f661dec40b80f9005e00c469e8ca300e2035400b80130032) (ReplayFast.packedGroup 4 0x1e743a3860100ce01dc013802105e200f407b400d8036046c05580030076005c004c03b000602cc05586d3007602f404e801b001604240558003023600ec00e800500120004026802f0a7e2e4442e881710a61dec42d8ba310b21dd42d980710102369467180730e2a01f405780310025002605586d3007602f404e811b015600ec00e800b0036001400085fb0cce175c1fc8af30cda19ac026802f0a7e2e4442f874710b62e8c1ff841f012a07940f5815d00c600440728027019601cc3f88d3d06722e5463884530945000605586d300020272003c71500e5000600180ab000a002c00d801d0076046c08480bd001a033400380f500960004012871500e600242c583390776009c040801510b6214c42f8053043a088c41687bd00420dac056400d800602ac01680ab0da60424002803b003a006c005811b01b60004012800d005e14fc0e7885b105a2ef421e8859178235345d18d5b047629b412d819910a635241e2874108a6217c02580bd0046058a006c0ab0da6006c002800b007602ac00080bd001a01cc2c580330101003604e80ab0076006c005811b00ea0e1c02180410e2a003401b805f00fa03541ea80651ccd00060848005003a000c055800b0076046c0128001005e14fc0e78859178229dc027802b005b01ec04e402b800a)) (q (ReplayFast.packedGroup 3 0xc01d800f001202f4000853f005e0064040801b0006046c055803b0016001400480f50b16001a007c01d001602ac0018005003600ec08d80bd0096002407a804f0002199c335866d002200bc29f84dd172234f442c885b10be0ef43ba879d1746011c6c68081014a027415c871500e60a24531840b001e009c01082f101ed003e00d811b000a00ec05580030002011c040800901ea1c540398289008a007c02b8bc900aa00a402e81a5024e07ec028806103a6003c083808f0bbd004601d80bd002200340394011803a000c084801b000a002c01d811b0012000400c80810cda19ac07a804b009e35b4144885910be) (ReplayFast.packedGroup 2 0xab00021b4c00340018212000c08d801d000a002c01d8009009e00042f980810032011c01783bd0a7e34f426e804a800f0074005801b000a0424001803b009600240278001001e001c5c8885910b61dd45d1800d00e6097c0408019008e00bc1de84dd0969001e08d81090016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477812 : (runProg 6 (evenMask 217) (s2477812,get4 s2477812 0) p2477812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h58 h59 h107 h113 h115 h122 h125 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477812 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3718,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z977,(R Z4128 u107 107),Z977,Z977⟩,Z1800,(R u115 Z2679 115)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3919 u107 107),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1172,(R u71 Z1988 71),(R u115 Z2844 115)⟩,⟨⟨Z551,Z3989,Z551,Z551⟩,Z1406,Z2243,(R u125 Z3253 125)⟩,⟨⟨Z749,Z4058,Z749,Z749⟩,Z1561,Z2394,Z3458⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3778,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1019,Z4146,Z1019,Z1019⟩,Z1833,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u65 Z405 65),Z3937,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1291 u25 25) u58 58),Z2028,Z2888⟩,⟨⟨Z596,Z4007,Z596,Z596⟩,Z1427,Z2278,(R u128 Z3308 128)⟩,⟨⟨(R u65 Z830 65),Z4075,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u128 Z1617 128),(R Z2458 u64 64),Z3514⟩⟩,⟨⟨⟨Z188,Z3854,Z188,Z188⟩,(R u6 Z1074 6),(R Z1874 u5 5),Z2767⟩,⟨⟨Z450,Z3955,Z450,Z450⟩,Z1356,Z2156,(R u128 Z3097 128)⟩,⟨⟨(R u6 Z644 6),Z4023,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1490,Z2337,Z3333⟩,⟨⟨Z880,(R Z4092 u107 107),Z880,Z880⟩,Z1696,(R Z2567 u58 58),Z3596⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3880,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1122 7),(R u70 Z1938 70),Z2801⟩,⟨⟨Z496,Z3973,Z496,Z496⟩,Z1384,Z2227,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4040,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1525,Z2368,Z3390⟩,⟨⟨(R u115 Z933 115),Z4110,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1733,Z2647,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z998,Z4132,Z998,Z998⟩,Z1811,(R u115 Z2683 115)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3923,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1181,(R u71 Z1997 71),Z2859⟩,⟨⟨Z557,Z3993,Z557,Z557⟩,Z1410,Z2263,(R u128 Z3294 128)⟩,⟨⟨Z758,Z4062,Z758,Z758⟩,Z1572,Z2412,Z3470⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3801,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1035,Z4151,Z1035,Z1035⟩,Z1840,Z2730⟩,⟨⟨Z424,Z3943,Z424,Z424⟩,(R Z1295 u58 58),Z2054,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z607,Z4011,Z607,Z607⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2299 u41 41) u61 61),(R u128 Z3312 128)⟩,⟨⟨Z849,Z4079,Z849,Z849⟩,(R u128 Z1626 128),(R u128 Z2473 128),Z3524⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3862,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1086 70),Z1890,Z2776⟩,⟨⟨Z457,(R Z3959 u107 107),Z457,Z457⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2166 u105 105) u122 122),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z656,Z4028,Z656,Z656⟩,Z1494,Z2342,Z3341⟩,⟨⟨Z889,Z4097,Z889,Z889⟩,Z1705,(R (R Z2589 u113 113) u122 122),Z3614⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3902,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1130 7),(R u70 Z1947 70),Z2808⟩,⟨⟨Z506,Z3977,Z506,Z506⟩,Z1388,Z2231,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4045,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1531,Z2381,Z3415⟩,⟨⟨Z945,Z4114,Z945,Z945⟩,Z1743,Z2661,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1002,Z4137,Z1002,Z1002⟩,Z1823,Z2688⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3929,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1202,(R u71 Z2004 71),Z2875⟩,⟨⟨Z576,Z3997,Z576,Z576⟩,Z1414,Z2267,(R u128 Z3298 128)⟩,⟨⟨Z787,Z4066,Z787,Z787⟩,Z1584,(R Z2433 u107 107),Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1056 u69 69),Z4160,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1848,Z2755⟩,⟨⟨Z431,Z3947,Z431,Z431⟩,(R (R Z1318 u89 89) u122 122),Z2063,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z619,Z4015,Z619,Z619⟩,Z1481,(R Z2324 u105 105),Z3317⟩,⟨⟨Z858,Z4083,Z858,Z858⟩,(R u1 Z1644 1),Z2483,Z3564⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3868,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1099 70),(R u6 Z1912 6),Z2785⟩,⟨⟨Z466,Z3963,Z466,Z466⟩,Z1376,Z2188,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u70 Z668 70),Z4032,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1500,Z2348,Z3376⟩,⟨⟨Z896,Z4101,Z896,Z896⟩,Z1716,(R u115 Z2627 115),Z3619⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3909,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1146 71),Z1958,Z2820⟩,⟨⟨(R Z526 u107 107),Z3981,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1392,Z2235,(R u128 Z3200 128)⟩,⟨⟨(R u71 Z723 71),Z4049,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1537,Z2385,Z3432⟩,⟨⟨Z963,Z4119,Z963,Z963⟩,Z1748,Z2665,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1009,Z4142,Z1009,Z1009⟩,Z1827,Z2693⟩,⟨⟨(R u1 Z373 1),Z3933,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1213,Z2019,(R Z2883 u64 64)⟩,⟨⟨Z580,Z4001,Z580,Z580⟩,Z1419,(R Z2271 u107 107),(R u128 Z3302 128)⟩,⟨⟨(R u1 Z798 1),Z4070,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1609 u64 64),Z2442,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3829,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1067 6),Z4164,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1852,Z2760⟩,⟨⟨Z440,Z3951,Z440,Z440⟩,Z1322,(R (R Z2141 u41 41) u58 58),(R u59 Z3062 59)⟩,⟨⟨Z633,Z4019,Z633,Z633⟩,Z1485,Z2332,Z3323⟩,⟨⟨Z873,Z4088,Z873,Z873⟩,(R u65 Z1679 65),(R (R Z2562 u49 49) u58 58),Z3570⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3876,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1105,(R u6 Z1923 6),Z2792⟩,⟨⟨Z474,Z3969,Z474,Z474⟩,Z1380,Z2223,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u70 Z677 70),Z4036,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1514,Z2361,Z3384⟩,⟨⟨(R Z923 u51 51),Z4105,(R Z923 u51 51),(R Z923 u51 51)⟩,Z1724,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3641⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3914,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1155 71),(R u7 Z1973 7),(R u115 Z2838 115)⟩,⟨⟨Z540,Z3985,Z540,Z540⟩,Z1402,Z2239,(R u128 (R u125 Z3239 125) 128)⟩,⟨⟨(R u71 Z732 71),(R Z4053 u107 107),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1541,Z2389,Z3437⟩,⟨⟨Z973,(R Z4123 u107 107),Z973,Z973⟩,(R u115 Z1778 115),(R u115 Z2675 115),Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3719,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z978,(R Z4129 u107 107),Z978,Z978⟩,Z1801,(R u115 Z2680 115)⟩,⟨⟨Z315,(R Z3920 u107 107),Z315,Z315⟩,Z1174,(R u71 Z1991 71),(R u115 Z2849 115)⟩,⟨⟨Z552,Z3990,Z552,Z552⟩,Z1407,Z2260,(R u128 Z3291 128)⟩,⟨⟨Z751,Z4059,Z751,Z751⟩,Z1565,Z2395,Z3462⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3780,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1022,Z4148,Z1022,Z1022⟩,Z1834,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3938,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1292 u25 25) u58 58),Z2033,(R u128 Z2899 128)⟩,⟨⟨Z599,Z4008,Z599,Z599⟩,Z1428,Z2280,(R u128 Z3309 128)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4076,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u128 Z1620 128),(R Z2460 u64 64),Z3515⟩⟩,⟨⟨⟨Z189,Z3859,Z189,Z189⟩,(R u6 Z1076 6),(R Z1875 u5 5),Z2768⟩,⟨⟨Z451,Z3956,Z451,Z451⟩,Z1365,Z2158,Z3098⟩,⟨⟨(R u6 Z648 6),Z4024,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1491,Z2339,Z3335⟩,⟨⟨Z882,Z4093,Z882,Z882⟩,Z1698,Z2583,Z3609⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3881,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1124 7),(R u70 Z1940 70),Z2803⟩,⟨⟨Z500,Z3974,Z500,Z500⟩,Z1385,Z2228,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4041,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1526,Z2372,Z3401⟩,⟨⟨(R u115 Z937 115),Z4111,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1736,Z2658,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z999,Z4133,Z999,Z999⟩,Z1812,Z2684⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3924,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1186,(R u71 Z2000 71),Z2865⟩,⟨⟨Z562,Z3994,Z562,Z562⟩,Z1411,Z2264,(R u128 Z3295 128)⟩,⟨⟨Z760,Z4063,Z760,Z760⟩,Z1573,Z2416,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3803,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1037,Z4152,Z1037,Z1037⟩,Z1841,(R Z2749 u113 113)⟩,⟨⟨Z425,Z3944,Z425,Z425⟩,Z1309,Z2059,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z612,Z4012,Z612,Z612⟩,(R (R Z1451 u25 25) u61 61),(R (R Z2301 u41 41) u61 61),(R u128 Z3313 128)⟩,⟨⟨Z850,(R Z4080 u107 107),Z850,Z850⟩,(R u128 Z1628 128),(R u128 Z2475 128),Z3531⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3863,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1089 70),(R Z1900 u69 69),Z2780⟩,⟨⟨Z459,(R Z3960 u107 107),Z459,Z459⟩,(R Z1373 u123 123),(R (R Z2167 u105 105) u122 122),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u70 Z661 70),Z4029,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1496,Z2343,Z3372⟩,⟨⟨Z892,Z4098,Z892,Z892⟩,Z1707,(R (R Z2591 u113 113) u122 122),Z3615⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3904,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1139 71),(R u70 Z1949 70),Z2809⟩,⟨⟨Z512,Z3978,Z512,Z512⟩,Z1389,Z2232,(R u128 (R u125 Z3186 125) 128)⟩,⟨⟨Z709,Z4046,Z709,Z709⟩,Z1534,Z2382,Z3417⟩,⟨⟨Z951,Z4115,Z951,Z951⟩,Z1744,Z2662,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1003,Z4138,Z1003,Z1003⟩,Z1824,Z2689⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3930,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1207,Z2005,(R Z2880 u64 64)⟩,⟨⟨Z577,Z3998,Z577,Z577⟩,Z1415,Z2268,(R u128 Z3299 128)⟩,⟨⟨Z789,(R Z4067 u107 107),Z789,Z789⟩,Z1586,Z2435,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3826,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1057,Z4161,Z1057,Z1057⟩,Z1849,Z2757⟩,⟨⟨Z433,Z3948,Z433,Z433⟩,(R (R Z1319 u89 89) u122 122),Z2117,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R Z627 u69 69),Z4016,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1482,Z2329,Z3318⟩,⟨⟨Z860,Z4085,Z860,Z860⟩,(R u1 Z1647 1),Z2541,Z3566⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3873,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1100 70),(R u6 Z1918 6),Z2786⟩,⟨⟨Z468,Z3964,Z468,Z468⟩,Z1377,(R u59 Z2189 59),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u70 Z670 70),Z4033,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1508,Z2356,Z3378⟩,⟨⟨Z898,Z4102,Z898,Z898⟩,Z1720,(R u115 Z2630 115),Z3620⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3910,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1148 71),(R u7 Z1962 7),Z2821⟩,⟨⟨Z527,Z3982,Z527,Z527⟩,Z1393,Z2236,Z3211⟩,⟨⟨(R u71 Z726 71),Z4050,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1538,Z2386,Z3433⟩,⟨⟨Z964,Z4120,Z964,Z964⟩,Z1751,Z2666,Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3764,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1011,Z4143,Z1011,Z1011⟩,Z1828,Z2699⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3934,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1269,Z2022,(R Z2884 u64 64)⟩,⟨⟨Z586,Z4002,Z586,Z586⟩,Z1420,(R Z2272 u107 107),(R u128 Z3303 128)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4072,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R Z1610 u64 64),Z2444,Z3509⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨(R u6 Z1069 6),Z4165,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1860,Z2761⟩,⟨⟨Z442,Z3952,Z442,Z442⟩,(R Z1343 u25 25),(R (R Z2142 u41 41) u58 58),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4020,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1486,Z2333,Z3327⟩,⟨⟨Z875,Z4089,Z875,Z875⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2563 u49 49) u58 58),Z3574⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3877,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1113 7),(R u6 Z1924 6),Z2796⟩,⟨⟨Z478,Z3970,Z478,Z478⟩,Z1381,Z2224,(R u125 Z3155 125)⟩,⟨⟨(R u70 Z679 70),Z4037,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1518,Z2362,Z3385⟩,⟨⟨(R Z924 u51 51),Z4106,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1725,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3645⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3915,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),(R u7 Z1974 7),(R u115 Z2839 115)⟩,⟨⟨Z545,Z3986,Z545,Z545⟩,Z1403,Z2240,(R u128 (R u125 Z3241 125) 128)⟩,⟨⟨Z739,Z4054,Z739,Z739⟩,Z1544,Z2390,Z3439⟩,⟨⟨Z974,(R Z4124 u107 107),Z974,Z974⟩,(R u115 Z1784 115),(R u115 Z2676 115),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3721,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z980,(R Z4130 u107 107),Z980,Z980⟩,Z1802,(R u115 Z2681 115)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3921,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1176,(R u71 Z1993 71),(R u115 Z2850 115)⟩,⟨⟨Z553,Z3991,Z553,Z553⟩,Z1408,Z2261,(R u128 Z3292 128)⟩,⟨⟨Z752,Z4060,Z752,Z752⟩,Z1566,Z2410,Z3467⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3782,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1025 u5 5),Z4149,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1837,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z421,Z3940,Z421,Z421⟩,(R (R Z1293 u25 25) u58 58),Z2034,(R u128 Z2902 128)⟩,⟨⟨(R Z601 u5 5),Z4009,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1431,Z2291,(R u128 Z3310 128)⟩,⟨⟨Z845,Z4077,Z845,Z845⟩,(R u128 Z1622 128),(R Z2461 u64 64),Z3517⟩⟩,⟨⟨⟨Z190,Z3860,Z190,Z190⟩,(R u6 Z1077 6),Z1879,Z2770⟩,⟨⟨Z453,Z3957,Z453,Z453⟩,(R (R Z1370 u89 89) u123 123),Z2161,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u6 Z650 6),Z4025,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1492,Z2340,Z3337⟩,⟨⟨Z884,Z4094,Z884,Z884⟩,Z1701,Z2586,Z3610⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3882,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1126 7),(R u70 Z1941 70),Z2804⟩,⟨⟨Z501,Z3975,Z501,Z501⟩,Z1386,Z2229,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4043,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1529,Z2374,Z3410⟩,⟨⟨(R u115 Z939 115),Z4112,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1741,Z2659,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1000,Z4135,Z1000,Z1000⟩,Z1820,Z2685⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3925,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1194,(R u71 Z2002 71),Z2869⟩,⟨⟨Z574,(R Z3995 u107 107),Z574,Z574⟩,Z1412,Z2265,(R u128 Z3296 128)⟩,⟨⟨Z761,Z4064,Z761,Z761⟩,Z1578,Z2422,Z3483⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3806,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1051 u69 69),Z4158,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1846,Z2753⟩,⟨⟨Z427,Z3945,Z427,Z427⟩,Z1312,Z2060,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z613,Z4013,Z613,Z613⟩,(R (R Z1453 u25 25) u61 61),(R u125 Z2310 125),(R u128 Z3314 128)⟩,⟨⟨Z854,Z4081,Z854,Z854⟩,(R u128 Z1629 128),(R u128 Z2480 128),Z3545⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3864,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1091 70),(R Z1901 u69 69),Z2782⟩,⟨⟨Z460,Z3961,Z460,Z460⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2168 u105 105) u122 122),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u70 Z664 70),Z4030,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1497,Z2345,Z3373⟩,⟨⟨Z894,Z4099,Z894,Z894⟩,Z1710,(R (R Z2592 u113 113) u122 122),Z3617⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3906,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1142 71),(R u70 Z1950 70),Z2810⟩,⟨⟨(R Z522 u107 107),Z3979,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1390,Z2233,(R u128 (R u125 Z3187 125) 128)⟩,⟨⟨(R u71 Z714 71),Z4047,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1535,Z2383,Z3422⟩,⟨⟨Z960,Z4116,Z960,Z960⟩,Z1745,Z2663,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,Z4139,Z1004,Z1004⟩,Z1825,Z2690⟩,⟨⟨Z368,Z3931,Z368,Z368⟩,Z1210,Z2011,(R Z2881 u64 64)⟩,⟨⟨Z578,Z3999,Z578,Z578⟩,Z1416,Z2269,(R u128 Z3300 128)⟩,⟨⟨Z792,Z4068,Z792,Z792⟩,Z1587,Z2436,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3827,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1060 6),Z4162,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1850,Z2758⟩,⟨⟨Z434,Z3949,Z434,Z434⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2138 u41 41) u58 58),Z3052⟩,⟨⟨(R Z628 u69 69),Z4017,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1483,Z2330,Z3319⟩,⟨⟨Z863,Z4086,Z863,Z863⟩,(R u65 Z1670 65),Z2557,Z3568⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3874,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1102 70),(R u6 Z1920 6),Z2790⟩,⟨⟨Z469,Z3965,Z469,Z469⟩,Z1378,(R u59 Z2190 59),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u70 Z673 70),Z4034,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1512,Z2358,Z3380⟩,⟨⟨Z899,(R Z4103 u107 107),Z899,Z899⟩,Z1721,(R u115 Z2639 115),Z3632⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3911,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1152 71),(R u7 Z1967 7),(R u115 Z2833 115)⟩,⟨⟨Z528,Z3983,Z528,Z528⟩,Z1394,Z2237,(R u59 Z3228 59)⟩,⟨⟨(R u71 Z729 71),Z4051,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1539,Z2387,Z3434⟩,⟨⟨Z970,Z4121,Z970,Z970⟩,(R Z1772 u51 51),Z2667,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3775,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1013,Z4144,Z1013,Z1013⟩,Z1830,Z2700⟩,⟨⟨(R u65 Z396 65),Z3935,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1283,Z2023,(R Z2885 u64 64)⟩,⟨⟨Z590,Z4005,Z590,Z590⟩,Z1421,(R Z2274 u107 107),(R u128 Z3306 128)⟩,⟨⟨(R u65 Z821 65),Z4073,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1612 u64 64),(R Z2456 u64 64),Z3510⟩⟩,⟨⟨⟨Z161,Z3831,Z161,Z161⟩,⟨(R u6 Z1071 6),Z4166,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1866,Z2762⟩,⟨⟨Z443,Z3953,Z443,Z443⟩,Z1353,(R Z2143 u58 58),(R u128 Z3095 128)⟩,⟨⟨(R u6 Z638 6),Z4021,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1487,Z2334,Z3328⟩,⟨⟨Z876,Z4090,Z876,Z876⟩,Z1693,(R (R Z2565 u49 49) u58 58),Z3589⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3878,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1118 7),(R u6 Z1925 6),Z2797⟩,⟨⟨Z481,Z3971,Z481,Z481⟩,Z1382,Z2225,Z3158⟩,⟨⟨Z686,(R Z4038 u107 107),Z686,Z686⟩,Z1519,Z2366,Z3386⟩,⟨⟨(R u115 Z928 115),Z4108,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1727,(R (R u115 Z2645 115) u123 123),Z3653⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3916,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1163,(R u7 Z1976 7),Z2840⟩,⟨⟨Z549,Z3987,Z549,Z549⟩,Z1404,Z2241,(R u128 Z3246 128)⟩,⟨⟨Z745,Z4055,Z745,Z745⟩,Z1547,Z2392,Z3441⟩,⟨⟨Z975,(R Z4125 u107 107),Z975,Z975⟩,(R Z1794 u107 107),(R u115 Z2677 115),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3724,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z982,(R Z4131 u107 107),Z982,Z982⟩,Z1810,(R u115 Z2682 115)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3922,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1178,(R u71 Z1994 71),Z2856⟩,⟨⟨Z555,Z3992,Z555,Z555⟩,Z1409,Z2262,(R u128 Z3293 128)⟩,⟨⟨Z755,Z4061,Z755,Z755⟩,Z1567,Z2411,Z3469⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3783,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1027 u5 5),Z4150,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1839,(R u125 Z2728 125)⟩,⟨⟨Z422,Z3942,Z422,Z422⟩,(R (R Z1294 u25 25) u58 58),Z2042,Z2908⟩,⟨⟨(R Z602 u5 5),Z4010,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1442,(R (R Z2297 u41 41) u61 61),(R u128 Z3311 128)⟩,⟨⟨Z847,Z4078,Z847,Z847⟩,(R u128 Z1623 128),(R u128 Z2467 128),Z3519⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3861,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1079,Z1889,Z2771⟩,⟨⟨Z454,Z3958,Z454,Z454⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2164 u105 105) u122 122),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R u6 Z653 6),Z4027,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1493,Z2341,Z3339⟩,⟨⟨Z886,Z4095,Z886,Z886⟩,Z1704,(R (R Z2588 u113 113) u122 122),Z3613⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3900,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1127 7),(R u70 Z1944 70),Z2806⟩,⟨⟨Z503,Z3976,Z503,Z503⟩,Z1387,Z2230,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u7 Z704 7),Z4044,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1530,Z2379,Z3412⟩,⟨⟨(R u115 Z942 115),(R Z4113 u107 107),(R u115 Z942 115),(R u115 Z942 115)⟩,Z1742,Z2660,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,Z4136,Z1001,Z1001⟩,Z1821,Z2687⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3926,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1200,(R u71 Z2003 71),Z2871⟩,⟨⟨Z575,(R Z3996 u107 107),Z575,Z575⟩,Z1413,Z2266,(R u128 Z3297 128)⟩,⟨⟨Z766,Z4065,Z766,Z766⟩,Z1579,(R Z2430 u107 107),Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3816,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1053 u69 69),Z4159,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1847,Z2754⟩,⟨⟨Z428,Z3946,Z428,Z428⟩,(R (R Z1317 u89 89) u122 122),Z2061,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z618,Z4014,Z618,Z618⟩,(R Z1475 u89 89),(R u125 Z2318 125),(R u128 Z3316 128)⟩,⟨⟨Z856,Z4082,Z856,Z856⟩,Z1634,(R u128 Z2481 128),Z3563⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3866,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1095 70),(R Z1902 u69 69),Z2784⟩,⟨⟨Z463,Z3962,Z463,Z463⟩,Z1375,(R Z2169 u122 122),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R u70 Z667 70),Z4031,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1499,Z2346,Z3375⟩,⟨⟨Z895,Z4100,Z895,Z895⟩,Z1715,(R u115 Z2626 115),Z3618⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3908,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1144 71),(R u70 Z1951 70),Z2815⟩,⟨⟨(R Z525 u107 107),Z3980,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1391,Z2234,(R u128 (R u125 Z3188 125) 128)⟩,⟨⟨(R u71 Z717 71),Z4048,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1536,Z2384,Z3425⟩,⟨⟨Z962,Z4118,Z962,Z962⟩,Z1746,Z2664,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1008,Z4140,Z1008,Z1008⟩,Z1826,Z2691⟩,⟨⟨(R u1 Z370 1),Z3932,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1212,Z2016,Z2882⟩,⟨⟨Z579,Z4000,Z579,Z579⟩,Z1417,(R Z2270 u107 107),(R u128 Z3301 128)⟩,⟨⟨(R u1 Z795 1),Z4069,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1598,Z2437,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3828,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1063 6),Z4163,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1851,Z2759⟩,⟨⟨Z437,Z3950,Z437,Z437⟩,(R Z1321 u122 122),(R (R Z2140 u41 41) u58 58),(R u59 Z3060 59)⟩,⟨⟨(R Z630 u69 69),Z4018,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1484,Z2331,Z3320⟩,⟨⟨Z868,Z4087,Z868,Z868⟩,(R u65 Z1673 65),Z2560,Z3569⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3875,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1103 70),(R u6 Z1921 6),Z2791⟩,⟨⟨Z472,Z3966,Z472,Z472⟩,Z1379,(R Z2192 u41 41),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u70 Z676 70),Z4035,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1513,Z2360,Z3382⟩,⟨⟨(R Z921 u51 51),Z4104,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1722,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3633⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3912,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1153 71),(R u7 Z1968 7),(R u115 Z2837 115)⟩,⟨⟨Z538,Z3984,Z538,Z538⟩,Z1395,Z2238,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4052,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1540,Z2388,Z3436⟩,⟨⟨Z972,Z4122,Z972,Z972⟩,(R u115 Z1775 115),(R u115 Z2674 115),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3776,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1015,Z4145,Z1015,Z1015⟩,Z1831,Z2703⟩,⟨⟨(R u65 Z399 65),Z3936,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1286,Z2025,(R u128 Z2887 128)⟩,⟨⟨Z592,Z4006,Z592,Z592⟩,Z1426,Z2276,(R u128 Z3307 128)⟩,⟨⟨(R u65 Z824 65),Z4074,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1613 u64 64),Z2457,Z3512⟩⟩,⟨⟨⟨Z187,Z3832,Z187,Z187⟩,⟨(R u6 Z1073 6),Z4167,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1869,Z2764⟩,⟨⟨Z446,Z3954,Z446,Z446⟩,Z1354,Z2154,(R u128 Z3096 128)⟩,⟨⟨(R u6 Z642 6),(R Z4022 u107 107),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1488,Z2335,Z3331⟩,⟨⟨Z878,Z4091,Z878,Z878⟩,Z1695,(R (R Z2566 u49 49) u58 58),Z3591⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3879,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1120 7),(R u70 Z1935 70),Z2800⟩,⟨⟨Z484,Z3972,Z484,Z484⟩,Z1383,Z2226,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z688 7),Z4039,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1520,Z2367,Z3388⟩,⟨⟨(R u115 Z931 115),Z4109,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1731,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3654⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3918,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1168,(R u7 Z1978 7),(R u115 Z2843 115)⟩,⟨⟨Z550,Z3988,Z550,Z550⟩,Z1405,Z2242,(R u128 Z3247 128)⟩,⟨⟨Z746,Z4056,Z746,Z746⟩,Z1560,Z2393,Z3456⟩,⟨⟨Z976,(R Z4127 u107 107),Z976,Z976⟩,Z1799,(R u115 Z2678 115),Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477812 ok2477812)
