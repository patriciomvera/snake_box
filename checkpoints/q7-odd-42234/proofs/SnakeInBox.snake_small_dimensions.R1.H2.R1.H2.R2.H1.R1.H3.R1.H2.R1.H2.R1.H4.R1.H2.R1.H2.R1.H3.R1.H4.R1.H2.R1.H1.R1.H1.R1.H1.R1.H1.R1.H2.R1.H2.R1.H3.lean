import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2463257 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277079) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 835601) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 111063963566275) (lf 69825364451407)) (node (node (lf 1302673) (lf 3375425) (lf 1302673) (lf 1302673)) (node (lf 11879686315) (lf 14228111444) (lf 11879686315) (lf 11879686315)) (lf 6241787981) (lf 130307766132901)) (node (node (lf 31338296188951) (lf 3424615) (lf 31338296188951) (lf 31338296188951)) (lf 33538661720085) (lf 102157552558725185994768402) (lf 132507057823917)) (node (node (lf 6375596059) (lf 14630821978) (lf 6375596059) (lf 6375596059)) (lf 33539064504365) (lf 12765570287405265141786) (lf 208915598770268))) (node (node (node (lf 1597587) (lf 3277089) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 123155503644696) (lf 22542605918217) (lf 22542605918217)) (lf 15369674949) (lf 53332690018385)) (node (node (lf 1319057) (lf 3195211) (lf 1319057) (lf 1319057)) (node (lf 3154468903) (lf 125359358771296) (lf 3154468903) (lf 3154468903)) (lf 8707854109071898132676) (lf 62129454243941)) (node (node (lf 7969822190145161560200) (lf 3359091) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1515687) (lf 121510599237829) (lf 62129856897103)) (node (node (lf 1318945) (lf 1105937) (lf 1318945) (lf 1318945)) (lf 139100906021037) (lf 68725718605909) (lf 210015244501054))) (node (node (node (lf 581639) (lf 3326251) (lf 581639) (lf 581639)) (node (lf 128105521225897) (lf 11275272232) (lf 128105521225897) (lf 128105521225897)) (lf 14564335813) (lf 141302345490593)) (node (node (lf 46730922074131) (lf 3359063) (lf 46730922074131) (lf 46730922074131)) (node (lf 8781505959783715651750) (lf 138554572243056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13893198023) (lf 7449976907)) (node (node (lf 120409073868947) (lf 3375485) (lf 120409073868947) (lf 120409073868947)) (lf 12416622761) (lf 12617969311018801217558) (lf 13577312605488510992464)) (node (node (lf 2885984291) (lf 15033171975) (lf 2885984291) (lf 2885984291)) (lf 69823216705567) (lf 123709890977997) (lf 3326211))) (node (node (node (lf 1286289) (lf 3424565) (lf 1286289) (lf 1286289)) (node (lf 102815948431523) (lf 119859250413626) (lf 102815948431523) (lf 102815948431523)) (lf 6107553867) (lf 811075)) (node (node (lf 117110136348821) (lf 3277151) (lf 117110136348821) (lf 117110136348821)) (lf 1080961229026295952) (lf 16174948559) (lf 7584194605)) (node (node (lf 10805813403) (lf 1187845) (lf 10805813403) (lf 10805813403)) (lf 11584834534455803985946) (lf 123709622493337) (lf 9445818464107209818288)) (node (node (lf 55528357437477) (lf 11274616849) (lf 55528357437477) (lf 55528357437477)) (lf 1441185969645944864) (lf 9298167940976811278492) (lf 3326221)))) (node (node (node (node (lf 548871) (lf 3522841) (lf 548871) (lf 548871)) (node (lf 56627600613411) (lf 983057) (lf 56627600613411) (lf 56627600613411)) (lf 55531042021443) (lf 105784551419033653416149022)) (node (node (lf 1433735) (lf 3547567) (lf 1433735) (lf 1433735)) (node (lf 11879686309) (lf 835670) (lf 11879686309) (lf 11879686309)) (lf 7315628109) (lf 129757943210148)) (node (node (lf 84628054252200188107210772) (lf 3391851) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11363464594523139899412) (lf 51132995625029) (lf 139104127590573)) (node (node (lf 86441664369572614550798358) (lf 15301910628) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570860061) (lf 122060556427466) (lf 1711436585126035516))) (node (node (node (lf 73733) (lf 3195173) (lf 73733) (lf 73733)) (node (lf 57728185999399) (lf 10201530392) (lf 57728185999399) (lf 57728185999399)) (lf 47834057990211) (lf 53332555800609)) (node (node (lf 1543675923) (lf 3391821) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 138553498501216) (lf 7449468967) (lf 7449468967)) (lf 6376005711) (lf 62129454243881)) (node (node (lf 50031738740763) (lf 3506547) (lf 50031738740763) (lf 50031738740763)) (lf 104465954029718) (lf 120960776315076) (lf 8523735143)) (node (node (lf 2214830105) (lf 11274616839) (lf 2214830105) (lf 2214830105)) (lf 851282596235411612) (lf 53332555767885) (lf 141304224686305))) (node (node (node (lf 1630343) (lf 3178801) (lf 1630343) (lf 1630343)) (node (lf 8560118005452542083208) (lf 116560312827956) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15637979273) (lf 8302034753247350751392)) (node (node (lf 46731190542357) (lf 3490135) (lf 46731190542357) (lf 46731190542357)) (node (lf 7583703087) (lf 16912466044) (lf 7583703087) (lf 7583703087)) (lf 16040714439) (lf 7315480619)) (node (node (lf 1286173) (lf 3473789) (lf 1286173) (lf 1286173)) (lf 101716906541208) (lf 53332287348821) (lf 13577312604388730732592)) (node (node (lf 3422871587) (lf 835591) (lf 3422871587) (lf 3422871587)) (lf 105015844126878) (lf 139103053766869) (lf 3482023))) (node (node (node (lf 1417349) (lf 3359035) (lf 1417349) (lf 1417349)) (node (lf 1417261) (lf 131953878499386) (lf 1417261) (lf 1417261)) (lf 120410416455883) (lf 59930162520101)) (node (node (lf 1237015) (lf 3408225) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 16175079633) (lf 8389501005)) (node (node (lf 10805813397) (lf 10201636888) (lf 10805813397) (lf 10805813397)) (lf 103916399583387) (lf 1794139) (lf 811059)) (node (node (lf 88255274378863047984037892) (lf 12482723857) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4765294659) (lf 53332690034775) (lf 3260687)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277083) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218610196643) (lf 1032209) (lf 96218610196643) (lf 96218610196643)) (lf 13758931139) (lf 123160269373646)) (node (node (lf 1695919) (lf 3195205) (lf 1695919) (lf 1695919)) (node (lf 15906218149) (lf 1032278) (lf 15906218149) (lf 15906218149)) (lf 14832738507) (lf 61029942616135)) (node (node (lf 88520954929301) (lf 3195245) (lf 88520954929301) (lf 88520954929301)) (lf 103915996881045) (lf 51133264076821) (lf 1135039063399170220)) (node (node (lf 14966595743) (lf 16107217008) (lf 14966595743) (lf 14966595743)) (lf 8389107757) (lf 120960977551514) (lf 140754468831452))) (node (node (node (lf 1122437) (lf 3211559) (lf 1122437) (lf 1122437)) (node (lf 89464347826474012186542088) (lf 102265856147496) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 12027664488512300269574) (lf 12986944728738332016672)) (node (node (lf 1812127763) (lf 3342673) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 15301804132) (lf 11879702695) (lf 11879702695)) (lf 7449731147) (lf 66527500738601)) (node (node (lf 10404369013426366930962) (lf 3408249) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 8120639541) (lf 120960574849172) (lf 8523735087)) (node (node (lf 87046200935750735069642768) (lf 12482723847) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1135011022027194524) (lf 68725987057693) (lf 3162371))) (node (node (node (lf 6198790635083801870468) (lf 3309873) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 25841543503907) (lf 125356405981236) (lf 25841543503907) (lf 25841543503907)) (lf 1044949476048404616) (lf 9445746396616225063072)) (node (node (lf 83418980732527781374738436) (lf 3440987) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7583703081) (lf 53331750412365) (lf 1630363545496207402)) (node (node (lf 6241361947) (lf 3383707) (lf 6241361947) (lf 6241361947)) (lf 34638710399003) (lf 53332287348761) (lf 132507057856721)) (node (node (lf 11476967587) (lf 983047) (lf 11476967587) (lf 11476967587)) (lf 4228325425) (lf 123709890928845) (lf 3178761))) (node (node (node (lf 918828892453732484) (lf 3522875) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315234859) (lf 14227783764) (lf 7315234859) (lf 7315234859)) (lf 119860459299010) (lf 57731139018789)) (node (node (lf 10256524826167014998022) (lf 3375461) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1482805) (lf 5704933443) (lf 62129722662957)) (node (node (lf 14832345237) (lf 12080685108) (lf 14832345237) (lf 14832345237)) (lf 855787295844155546) (lf 51133398278171) (lf 206716307046488)) (node (node (lf 99517413499043) (lf 704529) (lf 99517413499043) (lf 99517413499043)) (lf 5033746499) (lf 53332690001999) (lf 3195157)))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 1204359) (lf 1204359)) (node (lf 783718705347707014) (lf 102264782405656) (lf 783718705347707014) (lf 783718705347707014)) (lf 125907840311491) (lf 1843297)) (node (node (lf 270353) (lf 3211591) (lf 270353) (lf 270353)) (node (lf 3288719403) (lf 131956025983066) (lf 3288719403) (lf 3288719403)) (lf 15906513101) (lf 13208337187768711561254)) (node (node (lf 7969714099905612644488) (lf 3408241) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366241058964) (lf 12544200349672429731860) (lf 8523751535)) (node (node (lf 12819095703) (lf 16912523388) (lf 12819095703) (lf 12819095703)) (lf 95509714816837451367415836) (lf 53332555817037) (lf 1153060608667254972))) (node (node (node (lf 1105927) (lf 3162411) (lf 1105927) (lf 1105927)) (node (lf 128104984289447) (lf 123156577386536) (lf 128104984289447) (lf 128104984289447)) (lf 15637995717) (lf 141302345490653)) (node (node (lf 10403111059) (lf 3424597) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 983142) (lf 16040452267) (lf 16040452267)) (lf 14027448523) (lf 132506789388457)) (node (node (lf 120407060603027) (lf 3506553) (lf 120407060603027) (lf 120407060603027)) (lf 3825541145) (lf 52232641470535) (lf 16108085422)) (node (node (lf 1008894837821505680) (lf 704519) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8523341883) (lf 105181121531399715726917660) (lf 3227907))) (node (node (node (lf 368669) (lf 3277107) (lf 368669) (lf 368669)) (node (lf 3959808043) (lf 138550545711156) (lf 3959808043) (lf 3959808043)) (lf 1663051) (lf 6778806307)) (node (node (lf 117110136283283) (lf 3195229) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849705) (lf 12396644407632502292496) (lf 1941613)) (node (node (lf 4093878293) (lf 3506559) (lf 4093878293) (lf 4093878293)) (lf 34638576115755) (lf 66526426865689) (lf 141303419314353)) (node (node (lf 29139809902627) (lf 1032199) (lf 29139809902627) (lf 29139809902627)) (lf 4094107681) (lf 139103322218653) (lf 3195149))) (node (node (node (lf 385055) (lf 3162431) (lf 385055) (lf 385055)) (node (lf 4094009381) (lf 14227914836) (lf 4094009381) (lf 4094009381)) (lf 5167996997) (lf 13134550210374361710628)) (node (node (lf 711652314142883974) (lf 3506533) (lf 711652314142883974) (lf 711652314142883974)) (lf 33538661834789) (lf 5839151171) (lf 68726792429613)) (node (node (lf 2214846487) (lf 14228168788) (lf 2214846487) (lf 2214846487)) (lf 4094124085) (lf 12765570287955625001034) (lf 1693419987324829752)) (node (node (lf 125905692598437) (lf 15033171985) (lf 125905692598437) (lf 125905692598437)) (lf 97322144410151951708749891) (lf 69825498701855) (lf 3326229))))) (node (node (node (node (node (lf 286725) (lf 3408153) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 1187942) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1613893) (lf 69825364451359)) (node (node (lf 1433745) (lf 3408193) (lf 1433745) (lf 1433745)) (node (lf 11611234469) (lf 14630469718) (lf 11611234469) (lf 11611234469)) (lf 7315529805) (lf 128108474179749)) (node (node (lf 48932092846103) (lf 3457383) (lf 48932092846103) (lf 48932092846103)) (lf 11363464596172608782372) (lf 1744981) (lf 139104396091597)) (node (node (lf 4228112407) (lf 15033171973) (lf 4228112407) (lf 4228112407)) (lf 33539064504349) (lf 122610379350171) (lf 208915598770236))) (node (node (node (lf 1597603) (lf 3293473) (lf 1597603) (lf 1597603)) (node (lf 31339370061863) (lf 125354526933016) (lf 31339370061863) (lf 31339370061863)) (lf 125908377247941) (lf 53332690018337)) (node (node (lf 1450129) (lf 3244363) (lf 1450129) (lf 1450129)) (node (lf 4228243499) (lf 15033221216) (lf 4228243499) (lf 4228243499)) (lf 1695823) (lf 66527500755045)) (node (node (lf 1269787) (lf 3391859) (lf 1269787) (lf 1269787)) (lf 1564839) (lf 121510599237781) (lf 62129856897071)) (node (node (lf 2214846489) (lf 1187975) (lf 2214846489) (lf 2214846489)) (lf 139100906021021) (lf 51133398294557) (lf 1720444884026638398))) (node (node (node (lf 1122439) (lf 3457325) (lf 1122439) (lf 1122439)) (node (lf 6789194545579406164104) (lf 138549740404776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15638077637) (lf 141302345474265)) (node (node (lf 46731190509587) (lf 3408215) (lf 46731190509587) (lf 46731190509587)) (node (lf 1450033) (lf 16107159664) (lf 1450033) (lf 1450033)) (lf 14966972619) (lf 7449976875)) (node (node (lf 837756402579759250) (lf 3391869) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416622745) (lf 12617996333166656798742) (lf 13577312605488510992432)) (node (node (lf 3422855203) (lf 15033491552) (lf 3422855203) (lf 3422855203)) (lf 11732696719070832476190) (lf 139103322218715) (lf 3350935))) (node (node (node (lf 1417361) (lf 3473717) (lf 1417361) (lf 1417361)) (node (lf 102816082649251) (lf 123157785346106) (lf 102816082649251) (lf 102816082649251)) (lf 6107521091) (lf 811043)) (node (node (lf 6641530511650192507012) (lf 3318163) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1080961228892078224) (lf 132506252353743) (lf 8389501029)) (node (node (lf 10537361557) (lf 1089553) (lf 10537361557) (lf 10537361557)) (lf 11584825526706189451290) (lf 14564368537) (lf 9445818464106941382832)) (node (node (lf 55528894308389) (lf 11275477032) (lf 55528894308389) (lf 55528894308389)) (lf 1441185969377509408) (lf 9298154428528259072156) (lf 3162383)))) (node (node (node (node (lf 286739) (lf 3162395) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 1187960) (lf 56628003282983) (lf 56628003282983)) (lf 55531042086981) (lf 105785658228184424664121374)) (node (node (lf 1695879) (lf 3391811) (lf 1695879) (lf 1695879)) (node (lf 12685025453) (lf 16107044950) (lf 12685025453) (lf 12685025453)) (lf 100344827939109294114947140) (lf 127558718357668)) (node (node (lf 84628054252196339615170568) (lf 3441003) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11363464596172608667668) (lf 51132995624981) (lf 1135039063399366860)) (node (node (lf 10805829787) (lf 835589) (lf 10805829787) (lf 10805829787)) (lf 4094074925) (lf 999920078253801626) (lf 141304224653533))) (node (node (node (lf 172037) (lf 3227941) (lf 172037) (lf 172037)) (node (lf 26940786647049) (lf 138548666662936) (lf 26940786647049) (lf 26940786647049)) (lf 56630151012419) (lf 12986944728738600517712)) (node (node (lf 1812111379) (lf 3178833) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 15033417824) (lf 7449600047) (lf 7449600047)) (lf 7449747535) (lf 66527500754985)) (node (node (lf 50031738707987) (lf 3539315) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 990910679573102740) (lf 7449927759)) (node (node (lf 53328528777241) (lf 11275395112) (lf 53328528777241) (lf 53328528777241)) (lf 1135011022429913260) (lf 68725987057749) (lf 17249042672))) (node (node (node (lf 9739988966106397196292) (lf 3211569) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8560118009301034123400) (lf 12080300084) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15638143185) (lf 9445746397716005191840)) (node (node (lf 46732801155093) (lf 3178841) (lf 46732801155093) (lf 46732801155093)) (lf 3288703017) (lf 16040845519) (lf 7449894987)) (node (node (lf 2214830107) (lf 3506557) (lf 2214830107) (lf 2214830107)) (lf 1531963) (lf 66526426882133) (lf 141303419363565)) (node (node (lf 3422904355) (lf 1106022) (lf 3422904355) (lf 3422904355)) (lf 4228358201) (lf 121510733455517) (lf 3514795))) (node (node (node (lf 1417373) (lf 3391803) (lf 1417373) (lf 1417373)) (node (lf 3288703019) (lf 12483231802) (lf 3288703019) (lf 3288703019)) (lf 120410282221763) (lf 55531981545509)) (node (node (lf 47830433718291) (lf 3440993) (lf 47830433718291) (lf 47830433718291)) (lf 3959840803) (lf 8855446076609906966672) (lf 8389500973)) (node (node (lf 12684894365) (lf 11274616837) (lf 12684894365) (lf 12684894365)) (lf 105015911211163) (lf 52233044189259) (lf 679987)) (node (node (lf 95119098552483) (lf 12483436602) (lf 95119098552483) (lf 95119098552483)) (lf 5033730115) (lf 53332690034767) (lf 3293455)))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 1204357) (lf 1204357)) (node (lf 11342766243) (lf 1187966) (lf 11342766243) (lf 11342766243)) (lf 14295802051) (lf 123160269373598)) (node (node (lf 927837191354318982) (lf 3227973) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906349229) (lf 123159932829786) (lf 15906349229) (lf 15906349229)) (lf 15906480331) (lf 61029808365639)) (node (node (lf 88520954912905) (lf 3342701) (lf 88520954912905) (lf 88520954912905)) (lf 103366442524836) (lf 48933972254741) (lf 1135037413527748780)) (node (node (lf 10671579287) (lf 983045) (lf 10671579287) (lf 10671579287)) (lf 8389107741) (lf 122060489179290) (lf 140754468831420))) (node (node (node (lf 1220741) (lf 3227943) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678582280) (lf 116559507521576) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12027736546106338197510) (lf 12986944727638820388896)) (node (node (lf 3422740499) (lf 3227987) (lf 3422740499) (lf 3422740499)) (node (lf 12819243183) (lf 138553766936676) (lf 12819243183) (lf 12819243183)) (lf 6375989319) (lf 66528037642281)) (node (node (lf 10404369013426501148690) (lf 3424633) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 31339638497305) (lf 990910679573102740) (lf 69826438291535)) (node (node (lf 123705863954585) (lf 12483354682) (lf 123705863954585) (lf 123705863954585)) (lf 1564735) (lf 68725718556749) (lf 3187075))) (node (node (node (lf 237585) (lf 3162419) (lf 237585) (lf 237585)) (node (lf 3154485291) (lf 12080431156) (lf 3154485291) (lf 3154485291)) (lf 1044953874094915720) (lf 6913040483)) (node (node (lf 99516071190675) (lf 3490139) (lf 99516071190675) (lf 99516071190675)) (lf 91882494582086001678942224) (lf 62127843434573) (lf 1630363545496010794)) (node (node (lf 2214830101) (lf 3408255) (lf 2214830101) (lf 2214830101)) (lf 33539064487979) (lf 66526426882073) (lf 141303419347153)) (node (node (lf 11476983971) (lf 1106040) (lf 11476983971) (lf 11476983971)) (lf 4228325409) (lf 139103322218709) (lf 3211529))) (node (node (node (lf 253969) (lf 3178813) (lf 253969) (lf 253969)) (node (lf 3288703013) (lf 119860995244116) (lf 3288703013) (lf 3288703013)) (lf 119860593516738) (lf 59930162274341)) (node (node (lf 10256777031044682629126) (lf 3391845) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 33538930286643) (lf 5704933395) (lf 68727060930637)) (node (node (lf 14832607389) (lf 12482723845) (lf 14832607389) (lf 14832607389)) (lf 103366643761306) (lf 51133398212635) (lf 206716307046456)) (node (node (lf 125905692565667) (lf 1187926) (lf 125905692565667) (lf 125905692565667)) (lf 5570617411) (lf 69825498701911) (lf 3227925)))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 116558433779736) (lf 1384489) (lf 1384489)) (lf 125908377182403) (lf 53332690051161)) (node (node (lf 401425) (lf 3227975) (lf 401425) (lf 401425)) (node (lf 3288719399) (lf 14630715482) (lf 3288719399) (lf 3288719399)) (lf 14832738501) (lf 13208364209916567142438)) (node (node (lf 7969822190145161576596) (lf 3441009) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163456660) (lf 12544182333624451366932) (lf 7584211023)) (node (node (lf 14966579351) (lf 1032197) (lf 14966579351) (lf 14966579351)) (lf 103916399665325) (lf 68725987057755) (lf 69826438225983))) (node (node (node (lf 73735) (lf 3195179) (lf 73735) (lf 73735)) (node (lf 128104984289445) (lf 125355600674856) (lf 128104984289445) (lf 128104984289445)) (lf 15638077639) (lf 123710025179345)) (node (node (lf 84672462880915) (lf 3473749) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819226791) (lf 16912449638) (lf 12819226791) (lf 12819226791)) (lf 14027448519) (lf 15638241449)) (node (node (lf 120409073885339) (lf 3539321) (lf 120409073885339) (lf 120409073885339)) (lf 8120639529) (lf 52232641372183) (lf 16040706222)) (node (node (lf 1008894837687255184) (lf 1106006) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 8523341871) (lf 105181121517887267174711324) (lf 3260675))) (node (node (node (lf 630813) (lf 3309875) (lf 630813) (lf 630813)) (node (lf 3959775267) (lf 12080627764) (lf 3959775267) (lf 3959775267)) (lf 43435877294147) (lf 843875)) (node (node (lf 99516339658901) (lf 3277149) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833321) (lf 12396716465226540220432) (lf 7584194661)) (node (node (lf 6241361941) (lf 3539327) (lf 6241361941) (lf 6241361941)) (lf 34638576115739) (lf 66526963769369) (lf 9445818464107210014928)) (node (node (lf 55528088969251) (lf 1106046) (lf 55528088969251) (lf 55528088969251)) (lf 4094042145) (lf 139103053717709) (lf 3244301))) (node (node (node (lf 647199) (lf 3277119) (lf 647199) (lf 647199)) (node (lf 7315234853) (lf 131955623329876) (lf 7315234853) (lf 7315234853)) (lf 6241755211) (lf 13134568224772871192612)) (node (node (lf 1253401) (lf 3539301) (lf 1253401) (lf 1253401)) (lf 33538661834773) (lf 5839151123) (lf 110016824881924623227781164)) (node (node (lf 4228128799) (lf 704517) (lf 4228128799) (lf 4228128799)) (lf 4094124077) (lf 12765570287955625000986) (lf 1693419987324829752)) (node (node (lf 125906229469349) (lf 15033573472) (lf 125906229469349) (lf 125906229469349)) (lf 13356277955) (lf 52232909938767) (lf 3162391))))) (node (node (node (node (node (lf 548869) (lf 3424537) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 16107044881) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 46734412128323) (lf 69825364418639)) (node (node (lf 1695889) (lf 3440961) (lf 1695889) (lf 1695889)) (node (lf 12684992683) (lf 15033172054) (lf 12684992683) (lf 12684992683)) (lf 6241755205) (lf 130307497435301)) (node (node (lf 18143619751945) (lf 3228009) (lf 18143619751945) (lf 18143619751945)) (lf 11363464596172608782356) (lf 51133264076883) (lf 139104396091565)) (node (node (lf 6375596055) (lf 15033475168) (lf 6375596055) (lf 6375596055)) (lf 68723570860085) (lf 121510733373595) (lf 208915598639164))) (node (node (node (lf 873787397950718084) (lf 3391779) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663433) (lf 10201382936) (lf 26940786663433) (lf 26940786663433)) (lf 8412670172895966150788) (lf 53332689952801)) (node (node (lf 1712273) (lf 3293515) (lf 1712273) (lf 1712273)) (node (lf 7449468971) (lf 131956428636256) (lf 7449468971) (lf 7449468971)) (lf 5436465227) (lf 57731273498665)) (node (node (lf 50029859676187) (lf 3424627) (lf 50029859676187) (lf 50029859676187)) (lf 1564823) (lf 119311307415701) (lf 69826572574799)) (node (node (lf 53328528793625) (lf 10200743943) (lf 53328528793625) (lf 53328528793625)) (lf 139100905971885) (lf 68725718605901) (lf 1720444884026638398))) (node (node (node (lf 1237127) (lf 3522861) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123428) (lf 11275321384) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14027366537) (lf 141302345474209)) (node (node (lf 46732801122323) (lf 3424599) (lf 46732801122323) (lf 46732801122323)) (node (lf 26941189365801) (lf 16912449656) (lf 26941189365801) (lf 26941189365801)) (lf 16040714443) (lf 7315677259)) (node (node (lf 981871590655615122) (lf 3416479) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416524441) (lf 12617996332616565440534) (lf 13577312605488510795824)) (node (node (lf 6644080675) (lf 15301640199) (lf 6644080675) (lf 6644080675)) (lf 12819325103) (lf 123709890977949) (lf 3416479))) (node (node (node (lf 1679505) (lf 3506485) (lf 1679505) (lf 1679505)) (node (lf 95669055742114) (lf 125356808634426) (lf 95669055742114) (lf 95669055742114)) (lf 12175256455500821782594) (lf 1876069)) (node (node (lf 7822122132367603810436) (lf 3342687) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959857203) (lf 15101206733) (lf 7315693645)) (node (node (lf 12684861595) (lf 1187973) (lf 12684861595) (lf 12684861595)) (lf 11584834533905444192282) (lf 15101272217) (lf 9445818463007429755056)) (node (node (lf 55528894341157) (lf 12080021521) (lf 55528894341157) (lf 55528894341157)) (lf 1441184869865881632) (lf 9298167940976408625308) (lf 3211535)))) (node (node (node (node (lf 548883) (lf 3195163) (lf 548883) (lf 548883)) (node (lf 56628003266595) (lf 16912449553) (lf 56628003266595) (lf 56628003266595)) (lf 11953868503918561476612) (lf 123710025195727)) (node (node (lf 1433759) (lf 3490115) (lf 1433759) (lf 1433759)) (node (lf 15906250925) (lf 983126) (lf 15906250925) (lf 15906250925)) (lf 14027432139) (lf 129757741613220)) (node (node (lf 84628054252200188107210760) (lf 3457387) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103916265447589) (lf 46734814781461) (lf 1135039063399366828)) (node (node (lf 10805829783) (lf 1089638) (lf 10805829783) (lf 10805829783)) (lf 4094074909) (lf 122060556427418) (lf 141304224653501))) (node (node (node (lf 303109) (lf 3309861) (lf 303109) (lf 303109)) (node (lf 57727649128485) (lf 10201579544) (lf 57727649128485) (lf 57727649128485)) (lf 56630687883331) (lf 12986944728738600517664)) (node (node (lf 3422724115) (lf 3211601) (lf 3422724115) (lf 3422724115)) (node (lf 91277957943850287122169894) (lf 15301656676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 5302214727) (lf 66528037642341)) (node (node (lf 10404224882845128286226) (lf 3252619) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825639465) (lf 120960776315028) (lf 7449927727)) (node (node (lf 6509830173) (lf 12080021511) (lf 6509830173) (lf 6509830173)) (lf 1135011022429913244) (lf 53332555767837) (lf 17249042656))) (node (node (node (lf 9740061023700435124228) (lf 3244337) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8560118009301034107016) (lf 119858847760436) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1044953874766020804) (lf 9445746397716005126304)) (node (node (lf 46732801187861) (lf 3359067) (lf 46732801187861) (lf 46732801187861)) (lf 62125695672361) (lf 8781650092566125297862) (lf 7449894955)) (node (node (lf 1946378261) (lf 3539325) (lf 1946378261) (lf 1946378261)) (lf 34638710399027) (lf 48934106603545) (lf 141303419363561)) (node (node (lf 87650737709102135901454371) (lf 16107044871) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228358193) (lf 139103053766861) (lf 3547567))) (node (node (node (lf 1679517) (lf 3440955) (lf 1679517) (lf 1679517)) (node (lf 3020251173) (lf 138550948364346) (lf 3020251173) (lf 3020251173)) (lf 120410416439491) (lf 59930430971973)) (node (node (lf 47830836387863) (lf 3490145) (lf 47830836387863) (lf 47830836387863)) (lf 3959840787) (lf 5839167571) (lf 68727060930661)) (node (node (lf 14832378013) (lf 11275378728) (lf 14832378013) (lf 14832378013)) (lf 104466222637226) (lf 52233044189211) (lf 203416228479026)) (node (node (lf 99517145063587) (lf 14227767313) (lf 99517145063587) (lf 99517145063587)) (lf 5570601027) (lf 69825498701915) (lf 3326223)))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 92369177608216) (lf 11745435815) (lf 11745435815)) (lf 15369543875) (lf 123160269275294)) (node (node (lf 1187857) (lf 3342661) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486564) (lf 125358956118106) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027432133) (lf 13208364209916567371846)) (node (node (lf 101715631349909) (lf 3285391) (lf 101715631349909) (lf 101715631349909)) (lf 103366442524820) (lf 51132995510293) (lf 1957999)) (node (node (lf 12819095707) (lf 1089656) (lf 12819095707) (lf 12819095707)) (lf 68723570810925) (lf 1810525) (lf 140754468700348))) (node (node (node (lf 1351813) (lf 3309863) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678565896) (lf 11274993704) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13893165251) (lf 123710025212121)) (node (node (lf 3422773267) (lf 3375445) (lf 3422773267) (lf 3422773267)) (node (lf 16040468655) (lf 15301853284) (lf 16040468655) (lf 16040468655)) (lf 7449731143) (lf 13282196226605860028456)) (node (node (lf 120407194837147) (lf 3449251) (lf 120407194837147) (lf 120407194837147)) (lf 66524279119913) (lf 52232775721043) (lf 69826438291503)) (node (node (lf 123705863938201) (lf 14227767303) (lf 123705863938201) (lf 123705863938201)) (lf 4228341807) (lf 68725718556701) (lf 3195139))) (node (node (node (lf 368657) (lf 3195187) (lf 368657) (lf 368657)) (node (lf 3959791659) (lf 131953475846196) (lf 3959791659) (lf 3959791659)) (lf 1044953874766020744) (lf 827491)) (node (node (lf 117108257235091) (lf 3539291) (lf 117108257235091) (lf 117108257235091)) (lf 97318524526761) (lf 62128917192783) (lf 1630362445313294378)) (node (node (lf 4093911069) (lf 3441023) (lf 4093911069) (lf 4093911069)) (lf 33539064487963) (lf 66526963769429) (lf 132507057660081)) (node (node (lf 93469629776035) (lf 16912449543) (lf 93469629776035) (lf 93469629776035)) (lf 4228259873) (lf 123709890928797) (lf 3227913))) (node (node (node (lf 385041) (lf 3277117) (lf 385041) (lf 385041)) (node (lf 4094042157) (lf 123159530176596) (lf 4094042157) (lf 4094042157)) (lf 1679437) (lf 13134568226422340206660)) (node (node (lf 10268893331) (lf 3424613) (lf 10268893331) (lf 10268893331)) (lf 31339638579237) (lf 50033618214979) (lf 68727060930605)) (node (node (lf 1302559) (lf 12483338298) (lf 1302559) (lf 1302559)) (lf 104466155389082) (lf 52232909905995) (lf 206716306915384)) (node (node (lf 125906229436579) (lf 14630469649) (lf 125906229436579) (lf 125906229436579)) (lf 6644359235) (lf 53332690001951) (lf 3277077)))) (node (node (node (node (lf 1597575) (lf 3178785) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 10201251864) (lf 26940786663461) (lf 26940786663461)) (lf 14295867589) (lf 53332690051153)) (node (node (lf 663569) (lf 3342663) (lf 663569) (lf 663569)) (node (lf 4228259887) (lf 138553095848026) (lf 4228259887) (lf 4228259887)) (lf 15906480325) (lf 13208364209366475784230)) (node (node (lf 7969822186296669536392) (lf 3457393) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819308695) (lf 12544200348022960848916) (lf 7584210991)) (node (node (lf 14966841503) (lf 1089662) (lf 14966841503) (lf 14966841503)) (lf 103916399665309) (lf 53332555816989) (lf 210015244632158))) (node (node (node (lf 188423) (lf 3244331) (lf 188423) (lf 188423)) (node (lf 128105521160357) (lf 11275124776) (lf 128105521160357) (lf 128105521160357)) (lf 15638143175) (lf 141302345490649)) (node (node (lf 1220629) (lf 3490133) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 1032294) (lf 16040452263) (lf 16040452263)) (lf 14966989007) (lf 16175145129)) (node (node (lf 102815008776339) (lf 3187075) (lf 102815008776339) (lf 102815008776339)) (lf 8120639513) (lf 12617996333166656897094) (lf 1974385)) (node (node (lf 1335331) (lf 14630469639) (lf 1335331) (lf 1335331)) (lf 8523341855) (lf 105181121531399715324264476) (lf 3285391))) (node (node (node (lf 630829) (lf 3375413) (lf 630829) (lf 630829)) (node (lf 10994520702001000833058) (lf 116560715481146) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6107537483) (lf 6913024067)) (node (node (lf 117108525703317) (lf 3342685) (lf 117108525703317) (lf 117108525703317)) (lf 797232803100295312) (lf 14027448525) (lf 8389533805)) (node (node (lf 6241624093) (lf 1105925) (lf 6241624093) (lf 6241624093)) (lf 11584834534455804051498) (lf 12691792317210438565912) (lf 9445818464107210014896)) (node (node (lf 55528894275619) (lf 10200743953) (lf 55528894275619) (lf 55528894275619)) (lf 1441185969646010416) (lf 139103053717661) (lf 3260685))) (node (node (node (lf 647215) (lf 3309887) (lf 647215) (lf 647215)) (node (lf 7315365933) (lf 14228062292) (lf 7315365933) (lf 7315365933)) (lf 7315497035) (lf 13134568226422339960868)) (node (node (lf 13745439023113) (lf 3359079) (lf 13745439023113) (lf 13745439023113)) (lf 29140480991253) (lf 6107586627) (lf 139104396091621)) (node (node (lf 6375612447) (lf 1089622) (lf 6375612447) (lf 6375612447)) (lf 4094124061) (lf 12765570287955624935450) (lf 2072701)) (node (node (lf 125906229502117) (lf 15301640209) (lf 125906229502117) (lf 125906229502117)) (lf 13624713411) (lf 69825364451415) (lf 3211543))))) (node (node (node (node (node (lf 286727) (lf 3490073) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 16107315312) (lf 1368103) (lf 1368103)) (lf 55530505150531) (lf 69825364418591)) (node (node (lf 1302663) (lf 3522881) (lf 1302663) (lf 1302663)) (node (lf 15906218155) (lf 15301640278) (lf 15906218155) (lf 15906218155)) (lf 7315497029) (lf 129757943210180)) (node (node (lf 48930482233365) (lf 3359083) (lf 48930482233365) (lf 48930482233365)) (lf 11363446580124630417428) (lf 48933972369429) (lf 139104127590605)) (node (node (lf 6375858207) (lf 15301640197) (lf 6375858207) (lf 6375858207)) (lf 68723570860077) (lf 122610245001371) (lf 1711436585126035516))) (node (node (node (lf 1089541) (lf 3178789) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 131951596797976) (lf 57727649128487) (lf 57727649128487)) (lf 1630279) (lf 53332555800657)) (node (node (lf 1204243) (lf 3342667) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 15033368672) (lf 4228243495) (lf 4228243495)) (lf 5436465223) (lf 66528037642343)) (node (node (lf 50031738724379) (lf 3473779) (lf 50031738724379) (lf 50031738724379)) (lf 1368215) (lf 121510330671253) (lf 69826572574767)) (node (node (lf 6509830175) (lf 10201653272) (lf 6509830175) (lf 6509830175)) (lf 139100905971869) (lf 68725718605853) (lf 1720444884026638398))) (node (node (node (lf 1368199) (lf 3440943) (lf 1368199) (lf 1368199)) (node (lf 8560081976655523119240) (lf 102266661453876) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15638143173) (lf 9445746397716005191888)) (node (node (lf 29139004497941) (lf 3473751) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719401) (lf 1032312) (lf 3288719401) (lf 3288719401)) (lf 14966972615) (lf 7315677227)) (node (node (lf 981886983818403986) (lf 3441021) (lf 981886983818403986) (lf 981886983818403986)) (lf 101716973658265) (lf 1777753) (lf 13577312605488242360368)) (node (node (lf 2886000675) (lf 15301927012) (lf 2886000675) (lf 2886000675)) (lf 12819325087) (lf 121510733455565) (lf 3449251))) (node (node (node (lf 1286277) (lf 3522869) (lf 1286277) (lf 1286277)) (node (lf 102266259726498) (lf 12483084346) (lf 102266259726498) (lf 102266259726498)) (lf 113813212455107) (lf 59930162520133)) (node (node (lf 7822230220957683957892) (lf 3375457) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187619) (lf 16174948557) (lf 7315693613)) (node (node (lf 14832345243) (lf 10200743941) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 123159866671256) (lf 811091)) (node (node (lf 88253503491431971867082756) (lf 12080783412) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1597507) (lf 1826911) (lf 3244303)))) (node (node (node (node (lf 548899) (lf 3244315) (lf 548899) (lf 548899)) (node (lf 10846892702916925472774) (lf 16912621692) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 11953940561512599404548) (lf 123710025195679)) (node (node (lf 1695903) (lf 3178821) (lf 1695903) (lf 1695903)) (node (lf 12684992677) (lf 16912449622) (lf 12684992677) (lf 12684992677)) (lf 13758980293) (lf 1062977070777794724)) (node (node (lf 84628054252200188107194376) (lf 3539307) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103916265447573) (lf 51133264076869) (lf 1080994217999302828)) (node (node (lf 12819112095) (lf 16107044869) (lf 12819112095) (lf 12819112095)) (lf 8389107765) (lf 999920078253801626) (lf 141304224522429))) (node (node (node (lf 565253) (lf 3162407) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582308) (lf 98967321215016) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56630687948871) (lf 12986944728738600452128)) (node (node (lf 5570207763) (lf 3244369) (lf 5570207763) (lf 5570207763)) (node (lf 11879702699) (lf 131956697071716) (lf 11879702699) (lf 11879702699)) (lf 6375989323) (lf 62129454227497)) (node (node (lf 10404368998033204142098) (lf 3375481) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825639449) (lf 118761551593620) (lf 8523735119)) (node (node (lf 6509830169) (lf 12080701492) (lf 6509830169) (lf 6509830169)) (lf 1135011022429847708) (lf 68725987057741) (lf 17248944352))) (node (node (node (lf 11342651529) (lf 3260721) (lf 11342651529) (lf 11342651529)) (node (lf 1400875) (lf 123157382692916) (lf 1400875) (lf 1400875)) (lf 972891882010476680) (lf 9445746397715736690848)) (node (node (lf 83417800140907063963435012) (lf 3391835) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7583703085) (lf 1712209) (lf 1630363545496207434)) (node (node (lf 4093878299) (lf 3359103) (lf 4093878299) (lf 4093878299)) (lf 34638710399019) (lf 66526963769431) (lf 141303419347177)) (node (node (lf 11208532131) (lf 16107233392) (lf 11208532131) (lf 11208532131)) (lf 4228358177) (lf 139103053766813) (lf 3383707))) (node (node (node (lf 1679533) (lf 3506491) (lf 1679533) (lf 1679533)) (node (lf 4094009387) (lf 12483280954) (lf 4094009387) (lf 4094009387)) (lf 113263389532354) (lf 59930430971941)) (node (node (lf 47830836371475) (lf 3514795) (lf 47830836371475) (lf 47830836371475)) (lf 11289668610479358230546) (lf 6107603027) (lf 62129722662989)) (node (node (lf 12684861589) (lf 12080021509) (lf 12684861589) (lf 12684861589)) (lf 104466222637210) (lf 51133398278219) (lf 66527500640313)) (node (node (lf 125905424130211) (lf 14228267092) (lf 125905424130211) (lf 125905424130211)) (lf 6644342851) (lf 53332690034719) (lf 3178773)))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 1597573) (lf 1597573)) (node (lf 11745419427) (lf 98966247473176) (lf 11745419427) (lf 11745419427)) (lf 117111747289283) (lf 122610177917086)) (node (node (lf 139273) (lf 3162439) (lf 139273) (lf 139273)) (node (lf 1433647) (lf 14630568026) (lf 1433647) (lf 1433647)) (lf 14832771277) (lf 13208364209916567371814)) (node (node (lf 6789122479188201341064) (lf 3375473) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101167217803412) (lf 12544200349672429731908) (lf 7584211047)) (node (node (lf 14966579355) (lf 16912449541) (lf 14966579355) (lf 14966579355)) (lf 68723570810909) (lf 53332555817045) (lf 139104060407996))) (node (node (node (lf 1613957) (lf 3457321) (lf 1613957) (lf 1613957)) (node (lf 128104447402149) (lf 119858042454056) (lf 128104447402149) (lf 128104447402149)) (lf 113263053914246) (lf 123710025212113)) (node (node (lf 10403094675) (lf 3391829) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 16107044966) (lf 12819226795) (lf 12819226795)) (lf 7449862223) (lf 16175145189)) (node (node (lf 102814874558611) (lf 3473785) (lf 102814874558611) (lf 102814874558611)) (lf 66524279119897) (lf 52232775721031) (lf 16108085454)) (node (node (lf 725166411895472272) (lf 14228185172) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228341791) (lf 105180088500219139439820828) (lf 3219847))) (node (node (node (lf 630801) (lf 3227955) (lf 630801) (lf 630801)) (node (lf 3154468899) (lf 12080578612) (lf 3154468899) (lf 3154468899)) (lf 1044953874766004360) (lf 6778806339)) (node (node (lf 117108525670547) (lf 3178845) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849709) (lf 62128917192781) (lf 1630363544824922154)) (node (node (lf 6241394717) (lf 3473791) (lf 6241394717) (lf 6241394717)) (lf 33539064422427) (lf 53332287332377) (lf 141303419314385)) (node (node (lf 1351717) (lf 16912539772) (lf 1351717) (lf 1351717)) (lf 4094107697) (lf 139103322218701) (lf 3178765))) (node (node (node (lf 647185) (lf 3309885) (lf 647185) (lf 647185)) (node (lf 7315267629) (lf 125358553464916) (lf 7315267629) (lf 7315267629)) (lf 5436448843) (lf 13134568226422340206628)) (node (node (lf 10671562903) (lf 3457381) (lf 10671562903) (lf 10671562903)) (lf 31339638579221) (lf 6107619411) (lf 68726792429645)) (node (node (lf 2214846491) (lf 14227767301) (lf 2214846491) (lf 2214846491)) (lf 1548349) (lf 50033349713947) (lf 1693419987324829752)) (node (node (lf 99517413531813) (lf 14630920282) (lf 99517413531813) (lf 99517413531813)) (lf 6644392003) (lf 69825498701903) (lf 3293461)))) (node (node (node (node (lf 1335443) (lf 3211553) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 119856968712216) (lf 31338833174565) (lf 31338833174565)) (lf 15369609413) (lf 53332690051105)) (node (node (lf 1187977) (lf 3162443) (lf 1187977) (lf 1187977)) (node (lf 7449485359) (lf 14630764634) (lf 7449485359) (lf 7449485359)) (lf 15906611405) (lf 1908841)) (node (node (lf 7969822190145161576584) (lf 3482023) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1564857) (lf 12544200349672429617172) (lf 69826572574823)) (node (node (lf 8191210140627843104918) (lf 1187847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021045) (lf 51133398294605) (lf 210015244632126))) (node (node (node (lf 319495) (lf 3309867) (lf 319495) (lf 319495)) (node (lf 128104447385737) (lf 131952670539816) (lf 128104447385737) (lf 128104447385737)) (lf 14564253833) (lf 141302345490641)) (node (node (lf 29138736029715) (lf 3539285) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040583343) (lf 16107110512) (lf 16040583343) (lf 16040583343)) (lf 16040730831) (lf 131957033566376)) (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (lf 66524279021593) (lf 12617996333166656897046) (lf 62129722499121)) (node (node (lf 2617548835) (lf 14630838362) (lf 2617548835) (lf 2617548835)) (lf 69823216705583) (lf 123709890978005) (lf 3293443))) (node (node (node (lf 9887797121271134814212) (lf 3391797) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082665643) (lf 12482953274) (lf 102816082665643) (lf 102816082665643)) (lf 5302214723) (lf 6913024035)) (node (node (lf 117110136316053) (lf 3162463) (lf 117110136316053) (lf 117110136316053)) (lf 1080961229026328720) (lf 15101206735) (lf 7584194637)) (node (node (lf 85837127663781805736280084) (lf 1089543) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11584834534455804051482) (lf 15101272277) (lf 8892402629997261095088)) (node (node (lf 29140078370853) (lf 10201735192) (lf 29140078370853) (lf 29140078370853)) (lf 1441185969646010400) (lf 8265136760400524181660) (lf 3293453))) (node (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 90673421238059478307651620) (lf 138552693194836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5436448837) (lf 130307766132933)) (node (node (lf 18143619768329) (lf 3408231) (lf 18143619768329) (lf 18143619768329)) (lf 31339638464533) (lf 6107586579) (lf 132507057823949)) (node (node (lf 4228112411) (lf 14630469637) (lf 4228112411) (lf 4228112411)) (lf 8389107771) (lf 12765561280206010400794) (lf 68726792364093)) (node (node (lf 6641602578041397330052) (lf 15302008932) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13624729795) (lf 52232909938719) (lf 3227927))))))
set_option maxRecDepth 524288 in
private def p2463257 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x241c49086cf0aea1db23e4c8370f9224dc3b9486790ce30dc3b94c5b86621dd262ccb210ee1315e2a58bba98ab1f14474862c98a72554628cbdd0ee122f62a588bd1775313e2e98c4d884214ca625cc470ef531263718986988f2e1c49848bd917a1dcc3e58938988b1f3c621c8c10a7931063c08c1796f22502601cc0517c72d6429e4b9b926a23125b9c95111812c3e587879c964f2d24478487b90f6262a1eac993067a0f5243dcb6d130d1de63f4891510f50f56601897b1316266c4c9802d005600a41ea896f0eea24bc49889390f9e1f143e5894f10be23cc403830706162d8c087876906ee0f3c1c78973035e1e7c4cb89830e3e2c9c3d4898e87ab266c4c9898b12c200ac01480270eea24c449c87c50f9622dc4038bbb021e25dc0d7898317c62dcc4c3877907aa265c2e98b9a87ab1dd460b81a112661f1c48d89310f8a250c49787cf129e1e143c185951882263c38f8b7f0f3a0f542f38747099e19323bcc99313162dcc4c380290056266c3ba89390f96201c08781af1306310c4cb87a90ef2263c4b58b7f068207ec1dc8313073e25ca621c99313361dd460b89310f8a250c3be878318821eaa60bc3cf182d31065b989870eea24dc3e48837125e1f3c4a7802d00521b6461f896b046a0f545aa4c3f83f630f635c868896172c2c46c47798f521de4359898e98730e9c1d28c3898771b743c14b5d89d22d723bcc33d005a00ac0148779126e24e43e487cb106e201c11a810f05a206bc4c787a913052fd62548bf498731c0c0384c378f9a24ea46fc93d11bd2eae017802b1755239647287ed80fe1f0c3f64c358e52262a619c38506bd30c6610879c964f2584017802d004e2c9c3c9879502ce1b6424f80710cf61c244c34c2f8f9e253c616c7190f392fee5fd851e985722dc4a288e898531dac28d4c03980625ea613c6ff00e130965c1877298471ccc3ce4c2196f223c260fc38f061630543c24bf797ee0c2a60ec8f10cf12db6017802d16d9306e37e8c1988421a1a60bcb830ee12fbe3818bee982b2bb44304c1395da22e2608c71f181f194c34a4c0d8ca61a62605c65b0d2d3026329871f0d421a5a603c7e50e6201fa602c5f30f41300e2a9899298031e745ffcb7911cd2ff615d809297f722e43198bf98f8e23aa587cb0f129d2fde5f9888297eb12ac3ce4bf3928a217a5edcbdb0f392fc64a288f297df1c140384bed821e24e45f5c8ef100d2fa6573871f16f92f9e5ab879e97cb1c7c3cf4be38d3e1a8c355898715ba25aa5f0c7290d392f7e20e852897bb1f1c4994bdb96f62b9a5ecc849101724f44054bd7926624d44424bd58e5e1e7a5e9c07f025e1f945e8c93f10192f3e37686a116892f065e0885c979317cc5e44bcd8be62f2e394879c97931dd45bd87a0978f14f425a879c978b1c943ce4bc3925e17f45e0c7cf129e1e825dfc39f06dd2ef6188868c977700bc0158bb4964f25840138b269773196c49b8b1d0d2d2ede2118070976b13b428d4bb386fe1e125d8c7c9106d2e6e3ca8791074a0e9c5cd4baf882e14a25d6c70900e12eae2d5851e97531f3c4a7879c974f1dec5d2c785174724c45d0c94512852e7e5bc885c969f00bc0158b4e973b17b43d04b6b96d620da5cdc70700e12e665c98302972f16fc2c64b958f9a219a5c8cb91116d2e4e42f8b918f8a24c43ba4b8f9262251442f8306971b1f2c45e4b8b8cf22e2628d88f791ee247c45d4b87928a22da5c2c77b170724bc5c0c7cf129e2d525bfc71f0ef62df63cf8b7b925e2de64a8894e96e7194c5b94b778d2a2dd65a4892e96e700bc016867916421dda5b8c933126a246a5b7c59b0f092db6329867896d7247c49b4b278f2a0dcc3c985d9093e2c9a5b4c94f0f9e2d9e4978774906724b44194b6586ba21a63e7886896c70b945b0c02d00560c1a5afc6b716bb108422b4b5b885e14f425b869496b323145abc93512a9226e496889a96ab1ca43cf4b5389ee17ec217853c96a3109c34a4b4f89de146a58fcb1f10bd2d36217865b0e561a525a5c2e5070a0c0a5a4c95111f92d1e24d8070968b194c33b4b438de61bd402f4b2389222c8a5a0c29904b92cfe1f5847908ca103c59ec89f127a223a59dc68b0d12127438080709673195436d86d0966f22dc479851b0cf202f459ac1d706312cce32a86e30d9d2cc632a86e315ea1b3c597c941165b25444834b2b8caa1b5a594c493164f0a1c0384b258e2e2a8a591c4930f212c864798b1f928a24c258ec91f12052bce5798010963702f428c4b1983ae1a3258bc1410b192c5621384cc96271f2447b4b118a7e14644608b0f8f9e22d257ec01103ca2bf2586c5cd00e12c2e49f881e96131f94583c05f0f6e1f62582c7170d2d2c0e3d880109603033457fc01115fb017c3d8893d0fad2bee356867695f31f8c49e88aa95ef1bb457ac38f0f0511b621a846d08012bce03f87b5127e1f92578c7e500fd2bbe3c08aed8f8e251a575c92112a224ba574c345023d2b9e353877295cb1ab43b94ae381be14ba570cacd0ee92b7e353877095bb108456dc1fb0d152b6652986a714a92b5e53c86a714f52b56210852895a72b4c5588ab90d422afa569cad3155a1a9c5574ad38d461ab455b4ad1950e153c5504acd959a2b3c538854f14e92b3e2aa854b15092b3653e8a8d0a922a9a565c033016e058c0a1808100e1) (q (ReplayFast.packedGroup 6 0x255464cc93512012e465c8851898cb15640658c650eed24864668921129e15e43b686cb0f391ece2ac8c988c6b27bc2f38595010a02044f98a130c2a185c31a85c30b061ecc5078a0b0a96333c3ba892f12621f3c3e2894f12861e843c283b307720ddc66bc36f13d533561bc835e99a71f3c490876c99a3230c4a2892298ab315445b4ccf8142027c195833d023e277a666c33d035e1dd43168bf997f224ca665c3b30f4133261bb8784998f078c1854cc5880632f2660c549019632b445b87c511d22c460d7862c8f6703a44f789f309da179c2ca80a1013e33044f38a0b0a9614fc58888c1017a032c3e789df125e1ecc0904cc19982282c07489f309da152c29f88c10f9e22d428b840319760084052809f010a268c21b844e99871a7c22b4cbb8142027c04089a3197603e2660c0e913e602f4505854b162313b45884cbf96e624ba65ec427089d32ee1a18120863b046418e812099730b443a14cb789da145a659c3770f2d32b62768518993f06943184c5998b219da64ecb210ced2bae3b68aeb0eed326e2e1879499330cf43ba4c9387722e725c4cb9306152cde4ad888787be1f363e6888695db1ca434a48f38e3221ce2f9879c900f2e2433d47d78a4632523e5c21d0e85148e57688f481ff151c07f87c51262148a3e3c6a30ee11ef634f87708f6f1ca434b452383ae028c04f852313c61dc434f824d0f670cac3ba45238d621dc21a8c5950a6103fe4a187b713c6282c59b8c9301fe0d444ef81e313ce0ddc2a386b106561ddc49987c7110a3254507839f13d632641ef83b914250d460f1834313cd03fe59b80ff0ac6277a07fc7b713c6078c4f381d70632282c2a387b713c61ac4649832b0eee24e43e58807166e02f407f8c99021d03fe3db89e303c6279c64989f314162cdc2a386b106561ddc49c87cb100e02f464d80eb01b2148c49987c711d622140ed81e11286248c47988cf0caa267c4b08095045603fc2af89fb193e0f8c4398351141e32743b687d709eb13e458143518a06267c4b080950efa32b4316863102ba120402f87d70fba1ecc3de87b110ea236c00883990b7613d41a884630b0132b62f98a1290e70ecc4cf8961012a0214040806500c20d344f582ef10a621643d987bd0fae21cc3dd801107ce11bc64e839902ba0dbc31681451947179c2c44c9d8caa1b8c1c986750f02121402f4c9b8656151c0848c998abe06bc4fd4c938f6e278c0f189e703ae0c4c59b8a0b0f6e278c2a386b103ae078c4f38c9913be324c0eb8ca29933037c18b4c938abe27ea59bca0b13e61edc4f186b103c6279c0ed81e1124623cc45b81d70a8e01844b289ef09da328465689fb166e326418b8313017a0ddc28c856513be039419f80a70eee24cc49c87c70f9622144038c9c966f22dc3db89e303c2076c0f189e713e623cc50586b113de328432a84ed03ae151c4cf8961012a0214032806112ca0d0c4ef8c930b2a32cc18c8b3701ca102401080a7016e004423787b10f661f5c02f85a30b2227da649cca1193614642048c929967075c45b88f312861edc4f181e103b6078c4f38a0b0d6227cc32a892313de13b46508cad065632cc507839f13d61db417683770686277c2a3877712721f2c40389330f8e22144fd8595193a324433a8a070db232d63d48790993b076c0f0899f12c20254204851500221ec43d987d700be06a464e4cb38a8e27ec4f78ca109da19544cf8961012a01844b286e30cea10242b289df192614642da805f0fae1ecc3d88011014e039418c8cb186ee3252656c9ef09da075c2a386190ace32b428c80bd195f0d0c18b4cad8caa13b42a3899f12c202542d585ad141e017c3eb87b30f620d0c64c831308120e7c00889eb05da1db2655c9fb195316ac3c04ca78db21e5a652c4f109e62bfa651cc9706ee327a650c6550dca102c33a4c9f867e06bc3bd893312721f1c3e58885100e32761f2822b021d326e32a86750a3e145c37284f119253266276851b192f02f418b4c958dc61e0a649c99f12c2025406080c915fd324632a86db0d5a19d23dbc7b71405321e0d480c702112c2600888310f6b24fc3da4841961201fa3e1c84108ca1f0c453485f84f209cc1f247b78caa321c50386db0e2e1a8447981d70a8e028c04f867514161dc449789330f9e1f1c47e891b0d2e1d0c10381bf04e6090c3db834113cd1ede10d88b710be267c4b080a3013e02543b8892f12661f3c3e388fd12361a5c34a87410e86081c1f4847f04860cac64887b70f6a1f64448801100be103417480c309e60c140ae851899230a6c4cf8831041d321e0eb86550a8e321c5058771125e1f3c47e8a130e52028c04f8697040e1af41234c8f8dae1b4423e8464991b1b8c57a4c8b8d7a1d92644c0c70609321e3518a0a976b032c5da4c8586620b941bc830299071f5c02f4c818ce2146a63fc38f066231f63c28ba30ee931ee3ba86dd18f32bbc4994c7789da31d6065851898e70cdc3ba4c7185d22c0a637cb890ce931b62af89ee96071ecc5814c6b8aca277a634c94318cf1b8c3c04c6592722e3428c4c63871e1e12630c0cb0609317e12a825b0af615e4093812b08c6117457f47a387721e8a44fc93d113d0eb61fe848f08490eae1d6806b075531763ca87930bba2fba61bc49f00e217643894b0d89361092483c5cf161920de3c389410f9e) (ReplayFast.packedGroup 6 0x1e041cb83950b5e017a6cdc5f90f4136660ad83048fbf017c47187de9b2f17f46cac4f70a79364e3b386749b2305c43244d8f8b3629ca3bcc77900fd1ed63da80109b1b29e43948a80912724b44494d8b915a224649f88909b1302dc0b180e69b0f07441024d85809e045a6c1c28304c936060e9836c9aff21cc68387429afb166c3c04d7b809e115a4a1c94512861e0a6bcc28306d935de2f68bca9aeb136c57ccaf900fd35ce1038b049ae317b46974d6f8ab604326b6c4150d0d35ae1618207048535962138d649ad306843184d67849e2ce26b2c4cf089d358e12783749a0b1bb46af48fd9a0a23f26b0c4f714e52ee65dc87709abf1d0c3c18ba11231357620f86869ab725543ce4c2780fe1f8c3e8470d8e02309a385c70b00de1c3244bc93d112d35663578cb89aaf01b4035870e9aab17243ca8d538b1a16241498165164601c26a8c94711d616c43c281550c592f9e30387a092032f9c4804d4f94722a945558a6305a20ee41ee4d4d8bba176c0384d4b8bae17640384d498bda33326a3c5f10c623516253853c9a87152465b4d418d461dcc5ba86989a7f0c5c189816f01c9248e491876c99a307bc3444bfd808e2ff2621c033006e14ba61cc28b07511f8e49e87e2964f0ff423749338d2a2c9c33a4903806605bc5f748c18eda334429e48b7931230e45284825806600dc29841cd940627cc05885c913de13b42e18acd13f6282c4ff899f012a165435186531886159c07d81cd0f8e24c449b892f128a247c4a888b71206230428c869516b61a642a0853d055202a42fa825180fe03c43f489151001073605885c90b86282c4fd89ff0d4627bc0e688c112a224bc67341cd93e6109c05885c90b86165450589fb159a310c2b389ff0d4627bc27680a5013e1f1c65d89310806102c4a28451116e146450980bd141627fc3e38933126a23ac4988945104a10b421780fb0142027c2f9853f0c5618b407480a9034e06b408b81cd068a1afa0e6c653133e02544b0873d0d7a136c4f188ab115a24f449f87b10fc61f643f8801100fe017c067820903ba0b9c12881cc9a7b0b9418148f78a2e23dc33c4c4393fe27bc50986a309da17cc3e38cbb125e100c4a88cbd188534ee168874895df19d447acaef11e932f6052809f197934e635086749a6f1e046098516917324d445c4d35926a23d2699c8c911de25643ce4805926a2012674c6530d4a33a2490c6ed182234243c040ff8d5a03fa2f0c3b30f3d02c631a80a501420184032859513ee02c42f089ef0bbe178c32787a90f1e281c509892114152316052809f1346021422a8457082610da2f0ca0b140617844ff86a3118a174c4fd89f713e6284c2a785e91a631ca4697c7711a5b2dec3ce4d2b99e21e82694c7731a4f24cc49a8955179534963948a0296af1db43ce8b571249346666c879c918b02c468c8a0b0662231268cca0b1a3217844ff8d238d46280a68cca0f0bc227fc2ca8a0b0ee631a6498894518d134565d98ce597461dca66bc7c50ee5203638c879e8bc302c4406806500c2178c31a80a5014217843278d190d6e1eaa406c80d19ae281c35b8ce499af34543c78a0b13ee16545098cd70ba627bc490c92113e5347e3cf8cf196f61dca490c54b12421dc43538a02924317f427b8931126624bc4a2893512a2233c4aa892099af284c05889f700c201944fd85df1a321a7c6788a02924324842bd87a102460ecc1ad8cd69a2b203405889f70c6a0294050806100ca193c2ef8d15140e347c68c4d2183f6279a68ac0a50146345268fc69f14060294050864f13f6284c678c71f19e13476213853c99e3029404f85ed0f3a255449a89010842113c2138cf09a37255c3a3891d923e247268cc421014a027c22b4cbb8ee22d0e6238516918b32ec4f3480d8106021439d40b1816227ca3f3c9310ef51d8e1dc879e816302c450546cb8db61482058c9f7016217f450940ff8db603fc290c6550ced053e3f3807e816314844fb84f70c86151c4cf809512c2165450988c50eea24c4499892f128a24d44a888b71286233c4918955118215e42bd879d0f4214f429f82ab096a060c058807f0fca24fc40687d90d9627bc2e98a0f0ec61e043c28a07029e2d0a365ccad029a04b41ad86cb0ed9231629087bd867a31aa290c9f700c201942ef85631416277c29089fb0a8e16544f984f70bd21ef449a88eb16211ef6052809f118a24cc29e84270f7a114268bcbff0c59345637e876097f306bc3168bf90ef523b647788ec98f7152c63d4b2f965e1b42689c6ed0ce9344636e87429a1f158c0904ccf870a1e1265dc33d199e277c07a80df1975253e2ca8cf88f8b24c43e2894318c518d631a8085010218542df86168f9f1c7c3ce4763814a028c3b1869f0ee624bc49887cf0f8a253c4a1879d0f021c5436c87608ec7029405187629a1b2b94685c6ed18f134265a489409a0f253c682c951122d340e60b87848ec71d943b186d90e2a34063c08cff982e1e7267ec6b3185e1dca67dcc2d129e1f3c4a08cf98dba1e0267bc62d0f0a33d65d088e899e71c5c678c65b0d2933be091857a99db02f467643cf879e18b2666c55b199933b6201852e99d7078c5a24ce983c619e2673c5550ee1339605280a30ec61e2c3af4ce38ec2338636c8674985f30bc4974cdf8aaa2b7a66ec5571621336e065830699b3))) (q (ReplayFast.packedGroup 6 0xefc4204de385ca13dc669892f1bc62b1c6e18a449bc70b9427b8de29b870cd46e14dfb81a21eec3fa481383c20dec1658255102537e60958afe9bc722246f14df78fe61f6a6fac09d013218c24fbc9f7003a006400d88cc9be70cd417284ed0b2e1dd4498892f12722e1c4448b731be323b429e8de59bca18aa6f7c65b155937b62078011112937961fa84a70a32145c062847f1bc937ae17288889bd3375409648138dce204a6f3c6a50dce24b26f2c40f111e225c581865f0865378e4a98dc89bc322244a94ddf85ca2e1c5f98889060e34f432b8659019a03141c08b03190637762d48ddb8816145a6ecc65b1111375e3dc88a297830ee45e0893e9bab2f445784dd386760cc45174dd18eea373e4978dcd96f237261dc87a0927f0de449f4dc79b8e37245498dcb8bfa2a126e4c5ed0be62a0a6e3caab152217a454f4dc5897a131c22a4dc38eea1dcc56886b11472153c51a4dbd89ae135442044418882111c3af4d87956a1ac45224c158e1a01c415ec4230d190ae615c82bd03a9304664a8ab097f31adc3434b7f8d622fe24edc4c7086d1ede32d87b6938f271c4ebc6e31569274e5618abd139f1c5c36749cb832e050a4e3c9bb1569270e32a86e30ce926fe1bf8c949377195433a49b78dba1b8c5574613806a00cc18b46118c26023c30849b38116021c30a49a7833603e22a8c9a70aa126be35786b31561269e4d38a850aa628824d5c52f02e214a24d3c54f0ab628724d1c0df0235268648f854f124d254600f89508aa32a9c5468551145126665278a4b0a9e295a4c0cc150f0525a60368142926b074449a49658d661dca4aec1e31695254606c8945862e0c541478200927f0b9419681e3060524f60d7833907c924d614181fe925b07845a2492b8d4e2dfa494c6a1182100964c88024924f25f4493492592f22492491c9991245247e4c2891e922b265448a4911933a2442482c971120923be4b488ee91c7263447148d993122362469c96d11a5233e4ba88ce919b260446648c992ca2322459c9631165010e01880428073257c01c487f804e21fa157c0351b0d024e1578dbc80a300c4028404b812e012a026c0970099012e01d804a809b00ec026401d803a024a00dc01b0125006600c8092804b273c012492793760092492c9b70049248e4eb8024923f270c012491593a60092488c9db004924164d7802491df269c01248e39396009246cc9c70049234e4d58024919f26cc01248cd937e0092464c9a3004922ce4d08024811302240124087810e0092024c0490049011e02380248087010c01240398072009243fc95d0049022e0458024808b0114012405f90fe017a008c87f00211fe643f87f880ff238c03f47bf91c61efa452c8e31149208e47188228fef238c3fb47dd922a1f723e0c9150f811eee48a87ba909f24544274501925a140240bc92d102d1ee649687b8915324b4482482b925a20aa3ffc92d0ffd1fce49687f28fab24b43ea481b927e206a450c93f1221223649f88d8911724fc450483b927e20ea414c93f10511fc649f87f0903324f440c4879927a21e241cc93d107120be49e882e8ff724f43fd4847926a211a444c9451245122e4a2848a87f325141fc4871928a233a435c94510d5216e4a888cc84ff222413f4189911206220afc88902bd2166444887090132224404484391de210a3f5c8ef0fd51fa647787e890af23bc469485591de2322409c91f10251db6495876c90a724a43b64847924a1db2422c9270ed914064598500891722a424543f991160fe2421c88d07f10bbe42c82ee90372154177481990a60bba40bc85705dd205642d82ee855b211c156427f908a09fa409c84304fd062640d81888fd720640c4415f902e057a3f4c81502bd1f86409815e80ff1fac03f47dd8fd201fa02fc7e100bd1f6e3ed805e8f831f7402f40118f8200423dfc7bf00211eee3dd80108f731ee40084dc18d4e1a7c3558add147d248635089209267194c4994ae195c22a9a632c33718c936fe0168dbe9a83194c6a048b78dfa22da643c32f190d2f8632d8be099d71a946754c5b8a9e316a169c09b05a506c604c81b081a300ac06841e7805a079a0f4c02d03d103ce01e80f281e300f4078420f807e083a218c041086110ce0208432881f00bc2074b3f805e2cfa206c02f0819136604e84d8809700a402544db813a136a026c0290099033e01580ce9b0f0a0c6c34dbd814636f2586c037161910de024843689d7029427540e38066038a072c03301c9039e01980e685bb028c16e42e181460b82171c0a305c506de05081b680a3010c02841bb814206ea5a0c26b168103e602280f885bf028c16f41b9814206e210cc0470431109601b8424840b00d41024201806a0802101c035040507fe01a81fe9b1300cc6c44b27891e2c9a1d6c037075936fe329865d0cbe1ec600881e90f6224f44134dbd85020b7a6ddc1af065e0f7a6dccbdd12aa20322f0c7190bc136de683879e897f1d7425f87649b6b013c22a490d923e24326d9c5e70c9136c602781209b5f2da44394dad985e1dd26d5c30310c324d44304d9d89ee2f8a484c6d112621f964a289088fb33684397807f0fca24fc3ec8d9d0dd61ba402f4da9883e1a3a4a1c775128624c26d3c19706dd369627b8a708fc71f8c03f4da3850e09926d0c5b11b3f0e5c3c24d9d8f06) (q (ReplayFast.packedGroup 6 0x1dd44988b871722147c71c840b190539f63f1814f15e2320c72084051cea1ee26efcbf317e2155417281e30d6238f46ef4e7b8eea24c45f98e6510d60b943c9879106ee16541af835d1c9e39d627980c51721101627884050a2d0e061c08e750be6179c2b48e6907720de43cf8e7b1cfa219c5464e7d93e639b273dc3b906f20e0473a85f31cfa34f45ca8bf31276220c1ef86231cf539f62b483811cea17e42fb85f3077239a43cf834b0f261e442e78c390a062b340f1871506f20ee473e8b9517e624ec4418775156238743aec6b70eb939f61bc83b905ca15a47328305018a39f4436888506be0d741ef812f054a026440887dd0e52272273ecbdd1cf71dd45464e798a2e39de201868c9ceb15a47348dc89ce72fd43154e718aaa1dd2734c95510c239941728b6112b61f344a9886b17ba0ee41bc884f07ba0d7c1ae8d3d060a08b40e080c519ce04bc4e88e69101d0e06172856913c226a4520855507720de41c087750f3e1e8449885f90bee2fcc4358e65060a0d7c1ae80c51c9d39be2a48cac9cdb39b45438709120e354a736c9890dfa1c644c84e6b8e322aba734c7b908b713c4330884687ff13041ff846e8703256c3e6895310d625544308379077226a44b589e10ad234f4427838108b53756276853e909f0de4245c1a707bd0e061c082e504da0ee41ae445b92aa2184732895b0f9a254c43582e507720de46ea83dd06be0d7469e830500fa02ac0e0812f101e204441587b9109e1f040f4840905a616a422d86ef09ae122a733c4ed108d399617283831c1703341824dd592b61f344a9886b12aa218417283b906f20d7c1ae830507ba02ac09782991ba935564608d551c162b22731c01d0032011a730c305029a0d7a72fc6d108fa1b5a705cac5148615a47054e4b884214c2705c335077238246028a8e9aab0d2c6aa899d14262a042e487950f22354c1498e4b075135566aa8e0a9cbb1bbc26b87409caf195437286d09bff19543988dfe9c1728cc7058e558be629c2726c93112762fcc43587cd05ca0ee41bc8e4c9aab395419685c90f2a1e4414988250696395c6e485e71aaa16342c48065010a2b2c72dcb270a61219e0f186b110ce34f272cc1e30cf9395e2b48e089cab17243ca837705ca290472a89551ba6394a72ac5c9104a278c6a985e71b91394e4308bdd060a1dd405e8e518a8e14b2704c95b0f9a254c435895510c20b941dc83791c11393e1528bd29c9b0c141af83dd1b760f7c055814b058e03443f9814e9aa71e546a987909c170b942b483b906f20cb470587a09c9705940b785910a6239262618b269c8f21644ad4e4595461c7c5524e438806146a720c5ad0b522c1a71fc3351c330b9470c4e3d860e1d9c28686789c771cc43cf43f783b2077c65242c5884e24a213fc12b02520fdc4a9887112b6317c331845d08c21b143da8b0319062bc41c081df058a09fa71cc4f109e62c0a63ac55718e938de27f87b89a570ee419d8d2a9c47388c3b94e3587821e82719ca0113922102718c88f081933b65f88bf30cf233b41834e2f8cc213f44444e2d841608245794e2b8fc6223a714cd2d0ee5389e6e98774843b08743db4e25990a388e11683dc9c430cd43ba4e1f8dfa1d6a70eca411c1a2afa70dc2d107b938661c08e1783be0c0a70ac2d10e8d37ce44f8c829bcb1e746168dc38e522ada460cdc3118237926f8c54909da25544ac88b9173637c44234de58cca371c5668de5158e2aac4cd89d9148a2a445408a9f1be6296a6f2cacd1b8e37945468a3514960cd46e84de5959a371c6f28a2f14ae37244aa8bdd06761dd26f2cdc7159a0b9470a84f71bca2d5c5514e1585ca29cc2768b57152d379617286651b9213dc4aa895911722e6c5ee884711da14f40208e150eea0cd4519896b1bc93116622892e9c2b01044c98a7d1bcb165c6f24e138f762002708cc051b76383e3e6895a9c1b0b4419683dc9c1725544a9895b10c221ac3e68e09860a0d7c6dd83df029602ac0bb812f01a21fcc4074b578cb61ca45ab48c19b86371c4608aa914b22b145478a4315920cd42a78dd0918323045e4ca5b149e295c4cc8a4b1ba60ee45e44e038e52294a460c8c1158e2a4454f84f705ca291419a8aab0a9e1dd449888890cb62af260dc89d086523066e388c1151a28d419a8c1b12aa2f743b986ab1511306e3ce8729151123066e388c11836196c51e4c1b9b8e23046e4895517ba380c55383350ee6259434f8c1b1549380e4aa8bdd1c060cd4703c54f0ee9380e32d8ab891830b947018a39148228dc2a784f71182222449889530ee21e743488a3c9c070b94701888909ee2a4c54d854f066a1dd44978b791c0b1e743948a969c0724c44a98de3066a1dd43b9854f1c031aac5514de38f3a373e3948ab89b87371c6f18a51156a2ac451d8dcf1b85378e6e38de3151a2a4451a897b13e226e452583350d62370c0f182e5126224bc5f88bf316f20c0c3d0879d07060e041e083bf0caa1cbc6ffc67715e21b945834de39b8e378c52d8a2f149e25bc4d689e514ae29344cc86b109ee19543b88d71126224bc438888916e62de417582ed0a7a14fc3d084b503060efc1ad814f0b020fc43dc4de39b8e0b9432a8de3153e25fc4de89f5146e2a6c0f183350d62370c498892f17e22fcc5bc867706061e843ce872f0dca1b9c1c18dfd8782) (ReplayFast.packedGroup 6 0xe0475e83b915260b941c28aa715c23b2c6678e5110ba21a47644ecb92822de46e387a09ca30e141728305017a333c2ca8ecb1ca21dd2765c931125e21ac764cb7906be15b43d04ae194ea1684667894717ba2b8275ec00907020ee4762897f13ea3af454d87750a9e2a0a763c16d02413b162cd85ed199e3b0660b87a0918329e438f8a7a8013002452288c11d7f0cd456348c19182002452283811d173a2c5634eab830e17c45784ea98ca61a9433c4e8b95020b941c28867156a3aa41c28867156a2a0466785951d160e145408867156a0b947554bd38d8e2222004c8c10ad20e040048a3907720cb44fc898313820b941c28b65128e2504430886916f20c141af879f0f422f540a680ab0e6206045e94eb197a204ba5b2c2e5070a333c3c1848916ca3ab40a8815b06be0c14430886c9d5b16dc3e088da9d53251c4308bdd060a1dd405e85471d5d3a2e5ca893b1d521dd2280c4890b6e2374375805e801323041c083b900123a2c2804ea58036234a280c96b13c20b941c285011d121e844aa895310c22e844358d3d199e0d7413681c10b5e39863ed882b192a07a2004c32d001135be05580d08d9b006c48a40098012140617283851cc103ce2ad8c72801315a417283851d4a251c4a0880510c221a45bc8b61060a0d7c1ae8c050f3e1e8405585f9025e203c3f987ff01a203cc36688470a0200247608099012e35bc5044ea58ad20b941c28ccf0f0616542d78b651d5a3afc3d0895512a62564430886b11da2d84182895d06be2c1c3e080bd01563a9445687f500f605dc06886dd1d86156c7584ec389b618c275fc5f312f6333c30d8ebd1d7e1dd44e84e619b42251c4a0886110d23982760c5f70bf20b941c28ebf128e2504430886916f20c141af835d0f3e02fc7274ebf8bee17e41728385199e1e0c2d78b65160e2bc4398879f12aa254c430886b1d4a0d7a5b2c2e516c937de6fb80d09d7b0b941c28931125e2e845f9886b16f2333c6d0835f0f4216bc2fc8ea49d77148c3c14eb9815213ec29f4eb78be62a3275ac72f0fc53ace210868e9d63151c53e8ab11d5f10842974ead85ca0e1450489ed10ce27f4754877512622fcc755c305017a392a754c54715a9386669e8e191d4f076457f4ea585ca386418287c1015620440974ea3972638fa460c38111822aac5228e9b865a3a6a750c17b0c593a6e2d58ccf128e2f747388ac691830e041dc88c11d353a7e17283851d3e2f544aa895310c22e844358e651c32333c1af85b31d32202c6414e9f85ca0e143ee87e310223a7c66787830b6616d46418b659c3209c45b2885c9d3f0b944a3894110c221a474c835e9d3728e41728385154e0cd474d8931125e2e844358b790f063a761ae86c30f3d3a6e2818ae091830b941c285ab199e25044348b7906be0d743cf87a1054a17dc2fc8e890a0615a456688c09d330b947328305018a04ba460c5ab199e251c43088b905ca0e145d588c1066a27445048af117a23a5c09780cd061214640ec8e909d2f13cc0628518918316ac667894711722eac4a588ed12822de45ee886105ca0e147388d3d1cca386418289d11412076406288c0908b2c744224bc78c0a2f1a74ac4b50a792f8e3028be3184539ce19a82e5070a24c44978ba117e6333c3c18e3f1a7a3994182848903b203146aac50b0fb61ee43308cd291831d7445bc5f71ce51d763f18d5515e10e06460838114b628bc4b889e714b21d7452485c91aa61e543c88a570bce34ac35886b3116e29523aec75d14ad3a3620588409cf7295438f8a529cdb1e543c98709120d1d7652c8a4f145e15541dc875d0d62339c4978b79180a292a729c5550fc62bc47208e911722145c20584091906030c3da475d93ce25c45278a2f14a2374c3ba892f12762de43e6879f0f42301438a85e71cda1e4c3c88377120e0f7414582d10eba2952711c0c90182355664184050f69353e32c86570f69221e2f98dd487032304172838115562aa44c289fb1472221c53a85c90f2a354c55383770bce0cd46e48e5312a9221e51c8aab065a0de41dc8aa71aaa3214443895512b62f743e68e22910f28e45558aa707720cb41bc88671542140c4fc89c106961e7c3d08acd15c2221c49d86fd0f9a353a443c4b706f21dd473d893b02fa221a6aac503172a24ec5704381918235541c08e8d15913a4e7208c751d2313c427987b49d1f1f8c578814f0f72320c72084049d1b290c746833515893a365218569158a28344ea85550eea24c45f983b9180f301c64243819aaa0e044604429819a031464187db16061f54104804b04610e061c084289c2713b45484429948a2b1c50889d913360b942b483350aaa1dd4498893b170e2fcc43587cd1cca38641bc8c85060a07640628e870852213c097835e88530cd42aa877512622fcc1728a1113b2266c1bc83050196031464281d91c3239944978b73076a0edc73e8a910be213b429f853d01e210a47094e87901e20443dc87c10b5210121c0c3811d0e3a2e6e98a409d1317cc51a4e87865a0e02742c719157d3a0e04b809b04693a0614f82a9045d39f62aa877512622e1c73e4c078aaa1dd44978b790f4217dc2fc879f12622fcc732886b170e076401682e51d02077c0168e41180d39ee2b48e7a9d0339d474084f10a2e0fbe1f788889d031eec3dc8811029e04bc15283649cff)))) (q (q (ReplayFast.packedGroup 6 0xcb467e832d077234ac3d0895512b621847124f298142029432746cb83c61b2a793c4d91e4b017c4584f238b0215e409581270b3e2bfa790c6551e3f1b6c33a4f1d8b3e145a70ec3b91e36383c3d04c4f989e0ee438c879f12aa256c5ee87cd12ca387278dc3791c35313e1728619157e2734502833507720de46278f1b0ee624c4497893b17e621ac5bc87cd060a0d7c1ae8bd50f3e0f7c0a98181054a3bba627cabf066a0de44338aaf05ca3c6c3b9893117e60c1478180bd14f6157c6274f1b957e3c663558ab69c4b1f347124f158196146a787c55f1deb16fc56a4e1d86f23872712ce25157d3b4e5628ac1066a2592764c6950ece14f2755c5af0de61e0274cc5b11d170e243c24e87870e39e637a87828f97302437687cb168939de1c387829bbf16546594d55867206bc1f14cf58cbe082434b4bc98dc21d0a004c00917912b861dc8ec88013087457080088fef33d431743f5835e0342004c21d148a28444ec899b15562b1c19a83f515021fdc49880091bbe2ad2004c21d15922aac5228ac707ea1fdc49d87cd12622fcc5c38a810aaa3a8c19a80091dea1bf41bc8c8503ae355473c8e139c262a026aaca1113b2266c30f8e4107be0ed47558a9089a3135c243874087ef075c73b4009843a2aac5228ac70fee24e4476893110d62fcc5c3892f00121ebc540899b05ca0cd41bc8305018a15547698a111d46276464281d91d0e075c37e8d550c5a18ac0d38e79190a07641bc85551da63a8c19a82e509de0fdc74c84d106be0ed473e4d558b5235526fdc6610f710fd610e8a45158e0cd4564837910ce2ad4745893117e60fd41bc82e5148a2b1c19a8305017a371c2e48e4a87eb08745558a45158e2b2428189d913363c3c78a8a9f15220de419a82e50a9e316c27b8931125e334c5f9887116e632141828edd0a7a076475c83f51bf53c561bc833505ca28b45558a9118b624c45f98305017a3c52787c33506f2219c55a82e501e633344988bf3060a02f47874f1781ba3c562b18f0c9e27194c55e4f119dd2392a787c5951c953c362e4852c9e17172456a4eef9dde06c2784c861060934762768d1c9e0f20341c289531e0b2e8461d4f0386663182780c4f90a790b3616686f50e853bfe5cd85449dfb0e1461d4dbd813a36f277dc6f9160d3be6276853c9def0ee44064ef190b6239a706c3791c1939a625d84ea994f3bc42c4421d801208743be87ac84ff1ca451e421d994e25545ee821d14722a9c19a8e010ee50876653821d1dee2904196827e980f13bc5ab427f843a329c77b8a7d141227444c98a4112a621c44aa886105ca39947348c07153613bc2cb88890af209fc2bd4e69994e087477b8a7d148215a47344ef792aa2f743fb8a330aaa389a3fbcacd1c41087665387f714822ae4196895b0f9a255464c886107720de41ee8d3d045a087277ac7af00113b762ce8ef49c9b19545584e0986f236ea3fbcca712aa2f7470480f30a0600247268a370fee396639e87ae8fef256c3e6895310d6255443082e51ba60ee41bc8c8506be0d741ee830504e6049c095829905a603443fb88509c9b329c4aa8bdd12b61f3443083350ee60cd41dc8e2586f23892704cca71c9a140c2b48a41065a3822726c95517ba393462d8a349c9b15a428183351c11329e76e8e4d155228e46e48ca71cb2371a773c66111113966510834b0bce3b9c5544ca78bce371c07d8aa70b921634774852d0a62151c2018c7312622fc465384211541329e19a88670d6239641bb8ca69deb049c2bd4e4d9c9a3722779c72915753bc60cb85909ddf1f744104eed964e1642775c631090218b2774c163016e038a770cee10ee93b9e2b18ee69c9b3adc2f98edd1c9a2a3c2a385e70696371c773c5c90a5214b42c685891dcb058c05b81431d130ff42478ee49c9b3b742f98e8913e23932772c08f08dd36661728d989dc71c6454c4e4d8be626e419a8e210bee17e42818e4c9dbb3b745538dc91b8e28e419a8a7513f227042b48acf1da638844988bf310d60ee43cf8bd506f2393a32bc6590cae122457f4e4f85ca0c141af835d018a06047274edd9dba301c6e44ee1927223b46fa4c078bda26f44fa8a3714e62a6c1dc8c069dbb3b746e44d998706366276ec5f31dba28d276fc489160d3b762f98a710be62a344f885f30ad20ee44dc8c07866a1554710893117e6301a76dc1d9060d3226172838319113b4e19a8775163e3992751c3351d453b3e1e083bf15e13a6e37c892c87030ee4765400980120e0452d8e9b1492293c5178a571da625544a98bdd17422ecc2ca8ecf142e0cfc76bc55b0ee93b3e5278a571d9e28bc69586b11dad3b4e0048ed314b53b661ae836105da04ba76bca511dab158c56a4ed3949e3b3c6e44ed18dd61e0a767c5f314953b367668c929d373a6c52b4ecd92a62e845d94e9b9ba63a6c52b4ecb86fe3b260d783de9d7b279c00c801d0036241274dca4f0b5627944d6896f1ce21554498892f12722e845bc88ed0f0a1e0445b838707123af43cf87a10bf21cc474d4ec58dc6294275ec9e5135a25bc1e083bf1d372bc43748b0680130e040048ae09d171dcc3558abc95c3291475f8a4515c23a2a728c54f15212b8674d8aaa801300241c08ae11ca137366e6894095c30cb45704d8f8b56363a570c00907022b84728ca39146e0ee47624ae18012) (q (ReplayFast.packedGroup 6 0x5c009801511c6196c5bc8963004e1a54808900f001e07240e386d11cbe1b5c66986d9190612b47ea889f004a11942ba8c2d1339403e10d900f202720c41075011854e1e7c4ce500f92c6009c41d8b071eea397a803c037006a401c36c86bb0d1d402e153900aa01b07240df8302a0170a6c1ee50078eea24dc58e891d12621f945f9801700260054471821b12c600c40138035200e00947e187170cb63ddc3a186cf0da21a5c16182c9059e071c103820f048620cc23b8345068220f43ed88ef120a32247ba50098d763e72803c017002a004c7ea86fd1286248a802c6330952136a39fc73f07c9400e019803520030e7c18c4fff92c6257c01386990d2e12d45788b0708163aa433a81db09123a4428b81070a393ff62d087849ff713bc2d085189c2f0e2c70b4ff987160c0c139c27307b93fde2a7838d035a2f5a7fac5ab18c53fce25986949fe30e3c1ee4ea783be3a9a705c38d1c152f5e3ba8bd707bd195e4b1895f004e32dc33e86570cf13fbe3d08bd511c93fb63da8f549fd70e3c7104fe9871e032c2d58fe49fcf3e9c4c24fe5860a21844a38c628f131bb43c44fe38e322ce27f0c6ab13193f7e44787d10096032c2064fdd890a1e027edc0ab025939e61ca8e789fb31dd47ebccbf0a813f5601b80350d721a3a3b6c4db0c6519c6429876d11122e345ca89310a360c1c33887769fa700dc0198fd18b9214c27e7c04d021d21d63e088749f9b2e1c277851b0cd622227e5c54b0ee938760098017002a24942b08e1c9f9316cc3c04fc78dc6250a7e2c3eb08c93a862fa8ea09a171ab468587709f871a9c4c64fc18ac604627dfc7731f7b334c4974fbb8c2625c27dcc6bb0d15213e1db884e9f6f0f046cd4fb58e4a18143d24fb38a9632b27d8c47f090232da7d7cfad07be055c0a98cac9f5b05740ac8cac9f571c942fb879c98a331444a34c7998f21dd27d4c1e507160c0a7d3c017002a004c2ca85ab104a24923e2c7c50ee9199e5d086670f013e9628488889f4714541834667970e222433385169f431ac40f18f9f993a1dca7cec069006200d4124824d05620b7a7cdc71f1abd26064c083049f33048408e818d037139a62298e6908ad3e5e74b81e503ba3e560668f938816102457f4f9199a625027c7c4c30b213e360c881b89f171be41c887888a4307942904f8981be0c52389c06d00d61c4a7c3c37706313e16216842f15e53e0e1d283a700e12d1e3c98791074a0e9c5a34f1589da153478a4f81928e1e0a7bfc3fb086d3df62a68c769ef70a1c1b94f7986de0a141ba4f778e822dc43b94f758542071c12e4f7386de0dcc15b8da29ee307ec3444f6f85a21acc3a34f6d871e0cb40f18f669ed735645f889189ed31e0c3c08393072212047934f679a6a21847b2c6771ec71da41814f618c8e19440c881b69ebf0d0c2a84f5d88f210327adc9fb0036006448f4afd8cb20b9c423493383ba2bf2490c3950df21e0a47ec65905ce22223e5c6ed0ca61a8438f87cb0f3a23f434a8933124223fc64c802f090a2fc45d0891b168a1e0c795874102ba09e402f8bf50c3a22c426c48fd8e3e1f2c3cf88fd0f3a1a8432986ed09663d6c48d89191a6a2f745d08b450cea2db43c0878307d212140ae82791eae3d7c44c84310a6e3d727afc48517ba2244206850f1ebb1dc45044f5780823d5a7adc71f0f961e7425980410f3e23f40c386a10ca61bb479587410fc61fb4455889d1eb619d458989490f02120430e84d89eb712cc1f4847f08623d662f984d88f971c7c35086530dda25544a989571a6a32645d0891d168a19d45b68c090f961e043c18f2b04f206fc242815d0fbe20b457a81e69eaf2c1c7aa48fd8e3e1a8437682a7053a302447e87429eab12cc7a9c18715e13d4605f8f4f85d20c125dbc52d0a5e05cc5db4f4d809e114a582c65b16093d2e35887729e93179c3234f47803600740224f458aca157c50d4f438c02308a433c33510cd3c1e01980370a653c16264873a9d47100c2944e9f8c021e7274ec4ef0af539ce3d4879490d3174c2df8a9c9047208c2808869147d38862ac80cb18e62c7e58f830499fb152c6ea4b658d5a28ea0e2c1c503d121a61dc8f068a03208c0048cfd07723c1c280456d9e0a24c2280c38505ca186455f89cd131e28142b685471c423a8c498892f174221ac5bc87831d3a24c45d08ccf070a1e0c2448bf3066a36646fe86011ce614022b6cabf066a28144c789cd070a0b9430c83b91e8621745ca886916f225341ae835f0f3e333c15281810ada3a7c5b24f43957e0ee419a8385140a27341728305017a3d0c53d8a8b066a399430285fd0a963884498892f10d62de4727879e9e873cdc54c85fd15153d062d285a71bf93cfe5ee87729e7b146c79dcb8d10a531861978c609e7313b45194f378b7e14b2627c6af0d95239647286089047002430c8c4f148228fc6e983b9101a0de4172895512a6256c4308bdd10d61f34642830515ca1dd41ae835f07be0704136814d02ee041c0f481b1104620b279ac8ab09b13cce6488f31984230b2797c403017a146a796c91d0e813cae04e809b0e8d3ca61df8ed38e4e1e7a5d6c7071759389674181e313f918d631a8f289c3b00cc01b89790ba614ca31ac0a1014a18d43284c4f80120cb46278ac11da60ee45eb8f1a989f0cb46278cfd865a33f470e8abe99fb) (ReplayFast.packedGroup 6 0x350434b842d020a32b47fd85a30b3e248c5838c8320062bc4581897505560a947c382ed06b904162ba89890d4a258c4af802701823e1416382ab046604141f1410b8aea26240ed81e112c6257c013820b04422bc43f1810b0192388c2cf8b0681fb26542ba8989002e005400988d31d52102420586a50ca61b2c477897d09ee40444b1895f004e1f1c4988937125e2e1c58e8b7316b6210c4c88697206603f47408cad15e2168c583499192fa15d44c487c7125e2dcc42184f7002e005400988d30d4a194c49b8b1d16b6258c4af80271c5a03ac4b6899c908703b4421465782520edc0c440fd81820324118822f01fa195c421c5ff1ba91b2e2ba8989002e005400988d30d4a194c03390110686245448287c71f42078c4988ea917e61b2a214c5751312005c00a801311a61a943298067202240bc4bc88430686245448287c71f42078c498893717e22fcc8138bb108523aa2421c97d09da15d44c485690c32005c00a801311a61a94329901111de24543e38931126e24bc5f88b8717622c745b98b5b10863bec34b87151d1a03b407590352032076c5a28231045e1b6407e82c305a2195c65689910b6a13a43b087a912453a362ba89892022005c00a801311a61a9448a87c7126e2ec430c856911de3bec819897d0ca62c7434b884309da24bc5b98b5b12761f3449c8beb12622e1c5f88dd520623a340d48fff206b1cd44ce5033859607841174e8d92fa15d44c48017002a004c46986a52022258c4af80270212043406480c10cae0f8c11782ab03b63e1232bc5751312258c4af802705960b1c1158e8d0cad40c6303899c9df7210c4be84ed0aea262400b80150026234c35286530f8e24dc58e892f16e62d6c49d87cd12722fac5d88931170e2fc4808820b041240646ea8efb0346061c086822507c53bee1058209203213b42ba89890d4a258c4af802715e23e1444680c1195a146c0858109081608840d485b91df62d1280cc96312be009c80c484392fa13b42ba8989002e005400988d30d4a194c3e38937163a24bc5b98b5b12622fc449c901112c6257c01385411a821a5407680eb1c5a102442186c10ce9042e2ba898909da146c20486a50ca6258c4af80270216043c07680eb035238b4118823303c20b1c7ff502f8b7e2092365d0270853121c20484291f3a1b2a813c5751312078c5f88bf319d63aa4185830704fa0e348134f8786f225c401980351f0d40b6497902b96f2406a814c3930b4e1e12813c5751312258c013848708123e7464150258c061e8280dc3b916a9406607680eb1f09405e1cb80c70615403e3028c229fd31f2c012496d89ee25b27f0c2c30ebd3e764af802705d20b9c5814067802e0054009891500ce3f840128f9d11a640442ba89890d5a1dec49b891d163a15d44c480370062005c00a8013133a238c38f89291ede109c26784509fc3005c00a8013133a25f447187290aea26248088017002a004c48a8775125e2de449b8b1d0ca61a8c033803700621a54213845109d221cc4c24d73884e35024b6c5fd0a7d01a60d7810880cf00cc01a900f2022005c00a8013122a1a7c3bd8937176224c45f98bf100ce25e403489911ae61af44b64fdf97e62e1c4b1895f004e146c28f876b1c7212247058c829ae71a7c2ba898912c6257c00b8015004e004c0f188e319d63aa420584090d960ba41738b030f7210a4185838b071a1f6a214c5751312102420581e312c6257c01380cb1fbe10a413b82348d9715d44c481e312c6257c01383071c2e032c2144069a022005c00a8013122a1a7c3bd893117e215d44c480690d96234a034c73d2022005c00a8013122a1a7c3bd892f16e624dc58e891d00ce25e40348037006200d44718fe1203203a46b9824305860b7c4ce897d0122023438f8887086e03e43a38985099e15942274d738aea26243298d729fc3005c00980150e7a238c49b8b1d0aea26240348031006a3f8480b82428c2716ac7f4876b18e9019e00b8013002a24542ba89890c262414808877512622e84033901aa0470ef4420406780ce00dc01985d30a613f9e2fe87a080cf005c0098015122a019c4778613120a00dc019898512fa3f9c4918fd3119a17a41a8c35119993f9e808877512622e847f38c6280cf019c4c650219fa6406a0c6c4f70bd214fa033c0150026005c30989050a0615d44c48067006600c43e389311742158c090811d1e0e06342ca81b91c3a407e6318922a03b16ac65b5011a022265280dcc8d124540461958033006a404280cc57513120ca480bc2071812267280ac4ed0a814046198900f862e25c2804c17b02fa1e82803c4c508dd3f8615982de8aeb15d44ca4fd58e2e0b441c78d5e9f772e844414575931a00dc01a85750db21a322bac017002a004c2ba88d31fc23eec3b98937123a3f5401282d10ea93f5600b8015002615d44698fbb1fc200dc01980350d1a1b6437e89230ee624c45d0878315ea0ddc18c89709f770cac19a8fba8eab1c5c3a14575802a004c00b9007120a0cc42ba8755068a23bc2a989268eab00540098017200e241419885750a8e00dc018803520123f5435c824d0eaa115a803c033006a3f0e1a083168aeb005c009801511c600cc01a8775126224dc49787e5163a401c1bb8319120a0e3c1c5838d06f2248c32d900f004a3f0c38b85750d2d403e37e8fd48aeb))) (q (ReplayFast.packedGroup 6 0x1c5438f840319c6281a81bc6531d4619e481b81e313c6231435e87aea07f2dcc5bc899f012a258429e85430d323b2427d84f905521ccc60287b90306053a818d0310c6940ee4ff87c7125e2dcc4988b87010202144fd8615207214b475180fb0f8e24e4476892f16f224c45f88bdd0d46194c4cf8095010602044b080850cea19e436c827b207627dc81e8a0f10e61f2c6a886f7201e1cd4761c05f160e22c457890091d8540f603180650f2e1634565839f1dd140ee3e3892f16e62de449886a30ca6267c04a896109ee3f9c4b68d71111214f415580ed01d6070c7c250398106020404289ef09da14f465e8403075a145c2cb858913ed3a862f9899f012a25843e38931125e24e45ee8ba116f223b46a8878110e6403c60286f90dee1cd47508840a06f279c81ac0df0a5940c6351903120421dc42a589eea0631a8c8188a0f206a24c45d0859518cd40d64978b79014a028432485e717953dfe22a8f7f08ad40c649b8b1d12622fc432980a5013e1ea45038c091252109c65e840308aa19e40df9030a0672e846465031925e2de449b8b1d0cca267c05280a1012a07343d48649140e1afc2f3871f181224a410d87a50d9610bc1dd902f80fe409e41a820ea0431a8c050809f0106020404287730ee20cac2a989df0242037c1988ebca03f0e7c1b650198db61b3a7f5c317062605bc7f550118626400e1cd839d00e13ffe18b83130d121a2c0b7849d1fd70a4c03844b58be61e7429e84b508653b4e14e8ed29fbf1e043c286f30712320a7e9c36f06ea05cc14280709d932d245b98ec89f9b01442284fa790ae25627cec2d112ca3e5e5b887429f1f127c0b980709c6f13f471b4f879ea617645f7899d1f070e843c94de98b0215e40bf81511bd13d4e3ca8791074626727a3cd3510c23d8c33c4f2d89d2157c3234f019e021e14783c61f0c362f5a780c947129a2f743e687750c460f7a77dc79f17aa402414f8af09d2700bc016867c9d1b259c4ee87de9d0319a47b14e7f95ca2c846484e6d9f1e1632731c549019a35946158cac9c47277c00d801d003223ba70ec4d70b5215d26b2c1ad0b5a18b26a9c2cf108135361f48f00968f0ddc1f240ff92622fc407f401380262d1a6a5c0131f0534fe0098f46975b004c5d64bb780262eda695c0131aa531760098e6c9887004c7314c1580263052044c013011126ce00989b2810f004c043404580260112045c0130115011e00980468093004c0244c3780263532386c0130e192fbe0098d4a9677004c69f4b298026317257fc013186d26760098bee920f004c483499580262ca24c8c013167501c60098070931b032c0d78017006a043c74989898fa601324c2cf97195925f6796893692f3154c3b849758bfa1e724b8c56301c5258e7de877092bf0cf40d78bd6926705940a148cd8bfa34b2412c4a91ea51de619583288d97181c1de87a48aeb17cc31543518816102449943498ca608cc013834906a110a62a084b30a7d009e5a2892d004d0d467168af1045e09dc583434984163a0434b417d81da14fc0be810884670784013c1db15fd005e0ee82e7060d0056623851a8027009c00b8015002608cc48a854b124d08ce0098015002e009c49285471885042e2fe8d2a820b12ac26c40fd8df2019e1c88782806f0b2c49e40338d621dea018c5fd1859009e4c68067202215d44c48017002a004c018821b068a0d0448a88ef120a1f1c4988939170e2fcc5f5803312f2032c01a8037060e004c00b801500ce00c41a08905122a0d14477803312f215d44c4901104361f1c4988b8712722fac5f980cb006a00dc7058feb17e21a8c329896312be009c0ee8e7f01fa3f7c33a40fd8aea26244b1802708162c1c3e087d311b6013408781af1f9a16e201bc0cb0aea26244b180270ed6146c20584091f3a1f44641804d0352043a01ac38b03ca0c2a019c017002a004c4938013002e005401a88cd00ce00c41a288ef0066261448a85e9199a165441240358aea262400b80150026019c01889150f8e24c45d0834120422412019c5751312005c00a801300ce00c448a87c712622e841a089050066157c7834033802e005400985950ba6407a018c97d002e005400988d30aea262401b803101fa2614019850309da042c48a87c7126224bc49c8bf116e623b436588ef0ace06bc01a853d1aca18c201ac97d01fa26142f9899c8067004c00b8015124a03f44c2897d11a6019c80885751312258c01389150f8e24c449c893b17e22e845f988ed0f9a04144668fd3124600cc07d8343120a078c675838f0dee1be418583031b420ba46fb4033802e0054009891511a6019c808896312be00cc01a88ef069206bc7d38633063233345d984a906ee17cc2fa893d07be0b1c3bc83c2820b005c00a8013122a261401b80330bd2310c2b1835111dd03f603385751312005c00a80130852233407e8925122a1f1c4988ba1020a24141a48e1d0ac2248c78382218b2a318a082c017002a004c01b8033006a0c6429883770b2a174c3c2892281fb15d44c48017002a004c46986a52022042c07e8b130209042e2ba89890d4a40445d88105926e1dec4ca40fd8aea26244be84f7002e005400988d30d4a194c808896312be009c36588ef01fa078c0f081db12e224543e38931126e24bc49c893b170e21ac58e8b7317d61f345ad88430216) (q (ReplayFast.packedGroup 6 0x18c4fd8083010202144628ebd00c242144ef48c98bee308a030d081068a348c4ff8061210240ec0f788c901aa343a81dd0811a4627fc051809f068a40ea687c0a1013e343a7dcc0df1a430d1c18b48c59a4627fc2108d2313fe231484040619a4627fc20d908100c223160fd8fb880c3348c4ff841b118a14c4294802100c225c2462cd2313fe106c84086bb0d1623142b189df1a42018c4fd9089128e2f7407950898b2a1e02843c3850f054216079908392622e8457a508193c6420450186ab141542065058a0320ff018c4fd89f31426153c3b8907d925e2de45e64d239a46284a83dcb131292319a83cc1d1040141de1cf879690eb21d41cc507596a2113a839c5630a5931466288782a0a3018c82889faa0e300342064f6d871e3db47c04d93970e2fc46c9506f868e158c06f8db09ecb2fc45f98f64a0db156c3e3506b87be0f9414e82d29b27364c28b50698cb206fc33b4b099612083a833c8891185388635686551c41419639a879f054e4152831c4d50e4a3dda830cbf10ce9417e681879e9a4b2fcc1854d239a4a348a82ec27704fa0f9282dc489090618ca13ac27505a5416632a8c589a4741646918a0aa0b3018c4fd8a0b20a624bc5bc905790e627ca054c0a90609415632986968c270cbc309505380c627ec3b890518a9e27ca443c549110d413e3718655192a19dc826c37703ae0c4a825c33b1e9540f64aa8b9b1ba936de38c8db71ab10816126824b039e0812031ca0b00c627bc2af904b14252c6636c8b18a073055c1ef50218b4e16945834fcf8f423a560c1853e978f13b465d406380c615945e34dd18726354e2da8784978f284c8258a0a933f100c28e49618592354a31ac6f5059e1d0a098c667081d018e50589df067a27cc4ef854d0eea24bc2768bc700c502561c886f51285018e4f989df0a9a1dd44978b7316f213b44cf8095142631b403186351c762bc2031c9f313be15340318a0f026216cc2da809512c22c1c6d6c3910dd6250a63bc0cb061531b607686070a7d31ae37a878304ea1d0a5e3c9e714252b2e25b8e9493cf2dcc5bc8bc68c6b267c04a83bb077a2bc20c4c1f5063104c631a89f309da277c2a68063141e02544b08a0b14260cf43d98b91126224bc49d80c101922e1c5d08b790a2e1e143c08bb3090e09f43e08b07102204c40c48a03133e02548078af10f7b0eec39a879e831303b43039009077a062231aca1300c6283c4ef89f30bfa282c81c87b281ff408449840b186fe1e0a032c4a9096e1d02031c9f3014202c4052806514161ea482785e70c92151c5098a070106020404285fd13ee018c07f89fe80cb18d450587bd00ca279c4f940659416284c03280a5014202c432685e70c6a151c37e8dad140d279e05280a1016219343ca8a0b1426179c31a85471596279c1cf8dd113d52b2e50589ff0c6a31ac5658c6c98d7151c5b34acb941618d42a3877509da029405080b10c9a179c31a854716e614fc3ca837712722fac4988bf3170e13b42a3899f012a25842b289df01d6032c63b851b0616005c204835103c61ed40ab87d31f9d0fde16883e480cb02c43c84063814202c4052904f0bce19245098a0707ee27bc2b089df209a24bc5bc85890b1a020c031808500ca2c9c23787190a62008c3cf903d159609941d9878d06d90fde05080b1014a413c2f386491426281c38c83f70db21e34828904d18d54146498892f0fca2de43cf8763076627ac1b6824f0da2196c50143f78e32028405880a50c92151c0418081010a1e5c1bb9051126224bc5c38bf316f21d8c4f5839f1d7a0cc41fb8c6aa0a341443ba877113ce0cec34f8f7113c530a640e81b087ef15640658c2907ee0c2a058c5c3016141461988ae71405413e5098a07209e277c4f985650399413e4f981cd185e41363d98c6ca09707344f94e218db6316239fc73f0c6130a619b8e21019630a2824c27707b9411e3b89045964219e2821c6e30ced41063f980cea07f07ec81dc6bb049940e627785a1126224bc5d0887116f21e0481bc5790d821e72792cf2509b540c645684da81ff1ab407f877095df1bb45774d378b561b7469b502197423bd62d087809db70ddc1854ea19f760f7a697c1410b21338e589894915e932f627b8de11fcd1f3e1738eda85df1eec17741cd9406029404f90371a5e40844978b7916e63bd40e68cbd13de13b429e842708aa1adc3e78a06839b3bd44ff8ce3206216540e689fb1d42283a65ec8c50d6e10845038cbd0e3e3b2277ac0a501420204042854b0a9e27bc4fd90311de9408605280a10102021481c854b0a9e27bc4fd90211deb27fc77a86170162192281cd0370ee134be81b80a50142020c04080850bce17f42f989f713f619242df89ef0a961dc4697892ea06f029404f80850d3e3dfa697cb4916f217cc4fd8081010602142fe89f70142179c05286490b7e27bc276854b0b86283c2ca86050c0e267c04a89610ee232ec4988403170e2e8465e85190f021e140ac848704fa2c1c57887350d360a9c3cf4ce393fe40c44fd85f313fe40c44fd854f0f8e24bc5b98937163a24c45f98b8717e2021404086150d46194c050809f010640ec4ef9039206e14b405e80df1d7a338c074811f0656005c81f8cbd080619e40f1834513c5338e81889fb0a9e1f1c4978b7312622fc43518653014a028c2a18d2f197a) (ReplayFast.packedGroup 6 0x1a8c3588a3c9f1f2acc3588a4280c301847c74fd380c23f4a7f5c0611fd5404603090109f9b01847e64f8780c23e1a7a9c0611ea53ffe0308ffe802701840094d4b80c2352a5d6c06117592ede0308bb69a5701846954c5d80c2317260ac0611829006e030801a8033018400c401d80c2007261bc061186d1c36030870c97df01845f7490380c2240a594c06116512bfe0308afe933b01844ce490780c2241a4cac06113292646030899080a30184028407180c201c27dec4ed1f7a3f2a858c6530d4619d2857c0610b96171c03850ad82d63e22855c33115cd42a62a58770a14f0b9419890a59f7a2b9a84bc34301be425a821c6552085428e1978f50a14301846a58793213f0a4418c46cd80c20074366509d80c207ec7b8868b093a3faa84dca910a96426656f8abc96d33f9c2a98b68a007018480150979f120c5c40fc28f02e60eba3f8c7f1103d030e45588ad115e1f8c583820d01861ee284ac5ab18cd424e0308071120e11ac2c44ea580c20074752509180c2352c37e8d5c9b4f06746d345d180c217442ea8070a11f1e9466c9054a11b171c2c84f9f8d5a3e7a845c0610036006400e88cea11301842108ad50d0e1a2c4d5849f052201c25fec19317f942160b481b6a0ff1b7452a5057833a06542c650538d46294a4fdc6bd13f540ee2af84e90c91300e2768c02a033079c107882f104d3f6e67c8a549f430e4416783dc9f0b3dd441c8c829ebb15fc2bc81811fb53d56027844e9e5f19545754f258b5617cc2a484ed12aa254c4ac88b917362e844768cb7195a14f43c087850aea102c0ac842f0df23c92791c7cb14a93a6e12786d09c671d8c60b80b09c5b071c1074e1796f21d8a69fc88912a61e9a67fccff18cd34e652a871914b5348e147836c9a1f320c41c825c98f3145c63c851c995737340584c798a9a033a62acf910f01310e53281e314612ff605c8142974f018400c8d3e9733194c69c4b7f94a62a8c3098a2495db363c53a85a11525284e248846e941f0eb42c9858902ce126c2f24a0b880633a2422c84519e5281e2ab81af18aa31d2034c0cb065e01a2501c16f076127fe030801b003a006449149fb809e092a042c0610109140610d8500843b0bc410e49eb867627aa290c6e70a411ce6030816300e11cde39b80910e7127ce2778f22846700b41194351805a0d424f7c0411f09208e178882293d7156c5bf49e3807e38b24efc3351f4124b64c58e3290f3195480c48438a9a210a412c32d1c2d2026352892c8977196c576422f8d4a3a6a0e6c09d1049045e0208f54814b0fac7ae40a388a612ec22b40a180c2006c00c801d11c5027e0308bfc810b006c62140838aaa16ac5d3408194fe2b244438a8e80c30184509406383fe1a32030cd2313fe018450586b7140e280c35d81cd1ba62b9c4978b7913d627ca030c085010602040e68ebd1a1e282c04280830102073475e806313f601844f78f2f13e6414c62d907f140d018603189fb010a020c04081cd1d7a4224050809f0aaa01841728775126224dc497893b17ba2fcc5d88b7916e61f340518a0719560c2c05e80cb13be27cc0528117068a278c35982d1046a08bc1f283dd0096402c0d387d110f240ec1e140a580c627ec07488871425028e03189fb014a028c829875f0e2a415c509406198f2018c4fd855500c2283c69189ff1732281c829868708061dd44988b8717e620242ca8d4313e52e6603189fb0aaa02140418081039a3af48448b9919571cf40308a0f06ee018c4fd85550eea1ebc84287950db232aa659c7af0f2931e663c892f16f2348c4ff868920a6281c03189fb196627ca63ccd2313fe1a2c2108c7913dd422650589f31a4627fc0eb868b084227bc03189fb0d12414c50385550eea41fe4978b79196723cc5094809810a020c04081cd1d7a348c4ff81d70d0a32cc18147c5901222fa030c0610db23cbc4f7806313f616ac04280830102073475e8a0b066215543e2505188061a3a797cd23183227fa655cbdd0b2a32ac4f949eb9a4627fc03189fb0d6e27aa0e6c1cd14163cbc19d89e2a07f24bc5bc88f29e5f07341958d2313fe028c04f903e8acf196c34c41cd9416159c5b481cc8eab16ac6a141cd839a159e8288a0a839b282c0e68d2313fe108403189fb142627cc2b38a0f0eaa414c4f5c8f3140d1d565018d2313fe1a1c35b87548acf280c69189ff0842018483f86d90d3e1a1a0e6c06313f6029405181cd141e018436c8a130f5a280c4f988730e2a1c7c3b08a06839b282c69189ff039a1a7c35d86b70ef6278c5038a03126e0b4448e85670eab281c03189fb142642144f985f30e3e0e7c3d189ea8acf1b643aa41cd93e6282c4f7806313f60294050809f0eea13b4498892f170e2dcc50981cd0be6221c2b3853d01d20d0c21384511e5e045a842c06321031ebc3c940e3803e038a829cd2313fe1b6437e8061141d32ae0308a0f1956281c509903b92aa018c47989fa995724c45c3806313f6350c2018d2313fe1bf45fc4c7980c639c44fd406180c227bc03189fb18f232ac4a38bdd1ce2282a63cc06313f631e403089ef0b561e041958d2313fe028c04f894717ba282c19d89e303f6093434f905298f331e4042808301023af4687c331141532ae03089ef00c632aa63cca0b00c227bc03189fb130315542d58c78918b0e144c040619416))))) (q (q (q (ReplayFast.packedGroup 6 0x46064788b1316f224dc3d08773158d45f68be917f833a06542c5517d803e050c2c842398472023c04883c8a2eb08745368a3122ea29928bdc163028545e6223852ca2ef2acc6488ac098670b946195173947a299c7068a52a2d30c4c18c83432109005600a877081cf047408f816901cd450e53d84ed151539b632d8a78892b40fc00482e194be13b452e423da28629da11cce6d06d608e4341823c847308e435e84951cda0d9c17082390c1a12f42659168a2df2ac44e18ac4a2d31e5c04884030d3e4574037844722dd0b8611c84951cda0d9c3cb813b06d60ecc201869f0b1211a426284b900e2111c35e91730c8e0b840eb81f10eaa45546108dd30eaa45a28bac6e313bd45ce038840322df1e5c1d9852d0f5a1d84144916d0eaa30848b78dd322e22664568877312622f745f88679005a078c4d489e11dbe290a8b8cc2122be24c44978bf116f245c45aa8abaa2e31e7c4e19164a2df037c8088551065645bc3bd4c2195622ae45628b551842270a8b7c92f16f22d548a687a0a2db2b1c5648e510ee245ae59089c6a2d31dcc498892f17e22de433c9167a2ca1e7a8b1c75522c645948238dcea2cb1ca4556449584721adc24a515f9ba61dea24ac239004610941d6806f092a1af48af5161a2c2296a8b1c79f12aa34d45ee86790ee22ac28acd159157545568aa8ac8a2bf16442c483670c1a132c8af5161958e291455a81e3208d457e048879722bb0b748adc7ad0ec145665518ab922af29e41e58a88a2ab2b1c5228ab513ae277c52d515386260c641a180e4a2a32b2454785f315512dfe5bf8a86a29b2a8c2f98a88a2632b0c54585f3154937be55e8aa3151228f451288f31c1e43523aac6551bdd0c8e3aa8a90847308e4341913109860c8c2c84d379a6e2afa898c2390d06453281fcacd22622b045648ac5151e2aa481f8770a2632b3489891511a6e1dc4498892f170e2de43aa879f180a2c923aacaab0eaa2a0269bca7d1a6e2a9a8a8ca7b157e2a948a7c5ab197545362c6832386d608f619181d4847339b41b58367047a11a409d80710d7e07ac14a823903a9450654685f3154d341651f8aaf157e2954120c65513bd08f611e8e6d06ce1e5c09d836b080616242f3860d083a01c489c83b30bce1a7c4db91410d7e07ac14a82c304824044682914b0ee21dcc1988998a29724c44978bf116f230b44e3514995a22ac2728caab1ca22b1a8a3cc530f4145164ab891d0e321d0a8a0cac3155e195489fc7a1226b308433a423d8046100c21283ad00da111c224823c9e4b1ebc3c84b7f8be62a8211ec5890b2218341b58367047a1ebc3cc423d8bce44e435f85e7226e2b3400f83b30d3e3c948a281d7047a07b40739135064a04745bf91410caa411c89f5145842607528a1c5ab154145065588ab5150e0f2c550513f8f962b1a89ec31306320d1c0724f259586281455b8aaf131e2a2c5528f250f4144ee32a9046a2732b045648ac51e662aca89bca77150229ec7998a7ca26b22d445d8b7916261e844e35133951a2a1c6488a8aa2632a145388d37151544be2c783670f2d44b61988e7e9a0b295c55c8ab1157e2b141c787171a0944ae2df855f09d23cdc84286489fd33fa446c4b758d4641545ba8772a2531adc60c51278a962a42892c6dd0e2e196c35386950da21f9447f5123841644863968696a1ef006c87b48458cb6211288fc6ed18b144761d287050f253bb67368eec972714c429480bd0a8e2e4c1824e5b8b9231743c88bad02ca05bc7368e5b0b21446e35691198662339457b51178d72427288ac4f70bd2153c29e511385da334a888c87d078537e60938df8a21f0cec70d510d8db62a1a885c6dd151d3dae62786db1ed50a160cb83751b4e0a14132510994721acc5525107901604b2882c85b0d8215e2881c4130a514406428906aa1ff085419450fd8c7a18e429450fb81ee0ca287cc38f07bd40860d78aaa9ce71e448108e72a1ef006400e8910a1eb20ac3ed50f38e1a1d7a878ce9b06d9357e1688d5ea1df007400c801b124d43b63598a3ca1d70ddc18d50e9884614a2873cba11af9439636d8a8a9faf15842e8852c9d6b2e8c5d94c01980218ba68bc7311d69252e2a584ed1fae42a21ecc0db06290f3e1cf9077062a036c4ce43cb8a9e17cc2d5894b0f0a0f2c7e5892f12722de447683cf18090f2e2f983cb07b2345c602494b8b5617cc4a3894112962f745bc88ed1f9630141e9862ca1c7156463950e1a1522a1a170c09100e2437c170870b0529437e3ac874f0529437624e80709dbf0e3c442894712aa3fc41ef8af518c609dc77d81571dbd436e1a08feaa1b307bc3454d198e5234643db50d796aa2a2286ac2d11aa9434e0f68312a1a31e543c890218e06352a70bce1712813d06498892f17422de479490211e821c9474f4f4187823a1c7a087e31fbd40864978b791e5224c45d08e870f422f5430187e315e240847ef50cf8d8a15e2866c3310ee5429632d90a4a197196c85350c98426208a863c7570c9543161b981950289430e1e2801aa1830e8c1d08070a17f1e543c883a3175942f622e8840857b2eb415e4f878f523e1a597c655192a1b8c59750bb867628d285cca5314f228f48378a24a09309f4824427384f209ca85bc14500e206541d0826106d942d65bd8762a0e7035483950b3a16628ec3558aaca167) (q (ReplayFast.packedGroup 6 0x41643b0828905160b6c18c8c42a0b31c548b7879e988700245328a6d14d6310c3719058857f027c76085bf08861724201869f05660afc1d987ad0ec246628ecd18315de456c498877115a219d458989490f02462e554854f151d456e8c191da9e3f023c0ca8b270b252bbe5588ac515de2afa760c09f075a2c3401091d91d82164c0ce83c90b8606748ad4bc794ee2f1c55848f991f22c4c5c689370ee229f465b8a8c9d83027c58684430766100c34f91e3033a087e10f8f1f0039087e2f383b30d3e3b045598ac9158a44e432a86bd1576290c68c9181043e462a760c2b3057e02440ce85e70b2a0ecc34f86150c721d848c191370f023b048ce51e3813e2c341d6802123b2164a8b3c75522cd478653f8a8f158a477e27691dd8a9632ea8b3c781128e250469a8b79233e19d48b351db97e22e843c091aca3b3059c0ca8142a3af400c18c5179a2f216328eacf0912a9469e5588ac723232b148d38ab881f3107c038409f81f2108404f513f99b22d5204fc09f01f2464489f51d196f642a28c8d1cd23220ecc1e291d10d761adc20a91d50032130c69751d5922a244447180252396374c49551d386462b228e8c683083e473e18f9010a39b2c5c8d785889dfb24c44978ba116f21e845378efd1591472e566860d003a00648e4d0ef238f152c492518f94d62b1c8c78a40a38b2b2455d8ac5158229645158337125514065368ac91486140452c51bd926224bc5d08b790f3e29bc77ecac31dfa296a89fd19101f21a0c1d9869f0792024459391bd0bce44fc3c887970b220ddc091917b0c2a0c7c31e83171e1a2d8c3d086bb12aa254c5ee886b236a46fe6e98772a36b29ac52b82e506bd44fe07c842123220f240488b2701f21a0c1d9869f063e1644091917b062e2d8c8da91bf227d470e52f882314954706498892f17422de43c187a1237146fe35d8dd2a37b46441e48091164e16224b3c3d512cd46e636e8ac2a36b2d8c89f8773126224bc5ee886b16f21e7c7018cd512e626c44f48edf14d933561728cd4a27f29f45358a8d1572295c17284ed1bc3196c6f08b5496c72a045378a91157a296c56382e50662196c7de463b96c625ca07cc0f90c76027c7768141235e16241b3879723221a7c2f383b308060f148da860d21ee007489f51b5882626ca8d7cb2707fa022a31dc0f9232218ec776917b088e3c32621cc43148d46663aa8c2122da04d44aa8d3517ba46b43b889b70cea2b4289fc9ff11b21954371913ea2df255469a8bdd0ee245ba31dc0f92322027c1d983c9235e179c31d84030d3e44e43aa9199088e104c29680d90111456e04886148c7703e48c883c9057e0acc8d7915b0c7646ce776917b1e6d18ee31d863d0ec1456e221915aa323023c8c851af81f202440468b270b1645e68bd9178a2ff29945358e7f14d144be1a3831486d70eac14a40f981f20eb48d9912f0bce46bc04f84030d3e0dac89b912f0f22179c8bf87af0c1a46d48ce436b81f20eb48d9912f0f2241dc04f87590f5246e42c8836b06ce04ec20886bd00e2080c14a51bb956a19548b051b9875a16440a089b2a36f006401251b3813e46bc1d6917f0766100c34f91b30b12179c78f90f7236b007400c86cd11b23ccc01251b388061a7c8d985e71e3e006436686bd23020cec75251b3875a16228d8d0a91642270a8d7c3c501f146068c0919f0f4225545ee877322dd03e607c83ad22fe0f224b4c01d003225a42124f1f8bce18348b68acd0f4225544a98bdd17421dc453e8ab1158a42545534d3792661e5a07cc08d075a03e42c485e705660afc04884430766100c34f8d37226e1d548ce87a112aa34d45ee913321522ac478f8abea33b2a445639187164242a28c3cab5158632445634d378ec21ea430a40f9875a027c2c8858901f234da8bdc0b722f534de0468091075a164422484470b12110c3d586150ca205840db814317fa02dc18f811c8c832b3453e8ac5151a13b469b40f9811a112422382b3057e110c20187610d7a1a7c1d98c210bce46748b587ad230e1e8432081d712aa2f743b9832b01f2047c4a280b7167503e605c80f922f604828d6cab31e3e2b028d5c9b70f0546a656489d7233e148c05851a78f962afa8d2cc530269468e53f8ce71551468653f90a9151d467e4e38ac8a33b30843aa8dd322aa1dcc498892f17e22fcc5bc879f22ca270c5368a59127e290a11cc06d00de0eba04fc09f047246448615199936e46643d0895512a634d45d086750f06466e1c78a50a3332ad452d8ac3138e148c57b51979a6a270a04fc2392322027c00d5191833a06548cb409f813e0234223801f0a5a45ec7765183936e4644559409f8472027c8c18683232a006c09f819d232f2c9c2c551958576464e13181d4a307027c11c83ad2306067486151918db62b028b5cac9156a45ac8be51838b1604fc861516398421d548c18679208e23c45898b79169224dc8be87a1231a458c29b84bb14f146368258a34a2fb412c522409f847246343418b27013d04d63d0879f22621c7c8a6409fa2fa04d40ce809ea31f140452b41358b1604d404fc01b013e0adc0ea518d804610941d6806d22f9462e2f38679208e23c45bc87a12313449c5404c2198422b1a8c3c7550bce1a7c8c1867911e22c4c5bc89370f424616522904b158d460e53b8a87156a458e8b1854b1841) (ReplayFast.packedGroup 6 0x3fa2689cab51e26344a7f4c9ff0142006c7f490f6a2ef2a3c53f8a59176a28aa82cc1eb03a9370e8c18acd0c8233043b8893117e245dc4dd823c97cb046404f84030d3e41645f285951b863c7e3aa91d897cb3c7c2238be4a30307dc189514b8f5619340c581b69e3f100c34f842508860eb403684470b1216446538bfd212e183478f82150f563d841a28328a12f179c89b91390eaa2b3432091d90ee216ac8a58aa4a0b3046435f4be597ca3bb4618852c9f1b131459349b38c1e45d24d3c38506c525466e98e2884332c8475441978b1230c42c8411992a23c8465a89511e4245e422386bd0892027c34f8f2118860eb42c8842500da272c05b801f032e2ff42f389a70c2a024410c832906561e5c7c68377136604645358aa7145237247078ae098873bb47868c31832e45ea4d9c5e71e42100c21283ad08ea16440cb8615159a128c3b8892f12722de447687a10f3a44ac394913b140227244c58a79147a299c55181e11aca37f24d3cac7156a291455e8aab14de276450887550bce100c004879722fa352c1d3892f127211d4247841d16e623b42c88a8106ce46244e58d65014e08cc54884f9085a14f24a8c69f20b2254422386bd080645ac2f389a715622b1455c89c30e5230c24d3cdc30c1e46cc2018dc30c1e18348b58b27084a1644037806d0bce272c8bd801f040208e418dc9a706560c6c6e949a7a3021dcc8958931125e2fc45bc89c31de61e724a8d059013e1a7c22384430d7a1d542f38403239e478c4d389511886425c81a49a7a34a458a4a8d1e3188625444d989a70652073c18b852701c2272c77651a586561dcc498892f17e22de43ce91a522c9478e201916ba2d62b1a8e7cb0d084a0eb42c8806f032e185404884cb22b91f5e3eb89c2a3831dc400a893109da2fc454389c3151d469639489c3157546465538a290aae29f283dcab5159241ec8cf5175888e110c3234c43988600248ba8a6aa0b341646e191798b122f941d6512b87722992744d0350b123a24895516d8772299a82cc755141e1af422187ad08061a7c8b6916322ea310c5f285950a4e42bc84b85510ee241644988ba1056645c61dc8a6ca2c729ac1dc8c20a2bf078c52c4f218b922c3278fc0190285370e2df8b0c97cb162474491788567319c760421f8e32370a0b8c60d0999027e0b8841502e2104c04f8443043e05c41fd83fd05661654201869f1e3e2f942e18737078a00745668f210999330647c8cc114ee29f46488a7a9e43179c89b8cc191f244cc5e391df1e422afa5f2c09f043e16541d984030d3e460c3aa916722b62aec5608ac912a62f92577cab10caa2bba192d183064a29dc54391df15610c9633a8b1317e2252448c874318ce2b0210fc1710826087c159809f120e173c2e186bd0892111c221817107f60ff42ca840307420f1401083c70372007456683b30d3e1e4c3a6831f064a133408f85e701ca0c548dd914714fa2a345538a57198228a21b3cab515562a042aa9046843f027c159817107fa1af4010859508061a7c10f8a0f0b2617141b34fc1899a00721b3c367076630848b1915f063b075c8a9421f82e2110c04f8403033a0ecc34f821e82e305c4210809f02e2126c8b886bd0a4e111c15984030d3e112418e4d13956a2b0c6898ac8863b17242df85cb07660f1c0dc91c1063a15447e091a523222ac27e0c55115562b1c5648a5b1f8228b28e2c655150d45c60b8842122e1470e5aa914ca2e3027c24d844902e2172429385cb0b7e111c15984030d3e47048b84f1f833a3c7a8b8c3b3078e06e418e855122e245b28e0c5bf215e400c18a91d703ae0a0c0f883730282236448a88e31ebe194c8234171813e111c159849b08061a7c586868308921aec35b81710b8616548e783b322be46667ea8ac4a2bf374c3b98931125e2e845bc83c923be292c81fcc63151d05c6586849b080605c26f7c3a106471ebc62e417187661ebc18f8325202205c448383a118b905c6566903f0bca19048a181711ba6457c08e8931238a37bc5c3892b064545be493891523be24927eaca4115722afc52b86dd1fa9426e8e18a90a10b21cc52f4b63801229ba15fc5c500e10ace15f84210566027c15f86830b2a100c34f86bb0d6e2d8c2e183ab1dfb1ebc0094b638bce0ecc34f8b631dfa46fc8c74b638bce16541d9831f06260c5c1bb80bd22de450c5b18f3b94fe13b45474b6386ee33248e0894116f21e841e4909b158d0ace15f841505650f261e48a80892b29f45358a8d1572295c2768cb70cb60b9479d43c996aa29e215dc17123310ace15f8421057e1a0c04f83b30d3e111c22186bb0d6e0acc2e182ba87572b348c7836b801229741708cba85772b343d7801316c604d44aa895b17ba1f348af8a6b14822afc7068a568567126c1b581710bca01c43d5864f031e42141e482bb056e0acc14a83ab01a60754044436b89360ecc20184950b8a0dac03851dd94ba2a044118a48a3b715642a58a1c86d71eac327818f036e0f2465782b705660daa24ac5e5092a46660b98318a2df45bc53f8a8f23ba2b128b7c785128e253445c87cd0a3a29ec53e910f14653f061c7895e9d832ecc53242bf813e3b042e485bf0766100c34f91991d82110c224809f0d3e100c2e485bf057e42bc2938fc0988726646214fc1a2da0ecc1e487ad0332063c7e0855120b3))) (q (ReplayFast.packedGroup 6 0x6c108823b2415098e2f38403227219048d5837706da09841318071003610743068dc28c83251c4a08d3516f237944e344498d7e0c84130821320b10c9e56287d71561011e088809f0d3e47342f38e491a5e245447180471a522442073c6b7022247fc3418171013e039c792879707420c84306860f2415039e35d80e6864316242c6848f027601c2073c6830d3e108420f80e70bce39242c8813b00e209841b683772406087c4a8919881cf1124223801f08061a7c2c6813b00e209847a3836d040e0c9c1bb83210f56480c0739175043e46cc8ac8bb90c8147fe35b8111239a39246978915013e011c47185e70d3e009448887798e2e38a2023c045008e1de28d7c07107421e5a8a2d145185945be20191cd0bce245446c80251e6624427a3c26103a9356e0f1832d0e523d1c6ad515f949e292c7018872846f08dc160515da2be290a11dc23b0581453e5628ab114ae0e3c3eb4fe9868a090a789cdfb029d35e65608719159122f645e8976924f1f9436842b1871e30ea0b8c111013e05c4158849b0a4e42bc477d0031af2475a158c447013e04440b890770a5a0ac406c80e1206a1a7c20e86bd200601c41b68261122a473447788e311a624442f3833f1a510ac615880d901c21074801807106da09847f442b181b2038434f868308464044801807106560db41308915239a179c4888e290e52238a0b8c111013e100c34f81710b2a126c58690030d060db41b7831902821ce4130916e842f0b8c10b82c082e347fc0888443013e46bc34f8171124e1af4158458f958a290c55d872924010ae65588a3b22ca4802158d077080634bc2128475229e01bc0368f1320ee48343d68403236234bc158858f22a50ac600d919305720ac43b0458f86ee02448ae87150996163c1b481d5040e1f5c5628a4315760cec5ba520d811e023439d915ca41346c45668679208e23e453e8ac50b562a9a8d8cacd15662a1c11e8bc6a29f245449288d311c6022446c80391166248c0458087123e194c67385550b56453c498904709e213cc5c38ba10466147c0ac8784924f05c48ff811120ee100c34f8dc282e347fc212806f022241dc04f91af08061a7c0b886bd124e3c4e3aa8d2f03ae08040e8836d06ee3c4c8b5867911e22c4c5bc89490b12179c3ce8729192a2aea493c4030222027c8d7907723fe05c435e92091a5e1a7c78985890c1a482c48a8925124646c4493520b8036085c8c94f138eaa261c4fe8ab1155a29dc51d8ab511b22a1c8e09165037a42a419d89371c523ef458e8607015a448c4f784ba82e3044404f91af241247fc83b8439088634bc35f8fe903da1cdc0b88f12a41304fc307858a9e27464c1088f12a40f29e4902c54b151147065588a77150e152c8e0520395922af45618a4523721c5c6af5193a326006a900c33b1c5147fe088809f235e34bc341841f20060dbc09d9152a35f123c1d690030d060db41b791d702821ce413091aea3f7221c5444fe98112022c0438f129dcb065c7728eec9e43023c8bd4efd955a28f449f8a5291ef13b42a488f687573c8454741199fd22aea088c69f023204448fd86bb0d6e170c2e4859508060eac2e18efca3f7046435b91fa9b9b37345d951fb822216548fd8ab9158e2afc38f8ac523fb29ac70bce17176547ee08881190b2a100c34f84210d7647e66d991f91d6a2ed28fcca5d23be297a8b9c37f071e291a79fc9471ba63cfa6d9ca7f23be2a3a5dac77306762c2e51a90a91465044608c81110f221e5c1bb877d08061a7c2b484470886108435d841f0d6e352c3d7918f0c32374c8ee877312761f346d989b316161c7c8b69172961726cc6e9877312761f344978b79126e24744988b870ec628c452f82e1148e152c8ef8bb517ca0b443658f6f07ca3ec40d88b0b0b7136ce6e9877312761f344978b7312622fcc8ee8a11133629bc5618abd148a2a447098a5b1c1a152c00a8d3d05a20edc1da80c503b20f944f781a11b6614f2088c1190d6e04428fbc561206947d60ab83e4a03b24c44978b8716f21e743948abb151229e480e8aa2a3e347c43d051f3810a2e9c19451f18e5245b28f6c0bd0631473e3db8a66a2d32f7485449b394d2208c52a40b981720112088c9b302321a0c04f84030d3e111c22184210d761eac8e786470ca2179c30691ed043e1e744aa8bdd23de45a40b58f61195e04441a180d30652011c10b8084a3df47748c790a9213547b65378ac715922a04522912723720dfc19d89429367046435b89b2a3d70ee453549b3823210844d951e9a2822b1a8f3ca6f159246e405849b38d761eac201869f1366473e8e78640a10b1d8c8428a62a39f2b348e751e58772478e53185f314bd47661988a5aa117422c6e490f6a3a70d0418951cf8ee224c45c391d30ee224bc5bc91cf026a0cec1dc8a30a39f1dec4978b79026a0ee45368a6314ba0f2c52f51b3a3662a3453e854d145146ce8ed8a710aa6286a1fbc3f71479453e366801b1eb627fc8a78924a34b2c1455151799bea27e2790ca850b5629c2621d0f503cd2f9600a815b19752c7e1688a3a82332f947908119011e2c9c6534969963e1dca39fc1af0e7d04665f28f210232027c8bc91a50c1a2c9c2c88c43084a25a4036806f0d7e2ff43cb83a921ff0d0487f4c43988618f43c851a597ca3c8408c8f249fd316ac5514f138032) (q (ReplayFast.packedGroup 6 0x2afc56286dd158a123448a846d091a24542ca82030b0a1e042008947084e326404f430d83ea07f410f869f061a0ecc3cf895517ba12341938770892342bc298448d8282080c58b43278a8e0c9c2c68589027601c41b4c46b091a0124021844e864f42bc15f8acc861b07d4193836903fa12442c68589027604fc038846b011209941b6830d23e5124634f8595215e0afc2488495959a1dc2248c931125e2e845bc8de522a233e489840e78d76039a236c58d0b1204ec2358070889733cc56044498b2a111e22c8588864f050458b8f7906de164c85782bf02e612442f240e78d3e1adc073832186424662073c327126a0db41ba816501cd10e641d811686d742bc29889710a510da6236808a864f011c34643258c9a112c32543218766044218ec0190d990afe2e082be85af348c0ff42958b7e14a2133cf79215d086615d91528223374c8df892f17ba2de408842038b261244801817186de0dcc15b82648287279c49641118f3e380c5aa8a011392262c76f8aba81cf0a3c1d8409f89762ae2023c0e70222011c0b885c30b2a100c34f8acd1982039c08883ad008e126c212820302e2164c01085cf013e050c04685c3120e165435e8acd084a008c201869f0eaa099c47c82190026352c86f81d70cf20b5a10ccacd06d6125204fc0e702220eb4023849b084a080c0b88593120e110c21c809f074204fc14a86bf0e6e133400e82d504310a560738111075a011c24d8425040605c42c9813f120e0e842218439013e0a543c9431b957229045588ce914ad0a563a6829506d905c6023849b01ce04442128203141e17141d685930042111c2218595080605c40a1818b0c9e1eac34f907b0d7a47e48b14171808e039c088859508061a7c3aa8171234e460c8ad8db320f6459c498821f0ee60f4419242d7978e2a1a0b8c0e7008e126c08886bd084a080c50785c500e200842ca809f08061a7c0b8900306da0a0c8a94171a3c205c419382b3871e295a0b8d1bf12622fc45d089c318c62942088c171082a04420b8c6b7008e05c448385c31bdd05c602386b7082a05c435d80e70b2a100c34f91e11faa3cfc3c2838f1fb5039e02385bf0b921654201869f01ce108478f429584be3f02073c413008e172421085bf215e165404f84030d3e04440b886bd0eaa41ec7bc814101ce09841b68377064e19048df8b7f12622fc42244203808e080c2e185cf120e0c6c14a85830936165404f8acd0042179c201869f082a1d547bc82b3154e29f45468495156223dc6a5831c85671dc44978b79046e2a448ef8a808407011c18d8203052a1654201869f159a10548f091b111f2270a101c31b0bce011c2ca84030d3e080c190913715de41ec8ef8a8b1e662a1a101c0470936171403886370c720a54101831b0b2a100c34f82d70ec21c5419083690bce478483d879d12a62e841594369808e126c2e280710b06027c7bc4321882a0a5218dc413052b011c2c1849b013e3f4c08842038c1a183c00e4047808e0ff4101858884c7431c324423ba2da1edc58e8937237e47aa101c04707fa0084101823b0b22329c69b423b808e0ff42c882030042272c0b084030d3e105411d87ab088e110c2098651212d08ee023820307fa10542c88021139601ac6538933032e179c01184030d3e1af411d82010636458a11dd1a914dd08de8f8879c8407011c208804707fa164409d91af040508465588abf0db62ac455f8f311375080e10180470bce100c34f8211082644dc8d38755230608dc4aa8de5233908de69a8bdd0cea4382108c415008d080e02383fd194e1644108813b04060da420a82370822400a11bc69f08060ddc3ac874d013e0c8419385e70f5a1904306801d042a0b02101c09f08061a7c20a820306da08dc563919f162624dc3b8877323120cac20b8313050601c211bc36d049e10543aa84030d3e08dc5628ab91562270c371872911e22cb4368423786da10442f3802308061a7c038825f003a183420991cb203a1dc2101c6bd0405086612f82370529080e20a87550bce008c201869f04064554208841300e2437c12f801d0c1a1a0a108c04707fa1644653813b013e0864208807120060db412f82810422007210cc04707fa164465384150276179c04f84030d3e104420986bd00e21f5c13180230406086400e825f05ae0a5210cc21105020db2108c4bd09961d82073c915120a236447188d3237e078c10c404784221af40238111047639242c8813b01ce05c434f87970bce100c1bb83a100e210743eb8bb914ae29045588d5b15712ee68df893117e21d544a882b91c0619e40f1827e8faf2b1c8c491ba808f084435e804686432ad43eb8ac8808f039c0b88111047639242c8813b194e179c0238755013e100c34f915506420db46c0893504c2464c038860d083a1a0e9048acd236240748ae91970ee2251c553909514f90c863aa91550bce100c131c377057219043eb8ac484770844088804701ce1d540b8809f08061a7c2c483210d7a1164130836d07420a3c8aa8263237e08ec1038f468c8346fc4988bf10eaa0ae4224c9c322ba19e2131ca57158a2ac455c8729166108ee3aa9155126224dc5f88b1d0f6e2aec4e18aac8423039c0888047013e1a7c2248e490b22329c09d82630f2e1a7c04f811101ce011c2248e49194e164409d82630e6e1afc1b48f250c1a) (ReplayFast.packedGroup 6 0x190445e85391112072416685950b12116459989fd14a20ba44f742cd8f0a319c8cd42c1a1b608e48e9423b86760cf450a40f58e52299a061c6bb0185039e06c8530818703d435b8ac3157a1c5c56382c1059a1a7c52282d10186039c36c8bad0e121d0c248891b152245a454040e781ea1adc5618abd0e2e291416880e714de196c56389d914220b0434f836906ee352c23a85cd0f221ebc30c8f0f0cba24dc49d891d163a1f347b7912319e6443c25384d9076e2be2073c0f50d6e2b0c56382c1059a1a7c07386d9175a1c1c34087090e8612448eb891b1502036c5ee87b31459030e07a86b7158629141688ac706762af432d871713b2266c50882c10d3e296c85589371276247458e87cd1ede1d0c6798b050906129c36c86e101ce0da45378b6306ee429c1728f1b0c323c3c1f98969076e13640618a8081eb08ec2c28a6b0d6e2afc10f83b90ec6255c4ad891d0f9a0d6452b86bb157e0b04166869f14820b443a187470db2133c1b483771a960f741f085cd09420cac19c81a10f2211ac3468a290f5e07d41888565023603d448a43599c1a1aec520423b85820b3411d835903f6474c1d38bad0d190d6611d82c1059a1a7c1ac895517ba1a0c5d687070d021c242488feb06560d0c8d9877a8d071adc16083691a9617343c887af1e1e197634f8bb486b308ec35b821f0b0a0b04166869f046e0c842f3916d0cb60d6436c8bad0e0e1a0438485cf074e12447f5831906560d0c0b191b30b161dec22c82e312610d662c286b7064208dc11d821f05820b341b48d4b0b9a1e443d786191e1e1394250845906b110e63b18a5c86b345b434f8bb50cb6061c2b48931126e1f9458e86cf0dae12ec3db82710546071c25986410a7222241ac89e90872097211dc6bb047518963b18a4684771adc2c282c10d3e08ec36c821f237e26cc49b892f123a2de43a1876305a228c211dc21f1ba60da48df89b312a20ddc49b892f1276247458e8b790f9a3cac1908763030e08ec8b682a7136228c432d869505a23dbc259874307ca120c3f186251e69161635b82c101ce1b645d686810276173c1d18c5d0cba2efc7b98373232a093c3d78683003618342c584590b091a0e307858c8cbb1aec32e4585843e16144a987e50da516162c28de48cbb0b040738bad074604ec35b821f0db21a7c32e8ab90cb60dcc1b7824f07661b445aa867f921a255a32ec21f06de374c1d98d1e8b0b179c2c643278dfa170c65a42c18d760c9c16086b7148a2b245378ac3157a1a7c8dc87170b0917962da85b319050c9e35d86b7064e2b1416085e48c9f03ac4f745e594d6290455f86dd15721c7c34f858586fe357a1e0c56315c50c9e35d8585064e1adc166869f0bca1dc429a8f0f16160f048d0404581ea01121e0cf0f0c9618dc38f8773078225544ab86dd193224743a182230f6d18de54590a914f50f06787864b064237941e086368c9729e48548a888a6b151c5668ae30aa10f061e083bf0ee215a430c86dd097a190429b8535224a0d64422464193e226e44724637951644c48548f0f14f517964978b79043e1d8a2c2c6bb058229b419386b7059a1a7c51885850ee21dcc2a3833f1432297c57190a914b916165338a690e3e1a7c2b48931126e24bc5d087e5163a2de43cf879d14ce1c7c4f491cf0416196c36e84bb19f21b3c08b84bd07e211ec44584648a03197434a44bd80ca12cc48d8c99097512665f98ba1210e2c645a5432785821adc35d821f0d3e26cc2808327104600245298f0f23ba140484d91ef09da24c48de8dd917420d3461d43279366299c5188a47066a2b9c193893089230384248448d870a0b941ae446d866a0cfc50b43238b7e47da166c67f008d0b0635b80e70d0219fc36c869f05821aec191806d0926127c24c82cd14822b1c55f82d1228a179c1869140859b34bc1a5846d1e1e14c406f85890aa21dc42f3892f16f2379456482cd148911b68a98377240611b418685e71bca25545ee8bb4861b0c342c5446d959a1dc4498892f17422de43c1843ba2a23792191c71120064044143831f06d90c8610f879e85c71f9436742c18d6e039c35d834b0d3e0b0410f82e30e22124c24f91991ba6328c714430d8f56191c2b2914a85c70d2c1608321050e0a4c1b642c1958e2b2452291d9059a1dca0e7c4590dad039e35d80e7008e1a3435b8737039e3c94483828f0645073e18689350b861e5c1d183a105c601c40ff84e5039e128423482c1078e430a1b4c79718ba170c3d742c186ea0b0409f801a861b41dc0fe890681cf1adc0738ac906962b1c1868a5b008e1a7c34681fb148a0b343b891891e1e3942166cabd15861c5c32d91b913362844498893717421f9448e8b1d19f230ec4e986d1059a1a5c0ae847b1f090c36561830d064f2e84158430d8d3e24c43b983350d762912101cc410f3d039e07386b7043e0d2c023869f0ad21a340fd82030bce37944aa895312ae32645ee8ba10fca24741868ab914822afc562809f19ea1b7432d91450d9e1b443a08b41094a11dc1f887c2861b1adc023868d03ea07f4023869f0ee2151c1868529064e05040b88311017603d48d94327808e0c9c0b8859106d2400a193c0470276161c03884a10876139420088e3004a249466f891e861b16542c190af057e05c466491a28407039c023868d03ea07f435b869f061a)))) (q (q (ReplayFast.packedGroup 6 0x30845aa840b12aa254c64c88470fca1edc8918cf505722bc2674c427013d2c061748b0099c3251c76f8cc187761f5a646c05f160e22c46464c9f8e6610bc34a4c8d95e2136c64f4c71878e0f1418e4c4195e2136c0d3862e8a4708bc29180fc978f012c11a4bb9a0da0cf4666855b126224bc49c8e290b6216bc5d08b7911da1ccc39a80fd1d852ed64988937125e2e844828b1d16f203f483289709633026404d83e2961700647524af9894e1a52577c4e709412b8e6a58796941f22ac26d49cba2f227b42aa89f893632e8448287d69353044458349718bee17e45788b0712a316c41c987849267082c39a9054923f122433a491592761f344988ba1072640e43c2490597422fc437b8fdd216123e6020803f0d3123de5d08b8714ee27144fe89870a960e642d98bc711c7121c3c048bd872e354a14ac55f052921de34f840319c2011a245cb0710ea122c5784845850641e23ebcdd120450e66303854b15e22c1c10cc5b51f5a1e120f0c00f041210c434c411188161bdc33a405d8222030c34f805d147a2ab41cc87d703c22aec10c87a112aa2f7482547d79262412a0f0c98b139228045f88ba12086270c6338c9503c2100c242815d0fae25545ee87710ee6143c19f8a79078228923ebcc830f3a1e841de8d1687332ab43aa869f0ad21f5c49883991576453440dc5c30f5239ca10cc3b322da0e7c80f8bbf028204ec4ce9077120e172414182188faf1dcc19f8a250c960c8c8a643998dc6262c5008bf117421f9482189c318ce325413c81db090a05743ef805f107e229c0418b330daa1cc41bf825c810712bc7e2405d8222030c3aa869f0ad21ca4041805d12d627841cc879d1c52255464c8bdd09761dc42a3875914860cf43eb8a148eb31e744a987e51742255469a8cff2086270c64a8b33090a09e40ae84ad1be63f121ccc9e113520e642c7833d142a1d643b885470faf2ed42e490348eb31ca44978b790ec628c47c38a350be628e22c7c7290ee62dd44988937125e2c745bc84bb16aa12cc1dd818700fe053c41a889b041e0fcc0e48888873327844b58a4307321dc43b9832b069a23fc25d853714690e664988937125e2fc45d08b1d16f2410c4e18c67192a12ec8328b5504f212140ae8f5680bb1d5419d805c869b2fc45d0904e80bb1ca417885690ee62dd47148931126e24bc49c893b17622c745bc8beb0f9a12ec1a6877d00ba0154029809900ae025c04d8e8307ca1d8c0eb8377073227a4800831310ee3e1c05e834313f23a342ad810e80bb2d540c384b30fca0824105803f0e52045c0a7883b11361d8c1f9805d11110d363b9892f16f22d5449b8b1d097624c43948b750412082c71482f10bce15a41a6836914190d360c384b30fca2e8401f8117029e20ec44d83f311120d3402ec2b900ba097472b43f3896614e41f98430869b0d2c1a68c9522e10ae6445883b0b1d020e394811101861d5434f856913fa28ec04182b906761dcc4988937125e1f9458e8b790976448c5aa84b30766045c895888b203e093c36b8e5f07e21192041c0c314761ca4088869f0ad2020c19d87588f87127402347599c52179c5bf874d8abe16fc744852881070bc419d80828cbb2c7449b90e0810729dc55989c513fa261c39487550ee638a44988937125e2e1c58e8b790976448c67a8b550966045c0c388911d22053c444889b0cba206c4f7834d0106239232eca771566003405684311f6647042d9840e86b331c41834111818604443aa869f06b228f45298aad13be078c19a86d90dce1b943b9804712622fcc3418a7914a628f419a877312622fcc55681e31dfa197453346838b9214c43cb80bd1db519763b9892f16f224c45f98bf11316272450086830e5e19743d083bd1bfe1b36066838d0615197639787310ee624ec3e6892f16f224c45f98b8717e2262c4e48a010ad21e6c3668dff0cba152c7d746cda01217e41ef8aa306ee170c3d487988d0738a47c3914c8d03062c0b081b68cbb262c4e48a0111ca24b472982e71c150d66394811101861a7c4a885e706b21724695858d0e9e011c29485310893158c7744359a37e24dc58e87b7125e2de45aa82a70e52254425d84b3007e2ec449887e517e62fc46e987550ad211245b6835913ca28bc524811719ea0ee4650883b11163a44444858f9036003423286cf0dae1b9c7ba4359854e061c259803f0a420d644f08a330fc601fc6508c83106a033400b820e86b3148415384b31c4a0ee44ef81e306b116167ba86d688931d54224449191221032224c729130e27f451d8a5114ee2a1c19a90e11f7a13b42a58e29126e24bc17489e70c0e2c743db84bb085a278a166c1e32085044606187550d3e15a408891bf126224dc5f887e5163a0b345068abb156645c4521858f1de629643db84bb22ba0d2c1dd852113be12cc1acc1170cf21b9441d888b07d23dd42328b2a859b0b3434f80c3237e24dc58e893117420d6439484bb12a2109c2f3826316fe0da63f28ba118ce11245994263972e13a42af85bf1e5a098c3a7818b02c2011c0db844f022614aa166c69f018604443aa8369237e24c45d083590e5225444978b79059a2dfc439909514e10da6061869f02221d5430c82cda37e24c45d082cd06b3294c6468aac859b46fc49b8b1d12621f945d08dd30ad21ca43db84bb12a20a9c25985e7030e) (q (ReplayFast.packedGroup 6 0x28b40ba9057037a1dc419e81af126e24e449d8b1d17d61f3408483e507be0a741948207181a193c54843678e9a19346a5805d01862af43e789bf0e06011c3c887570942116423a881b05e229bc1bb8ac704672aac34f8a8119ce24ec3e68937163a24c45c38555156a194c4ec899b14221af4522833b1026448c3a885ad1c82320c3ed87f318820d9c0ed8e390a3622241768233019e0fe40d7842b07be326e1db8af098831024284888905da0bac58149bf8b9a170c6a58c9a8f9f1d34326805d01862af43e7864d0e9a0e8c1d08907162e43043818047073e0daa3e7cac7073e47643e78f8715551d36326874d137e1db43a7c74f0f291db602e8a6f1556030c55a8abd0ca62b1c34f85950b92241c540826919ce24c45f88ca10ea31a7c673893b0f9a24e44768937163a15544ec899b14221cf435e8a450676448c3a8876d035a0df43198c4107bd1db66418b070fc622b40d3876c99371af45b14c41876e35d24dfc64d0e9a01745558ac7157a030c24586cd23b21f3c594874f8e9e1e5a3e7ca5b0d3e2ad4563877312622fc42908bf3133628445408ca10aaa07842d687db0d7a1d6652d8ab513b2266c52291bb03c6102428a87cf060e0ba43dc41e1958e155434f877312622fc455a8ca114b6148449c88ed126e2c745d88bf3170e194c4ec899b14221cf474b81e08e9b1ea464d46cda0ee1d3c7a9448b80ba030c55a8abd0ca62b1c4ec899b14221cf434f85950b92173448385c3150209a45558ce70aaa24c449b893917e22fcc5d88b1d11da32842458a5b23b239d40f0c6bd148a46ec0f1912308121d44366865319062c1c1a48897160622b462085f503c1122e34f805d1502030c55a8ac719ce24c45f88ca112761f3449c88ed126e2c745c3855504d20d2c3be8abd05e21d34245836f06e60ecc141901106560f7c0d783431459122e02e8abd01862ad41a58a8104d22b1c2aa869f19ce24c45c38937163a24e44768bf119420bc43a6865302460bc434f8ce712761f3449c88ed126e2c742aa8269069627644cd8a110e7a1af4522833b22461d4424581ad0fd20f7c05e83b311dd122e6418b0709161f8c456818718811d46395869509661d623a6c65313b2266c508873d0d3e21d46b28fad02b206b428c86330952136c45586bd112e38e40f08a448c9b01740618ab5159238f44a38cb11c7a251c02e8ac901862ad432689bf14dd1c4e1b183b7025d1936061805d156a2af43298e3d128e395c4858ac9158e266c508869f0ad20d2c4eb8e5315ea1e0c52d839102ba1d343a787510e2639cc540858d0b1204fc22c849316661b54038872d05220c4c18c832b01be1dcc0db89310c9a2fc455590430b5e343a739cac913ae1e0c0ae83911336284434f8e728e9b030c02e8e531c7a251c56489d70f0605741c88af514b60d2c4858ab5157a194c563899b14221a7c0238e770b1214a43a684590a8e2aac59986d518b216bc3968d0f8382343a73bce5315920d2c4cd8a110d3e15a45408e738b66320c41c889f0d7a2ad43298ac7148a45f47398937163a448a739cac90b66275c55a8653158e45f48b58931081214242878dd918b2070c12e86d10daa1cac2324e578b2a394a71ec0c300ba2ad471e8ac69ca72b2455a8ac713ae1e044a38e3d97ba1af48be4dff8b863d4a15bc2b706dd37ce1728cd29bdf00747ad4dc397e22fcc71e88889b67007c072405d8d7a01726c0c83b1116357e7ba8c8e9ab7048c66a4d5386f20cc41ee4d3794be0b945254d2994c60b945274d23813a02643194d1f8fda22741f94ceb82ae41aa66cc6f918b2329613c878298430ecc1944bc19b92291a5cfc38f18c60ef4756807f02ae44024d4c2fd0a350da62d786f70f010d6628f8517019a329218dc39b23010ae637c8e7684c72ecc533405d8186017455c8ab114820c6c36c874f04c61c1438189070e520ae43ce89551a6a33ac52b8d4b0f290ae6131831b0e0a241c3a7805d01863d4c15c431b80ba290455c80c30d3e011c1318729063629ac15c879d12b61f341ac85c90f2e14a414a83770ac62a9c514833915c10d6655c87290f3a255464c809f1a6a290468c8209041629ac5588a7d194229f4394879d12b223b44aa88b912ae28244e889930e7a2f044098a5710362a9c5668d6519061f043ed8e390fea2d5c17687b9081210ac28d8c8d019d0ae65358a4115622ae4394876312aa218449f82b914ad0c6e02e8ab90e52098c0238a4101862ac418d85c920ee0a5452b914103c60cb43ce8b9f0d050c6e02e8ab90e52098c52080c30d3e0da468c879d041608244aa89591a6a218464c88ed013e29f45588ca1148228244e889930e7a3e1c55389a914ae0c6c0f1832d0a4210245668d650eb2320c28a835893532a9c53e8a0913a2264c83b8595120e09a456687599aca18ac58384a7115a31021b4c05d04c63e1c8f442b9903647a2131c05d01862ac434f8569158a1d6415c85690d3e1d642f38ab90e520da447f809f2282109c131475995721ca450489930eb21e7466c809e857329f452080c315622b143718ab90e5238cc53582b919c633aa15cc0c30d3e15a41a58a8d15722ac43948ac50a46194c50489d11326181430384ed05720eec578883b1352097467a81cb1bb223fa4d4c6e30da22cbc48583931a6a26a215ccab90e522ac43298a0913a2) (ReplayFast.packedGroup 6 0x374444483910fb6070c41581e68e9f296c0f28ba10f061e041cb82f9090a3e9475646cd9552156c51546359546156c512448b8f962a921ccca770ab2288a11cc05f11ba16e20dbc79f11120a9c0e4902e81cf009c06191a70d7e1a7c07381b704722abc556871f16fe1e744aa8bdd22921dc2192c5af0f0108e634f8239156e2aec551914d064a1dc42a78a88864b1bb4498892f17422de407e87810f3a3eac3d085af0b621c9c1de892c847308e4560871f064a2964855892f16f245443ce432584722aa434f83250472194c10d869f126224bc5f88b7910ee0f04515833d073108e634f87cb140a263c4e68aa5047229541988773126224dc4978bdd176a2e844828b1d16f23b7c61180fd1b42419481142398d3e08e4192c7710a9e017211cc7cb139a263c50286530d3e24c45da8bf1177221dc1e08a26836f039c01380c3234e1afc34f8239036e2acc5508a7714a243845d18ff4836f030c01386bf234e039c11c832504361a7c0f081b723462964497833116f20e66560871f141a2754329858f0f3908e611c8325956e2ab455d8a79154604642aa8d0a84731a7c11c898713fa27145578ab3154229dc11e871f19be24c449b892f174224745bc87810c6a1e7c3ce86f3077625c211cc69f03c206dc56091a315521c7c49b892f163a2de45b98c09040e02048a880e90f4a0d0461041b78f9628144c789cd154a15546738931125e2ed45bc8c230471039e01387ab0186469c35f869f01ce06dc2f3829d064a1a7c1cc8aaf091629421ccc5030c32086c34f856907322b0452c848b8e3e0cc471443998f9628144c789cd14aa0cc43b98e29126224ec5ee87330e6a2e8448287cd1dbe03f45cf429d8abe16fc1918f370a5203842218f60836f16fc8ba829481cf186401380c3234e1a7c07385e7036e0a7432981e100ba42a42a58931126e24bc58e8b7911f2327c11ccbf116da2e84329879d0f421c7c39a8a05158233644d840e7804e030c8d3869f01ce08e4192cab7155a2aec88c8a528473009c06191a704721a7c14e423981ce009c3d580c3234e1a7c0f08239064a068402e8653215224dc58e8c9f11f224c45f88b6d12761f344978b790a9613b444483991582283452c871f125223f4174879f0f3a10b43da83bb022d0e6632988f917e22db45d087cb120a419466c8a0514aa1f5c19890f88473194c8d38595057e09a402e84ed2152477c4988937005e102c2048b87163a3ecc47c8ba10ca608e44448a0d14b20b9c580430d8662285a11cc7cb0f0a0e3c52a40e78c32009c06191a70d3e039c0dbcab7155a2aec53c81b70b661bb453c898b139228043258a89126224dc49784ed0a962e1c5d0891d16f2279c07e87831ed21d043a48727079a0e643d041b7a40a342a073c0270186469c34f829d004e078432980e70f56030c8d386bf0d3e0174854854b12620d045c3830d064a06dc11c831303ae460c62c41b78c9e0784186848b036e01c2327c16902d60c520dbc06b03ee06dc59d808f03160084237858a8917159402781b50366191c03884df03ee0c4c1458243042a0212186c595057e3ecc0fb8c9681cf009c06191a70d3e039c14ecaaf15661c7c5438a7709da42a42a58931126e24bc48e8b7913ce18d43ce879f077623da073c65301861a7c01391a70d7e039c3b889310fca2e1c0f0805d053a122c801839d09ca0c3422c9183043e1b3a245cb170ee224bc5bc9183064231641d981d706de04ec89e429d8b2a170415f8fb3200607dc8f640e781ce0782119c5c109ca191a0f0ca7b0f9629fa073c54b00bb2a2c3e58a8e804f1af402e80c3158e039c013864f155629142f38ab5157a194c4ec8a110d3e0cec3b98931126e24bc49c893b17e22c745b98beb11da1f3443b81e10a061724298874f0a5202f41bb8a911ca2158c51681af12be24f47758631021e04240c1829d0456089433c86971a9a12ac715840c83c3030c02e8ab5157a194c5638a4506761a7c013864f0ee624c45f8887717e62a040f08a6f16c624fc245874f06ee352c65082330e06139c22c84a089171db401341e180ba030c56380e7004e193c5558a4506761a7c3b9893911da179c8c48a811aca2af42458ac7156a29143298a5b13be1a7c8b0848706761dcc4988bf317e2266c50881e10a421d643ed448b804e0e7c24586cc8c9f291455a869f1036296c19a87510eee193c49847518f52170c2a391891e1a2ca43a6c9030f21193e40d8a5b0f522fcc49f8dff14dd009e35e802686cf16ac1b34027818601745228ac901ce179c55a8abd0ca62b1c4cd8a110e7a1a7c71e917d067623ac4a38931126e2fc45f98b1d10ee08bc0138aab0e9a193c51683c10ac6296c1c781e3061602f4295cc630b2a14aa327c55b199a06bc2d785b10c9e18c23a6c5e70ca6266c5088a81231204442d58d650c56193e58388ad09b612ac57c4027958e2ad48be892f16e624c45648295152229142f38ac70d3e2a048c48e1319fa14f42168ab50ca62fc408889d9133628444eb8dd1111202cc013464d8ac640d2215ce3922262c0a1b3cc6919cd039e02e80c3156a1d343e78a6f06ee2b1c0738a5b10ce1af452240e780ba030c55a8abd0c9a1d343e789bf06ee2b1c4cd8a110d3e206c6a583a5074e2aac3819093008e0d9c2c6853101ce14a45fe80bd01be45ec18789110a8e))) (q (q (ReplayFast.packedGroup 6 0x18d41f948dd8bce30ba44cc7c710ce226450d43f394aa14d41f94751843e0a5424886358eb242ac3ac821f11b9124652a8a49142e15641f9c4470ee10e0e01380c30eaa08cc11f80e70d7e1a7c2ca85c90b9a170c1c18a0113922adc5298a2514f218d419b90e318ca388473a8e7f12621dac1a88bf31c150e0e10f821b11ee0e0c3a883f314ea286c4da89ed14ba0cdc43386db05ca39fc852892b1eee418c1f68ecf08fe12423a8c9e5135a293c5248ce7126224dc4978b1d16f224a43a88c0891ef430484043f387e6438c44ccce714410fce4988937125e2fc45c38bf30fca247458e8b7916da3cac47c892918120fcc51085550db6324459c8bcb16aa3a5c834840905423fb22c7c21f11ee163a1f9c3370196319400b8e91185a22641f948678ab6156453a481b944a0cdc4c589c9140216542e489070b8629e41348aa30c6a032c63280170a3e3a4471c840b0fa6320c02681ab021d1f3e15389ee8ea31d445278a491a5a339a1c1ca05131e273452a8a27154a29ec53480f3066e156406582e5126219c46e18969170e13c427981dd03ca0e0c3dc83510fb616a428f47518966293c52385f91e52347c0db4535949e156c50b4447926224bc3f28b7910f230b422c8ca2846708fc06180270d3e14d44e88a0915722afc52b86db04662a9c22385470ac629f48a08a8d04223794276895512b22d5c69a88ed05d22d146b28350888f08cc0138535157e1b6c55c821f01861afc0278447086f47a45e54233804e14d455f86db1572087c06186bf009e08fc073869f0b861594223876317962d5453585e707660d143a8836d21821394119878d008e128421b844e8ea3093c04982af1672090c485820719321eda223c69f088d14d6013821f047e1a7c29a89b1004e14d43e7869f01861afc10d823f0eaa163c10f80e710ce1b641498d5700e212743a8881a90cf009c29a87af0d3e030c35f821b047e1d542c7821f01ce1b6c49f879090371b6c488893f0c6f158c29445358d3e009c06186bf043608fc3aa858f043e15a430c853514a60cc436d86368a6b030c013869f0d7e086c11f87550b1e14d4023829510351f3e013821f047e1a7c43387cf1363294c198914d1c511f3e01380c30d7e039c11f875510ce1ebc3e786d90d3e086c2c7821f0f2a24fe2e489110ea31a7c8558331125e2dd47bb8b79007e02743a849118d3e29245278ce7125e2de44798a4a8f9f1a7c10d858f0f3216542e487cf140227245518a5314f20cc436d855519ce39d473f8f9f12620d445c38bf3019a382c3b585188f9f1a7c10d858f12222924527855519ce1b6c71081d70f9d244610f869f11ef42ac46ec331126e24bc5ba891d16f200fc795875090cf1a7c01380c30d7e086c11f87550b1e087c2b4861910ce1b6429a8a53066218de73f87731eee38a4498847f09521f9426c86cf1156227c7e245358db2030c013856501ce170c34f86bf043608fc3aa858f009e18dc29a8f3720e60a543b9841d08263b94195870f22de0a4414688778426090a2c7c21f140a273455b8a550662163a433c0e70b861e5a40dc6db0c6d111e4aa89571a6a326448e84468f9f1c7c027869f126e247458e874318120d146b547c3851e0a2c12146378186009c2b286bf009e08fc34f8535215629248548a4a8a6b1c7c34f8931126e2fc448e8b1d088f1d04267869f0ca61c7c43b9074853b0cc4529423f853a009c07380c30d7e1a7c3e78341047e1ebc3ca8791073e352c2498535088d08fe06180270d7e1a7c14e8abf0682039c3e786db15721c7c329823f073e29ac3b1895512a634d43f286770d9e075c22c8447832e0c5a11fc0c3004e1afc8e980270186039c3cb8d570f2a2afc36d86bf0d3e07dc11f844700e218f424985888a6b1b6455c865303ae19dc4788b7923d23792223cab90ca6075c0fb867700e223c4272849d169233a4227429d81ce030c01386bf0d3e0a743d7821f0f9e1e443ca839f1a96127429a8771125e2de4842429d81ce030c01386bf088e0a7414a8047083a1e343b6870e888f039c2e180c3004e1afc10d869f0c6e46cc3b88931125e1f945bc8755043e1d643e1839f046e179c22388788f871d543cb86d918b2075c8e9464ba27a007c0a08f728c6f1a7c2b2804f0fae1d543258d4b0f86352c272839f0fae013c2b285c3089e10dc25086d90c6e065c690443788d211ac21b464b8b861e5c36c91d303ee437431bc1d703ee19dc03888f1162613945a48937089e18dc162864a8faf15941a380db036a36c23e7c5cd120e352c3b6c1f723a51d6610f8a05139a2adc513833d0b1f163c714475789d6113a3a8c58f17951d3e0fb807081cf039c0138ac301862ad456486ed157a469c3a78a5b210642aa3a7c0e70e9e2aac0138ac301862ad45648abd0ca6469c35f869f0ea228b42ad833d223e075c376894306ee474a3a8c0e70e9e2aac0618ab5157a194c56480271586469c35f869f068e39443b8911f1262075c5f88b87174221dc1e08a811c2616ac28c8789017a43aa3a7c0e7004e030c8d3869f0e9e1dc434f87730f56476414e91888e9f186401380e71586030c55a8ac90dda2af4329899b14221a7c2b4893117e2344c5e7874f05e2039c56480c3156a2af40138ac312622fc45e786530dda266c50886bf04361a7c3d5829d1502384c0888ba10f06) (ReplayFast.packedGroup 6 0x3eec1c04b1783f6474a27ac4fb09e92c260fa8ffe96032af455b821f0dba38ca4e6c3b913992b466ec895293ab383c60249cd86fe0b944e649cf8ce60c22245caa915422a8c2458aaa83c3078453b49cd865e032c4dfcf091dbd26c66f58952932b0ad439d40e5816e058c072498d8ed62c6c18a46139826184a4c4c6db14a124fe62e864b1a95247e560871f15912446557871f15691d5e024808b0ead243e00d91b681cf006407348f783ae325a472cf391469230e394908491331ca4548481b9c06296a401d16515691f3e2a58a7a8eb3152c6258fb28cbb1724695464b8e0e17343c84197819a065a31acb2d122d155e7338a8c83e71c240f9868c8a6b07ec7e14491874a1db21f9c16500e10e0e242891e86d70b946ec4323836a192214ac65b139d099e68490548333063c0cc811e847f151c7aa91b2846716ac53c4211866a25720dbca7f0a962a3a073c01b003a2362061c58304cd01a60978bd905a5011e58e891d0e46415414d8742804f01a40238aab01862ad455e8653004e2b0c56380e70d7e086c34f87af0db61c5c0db8a5b23b242ac73f8f9f16ea3ddc49889371272075c0ee820709ae2e1c5f9891d163a2fac3a18cf305860b241f48211081a1d64447421193b2266c508821b0aaa2634516804f1fd106de5618717156a1b6c56382f1013e2a046738555126e388448e8b1d0e862c1416482cf037e40620cbc0c506a1011e30c80c300d22ad455e8653004e2b0c56380e70d7e086c34f86db0e2e011c0cb8a5b23b242ac7cf8e7f16ea3ddc49b81dd08fe06da0cbc5c315862ad45638197052a19342018a2d067a39fa0cbcabd156a194c5638569032e29bc5408ab515861b6c55e8653158e27644cd8a911c264674854854b081610244988937125e38843f28889163a2dcc4e981c305da2d6c6eb8464832f2a046ab8ab515861b6c1cf8197145a0cf47cf81d70c95065e5618ab5068e0c4c0eb8a910a963882023c7170db61864329869f008e0a54540819714b647648558f9f1cfe2dd47bb893703ba102c0dbc91d163a1d0c67982c911ed065e14a8a810e2e170c57184e50942116443c890b17ba42a4548409f8b921e543c8839f1a96127424981970a6101a634f80c300d22ab455880270d7e039c04f8b7f15a234c204fcaad155e1c7c4e289fd04361a7c2b486190eaa027c511821114a20cdc0db87728423170c19e8773125e2de45aa83b322562efc83b813b0421027e30c871f138a27f410d869f0ad2027c52890ab066206de4988937125e38a458e8b7909762c145aa84b3030e0eec0db853911c9027e2b2804f0b861a7c19187d714ee197425d8427013e08444aa8bdd21c108465e58b550bce0ecc895901f132a162204fc5c3008e2b8c272844e80d31a7c06180270d7e039c1c18abf047e295c1198a29013e0fcc0348d571572086c3d7849114fa1e548a08293042201c41d48403092634bc1b54491954e06bc19786db141227444c980cb0aae47a45e5914512aa254c16788050c6a043c720898880d32a9c36d8ab9043601a21f9c233047e039c2e1881b04660e0c514823f14ae29f406580e70b86186401380c3157e1b6c55c8653141227444c9877d0d7e086c34f8569151a46cc27683f318de102424885348ea32cdc5aa409f87061a7c06180270d7e086c0738233157e08fc52b8047013e2a9c36d8ab914521ebc3c88069835e0cbc38f8a0913a216542e48a7d0196155c31a880311d223fc48c895300d2043c3168c090e8622dc0c2804d0536309a31ac557065e2fc45c38bf31b262d1463a8e9706a2163e3b58e0a813f28a414a8a7d01962ae438f832f013e29ac172837923aa1d8a04fca29052a29f406585c30c321b6c55c871f0ca628244e889930efa15a454691b309da0fcc63784090a6a1e5c86084e50942116443c890b100a3264643853b013d14d62768d19228a2d5c14d82e705d22c22248c38d09da0cbc55c871f1412264c2f386070b12116443c890b121e22e44308c9915fa1f347d790a3013e1f3c60444478ca62d141a8867487e7032c32984ed18de102c38f83f3118623fc48c8c6d18121d0c14d82cf1906327c3f143f3865e032c5c38bf31efa00d411c4383846608fc01380c30d3e15a41c186d907e6272455b8a53144a0cdc3b98931126e24bc5f887e5123a2de43aa821f0cea3ddc3a18879185a1e7c23f8bf51da63f1444581cc87e71a7c06180270d7e039c11f82330706163c36c821b0ad2087c1f98911092214d422387c70a8e14b43a885288a6b226410f8653043624dc4978635123a2de43a085350c3a2f2a248c69f0921244634f80270186039c11f82330d7e0e0c2c7821f07e61b6410d8619092242ac31ac931126e18d45f8891d163a016c5a287430e8224a460481dd053623de25384d911561d66417820e8923194c3ac43f389220fcc40dc55f1e6e0a543a8cee91dd918d638f8931126e2fc448e8b1d16da2d148588f2b0e8224a40f2847f094e3c9a2c7c6d9043615a42ca85c90b861d5429a8a53144a29e4871893112722e1c5f98beb103514d610d858f043e29544f28a4f0a6a29243b88931126e24bc5f887e51b26247458e8b79194221e43a189291bca2d547d58fc51da6222c08b4383846608fc06180270d7e086c34f80470eaa087c1c18635156e294c5128337088e1dca31ac21f0ea2)) (q (ReplayFast.packedGroup 6 0x27dc3bd8937125e2c745b99115031a2d4c2168db6817f022c0438089084243bc0128def116621fc01c85950b9230dc2ed89f704d23c2438487570bd21a7c35d868d0142151c2b18b0b063a075c0fe8e2308da3af4703877b11d624c449b892f0c5a06ac3158bf3163a2dcc0d284d7017e44546de8c83085a2e7c58151418abe174c56a4e0797ba381a6c0c3b30032006c00e88b300722e9c04283bd07760ca419590ef01420c74353865b215624c449b8e290fca247458e860517921a5c2808d8115e144fe8778bcd014132fe65f8fca855f0abc0498242a27b2a042d58ac8a273032428c50eb8e3e34b456f45df89360c6415d85270bbd3e06230872b0d9d3b9e5d2877282632e845c384ef1ffa1e0428b827d02b2121c64187c100be1fd444a8131019e0bec7738f808263003405681309f032e1c74b90eb16053d9e7b38f80a0ab0df482a5137950a13b453a4c038be6300a6b0cd6121b229c24ebc9d7159144d654a86e31539358686c8d60962328745888a848f8b1f140874a039ef2280c1b7416b82d6062c0dc5125a30201c2891c1fd00e1447e37e9128a233075c18541ab8b3a06aa889c893001e1032887caed153a2aa42cb8a7ea2031e4c3c883a117dd43ae1738663111126fe1c789be91ef23dc28d50e3833618526aec071175a3572870c65318b1437e24f85dea1bb2afc5828ab8997f32fc67e50d989de13b4541405d80ba2a42863c1ed0426092205fc33705d202fc1834c6797e2410c0ee8521174219546338c9507060be41cb88890fb638dc75650c389de2a7a3a5cb290e961e5a796c7a91e5942de2e485d314c217b453150a7894a1b3a850c95517ba3f2a84fc6550db644d4616509b83fa1a2284bc4df1af5243e00e890ea12b20fc12e4eef82ee052c77750938dd21bac3ed50919f962b9c544508389b21d027e4c6f31f91336666c8d3aa10307d43444e8785ce07a4185485590aa1502509c13f142538f6380875e90cf219c50d855514412dde5bb87709a432e1c5f98e3d0a2d179674385e51a4141ee56086a7181541e67e28a32a0eb07ec1a38312a0e710bc8394bc9859e2f2231ac6db0e3a096465c863516714056020803d202a26e2214c0f1085141ce2f88ef8a0db1ab432a8962a033097436a4b65817a40024d7c9af157e406455749af935e2d94520506395461a9c55250599322415e0fc8070a0ab0dec5834bc785a22f1a128c03d04a13f1e53e8a771f8e29fa67cccf9151d40f65508a4f189e28e281cc2c307c940be85987729e9b158c7a650238e1a44a216cc345009e0b62712c9e51c4a278280ec04f1efd40663588a3e9fff018484f4ff79566303c55d4fdb8d76436231bc6371fb53fd60fa868c971f2e3c3b94fed8fca3cca59ec0a5167a30827f5cae31a96427a7f4c48508fe18aa7efc65515653f7652a86ad14a13f6e2c68ee90a613f5616d81f704992c863e38b2121613f4e16d824d05221d7a7e2c34721393f0e5598a5913be290a7e0cac10d5a2aca7ddcac11972290a4bec6db12fa1dc27d2cab10dc62b127cec1ad07bd3e168eb839b05060dca7b4c6d90d0e460a7adc08d1cad340e681879c9caf395c1ba4d59958629146ac8ab49cd739ac55a4f5584c20dca70dce1b14893d1e38c86db0caa3cfe367867f0f3d3ce67228aaa9e6f29dc5438ab516fe3be278fcf1f14553cce32d86d09e631aa465c428185ba0a04793c28b06d93c8e5328a6714de29a43e58a6c80bb01745444f1f944a289c3e58a229e3740241ef4f098d160a443434efd94a6296c52c8f2314a13bee4c389c513fa210216cc2d9042a092a772c38f1dc90ade15b8372856b1d943ad82b505b9184e2d586129dcb1e143c186e30479184e3098c629db7209c0f44a138b26284c2c64ecfa27e12ea761c6db1ab13a963cb84a1218126264c48a5497ff18c45ff8bca9d1b10643434e898be6379273bd03d179507860f08a789ce701ac0fe89909ccf1bfc6ae4e6389ce11426f8d00320220c540fe80db00e1317674b8df11a9a317272bcf7904c91406216850098bb0b9c6f6464b98ba192c86041ab835618b2729c1a70c61393e16487429c8f10b42064e3d832e0c0a02ec05d150d07860f08a809c571aec84e4e1d917214626ffcd33110d375e4aa8b9b110d36de58280ed01d6278a664cb8717422224664898c9b6b1fbc0674d938d8e1232630cc61145935d62b284e91b6935ae64187db160620ac062830506120cb40f44d31819a16b428c4d2f819a1462695c6f103ca2d123ecc7310fb126162a589849a433a1c7ef43b78a9e0eda68fc6db1b6d328e00f8ca2992f0cec64b4d138c320872142c19d0509343e35b90909a131ea488e8bef21a10d26352834899d312dc7274c8d9bea323225ac54f09692616017898499b302747b44cb181363bea3abc0430ead328e85b8146992f1abc7ce4be3885e2f8a023c6a1008d257e2a7895e850b02341424c8780de4282637c6a320c931a62d68e6298cb152470e4b9f8cbe2e7a499c6a5126523be03788ee9897196c89148c585ca2312620c3311fed269e17289a6985f1a8c3bb4c278b9214a2041c4790105308623c8fc480c30a4c03043b7876e069c5eb4bd98132026c1f24bb98bea2ed60d3862c973f1c8c106869696db0eec39a87a496770ee43b18e4719a92cde249870e9637130422a43819766) (ReplayFast.packedGroup 6 0x45be06f8cae9dff3bfc4aa4d018b3634026d5cedf071e36aa8b5c88f112a20e43f18b0300be2d042f784ff1db945a606f8f98a2cf2a8c3948aaaa2c706b43184b1b964e12e40278b1aa2c31074801515b80da355c57143a982de0a3c18883a89f0742fc61b87091f053c7e78f8a2c9f371bd41c88f9aa2b32a8436d8aa49bef37dc5405155817a14d285ec4612179454e54b84ef14f12ca654884f7153d1d3659485d30e9a01228a5c08f011a1cea89fc3b914c102ee05d8086a24729bc1728a5aa187430c54040a1873e40041b980b702c602827b5c6af0db632e448d8bdd20963dac52b48a5895e097441f88a500fe180c0414e678d6e399a87dc6e3147543e62fe8dc8a1ef28fc77b8a30927f1ebc49f485586ca21542bf50ef8d3e1aa434781fb1481437e3ca90df0f2536de1d38db6a18b292c2f98a5a9baf375c4794ec781b63b1a7d3cfa70af5426e06d83430629177e2ef8796a1171e4c3ca870917dd40de384909a90df132c30a4857a2460c4a42ac85710dd214e42a88529cdf0d1487d4e238fc6383e424906a9ab300d4183801706160ba41c68f9295f31a843908af90e8112ae332873d1ab2291425586af1a75381e3da8407160d31de1c78c769bef165c54f4def8ca610240178c9909de302438f884711f21e740e4895312ae21c43f2891d1d3a3cac05a87b9107a1b6c8a28b3918be2d026dec71f12e936de6ab87929a0317b468040d781ae021a6c4cd8914050ebe6578315128a07c41d743bf8e6a0efc3cf4d9d958a47f45634d83944e154c5454d818d121a1c0fe842300e134ce07085d50a59346e513855914f5219e43391908117022c54a4c198f022b225d3ce93130d022e3568a9881132a547108a98810f021c045808900312e7e2d08a80970b120469d4b35958a340c5634b0b8abe2b524ffc92f16f224c4438903693ef159402781a493431bf461f492581be248e2b08048921f3f9c5ac896c82b307740058017060605646fb48d986820c6c61b907691a71ed474883e90a35233e2fe8d9c91671e7415587a090ff153c31647578d76306239cd101175a17641d187948d37154c3ba44d7893a14a218ec5290a5a127439c40a1873e028215dca731cde2a0a138c373056e08860e88d828143431480f4085873e1e4c3ca8bad0e12059c15d81f502e1010e3768d7c80731b6c53b401980320282012c6b10599007637583950f05006e2d986e90f0100660428b0b063a010c00e801b003222cc01c86ab21ee0cec3bd8937123a1a6c1de83bb21de1d5c43f82210c0a37bc3f688b104e2248c26b80251ede3cc424184d884e343dc34d83bb077a007400d8019116600e41dc90ef10fe1814578888b10760c740428b0b06761aac021877b125e2de43ab8975126e2c742808cf512621f945d0865b191e0974138806690ff1d5c18e808516160cec355804321ee34b43bd47578e5243da34dc31d010a2c2c19d86ab00862e1487b446d9fd2145a19fcc230e6612cc34d42b18e2e3cc2042c08521ed07fe2bf847d0f0106361988ede810b06344978b7903fe0cfc4ff818d12761f344978b7912622e8410d801d00360064459887f00722e9c04283b3077a0eec194832b068a0d047118ebd21de02841c78af50562403c37486eb0fc6320c42481a920d50cfe0c6892f16f22e9c00e801b010a006419f802508da0ecc1dc832906823af487780a10e3e1e742fe8d8088db006c00c801d067e00946dc818c867f0cfc6f7801d0036006423684d787723e1c467446d831a24bc5bc81fe831b0c74021818c867f0c74021818d125e2de489f42218be643ba0ffcb550141069627486bd08a9039e3cf8e0f1fe102fe4b685fd1a6501262e9852c80870c7487785531c46006c00e80190a9624940d28049004a039c2a38043068a0d0c5858ebd0ee624c45f88ba1017e313c46c40bf803a006c00c80bf15aa08844ff4043863a43bc2a98e230036007400c854b124a26840d28049004a039c2a38043174e021408f811d0652068406f83b31d7a1dcc49d87cd07be43e41f1837712460b0c16880bf0ba6234c294879704861074148870e834b151c00d801d0032010c5d3832b06620cf475e8e23023a43bc06f91c680930c7400d801d003247240ff831d003a006c00c89a10a8e006c00e80190092010c0d284e9089d06960d28e230aa643ba0d2c0a1034a100c07385470036007400c8043174e16542e985270d7a27fc08e8b0b06561adc46c87731dce24c41bb838f17e23af459a8ea8834b100c2a3801d0036006481a8ebd0d6e1af446c8b0b066a078c7548b13126e06920ffc31d0a8e006c00e80190092010c22a84e91341039e2a3801b003a006402480430d3e028418e86a30d4e039a0d2c7730d3e151c00d801d003201240218ae70d46039e48780e708a6115421084e9124a15546f7418d803a006c00c8043010a1dd43b8832b0d3e0cec19880a111a63af4351824903f6039a05fc4210092021c0458089008602fc787855f13ee114c22790ef0d3e1adc35d84cf0142009458590f705a217f438f8d1b0f3902fe88f808b010e022421090ef1bde02fc0c6806d00de1c1c6ae868d0d76009c58581ff063a27dc83b85e90676381c4aa908a831b022c0438089084243bc0128def009222cc021887f09d61d5c22885470ac61a7c35d831d1c4602840138b0b067e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42b606f8f8922c214ba5dbc0df176d41be2d090298bfa340a7f1c36d078e0f1400c4fe181da03ac57948919122103a7eac4270a892d665f38b5918d923de5f88b8711ee19e232bc0ed0cad321e38b8abc930b102433c49078f8e2af2180c9070602296a483c6ad0e7a26142ca85c3120e2aac3d78ce7190e24c405e8b871fa90c0620586db0caa28444ec838b071a0cc45728f9f12620c041a88b871fc22aac2aa8e750b2a26127f0c77d1422266c2b4861904723f567d98a90930b1df420586ad0e7a0ddc2b48a11133627643ca87af0c322a44854854b126238845c382791f5a21d411c89849e371c6443c47e78d5637643f340e7865a0b1c1dd873101cd3a7e7d187e31a2e3a7a5dbc31703fa2edc18a45fb8bf617fc0a74ec58e4a18047144ba5974a1dc2711cc37074a30dc0fe8319186e07f42ee8bad0a4e1a322efcf831c4630dc2e4878b03fa177c3464e239f0641dc37e87ae80c701bc38380629c1f443c3c24d9b9fc62b02683c5a70fb5312650f80cb14e52e5e1278372963332e46838974859b2fc416649fb8efa3e942c2c77d0b0a275a4dbc4f70bfe03b429f41318b4204c24a8c3e505861d8234cc34722d116168e08755136e1df434c8931126e24bc5d08b1d16f2161434f80270d7a308c89a90fb1f4640a48ea4585936e25448dd84e90d3224ec3e6892f16f224dc58e91c10eaa1b643be858521f646a485989fb184647541de90090f3e0f8c38a8fe093f71614859877d235226dc4a891bb09d21a6449d87cd126e2c744988ba123821d5436c83931ba21e148d785950b4e055c2af913507ca0b0c3af87151c521a542f384270b123e34226458592a246ec2c2833d1e36468a4a8d1c10d3224bc5bc87bd12622e8437488c911f225448db48f9877a366a2c2d1c10d3224bc5bc87bd126e2c7449887e50eaa312437488f90d4627f48b286eb16aa2f2c3b183bd13f6320c8db8f57107212bc2c28be093f726dc3748c49238223e435186eb138a27f434c892f16f21ef44988ba1179625c48dd84e90bce1df41c98dd10f0a46bc2ca85a70abe192489a8b9713f61a0247cc21b23821a644978b790f7a24ec3e68937163a1d5437489b70e7a23e46118b19077a383c8db91a300b2014c1c981a91c452c668e08699125e2de43de893b0f9a312437489b70e7a2c6448a9049160e46dc42590092399383e1a2821b1c1e3b1434c892f16f224dc58e87552382308c3de86e9136e0ef41fd91b723763c161c985b11dcd383e34c892f16f224dc58e87552382308c47c87bd12761f344988ba117ba312437489b70e7a0e3c6318bd9031a0ef48db87e300b2383a34cc699235e3c142a591b09e3726dc195833107f63b12782c699235e1ecc8d189b70ee21dd434f90b306560cc476283fb23760f2c8d843fb809e431c27485651aea115c1fd80d3008a047234cc9b71e361a7c8598f050eea0cac19e833123463b142b186989e0b3c6c8e086a32292151c859869f13f6468c2a991b093f726dc274804f08ae104c20e83451e0a037406a807104260b6c4fd4f05936e35d402784e91b6206d40388fd305b23c1278dc9b70efa1dcc3b8832b23520cf419885470d7a468c7628699a0de013c06f90ad1faa3e642e891f685531a6415486949d430ef478d4d2386863e221aacea10f0905e606a811c82ab17a42cd8931125e24e45d08b7311da1e1413e88710a9e13dc29f815510fe348c444857b02f202cc6418355220d47763758bcb16aa3d5c25d51d5a3821ba462591b6991713a46454d9f8b4e367a8e7c5951dcd473616983e2a397131c26085889b5f153c6d751c9919a1a6a8e3c6bd0ebd47063718aaca37b20447ae51bb8dc62a828dbc6eb0dc63bea7e7c6071f9d46c63718a86a35f1b8c53b51a9a35e46a452151afa1f646a619d8fa4a3471b8c51140b98172064c00f40b98172064c0a24ff385b6322a611cc230e663fca8cfc771174622f27d1c603077a1e827cac38f1ff919ae3358fa29d2f3ecc28b8e971f29394e2fc8e52978b18145e25155a2aa14626e1c1dd1b8623f28cec383081632ea25bc4b7053e1f8a8ccc91d056143be2bc862b1fd20fac2528d8b881e362c26d50738b6a3fee0648b9091c73f2c4988ba10b66238c5a14f819ba2006c6418cc11a2e1e7a707c1571c1d3d6e4828c6f10811bc6378838b03ca3d8c57d4be7877a2f9a796c7271e270eec3cf4af795ca2e8c57b4e078bf240243164131970e04c47fd4dc38ece1dac6e14c4f92622fc46274d4f9a9e19dc33a81dd1c0d1b4e36986d50e3a1c6c78947c58f8a1462674ce6519d1300e2a48c0295f3194c57c46af8d4e43ba31ac6af0c6925f6356897c98ef0cbc63b4d2b8cb63e02350c54920e504f609e8f5a828f1a8469540d98ba63cb2043c0d9010d04de09b8086827b04f404340d581aa021a069c0d3010d05060a08086816f02dc04340a7814e021a010c021028d05160108144803f007c0a2519795ce1dcc3558a3e976b165c5da4c4d81ba17546264ae9809e2ba28cad13d15552df65648ac1123e2df456f40f3954603cc5124c4792ee315c62390a8827304e40434c4589da152c6228fcaa32713b42a589e69687152c2768b431f9546462b19088a2331e5c3478377223146063b585550a3145e63b387810a1219d2797c6b11e5d05560aa815d10fd45d606e85cb0a59) (q (ReplayFast.packedGroup 6 0x12645f982e516c22d2c1828d991d5a02f48498e2f0a5a20ac2b08585000e269419981e88b0b122424c886b070a0b942c285ef1111161633186eb0b0918764e8899315e516164358e2f0d8e16122f7c5711c6e07044d345859bf20d8a0e2c27b21ea0712295cba113f6421a286cba118c621ac1dc8c3302a22bd424482e5043a222430c85710b6d126650484991742161484344999742421c28689ed0db214ac28689ed08421262295c3350eae2782286cba1199e282428684ed13e1143628682e5070a16845d090870db227d45f98b87111214ac062830903ae19a44fe802713e21a3c2a58e428a570b944448ba1210e01cc029886b0a56203c09786c7134d14ae172888900aa2fcc4158c85038b19a40e2450d97422844843886b17e60e14172833507720c14246850b17a50fbe210855f0a5d0cce199838505ca0c1405e8f031ea22574644821b05e238644da89c507de2704210855f0a550fbe30c800887db0fb41f744d58b4e3b9a268cce50f0112c60fc8eb289570d0c07243e98d5629121e1cebf14890f0665386150b110ab63b88b710e91027e3438f090e2101365638ac31556027c1568e51009a2ad41e084211502465460c894717ba337c55e43c1956a2b245638aab213224c449b8ba1123a35f454f802715ea296c34581fb157a0ac4522404d9586027c1568e5115922b1c1f48d0b120e24e45f5892f16e624dc48e893117422b245559195078616bc2d885ab0b2a100c3568a1113360f045168531067a06bc54880bd01fa043c3ed87d5112601342068d3b0c3a35321f4cac9158e241c4988bf10d5a19944e343c394b6476457b42ad813e46e456442659c46037c298409f8786099453787af158e2b0c555899b13b2027c1568ab508922a046fb90c3157a15543538cdf0cb61c5c65d8937125e334c5bb891d05d60bb41f484d11bd911262108e230a6203845d68bbd0f310ab604f8ac715861ab41568449162624dc7288770889339443329187158e2b0c3568a9f15561dc42248931126e21c43f28b1d123a195456186db1422266c4ec8abd190e274c60580471cba2ce45e4874307d60294834916a855b2b1c56186ad04ca29bc04f8a9f07862aac2aa8ce70b2e13bc4988cbb170e0ab428c449f8bde2ed223cc659080f0bac669409f8786099453787af158e2b0c5558a11133627642b4893f013e2ad454086ad0aaa339c4988bf1230e0ab42038e1320d9112626a871b12f9101e20486ad19ce24dc48e89310fca2e1c36d85550caa316417582ed230200442d688a71f2609b45e486d50e363082156c40912761f3449b891d0db61ab432a8c5903ae28444cd89d9017a143483682eb05da0c6418b87b506ee0cac1a08e1b055a12ac64d43c384ca29bc5638ac314b64764203893117e60f0c642440795ce2af21e1c26515561ebc52d8b63158e476489183c3150229bc1bc8ac3080e2ad43568ae51cfe19544b489310806222405e8fd11651101e10d86651cb62a7c1bc899b13b22af464386a72156432c498893709fe13f45f9891d163a2f24605900d0f610f0e10d8a6f06f22b1c561899b13b239c4498893717e6247458e8c85060a03141e18abd0d4e101c64390cb179238e476d4407837e2c12156c93b0f9a2f74164900b076a1c7412c82ac878729bc5638e7112622fcc7328c8517e228444ec866506a2461a180c76b05ce3e4c28b426595561ebc224834b158e2b0c508899b13b20c0455a864b1f06021454f8a812186296c8ec85551ce239d45c88931125e03345c388710a2e099417d838b1c5e334c3318f5d0f7611e48de426584ca1a9c55e42659f062a0455585550c96430c04291d91ce224c45c3851712761f3449b891d10e2296c5c880cd1cea2a7c1a58a111336276413290c108ea0f0c7ae866305ce258a1e1cc87179109963f2864b1f062a7c85f8aab1422266c4ec879321be1b64384816706de0adc1b983b304ca093c1ee83df037a0b2416781a7217a1b4a180cac30cca1ab41e18a5b073e36dc3c98795093e01c41488fff050e4044050901f06e60cac04f83b30ee639fc072893b06020d1c3e68e1a8787195436d86ad1422266c4ec83310ee639fc7cf8931126e24e449d87e5123a1f341e1840686030d2c1bb830109622a02203c6ad06621dcc4988bf3125e19541a58a11133627646698407015e13fc2798305153e2a041bb84b18b921e52203c3311cfe19543568773125e334c1f68937123a24c43f28bf30db63e7c0ee81e50f7e004441f8895080e21e4705840c880f134423c90fa878707740f286550db60d2c17482fd05f20f0c43c84d1080e11e438e87bf212a1b521e1c6550db60d2c0d683df07ca1fa41d982c9024605fc1ba83c3049e21f436986d1096201fa224c34b158e2b0c508899b13b2165485f8ab50d5a1e443ca86d905260ddc860839f0caa2cdc23a849d14b647647cf87731cfe07940ee893117e61f947a78a8117260ba443c859d153e3f446138449211921e632a87df0fb620fc3dc83eb10f243ee36a871d04b93d3e2d685151e9e0d427aec7c10fb620443dc83eb1eb92f1e3ed87d5178d431e06a852e9deb17243cb4def8dd24772499c28f02de01c2480c9330e6a0eec48048f58dee23d40884c65a13e37bc4aa4c5d982e3bd25ddc4e5083e115a2a4c95911da25545cd88b91a8615245dd8c6518b9) (ReplayFast.packedGroup 6 0x10649b8964807b00f44ec403f9d6607e461b403d821a26f427b803f007a01042fe810b0a8904364e8810d1382153c4ec8041007a17cc2a1803f021504364e889d9007e010408689b50a96042c80a410d93b21ca42df89d1007e010478789c50d46303c6a08b1d126e1dc42a989a523ee0cc44d6410b918e2c745f0409d8e523b3c1f88f3e81374314527409990e23a7204bc69f0d0e2b4a03bc08f1fc501d66698c1c80e716cc6ed403b80a600a401d884080a7014c50440579c4614c42118d4b0631015635686db1eed014e04e807700ea01cc02b805300aa025c4f2810d01321dd449b893b0f9a2f6424c8379141a27a45088f87125a2814353852a813327c42a589ed0a8e043404b89e5013a026c04c810b12761f345ec83e309320ddc1bc83b3141a27a42e9879706da0dbc18ec2870639042e04e877314021a7c08589e113e2154c4ee804f0a9627b42a3810d012e279435190ab13fa2d74502410d93f20c9c246809d1dc1025e08589e10682043404b841113f214ec2c2448d891a27c22c2c10d013a1dd204bc10b13c2025c1e189fc8a7724e447689f11bea12362f98a10812f2774086810b13c20d0404e809700ee01d403980570132014c02a892d185e24e45f5810f017a0c5404e810d185e24ec3e6848c87870d04715410d821a27742a989f0821b042c4f089f10a9e152c4fc83ef13d902761e189f9064e284403b807500e6015c0298055125a0f0c4fc8099013a04344f8452b923a1c64795434d869a24c21e1c3c3067a27721e1c3c30656104419889e48823042c4f083ef082202f44f889ed09da026c03b807500e6015c029809d00aa1594027852b002a100c29d8efb0b6e1af42c245b780aa015c039807500ee014c08589e10aca013c29d8efb013602741fd8585940a1b6c156453b8d762eec0fd90db0d1d14ae08589e10d3e0fec50286a7140110464f6810b13c227c465781f703da159402787d7023a01c4074804509ca104422b844f0d3e109c4a543ef81be0fba1e1c10b13c20cf419889dd13ca27c42a583c313da0fbe7dc81f71fad042e504833b021504362f98bfe82172844039807500aa01dc0298057125a1ca4039807500aa01dc0298057125a2824355852b021628343b9893b0f9a0fbc0eb810d13ba2f6424c837713ca0d0c189410d80e601d402a807700a6015c4968a090d5628443b98937163a27c4714809712722fac04c8553021a14ec25d452b942201cc03a805500ee014c02b892d14121aac10d8a050e3e3cac48d8bdd232d042e508807300ea015403b805300ae24b408589f91f0e27a4394876316f614aa085c07300ea015403b805300ae24b450486ab0f92284408589e500e601d402a807700a6015c4968585091a0e7c440902b13d11616039807500aa01dc0298057125a025c50486ab1d06075c04c831306320d0c05e89dd0ab62fb43bd410b80e601d402a807700a6015c4968a090d56086c04c809d05e214ac49b893912762ec447687cd1c4a1bf408587a913f22f641bb87970b2a18cc193c54f13e1042e5088a090436042c4fc8d1313d2192c7c189f50bda272a085cf8713d20c9c4fa8a1100e601d402a807700a6015c4968a090d56042c4f8452b941201cc03a805500ee014c02b892d0a1b1aac3b9450b8bda379224cc38f17b112361bb8bd887df1dcc5b58e828787154c2a589ed01be2772199cac91de63fda108c04501750766802862c82ff2aac2aa8a8082a305442d385a50fbd05463c2878107261bdc3ef40af80e217445ef4007870a0b941788bf302a22b1c0038a45078600241088305156a02f40578e6507de2a02057c2f102a22b1c00380090c322fcc1c282e507860c140578a4503b238fc4ec802d09322e84843878509121f0446d85850b6e0314199400782a22b1c178821b02fe12348ec8006891b05fc10d8151015e00b424c886b17420e141728aab16de421c3c2827b09121f04408848d0a16002c0e0871286c7100c299417f82a22b1c5f98ba1070a0bc43c291d91b310546286815117420e143c28bf305e2344c6e9821d02fe0d8a286c15117420e143c28bf3043614341988d988a1b0ee4246c0af10d612340e0850a82a32e8484383850f0a1224057827b005a126443582e513a20ee42468c33038205443e08c8311b61b1c4448e390a16086c286450b815e2e84843827b070a1e142448499005a39821b1cd99000f0b9424c80af005a2e841c28785210e12240e2888904f618645f983050a163ab41b18007136905fe0578ba1210e09ec1c28785091200b424c886b17e60b941dc833518660c146cc86d30a1605fa1b1c0af1742421c13d83850f0a122401684990bde341a07cc0f90d1d0cce01585b30a160ccc3ed411b8aca046a0bfc5711d5902be5f982e5070a0c240158d3d093221ac5d090870f0a12240ad80af0a561f0440887f50e220cdc44486c706ba0d8c0bf80ab0cd204ba388cac705ca02bc1dc8de115711b4e5d0908710d60b9444483b91b2514ae5d086eb210d02be2958bf305ca0e141848ba10f0a421c69e84990dd602bc285815b0b2a122405e802b0f821fd406883371c9629f2334cffd01a117be5d083850f0a169c8438489093221ac17285ef038a22222c2c49917420e1484387850b4e161484943339bf62222003cba1210e140c3758385192a1e142ca84890c32))) (q (ReplayFast.packedGroup 6 0x6440bc86bb0d7a2a2434f824b01862b342a88acf0a8e037c4cc80df017a2a1c5428a8b1506013c4bd81b9066242ac5748931126e2fc45d08bf310e21f9448e8b1d028e010c00b8a8f0a5230dc144804507ce43945cc804715f21c5c14a8f331cba1d0c50480a485130d140f5c21303d60abc0ea419182f21af454586bb150e092c2a8804f159a151c201819101be44b44cc4191868a3e620bcc24b159a15442a381790321092e2a88acd0a8e0374658816d0a59064602783450146006410a824b00e2107422b84970a5105e62a8804f068a2b342a3819901ee39bc08e8a892112081c10980df150e03544cc8413066235cc22940c38aa2013c1a28acd0a8e45d401381910146030c00c80f715d1028e027834505aa01c405184130496084c022817884970924144824a85ab107426e84568323085412582d50c2e01c2061c547159a15448ba81b90a8e15441a2804f004e06445488acd22ea25ec06180f714be047434c8627077202f44cc8d37151e0cc44df41919b8a438c30a8191023d189e02783450b9219747868c271e2e1ebc20e8413133a01c406a86270f2d32c61a28db0994f0e4482e894299372f9c4fa43fb8d7a0fea0b1c315062621141b9807701ca058c00f814501a5323639287dc85af24d416b4c838122023430a4c67829e20cc10741ab9dba3bc40d54c5f896e1c4a494c25904aa281244bc5e70b16371a3f5c89b029d12b602f8894807f1aec2ee8bad007d11de38f85fd12ea25544ab8959193224a41f884ad123a1c7c3a180470e820b3c23b84d9115622b444b87db0f6210c409281a3077a03b43f54b198e3e2c62621c0870a5930d620e8d4a95df176c381841d15dd307644587dc862f037c1a381fb062d2f062118c1c96d71ae43e1c3412139189e10987c28c431f6c79a44bd87521a32240c6b71d6509be5e08a5a81df03bc3ef40058d4e0014111c65b0e3e12f43ce895512a632643f28695095a0a52002c6a70e3e310c3138c2d000a242c48687e517ba252448c87710f021d043108480800b1a9c5b58c35030e053c41987d9114e1f7438f82951e6600144a3894919322f7448e87b70ee61d0c0e38223041d00163c1878102ba09bc23d856b0f62001423246278d4e25544a9895717ba2e843f2891d0ee21e0414a874108f6189c26c4c43986a1a9c5b588ab077a1f6a61ac6a70e3e1e7c5f4895312ae2e8448e878307ae1d0a5b5c65b0e3e30d44ab880d1da60a8c5b58d10986b1c7c48e8b1d0e860a6c3db4c338e3e24dc497891d16f23b4c3a14a1394260062085c1fb0682042c8084c1d8dfe1a3a608cc3513352fb6512855315112f665118553150d2f4e0f8841d00e12f1e13c8bbd82ba1f8a061c0c3004604fc0468a13878e395a299d0b309a1074e4fd878083372b1c55a8b75157904f62b185328187023c509819d0186329c237806d027e0dd409e81d31dda369c0cd85310a522ef41878328977b158c0714bb598222b125b8c60d0ac2162425c864896df1bac374871296d7249c48c4b618b0215f44d3859d0f9124fe4d0893e96bb1ee40a74b4b86220c3c1264b29871a3e7230ec7df0e25135e3ed871282a3174426b807080a7014c0a8430180a618720e2c053038900f6029803d06012c1e01e80531eb92c0e0298bc68bf700f402985fa8a9300f42a44131807a014c0984af7807a014c7f04af380a637ba578c03d00a63fba508c03d00a63a7a506c053007a3a5a504c03d00a645aa502c053007a42f2500c053007a353a25bc053007a12da4fec053007a3d6a4fcc053007a36aa4fac03d00a63e02452c03d00a62292469c03d11a527ce029905482b3014c0ac49f180a600f475349ef80a600f46ac418d80a600f40c649ed807a014c7c949bf807a014c4df49e980a600f463349e5807a014c77749e380a6310a4f0c03d00a63a3a4eec053007a34822f2c0530bc92766029909284a3014c12844f5807a13d24e9c03d00a635aa4e8c03d1bd9258601e805312c1273601e8053139910ae01e842a832f014c01e81968473014c11c444780a600f422349cb807a014c67049c9807a32324e2c03d00a633024b8c053007a25c21acc053007a0d624e0c03d00a637e24dec053007a3b7a4dcc03d00a6345a4dac053007a3d0243ac05310e926b601e80531bd1269e01e8e36934b00f46584351807a014c1a8434980a600f41a441cd807a073208bc053022d25f601e805313e5257602989ee9237014c7ab48c7807a3a4243ec03d1c7121e60298e409083014c01e8ce88fdb00f40298e7c8fd3014c01e8dfc8fc7014c756475d807a014c3ae47bf807a1efa008c03d00211eee01e87ba8f6b00f43da47b9807a1ee23efc03d16051f7601e805315e1053e01e8053029d1f6e029803d0fc51f6601e80530fd91f5e01e80530fb901fe01e805300fd1f0602987c08f9f014c3ef405f80a6017a3e4c0530fb51ec60298b068e27014c641471180a6278a369c03d1b7d19a6029803d0fb1192e01e805318bd185e2e38bde8bdf28f451d87cb147d16de265861685df00f417745858aca3f321ecc3d900e1150e06983148a771f3c545452b8eea3d2c8a444818902136224cca7b11e629c2246ca350d662a2a208ca8f0eb229fa193c327146a259454543279f961dcc51986b314f5043627785970aaa2e4201ec9c9007a26e2085c6ff1b51) (q (ReplayFast.packedGroup 6 0x10842af84e908a6115c0fc805088a7157c227c5d115a9111605182d90031110e06d899087fb11742cf8578878f24e4476892f16f2381a1e0c4e9078109ce351904904e643821e0c7a90aca19440d081b5133a1d843cc82c3168d0ebe174812c86e3068c1de8750866b3e8c7a187da860f1ee445141b3859e3e6a08fc1b301ee047a16bc7f3029d0b567c88c62859b12b420742af8e6607ca145c0ab029a04b2144c12f04972f443ee42499742074a123cb2d19a61b3c36882eb0487118c22e82550c3909064a9887112aa22e42d18519029a15ea0f9cfa311661f720c9c193036106665fa87db141d064e3eb8820831f136402f88b0831722e48aa40c387fa1a1a03ac83b0fb9018606280cd0c39009601280130ba61e5a020cab51cfe2b0a012c0130ba6151c2948413093a100c00980610f521b6401285471aae0104387892501aa0a34148828700ea062c569917f0ee624c45f89187018607520c5c0d50ba63d546518fe323962dc4089802708a901d620187a90ba6133c22184df088a18fc593858900ea2b4c8bf8773126224dc5f8891d230e030c1238d0513762c7c3a440c39376432452840618026174c3ca404197b239fc6c14025a282004e2a38acd0026153c0c5899900c2086c19a802522122a940208aa101861dcc4978b791e162a4c5518dbd1555030e56680130a9e01045508025154a018410d91090316266419a854723161dcc4988ba1129e2b52020c0130a9e009455280610436062c3328999066a40f45528b13008100960c5899900c2004c2a78983159e2b342a3802507ce104c0c79129154214bc05e81e30d620cd429580c312621da417382e917e2277c33c87df090e38c20c7cacd004a104c2a389ab0db201840c589990026153c386824115410096566818f004a064c2ca8551033206e635b9190832717744ce4025831e16540c5899900c20cd4009854f0aa22b342a380250ed234a48948aa10d62078c0cc85dd0326431c295840320890666030818b1332004c2a78aa10d620cd466b918a8327176c61b85c9218201d66518f54804b063c030818b1332004c2a78acd0a8e064c03a918b004a44a45504025804a23ec5ca819880eb172454984f70a5e100c2108aa10d62078c32a80748333078c19a838f0605064e0c5899900c2004c2a78551159a02f406e90231542030e19a80c2831f062c4cc8061066a004c2a78acd0a8e2a8c355877312622fc456a852914162a82030c0130a9e151c5668551147201840c9841d031e01c456a8aa1080603740c589990662066420986550d7a2b54550804f068a04740228aa304261a8c124877303ae41120ccce7f1549064e009854f0a8e2b3451c80610a51063e009854f1472063c8c58547159a01840c58999159e2b545508aa30d46260c4f489312199063e2a38acd00c21544027818f004e309c58d83c11b8a16220c8c3b91979063e009854f0a8e2b340308ad51542062c4cc83310026153c54984f7159a151c32a818f12aa06445528ea31cfd064603780130a9e1c143cb8e511b8e43046e48a62831f01bc5ee884715ca34a455290c10e0a1e5a030c551068a151c566855102da013c0c589990026153c1988f99017a149c0c88193023e06e40c7806103e606640fc8283051e2a841b88d2914c60de455186a312d107ce047806f154a39a4275869f0d76113c3b98aa11546109c49b8b1d164a303a0c9c551009e151c566816d1f32149c0c8806f017a062c4cc80130a9e0cc42ca819303322a94734869f0d76009c3b98aa115462a4c05c8931126e194c27b8b1d111207cc694828b01260dca0f9c243040e2a8c6048aaa83331af416d824c832703a40c589990662004c2a78551159a075c0fc828305220a3c550819323163bd405c8199060e0dcc69441999dea2a4c27b885d17e62dcc4988ae5154a1af47a68dc71fa9064e1988c1e8323062c4cc83310b2a2b342a38c3700e2462c24b838f19863b9a0b6c0dd02da36c20c5c0130a9e15445668547031628e40bcc04f068e05e4326418b959a154410d819082f33b1c34c41478f9e2142061c6b103c62e3a030c18b0326047a009cacd0aa2151c06181911332004c03086b72111018651a8a8700c24634548893117e62fc454381e30d620cd48e289df0cf233b436c84030ed614a434185951506371c4ff4061950e1ac419a8a8f1e960b3449840139516030c51a833b159a15440c8899912ca24c45f98ba1002612344bd8547033214bc4d58529028e1654543806102f23c2c61b81f301aa051434681d7126a0a3c642837314bd066654580c3146a0cec566896512622fc42018421226506462a390351ebe2edc06f8f89195e2514297817317a505e65d0859519f101865d68cf88027030c5458acd0aa2151c009842115aa2a2429789ab0b2a037c4cc90ab12622e845f9903f01be30dc5d681f30d1a075c6428a5f078e0b5a009c55101ee2a2c061848d146a2b344bd8547150e051c0bc8999206a3d7c85689a31f1214bc32783af00c21e3c0094179989e412a0a3d04b126e2ec44988bf317e20cec2a880fb159a02f406f899903c61bc4183830b0ed20e3458186ef13bd030e2a88acd0a8e0d1402781790d7a1aec5458a89150e030c0ba819901ee39bc08e82070426037c06a899907ce0cc45ba8d410e421c8c3f584308187064456685470a5e) (ReplayFast.packedGroup 6 0x28438585d3153e054454d8a950db61a9c54f82230e2e298483b8797149a3dac1bb83312156065c7148b7518660b9c541860718cd1c2e4348a9c82a32a6c1dc887e81432a642af870b1aae054454d8293050e0a4454f80a114c244fc43fc05512462fa2050ca9b06da02841d98a4d06622fa2384ca971536036454c8a7310fe1b644708709153a001454f48e188a629ca43fc45308422a5c54d84b1146e0cec346855f1536075c0fe8a4d22823abc8558a9d017a24c41c78d2489631aec25840d9952e29cc2af84e910fe2a5435b842108ae03641448a3715aa013c2e884970e023aca06cc6b7084213a42af844d084e0f0406c8a9d06ce2a6c3b98937163a12ec54f487f878229cc06c8a9d15362a5c30c86a30ca621a654d83670ee624c45d08bf10cca25fc0e99043192a0e0c5e34799901a2a7a1e0c3c1152d188e1b38a9b150625fc86c854b1ba218a21e0c87f07822a7c2f38d270c451a0e8818c428c470d9c54d8773054a1a0a1e0ca9b10fe0f042dbc32b06760cc419e8a37149a0fec50f43c187822a74470892f16f221fc54f85e71b921e621e0ca9d15362a7c43f8a830b6e179c2a5855314e6287c7c3886914c2372402a895b149a1f3431183c091c31dd454d487f953e2a6c54b8a830bce2a64353887f124a238453949258bce21a42af8b0b0a522a54201909e9247188c52648e18a9643aa46ec343177e0394800487f95362a641b3887f15ce2a5a43fc8dd15311e667c38a608f131a9c54b408995360cac1b3833b06622a7451b8a4d073e0c4c31181d703f629cc2a580888e47293402a8a608b6f452c2db472189f62222369c187054e190232ec4e90d6e1d6a019c0330d62078c64e41978e7a2a6c54a808b0caa1b6c73f89691f3e100c0cb8b9314e50a261448a9a8c131bdc3d844d382ae1f8a1b3c4d306ce18243118a728c4f2ebc621462395360cec19e8a3707de287a2f2cf290fb61792304c4d30c4618241e18a948c132a6c30484d306ce188c195865d07f62a62311c62315350d9e54d83670c470cec51b436789a60d9c54a81fb15362a4c3118a730aaa1df488791d306ee0cf450f86271f890d9e54d83670d462a5a1b3ca9b1526188c1b38a728c47134c54d81790c130cf450f434d869a1dc20bcc56302f1134e54d83311499113e2b186bd08890a9654d82a5146e0cec1448772854b2a6c54186b7089e3f2c1528a730e0244a2227ca9b06620cf45268a1f03f6110c29a42a595362a0c3ba8fcb0a8e004c2278a7282ef29cc0628a83152e1c7c3698697193e05da116c0bd018e033450f892314e501561a58055030344fc54f4177837e319a097c013153501561bc8a9b066208b449d87cd07be0b944988bf3060a054c0c08e0d07ba3fe4642886b12fe0d7466a81c102ee02ac14c812f101e204441587c10fae07a4269871b00a908b60c08a9b21562a5a0c0c37905ca0d2c54d8331153e44fc03487631b922f540c083df07ba402425b829f0fde1f5c470822d12621c8c5f9886b0c120c144208cd5035a06bc6b7422d95362a7c1a5913f00d21d8c1bc83311b922f540c083df0eea1dcc11682898d562a5a0c0c37905ca2214441886110d60c141ae8cd5054a0604055814d051108b654d8a9f069644fc0348bd51b921d8c1bc83312012188c116888307ba12dc14f881d10922bc4169855300b206c2116c37905ca2fcc435830506ba335408382a513c901a61bc82e5066225544a9895b10c22f7443587cd190a0c143b9835d19aa0f7c7fc83dd045a054c14c8177015601a2311c6230e411c8e39987228ec32124169473395360cc453082e506f224c45f9830512761f344978b7910d62a7c89f860707ba0f7c66a8153134a02ac758472194c22a6c541872118b51c8e5308721925e2de46e48a9e8ddb1adc82846998cca1df489a46838d462a5232eca9b0dda1ab454190a912622e845c3854b0cba4364039897f0d061c4c54d90a9125e2de454f8f2d17ce464c3ed4683953642a44988ba100cd19762da8fad0f11193e4978b73126e247456580651a8a3dda31fc54b150518de28d8be5019d18a63ba892f13ce238c26b46178bce371c85786368a4b015c292868c859b01fc8884155926221c45d0859b1afa433c0aa42658ca630341548c66820b169408241ff884609920bdc32b213a08ea000c00d00020b32082c8d1128e07fa03dc3dd02f60f92014c33b1b1e1acc4b282d1126e24ec48e8bb10f9a00a430b85dd00f60f747d0877f0f6232e469d88ad020901ee19d82d112ca24ec3e68937123a1acc2ee807b1a2117761c991f480f71acc19d8965126e247430b82d1176200a449d87cd12622e846c785dd00f605ec1f2877f19b1185e3798b84805300a401682348bbb0aac19d896512622e8438d87db0e260e4461d43178fb60e44389418b95722a8c0c58e71125e2de48a68dc883172a8c18b8a790c5217740c58a9722a60f4c30b85970bda048c5448ab90af63bc42934629862e29e41958aa31576046455c833b0aaa28f40fd91d3213a0ddc313c69f1749185e1d98bbf22d9062e551831714f2177454b91531572165c19d8b9d0aaa28f40c589548bbb2ae419d893f14790c5e18b8a3d06762ae22cfc95512b62f743e687750c520f7a295c9fb15e9149e2f4887e89d701fc42844dd8ee627a449844ad8a6202f488c44978d6e)))) (q (q (ReplayFast.packedGroup 6 0xabe2f68b9d0f3a0abc8b6432586623ea2183c71d1c9d0aee315916307061c4a02bc53100ae108c3428ae285131ec48184181871e0cc463f8775128616c42d7892f17ba1bac5bc89bd0f6223e41dd818080ab25741748720805300a46e38054825f083c0e3800f191d015654b8055149a04bc4978b7917962a7a0b1c4db0c56458c2dd412f953600a45498c5b1505015654d80291526015450f855b067a04bc5b340a1994e1f6c0508d511dd61c4a097ca9f16f215b470240a192e2416c192405580aa298454d8343014228dc19d812f1be2058c54e82bb1a46037c144842306ee473c29842bb9536058c54e8a9f00522a4c53983cb1505058e1a1805514c204bc6f88a9b014228dc19d802915260e7c38381ff062a41dc53980bd0b2a15546b08b90825f02841a1805514c204bc1cf8d2302c504be0508a3715362a54825893117422fc43588343209e2a72050c029014207ec54a812f02f20c1a097c0a103f62a54014834300aa2984549839f21360c5469180bd21be1ebc1e78595025e24c45c382ba825f2a6c014812f0cd10286014812f0686015453085b7128e2f740508a9d0bb30e7c8e945b79f7216dc1894307860e2a722dbc05514c200a41bb839f1c1e2a7202aca9f1536015452685b706760cf451b8a1f0bb200a40978a9b0ee21a7c7e28029025e2a6c54a86698f8e2a5a2ecc0290bb118de6a5909b22490f6e32685db1a96348a135c3b9134a0f6c5e887b104d63b62311c3431a96426c42b45d9925e2de46e38dc88b6f2a6c0148a9f077215b43d0895517ba167e00987748adb00a46e344858772167c7838dc888530dfc78087a10b3e37321e0c8910fb90e1e3e489ed0fe618da1b3c1a701120f7a183c02914e62bb41b38a9b00522a4c738893117421a643c042a583b2012c1ed823485073fa4206422d860e11920c1c2e90f7106060c085f70fb90606498892f17422de4334879c8117022c38941778fd610ca06cc5af0dd2134205cc6eb070e250a050ca9b06ce1dd2045c9b90f3900f60eb81f715f62fbc36c907680532a6c0508a830a96036439e802901161dc44978b7901720362014c03d153a05dc5268a9b01422a0c2a590d900520cac19d833d146e287c29a81fb017a036c84e8bad0d3e1a34201801480532a7c0148a9b01422a0c06c8db91f9505de54d80d901422a0c1988fcb125e2de405cc0290f3100f606c802906ce2a6c0508a830a961dd449d87cd1f4224bc5bc893117422a7c5f38f2d0c4500a601480d90e7a00f43d540898306061c67e403d81422a6c06c8a83005202247e58937163a24c45c3892f0766152c39e850312fe2a7c1dd83bd227e06045268177007a16542ec8bef0f1e1e2c322864316863ecc73a82691ef20db4201822d189202e477182830d1e2ba48c9869f146e1d7467a8a9682ef06045268a9f077a0eec3be80a11536036454180891f9624bc5b9893117e62e1c5f8854b21b21cf430c897f152a022c0bb86f10dde1c243d882390ffa1f747be8e75085100f60c08a4d00522a7c89f877d01422a6c06c8a8301123f2c4988bf3170e2fc42a590d90e7a18644bf82a506ee1e34860847507822a5404581770de21c2411c803c8783036454184850cca11d452680a1153603647e5893b0f9a24dc58e891d12620f0454b871f0a0215b41688cf51ede0f9426781a10c922fcc5c380a112fe159450f8f15214627422b6ca37083e1aec34344858f122a6a152ca9f077a0eec5418089054905de0c08a4d153e0ef41dd80a11536036454180891f9624c45f98b8717e2152c86c873d12fe2a5404586f10c9e05dc3ee8fad079a1ec47d882ac83032a7c89f83bd0776028454d8a8301123f2c4988b8707660e7c0c082a58f2e2a5c36c80a1153603645418fcb12622e1c2a590d90c321a9c38f864f1eee1f6c7d88f34830316545f78fb3017a23ba044c0d90e7a0222014ca8301b21cf4014808981120602014c029153a0a942428bef07420e943914485953e0a942b68029153a028454d80d915063f2c4988bf3170e2fc42a590d90e7a18644bf83bb077a44fc85f839f21822a540458a4d08ea1bc40bb8e810e1212142db803d9f6639d401e89dc8e132f94066867313dd05de54d80a101b22a0c7e5893117e22fcc3788937163a2e1c2a590d90a0625fc3278f650fb6053c0ee81e302ee065a152c029153a028454d8a831f9624c43f282a48adb00a454e80a115362a0c7e589310fca0ddc152c3b301b21cf454f913f06da422c1278ee316722a52014c0a1153603645418fcb12622e84281897f054a0ddc1c8838f079a29342b680290dba16cc51b87090e36271454f4709926e247454d80d90e7a1d0c58b808a8adb028454d8c7b01b10a960508a9b01b22a0c2b68fca81b3036454f4151877a190206cc151152a2a6406c8a9b014225fc54182a5126224bc5d08b7923262f9c31fc9f507223b420a8c0d906ce2a6c050897f02a21dd4498892f17422de45418a9f01fa464c64d4151814218fc54d40d9953a054406c45b78a2a00d411c4485997619e40f2823882a32a642db8a9a81b32a6454f8151125e2de406c8f87227d065e2a58fb3006a146c24284090e261ee41748e0a82a32a6c0508fcb150503665418a991a12028454d8a991f962a7c3d08a4d1f0e1cca050ca9714e6186454d80d915321a9c3848a950ca6) (q (ReplayFast.packedGroup 6 0x1b9432a89930db221ac4388ad702521b24385812b0b2a15cc3cb837706c104a656383b9154e17b44c986e50dce2b5c3f28871069619947d28a9d0caa1b6436b84fd04b2096c2ca859d0d3216643cb87b107ce04a41ab87dd0ae2128c6a5847315dd2b5e438886b0bda1cbc39886c30d8215f42ce87b10fba04a42c0876b06c904ae2bd812b1a7d1c2e3b5857706c913f636b857904b613f434c457d8e5e1cc4360857d0252049c26b464b8d861c2c4dc4571958e29ac1dc86e70dca1954553899314ae0b943258ad710d60d7466a86c30ae234fa56bcac714d62b54553464b8772192c56ac9531925192e172886b10e20d7466a864b04b613f44e0412b94d60bac0954acf90e22b3c2318578959f21c44448e9d05d627023c7c5950f1e263254fd10b15152a7655f86db15612a6e01c8a7a953332dc6158cdc937f1b7455f45fb951e2b146228a7e81df13dc413882b0fb617ec29f8d4d01dd1c066728c94892f196c805912088a7114c4df902288a7125c2298701090124d61c887b081ff152c07f87708d1b1a1c34686bb1269055627b893102aa1ba48734a978e86120c3a34a95836a17143244a938aca028c2df83228e9b15843a6400385ce000a470c5b111c12a0e3548b188cd71da43354a378aa22c422dbc5b7146d17fe0d185fe8c2301bc7f540058dba00122f1c3ef02f115a62b485e2804315a4010401f8ad2007a0a2c569028911c62b4847088e715a423945918ad21842014c591005116262c480288b1b16340144141828200a209cc1390051171e2e380288b97172c01445cf8b9e00a22c3c5870051160e2c18028827704ec014413f827e00a22e4c5c9005111ae23580288b9b1734014460f8c1e00a2306c60d005117162e280288b87170c01445c18b8200a22dfc5bf005111a6234802894e700ac583415996fa2b12001c00302b128067498a0094c31c647b54a4da2923cda51bcfdf235925164a28a6a8caf166c766424189de0902051c563014517fe2ff86568823104456246f186621bc250fc55920e51d363d4874c942f41ec5624a0f9f862b12491c923132502be2af80ae94171ae482c40579c46015a504c47f1b150ff627783fc93ff1a8c870406180560182085c6b7021516162c2844c87ab0f5457b45df873e177a1fdc34307f503ce0798ab893e300b44f849ed805e27b24f1c02d13c527be2b2909693cb01bc7c249d1805e27424eed1a1158918de1a18636838b00b40e249bf8ac63132366c6cd158926ae1a38e2a93472f64558499997da2ae2246c48d1519206e62389928fdf346c55f476f9fba295a377d063154d0a7614e8ab88b6f3f0456241b7836e2b122c9d1d9158d162e7c78ac4898f361c56344c195ae29f2222cad914ad0b6662b899283731efc81341a58b1600a208fc331067a285c009809b23b20a7408f90eb14a905862c98028823f374c35e82d9009e0a741958027034a058408f84e91aea1ea475e84c9098e1d6c70f8fd315fe191a0b0cdd3004e0a740d291d9149e26648628a4b088a058483e890882c325bc0dc8a4909da2f2c73b8b5712aa02cc5cd81611df111165258a4f218a266402786bd148e09bc1dc895512b22e6c5ee88ed0f8e29440dc8a491806375421380e908aa2ba42678d68834b296c5258563149213b42b28a4f0136151c4b780fb0e7a374c5e58e7716ae2f8c4aa8959016622e45cd8bdd11da3be448487c71aca10b40b08a4705d61ed43ef87fd0fde03c40678bb91ca6146c2d48d8a82c31bf421686bd05b20d2c17781bd0d0e399c34484152182416411085b6804f0584013802913220cf450b829d23b2268c3774161804e206c0b0402793220a7401382bf23b105865258991067a285c14e8dd30052296c4ba895517363264027856502c2109c0d282bf94aa41fc00241618bfa36543b784ba804f264419e8a17053a374c19591d91346292c013804f1aea13a42b28f7f08ae047c30684c10992100c7e982bf0b1619240b0844500e2292420f854b13f62c8452849a3949626645278bcd079625545248bdd037224224c8ca5906622b1233fc21f157e2ae45588bcb0cfe2ce24bfc6a70d2d253e5608ac521d62aea4a2ca671a82299249fc8f911661f6a494c4ed0b561e1467b8947128206bc0d388b917362de44f385190a7e3ae4492c8b304a1248e0178987131625dc4bd86a323bd24263ba87c706622942470c393035a33da467d0b3237d224619e8ed690ff1af480e48698d7a013c2b28f7e90af049c38947bb8eaa24248174799958a2cbc558478b85d213fa3c4c40320c11d7619e8a2c8193156428b8519019227b2095c99314d604ac09384fe8e671b6455a8abd159229148be899d126e46645614723948e29b463f8a6a8e432b1c3b986a315791c7671187948d3327042cc424789ee1a6417582ed0f7e091c41688f1122e19dc5e481e68d3313dc34c884701da242c38e459996c216642be471d8da224a4367470b82520d8203ac07504b91bbe83f881b1a02293a358ce9b06e51a6627b90670a7d1a164678fe68cd32a8c8fd8a788b6f04dc1b9456d834e0ef41ef455b805600b418544ff88c6117430e42af8eea00b439e81e503ba078c4978b79055e334c3298abd22da2e72157c93b0f9a24bc5bc893117e613bc4d384fd09fe21343da87bb0fea0abc537837920d60c140d781ad01a1) (ReplayFast.packedGroup 6 0xc7e5628ac70ed62a9c4c986d905ca0b9c174831f0e7a057c2478955117234c218fca6b158e2a9c55f87af1e4a20343c9895512a6430445c88710b9a34c428c8a730a2d088656380fb04420d7c52b800f23d2166456291e9151a03ec3b58ab1154e1b645cd853f0166152483b84a70b2a0c7c2ba4549954e2a342a48ac50ed22ac436c8a6b0c4615cc39e86e10f5e05922b9cab11cce2afa253cb9b0a7a129c45c9077010a16543d785170e7a3534504435fa3d22a343b58aa7132631a41af88ab080a2b1c2a485730c3a25545cd853d094e136a30ec8f9116606622b9c2e9158e0c7c8f48a8d154e394c2b98b9b0b3325546f1457385d20b9c3b589930a7a14fc07887fd0f6a10b455c431f951a1dac47588e717362de44f38fcf063d15262418489090e15d46158d42880b1b8436f871286bf47a45468aa718d20ba4173876b001e264c3ef835f071609dc5638405110215241de81a707c115263fd80f1137237fa202cb7913ce24fa1afcac5151a2a9c4c986d9158e0d7c2478483091210146158574891f017c48986fa86bf1cf48f48a8d154e2b1c7928c2d0b2a1522110d1e9151a2a9c4c988e116de08841c78929158d088652b85ab06862b1c11088730e5e24fa18fc76b151a47a4492853e84431dac3b4895512a622e45d08cc90a321e1417d8a5681ef152452b40b788b21622047c76b0bda3e9c3ce400f801e1dac1af808f158e19947d286e70dca2a9c4c986d9016e088417382e902be25544ad88b917361f3418f82fb05ee0334065856d0f82200407880f6863f140c553831f0b5a27b4566851a863f140c5668518844319947d2808f06be295c1108a6b14ae140c3328343063e123a125c5cd00e108861af8a6b0cca3e9436c90770dca1b9c047800f016e2b1c1cf85950a062b344c688b503a32de40afcb55157104ce046822100ed02de5358ac70cca0ecc0af813314ae41dc1cf8343203e2efc0b38313062a211411081d10c6e023405b81450b9904ce281876b154e264c17382e9159a0ef41dd824b09fa1f6c3eb87dd0e26204443c8d31019a0e345c388b90fc223a409985ed1ac9092e39785f70f3a25544a988b90fca34c43e78713107e1f7c12e845f1655057e1de83bb0766140c3b58a6b0cca2a9c4c98a2910ce123c52b80cb05ce0ba401d88790b5a1f744f6872f0bee2c3c28d403b877a0eec503803b0bda17dc12581328077032c19781af077a0eec5038c750f8a17dc45f803b071a057a247c39f203e2efc072831506320d04422400f811e11045638ab906be023c3738655108e25545aa8ac7154e2ae46e78b570bee17e42f98655111223fc423890b091e0eec3ee814f1076226c2b8825d038e003c2188be08ae31f7444586551656323c00783f109762f843528c66891f2a9c2f68c06889f23e44dc879e86bf47a432a86e7011e1b941af8ac7069608dc2ab8954888313b4546435f958e373c17582ed0ec6256447691e906bd0ebe2d6913886bf2b1c1dc8ab9032b140c5538993151a2b346018d65085a18720b2c2e514ae1dac55389930f26352c3c885950b9a17b46498acf12a503de4438a8c811f19947d28a7d158e2a7436c808f0b921e5c1bb80f714d60ee455c8b5512a621ac0ba85310a5a05940148123186a46d20bacac714d60ee455c8b5512a61f9443589551932373c1bb865506ae116418486d70a52096412d81750b1a130c2f38547158e0ee455c8b5512b61f345538c830e76158c51481af15c20f845ff83390586133c8e38a4082eb05bc53583771326048c8bd8bfd06be46d40ba819505da0c3c194820717c2257454643578b1230c401443099c922c9c790858c82cb39242478f8d0b1a2b8c2208165187103de2e4879706ee41dc86080f7145204962b18bde81ef2b1c07b83b30249095e553816d951a2f3455c412581f617245538125151904a672b8c830b19049632a8ab91b9e2f344a987e515de107422c85310dae3ba46b140f794ae2a9c5638e111519023e3328fa514fa2b1c54e86e70dca2a9c36c85ed025204ac09283bb0f4a25644768357011e0ebc56385ed07761e944a9887106ae256c3e687e512aa28a414b801914d629f44c98c710ae603dc52b825706560cb41948a41151a084c27b8cef1425023e5538ac70bda0eec3d2895310e2256c3e6895911da1f944aa8a6b14fa264c0478571145215cc52b825706560cb45208563089e0e8c0b6879684af218432a800316521f043e48811134e0c2412b4573873e348a2b8caa7075f03ec0d785510c590d5e56385ed07761e944a987e510e2255453589930b2a167483b87c10f92295c408859d0caa095c2b78afd06131e2c423425780f21b5c12b89a70b320ebc4234125825619947d28a7d025229ac5538ac70bda1b9c372865513261b6409284610f3a25544a988610fca1b5c1ab85950b3a1e5c83b87c10f9e0ddc52b87f5107e097400582e703820c0c184832f01a10d5e23085ed0f3a254c43885710af104960958a7d025229ac5538ac70bda19947d286e70dca1b6c36c8ab91796256c3e683570bda2f2c4a98871132613f4600828909b622ac3ed81250af615c627b8a8c89fb06b40d384d686af264c2ca859d0f2e41dc3e787b106ee295c42887dd077a069c2b683e1065a0b4a095cdcf158d04a65538ac715aa2b1c1dc834b154e17b43328fa50dce))) (q (ReplayFast.packedGroup 6 0x97e27689930db231c47bc813f00320a5c12f87db1fc62dbc147900314ae0334376851c886f2b146e68a6b18e23de409f801904be3f8c1bb8dcf16690d7627689930bfa37345358c7106ba0ddc1c98b6f06fa254c438841b8af6048c1b7437d916628421aec5fd20521e148828940824f199453e8a8d09da165439e800f13261df43d485c317de1ce4563826914d617f41dc8d0914ae0de4172812708360ff436388d510b20d721b0c31f14fa2a342768595001e264c7d28ab11c9a170c5f786e50dce2b1c2fe841b086e29ac1dc8acf05ca0bb417589530f4e1b0c398872f0afa234446a88b910b20df41b0864b10ad0df6276837d13e61f244f687dd0fe614742ff80ce886f3e1c007441b908e23442bd857902461b0469f83b307723de4535431f863e003a1b2c5c10b8a01c21afc45509923dfa1aacdeb14ad0c7e2e9800f08a63e92163c4e309961d6a110c60d0c9108762e19076815702ac28e420d8bce1632093c4ef091e168c093820d10da23441b286c90afd0836277845b108e198c36386c5138221520f7c5791de218b2007c00f158d07662c181410f2e3a3486041618d7233440b0813b0282030c3438a0b093616220b0c6b90b1a05842e785cd018611bc80380710972074616d8e3c807742fc3c985cd2181003e01d800f14fa059e55c81658cb6155c4aa843682bf196c3db8c9f041a04ba03ac2a300e9031e20d8686801f003c0638ac515621b640b28a6b02be3e0a0b2cac5156205947118a57007e08720b2cac515621b643c8815fa2521eba06bc475094e397a063c9bf001e2ac4045c6d9225100ee007822114522b1c06b8a410076031c0b38551154e06bc3b58ab11326057c1dc83bb077a29ac2ef8165158a1b7437581d103b223a45d0878512e20e4c04541d9835e07440cc863283a3254c4ac8ba111da25c4316415f86722a9c0d7876b1562264c0af8a6b0bbe059456286dd0dd60d541c9871300be113c45881d882bf2a9c0d7899302be25644ad88ed0f9a416c0f74167844228a406b8a41158e003c55389930912059c53583b903de074444041ef867206bc82e90d51d960f7c1be848e82cf003c55882210aa21224063803b1452035c52083390ed62a9c4c985df158a1bac3bf85b10e262ae456381af0ea20dc41dd87db17c62a32063c00f156200ec06b8a41158e2a9c1108a29035e1dac3b489930db2295c00482e705d229ac0b281670b2a154455c81ef018e179c2f6824b9e2216320f7c377071e1e5c56240c786721ca45e5875106e225544a9895b0776201443087e50f9a41741f281ef018e1f2438987b910721f6c12e845f0dad07be087822b0615059e553876b044228a40d78ac70076035c0048a6b02ca295c0288a41001e2ac44c98167099e092c5628f830f5e2ae439e82c703de151c5af42c787160e3424741ef867206bc3a88371077607bc47388810c5a41740e688a10df5092e52b8339035e1b7415980e718c60d544a083bd03df2de40cc416794522a9c0d78ac7154e373c8f48c0082cb1b6423a8483091211f43748ac521821e5c2e485ed0c5e3bc42bc403b844228a406b8a4106722a9c0d7800f14fa219c0b28a570012032c0b3803b090612242438bfa82cf09ec13e8bf720b900ee0b3873d158e2a9c30982e90ed6264c24785ad0075059e5638aa70c262b14174876b0db22afc79286e10dbe165401dc03b063d059653e8ac70ed2003c55886d902ca26fc55f87af158a1b8436f835e82cb1cf4110886714fa28a406b8a4106722b1c55381af0ed6003c4c98ab902ca1d445aa827d12aa254c4ac895b11722e8447687cd20b60f8c1638167075e123a0b3c5ab12e233720b2cac71b9e2ae40078ab103de07f4110886714fa2a9c3b589930db20ecc1dc8a6b02ce2b140b2840317f1059e83b8bbf0b2a048c0b3808f049507be0078ab10d6e07ba1f3cac7077229ac1d988dd089107be36c868882cb1bac37485ab03dd035e563822114521dac0078ab1154e264c36c8165137e1bac37486b901ae29f443386130b56295c0fd8ab90d1e100c0f7c517116a2e1c45c8b7911d2251c45b8137938a2d5206bc00f156205944df86d9187e003c5588165137e12b435c821b044228a43b586d914ae0acc17382e9065e12040f781f901ae01c4211868681af1ba437586dd154e28a40d7899302922dbc3e787df10a20f9c83580d7026e221405d8b9b01d22a348f485510a7d12b653582e516d6295a0b2c221001e2ac436c8ac502ca12b453582e514ae07ec71191d30a4a43a46a544ad958e3e0c2ef87af090228a452b832f0d7207e461b87972182108c256885d16f2095a0b2c00f158a2b1c5538221145206bc3b58ab113261b6453e886702ca295c172832f019629ac2a481d703f215d479287970e7a0ddc860830b08ea21945f98b8d110634c482e848e8aeb165450385ed0ae7173c125454994ae29f45148aa70a9247a450345498b2a30f479241658442219c53e800f158a2b1c5538a29035e1dac3b48ab113261b640fd8dcf0bb229ac1dc87630a6a474c4aa895b017a0ddc6a588b90f9a0f8423a851904ee16b40b28e59091d11262ef839f062a0c4c07282708443088453e800f15621b6489489bf0f5e2b147c187570892463a0ffc1ff0c4508862818acd0441129e12790c106d90d7e042816514d507664ac88ed03b1) (q (ReplayFast.packedGroup 6 0x166c01440f38d7603cc844413f8ee21114639813f144903ce2ca822700f210842a3855f009a0a0411484b1058e03cc3ba42c7809a24bc5bc86171bc903ce3b88445027e03ca114c595009a0a0436c82290543047c3ba4281957e2b148f48cfa84530134498892f17422de43c0843a844f1aec56e4217951a0cdc50e413f866e2b7c51340798d764642031cc87158500465628abb158226445ed4001801e000454e89bf158a00448a08a7c80231b640078001153a26fc5628abf0dc22a3403c8ac715721c5c32d86df1326018c6388a6b002216542e185fd01210046008879680c71b640078001153a26fc5628abf00f22b1c39b86df00c6170c3cb801114d6430410e83a10187107c27284a108d61a341ba813f028200647ed821680232ae438b865b151a13b430c89930ec625544a989571932155c3f28deb123a0bb41758a571a96107c27286af09421edc2808c9f08b200443df86d7116220d412c84d91c2a083a031c6d9001e000454e89bf158a2afc3708a8d09da01e45638ab90e2e196c4c985fd12ea2d5c4aa8953193221c4113879700c629ac6f5809105da0bac52b85a31a96101420f87df0d5e1402031d0c120ee107c27284a108e6008c06186bb00c5089e4c985950bae024474e8a6b024643041b7407980022b1c7428abf153a26fc562800f15721cdc11384df151a13b428186d914d6440403c85950b8618e432286430bfa25d44aa895317363264438857908b2133421384bb1b2e151435491b301d22ba4520407994d6196c27686e113261b643cb90772182295c20f8ea508b211a42fe897516ae254c17382e910e21f942bc85810dae168c202880b107204b403c825c844f2ae432d8001158e3a1400784df151a13b455f86e1137e2b1454e89930db2089c3b1895512a632642ab88711bd60bac52b8ae3083e1abc250850108b211a42fe897c844f2ae432d8001158e2a342768abf0dbe1b844df8ac5001e264c2ca85c30bfa2b3c4a98de4839f170c2c4406b938a1e7a005c07d0cb612cc25784bb17c21b5c7ba81c706fe0ee41078339044e0f72000c00f05ba0a045638a8d09da1b64007806b05ba32d456285030016179c37486eb0cca2ae44c98dcf16ae103c5e5895317421f946e88b6f13b213a435b882f113e073c000863d0cba1d941638994839f22a4546865b0e7a264c52086b509761edc64f8501084e072410789f70f720a848d980b3017e323a000ca8d15722f2c4aa8b9b0d6e13a4332899306ca073c2138ef90a9a00020e7ca6b04362f2c4aa89531742374443084ed16ae1ba437586651326161422a841f00a203ec000842d06c2295c159832d05ce018417489f1061500065e58953174237445b787fb12aa2e6c2768b570a8a000405983bd01e1002e36c800f00d60b7465a8ac71b9e0d742298a7d158a2b1c520836514d62a3437486eb0cca2ae432d89930db213a435b8229084e10b42178585026e100c20a88b90aae073c5aa8953174237444ec87f300161ee417480a72102295a005c4ed037a002c173831f0b4231e20e7ca6b158e2b1437486eb13260eec1de89c50fb625045b78b79039e25d40de831e8453264c55c8ac50dd61ba45468ac7081e13b432d8be10416082411481370aae00041de840707f108a65638993158a1bac374840f17c20824276860504522d5c05983f90001103e58e8c9912ae403c09b43f9958e0ef41dd84ed158a1bac32d8993039e2dbc40c87db0fbe0e3c807860517c6117c4a98d030a1e0fe20e7cac7077a2b142da83931ba240a459a89490c0a24342c48075039d101e27686e90dd6003405980ad045204dc3ed88b9111e2dbc20785b50a3908a680786051dfd000637486eb16aa3b3c4aa895312b622e464c8ba10f9a2f846e88227045208245b78ff107ba20643bf80ad000214721b2ca8d1572196c4c9837f07721d8c4aa895312b632645d087cd08a629f42ab8dd105da0bac5b787df0a0210b45f0822704520f721aecac7158a1b642298a7d06ca0d7453543658d722a3408582b320de162466880c3063d0d7635c876312a6001c7b88a56863f05042c642dd801e3e9436c806b19690a062298a7c80d7003c03585c30ba629f45f78ac70b2a2ae4073cdcf01ce049e2fe8a8c81cf196c134899301223e1c535409189de0ee43d3895310e20ff4567406b9f4a2b1c093800f1b9e0c7c32186451572196c5638dcf158a1ba43758fa5001e049c27184a30b2a18644c986d908a61adc53e8d9d026e22e403585c106ca0b7452b82b3166a417c1d983bd1b1202441dd864119623df45144091894602444c986d91482039c14086410fb61d7c2768b6f099203344cf844c85bb16540fe868b23ae2a3420180bd09da1472035c5951b3a29f435b84a3012201ac277884706ba042c16e875f099211542268051083e0d861a18df086bb2b145638e1714ae0acc63182e905ce2cd482f89490c060eec48680750602118c36b431f958a2b1c27180910b2a1b642298d9d151a1adc25f831f00d640a415a810b05650c7e35b859506ca3fcc14083b320be39cc1594137928e255409b4127824e2b1a12fc407085501ae037806b0ad1049e18f8361024e2b145468a7d0b2a003c1ae85c106ca097c63187851766295c1bb8a6b03fa31c48eb831309563de212fcac506ba10dc3028607128e22e412f8dcf1b39) (ReplayFast.packedGroup 6 0x2bbc1008cd308b20d6c2c040eb80ae00946a5841d0bb605d41cf837700de008429880bd061e0d5c2358087037a15443ba8937125e24e41d38b1d16f22fac1d9896707c22ad45168a6f15222aac55e83b5076e06bc351810901d203ac194895d040e159a1f0c3b923c608da1d3c92f12762de43e683df074e0ea68e18236874f408451643a5925e24ec5bc87cd048e05dc81083de848f287450c90f91459067e56183b914d102fe0d1844e80ef091c2964057833e009669180bf186e17242ca802500ee015c03780210aa21db41d48775125e2de41d28220861325d43ce85ed150904e63518ab4817f009403b85510272015c03780210f2e1b6418c831503ae0d0429884030eaa42cc81780bf02063164497820122ca2ea209cc02500ee015c03780210f2e0b7c29886d90806104c18c81d704c204ec09c81ed0eaa42cc817810318b224bc8958b81155909860148e490b1901de2e9855f0a59007e1308f5500ee007a012c06f004200942a88057061216542e48c370eda0ea41d3877507b724bc5bc8220874f01bc0128057061216542e48c370eda0ea42a88021074a42cc3bd43a5926224bc49c887116f223b41d383a487532aac55a8a2d148a08044f543a789ee05dc2fe83b308350e965428201146d015e38e80570f5d0c26070802505bf32cc4ce8796844308dc8f2817682930804315402580de008430c85d30abe1a0c1108247228200946848149135e1dec4988937125e2fc448e8b7916e6023455a9187145a2a445618a4514de1b6c4db84f70c9e18d469d87db08fe3cd2123c357061214a2110c5d30abe1a0c07080af04c23d5403b8fe30d02007c26f822081df03bc0f342158ed615fa100c5e90bda2a420f7ca631e721d8a046c08d151606ee77b8a5e811b17f46e4803114d1008e0118f73028a02346d1807682ef2e747f38a8482072ad45908abc817f2a845908aa280df01bc2e98aa7186e0e946918a29035e17242ca8ac70bda2a342a884f716b218b40f788eb11ce118c2308b9b16f2365c6bb88b302ed01be03780bf0206067e1d283a7015d05d66a5839f0e0e108c25e853082072afc56391411562157c341810314d60ee468f8a41029307b48e9410395622b1c7428abf22b6040c5208ec31a3e04f648c83b30fca359c80f4103868212448e981ed062a101c0b88133028a105a080c62700e102fe684806f80de037c691813d1a9501be5538021145201bc080839f017e2b1a080c06f196502fe53583771d0a2b844408b790f4617b421d406f94522a9c0108ac700de0ddc1cf8a6b07722b844ea8a8c80df015c5588ac70e7a2a9c51481af13261e5c382899d0e0605240708319062a0d045208201108a008c0de8a8d23d2154405f8a6b1ea61d2c3a9806e817f37244aa895712b22e6c40988ed1dd618c4389828909ea351a037cfe306e6407c09d83b308e2164458a868480af1bf47118ae300ae1e5c036806f06223052010c021017e085411d81030bb605d4036839f02022362010c32b017e085411d81750206176c239841d0a520f0c03681bb00de0bc428183a90766091c19490ff0426021c0108aef08021ebc16f843d087e2d2c3ca402180da11ac23380210b22067c00c424780da03a45fe824706ae11a4871858c875308ec10d833d0aa228845168a1d144642e415ec5f30d46451a123c551067a286450e8a2d0772243a10ac1030bb607fe06f813c83570cec522413d883a04f20bac10300de01b40574103817e0cac6a58d23062a0c4c070807103ee08ea05fc3db065628a419c8a41092202fc6a5807101c20c5205fc32b14520ce45208491186e11cc0368a29067229042488c37017e02bc3cb806d0203267465940bf817e107408040bf873e29ac5148339148205d455880bf1572194c2488c370206264c17886d91206124c55f8ad306ae1c5c5638a8d07723d1c27b85fd013a091c0d5847682030e7c53583a906ee01b41958a29067229040ba80bf092230dc0808103158e0ee454680af154e47a4602895912b623b43e6863107c2133c16184a10f221ebc35e82450ebe0854262873a82eb07fc5148339148214d40fd8b1701c20af46a540bf817e290419c83db145102fe558832b092230dc3268ac708e62a3407080af00e2154405f847d0f5e1c0c3cb88d902e911f63ca8b23073e0d5a239c315186a14c205fcdcf017d105e07085c9073e0c6c10e8795080e01c4249841721fa1622237cd3517ba211c33b82f50ee5117e4eb8af51591116e0c38e94889f06a44b0444d8bda38a20b7c70f00e230dc296816f0f2d090e00089930d9e090c368409187721e9c048895304aa3fb2073cab917de174c53e85c30b2a039a21dc5c90c32179c3d78292886f16ec1f9c7c111b50a4e3c88795052616242c68b2307e5103e36a86d10e5e1192122c6bd0489101e8698086880b1c9c64643f99b4216c43fb43658bce16221aec0c719a20c7a16ec6750cfa196413c89e2858f013c35d84df0aca36c46e28d9085031bcc3d842298d4e1c7c7cb8ade844f13dc2a7897511663f3c25a8acb0fd504fe35486a7148103ce2df8b0a80f3108435d8079228200fc72587570d161c1c4998cb2813f0cbc514407980f2089c0798e4b1dd22c2c02685510d7610843ab8f69013e124c44b8de5129e25544a98bdd17421e04140813f04510a063ba8229954e))))) (q (q (q (ReplayFast.packedGroup 6 0x16542fe8c6512e9007e6ab801f007900fe68f813d056100f66ab8ad3007a2cdc01f81d7168a23c45bc8de512ea04a201fc39f009100f61cf8291007e184201ccad30eaa0bc4004803d20ee08742ca8bef124609a401c8a8115862ad47098a91190e2af42a590a923be1b6c64b8e2116ee41b449b892f038610bc0238b7301dd00e65698009043e06441cf8039221a2a1c071832b06760c4c0fb8a34807317f44ba8e2912aa0cac5ee8313215207dc01c419194f62a2c46690a8807b0e7c004877d1aae00f45408ac3156a2a44399854b1c42075c024d001007f0c4c1a3803e807b002436c8ad30eaa0e7c0248191150e2a24071832b06760cf41898a35143a075c01e863713fe23c4272849d047e2d241624191843e355c36c8ad30eaa18640de83b3077a0eec80f824f050e01c423a81910a9642a42768937123a1d043a183d10c9e18820c8c39f14ee064459c91d3035a242a0dec21f15a618640de854b215224c449b892f170e24745bc87410e861b2c7da8fb1059218820dec755073e29dc0c883c923a625540d6cd35007901266ab86d9073e29ec5578a8b156e152c4ff81d720020124189403980720642011c5e71a39007e1cf8bef0b863ffc00f802301a600fa0cdcdb9215106464608a77192e28ca00cc60f0031060e0c7874682ef1864578417589de102c78e416f8b861e5a0b1c5a31ff504a62f381ce824b24bc5bc8320821300e453b8a490caa0cc43b98f9f126224dc49781e503ba1f9448e8b79004903ae1688ec51c5224dc4978603123a2de454b8f6f1e5a1882071c655073e1dcc7cf892f03ae2de418985e111b902965d6878d02e901960b4821c80af07f45b24049868600fa012cc2d101a1c640328187004900fe6d980e51ee5008667a80548013029402b8ab9158e008452b80490002373c32d80e314d60b941dc8b3b0ec63cfc4aa8009108e116401f8e4b0aee0d5a071c05700923e0c88f87ae81bb20e438940d585ce060a052c057223e0084024811f00ae01343d78f8300f2087c05288231366299c53186a71c5211342f390b70525029608f8a5514a6291c1dc8013125501de0d6859d0a4d015e0528057156a0084891859314b629bc1bc80490e4224c45f98305017a2b1c1928c8512761f3449c88ed009a1cf45b1821b15562a4472882af109e0de44cd85030efa17242968563145a06bc7048c8901d641ac1da85f109d5015e010805714ae02945358379077201245538a8d1c2228a408485630b9201da02bc0210092047c05280130eea24c44978bf316f22dcc06e80d502ee0c2431d912b00ae0aac3cd88711b923e8c52f911509ee2b2c47e81eb0336089a06ec0210092047c0098775127223b44978b79126221ac05285c900920084281877d00ee158c06e87a10f3a30b402b872f1b9224fc50c88ab11ae06bc775816281bb179c04d91e30b1a0ee46ad40a5804201240528593156a1c8449d87cd127223b44978b73126201345558ac714b6140c0098a9101ba0804563911509ee2fc439e8ab51336195447e888905d22af43518b53085a14843da87df115a223c15d828309b61b9408140dd95222b1c02480131556266c0108a5b0a061df42e4816f01ba28b40d780e3076631040928dba814b04a402491e9151a2ac40108a5706960004726819112aa254c43887e5037a13dc57e884705d202941dd83bd041a118c2308300841b26b439786ce814b008452b819112aa2a340de84f7108e0ba457e895b0f9a254c3f28d350002264c1a585031b9e1b4436784630f721f7c41e888f1682029433d82f905ea0f720dec95b0f9a2564476804923d22a9c0108a571326140c3be85c901ba28a42a8832f035e038c1d98dbb165204920c8c04904ad04a609480210092047c0098775125e2de40bb8309037a1dd44978b7316f224c4438834b0322083444c8a88841b0aac3cd8b7316f221c427b8d9708b6279c0a7889b03d612d43499165182223f402a41eb801a0fc44d6419185561e6c5258bcd0e5e13dc113800d032106f65bc91670611066e32980548323118c4d641298092008408f801302de1dd44978b791996038a092c38b01d503762b181250a5a430406e82de81c71724010819121820e8c20e81250a623ba407181288323172416f817582760dba0b7c5c90042179c2c6813b05be0e84860841d0c2d0456153819a8227266c1f18b290e2612dc3ed829b033503ae3168eeb086d0126024874d00921ea42e9855f01d504265638a57151a29ac72682e50321035652585fd04dd01be19e830c8093174c2af802122820124294841300de0424535918f158e295c54682e506f20ee408980dd01aa013c1a281eb015d044e52b80bd14523ba4197830510ba2de47f3820d0f4104262e9855f0a524504010806f0806044c03b808d12aa34d45ee810915a64332089c5930081042652889890ede26ea037c5d30abe14a4209841d00924504860879702ea037406a806f02de042400f8291051a137c30685890c920ffc08a811308aa21dc35f41758a521074774806e82d304ec5d641098f2e0c747f140eb89d23d8432881690a5901be860816f1ef61e5a012c075167100860128d4b0bb607fc010405795560ee4531402181d6015c0128d4b0aa2176c0ba839f06ee01bc0108775126224bc1d2887116f2088455a8a6f15220134555865509ee) (q (ReplayFast.packedGroup 6 0x24743e68ab90cb63ccc7988deb0aae290452b835313562c5c1ee83df236628a46a58be308ea02fa046c34b001200c453e8a8d09da2afc5638993003e18640008e850e6e2ae404685fd12ea2a0c5ab895312ae290443887e5123a04f41fe82951e6634ac52b84630396030e17487df0f7e22ac41f84d916821d12046c009157e3a1455c865b00022a3453e86650efa02944aa895312ae256c45c85570fca24743e682951e663cc41278a410d7604f452b808d0a8e46cc0278bbb218205bc0b48372811b13b44c9861917c62cfc78a8cb70a3628a423d80bd019a0bec2b28cb10472068416783e4806300c40468a6f00122a045488fcb125e2dcc49b8b1d123a152c7098ac3133618640318abd0cb61a9c58290a516b614045e482eb05da030c3da82c905a2404a046c0090062007c5408e1315223f2c4978b73126e2c7448e854b1586266c30c8063157a196c3538501160a2d6c5e480c3011a4292075cfb1031d030e7e5893b0f9a24bc5b98937123a24c45c3854b152e1d1c07184d91f5e22ac04482a70fb502360e4899b05920b44522809d027a20c452d82e90f69011e03489310f421d8c5f9886b108100c60048031008e030c0758183011903ae0188009008e030c0758a5f07722fa454440eb8062002402380c309da3f2c4988937125e1f9448e8b1d16f2464c5f38f2d0fba20ec445821f06421d8c8b6865b0d4e4294280897f1792323c0e4825c81872a2c0cf81251f95011e53d8a5d07722fa453c40318696007c30c80090062030c09480470e3203ac0a8818392aa2f74848415184361c64277834b008e3e8c796879d0c02053c4199091151224c449b865b0d4e376458e809d0d2d04f61cf8b1681d7123451a80eb064d04a600f803101861cdc848892f16f202962e180a50e71030e5458fcb125e2de406185fd1bc9030e00f87390b861cdc052c3210766029483b816f07424304272841f018611a425040318012230453880311492230453d89771cda29e42608ae717d238a449b83bd0776181458e814f0d2a140406a8539214900c65388a7b073e2c5c1938a33126e24bc35982d1123a2de43a180310db20872023c4ef0a963f2c2fe90eb126224bc622887116f2464c5f387a11e5a011a084c14f01aa4292077c3e304ea0f7a071ca97030502760e4820e808f1f640f58c1a80732f0c7e5401f803e1864004804700722b1c5408ac3156a384c54891230a9641b201cc03914fa3a147268a8d14ae29ac3b184ed136100e65698038808342843b14039807229dc7358a6502122a1a01cc09d0db6038c19880391492292c4b783b909da010204eca7b1516450c52a8a690caa152c1728962808f007c30c800905e2011c563899b15022b0c55a8e13152229bc36d86ad0caa152c8548e2120da24c449b892f05d62fc43f2891d230e3284204842b104e22ac04e84d90e36429a04ec2ad1a760b3c0f34047803e00243aa8ad3043e03bc4c98001157e29f45588ab914d60ee43b18d1f013a25544ab8c990aae011c86e82eb05da06e2077c21f15a6002409480ef00122b4c10f81290eaa186436d80e306760cf409e815112aa255c69a8c9917ba247464890a90ee21d042018a351512133c5a8823e82a3087c190876307a245b452f854b045104f636d821f15a6002421c8a5d14f228cc7a28a1b12aa0ee402786371a6a3b3c2728cc5173104a653d8a8b14d2042685a90a881df29dc895819b150d038e38c87731c5239fc7bb8931125e12a423f84d90fca2de44558f1b011a227c04140418a961954854914712c624c449786070c0a0bac1768bf116f219d43b184090e622d7201fcdc30049007e30c8009003e00fc024804115861b6c55a4049a21a2a2a020c01f0efa002430c803f000226241988a9b00821b6c0008fcb125e2de449b891d12622fcc5c3854b1cd61b8436f86cb23263cb477d87dd0fb63eb470580cd105222ac18582e709b23dbc0f4404180023f2c4988b8705b224bc5bc8bf309da152c55786e70dca23f450680411f5a1c24066866f0615010638982390bfa0df201fc34b0eaa2b4c01c8993158e2afc53e8e8515622a3455c8a5714c2088c276804112aa254c4ab8d35007e247465088af210501062768abf1d0a2ae4111899312ea1b2c79687dd00fe053c4458835007e23fc86e8c67025e2bf4485403f97e222244dd840901a900e656987550072266c5408ac3156a384c5488c87157a296c2c9854b215201045ba8f9f0c9e24c449b892f127606fc0f28b87008e2dcc3e6803e80732b4c10f8039151629c45438a891496088c19890ab00922fa47148c3309de054201cc21f15a61d5440d80e30212152c8548931126e24bc5f9891d163a2de43a18039155a294418386cb101a2ddc34b833100aa0f3480640e3843e2b4c3aa8a7b155e450c55b8a550a962f8c198846f1f7a27fc714890b12aa0b9c0f286071e6601d45aa4049926224dc4978bf10fca23f448e8b790a42009201fd06d0812152c17480d513da053c0448fae80731ab401c81090a9613b48548931126e24bc3f2891d16f200f63a182cf0d5a388483681c3004900e6356881b118234e419886ad215224c45f88bf30de224bc5bc8b8709da1c9c3928dc317ce10140a787db032e03340628a00803f0024569803900022b1c55f8a7d1d0a2ac45468ab9007e290400f9077043a) (ReplayFast.packedGroup 6 0x39c4673816f06560cc434f90b302d61a8c4c38a2317962a1c31b895512b213b473b84750e06173445c8b9b108e23b483b8ef901663594532842d05d627443ef8db50a3505ae012801f0012289431b804f15121c0c2e684e720ee1e5c8b68237180625542138b9b08a219a41d6826101d20d5c0b58d8482a302144978b7902a22f2c55641518012007c04280e7125e2de40c180250e7a1d540a8419990ea0d9a094c8f9025222220a8c93911da24bc4988b790f3a1cbc5e588f9116615545b98b87151219a4276815083072f2c55140e794ee29e45e5895517ba039a0a8c8891bba04a60598251035e049e0cc8630810b007c04285ed1b9503de5508aa301cf2b343e340bf9942060a042c0850bf217dc2f9801f00262a1c8e2914d0e521a8c3e38b77126224dc4978bf10fca2c745bc8c0b16aa1ef43b1808d822e01fc2b8883b111620d47ba8de7025d021600f8aa10caa00240099137150a18143038aa322ce1a8c3e38b7712c624c449b892f17e21f9458e8b7918162d543b187bd0392045c2b88c671076379c12e4049a1a244742b9403d8b1e34c201dc2d912f5009600f87af009a00240128abf14fa2ae401d865b154e2a348f48bcd09da00f44a98a6b011a0d5201dc025003e01340048ad315622ae432d8001157e2a9c54691e9179a346433f9145213e254c4ac81c7059e23b401d403d8cca42fc042859501ed00ee53e8aa7159a2a348f484ed1bae359444480b313d90096004801f007600f40128049017e130435386b31ce228f41e1811e817f002400f803b09290126004801f007a29ec55b8e71031e047c1e18a3e807b2a945518acd15bd00ee4978b79004a007c02687af007a142c01d80be807b007c026821f125e2de43b18937163a247449887e517e600943d78009130629d45528aa30dde46940f78bc90f3e30b47968cf30cb602141d983bd0966045c08f8a4f029e20ec06b8f7512361b5c70583f101a9009600f8009004a2b4c24a40258012007c02680e715a624bc5bc8937123a087c01e879f11e6009402483d10e85009610f892f16f21d8c49b8b1d123a24c43f28bf10eaa2b4c7148bc911e62dfc8a6804912fe41a4012403d802624bc5bc8763126e247449887e5154244dc8ac803c81cf24bc5bc8aa5156e2f3454540bf809a07bc05f88f3037502fe8988dc914d100fe4978b79126e247449887e5007d00ee85f803b0b9e2eb200fc0bf158e007c0048a7d025229ac55c8dcf01ce049c048c4ef0cb60ee40008993012234fc3d385a305d60bb44a987e50485039e6e780e70002342452b82e51572196c1dc8a8d0aae13b4436890b1a7e335436785e7024611640d2411588b60b341558114817f00240a88a81224e00240a88a81003e1ea40dc86fd037a13bc7c38a6f035a164c8918a5b06f22af432d87e719a6291442e86b9017e31820dcc15100122a04893800902a22a0400f8ab5157a04a46848a6f0d4619544cd85932246296c617893117e22fcc4448dc319421484732887d0e25066e17489ed135219e20b4c1e309de19543bb8f2f12620b9c1748bf1170e148433c816913d9054600f87a902a21bf40de8f87037206b427781bf0a96066c69b8ad1151106fe0cd895517ba1dc43ba8e270d3e02fc03741bd8b861e420dcc01f02a23e1c37e87a90012297453c8d8d077210e44aa895b17ba1f340c78a331a1229246a982c31915063e19d850c82a304a40a88009035a06e40de80c3031e152c0cb418f866213bc3aa816f12622e1c6f58b4f14ca063c53341bd8eaa13bc0cd895517ba211c8548d36837329dc53c8a491b1a1a8c1988cf1087106b6684801e833708dc2fe8a5f20362a220c7c7290d4613bc3bb8931126e2fc45c387e51112370c58e852102d2063c17487b709fe20e47ba8b2a832f2a1c3518a8883232a1c4018974831f05a40ba81838a421c4a0b4c4ef0b4634ba0a8c129003e342439e800902a205a4467816f2366152c4fb8a8714be2a2421383b90d463b3a0b7c77512120a720b4c01f0f52170c4978b79046e179c149415194ba29246c683b900d210e2094cf87003d049613583dc8187414c52840bf89d21974027856506bd029632a8a76811b000438f83c3148204fc65c8919122e1f945bc8f330f3e1d8c12783b3203e29aa036cac314d228fc55b821f0ec60cec5bd919680cb087c3cf895517ba1dcc3ba84c10ab21fbc5f48a2480630034218401f803e00c40328009011a2b1c55f8a7d151a00047428a6b09da1d8c4a98957123a01b452b836b157101b61e18a41067232e4514869f00d90236004808d0b260cc410f8a4b149211148e88624811b00241e1823b0c461c1c20f8097035642ec19d90f723a228ca036d0370c4601b46ae4065869600c4195801f0c3200240468993158e2afc53e8a8d00023a1427687371572019452b832f065a28a45208565009e1aec5dd90c1014a36f42fe895312ae2d5c43887e5123a0b9c1fe82951e6634ac23180c2814b02940b78953175a1f9409d8b971e650196000839f027a0c4c520827115060192046c031003e002439b808d053a0cc452a8a4b149211142a590a9125e2de42c990eb0bfa0292046c32b073e04f418a83130476036c13881f50266150c0a280648063007c018808d158e29ac1dc800914fa2a342768abf13260004742880d12aa254c4ab895b0fca))) (q (ReplayFast.packedGroup 6 0x2e1c28c80bd127223b424f893b0f9a24dc58e8dd910e2266c1a5813d073e26348008a4504e20d0c3558123145a312c74e857f075e28142f582cb059a3552024c34b006e009404286650e7a01240348056813313bc5c381a480d3165c2f684ef02de165c2f6879d11661cbc7d181ad0fba1dd40868bd112620a2c04c4057806e021400f91671546015c4aa8bdd0eea063c08f813d1471015e00f8308809300dc0428025003e002453a85ed1b1a29e46b8879d0d5625545198bdd02160a8201bc01f00122b3402480370cb602d404280250e7a007c55e914d14ce45b40b0914712aa01a434f8bdd14a61dd40c5817a809300dc32d8abd006e196c4c5801f15462a2433086630ed202d48a68151023e294c3ba8cbf18d224c44978bf316f2464c5f388b307aa1fb4128838b015100de02480b5010a009400f80091c262a4455e805714de00dc4d0809a806f007c555899b004a1bf40d58a450eea3ef43558931126e24bc49c893b05da0bac5c387e5163a2dcc47687cd189600dc089895d188900de2fa85f102d6150412883af13c20dec01b4057809202d455e8a91003e2aac4cd8025010a1bf402b811f14b61dd44988937125e24e449d8b8717e62c745b988ed0f9a00f435080d7188a10b40738a450d56312c08987dd029e035441288790f623fa45a141139772377c1b340e78d6e1bf46688113050a076430a886f09c2130c3af802905b615ca06bc775125e2dcc350893117e62e1c01e8937163a0d2c4cd85e70bea044c52286ab18960b347de82e705d201543f6894b0716257c1284057804a1bf409e9077035629142ca85cf0b9a1aac3ac805700e1026e891811f1f79012605a8085004a007c0048049023e1dd44978b7902c21dd44988b87007624bc5b98b790136060c4598bcb0f3a23e4544866914a61cbc7de8c45016609443ee82e70196234a04dc77512622e1c01d893b0f9a24bc5bc8937163a2ec43f28bf30bce026c8a681130e522d543de83b3030e035c0ba8a85146a17dc01e86ab0fba053c3d887d501cd05d62f98fbd14720b9c35580550975012604280b502a2009437e801f001205844aa8bdd0eea0cec0248c3f11c9012619588b900921bf4423878f1a1e1e5a0b0c3e10751054605a8025010a1bf400f8009027a41dc2ca85cf0b9a0d840388449047607f43ba900111ba24c449780bd07662e1c5bc8fb321ad044e37e816081cf0e2c0ef82cb046a24f402540b580122a0400f8a75010a363453c80b5023e1dd44978b79179a29c205aca75016a1e744aa8bdd1122063c50d89ab146502d672a8a74810b007c0048acd003e0214553800914fa039c5638ab1004a003c39e859709de17b44c98ab91b9e35dc5ab808f12aa254c4ac8241016a22e43f288ed1bba145c6958f33093e18ac20482890396094c18040e7803e00245668085158e2ae400f800914fa039c3b5816481cf02145638dcf15722ac4726801f0012003c53e80c9954e264c54691e902ca39dc5e68be3016625544a988b917361f946ee8ef91e661b3c21681cb045902fe5f98b8719b6032c6404085803e00240428a8115562ad42aa890700120214540801f1556155455a8655133600944988939170e2fcc43888ed019213bc2cb817511121464073811f14b600f405f40e7815a2aac2aa859709de1cf417880e71aca33742bc81b90c55039e1008aaa819324e4476893100120214540801f1556155455a899b02263594064811f14b602fe55e86a317e202fc2908b870caa370c0df40c98226021455a8655019224bc5b9893100122a0400f8aab0aaa2ad4012832b03560cf45168637157a1a8c7098a9111ee3be420184270d7a013c73140c9810a044c4988bf100122a0455a8abd0d463284178801f1556155449c88ed1aca2e1c49786551336384c5488889197e02cc0738a6f019211e40d380ed02a20e1a073cabd003e00245408c45085a32fc0598aab125e2dcc350893117e22ad43518ca105e2155449c88ed1aca24ec3e68937163a2ec44cd80250efa0d2c0738a2d037a29146f381990691039e07680e6837f21f444482e913da146c17e913a8227021408941bd873e0d1c89783cf0626036c2e6874e82a324ec3e6893117e21b9c42f8b44822724c45f8800915022ad455e86a3194224ec3e6892f16e62e1c00f8aab0aaa19544cd8e13152222242fa86a10192039c08f809b1b8604542908a0d0c3e044a073ca6f00122a0400f8aab125e2dcc55e86a112622e1c2aa80250efa0bc4024815103560cf40738a2c81931954351892f16e61a844988889126e2c743f28b8717e20bb4175816b12960aa413282510fba379c43c80c882d710b44ae87b904b21cb44518c8e82a324c45f88ab5157a1a8c650893b0f9a24bc5b98937163a2e1c4cd811504e63ebc43a8713092e1f6a073c3470f1e0f3a042c15102d60214012873d003e00240738aa114ee165c2aa8e71037713bc0d6816f92aa254c4ac88b910e223b4877851681cf054400f8009004a02140b580e70f6613bc39e865502de165c2aa8e71066206b44aa895312b2090445c884710e223b428c81750af218ac05681b988c2136c06787f9116106b62cb84ef0f3a1e847d18dc90e5e0f4c0f9862d17a223ac47488b9034b21c428c828b1d3905be0a8801f001203da0b5c755010a009400f800901ce05443d980f70aaa) (q (ReplayFast.packedGroup 6 0x100c1978a290aca044e4f7887e816b002455c8653158a000405a89470f0e16d44f68806816b34d445c867b016a1462088c00905e60bdc17a82e905ce1dac3298a7d158a2e2c08889ed0df23aec223411180121dac17a82f7158a16d428c88bb1626410a030c009002a2ac455c865314fa295c562806102221be41ca81e50606218c42e88611626334c4a3867b0a121e1a088c061002a2ac453e8a5700122b145638ab90ca6264c546855709da2f8c66988b500e6272a030c009002a2ae45588a7d00c21a94520869f09d2194c52b8ac502221be41ca81e51242251c69a88610cf60c2c20180cb145215946bd4111802a295c55c8ab114fa0184352869f0012264c5628ab114fa044c3b58ac715722a345f1811082270b9c3b5805b117a16d406681310279044600482e905ce1dac5208ac7156229f4562899313da044428d88b9128e272c2d98c6282230024546876b158e13a453e8ac5132602f40658a290aca013c4fb887f068a047422b8427086a03a4212854108ea2e6c4e54061958e2ae455880610012295c562811300122b14329816114ae05444c982b3022213cc27887c90f72370c0ee88ff12a60c0c6118861139505862d988f48223194c4448cd3108e23fc4a988f1128226f46118111138905461cb85b5019a3f92098c3970b6a04c428c40618012295c5588ac500c2044e37c839503ca3d9a030c00915622ae43298ac514ae1dac0898953158e23fc61182e905ce264c0a88409081627b403089cb0b6a38720a8c009229d04f66098358826322fc45c8b95128e0c2c3398786824712ec3db8b55054e2572089cbf1170e2e846e18889124222f40cd4015802a29240898a7714f200243518a7f12ee186426e411386622922086c3971dce056c4b440c38b4231fa047c5a11246033a019c009132100560618015150e152c198877512622e8404d40158186023c198856509d200cc00a869f21661a8c02789f710fe2a2422b835f1b8a10d42a58425161a1dd424e864912761d7c1c780e783421f3481c401581ce266c55e8a910ca6152c61789311b860052073c773126224dc4978bdd17e22e8458e8b7910f624840488a8911c602fe8c989ca806700244c880091576194c3518a8f1e7606dc04780c3185e24dc58e80090c320ccc21389f70065023e04780c28133194c61189fc8123194c61189051395023e00491b3011e2b244cd8abd145a1a8c19b8098811f46cc04780e70d46289454483370d3613b44988b87174202fc78a89210121039e8cf8771126224dc4978bf117422c745bc8b7310f6248404c8337042e28942768be31f9e27f204cc77112622e844908b87233e370c00a87670ed2194c03986670132289200ac77112622e844908bf1233e0444389887d12c60ba44f68015208d023e00491b3132e28ac79d8abb151e0cdc3518653185e023c4988937125e2e1c58e8b7916e645dc64f8c6d081203543de814e8187294452d80c301ce294a067c0cf0ee1039e0048a5912de292c01b854b21522f8c4988937125e2e1c5d08b1d16f22dcc10c8fcf13fa1be465289fe81af1dd44978b7316f23f3c31440cf826224c2019c0091566265c2c58a4322ba1ddc0b480331e5e24c437286e705ce2fc45c38bf3141a19e411c851502ba331a054c00901510266389877512622fcc5c380cb002e21f428d866b013102d62da89ec815329fc1c78fc6813700242958ab28133023c048ca1f05ce0ba44f6408f8ab2032c33840858bee1cbc7144069a1661d54575403f92622fc436d8521007d015e6168f1b0bce02da01bca4909da292a012c4ef1b49007e0ee8302802b0bf400a400f8ca61a8c3ba892f16f224dc58e893117e2308c6e1800f029e1fb406a81e51309003e32986a30eea24bc5bc89311192370c4b188c70fb9002600f8009159a00dc00f8009001e29f45638aa7132600942f6859709de015c52b8ab91b9e35dc0488b5712a6256403488ed093d015e53e84ef154e165c56385ed1572373c32d8d7701222d5c047895314d6048c3f2839f0d61009601b801f0012003c0128ac714d60ee453e8ab91b9e196c5aa895512a625643f288ed0da2096c12a80570ed6059a02bd1e911722ae41dc8a7d154e211c1768195009316a42364025806e2b1c00f8009001e29f45538993010a19940128a571572373c32d8a8d23d205945e684ed12aa254c5f188b917361f9429e86cf085a2cfc06a8d43114616a42324025806e009400f8009001e29f45638aa7010a1bf433290770b2a173c2e6836100e228a422481fd11ba0f9c55c8dcf18e2196c79f8a8d23d2128c59f8a98806f007c0048acd006e021400f80090092015c5408aab01321dc43ba869f023e1f0c0d540998b2e13bc5378931126e24bc49c8b8710e22c744768519093e02f455e865b1bb237cc89182ed0a6a29143558c4b040233342bc8edd019e118416b4057809200dc01280850e7a007c004805701320f6c3ba86650b2e17b40dd4099803e021404c87710eea1a7c08f833b0f8628e204cc01f00920f6c01b405794ea29742f683b91926451c4aa869f17ba1dd4448811f067641e450d4049810a007c02480570eea047c09e81aa80af012455e803700122a0400f8aab0b2e13bc4cd834b010a24c449c8dd911da127c02b8a5b040201a643884ef0af2026423180d5101d015e27785971262) (ReplayFast.packedGroup 6 0x2ad400b88030eaa27ec04d8949128224345bc86cf03222f2c22c85bf06c9010e3b98e2909a224c42b582e2802f00240018ab315422ad4528898700260602001c009002e000c0268ad309161dcc498892f17421f945bc805515762adc68680430b2a015a02ac00900062b4c00b877312622fc443d892f16f224dc58e8efd091601343298c2311f2015448f91511c5101565d089211b4227f2001c009002e003c281873d00aa2aec52980031579015600480170d461dcc4988bf1174221ec09880090d461dcc4978b79126e2c744988ba117e2194c02a8a59149e044c47c8f050131015600486a30ee624bc5bc80a900aa2aa2054c73d023a1a8c3b9893117e60e5c77380ef03c602a208ec6a30ee624c45d0865317e2044c4978b79126e2c745ee8099077a0632048c6f70b5e1342001c98b154645340098a890eea24c4497893917ba2fc45d08bf316f223b46a88369124222cc3e48713112602443b3876b09f213d40ee80030606272420688b70efe19ea048cb7316f23f3c0a14055979a2a3a00bc009001e015400b8efd0a061864569877312622fc443d89e8802f002402a8091002e1a8c3b9893117e22e8443d811d0263117c52d411d8e7a086c077c6a30ee624bc5bc8937163a419449889050ca62fc45d0811312761f3408e9009077a24540a380ee823b1a8c3298c2320ca026403f839310a233ac773401780aa0244007811d12621dcc3ba869f002e13a42a3899910fe1834549401780aa2af408e893114a61dd439e80910436003c2a3838f0c32140c4fd8016823b40cc52941138df21e0c13c8676820f1a8c3b9892f16f224dc58e8931020e0e2426a410797420ae43518653184624144fe87e9204901560048abb0ca61a8c5648a590122086c3b98937125e2c745bc906500122aec5648773125e2de449b8b1d1262265c77983331c521e7c0c3811711162a3c611814f10661f944ba815f00a903a63b9892f16f20cd4389839309a902460488619001e140c08380e882231c4c27f88392031041e4fd8755216640bc4ef893112d627a2074c9fb2166296c5298a2f1c061dcc5ba8e290f7624c4497820b04122fc45d087e516f242c4404878316661e7c1a788a48123002455d865322ba290c52c90b30c32003c281902f141e24c449b892f163a2de40048abb17e23aa424386531592308c83289971de60ccc714879f19ea379c0c3805501221902073c0092305038e498892f17e21f945bc800915661cf42db8d9b1e3630b440682a3095e020c0c38c1c81a317f4498892f17422de46cf8e790f062f1414081f2802f2bd44a38d3510c200d457a894116f23e8c1c7894710c2156c4a687cd10b625244868655016a207442480e320d6016c22e81b116661b5408387310e5e231400b82d300ea3fc202cc05903be0b2c412830b07ca0ba40d887f101a100d613481e5006a17447b180bd06c619ea071c84911961c4c83585a70352052c2ae84f70bfa15ea05acfa3016902460048773125e2de47d1893b0f9a24c44388bf317e2265c04880e3071a3a0466383030cf202b40a681530ed60b9c10a83df0af60fac1dd860116b9038e0048fa3132e1c4c05ac9b91e262842048c009132e0244054c15b02ba0c2a048c3f30b7900fe0ae8677070609e43f1400f8012003c01f91a6807b2b3401e403f8012003c01f8a4914ee29fc88d8a7a807f0024007803f130e2acc5288aaf23360cc45698aad1dce1dcc2d985b5126224dc4978bdd156a2e8448e8b1d16f226f448887bd036601864e287b118462fd419f88310cbe3dbc107403f801e00245698efd06621dcc4988937125e2f745f88b1d16f221ec01f911b174224845618091156d00fe0048ad31dfa0cc43b9892f16f235e45608ac90ec600fa00ac07d1da6038a007c009001e00545538ac514ae29f42d58c6312822de40b68ac6807b00245638aa7158a47a44948a8c801f005408f8015159a003c0548a48801f002400a800f156608f45508e71049224c2007c015159a00543ba89311742018477280090eea24bc5bc893117e62e1c4cb8ac915762aa43de88f9007a003a030c00914b2293c4fd8980802b002400a8ab11572194c53e8ac500c20acc2ab89471769018627480b500c2151c00a8ab11572194c52b82f505e60cb41978a4114521af4027845708060004065c009158a3aec33d40b580c200545588ab90ca629f405a800914ae2b1415980cb060a3f9442e850519a5032e288850705a902d6004801515722ac403080b50d4a290434f84e90a8e2b1400091b3009e27dc1a2887f08ae0d7c6e284351fa62c341598783040a1924073894c816b002452b84e90a8e2b1405a84030002032c7b68a410d7a044a065c009157200044c98a7d08120354426850f0a260ba4562873d1452032c0f181e505f20d443c3894d03521f3483540cb85d20b9c5a288fb172a0c2c80b839513d902d60048a571572194c562800119c619d2030c015157229f452b8ab100c202d4220832b14fa295c08880090ca6334c4a08ac50d4a29040658f3d0cda2bd2065c0bd019628a42b2804f13ee04742138a8d01d2214a088c009158a29f43298cd310ba25044788a5702223cf415989cf0f0504460048653158a0bfc33c851518c502d600484e91572194c53e8ac50ed60b9c17482f505ee0bcc088869f0d4a290405a86f9100e)))) (q (q (ReplayFast.packedGroup 6 0x1ffc41588df05ce0ba406a842d188a3f640c280f10c1631dc5ad86ab03d1002e040800b12de29240b28a53149600dc2a58fcb126224bc5c38ba116f22dcc10c8fcf0f7a36b4314400b81020084008800b1316052c53c8a89071e238c2a58fcb128624c44978bdd0dd62e848c989c50319002e005816d02a604f40df81a51f962f8c32d8937125e3ef458e8b7905ce0ba43de8be70246257403f86ab17c220d404e400b8c321cf4094800b0eea02e42a380c72365002e1c78931126e24bc49d8bdd170e2e843f28b1d16f21f3401d88bd15ea318c3de8ea109121ca400e8bcb15e627645b781370f9e1f04355883310722144410800b036241aa094c6190e7a25dc53880bb0eea063c2a391b31466031e27486b7008e27dc027860d09922eec54a81d100e102ee1c78931126e24bc49d8ba117e62c745bc87cd15ea318c00e900f0f7a2f9c244807f0fc621440ad8157060a41ac17382e90d56048a05cc7731f961aac51a404789d221a2003c081008e2a040a18ac714b629bc00389311f962a42023c081004218640238a57157229f4535807b82ce001c4a98883070a0b944c98151139a0ee43b18ea107be2f5439a8192808f020401080110e7a13a435b807b02ca054c09e809b02ea3f2c1bc804680f745cc03d896f1492294c5238a4b006e0ee42a58fcb122a250c497893b16f21f341df904901ad01ee8b98619002201ec00388831262254c3ba854723660ee46e4876307ba179c38a82c3152a43ca03dd17305c2299c4b98a5f14ba238c2a58fcb04122f8c4a18931125e24ec5ee85b5139609ec13b8bf316f21f346538c7700f61ef40c9408b94ce063c51840818042114c008403d807a29f2014cb6f0e2616943c040218042031c01080bb0172008401480811546293c0a3898314720e3c0c786ab1dce24c449b892f0b6a2e8458e8b7901162bd2014ca4902a629d453c802914660e3c0c786ab125e3b9c5bc861b179502e601080b9018f059c5638aa714fa16ac1598dcf23d2340a05cc021017202ee0a18aab037a296c0bf8c7e8173086c01080811546293c53a814713060e3c566877518fe250c4988937125e24ec5ee85b30b6a2e843f28b1d16f21f340c687bd1d42459c0c1865b003a2dbc4fa891b105e12bc5f08e2d0dad020639e8021159a1dd4498892f12722de45b988ed005202e40a587bd009323245c3813d033206fc0408ef90f3a0124349812881731dd449c88ed125e2de44988ba1170e16ac4c08bab078e1e1445b827d13e900a6524815312ee0602010c021003f059c52b8ac7154e2ae45468001003e2f32010c0110052008455e814314b629141c7818f0d563b9c498859517422bd436c801308421adc759853103ae02f45c440218052004c3ba8931126e24bc58e8b7901722a8c5278983150a28e43de8be70d56196c3948021097502e65bc801302d202e44c5818114a502e65e68a4b12f60602045c7bd15e500a60148a5b0172293a014c0130eea24c45d080110d72022c0a18aab000e318c57a8a6f0b2a166c36c835d19a2031c0a0802909861854871819d038e02ea045c0130eea24bc5bc89310022022c0b4c14b03322f2a045cba101162bd205cca4b1c0636ba01ac0b901b21ec200fcc1715e90046008800f00062ac455c855f158e295c0b38169056600046e7820b15ea2cc44a38941129a34d44308b790f9a00d4750879d16aa12bc03a82e7003d05a639e816713260e140b441dd89d21af4027887f01463714191416985ca001c1dc888312a61e847f8879f13f23a8425b829f03c607943b0401180060644007800315622b1c0b4873d02ce0acc5538a571326140c55c86a503ba25544a9895b10c22e843e6892106d236843c180110f8219bc42587f506060c2c83582e907e9077655388f91572232432981670566295c281822900022bd44a38d351b9e35dc5aa8b31165e0eec59e87dd0cf620ec0f281dd04b905a60b4800302ce0acc5638aa714ae2ac44c991e9151a2ae4329822712aa254c4ad8c9917421f3464f80110ada1f741dd87352016423a113c6530e7a232447c88b3044e24fc0a78f6d15ea3d9c4248947129a07940ee82d319321f3413283e5085a257427e80d509f616bc62a42299d6e3722113c6f70df21b6447c88c916da1e7449f84fd0fba1c54389801107f2253426787cd12a1004649083691b421ec2004c0090021088600485fa843b002454f42178012253a013c009004d08560048f22841b0024366420b80121e62104c0090e450816004833283e7002420841ef8012207a0f5c0091af10786004919483bf002478f4159801205620ecc0091b11073e0048c18838f002450141bf80123cea0dec00922790176004805c8377002422541b98012285a0dbc0091fbd06b60048fba835300240f041a78012122a0d2c009036d068600489dc833700241604199801245420cac0091de5064600491a6831700241d5417b8012479a08cc009023105d6004917082df00242c54081801202020b6c009132d05ae00487aa82d300243d6416780122b120b2c00914b1057e0048a2a82a7002453f414d80122b020a5c0091575051e0048aa882870024564413d80122a3a098c009076104760048ab281530024521409b801229b202bcbcb1a32254c7ba892680ab1be43044017800a2ad2001c00900062ab45288ab3001e) (q (ReplayFast.packedGroup 6 0x8f4760404f954608cc13140478136050c3b9892f16f206543b14033800607dc0f685d10201005609c8abc801f0dfc5518a25090a0e02004c21514ce25cc5378a650e7a03ba003c2f10007000c5638007157e2ae438f819114ae003c019832b065a0cbc5208a290012011c34f804f0aca2eec00a894116f21d8c3cf8a6b0766076409081b500e207e412680931e4d011e0018a8d001229f40198ac7000e2afc55c871f001e18640238949128224745bc8f2d0d961e7c5e283d10fb62a5c79a87468067000c5638007157e2ae438f81670f9606441598a571326003c30c800914fa01ec5358a8d00c21a7c354813f00de251c4a48941129a22e4430891d16f21f3479686cb0f3e2f1401983b30fb6076440e88ab013e11d402d85b31efa28a40d8804f068a15941f28121058606d482b824c813f136404f86f5059e1d1204fc8290f62382c0668e8680df000c00a406180062a345638007157e2ae438f81670566295c4c98047128e25044308c9916f2140479686cb178a053c06a8557060a197c06287b8808f000c0b38ab9000e2afc56381b3151a1c7c3e582b314ae264c6e88fc9013e1f24019895510c2326428080d50aae197c4e940339e5a1b2c5e287dc802b059c1598007137e1e0a004c003158e001c55f8ab90e3e06440078a8d002a00244a9401592ea03ca004ca5702ce001c5d089bf15e9000e00380030286296c55e8ac3215624c45d091b915e9000e0038003002a05b40198165029605340f586a721562fa40048937030e0eec58e81a5037e04f45f185010211009e0b6891b19e500560138003000e018403780150ee64244260401580c201bc0078619126224bc5ee8ba11cf200544c58a7915123f2405f401592622e8473c893b0f9a24bc5bc8937163a24745f98bdd0e3e1a9c5f4879d071e318c57a87bd0ab612240238dd1013e272c0e6801480df003c30c8007156e263c53d9143151614ec1c78be31f96238c63f8943126224bc49d8bdd0b6a2fcc5bc87cd13962f9c3de8ca704f61f6c63b8c2880c3001c4b7844514a6295473d8a490ee606cc5f483bb126224dc4978ba1123a2c745bc8fc91ba2018200acc231ede07147b14003801e001c00a803303d6000c004813d0bfa03ca00ac00700de140c0078619066200541c780a3013a24c449b892f12762e845f98b1d16f21f3473c8c6315ea156c244804715120fdc06884d2808f0e3c7508f2d0e3e1a9c07480470fc60b442ee40a38662001c55b898f151628fc8cb86ab0e5238a42fe80ba808f03a43f1810d0ed20b9c4bf8c2318cd00561988046801f001c026800f0322059c159803d000e2afc55c871f154e059c1598a57002a0cbc5148eb7016e340a00acab9000e2afc38f8aa702ce0acc52b8a8d23d221cc681895312b2256c05b8ba111da1f342a88a290e7e2bd2007c007009a004c00a800f000e0134009811f0eea24bc5bc915f000e013408f80130eea24bc5bc80150186000c05180c715462a946de90eb18fe179c2ca824a818f028c08f800700261dd44978b791d11030e003804d00260054061800e802b001c00a804c8187047c00380130eea24bc5bc804d0186004c08f877512622e8400180b718c5003e08f800700261dd44978b790186047c00380130eea24bc5bc80a3001e31fc43985ab1181003e08f800f14e9028e00380a31515030e5278e7b10e6292a051c11f00261dd44988ba11cf224bc5bc8a8512f6368479688f9014502e62f3801c816f165476a40a39f561f7475587b0813f39e47e488bd0f6102764b28ae7147902063038e3480df0afc5294047800e01e4001401f97d2053200ac199042d003e00380130eea24c45c3803b174222f44978b79126e24747228a85154a1bbc89b8e79002a035a003c007008e295c04f804714ae007c003832d148202040238a57000e0cb40078a40808f001c037801f000e374c04080071ba6003e00f800f0ac2011c35e80a30baa077200fc09d003d009e1988026813b047c003405997423a647db8098806f166c53a40258e1a03e2005c5e902a9001e003800b02ce295c56382b31572264c0b380011b9e196c57a8949128224345bc8f331a561b3c7d18bcb16aa0a8c231856b029e035441b402198ba1e72008c65b126224bc5d087e516f21e04367856b1795002e0038021002219942298025006e296c0b28a531492292c2d085fd11c600e42a58b43188a0eec1de800a806f114c01b814315220274540403788a6009402c816d029604f40d281530bfa00e45f18221006e0eec1de842d0d26053c06a8fbc80b3114c02c8a8914f202762a580c280b3114c30c80b700b23e545d180b880b329c404e8058816f114c05b85a118fe02048d940b788a629c40408a1b013b1ca48e440818d6e13a42b2804713ee013c1a284c917763f4c03881b5058d01d63558a1480b325dc519838f0d56063c7738931125e24ec2d28bf316f21f343de8fa300b203a201bcd2d1f95002e5f1842d0781001e04080070696002c0b38a57158e2ae453e8a8d0002373c32d8af5128e25244a08557121a2de41738f3317ce403c3cf8075049e0ecc134836d06ea04ec098401d97421f943c086cf0b2a02da005c08100421864008866500162af454081431336296c1c78a911c26152c7e58c7f128624c449b892f0b6a2fcc58e8b730cb61bac4ec8b6f1bb2) (ReplayFast.packedGroup 6 0x36c0da81730236192402285e700fa1b6465540c5801208ec05880fb10361dc44978b79067628cc06780030d6e13a42b28e671ce608dc03885e7152902c600480c32166206c3b88931125e2de405840c3867628f2058cba1170e0024807833b17ce1ef45188a3314761f74058821900a902fe85d854b016f0cec51940338006037c691916f051e3f5a008c003009e0024008833d07f6057a008c009065600cc05f80bb0eba02dc351801100f502de8d9800906561dc44988937125e2c745bc801100120cf45c3806f174246cc50c8a1d1446286c15c80b6817f000c1fd804e816f0864057cbe7013100ce001804f00120fbc5b580bb00661a8c03dc33d144500ce0018009009e0fbc05d80bf00661dc44978b79067a091a019c00300120cac5b583ef0a8e268c03d80b700661af427480af0b2a0c4c0cd82db06ee09143af8785040e1c5413340bf80120cac2df80a281770cf451240a38006157c3418d33042607b405180ae816f000c2a3807b0d0602bc019821301470b6c122404f8012013c05180ab867602a2051c009009e06ac85d805b0676027e51c83cb1465016e00180090476348c8b781ef0c99013e0018009009e052c0a18175067a057c02d8acd0332451c35189ab0239016e001817902bd013e004832b0026027c0518011009e251c4a08b9b16f20054842805b22ae2a8a02dc6a30d222932027c04f0d46016a051c771126224bc5d08b79009e230c051409b8136258a051ca6f03c22eca04fc00300122dac009809f067a28945168a191446288450e83b90579027e0bc80028033183400c408fa28e023c2fe8a70813b000c55e8ab50d460d32045c2b9013101f635b8d6c80db0864036407b8006151c699801280db13b406b40378b4200da032c0030ba207fc03840478ee62e8c8d540418006037c2b18eae803f263c0678a7a80370fec0014011a22e000a005c00b14390026008814b028605d400f8011028605d400480030286052c5b580a91706063a008c01b0022010403d8a6e8083000c008801b001201044c58a67156e26d43ba809d135601e4036404180060104008c01b0012004455e8a6f008e2a042d08d150d3e1aac05d8a44808f000c5b58a450d5634542cd803988a62aaa008c01b001200448b680b708a629e401c8a888023006c0048011008e40b43b9818f0d3e02ec13f8a330b42385a023c0030012006c0088a5d00ca16840fd8b170a6a1ae41bb8443008e31f2008c003003600245b580110cae40b40c784531471004600d897301ea022c518893700221aac58e86eb0dd2312c0744065803625cc52e808b146216842778931125e2f743558ee709a22e1c5bc839107263d0c7d187bd01d21f5c0828487102202ac096401b8036019455e8ac315ce24c45d0817a80db29e42ac8a2480cb006c0328b0114cd0196001801b008300240208be900da30946e089ab00c90106002819e806b000c34f86ab0d4e1f0c51f401b806a027c00d8a6f06fe2a044cd8abd0c32196c7098a911f96152c7de8931126e24bc4a182eb17422c745b9809316de20bc46f825f085a31147ec81850c1601f45658b5b0d3a1aac107401b806a006c4c58a6722da29e41bf8a891f96238c2a58bd7126224bc49d80a310d62de43e680810249006e00d86ab0d3e00d400480bb146a28cc518827f008102ee3e18002803700d43b98931170e01bc3b9892f16f224dc58e89310fca2e845c3809f0c3200d405d8237201e1ca432d84bb0f6e2d5430384390a0214dc15387d9003608644538af308ca1b3a05dc773126e24bc58e8b79046e196c3db8b5518461b4a04fc035013e29bc55581e115023ad47384035801203cc004809f157a000c537837f1556266c5b58a450d56063c68a8937125e16c458e8e5115220edc62580350fba10bc2f8872b1d91027e04f80b794ce45b42148aa2813f004c3ba892f16f2230a03dcabd15862b9c49887e517421a9c8dc80630f021e0c79982950cb60d4c2b78fbe80df00ec4bb406194e229d46c68dae80b33c6451f40478ab22862007c71f18d500260238009157a29bc03d8ab48013000c0048aad150e44ac61290b3001e1dd47e589a322920fbc53b400fa2562e0a004c0091316299c8b68a8906fe0184859800f14f2152c7e58bd7128624bc49d80a300aa2de43e689a507b9003e001837f1512262c28185e3001e28944cc86190d362da463e894301461be402c406186fe1dcc68a806f126224bc051848517422de415c80b11fce016637b87e28013194c3518773126224dc497893b17e22e8458e8b790f9a21ec0898c6f001201840838059013e0204051809880c3297c1708a5d1ba22f9c2a5862880131a8c3b9892f16f2194c49b8b1d12622fc45d0811310f62414004810700b21b8c03040a38772245204fca8506fe0ee475081768013000c28186a30ee624bc5bc8653126e2c746118c6f12622fc45d0811310f624ec3e6893917d6241452f800917ce053c04c889307263b9c2ca85b102b617740ab8a6323ee28642a9810f0456089433c8e471289026e23c86a3163a0bb47e78122812716d4745407b8d460dfc3804047823a052c351804680df0dfc3b98d15126224bc49d89150b662e845bc87cd057237243b18ea118be0f72030c6a30ee624c45f886531742044c49784d10f0642c41c48bbd08121c4c8bc825e80b7))) (q (q (ReplayFast.packedGroup 6 0x842045c04100d9020608d806c80cb0044032800880df046c02cc08b00b101b601780e680d7171c2e580df015e01c2008c081005e013408280130262046c0088771125e2de409a8931170e01bc49b891d174201ac5528e4514ea2a1419d83bb18d601b2040c02f0262046c008804d020a01ac0098081005e1dc449889371742247409b4081805e00240988121083e004c36c8081012e314a09bcca914f6230465c4081805e0134082808107960872098c02f009a04140d481a707960172096caf919b10416082837702520104009802f15a6069c2cd8ba4825301240044007800e0b72001cff50005049e61f8002824b2c5c001412186c2000a08fd0750005046e4d58002821f2b6c001410d8312000a085c10b000504261e18002820f0fbc00141059a46000a043c087000504068b7800281a7034c00140f99b02000a07bc00713c503d629a800281e30c6c00140e991de000a070d1d30005037e8eb800281b7400c00140d7800e205206ac007102d03460708002819f0c4c00140cd800e079a063c3190005031618a800281870e6c00140bf873a000a059c311000502be0fe8002815b07d400140a583f6000a04fc1ed0005026e1a08002811f0d0c0014073951201cc2768fce80e72de45448a7909da279c31f402f805e00d4004404b94661aac53c40379c0228e201ac0031cce0d82017c02f00e6047401a80ab0152050c0b7803702a63d2c4978b7316f224dc5d88931170e2fc407d80090696052c0d281bf027a1ef432989e71f9e1f6c0a7919d11121f44025809b011e25b405982508137001c09e81a502a605b40f98cb7015a10243888817038608c2047cf4b125e2de40a587bd0fba223441d861912761f3449b8b1d12621f94004834b0b7205740ab819507ca33d45a0857080e700240328037805e047401a80ab01523d2c4978b7902d2050a017c037005e00d407d8009216601940398a9113362a042a580ce80e742cc07d8069124601cc0678771174a023c53b8a79126224dc4978391077a0e4c58e8b79013101ce03490b3017e481c491902f09a23b9c1c98931126e24bc13e8b1d16f23e8c3de809901d229dc4718a8680d342cc2d085a512ee28cc53b80b714f2148c48080e880cb000c8b78d23051e0e740324037806e0024024802f006a42cc3b88931126e24bc5f88b8717422c745b9887b00b62ad45228a811c262a4455e8dd100e6194c117805f0f9e2d6c453883f0ee224c45f88ab5045e194c49b8b1d0fca00241a589fb138e31646258c2103b6406202dd0b30ee224c45d081d321661dc44988bf110f624bc5bc8937163a2e845ee861913f61d54628815d00b616cc048811300d2030c05790ba81231d54556839100ed01a600390b313f61d543b8893117e221ec4978b79126e2c745d08bdd00120d2c62c91790cea044c03484090f92070c44d82ef016602448c98be7129602642194091951201de6118136806f0024024802f006a02fc8c490b3205e24c449b892f17e22e8458e8b7903a621ec903861913f61d543c18c2316aa016c1c883bd13e900be01a873d01f60024017899b156a131c522918503562aac4988937127202445d08871176223b401b80490b36004c54882011f16052427b80770af201562528288806f2aac048899b03c22a040bf81cf1f163b9c6e880550e261f4c45682a50ce6076c43e8cba805f00d404d809f006e03ec8598013005e013a04fc0030012348c1bb9003002607fc2ca90b31749026e01a90b30006004c1a1800900921dc44988bf11742074c827823c80d7027c51a404f8ee224c45f8887b125e2de449b8b1d174228cc53b80b714ea29e447c89010a46024402780988093000c06f85630c9a14bc2e585c7082601c48eb81f102822792017c4ef005d00d601a811d0036000c0a3817902a615540a1873d0296066435187c7228e24c4497893907762de45b988ed0091016e5d38a77014a00fa01ac00307f600d2027c97111c100d6001817904361cf45668035009e065c035801500b6074a035c23d0d46046202dc94717ba0f2c07b404f800e03ec3b8893117e22e1c5d0887b009e2a4455a81e11c26073c10c86f90cce32b403987c9015a4102027c77112622fc443d8937163a2e845ee81d30eaa08f42d981190316044c64f8136806b25dc5408a7714ea00cc5388a790ee217cc0778931125e24e48a3890516f223b41e983bd0776049a019ca790d4629da017ccbb005e033a008c035009e2ada007c00318a2413462c4009801200cc04d805b016e004405880ab0356030c027871f017e42ec3b890eb103624c449b892f0c0a2e8448e8b791f92003c035409b801200cc0d58011013502c619d8a3e813702ac19d85ee80b7016c019c003078600240198011008b0cf40ef4033800626ac049821b0022085456981a900ba206c2a58033008a050a049c5e30005022e35390ec8103126453a404f806a43b2019d0a9125e2dcc5bc8937163a24c42a584ed00660474027814a80672e840498032809f194c04d4045800e13b45698771126e2c744988ba1170e2fc4497821900662af455a8ac3179e194c039811308f2278a019cad317e221ec5bc8ba1232602042f28ab701162aba008c009009e004411d81ab217600cc05f80ab00060024061823b065602c4062869f0d562c2473984e90aca399c518807107b2) (ReplayFast.packedGroup 6 0x29ea00fc01f0022476c3b98931170e00ec281893b0f9a24e45f5892f16e624dc58e8ba1000e011c55e8a2d1522384c6e88b4d00ba010c421805a80bb312c24b8a4506ee049202dc009002228b400381a301da02240be83df197e252c05e83770bea109c07a810d018e2aac35b84e904e2161420a8140808f00448ed877312622e1c01d8503125e2dcc5bc8ba100e6005e3b9892f16f2005c4988ba11ba224dc58e865b16aa308c1de80438fb61f745b784d1128616cc49a401f8ee624bc5bc8937163a24c43f280070022002400f8a79150225dc5388d8d1cda1ef43db84bb201e01845f389750a021adc0858207084e13a43ec8051146611444538711082a323c053824f015a075201cc773125e2de401c805b2299007e0038773125e2de400f805d08a600e600883090086011c8b3401f8012001c027873d0022266c55e8a2d148a2a4401c8773126e2c745a68553189624ec3e68009069606bc06c8ca700ca17d4166801e80cb24e44768bdd1aa2272202ec00708a61dcc49d87cd125e2de45ee801300ba016c551914d010a005c06c88f9035e3544653892c80b71dcc4978b7900ba004449c801312ce002449d87cd11da24dc58e89310fca2e845ee834b0f7a016c542818322ce2f9c80785e70cb61edc280801d00fe1f64375883f114e357a02ec011144a28745e68a2080b71ef446481af11f20282027c0a50d72049c5e0870d01a2037a023c59b1a91010e5128d77144101060358530805b13bc2ac8162802f0eec71d4007802e0044003815f067a050c0ca8e290bfa04f200bc007029606dc08e801102be00241a58143032a0cf43b98e2916ea24c449b892f17e21f9458e8b7920ca08146118b55030e0232007c2b700321632006cc210d9d001e4fd800f0022001c006823b002e14ca006c0070eaa27ec007801100120d2c28180410476010c3bb8533128631644988937125e16942d38391005a2fc43f28b1d16f21c4c3e48675112602d45228abd03b6312c8388110800f1d544fd800f0022001c006823b0eee14cc6288391126224dc497893902ba2fc458e8b7317d621ec0238a81148a2af451681031c262a442d98c4b0a2a2d6c3d8817d0fb9011e0078007001a016c007801104761ddc4988bf113f614cc11e804719420182023c00f002208ec3bb893117e221ec4978b79126e2c745ee89fb18a20e442998755009e01dc08c400d802246ca003c0090eaa27ec00780110696140c020823b0eee14cc6288931125e05745f88ba116f221ec1c880450cea19dc1c187c90f9e224c00381db081a003406b83ec808b1d544fd8aad156a459405c8bca80831d544fd800f0022151c11d8041134500be0088398802f01a45cf400f801e086c00889fb0eaa00bc39e80e7008a005c3b9804709a23e7c1c98391126224bc2d980f717e22e840e1917919a500be3aa89fb001e086c00891b30ee231444988937125e2f745f88ba10fca2c745bc887b03a600bc0ae85a10b660e4402f88a700ba024433a840918b2103c0e080f680bb00448d98e13156a316404c8962805f004450d8a8114ee00bc53c400f93f600443aa809b00ca077c02e80170aa6003a003c4d10f0605742818113000e19dc3e4911301ed01964fd8009013603c4011875500261dc4007892f155a2ad45bc8b7f1795005e55780171559010e3aa8011156a459403d8042808313443b9859512621e24294402f867a03ba011c5d1014500460378011005e008c02080ab0ee624dc48e81eb0359010608d8011005e01040a1813d0bfa01940d2821680cb00bc008811d00460534080809303ae06dc0558f9e80830044017814d028604a407181a080470044036804102a60024090802f029a050c04080ab01521dcc49b892f123a2de4796813d034a464c5f387d91162004409e814308ea00bc0a681eb042e3d647b7401f922a135a008c06f0116019400880b70022022c037801f0b4203fc85d84d08023002404b806500de007c008808f0242170405880e701f6152c8548c51125e0ddc5b980cf018a02b4069841908d61004011858881f72a240028a9081cf29e40028a8081630044004809702421704017816b011601bc56180b1043e38a42b284e51e91025e032808b00de007c0088619005e01740d4881b215224c449b8ba1123a2c7404b80e7156a2af40968a44812f01bc00f802f00ca06a402e854b18a242a44988b871f5a24bc5b98b79126e2c74276881b15862adc55791931f9e0e444fe408b8236022c0088107043601bc00f8619005e01740d4881b0a9642a46288931126e2e1c48e8b1d1f5a025c0738ab5157a2be41c883d701d61d22073c06f215224c45d08fc9003e152c6288b871f5a24bc5b98b7909da464c7e78f2d062d025e017806f00ba42a44988ba11f92007c2a58c51170e3eb449d87cd125e2dcc5f884ed00120d2c3278097156a2af408a8653179e09cc7de8099838603da04bc06f003e152c62890a912622e1c7d6892f16e62de42768fcf1e5a0e44314408b8022041c037801f005e2b0c53d898f156e2a2c29d90a918a224c449b892f06ee0e441c98b1d16f2047c5f38099155d01be017806f15a5007e04580970dba007a05bc01f016e29c453c8a810bfa1de200fc02f01f614ec00f4097801201b409086d9002200bc2e0816b0aca107c27280030942191c235858701a6)) (q (ReplayFast.packedGroup 6 0x2c6bf8a8c801b00040028190801700040038005137d000e0008005157d00060028007158e000c0058a7d151a17f40008dcf0041002e00380050022000c0058ac7000234042298aa680070014003800b001e004c0008ac71b9e2ae432d800d021600d4001801707660f143cf80190029005e06d836f027603940748070800713a435b86ff0b82107c03e80030b0a276c18f400d800a2b1c553803d06ee0032009c00f00161adc210801300810046002812a801b00140038a7d0b5632a4101894907662434878400b800a001c5638ab1151a00342fe801114fa16840054011800a001c0048a8d158e00342fe84f7001e0d2c55c8ab10ca6140c0008dcf00162f2c5ab85a70b4a25544a98d3517421f9407e80530da21b3c02f882d107e072c231889500ae103435280cd0cf500360028007151a003c1a58ab91562194c563801d14fa00046e7801714821a94291890102c2004400581d30c0e18144a387dd1932003429b84ba8023001c00485b5004a1f3c41f801100ad005e0028ab9158e2ac400e80011b9e007c5468a7d09da194c00d8a2923662d645f1800d002e1f72006c005000e29f42768be300022ac4329888b004600940e98947129222e4486800d196d009600380090b6616d43d84023800e00140008ab10ca603f41c889491282082c4868b7904da1b3c5e580830195005e00382970776006400b401b800a2ae400e800115622b1c6e7801b003f00145468a7d09da194c56680c8803b001c0028009001e2a341a58ab91562194c5638503009228a400f8a410d4a148c48083390002373c00e8aa7004a179c5e5802312aa0dc469a803f001500962df858d0d0240ea011cbcb00ae255441f8c99169a01fa00fc01f0b7e026c051401f800e0014563800f009228a45588aa723d215440d788e1001600140038009151a2ae4329873d0b5e00046e78bcd17fe254c5d087e501fa0154367401d800a001c0048ab91562194c56380011b9e00741de83710bf2080c0ae80570b5e037200ec005000e2b1c6e7800115722ac4329801d03a6002c4a389490bee34d448687dd13861b3c4458c20803b001c00485b10b5e1f3c3d8883f0fba17dc02b401796aa005600e89528023181c30287dc801f00145358005000e2b1c0008dcf1c65002e0028007158e373c67f4009800a264a003c167000b001c00280090016052c35386ab029a042c054400b8016001c00280590012003c06d8124801f001434f841f021d002e00580050022008c11d804b001e13bc2d08015002e1dd45c88c7d126224bc015839317422de400f4017800a012c00892070ab201d200ac0170009003e00280230016012c008823b000e00240078015004a46cc3ba8931170e2e840138781018e043436c827100fa0502012c00901b617040124015801200140258007002200dc4338e7112622e1c5d087850f020ddc36c807d002a009e002869f0022002405e80e50a3e09c4201868a801f0024002804b000e16542d58037001e0094063810d04e204ec0a0870d00f90096274801100a2001434f800901b6030c01286ff177602b403e82b50c7a0c7a007c0110012039400780b30049008e0118006804b001434f8009018602fc01240238216002200bc3e91579005608680c7028202bc0b8400b800e0014005807900b1002e00380050d3e0044004804f0476108422980370b3e259c00980410b360804666800a8027034438680f8800f008c0038005002e004c0198011002a1dd4498892f17422de45b9896713f6250c0cb84ed23263f3c1c889f48047005c0098005005e1a8c9034015802a001200bc005023a1a8c0a54013800a2b4c00490b3013603c44fd80070046004c4a18377018a034403884750eea24c45d081d302ba038404f8087125e2de40cb827102660514023809d008a179c30a8be711661a8c25180fd1259001e002801100f61a8c05d4005800a052c008815f002e054c2ac814300120d2c19e87b3126224dc49787e5123a2c745bc87bd000e05340f5821702b206ec0dc865b179212cc08b883b11163dd472f86d7004e0fc40168c8e800f00140a58143002e054c008815f0f6624bc5bc87bd126e2c7449880090696065432d87b709762d5461183bd0fb2053c44e800709de25d46ec81c900620352003c0050286001c00b81530022057c3d9892f16f2052c5aa83bd0f7a24dc58e865b184601fc41a8bcb0976045c44584270f6e065449887e5170e15640b6812f027a06fc0b4821b19ea1adc27481230b0a03047214017802e00140a6801102be052c0a18029027a25e45bd8dbc8053001c07980050022057c19e8143041a1dec4978b7902d1005e0038005028600440af813d12f224bc5bc845302d1001600b800700221d74008823b001202ec0858005067a289a00fc0b500522dbc0334017803e1dcc49b891d12622e845c38011007200ec8ed805b043213b400b91b9009a2b0c0318f770c9e186463580ea802f00448ed877312622e1c01d892f1742005c00891db16f22a2455b8dd12326238c5f38f2d012a24b201cc01f0ee624bc5b98937123a24c43f28ba1000e0044021805b0072266c55e8a2d2372013456180630aa613447998743052a03cc63585a7053226dc5024039803e016c0218773125e2de40038de5043e25d4079803880b703ec54540478b8e11ac2c4404381ce) (ReplayFast.packedGroup 2 0x50006003455c8ac70e3e000453e800b021229047988919122e2e845bc813f000e0024001800515721c7c3cf8fc90366088c4e240018002000c002800f15722b1c006807901e629040058a831519003e0018005154e2ae4563871f001a0424520813f05a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463257 : (runProg 6 (evenMask 217) (s2463257,get4 s2463257 0) p2463257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h53 h58 h59 h61 h64 h91 h100 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2463257 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,(R Z4003 u115 115),Z894,Z894⟩,(R (R Z1687 u105 105) u113 113),Z2396⟩,⟨⟨(R u71 Z301 71),Z3614,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1086 70),(R Z4122 u127 127),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1920 6),Z2580⟩,⟨⟨Z533,Z3787,Z533,Z533⟩,Z1286,Z2086,Z2792⟩,⟨⟨(R u7 Z701 7),Z3922,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1486,(R Z2302 u61 61),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z954,Z4024,Z954,Z954⟩,(R u100 Z1733 100),Z2440⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3663,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1122 7),Z4140,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1952,Z2648⟩,⟨⟨Z579,Z3833,Z579,Z579⟩,(R u123 (R u91 Z1357 91) 123),Z2154,Z2812⟩,⟨⟨Z739,Z3941,Z739,Z739⟩,Z1516,Z2335,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3525,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z995,(R Z4045 u124 124),Z995,Z995⟩,(R u100 Z1836 100),Z2471⟩,⟨⟨Z425,Z3716,Z425,Z425⟩,⟨Z1158,Z4163,Z1158,Z1158⟩,(R u71 Z1997 71),(R u53 Z2703 53)⟩,⟨⟨Z625,Z3873,Z625,Z625⟩,(R u91 Z1403 91),(R Z2194 u59 59),(R Z2880 u64 64)⟩,⟨⟨(R u1 Z798 1),Z3963,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1550,Z2357,Z3327⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3566,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1035,Z4081,Z1035,Z1035⟩,(R u53 Z1866 53),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨Z466,Z3754,Z466,Z466⟩,(R Z1214 u96 96),(R u100 Z2043 100),(R u53 Z2757 53)⟩,⟨⟨(R u70 Z661 70),Z3900,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1452 u61 61),Z2262,Z2909⟩,⟨⟨Z858,Z3981,Z858,Z858⟩,(R (R u32 Z1611 32) u64 64),Z2379,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3439,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z902,(R Z4009 u124 124),Z902,Z902⟩,Z1701,Z2404⟩,⟨⟨(R u71 Z309 71),Z3620,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1095 70),(R (R Z4126 u107 107) u115 115),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1925 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z550,Z3803,Z550,Z550⟩,(R Z1294 u58 58),Z2122,Z2797⟩,⟨⟨Z709,Z3926,Z709,Z709⟩,Z1491,(R (R Z2323 u105 105) u125 125),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3489,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z960,(R Z4029 u124 124),Z960,Z960⟩,Z1757,Z2448⟩,⟨⟨(R u1 Z370 1),Z3672,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1129 7),Z4145,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1967 7),Z2654⟩,⟨⟨Z596,Z3840,Z596,Z596⟩,(R u91 (R Z1369 u89 89) 91),(R (R Z2164 u105 105) u122 122),(R u53 Z2817 53)⟩,⟨⟨(R u32 Z751 32),Z3945,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1528 u96 96),Z2340,Z3304⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3545,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1001,Z4052,Z1001,Z1001⟩,(R u100 Z1841 100),Z2483⟩,⟨⟨Z434,Z3722,Z434,Z434⟩,⟨(R u32 Z1172 32),(R Z4167 u127 127),(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u71 Z2003 71),(R u53 Z2710 53)⟩,⟨⟨Z633,Z3877,Z633,Z633⟩,(R (R Z1427 u96 96) u124 124),Z2224,(R Z2885 u64 64)⟩,⟨⟨(R u1 Z806 1),(R Z3967 u115 115),(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1584 u96 96) u127 127),Z2361,Z3335⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3589,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1057,Z4086,Z1057,Z1057⟩,Z1880,Z2548⟩,⟨⟨Z474,Z3759,Z474,Z474⟩,(R u57 Z1226 57),(R u100 Z2054 100),(R u53 Z2761 53)⟩,⟨⟨(R u70 Z670 70),Z3904,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1462,Z2276,(R u57 Z2927 57)⟩,⟨⟨Z868,Z3987,Z868,Z868⟩,(R u1 Z1644 1),Z2383,Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3446,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,(R Z4013 u127 127),Z925,Z925⟩,(R u100 Z1720 100),(R (R Z2429 u107 107) u127 127)⟩,⟨⟨(R u71 Z313 71),Z3633,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1102 70),(R (R Z4131 u107 107) u127 127),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1940 70),Z2600⟩,⟨⟨Z554,Z3811,Z554,Z554⟩,Z1312,Z2130,(R Z2803 u117 117)⟩,⟨⟨(R u71 Z721 71),Z3932,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1496 32),(R (R Z2327 u105 105) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3500,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z975,Z4034,Z975,Z975⟩,(R Z1768 u36 36),(R Z2460 u64 64)⟩,⟨⟨(R u1 Z379 1),Z3696,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1142 71),(R Z4150 u124 124),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1974 7),Z2662⟩,⟨⟨(R Z605 u5 5),Z3859,(R Z605 u5 5),(R Z605 u5 5)⟩,(R u32 Z1388 32),(R (R Z2168 u105 105) u122 122),(R u53 Z2821 53)⟩,⟨⟨Z761,Z3951,Z761,Z761⟩,(R Z1533 u96 96),Z2345,Z3317⟩⟩,⟨⟨⟨Z188,Z3550,Z188,Z188⟩,⟨Z1005,Z4056,Z1005,Z1005⟩,(R u100 Z1848 100),Z2487⟩,⟨⟨Z443,Z3737,Z443,Z443⟩,(R u32 Z1181 32),Z2013,(R (R u53 Z2722 53) u61 61)⟩,⟨⟨(R u6 Z642 6),Z3881,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1431,Z2230,Z2897⟩,⟨⟨(R u65 Z824 65),(R Z3973 u124 124),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1592 32),Z2366,Z3351⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3596,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1067 6),(R Z4113 u107 107),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1903 u69 69) u117 117),Z2557⟩,⟨⟨(R Z495 u27 27),Z3775,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1269,(R u57 Z2072 57),Z2766⟩,⟨⟨(R u70 Z677 70),Z3908,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1478 u125 125),Z2283,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z876,(R Z3995 u107 107),Z876,Z876⟩,(R u1 Z1653 1),Z2387,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z947 u115 115),Z4018,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1725,Z2435⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3644,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1113 7),Z4136,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1947 70),(R Z2618 u59 59)⟩,⟨⟨Z575,Z3827,Z575,Z575⟩,(R (R Z1320 u89 89) u122 122),(R Z2140 u58 58),(R u53 Z2808 53)⟩,⟨⟨(R u71 Z729 71),Z3936,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1506,Z2331,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z88,Z3517,Z88,Z88⟩,⟨Z984,Z4040,Z984,Z984⟩,(R u100 Z1828 100),Z2464⟩,⟨⟨(R u65 Z405 65),Z3710,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1152 71),(R (R Z4155 u115 115) u124 124),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z1988 71),Z2686⟩,⟨⟨Z613,Z3863,Z613,Z613⟩,(R u32 Z1392 32),Z2181,(R (R (R Z2854 u115 115) u117 117) u127 127)⟩,⟨⟨(R Z789 u96 96),(R Z3959 u107 107),(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1538 32),Z2353,Z3321⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3559,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u53 Z1019 53),Z4061,(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1852,(R u57 Z2497 57)⟩,⟨⟨Z457,Z3743,Z457,Z457⟩,Z1196,(R Z2033 u36 36),Z2753⟩,⟨⟨(R u6 Z650 6),Z3885,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1439,Z2239,Z2903⟩,⟨⟨Z847,(R Z3977 u127 127),Z847,Z847⟩,(R u32 Z1599 32),Z2371,Z3373⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3606,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1074 6),(R Z4117 u115 115),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1912 6),(R Z2565 u58 58)⟩,⟨⟨(R Z522 u107 107),Z3782,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1274,(R u57 Z2078 57),Z2771⟩,⟨⟨(R u7 Z691 7),Z3918,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1482 32),(R Z2297 u61 61),(R (R Z3077 u59 59) u64 64)⟩,⟨⟨Z884,Z3999,Z884,Z884⟩,Z1661,Z2392,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3433,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z895,(R Z4004 u115 115),Z895,Z895⟩,Z1693,Z2398⟩,⟨⟨(R u71 Z302 71),Z3615,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1089 70),(R Z4123 u107 107),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1921 6),Z2583⟩,⟨⟨Z537,Z3789,Z537,Z537⟩,(R Z1291 u58 58),Z2117,Z2793⟩,⟨⟨(R u7 Z703 7),Z3923,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1487,Z2306,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3473,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z956,Z4025,Z956,Z956⟩,Z1736,Z2442⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3665,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1124 7),(R Z4141 u115 115),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1958,Z2649⟩,⟨⟨Z580,Z3835,Z580,Z580⟩,(R u123 (R u91 Z1366 91) 123),Z2156,Z2813⟩,⟨⟨(R u32 Z745 32),Z3942,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1517,Z2336,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3531,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z998,Z4046,Z998,Z998⟩,(R u100 Z1837 100),Z2473⟩,⟨⟨Z428,Z3718,Z428,Z428⟩,⟨Z1163,(R Z4164 u127 127),Z1163,Z1163⟩,(R u71 Z1999 71),(R u53 Z2704 53)⟩,⟨⟨(R Z627 u69 69),Z3874,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1404 91),(R Z2195 u59 59),(R Z2881 u64 64)⟩,⟨⟨(R u1 Z800 1),Z3964,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1560 u27 27),Z2358,Z3328⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3568,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1041,Z4082,Z1041,Z1041⟩,(R u53 Z1869 53),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z468,Z3756,Z468,Z468⟩,(R Z1215 u96 96),Z2045,(R u53 Z2758 53)⟩,⟨⟨(R u70 Z664 70),Z3901,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1453 u61 61),(R u100 Z2264 100),Z2910⟩,⟨⟨Z860,Z3982,Z860,Z860⟩,(R (R u32 Z1612 32) u64 64),Z2380,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3441,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,(R Z4010 u124 124),Z905,Z905⟩,Z1710,Z2406⟩,⟨⟨(R u71 Z310 71),Z3623,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1097 70),(R Z4128 u107 107),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1926,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z551,Z3805,Z551,Z551⟩,(R Z1295 u58 58),Z2124,(R Z2800 u117 117)⟩,⟨⟨(R u71 Z714 71),(R Z3927 u115 115),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1492 32),(R Z2324 u105 105),Z3198⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3491,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z963,Z4030,Z963,Z963⟩,Z1758,(R Z2456 u64 64)⟩,⟨⟨(R u1 Z373 1),Z3689,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1130 7),(R Z4146 u127 127),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1968 7),Z2656⟩,⟨⟨Z599,Z3841,Z599,Z599⟩,Z1375,(R Z2165 u105 105),(R u53 Z2818 53)⟩,⟨⟨Z752,Z3946,Z752,Z752⟩,(R Z1529 u96 96),Z2341,(R (R (R Z3312 u96 96) u124 124) u127 127)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3546,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1002,(R Z4053 u107 107),Z1002,Z1002⟩,(R u100 Z1842 100),Z2484⟩,⟨⟨Z437,Z3725,Z437,Z437⟩,(R u32 Z1174 32),(R u71 Z2004 71),(R u53 Z2712 53)⟩,⟨⟨(R u6 Z635 6),Z3878,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1428,Z2226,Z2887⟩,⟨⟨(R u1 Z809 1),(R Z3968 u115 115),(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1588 32),Z2362,Z3337⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3591,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1060 6),(R Z4087 u124 124),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1883,Z2551⟩,⟨⟨Z478,Z3760,Z478,Z478⟩,(R u57 Z1234 57),Z2061,(R u53 Z2762 53)⟩,⟨⟨(R u70 Z673 70),Z3905,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1468,Z2278,(R u57 Z2928 57)⟩,⟨⟨Z872,Z3988,Z872,Z872⟩,(R u1 Z1647 1),Z2384,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z926 91),(R Z4014 u127 127),(R u91 Z926 91),(R u91 Z926 91)⟩,(R u100 Z1721 100),(R (R Z2431 u107 107) u127 127)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3635,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1103 70),Z4132,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1941 70),Z2606⟩,⟨⟨Z564,Z3817,Z564,Z564⟩,(R (R Z1317 u89 89) u122 122),Z2132,(R Z2804 u117 117)⟩,⟨⟨(R u71 Z723 71),(R Z3933 u124 124),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1497 32),(R (R Z2328 u105 105) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3501,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z976,Z4037,Z976,Z976⟩,(R Z1769 u36 36),(R Z2461 u64 64)⟩,⟨⟨(R u1 Z382 1),Z3701,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1144 71),Z4151,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1976 7),Z2665⟩,⟨⟨(R Z606 u5 5),Z3860,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1389,(R Z2169 u122 122),Z2823⟩,⟨⟨Z772,Z3952,Z772,Z772⟩,Z1534,Z2346,Z3318⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3553,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u53 Z1008 53),(R Z4057 u115 115),(R u53 Z1008 53),(R u53 Z1008 53)⟩,(R u100 Z1849 100),(R u57 Z2490 57)⟩,⟨⟨Z450,Z3739,Z450,Z450⟩,Z1186,Z2014,(R (R u53 Z2724 53) u61 61)⟩,⟨⟨(R u6 Z644 6),Z3882,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1433,Z2233,Z2899⟩,⟨⟨(R u65 Z830 65),(R Z3974 u124 124),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1593 32),Z2367,Z3352⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3598,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1069 6),Z4114,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1904 u69 69) u117 117),Z2560⟩,⟨⟨(R Z500 u27 27),Z3776,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1270,(R u57 Z2074 57),Z2767⟩,⟨⟨(R u70 Z679 70),Z3911,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1479 u89 89) u125 125),Z2285,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z878,(R Z3996 u107 107),Z878,Z878⟩,(R u1 Z1655 1),Z2388,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z951,Z4021,Z951,Z951⟩,Z1727,Z2436⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3645,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1116 7),(R Z4137 u124 124),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1949 70),(R Z2619 u59 59)⟩,⟨⟨Z576,Z3828,Z576,Z576⟩,(R Z1321 u122 122),(R Z2141 u58 58),(R u53 Z2809 53)⟩,⟨⟨(R u71 Z730 71),(R Z3937 u127 127),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1512,Z2332,Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3519,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z990,Z4041,Z990,Z990⟩,(R u100 Z1831 100),Z2466⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3712,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1153 71),(R Z4156 u115 115),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1991 71),(R u100 Z2689 100)⟩,⟨⟨Z616,Z3864,Z616,Z616⟩,(R u32 Z1393 32),Z2188,(R (R (R Z2858 u115 115) u117 117) u127 127)⟩,⟨⟨(R Z791 u96 96),(R Z3960 u107 107),(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1543 32),Z2354,Z3323⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3560,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u53 Z1022 53),(R Z4062 u127 127),(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1853,(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z459,Z3746,Z459,Z459⟩,Z1202,(R Z2034 u36 36),(R u53 Z2754 53)⟩,⟨⟨(R u6 Z651 6),Z3886,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1440,Z2242,Z2906⟩,⟨⟨Z849,(R Z3978 u127 127),Z849,Z849⟩,(R u32 Z1601 32),Z2372,Z3375⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3610,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1076 6),Z4119,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1914 6),(R Z2566 u58 58)⟩,⟨⟨Z527,Z3783,Z527,Z527⟩,Z1275,(R u57 Z2080 57),Z2779⟩,⟨⟨(R u7 Z694 7),(R Z3919 u107 107),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1483 32),(R Z2299 u61 61),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z886,Z4000,Z886,Z886⟩,(R u65 Z1670 65),Z2393,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3434,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z896,Z4007,Z896,Z896⟩,Z1698,Z2399⟩,⟨⟨(R u71 Z303 71),Z3616,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1091 70),(R Z4124 u107 107),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1923 6),Z2586⟩,⟨⟨Z538,Z3795,Z538,Z538⟩,(R Z1292 u58 58),Z2118,Z2794⟩,⟨⟨(R u7 Z704 7),Z3924,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1488,Z2311,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3479,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z957,(R Z4026 u115 115),Z957,Z957⟩,Z1744,Z2444⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3668,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1126 7),Z4143,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u7 Z1962 7),Z2651⟩,⟨⟨Z584,Z3837,Z584,Z584⟩,(R u123 (R u91 Z1367 91) 123),Z2158,Z2814⟩,⟨⟨Z746,Z3943,Z746,Z746⟩,Z1525,Z2337,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3534,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z999,(R Z4047 u127 127),Z999,Z999⟩,(R u100 Z1838 100),Z2477⟩,⟨⟨Z431,Z3719,Z431,Z431⟩,⟨Z1164,(R Z4165 u124 124),Z1164,Z1164⟩,(R u71 Z2000 71),(R u53 Z2706 53)⟩,⟨⟨(R Z628 u69 69),Z3875,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1409 91),(R Z2196 u59 59),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z802 1),Z3965,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u91 Z1571 91),Z2359,Z3331⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3569,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4083,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R Z1874 u5 5),Z2541⟩,⟨⟨Z469,Z3757,Z469,Z469⟩,(R u57 Z1223 57),(R u100 Z2048 100),(R u53 Z2759 53)⟩,⟨⟨(R u70 Z667 70),Z3902,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1454 u61 61),(R u100 Z2267 100),Z2911⟩,⟨⟨Z863,Z3983,Z863,Z863⟩,(R (R u32 Z1613 32) u64 64),Z2381,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3443,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z911,Z4011,Z911,Z911⟩,(R Z1715 u36 36),Z2410⟩,⟨⟨(R u71 Z311 71),Z3629,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1099 70),(R (R Z4129 u107 107) u124 124),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1935 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z552,Z3806,Z552,Z552⟩,Z1306,Z2126,(R Z2801 u117 117)⟩,⟨⟨(R u71 Z717 71),(R Z3928 u115 115),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1493 32),(R (R Z2325 u105 105) u125 125),Z3199⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3495,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z964,(R Z4031 u127 127),Z964,Z964⟩,Z1760,(R Z2458 u64 64)⟩,⟨⟨(R u1 Z376 1),Z3690,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1132,(R Z4147 u115 115),Z1132,Z1132⟩,(R u7 Z1971 7),Z2658⟩,⟨⟨(R Z601 u5 5),Z3854,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1386 32),(R (R Z2166 u105 105) u122 122),(R u53 Z2819 53)⟩,⟨⟨(R u32 Z755 32),Z3947,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1530 u96 96),Z2342,(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3547,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1003,Z4054,Z1003,Z1003⟩,(R u100 Z1846 100),Z2485⟩,⟨⟨Z440,Z3733,Z440,Z440⟩,Z1176,Z2005,(R u53 Z2713 53)⟩,⟨⟨(R u6 Z638 6),Z3879,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1429,Z2227,Z2890⟩,⟨⟨Z814,Z3971,Z814,Z814⟩,(R u32 Z1589 32),Z2363,Z3339⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3593,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1063 6),Z4088,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1889,Z2553⟩,⟨⟨Z481,Z3762,Z481,Z481⟩,(R u57 Z1235 57),(R u57 Z2067 57),Z2764⟩,⟨⟨(R u70 Z674 70),Z3906,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1476 u89 89) u125 125),Z2280,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z873,Z3993,Z873,Z873⟩,(R u1 Z1649 1),Z2385,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z929 91),Z4015,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u100 Z1722 100),(R (R Z2433 u107 107) u127 127)⟩,⟨⟨Z315,Z3641,Z315,Z315⟩,⟨Z1105,Z4133,Z1105,Z1105⟩,(R u70 Z1944 70),(R Z2615 u59 59)⟩,⟨⟨Z565,Z3823,Z565,Z565⟩,(R (R Z1318 u89 89) u122 122),Z2135,Z2806⟩,⟨⟨(R u71 Z726 71),(R Z3934 u124 124),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1499,Z2329,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3505,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z977,(R Z4038 u107 107),Z977,Z977⟩,(R u100 Z1773 100),Z2462⟩,⟨⟨(R u1 Z385 1),Z3707,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1146 71),(R Z4152 u127 127),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1977 7),(R Z2673 u36 36)⟩,⟨⟨Z610,Z3861,Z610,Z610⟩,Z1390,Z2171,Z2824⟩,⟨⟨Z778,Z3957,Z778,Z778⟩,(R u32 Z1536 32),Z2348,Z3319⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3555,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u53 Z1013 53),Z4059,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u100 Z1850 100),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨Z451,Z3741,Z451,Z451⟩,Z1190,Z2019,(R (R u53 Z2725 53) u61 61)⟩,⟨⟨(R u6 Z647 6),Z3883,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1434,Z2235,Z2901⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3975,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1595 32),Z2368,Z3353⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3602,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1071 6),Z4115,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1905,(R Z2562 u58 58)⟩,⟨⟨(R u91 Z503 91),Z3778,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1271,Z2075,Z2768⟩,⟨⟨Z686,Z3912,Z686,Z686⟩,(R (R Z1480 u89 89) u125 125),Z2287,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z880,Z3997,Z880,Z880⟩,(R u1 Z1656 1),Z2389,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3469,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z952,(R Z4022 u107 107),Z952,Z952⟩,(R u100 Z1730 100),Z2437⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3651,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1118 7),Z4138,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1950 70),(R Z2620 u59 59)⟩,⟨⟨Z577,Z3829,Z577,Z577⟩,(R u91 Z1354 91),(R Z2142 u58 58),(R u53 Z2810 53)⟩,⟨⟨(R u71 Z732 71),(R Z3938 u127 127),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1513,Z2333,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3521,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z992,(R Z4042 u115 115),Z992,Z992⟩,(R u100 Z1833 100),Z2467⟩,⟨⟨Z421,Z3713,Z421,Z421⟩,⟨(R u71 Z1155 71),(R (R Z4157 u115 115) u127 127),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1993 71),(R u100 Z2692 100)⟩,⟨⟨Z618,Z3866,Z618,Z618⟩,(R u32 Z1394 32),(R Z2191 u59 59),Z2859⟩,⟨⟨Z792,Z3961,Z792,Z792⟩,(R u32 Z1544 32),Z2355,Z3324⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3563,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1025 u5 5),Z4079,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u53 Z1860 53),(R u57 Z2502 57)⟩,⟨⟨Z460,Z3749,Z460,Z460⟩,(R Z1210 u96 96),(R u100 Z2038 100),(R u53 Z2755 53)⟩,⟨⟨(R u6 Z653 6),Z3896,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1450 u61 61),(R Z2245 u36 36),Z2907⟩,⟨⟨Z854,Z3979,Z854,Z854⟩,(R (R u32 Z1609 32) u64 64),Z2374,Z3376⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3611,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1077 6),(R Z4120 u124 124),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1915 6),(R Z2567 u58 58)⟩,⟨⟨Z529,Z3784,Z529,Z529⟩,Z1277,(R u57 Z2081 57),Z2790⟩,⟨⟨(R u7 Z695 7),(R Z3920 u107 107),(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1484 32),(R Z2300 u61 61),Z3158⟩,⟨⟨Z889,Z4001,Z889,Z889⟩,(R u65 Z1673 65),Z2394,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3437,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z898,Z4008,Z898,Z898⟩,Z1699,Z2401⟩,⟨⟨(R u71 Z308 71),Z3619,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1093 70),(R Z4125 u107 107),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1924 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z540,Z3801,Z540,Z540⟩,(R Z1293 u58 58),Z2121,Z2796⟩,⟨⟨(R u7 Z706 7),Z3925,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1490,Z2317,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨Z35,Z3488,Z35,Z35⟩,⟨Z958,Z4028,Z958,Z958⟩,Z1746,Z2446⟩,⟨⟨Z368,Z3670,Z368,Z368⟩,⟨(R u7 Z1127 7),(R Z4144 u124 124),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1965 7),Z2652⟩,⟨⟨Z590,Z3839,Z590,Z590⟩,(R u123 (R u91 Z1368 91) 123),Z2161,Z2815⟩,⟨⟨(R u32 Z749 32),Z3944,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1526,Z2339,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3539,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1000,Z4049,Z1000,Z1000⟩,(R u100 Z1839 100),Z2482⟩,⟨⟨Z433,Z3721,Z433,Z433⟩,⟨(R u32 Z1168 32),(R (R Z4166 u124 124) u127 127),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u71 Z2002 71),(R u53 Z2707 53)⟩,⟨⟨(R Z631 u69 69),Z3876,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1415,Z2223,(R Z2884 u64 64)⟩,⟨⟨(R u1 Z804 1),Z3966,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u91 Z1572 91),Z2360,Z3333⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3570,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z1056 u69 69) u117 117),(R Z4084 u115 115),(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1879,Z2547⟩,⟨⟨Z472,Z3758,Z472,Z472⟩,(R u57 Z1225 57),(R u100 Z2049 100),(R u53 Z2760 53)⟩,⟨⟨(R u70 Z668 70),Z3903,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,(R (R Z2272 u107 107) u124 124),(R u57 Z2926 57)⟩,⟨⟨Z866,Z3984,Z866,Z866⟩,Z1640,Z2382,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3445,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z919 u27 27),Z4012,(R Z919 u27 27),(R Z919 u27 27)⟩,(R Z1716 u36 36),Z2412⟩,⟨⟨(R u71 Z312 71),Z3632,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1100 70),(R Z4130 u107 107),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1938 70),(R Z2593 u122 122)⟩,⟨⟨Z553,Z3809,Z553,Z553⟩,Z1307,Z2128,(R Z2802 u117 117)⟩,⟨⟨(R u71 Z720 71),Z3931,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1494 32),(R Z2326 u125 125),Z3200⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3498,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z973,Z4032,Z973,Z973⟩,Z1763,(R Z2459 u64 64)⟩,⟨⟨(R u1 Z377 1),Z3691,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1139 71),Z4149,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1973 7),Z2660⟩,⟨⟨(R Z602 u5 5),Z3858,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1387 32),(R (R Z2167 u105 105) u122 122),(R u53 Z2820 53)⟩,⟨⟨(R u32 Z758 32),Z3948,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1531 u96 96),Z2343,(R (R (R Z3315 u96 96) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3548,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1004,Z4055,Z1004,Z1004⟩,(R u100 Z1847 100),Z2486⟩,⟨⟨Z442,Z3735,Z442,Z442⟩,(R u32 Z1178 32),Z2011,(R (R u53 Z2721 53) u61 61)⟩,⟨⟨(R u6 Z641 6),Z3880,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1430,Z2229,Z2896⟩,⟨⟨(R u65 Z821 65),Z3972,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1590 32),Z2365,Z3341⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3595,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1065 6),(R Z4089 u127 127),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1901 u69 69) u117 117),Z2554⟩,⟨⟨Z487,Z3763,Z487,Z487⟩,(R Z1237 u27 27),(R u57 Z2070 57),Z2765⟩,⟨⟨(R u70 Z676 70),Z3907,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1477 u89 89) u125 125),Z2281,Z3072⟩,⟨⟨Z875,Z3994,Z875,Z875⟩,(R u1 Z1650 1),Z2386,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z935 91),Z4016,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1724,(R (R Z2434 u107 107) u127 127)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3642,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1110,(R Z4134 u115 115),Z1110,Z1110⟩,(R u70 Z1946 70),(R Z2616 u59 59)⟩,⟨⟨Z574,Z3826,Z574,Z574⟩,(R (R Z1319 u89 89) u122 122),(R Z2138 u58 58),(R u53 Z2807 53)⟩,⟨⟨(R u71 Z727 71),Z3935,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1500,Z2330,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3512,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z981,Z4039,Z981,Z981⟩,(R (R Z1798 u107 107) u115 115),Z2463⟩,⟨⟨(R u65 Z399 65),Z3708,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1150 71),(R Z4154 u115 115),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1978 7),(R u100 Z2685 100)⟩,⟨⟨Z612,Z3862,Z612,Z612⟩,Z1391,Z2175,(R (R (R Z2853 u115 115) u117 117) u127 127)⟩,⟨⟨(R Z786 u96 96),Z3958,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1537 32),Z2351,Z3320⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3557,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u53 Z1017 53),(R Z4060 u124 124),(R u53 Z1017 53),(R u53 Z1017 53)⟩,(R u100 Z1851 100),(R u57 Z2496 57)⟩,⟨⟨Z454,Z3742,Z454,Z454⟩,Z1193,Z2025,(R (R u53 Z2726 53) u61 61)⟩,⟨⟨(R u6 Z648 6),Z3884,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1436,Z2236,Z2902⟩,⟨⟨Z845,Z3976,Z845,Z845⟩,(R u32 Z1598 32),Z2369,Z3372⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3603,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1073 6),Z4116,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1909 6),(R Z2563 u58 58)⟩,⟨⟨(R u91 Z506 91),Z3780,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1272,(R u57 Z2076 57),Z2770⟩,⟨⟨(R u7 Z688 7),Z3917,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1481,Z2294,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z882,Z3998,Z882,Z882⟩,(R u1 Z1659 1),Z2390,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3470,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z953,Z4023,Z953,Z953⟩,(R u100 Z1731 100),Z2439⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3661,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1120 7),(R Z4139 u127 127),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1951 70),Z2647⟩,⟨⟨Z578,Z3830,Z578,Z578⟩,(R u123 (R u91 Z1355 91) 123),(R Z2143 u58 58),Z2811⟩,⟨⟨Z735,Z3940,Z735,Z735⟩,Z1514,Z2334,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3524,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z993,Z4044,Z993,Z993⟩,(R u100 Z1834 100),Z2469⟩,⟨⟨Z424,Z3715,Z424,Z424⟩,⟨(R u71 Z1156 71),(R Z4162 u124 124),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1994 71),(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z622,Z3868,Z622,Z622⟩,Z1395,(R Z2193 u59 59),Z2875⟩,⟨⟨(R u1 Z795 1),Z3962,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1549,Z2356,Z3325⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3564,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1032,(R Z4080 u107 107),Z1032,Z1032⟩,(R u53 Z1864 53),(R u57 Z2503 57)⟩,⟨⟨Z463,Z3750,Z463,Z463⟩,(R Z1213 u96 96),(R u100 Z2042 100),(R u53 Z2756 53)⟩,⟨⟨Z656,Z3897,Z656,Z656⟩,(R Z1451 u61 61),(R u100 Z2260 100),Z2908⟩,⟨⟨Z856,Z3980,Z856,Z856⟩,(R (R u32 Z1610 32) u64 64),Z2377,Z3378⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3613,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1079,Z4121,Z1079,Z1079⟩,(R u6 Z1918 6),Z2579⟩,⟨⟨Z532,Z3786,Z532,Z532⟩,Z1283,(R u57 Z2083 57),Z2791⟩,⟨⟨(R u7 Z700 7),Z3921,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1485 32),(R Z2301 u61 61),Z3178⟩,⟨⟨Z892,Z4002,Z892,Z892⟩,(R u65 Z1679 65),Z2395,Z3425⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463257 ok2463257)
