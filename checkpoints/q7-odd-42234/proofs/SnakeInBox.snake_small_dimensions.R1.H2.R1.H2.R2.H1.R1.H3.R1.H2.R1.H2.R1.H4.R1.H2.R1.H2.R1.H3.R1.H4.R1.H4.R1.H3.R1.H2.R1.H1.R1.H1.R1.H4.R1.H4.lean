import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2477760 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17114800369) (lf 286725) (lf 286725)) (node (lf 100616656707747) (lf 704517) (lf 100616656707747) (lf 100616656707747)) (lf 95509714830349899919622172) (lf 6913024035)) (node (node (lf 1433745) (lf 3178785) (lf 1433745) (lf 1433745)) (node (lf 7315267629) (lf 13422362641) (lf 7315267629) (lf 7315267629)) (lf 35738222010417) (lf 136904835916005)) (node (node (lf 101715631349909) (lf 3408193) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959873587) (lf 109963377180726) (lf 3959873587) (lf 3959873587)) (lf 1044949476249747592) (lf 132507057873125)) (node (node (lf 35736342749213) (lf 3457387) (lf 35736342749213) (lf 35736342749213)) (node (lf 66524279021593) (lf 138553901154406) (lf 66524279021593) (lf 66524279021593)) (lf 16174948559) (lf 62129856913457))) (node (node (node (lf 1351813) (lf 3162371) (lf 1351813) (lf 1351813)) (node (lf 31339370061863) (lf 17046683653) (lf 31339370061863) (lf 31339370061863)) (lf 139100905971885) (lf 130307766132901)) (node (node (lf 1712273) (lf 3424553) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 16912449553) (lf 1433647) (lf 1433647)) (lf 6644342851) (lf 136905372803241)) (node (node (lf 102815008792731) (lf 3490121) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464594523139899412) (lf 128655343566906) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5167996997) (lf 9298240007368016167116)) (node (node (lf 2886000675) (lf 3359091) (lf 2886000675) (lf 2886000675)) (lf 136901614280873) (lf 5839069209) (lf 16175177937))) (node (node (node (lf 6198790635083801870468) (lf 3211529) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289417) (lf 13422362631) (lf 128104984289417) (lf 128104984289417)) (lf 69823350956063) (lf 13208364209366475784230)) (node (node (lf 810733705035423876) (lf 3162419) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11745452199) (lf 136349643374616) (lf 11745452199) (lf 11745452199)) (lf 43435608825923) (lf 109412288176133265261609002)) (node (node (lf 10537361557) (lf 3227993) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579666835947558) (lf 13422510152) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15906611405) (lf 69826438324327)) (node (node (lf 55528894308389) (lf 3416479) (lf 55528894308389) (lf 55528894308389)) (lf 94902964506261946789871642) (lf 1810637) (lf 8523833451))) (node (node (node (lf 1417349) (lf 3424531) (lf 1417349) (lf 1417349)) (node (lf 129204227498147) (lf 16912449543) (lf 129204227498147) (lf 129204227498147)) (lf 106115691372703) (lf 62129454243881)) (node (node (lf 1253401) (lf 3178809) (lf 1253401) (lf 1253401)) (node (lf 91882494582086001678942224) (lf 139649252048936) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 4899528773) (lf 62129722712141)) (node (node (lf 6375596059) (lf 3342691) (lf 6375596059) (lf 6375596059)) (node (lf 66524279136309) (lf 15301640282) (lf 66524279136309) (lf 66524279136309)) (lf 14966989007) (lf 132507192058031)) (node (node (lf 8412490009117514285188) (lf 1089553) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738222026797) (lf 17114587343) (lf 139104060407996)))) (node (node (node (node (lf 548899) (lf 2089153) (lf 548899) (lf 548899)) (node (lf 127005875314855) (lf 15301640197) (lf 127005875314855) (lf 127005875314855)) (lf 106115557187741) (lf 1876069)) (node (node (lf 1695879) (lf 3293473) (lf 1695879) (lf 1695879)) (node (lf 90673421238059478307651620) (lf 737297) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 11806208975238779568160) (lf 132506789404873)) (node (node (lf 828746454143238280) (lf 3547567) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3959840787) (lf 126456051843126) (lf 3959840787) (lf 3959840787)) (lf 50032947060803) (lf 139104127639781)) (node (node (lf 10805829789) (lf 3342701) (lf 10805829789) (lf 10805829789)) (node (lf 101717107974297) (lf 138554169589866) (lf 101717107974297) (lf 101717107974297)) (lf 8855378520966094717072) (lf 13577312605488510992464))) (node (node (node (lf 188423) (lf 3227907) (lf 188423) (lf 188423)) (node (lf 89462576903014139050622984) (lf 10200743943) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9298023808194401697948) (lf 129757943210148)) (node (node (lf 1812127763) (lf 3162411) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 92369177608216) (lf 7449485359) (lf 7449485359)) (lf 11880144576919061954627) (lf 9150666052579048063144)) (node (node (lf 1286173) (lf 3342667) (lf 1286173) (lf 1286173)) (node (lf 101716973625493) (lf 139650460008506) (lf 101716973625493) (lf 101716973625493)) (lf 6241787981) (lf 9298226494919463764140)) (node (node (lf 6644129827) (lf 3539315) (lf 6644129827) (lf 6644129827)) (lf 136902151184537) (lf 189124053631000) (lf 1007667))) (node (node (node (lf 368657) (lf 3195149) (lf 368657) (lf 368657)) (node (lf 8560118005452542083208) (lf 737287) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 69823216672815) (lf 130857454854342)) (node (node (lf 30238650343447) (lf 3375413) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452263) (lf 100066832859176) (lf 16040452263) (lf 16040452263)) (lf 56630151028807) (lf 109412288176132714901618730)) (node (node (lf 12684894365) (lf 3490139) (lf 12684894365) (lf 12684894365)) (node (lf 11437260579116744491030) (lf 131954818023496) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5436465223) (lf 69826438324271)) (node (node (lf 88255274414894044026257412) (lf 3359103) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 94905178115550791936065562) (lf 16980353181) (lf 8255266875))) (node (node (node (lf 1679533) (lf 3195157) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 10200743953) (lf 129205167055019) (lf 129205167055019)) (lf 140200551866551) (lf 66528037642341)) (node (node (lf 2214797335) (lf 3440955) (lf 2214797335) (lf 2214797335)) (node (lf 106114751783081) (lf 109963242962996) (lf 106114751783081) (lf 106114751783081)) (lf 5436416069) (lf 68726792478797)) (node (node (lf 86441664369572614550798358) (lf 3457381) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 31339772715033) (lf 16643981402) (lf 31339772715033) (lf 31339772715033)) (lf 16040714443) (lf 131407411994799)) (node (node (lf 1368103) (lf 11274616837) (lf 1368103) (lf 1368103)) (lf 33539064504349) (lf 1827025) (lf 1720444884832075838)))) (node (node (node (node (lf 10872733828) (lf 2072817) (lf 10872733828) (lf 10872733828)) (node (lf 127005875364007) (lf 15704342533) (lf 127005875364007) (lf 127005875364007)) (lf 139100906021045) (lf 55531981545509)) (node (node (lf 927837191354318982) (lf 3309861) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218155) (lf 15435874321) (lf 15906218155) (lf 15906218155)) (lf 12953575613) (lf 128108608430249)) (node (node (lf 50029859676187) (lf 3227973) (lf 50029859676187) (lf 50029859676187)) (node (lf 31339638579237) (lf 138550679928886) (lf 31339638579237) (lf 31339638579237)) (lf 58829979607107) (lf 139104127639725)) (node (node (lf 10805813401) (lf 3309935) (lf 10805813401) (lf 10805813401)) (node (lf 136902151184567) (lf 139654083887216) (lf 136902151184567) (lf 136902151184567)) (lf 14832672917) (lf 13577312605488242360368))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582280) (lf 12080021511) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356244535) (lf 1892455)) (node (node (lf 29138736029715) (lf 3309867) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 105563317338136) (lf 4228243495) (lf 4228243495)) (lf 55530505183301) (lf 1925227)) (node (node (lf 6241361947) (lf 3342673) (lf 6241361947) (lf 6241361947)) (node (lf 103366241058964) (lf 125357211287616) (lf 103366241058964) (lf 103366241058964)) (lf 7315628109) (lf 69826572574827)) (node (node (lf 93469629776035) (lf 3424633) (lf 93469629776035) (lf 93469629776035)) (lf 9150418326558640242840) (lf 12765696389844770185242) (lf 8121032761))) (node (node (node (lf 368669) (lf 3326221) (lf 368669) (lf 368669)) (node (lf 58827831877675) (lf 15435874311) (lf 58827831877675) (lf 58827831877675)) (lf 96114251527134608856825886) (lf 130857387475110)) (node (node (lf 47830836371475) (lf 3506485) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737416622121) (lf 11274993704) (lf 35737416622121) (lf 35737416622121)) (lf 56630687948871) (lf 130857723322570)) (node (node (lf 8117414157133615939732) (lf 3342685) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 104465954168982) (lf 737366) (lf 104465954168982) (lf 104465954168982)) (lf 6375989323) (lf 110621361578709332567638062)) (node (node (lf 99517413499043) (lf 3473791) (lf 99517413499043) (lf 99517413499043)) (lf 105015911211163) (lf 52232909938767) (lf 68726792364093))) (node (node (node (lf 647185) (lf 3227927) (lf 647185) (lf 647185)) (node (lf 1053944579064430763) (lf 12080021521) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 140200551833759) (lf 66527500738601)) (node (node (lf 1677893641) (lf 3195197) (lf 1677893641) (lf 1677893641)) (node (lf 132504104607913) (lf 126455917625396) (lf 132504104607913) (lf 132504104607913)) (lf 128106595147973) (lf 62129722662957)) (node (node (lf 10671579287) (lf 3424615) (lf 10671579287) (lf 10671579287)) (node (lf 35737953542169) (lf 128658162139236) (lf 35737953542169) (lf 35737953542169)) (lf 1712209) (lf 140203773452463)) (node (node (lf 56628003282983) (lf 12214255621) (lf 56628003282983) (lf 56628003282983)) (lf 35738221977645) (lf 1712289) (lf 17114718431)))) (node (node (node (node (lf 303109) (lf 16712081601) (lf 303109) (lf 303109)) (node (lf 8486322024707362447494) (lf 16643981317) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115557138589) (lf 13134550210374361710628)) (node (node (lf 663569) (lf 3309863) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 16107044881) (lf 12684992677) (lf 12684992677)) (lf 12953559201) (lf 136904835899593)) (node (node (lf 50031738740763) (lf 3211591) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538930286613) (lf 12482953274) (lf 33538930286613) (lf 33538930286613)) (lf 13826097355) (lf 139104396091597)) (node (node (lf 2617548835) (lf 3441009) (lf 2617548835) (lf 2617548835)) (lf 106115288703145) (lf 5839052823) (lf 16175194345))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160359) (lf 12482723847) (lf 128105521160359) (lf 128105521160359)) (lf 35738356211759) (lf 13208364209916567371846)) (node (node (lf 99516339658901) (lf 3211569) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 125354526933016) (lf 11879702699) (lf 11879702699)) (lf 15369576645) (lf 59930565173291)) (node (node (lf 4093878293) (lf 3473751) (lf 4093878293) (lf 4093878293)) (node (lf 31339772698647) (lf 136352327729216) (lf 31339772698647) (lf 31339772698647)) (lf 15906480331) (lf 62129856897103)) (node (node (lf 55528357404707) (lf 3187075) (lf 55528357404707) (lf 55528357404707)) (lf 34638710399019) (lf 68725718605901) (lf 8523849851))) (node (node (node (lf 1286289) (lf 3260687) (lf 1286289) (lf 1286289)) (node (lf 10994736874783114616866) (lf 16107044871) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691405487) (lf 57731273498697)) (node (node (lf 84023517438318590189256710) (lf 3424567) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695672361) (lf 128654135607336) (lf 62125695672361) (lf 62125695672361)) (lf 113263121064070) (lf 130857655943338)) (node (node (lf 4228128799) (lf 3514795) (lf 4228128799) (lf 4228128799)) (node (lf 1515577) (lf 16107044950) (lf 1515577) (lf 1515577)) (lf 7449862223) (lf 132507192090831)) (node (node (lf 125905692598437) (lf 1105925) (lf 125905692598437) (lf 125905692598437)) (lf 103366643761306) (lf 69825364451359) (lf 14020088513050138345532))) (node (node (node (lf 647199) (lf 3277083) (lf 647199) (lf 647199)) (node (lf 4094009387) (lf 12482723857) (lf 4094009387) (lf 4094009387)) (lf 9371810785588483047582) (lf 62129453998121)) (node (node (lf 101715094462613) (lf 3211583) (lf 101715094462613) (lf 101715094462613)) (node (lf 3691421747) (lf 138550545711156) (lf 3691421747) (lf 3691421747)) (lf 128106595131529) (lf 68726792429613)) (node (node (lf 14966579351) (lf 3211625) (lf 14966579351) (lf 14966579351)) (node (lf 66524279119897) (lf 139653278580836) (lf 66524279119897) (lf 66524279119897)) (lf 12396576851988690042896) (lf 1974385)) (node (node (lf 56628540203047) (lf 12885426181) (lf 56628540203047) (lf 56628540203047)) (lf 68723839311901) (lf 6778806339) (lf 17114833145))))) (node (node (node (node (node (lf 548869) (lf 2089209) (lf 548869) (lf 548869)) (node (lf 127004935774371) (lf 1089622) (lf 127004935774371) (lf 127004935774371)) (lf 95509714816837451367415836) (lf 7181459523)) (node (node (lf 1695889) (lf 3211553) (lf 1695889) (lf 1695889)) (node (lf 4094009381) (lf 13422960712) (lf 4094009381) (lf 4094009381)) (lf 35738221944865) (lf 128108608659657)) (node (node (lf 101715094446217) (lf 3440961) (lf 101715094446217) (lf 101715094446217)) (node (lf 3691405347) (lf 12214517814) (lf 3691405347) (lf 3691405347)) (lf 1044949476249731208) (lf 139104396091627)) (node (node (lf 35736342749209) (lf 3178861) (lf 35736342749209) (lf 35736342749209)) (node (lf 94300641436780481776779288) (lf 139653412798566) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 14027432137) (lf 62129856716849))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (node (lf 31339370061861) (lf 17046741118) (lf 31339370061861) (lf 31339370061861)) (lf 139100905971869) (lf 128108474179749)) (node (node (lf 1543675923) (lf 3457321) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 16912621692) (lf 3288719403) (lf 3288719403)) (lf 5033746499) (lf 132506789159081)) (node (node (lf 10604478619) (lf 3162443) (lf 10604478619) (lf 10604478619)) (node (lf 11363464596172608667668) (lf 131953878499386) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241755211) (lf 9298240007368016167084)) (node (node (lf 3422871587) (lf 3391859) (lf 3422871587) (lf 3422871587)) (lf 136901614280857) (lf 8120885273) (lf 16175145169))) (node (node (node (lf 7379382255801213173892) (lf 3227913) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 13422878792) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823216705591) (lf 131407277777095)) (node (node (lf 1237015) (lf 3227955) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 138548666662936) (lf 12819226795) (lf 12819226795)) (lf 47833655337027) (lf 109411845445267746617638954)) (node (node (lf 12684861595) (lf 3293529) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579666835947542) (lf 125357748158536) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 8707854109071898132676) (lf 61030076833871)) (node (node (lf 55528894341157) (lf 3441021) (lf 55528894341157) (lf 55528894341157)) (lf 94905178124558541550665770) (lf 2072797) (lf 8523833435))) (node (node (node (lf 1679493) (lf 3473683) (lf 1679493) (lf 1679493)) (node (lf 129205167038635) (lf 16912539772) (lf 129205167038635) (lf 129205167038635)) (lf 140200686117047) (lf 66527500755017)) (node (node (lf 18143619768341) (lf 3211577) (lf 18143619768341) (lf 18143619768341)) (node (lf 91882494649641645491191824) (lf 100067638165556) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 40136939708425) (lf 62129722712109)) (node (node (lf 4228112407) (lf 3375461) (lf 4228112407) (lf 4228112407)) (node (lf 35737953558569) (lf 15435874394) (lf 35737953558569) (lf 35737953558569)) (lf 16040730831) (lf 140203907735759)) (node (node (lf 8412526037914533249156) (lf 1187973) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738222026781) (lf 17114587295) (lf 2089087)))) (node (node (node (node (lf 9518817198302440767492) (lf 16980582641) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059360931) (lf 15301910628) (lf 100617059360931) (lf 100617059360931)) (lf 139101174472891) (lf 59930430972003)) (node (node (lf 1433759) (lf 3178789) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 1187930) (lf 11879686315) (lf 11879686315)) (lf 11806208975238779502624) (lf 132506789404841)) (node (node (lf 828750302635278472) (lf 3424579) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 92484965266054652776169490) (lf 128655075131446) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 58829979623499) (lf 130307900350669)) (node (node (lf 106113677910169) (lf 3162479) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614297269) (lf 139653681234026) (lf 136901614297269) (lf 136901614297269)) (lf 1810629) (lf 13577312605488510992432))) (node (node (node (lf 319495) (lf 3260675) (lf 319495) (lf 319495)) (node (lf 89464347826477860678582308) (lf 10201653272) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9298023808194401632412) (lf 1062977070777794724)) (node (node (lf 3422773267) (lf 3195179) (lf 3422773267) (lf 3422773267)) (node (lf 3154468903) (lf 98966247473176) (lf 3154468903) (lf 3154468903)) (lf 1613893) (lf 8855486620552901755048)) (node (node (lf 2214830107) (lf 3457359) (lf 2214830107) (lf 2214830107)) (node (lf 103366442524836) (lf 109964048269376) (lf 103366442524836) (lf 103366442524836)) (lf 7315529805) (lf 9298240007367613317292)) (node (node (lf 11208532131) (lf 3252619) (lf 11208532131) (lf 11208532131)) (lf 136901614182553) (lf 52233044189259) (lf 811059))) (node (node (node (lf 630801) (lf 3244301) (lf 630801) (lf 630801)) (node (lf 8560118009301034123400) (lf 1106010) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 69823216672799) (lf 130857454854310)) (node (node (lf 47830836387863) (lf 3391797) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 102265856147496) (lf 16040583343) (lf 16040583343)) (lf 56630687899719) (lf 131407546245323)) (node (node (lf 12684861589) (lf 3178845) (lf 12684861589) (lf 12684861589)) (node (lf 101717107859607) (lf 136352864600136) (lf 101717107859607) (lf 101717107859607)) (lf 6376005711) (lf 69826438291535)) (node (node (lf 95119098552483) (lf 3383707) (lf 95119098552483) (lf 95119098552483)) (lf 94905178124557991190806554) (lf 16980353229) (lf 8255135803))) (node (node (node (lf 918828892453732484) (lf 3227925) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167022243) (lf 10201735192) (lf 129205167022243) (lf 129205167022243)) (lf 140200551866543) (lf 62129454227529)) (node (node (lf 3825410071) (lf 3506491) (lf 3825410071) (lf 3825410071)) (node (lf 132503030849705) (lf 12080300084) (lf 132503030849705) (lf 132503030849705)) (lf 44535120437257) (lf 68726792478765)) (node (node (lf 10805829787) (lf 3539301) (lf 10805829787) (lf 10805829787)) (node (lf 66524279136297) (lf 16912449626) (lf 66524279136297) (lf 66524279136297)) (lf 14966972615) (lf 140203773485263)) (node (node (lf 30239321546787) (lf 11275378728) (lf 30239321546787) (lf 30239321546787)) (lf 68723570860085) (lf 1810641) (lf 1720444884831944766)))) (node (node (node (node (lf 1089541) (lf 16980517057) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 15704563818) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 139100906021037) (lf 59930430971941)) (node (node (lf 139273) (lf 3162407) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 15436226662) (lf 11879686309) (lf 11879686309)) (lf 12953575609) (lf 136905372803301)) (node (node (lf 50029725442067) (lf 3293509) (lf 50029725442067) (lf 50029725442067)) (node (lf 33538661834789) (lf 139650191573046) (lf 33538661834789) (lf 33538661834789)) (lf 12175256455500821782594) (lf 139104396091621)) (node (node (lf 12953329817) (lf 3342703) (lf 12953329817) (lf 12953329817)) (node (lf 101717107875993) (lf 138555109113976) (lf 101717107875993) (lf 101717107875993)) (lf 14765555860) (lf 13577312604388730732592))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678565896) (lf 12080701492) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356244527) (lf 61029942616103)) (node (node (lf 29139004465171) (lf 3522861) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468967) (lf 109961363914776) (lf 7449468967) (lf 7449468967)) (lf 11953832472922519257092) (lf 61030211084387)) (node (node (lf 2214830101) (lf 3359063) (lf 2214830101) (lf 2214830101)) (node (lf 1499191) (lf 126456722931776) (lf 1499191) (lf 1499191)) (lf 14027432139) (lf 62129856929871)) (node (node (lf 1351717) (lf 3449251) (lf 1351717) (lf 1351717)) (lf 9150449853405433495704) (lf 12765696388745191309338) (lf 206716307046456))) (node (node (node (lf 630813) (lf 3162383) (lf 630813) (lf 630813)) (node (lf 58827831894059) (lf 15436144742) (lf 58827831894059) (lf 58827831894059)) (lf 96114251527134608588390430) (lf 1908841)) (node (node (lf 47832446984211) (lf 3522869) (lf 47832446984211) (lf 47832446984211)) (node (lf 62125695688745) (lf 11275026472) (lf 62125695688745) (lf 62125695688745)) (lf 98530627489893313900199942) (lf 130857723322538)) (node (node (lf 1302559) (lf 3277151) (lf 1302559) (lf 1302559)) (node (lf 101167352037526) (lf 15301640278) (lf 101167352037526) (lf 101167352037526)) (lf 7449731147) (lf 110621361574202983892762670)) (node (node (lf 125905692565667) (lf 3506559) (lf 125905692565667) (lf 125905692565667)) (lf 104466222637226) (lf 69825364451415) (lf 1711436586065690716))) (node (node (node (lf 253959) (lf 3162395) (lf 253959) (lf 253959)) (node (lf 1417261) (lf 12080783412) (lf 1417261) (lf 1417261)) (lf 9371810785588751548590) (lf 57731139051561)) (node (node (lf 3825410069) (lf 3277117) (lf 3825410069) (lf 3825410069)) (node (lf 7084346957107568115856) (lf 128654940913716) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 110514274869385) (lf 68727060930637)) (node (node (lf 12819095707) (lf 3457383) (lf 12819095707) (lf 12819095707)) (node (lf 66524816023605) (lf 131956697071716) (lf 66524816023605) (lf 66524816023605)) (lf 62127843434573) (lf 8855513644349823500462)) (node (node (lf 56628540153895) (lf 12214902838) (lf 56628540153895) (lf 56628540153895)) (lf 35738221977629) (lf 122060556337312) (lf 17114718399)))) (node (node (node (node (lf 565253) (lf 2040001) (lf 565253) (lf 565253)) (node (lf 8486322024707295297670) (lf 16644087928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 139101174472885) (lf 13134568224772871192612)) (node (node (lf 1187977) (lf 3326247) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 16107315312) (lf 15906218149) (lf 15906218149)) (lf 7121298999747529801888) (lf 136904835899561)) (node (node (lf 50031738707987) (lf 3227975) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782372) (lf 12482986042) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15705161931) (lf 139104396091565)) (node (node (lf 2885984291) (lf 3457393) (lf 2885984291) (lf 2885984291)) (lf 106115288703129) (lf 52232641372183) (lf 16175194321))) (node (node (node (lf 79790579942186610048679940) (lf 3547567) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160357) (lf 12483354682) (lf 128105521160357) (lf 128105521160357)) (lf 35738356211743) (lf 13208364209916567371814)) (node (node (lf 10537345173) (lf 3244337) (lf 10537345173) (lf 10537345173)) (node (lf 11879702695) (lf 126454038577176) (lf 11879702695) (lf 11879702695)) (lf 15369609413) (lf 61030076801099)) (node (node (lf 6241361941) (lf 3490135) (lf 6241361941) (lf 6241361941)) (node (lf 30239992635415) (lf 138551351017536) (lf 30239992635415) (lf 30239992635415)) (lf 14027432133) (lf 62129856897071)) (node (node (lf 55528894275619) (lf 3219847) (lf 55528894275619) (lf 55528894275619)) (lf 33539064487979) (lf 68725718605853) (lf 8389615723))) (node (node (node (lf 1417361) (lf 3293455) (lf 1417361) (lf 1417361)) (node (lf 10994736881380184383522) (lf 16107233392) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 106115691405471) (lf 57731273498665)) (node (node (lf 100615985504407) (lf 3473719) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446957) (lf 131952670539816) (lf 62126769446957) (lf 62126769446957)) (lf 126457663250566) (lf 1941613)) (node (node (lf 6375612447) (lf 3162467) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558581) (lf 16643981398) (lf 35737953558581) (lf 35737953558581)) (lf 100949364644900102929465414) (lf 132507192090799)) (node (node (lf 125906229469349) (lf 1089543) (lf 125906229469349) (lf 125906229469349)) (lf 104466155389082) (lf 69825364418639) (lf 1711436585126035516))) (node (node (node (lf 647215) (lf 3408159) (lf 647215) (lf 647215)) (node (lf 7315234859) (lf 12483436602) (lf 7315234859) (lf 7315234859)) (lf 1581121) (lf 66527500509225)) (node (node (lf 101715631349911) (lf 3277119) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959857203) (lf 139650057355316) (lf 3959857203) (lf 3959857203)) (lf 1044949476249747652) (lf 110016382146554406048989228)) (node (node (lf 14966841503) (lf 3359083) (lf 14966841503) (lf 14966841503)) (node (lf 35737953443865) (lf 128658296356966) (lf 35737953443865) (lf 35737953443865)) (lf 114912858317001) (lf 62129856946281)) (node (node (lf 88858040197222780681601030) (lf 12885991488) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 68723570810925) (lf 6778806307) (lf 17114833137))))) (node (node (node (node (node (lf 286739) (lf 17114800321) (lf 286739) (lf 286739)) (node (lf 100617059377319) (lf 737285) (lf 100617059377319) (lf 100617059377319)) (lf 106115557187765) (lf 7181459491)) (node (node (lf 1302663) (lf 3244321) (lf 1302663) (lf 1302663)) (node (lf 7315234853) (lf 704529) (lf 7315234853) (lf 7315234853)) (lf 35737953509409) (lf 128108608659625)) (node (node (lf 720660063086346376) (lf 3473729) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691405331) (lf 12214550582) (lf 3691405331) (lf 3691405331)) (lf 1663051) (lf 132507057873101)) (node (node (lf 35736342732825) (lf 3195245) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288719541) (lf 131957099724906) (lf 106115288719541) (lf 106115288719541)) (lf 132505178579145) (lf 62129722695761))) (node (node (node (lf 1105927) (lf 3195139) (lf 1105927) (lf 1105927)) (node (lf 57727649128485) (lf 1105937) (lf 57727649128485) (lf 57727649128485)) (lf 7084401006900703232156) (lf 130307497435301)) (node (node (lf 1812111379) (lf 3506473) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 17046683665) (lf 3288719399) (lf 3288719399)) (lf 6644359235) (lf 136904835670185)) (node (node (lf 12483526811) (lf 3195211) (lf 12483526811) (lf 12483526811)) (node (lf 103916265447589) (lf 136351925076026) (lf 103916265447589) (lf 103916265447589)) (lf 7315497035) (lf 8855504637150434525356)) (node (node (lf 6644097059) (lf 3424627) (lf 6644097059) (lf 6644097059)) (lf 106115288604825) (lf 8120770585) (lf 8892402629997261095088))) (node (node (node (lf 7379454313395251101828) (lf 3293449) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 704519) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 69823216705583) (lf 131407277777063)) (node (node (lf 30238247673875) (lf 3277107) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452267) (lf 139648178307096) (lf 16040452267) (lf 16040452267)) (lf 56629748359235) (lf 109412288176133265261412394)) (node (node (lf 14832345243) (lf 3359067) (lf 14832345243) (lf 14832345243)) (node (lf 11437233557518980268054) (lf 126457259802696) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1695823) (lf 61030076833839)) (node (node (lf 88253503491431971867082756) (lf 3473789) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 94905178124558541550665754) (lf 1810589) (lf 8523833403))) (node (node (node (lf 1417373) (lf 3490067) (lf 1417373) (lf 1417373)) (node (lf 102816082649251) (lf 17046683655) (lf 102816082649251) (lf 102816082649251)) (lf 105015911309487) (lf 66527500754985)) (node (node (lf 1677910037) (lf 3359035) (lf 1677910037) (lf 1677910037)) (node (lf 91882494649641645356941328) (lf 102266661453876) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 5436416071) (lf 68726792478821)) (node (node (lf 6375596055) (lf 3391845) (lf 6375596055) (lf 6375596055)) (node (lf 35737953558553) (lf 15704342618) (lf 35737953558553) (lf 35737953558553)) (lf 13893198023) (lf 140203773485287)) (node (node (lf 8412526040113556504708) (lf 10200743941) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723839311931) (lf 139652943691934) (lf 69826438225983)))) (node (node (node (node (lf 1335429) (lf 2072825) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 15435874309) (lf 127005338427555) (lf 127005338427555)) (lf 103916399665325) (lf 57731139264549)) (node (node (lf 1695903) (lf 3195173) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 15301640209) (lf 11611234469) (lf 11611234469)) (lf 11806208975238511067168) (lf 136904835915977)) (node (node (lf 828750302635262088) (lf 3178821) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1482805) (lf 131953610063926) (lf 1482805) (lf 1482805)) (lf 50033081278531) (lf 130307900350637)) (node (node (lf 10805829785) (lf 3211631) (lf 10805829785) (lf 10805829785)) (node (lf 106115288719529) (lf 136355548954736) (lf 106115288719529) (lf 106115288719529)) (lf 1810581) (lf 111225344864161882050265136))) (node (node (node (lf 581639) (lf 3293443) (lf 581639) (lf 581639)) (node (lf 89464347790445215167578120) (lf 11274616839) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9298023808193998979228) (lf 127558718357668)) (node (node (lf 10109040946669330530323) (lf 3244331) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 4228243499) (lf 100065759117336) (lf 4228243499) (lf 4228243499)) (lf 55530236715075) (lf 9150666052579047833768)) (node (node (lf 1946378261) (lf 3178833) (lf 1946378261) (lf 1946378261)) (node (lf 103366442524820) (lf 12885606464) (lf 103366442524820) (lf 103366442524820)) (lf 6241755205) (lf 1957999)) (node (node (lf 11476967587) (lf 3375481) (lf 11476967587) (lf 11476967587)) (lf 7084382990303170461848) (lf 52233044189211) (lf 203417839222834))) (node (node (node (lf 368645) (lf 3260685) (lf 368645) (lf 368645)) (node (lf 8560118009301034107016) (lf 15301640199) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 96111964126363120197550110) (lf 1071984270166769830)) (node (node (lf 47832447000599) (lf 3424565) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 105564391079976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630151012419) (lf 131407546245291)) (node (node (lf 14832345237) (lf 3195229) (lf 14832345237) (lf 14832345237)) (node (lf 105015642742935) (lf 138551887888456) (lf 105015642742935) (lf 105015642742935)) (lf 7449747535) (lf 69826438291503)) (node (node (lf 99517145063587) (lf 3408255) (lf 99517145063587) (lf 99517145063587)) (lf 105016045559979) (lf 16980353181) (lf 2072701))) (node (node (node (lf 253969) (lf 3277077) (lf 253969) (lf 253969)) (node (lf 837765199746654370) (lf 11274616849) (lf 837765199746654370) (lf 837765199746654370)) (lf 140200551866527) (lf 62129454227497)) (node (node (lf 18143619751945) (lf 3522875) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751766697) (lf 12080332852) (lf 106114751766697) (lf 106114751766697)) (lf 5436416009) (lf 68727060930661)) (node (node (lf 10805829783) (lf 3359079) (lf 10805829783) (lf 10805829783)) (node (lf 66524279136281) (lf 17046683738) (lf 66524279136281) (lf 66524279136281)) (lf 16040714439) (lf 140203773485231)) (node (node (lf 56627600613411) (lf 12080021509) (lf 56627600613411) (lf 56627600613411)) (lf 68723570860077) (lf 14832771233) (lf 1720444884026638398)))) (node (node (node (node (lf 73733) (lf 2072769) (lf 73733) (lf 73733)) (node (lf 8486285992611741450374) (lf 16107044869) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 139100906021021) (lf 13134568226422340206660)) (node (node (lf 270353) (lf 3211559) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 15704342545) (lf 12685025453) (lf 12685025453)) (lf 12953559225) (lf 132506789388489)) (node (node (lf 50031738724379) (lf 3342661) (lf 50031738724379) (lf 50031738724379)) (node (lf 29140480991253) (lf 105565599039546) (lf 29140480991253) (lf 29140480991253)) (lf 12175328513094859710530) (lf 132507057823949)) (node (node (lf 7084274890716363292816) (lf 3375473) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 136901614297257) (lf 139654620758136) (lf 136901614297257) (lf 136901614297257)) (lf 6376054855) (lf 16175194349))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 101716168335525) (lf 12214255623) (lf 101716168335525) (lf 101716168335525)) (lf 35738356244511) (lf 57731273252903)) (node (node (lf 29139004497941) (lf 3457327) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 10201251864) (lf 7449600047) (lf 7449600047)) (lf 13758963909) (lf 61030211084363)) (node (node (lf 4093911069) (lf 3408215) (lf 4093911069) (lf 4093911069)) (node (lf 34638441930791) (lf 128655746220096) (lf 34638441930791) (lf 34638441930791)) (lf 13758980293) (lf 62129856929839)) (node (node (lf 29139809902627) (lf 3473785) (lf 29139809902627) (lf 29139809902627)) (lf 9150449853405299277976) (lf 12765696389844702937114) (lf 16712016057))) (node (node (node (lf 630829) (lf 3211535) (lf 630829) (lf 630829)) (node (lf 58827831861283) (lf 15704342535) (lf 58827831861283) (lf 58827831861283)) (lf 96114251522628260181950494) (lf 62129454243941)) (node (node (lf 47832447049751) (lf 3359031) (lf 47832447049751) (lf 47832447049751)) (node (lf 62126769446959) (lf 125355600674856) (lf 62126769446959) (lf 62126769446959)) (lf 98531217785703672605851654) (lf 1071986469458493610)) (node (node (lf 2214846491) (lf 3318163) (lf 2214846491) (lf 2214846491)) (node (lf 855785096552431766) (lf 15435874390) (lf 855785096552431766) (lf 855785096552431766)) (lf 6375989319) (lf 132507192090855)) (node (node (lf 125906229436579) (lf 3539327) (lf 125906229436579) (lf 125906229436579)) (lf 104466222637210) (lf 52232909938719) (lf 1711436586065690684))) (node (node (node (lf 647175) (lf 3195163) (lf 647175) (lf 647175)) (node (lf 3288703019) (lf 12214255633) (lf 3288703019) (lf 3288703019)) (lf 9371810785588751548574) (lf 66528037642313)) (node (node (lf 88520954929301) (lf 3309885) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855234388183685070992) (lf 131953475846196) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107132035271) (lf 68727060930605)) (node (node (lf 14966579355) (lf 3506535) (lf 14966579355) (lf 14966579355)) (node (lf 31339638497305) (lf 136354743648356) (lf 31339638497305) (lf 31339638497305)) (lf 62127843434569) (lf 9372026984762365821102)) (node (node (lf 56628003266595) (lf 12482723845) (lf 56628003266595) (lf 56628003266595)) (lf 68723839311925) (lf 6913040483) (lf 17114587327)))) (node (node (node (node (lf 1122437) (lf 1974465) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 16912449541) (lf 1384489) (lf 1384489)) (lf 139101174472877) (lf 13134568226422339960868)) (node (node (lf 1319057) (lf 3375401) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 16643981329) (lf 15906349229) (lf 15906349229)) (lf 4765294659) (lf 128108474212521)) (node (node (lf 10404224882845128286226) (lf 3342663) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782356) (lf 125356808634426) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1679437) (lf 139104127590605)) (node (node (lf 3422855203) (lf 3482023) (lf 3422855203) (lf 3422855203)) (lf 136902151184565) (lf 1540282755446259734) (lf 16175194289))) (node (node (node (lf 79791760533807327459983364) (lf 3383707) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447385737) (lf 12885426183) (lf 128104447385737) (lf 128104447385737)) (lf 69823350956087) (lf 13208337187768711561254)) (node (node (lf 12147957909) (lf 3309873) (lf 12147957909) (lf 12147957909)) (node (lf 12819243183) (lf 128653061865496) (lf 12819243183) (lf 12819243183)) (lf 1026932878649892996) (lf 61030076801067)) (node (node (lf 6241624093) (lf 3178841) (lf 6241624093) (lf 6241624093)) (node (lf 34638307581975) (lf 139650862661696) (lf 34638307581975) (lf 34638307581975)) (lf 15906513101) (lf 69826572574799)) (node (node (lf 29140078370853) (lf 3375485) (lf 29140078370853) (lf 29140078370853)) (lf 34638576115739) (lf 1567303803656044572) (lf 8389615707))) (node (node (node (lf 1679505) (lf 3326223) (lf 1679505) (lf 1679505)) (node (lf 10994736881380318601250) (lf 16643981319) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 140200686117051) (lf 66528037642343)) (node (node (lf 86871620378758) (lf 3506487) (lf 86871620378758) (lf 86871620378758)) (node (lf 62126769446953) (lf 136350717116456) (lf 62126769446953) (lf 62126769446953)) (lf 1646665) (lf 62129722712165)) (node (node (lf 2080595991) (lf 3195235) (lf 2080595991) (lf 2080595991)) (node (lf 31339772813353) (lf 16912449622) (lf 31339772813353) (lf 31339772813353)) (lf 14027448523) (lf 140203907735783)) (node (node (lf 125906229502117) (lf 1106053) (lf 125906229502117) (lf 125906229502117)) (lf 1548349) (lf 69825364418591) (lf 16980484285))) (node (node (node (lf 9961593105864873607174) (lf 3490079) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703013) (lf 12885426193) (lf 3288703013) (lf 3288703013)) (lf 35738356260913) (lf 108807456308923179341512744)) (node (node (lf 101715094462601) (lf 3350935) (lf 101715094462601) (lf 101715094462601)) (node (lf 3557187619) (lf 102266795671606) (lf 3557187619) (lf 3557187619)) (lf 936859236700815496) (lf 110016824881924623630434348)) (node (node (lf 8191210140627843104918) (lf 3391851) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524816023593) (lf 131956831289446) (lf 66524816023593) (lf 66524816023593)) (lf 14027448521) (lf 62129856946257)) (node (node (lf 88859811084653856798556166) (lf 13422362629) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 68723570810909) (lf 7181492323) (lf 2089213))))) (node (node (node (node (node (lf 548883) (lf 2089201) (lf 548883) (lf 548883)) (node (lf 127005338443943) (lf 1089626) (lf 127005338443943) (lf 127005338443943)) (lf 106115557187757) (lf 106993846205060452603936802)) (node (node (lf 1433735) (lf 3277089) (lf 1433735) (lf 1433735)) (node (lf 7315365933) (lf 1187926) (lf 7315365933) (lf 7315365933)) (lf 11806208975238779568176) (lf 136905372803303)) (node (node (lf 828750302635278484) (lf 3522881) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3959840803) (lf 125356540198966) (lf 3959840803) (lf 3959840803)) (lf 50033081294923) (lf 132507057873069)) (node (node (lf 10625473221738958618640) (lf 3309933) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 101717107974313) (lf 136355146301546) (lf 101717107974313) (lf 101717107974313)) (lf 16174948553) (lf 62129722499121))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (node (lf 57728185999397) (lf 1187975) (lf 57728185999397) (lf 57728185999397)) (lf 9298023808194401697964) (lf 129757943210180)) (node (node (lf 3422724115) (lf 3522857) (lf 3422724115) (lf 3422724115)) (node (lf 4228259887) (lf 17046839422) (lf 4228259887) (lf 4228259887)) (lf 6644392003) (lf 9150666052579048063176)) (node (node (lf 12483543195) (lf 3293515) (lf 12483543195) (lf 12483543195)) (node (lf 103916265447573) (lf 138550948364346) (lf 103916265447573) (lf 103916265447573)) (lf 5436448837) (lf 9298240007368015970476)) (node (node (lf 3422904355) (lf 3473779) (lf 3422904355) (lf 3422904355)) (lf 136902151184553) (lf 189121771929624) (lf 1007715))) (node (node (node (lf 237585) (lf 3178765) (lf 237585) (lf 237585)) (node (lf 8560081976655523119240) (lf 1106006) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 69823216705567) (lf 131407143297191)) (node (node (lf 47830433718291) (lf 3309875) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226791) (lf 98967321215016) (lf 12819226791) (lf 12819226791)) (lf 47834058006599) (lf 109412288167125515646877738)) (node (node (lf 10805813397) (lf 3391835) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579666835849238) (lf 128656283091016) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436465227) (lf 69826438324303)) (node (node (lf 88255274378863047984037892) (lf 3539325) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 94905178124558541550600218) (lf 16980353229) (lf 8255266907))) (node (node (node (lf 1679517) (lf 3178773) (lf 1679517) (lf 1679517)) (node (lf 129204361715875) (lf 17046757502) (lf 129204361715875) (lf 129204361715875)) (lf 105015911309471) (lf 57731273269289)) (node (node (lf 18143619768329) (lf 3391803) (lf 18143619768329) (lf 18143619768329)) (node (lf 97318524526761) (lf 105565196386356) (lf 97318524526761) (lf 97318524526761)) (lf 44535120453641) (lf 59930565189677)) (node (node (lf 6375858207) (lf 3424613) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023607) (lf 16107044954) (lf 66524816023607) (lf 66524816023607)) (lf 14966972619) (lf 131407411994831)) (node (node (lf 8412526040113757855876) (lf 10201636888) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 33539064504365) (lf 1827037) (lf 1720444884832075870)))) (node (node (node (node (lf 1335431) (lf 16980582593) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 15436128358) (lf 127005875298467) (lf 127005875298467)) (lf 103916399665309) (lf 59930162520101)) (node (node (lf 1695919) (lf 3227941) (lf 1695919) (lf 1695919)) (node (lf 12684992683) (lf 15302008932) (lf 12684992683) (lf 12684992683)) (lf 11806208974138999439392) (lf 136904835915945)) (node (node (lf 1269787) (lf 3195205) (lf 1269787) (lf 1269787)) (node (lf 33538930286643) (lf 136351656640566) (lf 33538930286643) (lf 33538930286643)) (lf 58829979639883) (lf 139104127639757)) (node (node (lf 106113677893785) (lf 3285391) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288719513) (lf 138554572243056) (lf 106115288719513) (lf 106115288719513)) (lf 1613973) (lf 13577312605488510795824))) (node (node (node (lf 1122439) (lf 3326211) (lf 1122439) (lf 1122439)) (node (lf 89464347826474012186542088) (lf 11275395112) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1564735) (lf 129757741613220)) (node (node (lf 1220629) (lf 3260715) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 102264782405656) (lf 7449468971) (lf 7449468971)) (lf 55530505150531) (lf 9150666052578913616040)) (node (node (lf 4093878299) (lf 3211601) (lf 4093878299) (lf 4093878299)) (node (lf 101167217803412) (lf 12885639232) (lf 101167217803412) (lf 101167217803412)) (lf 7315497029) (lf 62129856929895)) (node (node (lf 11476983971) (lf 3408249) (lf 11476983971) (lf 11476983971)) (lf 9150449853405433594024) (lf 12765696389844770185290) (lf 2039929))) (node (node (node (lf 630789) (lf 3293453) (lf 630789) (lf 630789)) (node (lf 1400875) (lf 15301927012) (lf 1400875) (lf 1400875)) (lf 96114251527134608856891422) (lf 127558852591782)) (node (node (lf 30238650327059) (lf 3473717) (lf 30238650327059) (lf 30238650327059)) (node (lf 1450033) (lf 109962437656616) (lf 1450033) (lf 1450033)) (lf 56630687883331) (lf 131407411765419)) (node (node (lf 14832607389) (lf 3277149) (lf 14832607389) (lf 14832607389)) (node (lf 104465954168998) (lf 139651399532616) (lf 104465954168998) (lf 104465954168998)) (lf 5302214727) (lf 110620845065368920025317422)) (node (node (lf 125905424130211) (lf 3441023) (lf 125905424130211) (lf 125905424130211)) (lf 103916399583387) (lf 1826911) (lf 68727731888189))) (node (node (node (lf 385041) (lf 3211543) (lf 385041) (lf 385041)) (node (lf 1053937981860438178) (lf 11275477032) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 140200551833775) (lf 66527500738633)) (node (node (lf 2214797333) (lf 3178813) (lf 2214797333) (lf 2214797333)) (node (lf 132503030833321) (lf 125356405981236) (lf 132503030833321) (lf 132503030833321)) (lf 99135754491495030974873608) (lf 62129722662989)) (node (node (lf 12819112095) (lf 3408231) (lf 12819112095) (lf 12819112095)) (node (lf 35737953542185) (lf 126459138850916) (lf 35737953542185) (lf 35737953542185)) (lf 16040845519) (lf 140203773452495)) (node (node (lf 30239724216359) (lf 12080685108) (lf 30239724216359) (lf 30239724216359)) (lf 68723570860061) (lf 1810593) (lf 14093884496544365527102)))) (node (node (node (node (lf 172037) (lf 2040049) (lf 172037) (lf 172037)) (node (lf 8486322021408760414342) (lf 16107217008) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115557138605) (lf 13134568226422340206628)) (node (node (lf 401425) (lf 3227943) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 15704662122) (lf 15906250925) (lf 15906250925)) (lf 12953559217) (lf 132506789388457)) (node (node (lf 50029859659795) (lf 3162439) (lf 50029859659795) (lf 50029859659795)) (node (lf 33538930286629) (lf 109963645616186) (lf 33538930286629) (lf 33538930286629)) (lf 129206509478091) (lf 132507057823917)) (node (node (lf 1335331) (lf 3408241) (lf 1335331) (lf 1335331)) (node (lf 136901614297241) (lf 139654889193596) (lf 136901614297241) (lf 136901614297241)) (lf 6376054807) (lf 132507192107217))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 12214919222) (lf 97318121824393) (lf 97318121824393)) (lf 69823350956091) (lf 61029808365607)) (node (node (lf 10182728842672787832836) (lf 3178801) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 91277957943850287122169894) (lf 10201284632) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 125907840344261) (lf 61030211084331)) (node (node (lf 6241394717) (lf 3424599) (lf 6241394717) (lf 6241394717)) (node (lf 34638441930775) (lf 131954281152576) (lf 34638441930775) (lf 34638441930775)) (lf 14832738507) (lf 69826572574823)) (node (node (lf 55528088969251) (lf 3539321) (lf 55528088969251) (lf 55528088969251)) (lf 1531963) (lf 1810525) (lf 16712007864))) (node (node (node (lf 9887797121271134814212) (lf 3244303) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 15704580202) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691405495) (lf 66527500755045)) (node (node (lf 84022336846697872777953286) (lf 3408183) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737416605737) (lf 126455112319016) (lf 35737416605737) (lf 35737416605737)) (lf 127007486189767) (lf 129758144315562)) (node (node (lf 2214846487) (lf 3342687) (lf 2214846487) (lf 2214846487)) (node (lf 104465886920854) (lf 15704342614) (lf 104465886920854) (lf 104465886920854)) (lf 7449731143) (lf 140203907735787)) (node (node (lf 99517413531813) (lf 57349) (lf 99517413531813) (lf 99517413531813)) (lf 855787295844155546) (lf 69825364451407) (lf 1711436586065559612))) (node (node (node (lf 385055) (lf 3244315) (lf 385055) (lf 385055)) (node (lf 3020251173) (lf 12215001142) (lf 3020251173) (lf 3020251173)) (lf 9371810785588751483038) (lf 66528037642281)) (node (node (lf 84122774184073) (lf 3162431) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855301943827497320592) (lf 136351522422836) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 114912455614601) (lf 68726792429645)) (node (node (lf 12819095703) (lf 3539303) (lf 12819095703) (lf 12819095703)) (node (lf 66524279119913) (lf 138553766936676) (lf 66524279119913) (lf 66524279119913)) (lf 62127843418185) (lf 9372026984762097385646)) (node (node (lf 56628540137507) (lf 12483338298) (lf 56628540137507) (lf 56628540137507)) (lf 68723839311917) (lf 7181475939) (lf 140203706269886)))) (node (node (node (node (lf 1220741) (lf 1144052860462170304) (lf 1220741) (lf 1220741)) (node (lf 26940786663461) (lf 16912523388) (lf 26940786663461) (lf 26940786663461)) (lf 139101174472861) (lf 130307766132933)) (node (node (lf 1450129) (lf 3408169) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 16644186232) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5033730115) (lf 136905372803273)) (node (node (lf 10404368998033204142098) (lf 3424585) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363446580124630417428) (lf 126456320278586) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436448843) (lf 139104127590573)) (node (node (lf 6644080675) (lf 3539313) (lf 6644080675) (lf 6644080675)) (lf 101716973658265) (lf 8120885321) (lf 16175177961))) (node (node (node (lf 110512261243017) (lf 3178761) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521225897) (lf 12886007872) (lf 128105521225897) (lf 128105521225897)) (lf 69823350956079) (lf 13208364209916567142438)) (node (node (lf 12147990677) (lf 3326257) (lf 12147990677) (lf 12147990677)) (node (lf 16040468655) (lf 131951596797976) (lf 16040468655) (lf 16040468655)) (lf 1630279) (lf 109412288176133265261609034)) (node (node (lf 10805813403) (lf 3211609) (lf 10805813403) (lf 10805813403)) (node (lf 93694038668630720082395158) (lf 13422477384) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15906480325) (lf 69826572574767)) (node (node (lf 55528357437477) (lf 3391869) (lf 55528357437477) (lf 55528357437477)) (lf 32439015923739) (lf 1567320846287601692) (lf 8389615675))) (node (node (node (lf 1286277) (lf 3391763) (lf 1286277) (lf 1286277)) (node (lf 102815948431523) (lf 16644104312) (lf 102815948431523) (lf 102815948431523)) (lf 106115691372719) (lf 62129454243913)) (node (node (lf 100066162565254) (lf 3522871) (lf 100066162565254) (lf 100066162565254)) (node (lf 91880723694654925561987088) (lf 138549740404776) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 44535120453701) (lf 68727060930667)) (node (node (lf 4228112411) (lf 3260771) (lf 4228112411) (lf 4228112411)) (node (lf 31339772813337) (lf 17046683734) (lf 31339772813337) (lf 31339772813337)) (lf 14027448519) (lf 132507192058063)) (node (node (lf 6641602578041397330052) (lf 1187845) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738222026805) (lf 12913148743045081579550) (lf 16980353213))) (node (node (node (lf 1302673) (lf 3522847) (lf 1302673) (lf 1302673)) (node (lf 4094042157) (lf 12886089792) (lf 4094042157) (lf 4094042157)) (lf 35738356228145) (lf 132506789404901)) (node (node (lf 88520954912905) (lf 3375425) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187603) (lf 105565330604086) (lf 3557187603) (lf 3557187603)) (lf 1044945627757707400) (lf 110016824868412175078228012)) (node (node (lf 1318945) (lf 3441003) (lf 1318945) (lf 1318945)) (node (lf 66524816023577) (lf 136354877866086) (lf 66524816023577) (lf 66524816023577)) (lf 132505178595529) (lf 62129856946225)) (node (node (lf 88859811120685952352403462) (lf 13422862408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 95507501207548606221221916) (lf 6913024067) (lf 17114833089))))))
set_option maxRecDepth 524288 in
private def p2477760 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27f405e81070bde06442c984b5065e0cb414c806a997310f43f44cb383d2192a653c33901d627941cd89f9073e27a41c489f1182a28544ec80131402167c2cb89fd100e288464989c9107a26b43d98671141212e431681d50021305600c80150cee0b743d98c11982e08ca19ccc1506710cf64f8863d03d20d4a19cc33d14320ce44b48c990ca60dbc4f4869b0d1e1a845048a0d142a30644b3883513862ef46084c3f92ca1f4a4b4c3590f6d259661189bc867327b419e8a19140232641ac87b70ca603ac4f280c313be276400c801500260ce44f88c51181210bc0f48817142a30fc4f482dd045a227c419896512d2011462ac0bd021130fe0f48c3e8673194c19c836313d21a6c3478c67141228344fe85f50996306465a863c92d3194c34c868d19610cf650c896913da030c19e881b101a205c40189f9143a28545108c55085e10f41a889f0987b270444f433d92d227b407589e50032005c1cb83a907561ed44f889f913d20be418f88c9119620f441989c9113e240419e8a21087a30f43f481e903e61cb43258a0c867b006400a8801142a0b74114833d0ff2329c2434c93887a1faa630c019002a07cc333822e97cf26cc49b4933939624ca4b4cc9919262804061896917ce27c24b4ca010b2e006400a843d0fd6272441e889d12c632e43298cb3142a25a44f48c61045d32e607589e5196f0e8c3db4c3b85ba08ca4b4c6530d361a3c4b48a09141a0cf42fa87371876306265acc0512c532ce32986870d2632c66588a0c92d3194c34d868f1412283460c873712d21fa441b89d0996330645044caf80fa1134656c859131e23ea478c9bb11e132ae26586389953161c4524ca787ea2872652c1db0d2e1c043144c798a9631e2651c83b136d255e202832a90bb255c418c07d10622172643c3eb07892f9e4018a21102e28544068a1d0036006400a8c5118120e2c3db842f03d2194c61f89e9045e2f9c44f8a0d10661a044b28c8699431d2c3f34c9f85f20c7a648c38b0f6d03ae0748a01192203aa64ec4110fc1326e38a806a914f20ec4534c99903627e2450c9b31141325e6118962992b323c3eb4c9390062882648c5a3182b305450c4c198036006460c471b8972189a38cc7190e35323e5d988cc991b1cdc645c5f50c7132262fa863c990f2824376861c990b17d439b86550c75320e22b8350990308243254c6988d20f52075c0cd13e2030c00c80170b4616842cb80eb143227f440d880d102e31a44fc8a1d142a10bc62889ed07ea0d441918395119627a441982dd1202123a63fcc75113d31a640d880d102e200c4fc8a1d142a28843f589c9107a23fc244848d07ea0b7463489ec98fb0b1c0484c7b98ee240263cc54d0fcd31de4e088ca98eb27044b2471b8e3601aa613cbaf0e6e309a639c4b90c5919063a0864091ab23544e588fe98e32ebc637c835136131b645b8873937221ca635c9b11366240a634c9e918cf1a946154c6582f611e2631c7eb0ab21fa243ac9bb10e931863298019002a07cc1198a0d05ba1a1c50a4c5f8dda19546014c5d984a1faa62dc73d0fcd316620883d498ab006400b83f5064623244658c551199315e4518487106e241261fc65310062884104869b0d4a283450489fd187e132c2fa89d117be18f262ac83d106620d44e4890113861fa4243877f0fa9314e4da8bdf0c7531461c58350989f0f943eb4c4d906e228a625c71f00d531262e787e6988f1f5c622c9af188727044df4c41984623225f3c019002a0e2c3db8653187e08bc5f389c8987f205c3f48737142930f600c801705f20c7c1a08bc711912f0622e8bc09877259431d8c39906625ba61bc38506a130d64038a20982f305c4514c338fd62882618c72d0c9530be41d88d2985b26bc4e088cb063d30ae1d087b698532f6c4674c278fd230964d68c2393962722610c6ed1411307e60289ac983b26c44d989989837132431c4c198bea186260bc99d13693056401880d182728843dc8a1c9823203450e48979356225a607c3c311cb20f44724c0d85f6302e00c8017063d248634a88a58972140a41cc8a51072248248dc9ab12352f8e5f188ca98130e2c1a948af90f2263c4574c0785f60fac18d4c05939625b2601c5f50c2d300620b806a97ff0be44e489cf107a20d446488ff11b20c7424480e306852ff6151825697f7248c4dc890c97f318b4314853f0e2e01aa5f5c56d17d52fde3b8856d01212fd613586d897e717dc36e86c097e317dc37286be97df17dc3728bbb0d7e2fb64de897b939625ea5f5c2cb01212fa6115896d17cf272c44e4be592ca2f8e4e089ae97c30d0431d88db17bf26744b94bdd836618ba5edc83712d12f66066834297af07cc1a04bd5882a2f0a5e9c6d30db20a7429c806a90ab2154424c057104f209c4244bd18e5e18ea5e7c82100152f360058057104226e44234bcb86822f264d68bc7939623525e2c6690c2d2f0e388870f00d52f0620283d4977f110c3f44bbd8dda2eee1fa87d49773002c03e8825137621525dbc85500f92ed63e98bb3906a270a5d8c39302152ebe32e87b2975b08243274bab8cd21eca5d4c1cd065d2e9e578865d15e92e961b98afe97472bfc5d0c37d15912e7e580859f16052e765cd8aff06e62b8a5cdc36106ce2b9a5cccb9916ea2dfc32a8b8c97332e645b7865d16e52e6632b866916f9) (q (ReplayFast.packedGroup 6 0x1662e18aa30b6e01645538803100e20244198a9f153629fc53d8d0d189e270c4d989b10f6620f61b98a2680b32a2c2e185b714de0f7454385d30fc62a8c3de805b00b21f5c4de89cb128a27242d887eb0fce043c21788a51506167c54f881b085a20f46a58d0118a1229645286830d2a2a4c39b8a9a94df2a1c2e18aa3151616dc69e8a7f103a206c54d8a9f1a1a353c3d9859f1a8a2a0c53988a506ee29ba6a7c7bd135e1aec4e086db137e1f4a686c6530cea343269eca871516174c3f185c315461ef42db847b1a9e273c4e689b3138226c44df89470b62043c6ae8cc914e6357c54f881f1a7a22942cf8a829abf0e2c2c6832c9abb11ec41e4d4f95162a8c3de807f00b21fac21784371a9e29ea68ecc250f651aee2e989af136226b44e089b31396251c4e787c30d7616c43f5810f085e0ef468e4d5b93a21e444cdc99d1335289e5138a729ab3076c342862c9aaf10dc3f44d558dba17dc30b4d4d8f560d0242bc85700f9350633f862694df1a7453748339a9a11a453b845d14fe1fcc2db808300ba2a8c54587bd1006201c54f8a9b06ce35044d78833137e35443e98a970db6354e28c86d09a8335045434d518f761b7c3e94bed97da1b026a6cd4d00fe01646a7c12307a935363ef805b00b23534404842c9a9b1f7c1ee840514fe200c4038aa3153e2a6c2db8a8b0f7a1f5c4df8833135e2a1c5138d409a97027404d83a31a5d35260d98616987b30f44df4d478db618a26a2c09d0136168c53580bd073604326a1c7bf07d61f5a6a0cbab0f66167c54786531a1b22945414a2786fe343453580bd144d313e3df8c4e914b028404d88a49a7b194c3d9859f06fa34f269fc7a9068134f654186a314dd2ed65d586ed176934ee688863e99bf17d466f4d39980a26f269bc9c7185e0c6a69ac7891a672724698c9cb132920f653b8aa70f72020403f8a7f08f2324c4e4883d137a1f5c1ee83e51a3934be05e810c9a5b25943eb4d2b92ca1f9a682c0a10136194c3378d049a532ed43d94c7198e2270a693c72f0bfa18e2692c2f90635348e1d780bd076534860e08c029a3f12ac27e4d1d87aa29ea68dc21f0f1533ee3e08cfa9a3307cc31d4c3983e61eb431d8c391345345e21e8c931a2b0d04689c9cf11b326cc46c4d11939e26864d989708d771f0c4a289a1139216bc3d687e70a0a1aec687c72d0da22a5a686c09d01360d641bf810b14d5342e0e083229a1307cc683c2dd046134162818a82944f027404d807f144e037406f83890219340e49989ac9a0301fc51380dc99ff0b743c54cfd8e5a1e9267dc7310fcd33e664b861699ef0e541a94cf597ca185a679c20f0ca133c6107864e99df2754483c489107720ec4834ced8e8218e2675c30106852ece5d9896699d30e2c1954ce78e8218ea672c4b10c29338e0668431068533863dd86e50fa9337e0f9863c99bb17dc36e86690c29336e0058895104b26ec412485590aa01f266cc2f90685335e36486c10a4a144a66ac7c10e8232e2669c0b5063933461ef8488999f0dcc17d83df063533360d98ccb8db6300a5e7c6910c91211e4238056976b2ed44d8482390462f3a664c3f50fad248e03e874f10b625544c844299372248a213c42900ca109a1a5c1ab06960cba663c7b90fae26f441e89c9177d3316104824a8a7714f429d862699871d84106864a99830e341a74c35986a3304567866d1685330633c866b15a930d661a8b72994f194c010802313fe19cc651c62d141530d65a4867315b530ce3ec8c15937a304e41e89a10f59277e1d281930215234e26b8648919702ec2e2859291471a243254837817a041a41ac8d319461eca2f6c7c30fd50cf62f6859285cf0b9c1ac833901d627940618a010b3e27f419e803f13d20dac1bb837d13e227b44fc8c37017a1244196433d86b20ce407589e50186042c0848193017a27e41b989ec85cf0b9c19c8c1513da006400b87a9063e232c41989af0f660cf44f486771826285219ec2e7067230544f68019002e1ea418f88cb106626bc3d9865313b2004c500859f13fa304c50a8669141212e431681cf00210b9e60a89ed067203ac4f280c313be27640098a010b3e16642cb89fd106e00fc41a810b0212051c0c685f1067a283434885030a0212d426b801100d6024410182e704950cf619c80c30032005c45187b3135a26bc41e883312da232c18f87ab05f20cf2451c6530cae140c25c8a08906f0ce4500859f13fa165c60a89ed002627a441b86530cca19c433b8a0d1412285425c862d0c4e1e5438b864b0356077a41bc3390186006400b80150f6626b44d789b5107a20cc41b89c91196228c18f8c0d045e0be44fa81e913e20d5c2178469186520d619c80eb13ca006400b83a5072627e44f882f9063e232446588cd107a20cc41a89c9135e270c64987b31442194c40387fd142a287433483f514121f5425c86db0c4d305661a833901d627940618a010b3e27f405e8c13142a329c0848107007e064c60a4ca7867203ac4f2839b073e30564fc8c1513d1304e4088807182530d66538a010ca60ce43d989ad107a272407589e5017a030c2cf859713fa30d4084810709f217bc2c94c35867203ac4f2838907360e7c4f889f913d230546498c35142932fe25c8592997b07a41a04cbb94221b945044ca7994e0ce407589e50186277c0098a010b3e) (ReplayFast.packedGroup 6 0x20ba415c98f105521964d58864905326ac414494193562502447c9ab111d21c64d5887090d726ac43548439356210a303c9bb0c0d24ee4dd8984925726ec4a6492593762492455c9bb115522364dd888c90d326ec43448b3937222ca43dc9b910f523de4dc88f6915326e445448939372224a460c9b3118112a64d984a890b726cc42d490b9382268a056c9c1015924264e0894691cf270447348ed93962512144c909051105a64848168918f2424476486192b2218242cc95910b123164ac89489187256449d455b933a156a15bc99d056d1eb64d487ac918326943d648b5934e1eb2303c95d0c0d22ce4ad860690ff2584303487d92be181a2adc92b0ab512a648584a886172314185487b91820c2a432c8c30615218e463830a856f22d415b428991660a220b4c87f02d1218643e816890bf21ec0b440ad90be02b242dc8610159216643280ac90a3218c056407d90b601f2426c85900f9015e42880569097212c02b482f909a015a005c82f001520b6416800a905720ac00548299052002a6bcc65d0ca6199456d81db0cc631cc5a44c338f7630ca687c6551a1d2ffe1af8bfe995b1cdc6564cb58bea32d25f7c7bb17dd208600c88209ae717d46b946418bfa19026b8c0351af111d634184749a430e3c6b84bf78cb634825dfc03517ed036601480d885c7025c17142e1812e0b82172c09705c9061e04a8186816f005c05b45798f8a2efa16fc09705bd072600c81c8838b00640e241c78032071a06bc02901ad07f601581fc83f700ac0fd41ff805607fa269c02d09a5135601684d48967006c259403d813215e200ac015007900ee00a803a9bdf1ee45dd4deb8f721fa25f8c7bb17e136de1468db6813f027c6f54da18732368226dc03509b5136601a84d8808b00bc022458981421622060c01f01810bd604f82f485e7027c1794195813a0652020c02f0081010e017804297fb09d45fe4beb806a2faa06ec03101b908660198218842700cc10940df8062037a17bc09f05ed079e01081e6842f00cc10b421b8066086a10ac033042912f601184bc83cb00840f241e1804207820f1c02103c5077e01081de904317d42ff86010016071c41089b9111537b63d58303038a185a6f5c28b05ed37a6034842c9bcf34cc3f44de589be1e226f1c03f0a01378634d87b6930326744c04ddf8b9e17ca6eec03f0219376e18d88cd936623324bec9c112f9376638586d10a6a189a6ebc9bf135d37560ba83d49ba71c14383806a90a7214c03e4dd18a2e1b426e7c3fd0fad373615a82b30681372e05a83fd0639372609d831c9b8f1594368484f80ae25544274dc598de1eca6e1c7bb1b831b7c3ea4d999b321e226dfccfb12ca35426dec7b90fa92096412800a92272554489482785be015c41388b8922326ac4884dbb854e0a941a04db984d20f4a487c9bb121d36de0d681e49b6b15343c94db3835e0f4a6d8cd330f1536be01f810a9b5b00fc28149bf938226fc3ea4dab83ee180431d4da98b0617ca656c7390e7601f465684509b4f1d043f34da584d60f4a6d1c4ab0c3136860ed89569b3f063c0864d9d807e277a698c6ed0fa925b6698896c9b371e2c6ccc7d51b2f310c4cb4d95896e189a6c9c3db07a6050c5e94c9b8db61e4a391c7090da51c5e38b8c9a8e431c8403487229b231eec5f949179372245a6c7c6170c3a17e42594d8d84120d3a4b8c9b312e218ea6c5c66d19fd362618084430789361e5df87e91b0b10dc57f4d83841e0d5a6c0c06700ca1c9223ac4d70c9d11ce23a808b08e535fe2258d7d8bba1faa69fc7a90f5634043f449738c7e25c44b989b3133a273c46d8d3f0fd135ee1e983d908ce048a6bcc46717d517265f1831a8b8f171c2e4806a9aef1254248834e9aeb05ec23b4d738cae1ecc60f863c9ae311846b7c0db06a135b659083e5166935ae1b18d69860210c41a049a393461eb25f0c5fd17c1359e0e7862898fb00cc63e4d6585f60be457e4c29838230a46904d638bea17dc5bd48539372214a614cc29063532d631c8cb50c29262e4dc898a9ac30bec18d4d5f88d20d5a6aec2f917b1353e3dd86e50fa5352e3dc87d29a8b0b743c94d3d8caa185269cc3290c59259e4d989669a0334044e84d1d85f233241ad8d049a1f1ee43768c8d1a721f4a48fc9b3123d34362fe87411a3134164e188d90685237e48488de9a032f7c31c4a938f821fa253dc7a90fd101662e180589393070418f4937984a1f9a35dcd1d0fd5016e68887e680b3016454585b70d76016c54f46bb950e016454780a1013a1aec4e48a9b154616dc54587bd0dda1f4c4e189b3126e0d6404d859f0b462a0c535810b021a030c2c880bd09fa29cc25f83730b3a29fc2e98809154d272640e881714fe20f454f46bb80b22a2c2db805b0d762a7a02dc05b150d1aee35d8653014202745458aa30f7a0164547809b0b6e34143378bb50cae16445418a9b1526140440384bf154e2a1c2e989c90fa6270c4d989370b3a168c061810514d52726050809f0db61b943d28755152d1aee5458aa30f7a016454785b7150e016c54f87b3176a26bc54d89c1100e26fc55387d30fae1b6c1ee86ba80b72a8c3de8a8f00b6017440b880315361cac55386ed0ba61f4c4de89cb128a27242d787e719f614146874a6f8406192a513cc4f136331143d948a5885e0d3a419c6810c95))) (q (q (ReplayFast.packedGroup 6 0x240277dc66503e61ecc5e48e309b930bec6e44ef98e121f826e4c3e91b913bde29888489deb2edc779c8ab04b13bc6384862e99a70bec1f48cd29ddf0fb43ea827b0785395639f8e549ddb111c2228bb69dd71be44dc4e638602398a774c3c3078e0c2408f4e39938626f447685b10b5e046c1de85531c722302539ca73001e2572284c5090b5d3b9e4d789ad11ce308c1e285ad0fd53b964738eda9dc7194c3144ee182ba02a408f4edf8bea196c30c4edd82be3b1276dc0a50792242c1568eca9db321d408f4c0f85f60fac6a187d50a62303c76b813102760f1418e88cd11d13b5e2de882f129d21f629882fb07d616f44a58951129e21cc02b8e6f04f61bac4648c2f079226dc08f87b3000a001c332887d18253b56007894c9da7003c4c74c0f85f6303a726ce4d016d3b465d987d48d7b213435e886d000a02da767c74116fd3b360de83209d971ae412c46bd909a2edc4368e99016e029446086bd07913b266b08e6f1d8f06d45e64ec585f639bc18e882f014a21e408f4c0f9cde09ec60788c89d871af412c4ec197be22d275fc25907913af62fb8af29d772bd439b8af09d732bcc3988af49d6f17ec2fc88249d6b17ec0ff4e6783e6399c3f44eb3835e09b2758cb3d08622c4a757cc1312c6185a756cbdb0c2d3aae049809704653aa615482b304551286250890a90e331bc47440d98686373443880d89d4f1cdc59948af823e22bc12c4ea596623a143498737166d3a8e50587090e26284c3988a169d432dcc3988b709d3f2cd43988b369d3b17dc5ab4e9b8c06230274cc875115609641e48e97814a047a74ac7011d213a4e386862e9d2319fc3144e8f838219c441a8d609d1b070430e4e8b8e6215e2744c3771cdf0bec7374e878e6e15e2742cb310d022cca741c43706fa1aea740c6fd00ae262273fca9114a2215273ec67b168539ee301890a9cf307c40f68bb8926f24dc3d94e77999e08942434e758c5a189c14d81de9ce72b747328b8c9ce30b742434e6f87ce39b60de831a9cd708cc118819903fd39a641d89d49ccf344c7184e6585ba0dbc2434e6388860d0a730c5fd0e82397e4858e5d939a1f9a72dc56d09b1396634086489caf0b4c42a4e5585a61e42729c447088a2152728c0b7105621b2727c11b17993936435884a9c9702a42da4a8b9516003c4a349cb85ba272a724c5f50bee2d8c3b28b649c8f0bec4854e3b9c760472722c7c50f962db2438c87110ad390e6fa8e419216273271fc02d0a9e1354005891c9c7b2d5c3b28b549c7317e471c4e3b90ea2eda71cc5fb177138de71b837d06e62b1a71bcacd06ee2b9a71ace3506d60ddc5714e35958e0d845644a2587be2892719c7c50f862c6a718c301068138be2b0856b0a0138b621883e5090d38ae566866d166d38a61358d929c4f2d5c5ac8b550f761cbc3604e25817e10641964e239c462b241c08aac9c470db41b58aa89c432c2c3728b069c3f05d40914e1d870200e41194e1b96f219c45704e198e2e01ac70bc4bb0c5d385616282c90361384e10686509c2309ac6e986d29c1f374c3684e0d811e159c36c89dd04d9382e34486489c131efc3dd8b209c0f15ac26d4df98f7a1eec5b24ce78bfa339a6c2cd851bf1381621b844315fd36163f58df51b0937f66fe8e0397161b945bc4e019bea2c3467d8b0a9bff1cbc35f4dfd971637dc5bc4dfb9ac61b9430a4df9962a324c57e4df78bee1852531ca63170a1b945b94df588861faa66fcb7915c22e0c66f8b129be7008400f832e9be31e643cf86d09bdb1efc3dc8b289b6f05e406e4d53896a13f2646c66d0cee2dd2614c09b0089299e5338ac906ca2aa2533c37b06c62ab2531c6df0dda2dc252fcadd164a2bdc5278b7494b72adc0668b0494af1ef43df8b1a94a71efc6a187d30dda2bba527c3eb0f7e1bb451b8c8f0fa9292e01a80330ca1291e2fa890a94871b444ee872a947f18bc4ecc1ad13b128ee33b87b2946f07046034a338caa2b5a517c32f065a0a640f04a2b8d1a1eda512c2fb06de070418d4a1f88620d8c2434a078d321eda4eec6d105221b624ecc28d03bd272e180843106c607cc1a089c191aa121a4ddc4bb1aa526e60df8c0293670be46f649ab8cb630a24d4c6551919004650b8010934f280c4d349a593f626924d1c9f31345267650f899c931f286c4c74985944626124b0ca1312c1257e4ff895e92bb27bc4ae495b93ce256a4acca0f12b125565058954929b27ac4a6494993ee25224a3ca07128d02464f18090928b27844a2402f803a00ba012c9db004923f600988fc857300846db409f8572027a022c01d0089010600e80408087007402140158126005201dc0930075005601380148077009c01d409193ba0242007c00f0121004652d8010934f291c00849a5947e00424d1ca37002126765318010931f297c008498594ce00424b0ca570021257e521801092bb28cc008495b945600424acca53002125565278010929b28bc0084949947600424a3ca4b002125165128010810f021c0084085810a004201ac035002100ce0198010805f00bc0084025804a004247ec9d9002102260448010806300c4008405791fa015a005c8fd001522fe47e88be913723f444d407d92aa01f2416c9551059250e4aa8942924f2554493488992aa2222422c955108921f64c7887c909b263c426482f931e) (ReplayFast.packedGroup 6 0x16e42c98847105e12e4454886d16963b9426080b6937711142218c07036a39bc17d83eb063a293c3e287e719f61cdc39e89bb1e2e3e2c44a81ff1f1e3bb4016802914ba16746818a3a9f1f024c04b8a9d1f1b19dc51d8c1704613e2e43488ab04b23c8c1e488e911d623044628607094e16d2791c11b022a02da78bcc07036a39bc17d83eb063a2da47c58a3b1b923c5a4ddc7c50fce1cf467d8445088e301c0da8e6f05f60fac18e8c0b1b9602c47c589bb138626f463788ed1476297454e88571ca620a4284c5b90a1126ee17d8dcb0e7a1cdc3968445088e0fac18e80af1cde302c52787c51a861f542db85b90db61dec3bf877d0b2639fc0118a4b137629345468e52937712ac7378445088e0bec6058e7f01c2110c2178f3913763c8c7298895005a009c5208e6b107320e427749bb952a29d44dd8d83011a03727c5c445088e1f145b48a49151228ec77689af11ce3a62779cb8d16b20ddc1f58e8f16e63bcc1bb87c5119230bc61189b70fce1ecc396867b0cca2d247b18b7c9de70ddc1f58e8f16e60bec603831d036602bc2cf8b490972164c2db8d430c5a270c3298dc491132224779880d15bd3c5616a84869de722243e282fb1e2a206c4068a6115422e3c59d843707be0dbc7794f61886e3d827c4c66d1aa9217642e85de9e2b222478a880d171e3db459d4f878aca13627b6c36f1ed93c5640d88889aab07046aa4e738fce33ec39b8b7a91131f1417d8e7315be29b45168add15b63e1c5668e37086e0f7c44487eb1ef61fa4631872d0e621cdc56c8ad71f122b543848f150da62b3c127867510e30f0c43887b29f130f7c17d8bab135e31dc4738ccf07860f140dd81c302c23bd2444c3df05f6273c4e689d5119a31bc473883b199e0c745d583c3078a12240cd8277025a055407781c7030e22244484f879ce6205456f4f85925a00f27c1cc9719f53bce7798f609f032f6c45a4f7f804e00ac52681c1045d3df604c80970f213dee3e284451ef31cfc3f44c4b8e3a312a7bbceab03822a327bac9670c2d3dce3848021004618ba7b8c01f0046170c2c94e779ece1f1459b84371d061fac4e789d5119a39da41fc83f00293da62fe890a9ecb00f402b89309ec712e4341862d1cea06ac3254eb58b8612e438d85930e3a1c7c05d806a9ce71f1417d8e731d6a3d9c7b48f711eca297454e8b39086e3d8a7b2ca3b136e20ec7b28f611edd3dc67b387c505f62e3452c8a1515322cdc5a4843707be19ec3d989af135a31dc4738c231cde333c18e83c50786318c3f481b502c20294157807d176e20944588e7b04b13da67b38f691eda2ce47b7cb2b0b3e2cb27b6c7c5086e3d8473487ea9ed716945954f698f8a2e3459b8b490cf63a0a75ac8151d693d7e5ae8f578b3e2d3275acb5d169a167c5c94e739d6a3d5c40f8f5b1eca3d9c7af8c2f18ee26dc4808e729ecf0ddc1b78b389ebf3d6c7b287c51ebe3da439687310e6e3d9c4db883b1ec22cb27afcf5b1eca1f147af8f698fd2273c4ea8c6f107639ce51d8e729ebf174c7ad872d0e621cdc7af4f6794762ce45c38b7f144a3c545ba4f65886e2cb421b85d3165d3d8e73983df1de7240c48088ff119a239c6118e6f1ac20f1477983c29ec30f7c7384f5f9ebe2cbc5128b609ebf2d9478a8b629ebb168c5964f5b96b2174c5b34f598b462d6273bc83b1ced3d5e40a8f5596ba174c5b54f538f220f74167849a9d6b1f1475a87eb139e27544668c6f10763d4c40a8e7306ee1ecc1bb86771ced39ce59c83df1ce539de5c68e77166d3ad621b8eb5139e31bc7a98815167238dc51d8b369ea72e4c5c78f4f86ee28ea75ac437088a110c22384dd0f8a0bec3f3872d1ea62cec59c8e37166e27e453e8a3d0cee33ec39b873d0f662cd45998eed10ae26bc4da8f151086225c63a8c77189a2cc474481c11d1e0fa47298f4f0dde005430b8eb5045d3d4e3e287e70e5a11142218447085e137440a8a6115422e4c5c78b1106ee19dc39b873d0f662e0442b89b51086225c6268f51158600540c9838f1cd60b3c24d83dd1d1e2ddc341864b041e26727a8c5a316b93d3e0e086ef063e185c0588eb69e9b1a1c3db4f458e7e0b4c7a24f4b87da3d2637a87d49a3732143768d1b18053d1e15482b304613d166ad87e89e870c241e24f4183e638c279fc60103da18ea78ac7090d063c543694f3d8a6a12f279dc90f109206fc6c74f398d061c6a79bc69918e53cd615382309e0b3c140c34ecb83523b2a787c8cd06393b7642788b107d60bec76e44c1888a111c1f582fb06ea3c8c6e58c07063a3bb476b884b036a02c42ba882909823c3a779cc630fd206d40b082af176e1cc47794f339886235a798cc8f1a853c96647831c9dbb301c76e8f249a031d2c2648d0119413cbe16c86f50f153cb600b801906413cae32987b69e53266c3c74f2797ce1672792c3c9036a096226ac4a509a93c8e1ba8cd31cde2122790c4371ccb0f7c7324ecd886e1faa1f3c2fb07ce3b3278fc3dd06393c7625c86951e371c043134f1990d602da78bcc451a853c564ec86289e2722a412c4f118cfe1c4c3144f0f9092211c5db88230e7a14342ad4f0d970e17dc5ba49c9815e272273bc3df1ced1b862bb86e10f113c2e2d885230b693c2626a859c9e0f14542da4f05909a221a781c20b069d3c063248b6e9dff05040604efd91ce)) (q (ReplayFast.packedGroup 6 0xbec62188e71a861f547a58e77078a1bcc0988ed69283206c75287b6836b293c4a081b4949f0bec6058c77193224047b04941949e0fac3e28a8d12822a44340881b14fa3d844818901119a310c60387d5128706cc6a349418cc21cdc6f38f7c836b0fac3e282fb1282250c4e189bd138e23344728c231076301c73783c3078a3dec3f48f61036a0584398825911623b9c03e49438f8a303c2e98a451ced25063e285d718c6259460746bd81e210dc26085d30a13206c59644c190362cba252c0f11d7e250454c8a1514b20fac3e282fb094a270c4de88cd11ca308c603831d1cde0f0c1e287e918c606d40528161055e215c03e882911623a6c12c44a5953228543e284c1181d03c61f587c505f63b6c7b680f10fd6273c4e689d1119a310c473899b1e5a350c3ea8f4b07860f1436d86f30dda1b7c1f385091eda3b9c09883e7108e26843e282fb094a3b5c33087371e7e250a284c8cd05f60fac18e8c07036a06cc0988f2d114220bc427884910da22c4497825900ee01ec39f82d305563b1479185090ca61e441188039007914263148508844f1bb43c940f19db6089c3e289bd18461f9c39e873719f627144cd80f106ea111422184471eda0fac252866d0dda3b9c35e8099012e1e4a35ec9c312ce19b40e086170bf23a3446682fb06423cb44de88ed11ca27144cd8bb70d7a21a44928e391e4614b478346bd92ce19b40e086170bf217ec74688cd05f60c8479688a1176e215c4878eb7112e02cc0ff86bd00aa0b64259879309d608b2113c0f106b211147b683eb0f8a0bec6a187d51e961bcc37686df1dce32641f382270b763c5c42788470e7a22c43f38f2b094a273c4e689a111ce3cfc12c83c91287046c41187858bfe2302113c7c507d61f5437686df0de63d2c6a180f1088a111c113450990362cc2113cf6d07ce326477383590f8a0bec76b813b02623cac25287370fce273c4e688cd1342239c1908f3f0792089c77a44a586b21292113c223036a089c1ba87af0f8a0bec39e87e7139a2744473899b07921e4412c85751162250c2d444a58f6e206c74240f1888a111c7b683eb0f8a0bec7738c9907ce03c44e189bd119a23944768c23180e0c7473787e719f606d439e8bb7115609641e4812d014a212474c850910490f9e40d8a7c81e31f141f587d50dbe1bcc6a18f4b1eda110c64c8ee7088a0bec1f38e53105e212c427873d10da225c45887e7139e27344e888a1119a239c603831d1dba06d47728829016e143446084a50bfe156c0ff87850f0e03c41184ee7903628f21f3c4450886111c3e282fb1b9204c446788c9189a239461183c90fce1cdc39e877f0ef63b9c12c88b1115a0f9c03e4ee7836a06841154edb87d61f1417d8a1515323afc3f589cf139a310c4738d430faa3bbc1e183c51db625061b789409db704c4298884f130e233417d8a370df61ae44854ebf886e250640d8b36808b22244a080449cef17642eb83eb0f8a0bec6a18f4b0b5a16e42dd83c51092231c5db89d51ef5297e376878892833d6c4a08b690ba62d6a4ddc82f1ca6253c2eb85bc92830fac3e282fb06ee19dc51d89af136a26b46218c7711ce266c6118d430faa3d2c796831b1ef6372437986df036a25041e28ee702c22a2476249419b920bec1f58f2d0f8a1f947be88471dba22a42d68ebe8c0f26bc6218d430f8a0fac3ea853118ee0ddc6e488e71d1e111c72985d710f913062e98b58808b222402287c51ece181c7b689bb167229f451d89ad18461fac26087e68c0f39dc5c6404591120fac3e282fb1de6011430387eb139e273445088cd18de310c4738d430faa3d2c1e183c50db61bcc36f894102620bec1f58f2d0f8a0edc603831d147606cc0da8a9d14be2124423882f125e22a4436862904b2194c03b807b05a63d141558ec5007a08c401c8f228c0f181c4a0c37716b5181e30389cf18de28ec5ad460793761f143f38a8516b6130639e87371cde0bec605844508860fac3e28677147626bc4da8c43189a350c3ea8dc90de61dfc4258e5307cf225c0138e6a808b222477983eb0f8a0bec260837706ea0d7450c8a5d153a2b040c980450fd6273c4e68c4311ce350c3ea8f4b07860f1437981311092211c4378ed717ce046408d88c101ae06a42ce84a5104501162608377153a297450c87c5008a23246178c23138e1f9c6a18f4b0e7a3c5c5b4404589820ddc1ba8ac1153a297454f8a1906b20fac3e282fb16d201144e689d11886239c4cd8d430faa3d2c2dc85bb0db61bb478b8847105e2dd439e88a910da0f9c19080b7000a3b6a1f3c1b3044e088c3178791097215d45a54045888a111c3e287e719f61cdc39e885712820f9c057810d008a13742d443e79dda0fac3e282fb07ce0c840da81c11e2e350c4e189bd118223b430384a70b5d3c5e2dc85bb1ca513064dd84c09d9326f447685ae9a07231c4e349bb87d61f144648c2f1846271c4db87eb0fce350c3ea8f4b14761cf43798a1914ba2a7472985bb16d113061f587c505f60edc605831d015e13043f589cf139a31bc62188e71476350c3ea83c3078a297454e8a5f16d216dc6e485b90db61b7c127811b0b262e1c76488c1097617fc36b86d316fe1d9c28c44c185f60fac18e80af180e06d47378c0b0f8a0edc4dd89cf139a27446378c431476350c3ea8a5d153a297c5b485b71b92) (ReplayFast.packedGroup 6 0x3f8e13486d29fc305fc061801f003a03a408289e69fbf10f41a04d578f8a355a7eec7b919913f6e2c385029fb319c40e08cf599ea1eca048c5e301213f5e380862e9fab17e42fd88229fa7018400e80210492093415d82f69fa307cc1154fcf8ca6003440d8803102e27ec51180110f7224643768bbb141e270c3478f9912993f363dc87371b353f2e40b8a169f9305fc2f94fc785ba287a7e2c00d06e2206c4d24fc38996349a68bc7c31a2d3f0635287b69f7f1b6c376862f14153ef637c83f70fb53eee386870b00d53ee60f985ff068a034c4144fb787463ed605e832c9f67019c03287289f63157c26d4faf899e13445dc4fad8842108c03547ad91be1eb27d4c2991f513eae2c385009f53050c2164fa787aa0a3c1ed4fa585f219542fa8bf7135607cc4b183f5180a2f1c31d83450682058c6564fa387ca272a7d0c789183a1eca7cfc2ab0342095a7cec1db0c513e6e16e86770f213e661fa836f03823e2a682c43d05f234146f74f8f8cda1bb416e89cd13a2310c4cd8f8f0f253e5e6c58f9598ea265a6aac5f71f02355279dc03d1e7624ba7c9c3f9030a123a7c8c3431d8a10ec4294f8f8dda1f541fb83f907ca1f4c7b2852900f2151c2a4854d0a963b5c4238d8b10e626644cb8be7121216d408e80a90b393d963ea87d307f20fdc2948f649f17259c4668f6b8c2e3d8e3d5831a9ec30e2c604834f08ce03727adc46907a53c1e29084b29de7076c386870b06560cbc0a5806a9bcb17ec17e88c09a1f0fec37c87d4983317ec17e890a92331ee437685f50caa1cdc60c87e90fce059c77989190c7232d4687896f1342006c2968c751886266460187d51efa1e243c5813d0506213c4238c7908fa22f442982df0056088c6b98ee714b9246639b87b918321f9c32a85f50dda37942aa8f071332265c4b38c430c2a1f4c24e8f5b123216542694f5b8a5a243c2594f4587160d3a77ac02d1de93c1e3dc873718321f9c2aa8de5005a1fa477981670caa17d43768f7d0f12214c4968f070c2a2f6c4e287d31e5b14a401e4f078aaa346e293803c98331cdc32a85f50f721bb44e789cd13a2259c4d08c431336300c30a8c19190a346c3e987d51efa1e2c14181990a5a0a9409e8849109e22e444882df1bde07126f2c7370caa17d43dc86ed1e0e1f9c4e789d112ce266c6f286149e0f132c54287370caa1bb478384e50f113c1e01687370caa17d43dc86ed1332265c4ca89671886308c601861518321f4c3ea87e9050612c409e8ef31deb212476e4ef38e6e195437682b1054e3214772c96d0f153b8e3b787f69dbb155476dc167176d3b161a182b106893afe05882ff06393a961fa8371119a259c191831b016a02c43d582fd0c2e186437b86f9095a2f32600ce2518013a6e34e803f09fd2f462fe8bd09d33188431185429d1f19c43d94e85801e00c2527c1930219222634a8889097200742c9862b0b8a1c5a490c5d7194121f61bb8e8e8d671d54325460792420fac21b8447085e035c3bc87c51d0a3d9c70289fb14fe29f451e8b3913f23a3c5988e9915623a6c5958e770cf626bc4d68c4318ee239c6118d430faa301c7378dc910fa3c5c36d86b30366181c6808a4e9d371a5444484b901ee16dc2e28d430e2e270c31588cd0366301a07bc4b90b26040c07b83509d3310dc1f58e8f166229fc070804111123daa742c81d01ad39de33d87b29377007c01185928d6714c43e2884f1376261c3f386b30df538e62d28d418b422d6a64cc4bb1a81303e2eb87e697c7174c5a94a4f9d222cca4a0c8111541248606b84371022207459d48898b0e2482437c81116d506a62e18b6a81af22240228adb01ae06a2252cbe3063906a651689e914da0fac3e282fb094a2b740d48a4f139a3dec3f48c630e6221bc4e189bd119a23941e183c502c2213403e886d11621af46038321014a04b405b837110362b3235ec19b04ee09620d4c9e914da0fac3e282fb0fd6273c4e688cd1886239c6a187d51e960f0c1e281310de61bb476b882f109e21b444888c10352071c603832101e63c8a252c9e914da1f1435e84a50fd521be51689e914da39dc56946bd87d60bec4e789cd119a310c4738d430faa3d2c1e183c50de61bb4098882f109e3b5c4368891118206a40e3831b06420de479140d7886e2b3440d80d7094b2b442e98ad2836b19a456a40f1833e071a06bcadd15b611142238a2d13d229b43e280d7138626f44b38c230fce1cb439b8ad701e213740da8ad50cd2129471c8ad2894b2b6c56a86ed145a29b43e287e70e7a3bb448789e915a63c5c2dc81c31b1d06d67b180f195a2167c56740d795ba2b6c078837907d61f146a187d51e961bcc0da8ad115a61f143f389d11336273448489cf17ce10dc2228443088e28b44f48a6d0b76212443788b905be3c5c3d887910a92151c2ce85b50236035a0daca2d13d229b439e8f1715a503c61f582fb01e2270c4668c6f06361ecc5d581b30ca619d456a8c73159d03c651689e914da0fac3e282fb1a861f547a586db0dda2b5407887e7139e2334637831b0f6606cc77140f18de61cf43bd8e530f662f8c6e440459112011407884a50d7a06d41ac836f19320f9c77383eb0f8a0bec52789cd1ef61fa46318941038219b437687d5138626f44b388cd11ca185c19083c3078a06a42fc8161014a2ee2527c3eb0f8a)))) (q (q (q (ReplayFast.packedGroup 6 0x841ee833112ba0fd451d899d136a3dcc4cd905093c722244fd800d2096253482b90130046007c010862f13e61b6c3898a13133a1eec3d989af18861f545dd83dd066227ba444cfed142e278c00f800d0042280c2cf888912bd3fb67f69001001a412c4a69057147626d45ef89af1886404c011802120b218e42fe862f12c21b6c7b9899d200e1f4a82cc00d2096253482b90130046008482c8fa120b71b6c3175059897e008c00e800d0ae24162800c00d2096253482b8a3b136a2f7c8098023003a1e9c82a8fed1446400431c8571097e416627284fd12bd4006006904b129a415c8098fa11f7e400282bc35906ee3fe282ac00d0f821ee44b08f731339414e009833313c2276c3f48c790fce059c657504b801a412c52789a49fdb1cdc7f650519426413e397878aa0970034009904b07264022825c0230042412c34b862ca097003423d8fd30d3a408e4ff859f134d40761c3832e9fc322540fd4fd785623f5a0d1c1a303320c6a7ebc2a5090d22ee44b88ba9947028c5e649f3804600847eb4013801a328c4f789f31fc20c044a4904f133a1ea400f8021065e0cc41ee90510022004c7df87d48027004c4fd89f3203a288c21e904b194627bc4e189c718de20ec811848714360b741d089eaa0a3328c4f7801f00420cc41ee89f3001a3f841808949209e26743d4904b200e1f5c4e18c6f2046205c50d501d9fc2003465189ef13e60c044a4904f133a401c80e50298dda40a2827c01f004241362088330a07703341a3501d9fc21ea465189ef003e008480e87d707ba0cc280ed04b138631bc811903a9fc3004c4fd89f31fc210f4511800d0ffa201c4ce80111f7e003480e898f2096408c4d78c43194627bc00f802106620f7480387da9ed31eec7b4501d93e6004c80e89fa9fc3412c7f040918bc20242825cca313de0d646f94fe1994627bc00989fb003e00340108fe111b2237c48189b72046412c50d5023803e008465189ef065e00343d9904f13d60e7c804d00912b53f864f9800d06863f844818c6f209a263c65189ef003e0034010832f2046279c1cf894d0f66413e33890131415408e4f9800d204541364f98343194627bc00f800d00420cbc1d1902312b53f864f98343194627bc00989fb003e008419883dd1fc1412e197833107420f744a6848705ba3f2a736c3f11cd941261f8831b04fa121a823d03510ad4116345864aa0871ef4664504184d20f6a81fc88f038d40f62aa8638a077200c50d50399202310c664503785821b4a751c02300423a8a81ac89703f940ce1658478a0630fd421e82f906b6273c4ea88cd11b220ec18d8341205f087c816c3f5090d40ae17c835b087603541a14ec7837a3b1a814c807142d33461ad843119a1402e3988a92994700347b8899d128e1ef480589e7205226ec2db801313f60fd44f982f906b6008c00680211946286c64a831b075625340e08a0b0f6a18b2814c01f003a409e084810d02da037a812c68f0f6d328e1fa8023004233244e188cd18de230418d87b30ca61834651501f8fd6318c42e500b801a407c805898ea04703344d350219002285a80fc80d002627ec006899d13e6280c06689bb0b6e251c3de8d1d203b10f44018a22a0371bb43ed40138026206c50d415d9e4a1f52009c15d003e008400989ef080a0cc27f4c7311b21004e4f9880914460034527894d1fd2282c40a8013133940363a3885280271ee41b082f913c2276c011800d0026008480987b3135e26d44d68c431336308c5e381652036283c31686830cfe18bc4ff80110db63d243e987d507fa403439e8dcd176e21242dc8946a0370d8480987b3135a2f1c61189b517be26bc62187b905f22784011800d002600840f9834119ce11244b0862f0db61c043e987d500220ff41fd87371f421f9c31f85291de9404e01180210ca618b27f4d0131fd140662a985b482cb112c1a181650fd5405e37b8e8d0a5a1f4a809d00720254056052811ca0271ee41b08bb5103a285a808c5a512b53d261fd8f48a01f112c0648342a01b19d43dc89e113b6004c3f38deb0f12059c22485750aee2152527c00d149e256c805c00d2013168c4d34a4f874a293a7fbc6a3004600747ed4feb880223ce41788f282bb05747f4c00d102a2672653c023003a194c7ed8ca682bb27dc40489f302ba27bc7f48ff714353fa64f9880902ba27bc5118feb0046007c00680211fd226b43d98653065e0e644a6862d0ce2282a7f4c7c508860c040068c23178e37d41a18597134d057651187c508860c044f089db00260fac7f4815d063a23244668c23178e23944e18deb1bea318c1a18dcd078a3bbc6a187d502ca214c2988131108d05761f587c508860c044f089db200e350c66389c3137a236461188e5068637d463183c5014603940ae859701b1401e2db89ba949f007c00e8a4e9fd3007c00e835906be3fa2802c49f0a25400e41788f307fd40063ff899c9aab19b46aa4ff7803e00847fb4fff892e090a7fec7b31ff7304c4d64c5383e60dac6298a3a9ff337cc4f74ff7873a0cba7fac78909ca18e27f9c40507a530e639785fd18710afe15f82f49fc33f842444135891a04d42434ea394163a8c3174ff18e5a1fb27f7c2d51b9a1e2a7f6c80914453efe01180211f7d3fae00f801d06b20db47f4ca4f13cd3f9e0e183f106353f962248dcd0fd1) (ReplayFast.packedGroup 6 0x17e1a9805f06a13bf62188301143e3bf41e1506784d61b5a82fc32f0656052c82f50658656418e206840f00d54186197832b0c5218b40a5853f20bf0a74035505d9062264a82dc2a71ef141663478c2aa0af1f4c3eb86f307de211a82ac3a107460102829c2dd147630743c550518a82053c0354e3b827e048a0afc5b50b5e057c0988e3aa097259c4668f630c3140a63459023840e192a672c6f719c940261f583fb089a23dc4234a7794ee003c4d14e579f423cbc3c586e10aea395a7fcc7e918c602441548bb69fef1a2c3954fcb8036006430e4fc58c96192410780349f77015c4c486fa9f63183c7b14fad97562f9466e4fa5817e048a4adca6b001e256a7b8c2f906b60d027a0c34f06a63bce0bb80dc9db7140c7d884fe9d6b1cbc5794e8596aa3d0458c4c0185b62152006c00d180138a60068fac9c3300347424c4b801a312a708c00d1f75383e0068eb49ba700347794d93801a38626afc00d1c21329e0068e28810f00340434bf9801a383a042c00d010900c60068030811300340444033801a00ca01ac00d0069292e0068a4a8e2f003438b45c7801a171a5eac00d1b252f4e0068dd28e33003438c4bc3801a2fe2035c00d00d5293e0068bd2944700345e14a1b801a2f5250bc35d1f49282e29f84bc93ff167c4af49fb8f86174c3f349ef8a6a14624f5c72d0ca1279e146826c92bb00344ae49bb828a048a2e4c36105f217243d9498f8a963b6a4aec72d0e6e292c4ac494d834207f24a3c3f50fb50e462c18542804307c4754863a803f0e3422b8d8c803b0034019803105f20bec4d18d5f1291004e0dd82fd063d0036009800d003a27bc00f838b071240244c7401f9ff2007600f8359004200744f3402180423f1450d4021801a0dcc1bb89a5149e27aa00fc0211416004c00689bb0b6e3dc44ce89470f7a007c3e989c313fe286c4ae8391072a27ec4a68f990cda329c50b49ff801a3dc44ce89bb128e1ef42db80211416007c3e989c318de3a3c4f589ff176a00424ffc00d1fee408a00fc021141600347b8899d0dda285c40e89fb1f96263c00689bb1ee226748148a230042282c3768a170b6e3f7400f89c313d631bc7fb87b30cde27fa814c0212052282a798cf31180d007e00689bb0042282c7e5898f0ce21ecc4d78c43003d3f2e006802114163dc44ce86ed1f950396072859c9fc71da47f150438f96174c74150378faa1e9c30b502182e20372809c171024540462e98cfaa00f1a2c640500187e2070c191401f801a16dc2e1801e9fdb046421a81689fa70b5c0df822a9f9f0fe42dd87d69f7f17643f540b587fa02d41914f738bb63282751c9190021383610a82c9206d37ce3a08a929baf0b3c3d249f7895a17e430c495d801a37cc4ae802114163dc44ce8fcf0f6d276e3e185d30fd5007e4ce9043128d007600f801d021a17bc4dd4889841236340318242812305640ad87ea80c70af417b40618f321fda02fc2c7042900860108091101a286a011c96d0f2100860068091143627dc4ae801300c2008c0318021133a017c5119055111200444ed8fbf0ca61a6c340894d12b21cdc0228a0f129226941c88457069e085404782c9058218bc4f187269113024450d802300421a4c316405f8122286c8108889085e017a444c09114361de40118021111218ba507c2dd07ea366a4fbc013003e00841c5832e9113276c340888900260184031872713ee1ed41a749f7801a018c10a808f05920b044f1c5190db1276e01180210c59222600983950d3620147e9405f801a26747df87790122286c009806100be007c010846308d227ec21589f706621efc4ae8bbb138e20ec73289eb072a1a6c7e940918026008c00680212096253482b8889141e18b433f862f00221b6c4ed8091085e3dc44ce89e31446118c23489fb13ee0b743df8a13890e27ce3ea82a198862402048c02300422224507862f0c5a003433f806100c602447b8899d0e4e278c3b28a228123008c0108889141e18bc31686830cfe0184006806301220a847b8826d133a1c9c4f186d914461fdc70685188543004c047821113e50246150802300422224507862d0d06018400683db012209bc04782c113e71364328409185420f6c0068f7304d226744f18a2301221fda4f1c9db0046008431786db001a412c4a69057202641546eb87b28543276c01180211112283c31786db0c5a19fc006904b129a415c80989e305421fdc51190550f6626bc4da8c43133627cc5098f730faa2672509c6db001a0044030806314261c9c398840b0f160b744fd49f380be0492150c00d003e0084198895d13b6008c4448a0f0c5e1b6c316867f0022412c4a690572026182403089e30fee288c82a80450f6625244d789b5135a0f4c621899b18461f544ce8f731d4609bc3c5878905420b7482949e380be387a4edc00d2096004c4448a0f0042008c316867f0d0627fc00f83dd0662257431789db12c23dcc4ce83f5134a0fac4a4845707a6018413482f5202227861c781930935276e03080630d623dc439348fb83d20d5a444c0230042416c006904b129a404c82b87b3136e20ec4da899b135e310c44489fb13c6004416e8013066627844ed89f30f16123c243872f0e6e1ce439d815912c221347b988fb133a1154501c7bf0fa927ce44489fb001a412c4a689e300220b7482b9013003e)) (q (ReplayFast.packedGroup 6 0x45d65c8843d166d3c4e1b38f130f65418e02c9062801b01647da832f001a45ce14c9171829e10aa8b7c2a1213d411e2bc87371ef637d42ac844306021f147188165208d45b605c839b065945ae4348882a2d31a3427d516788623c4a8b2c05914461b4a76ac0591da943ee02c83530c9e43ec32551639b2e1e226eac17b1ba9458602c85c10b8a01aa8afc7ed1a2225da8aec43d0fd9456e8ac8b970f7a2db28acc7b90f862daa67ac66919e9252602c800f1291455e161826ca2ab07cc333863ca2a7159428c51518d1e192a3d0c7a10be5453e36f8af2a29b19fc325494f8bee33843728d4f0e92185c672813d050620bc424894f176e17642de514b8d06192a8a4c2bd0f49451e40e8af4a28b1d0457950f78d4643da8a1c36d15c5450661189daa27f224c445513da26a2ba289dc1f303ee071289cc3f705b6121a3edc9b7107626bc62183f921721f6a89bc8471096214c44789b31fdd44d62cf8aea9e2726dc41d89ad178e26bc4738c430f7e0f941808c4f213e3d2c71883c5078614c409886df108e3f5c0d08f12a02b16cc2d78161202944ce4e68578a263110c1808348a25f266c3c5512d8f7234ac6a5512b8f72352c4b28c92a253246457a512785160bca892c2051981448e6ab8965213d448610182488fdf242c4e687eea23f1eec6958d4ea23b0a641e9511b834e096288cc5dd0fd6058c2ce511790062bea88ad09f222725947665111984623b43f587e70b5e0ad42a98922a21f2b941808ae2a21b30543e9510b963a0704565510986b60dbc564510796461bb458e4e1980b23862882c5f5220934f62fa8d3c9d6b2bd475a8af0a20b18e432d865515b5440e27984f70a854406102834ea1ff052c216499d80b2003c4ce50fd8db61b4453150fb82ee2faa87cc03f049943de01f824aa1eb0b24873c05921cd40261fa9008942f1bb450b4607861a181a61cc6611871011610e804481af1f8c06b509786ca425a6fdc6b11bf535761af8d5ca1e701640a0806a9e77026479d500987fa4022303c21d0c0d01163f18044a1e31bb46cd4c538cca314a7d7c02d1f5d035e18680d69ddf1efc7774e618f82398273cc02b1cf138063e28e009a0b0d6c6824fd986ee3f6273fca0d1cfd361e3e28d86a0d317dc8344ecd8f8a3b32736c36f1cd9326638a8c989e971efc7a549b98cb626e271fc4a31c7d43be3e38e7a9c3b19ec70e4ced8bfa33b2863c7bf218d3bae32d8eeaa1db197c7e150298ec240a24c7c099131d24863e189209dbb00b476e4df58f8a37d26c4c7c51b1143ae3b286509e0f127c7834ecb84f63b2a759c2c11d65279e0d689e692b301640078958934b016400789a491a7234c02c800f149543a656e820916fd31f602c8c7ca1cf003c01950e5872e281a871c4431c6143863298626a1bf0fd486ec35b1a49436e21e81f31ee1436634b8f9ca1af02c418f405da0b6017286ac9d907a5434e234834ea1a306ac31650cf8f7e0fac0ae50cd87ca3f1a865c0bd21930e7c19750c787d61f52862c43d1ee1430e141827f045543060f48c30a17f1a043db50bd87ca427c1508fc691e706b40f0440391e6100a85dc26b0da542de05e8330a06f0fd40e08f99138640dc83bcbdb136a1eca82ec201069d33ae2188cea9ed731d463b8f6a9bcf122424782a705c1336e17c834497bb17ec0cc8616954f41743a94aa399b607ea451c75d11452a7e4298a9b8e9a37ac1588976951f12f42c94a8791920c6a541cd2d0fd129fe63b832294f70a04143848e94d709fc17049778bea18ea41ec6e50bee338430b83dd03660caa050c1ab03c102761be8e8e81371bc4423408386c610f42fa865b03e618ec4bb8bdf11be274453d8fde81031cc46f38d8a80ff07cc4b8405d8e7e1e4202cc09d00b202842f9805d153e200c85b405d813a016405085f300fe020c2f290771546027402c80a1154e2a0c2f985cf0136020403f8083100e20245438a9b14fe2a2c41e87bd217612fc02e85030ca61ecc4d789ad188631dc499859d0b46030c5358105015e02f453983f5177a2eec1918a8f152f1b6c5ee405d901229fc41e88071536027402c80a1154e2a0c2f987f120ee020c02e8a96a177202453f883d100e2a6c04e805901422a9c54185f30fe241dc04d808300ba13f454bc4ab097214645478a431f5a2a5a85cc137091142de041807f0bc941c61fa82f906392a9e8388aa710062a7c2cf8a86a16b16ec2dc8848a16720ec24750b1872e1eda857c367068d300616a8c00a15b1bd416d878aa1571cfc2248deaa1530e346c650a783aa0cc2852c74d1bd5428e2208168a14319e461dc03906f630ea84fc7bf213b0f943ea509b8a9615643c450778ffa41da84cc7311aad425e21e8bd8a12b1f1421b8c5ca1271a145d6509185ba123a847cc251525423633b8cfea117308c5e387eb0f522f62844c281090d421e36d877f0fc20f74243423986ae08e41a84cb58dba32d2842c1830911420e37286168d6b16bc35a87e6a0ff1bb483f8614a10334443f4507f97b627143e9507d9216235c5ec507b9c82276a415c4490e7e1fb2185c82b061541e606f810aa0ef028404e807f0106179402c85f2a0eb18643d5831ea0e301643f180a1013a01fc0419070a0e7136c28050718bca17ca837c385065941b61f28afc9fef1a147fb506b88220f4a834c6dd0d7d) (ReplayFast.packedGroup 6 0x221c0c34e178ffa253a709c62f0976162c3f089bb882a104c035494f96b2102c5a98585135a308c4da899b135e25f462189a716a22d7c3e1894f16ae33ec3988a931376093c0d6825f1c2e2d747098e3b8ca619d48db4e179aa21b7c2d586c49c2745845a88cfb0bae176439887c3150a29145008a9f025210543f086db102a1e2c3628b2d20b60b6c698c50b10a92a7e0358c4b1c2d26ee2178b510f86269c1e983db07ba050c09181711b822d746258815232a2cb425d843d0c5e2c0c0d58356929f2d7c5a887c316b2102c5a98585135a308c4da8c4d135e310c8ce89a7150a2914500826b129e10bc3f48c630fd61cb439b873f0bb22fd43698b5510a61b6c70887090e1604a45ae91530faa352c32885b903d2080c8dc884721862b424a7c9a704d60f4c1ed8bd507ba050c0918e11011a022c0b890670eee27bc6c1862f0c4e2c0c0d981d50ca61724575440b8b0a26b461189b5133626bc4be8c43076e269c0cb8b51150a2914304894f1dc62d7c3e189bb16b219a454f83dd1c762d5c709872d0fd210bc1ed81430246023404581710eee360c581843d165a102c6988b5c9c771f0c2fb86dd19f61cc436085d90bae1e2c1518bb711562ff2709cbf50da6286c14e85390e552a7e5ac8b5116be1f0c4d383d907a605cc21781230fd2019c032872d0e621cdc5ab8b5517ea1b4c8a9872b0ca2384c40a820f08f126ee7718b5f16a21f0c4a78585135a308c4da8bdf135e25f46218a85148a28044088b5d153e0f744dd83d907a605cc21781231c761fa463187eb02521cb42e785d920522d5c2fb86e51a9e1d242dc85ab10a61b1c13c8846a0531e843694a9f8f862a145228a0119c21f543eb8b570db61be437b85bb0da6211c39687550fd21f9c5aa81670bae195c54f4ee39dc61ff45ae4ee3929e16144d78c4318ea2d443de880716b219a437687d50fa60f742db83d907a605cc091814108ba2cb45de8aeb066206cc30e8e278956164a4a7c585135e25f4621919d134e2d44127826504d62d5c3e385f7129e2d7c8148b5d19c21b946a786c10d8e16ec2dc850f0a22201c5ab86e50bee26b45e389af12fa31d40cb8a85148a28045ac8e270cd21cd430b8283108e214c4118153001e3b8c234845d16062cb418280cf1f2140a64a78d238ffa2d7a543c32b1a460cc24a7c9a704d62d5c2c289ad184626bc4be8c4318ea40a43988b59150e1cb44d381af04d62d5c3a08b550ca21cc45ac864b0d1213640468b3f0d162b44329874716a21f1c0d68a85148a28048418ce1129e07041ee87eb15d610bc1ea8fa5066140a64d3826b16ae17dc5a887c7049e2fcc3608b590dca2a1e4088b5c8b0b46744d38b51234a194c8d48b55234e2c0c8dc864b0c9e46b42b684d923762d4c5d58e8f16b22b44814875d0eaa003c5af8b570a361f0c2fb8a870362093c12f91bf07aa3754090816b00d616148d551bf8ada136439683dd237a2d7420a87190b8e01ac881879b096a140a8dec5f719c21b945f64a87836606b40e683d315d60f7417c8c13150d46ee8d2865323522d548dc864f0c9615b426c91ad233a269c25c8f390c5a06b40e783d307b62b440a18a3b0e2e2d628dcd1a916aa194c4d381ab04062b44338867b16a646de6398b3ea35b10bc8d38b03234a46a45aa8653134e2d44325864f0e5a15b45f584d908b611b40b98b2d16be1f0c3f489cf139a23344be91ad0362093c135825f16ae46dc6398b52a36f17dc46086c105f21b6c3728aeb16ba46d62e38c9ca35b06cc0d683d907ba437457581cd03aa2b443388b52a34f46948d48b550ca6269c1078cf10c9635c48d28653134e46a45aa8cf1041e192c2b684d91b06469c8d681ad23670f4c8d8c3db235f050c80951ad83623854135825f1c321dd40bc816d0b0e46ae8b085f2a353194c4d386630cca195c59f8ad116a6073c63951a78ca6269c6c1820f19e2192c8cf84d90eba2efc5ac81710cd20f6c5a981ad18e546968ce87b2a33f1dbc3fb856b0ca13b8e2f08ee2a33b467c5818361233a2baa8cfc359134e467c575837706e62b4459691a38402468622b834ea33f0d644d3919f06a60d3c7a08457017a2cb48c3837d15a1467e1ac81ab0402255c568837d165946761ac836706da2cb455a84051f69466e1988aeaa333132c2e98b4092471fa46318922a1130a1c844519786c60c0c0f58fdea32b048c03581730826097c1e95193a3262b543328b6ea327195c3388ad6a0a32ddc3388ade80b30164828505580b2415282fc05920bd419602c9064a0c301648304e2980b238a2625c0591895384602c8e109c1f01647074dd380b2374a6c9c0591b25357e02c8d5e994f01646534bf980b22fe2007c059001d1c5e02c87169ae301646b845c780b2171a5eac05917a92f4e02c8bd28e33016438c4bbf80b22efa5e1c0591785010602c8040808701640214beb80b22faa035c05900d5293e02c8a4e944701645114a1b80b2286a4ddc3d907a605cc4dd51918cca07cc5e587b2a31f1a243af918d89ae19328c5cb6b13b62e5a8c4c5f50cae18528c3c32f039a00c28c2c1491f69460e1b98baea3030bec1b98ffb9ff62eba006c389017a0032841c5f72105079614c81e4a2ff0dc475f517d85360cc2769c0591da545ee412884905fa39b28bcc0590b8e1c9a8bbc05903b63e74316853f20bd))) (q (q (ReplayFast.packedGroup 6 0x1bb405787d5191e0c82463c7cb11ce231c4e689c71ef61fac7a587d70bb216e42dd8854847b073c11e8b5321f624645aa49eb869e10bc1a98f410ef216145af80c516ba2d442058b190f961ebc4d38fb5017a0f74197918703aa2d4c48c86ed16aa1f5487d89bd0d5e308c26b89eb0fd1107e54f8b0306b216145af840b1632269c0d5820115a2035c1c0841f15d52a7e1ac89a706c20db41b58aeb156a2b4405e8ba88b0b20240628b5d16a2102c58c87cb134e065c5428a4514022cb41f283e1100e2d643ff8871160616143188baf135e26d44db8c4318ee239c4cd8bdf10761f543eb8f4b1b821bb437985bb16a6212c427882f108e223c44b88b1110e2a7c2178433086a214c2a2873909b6387c10e82dd1f36123c2b88575030e2cfc07084b9008213f270fc19715a2071c1008c07069e0e1c5754a9f890e0b5416e877f03f6096431d87ab078516165008a8508162c640628b5d165a201c5ac87ff10e22c0c1f089b10b0921c62188f128fff269c334867716a62b440e78e3a8b0b269c5aa820f100e2d640628b5d165a102c58c83e516a21f2c3ea8dc10db61bb45ab8e3d16a61b443288f391f0d0f864d3837306fa2bac56881cd0ffd09c6133800e818b2a7c1f0827116a620445ac866916a2102c58c87cb134e1ff45af80c515d60bec1b983df0b0a21c470bc24f036103162058b190ffa2d7c21b83e104e22d4c4088b590cd22d443e589a7032e2a145228a010ffe1ecc4d789ad136e308c5e3883b1d9a355c7bd8c630bb21cc439b8853176e170c5ab8b551102385c5818301208e0d0c48582dd1d6e123409a80c5030d385e4d3820f1c2e0cc419783dd070e121c16e8ad09c2f02f405f8f4114460c9c3f04e158d2213621f0c27116a620445ac840b163206cc1f08aeb102a2cb41b98ccf18ee26bc5d54d23935e1eca1f0ca9f134e073456881d10b8e06cc1388b5310222d642058b1916a22a145228a011a460df416e86690f9610dc3d98e83135e26d44d689b70bb2175c63a899b184620ec7bd87e9090e04d4429908707c2211c3c985270c3934960e8842106611ffe1ac837f083f0cbc05e8ab484e309c44088b5884e3102c58c89a704e2075457581cf15a20ddc0d981d30b8e107c3f083dd1ac231dc4d78a3a883f075457581cf03661c4c5688b590cee0ddc06b87b316be26bc63b8ccf0ffe2cb220ec5fd1ff509c65a8840b16321f2c2c08aeb083a34943898b590e122d5c1388b55083e2a7e40a8b2c84e31074692871316b21c7c2c08aeb08162c644d38271036207a4101820f15a238d45818a3b008a26b45af8bc70ffe38c42188b2c84e306bc54f82709a4b1f842c5862e953f023c70a894f8ca2192c34184d8883b1f7420e441f8bfa460220ec40b16321604575841d10222d6471d841f165a0dcc1ee82fb16a21f2c4d38629129e06c41278d2310e310dc438441d8b022bac2058b19134e312c54f8629051e10740d88b2d1022253e32985851a451e8e10782010d5916161b981e9086e035c3d98201135a2c0c5e38f708b0316042108423153d16061988e570b1a312c3f0440b96a22a145228a010b0a26bc4d68c4318ee308c2058b53129e385c5af87c30b020f743d1842f079a1fa463187eb10221cb42ec8b5d0faa1f5c36d85310b761b4c5ab86eb0e9221523d1c585135e31dc4d68c2308162d4c4a78e1716be16041ee8b510f8626d45ef8c43134e2a1450087a3025210540a18b5d07b61f543eb826b035a1b6c2988b570c523a4437586530d2e2d544248ad10e82339c6768df30fce07c476e47a38b0a26bc63b89ad1846102c5a9894f1c2e2d7c2c083dd16a21f0c621919d134e46941ed88110246387c5ae817102d61f5c2db87a3036606ac0ea835715d6349458147a397861e8c2f9458196be269c2c08ee307a646960d6825f1b253b8e5a887c3085e1fa43968ee323370f648a6c173024516065a88b5f0f86269c032914d085e1fa43f5872d0b9e20448b08b5d1dc60f640b9813f233606cc0ea8aeb0b02003c23284591606437c596519b83620b1c2c0800e9dc709ac0d78b571be63b8a8a6cb510f86269c1e983d51b6609941358145024204fc5ab800f0b0215bc8a645818b0217ca8a6c5cf0ad61f9c328874116a93b8e8a68b549caf02fc1984e17900e253e2058b530b0a26dc41d89ad178e26d4626899b135e31dc621919d134e2d445428a4514022d644a78e1716ba1ef47718e3b23361b6c3ea87d307ba16dc09e91a50c5a46b48db80670e1614f45ab91ab04ca46ec1ea81231c3e02340a987f70ee61cb4342868315a2395c59f51bb934e46ac1328b510f7a11b422e800f165a17845dd8aeb066202f40ca85f2a36f01ac393826b03620f4c1ec8f5b03d210bc22e814116062cb41988f7115d546b6032825f23570f4c1ec91a788da048a8d2c6db16a22d743de89a70976163c1988aeb17762cb422e83d304d6097c393519b934e46742c289af188631dc4da8c4d136e20ec2058b5316b2253c70b8b5d1dc62d443de862f0976163c4048b2d234a2d5c36f8dc117760f748cd51a584d61b4c833876b0a3140a6204840700d53b8e5a88a85140206cc0d581ad039e07545688aeb0cee3b8c596845d07a60f6c1ee8409024617240b8835716053b8e3de8f4917760b741fa8cc90de608cc243848f064616ec417815901da) (ReplayFast.packedGroup 6 0x2d2c5ad85a1158149962cf8b5ca4c70b7459852618dbe431a92fcb4f0b3e2d7a92cca6324b22dda92ec2650361496e235846d001d49665c486dd171d495e71d87b2a4772b545b78b71160e37cc6888d0ca44b489491d525595a20274596525395c2027459e525185960b0c369523ba4762e5a927c47108de003a643c2fb190d49365788aeb15e643b4574524b8bfa18ea924c5fd18a5491e2d08aaea48b411c921c385065549065b88b5316de2d0c91fc4cb19d948f671a87b2a4771ee43e08b88a4730e6c7da4ecf9d9e2e1a91bcb710e822dba3ffc3a10ffd48d61d0832aa45b48b45af458597222df42c28b84a4672d34918cb5d245f1684561522d969e48ae2d08ac4a4531f042c252279ac62dc42fe8b6ea44b1ee43dd8b8aa4472e1456d8b73171a2bd42fb8fd8992f325c30a5221840206c290fcb5b16a62d6466e8b56a43b167c574521b82de17ca90cc4b909fd485e1ac836106a629da90ac5291dad3a8e7518954a42705dc0b883daa42305c406f520f83820dbc117520d8cae25dc905cc1f0f65482634a871aa40f07c43a2c7450c7548160078984a4070bc4345824aa16b01ac82390b4936319a41b989b11779480655685a3160547fe34b9176a3fb1d943fb51fb8406476a8fcc6490ca21a1410951f78d0a192a727c1151c9d47d61be8e70a3e711c42f187f6a3e31b7c50751ef9f121b747cb51ed87d6431c8f5cd03078947a64048b32a3cf0e3c1aa51e5840a0d528f1c39323c546363b7918ca3c711c48f0c0db06a941163ae9044a3bf0fd424451dd872630a408251db8d0a193a8ecc45707a9475e87d90a8a3ab1b747cb8616a3a715bc0bd82cb001d47462308c7d070a117c70c8352a39f1da43b38e18a39b223c42551cb870e36328e4c2dd1b35471e0a48194a38b003c4d351c3870e4272897c6df225d470633b8ad6a37f092c124829305ed46ee3b587f6a3730e1c88051b796862d346708b46a35b157c26c51ab83aa0cba8d4c211234b11bc1a7519d8ede1dc470c513f88d21fda789c199055609dc78942f585760bd2806c749201942d605c832ca13b08241a950478832105c0354ffb817601aa78bc3f51fae121c18d9049043e3c4e0fe913f038d27ae3dc843d0c6e17fc4f54ef787ea1ee448189c3139e40b42448def19920a047fc81371ded277636c89dd1d6531ee2438c7b06353b8e1cb839500813a0e3528e5b872a1eda71dce3b15620d9c5564e3b86fe0db457f4ca38f921f1c58d49eb87ea0d6c17c87e9139e27344ea88cd11b2310c41d8341068633245dd9049063a068c09d85311945231e33b8fa08a13073c316440b818a2d6c20584370a1116163a0805b19cd102e5a887cb018a2d6c4d3840b165a16145ae83e513d61fa43968e3b1cb62d643988737118e2d5c5aa830105f638f45818aeb041e0e2c7a08a2b1f6e02f4505829d00b2164a72dc0c5102e2d6a463c6db16a21f2c3f585d90fd21cb46318a85148a28047bd87310e6e2edc5ab8b551c7a2d4c3ea88c713860f14460811b1d6d38f638586811cb2192c8a981af0db138ee5a887cb13d61fa42c28b5d08162cb41f280c516b638ec3e587e918c638f440b8b589c7b1cb43e58a85148a280439888c716ae0f0c12786d29c771cb40628b5b134e0c0417d8b0315d60e2c40b8b590e621cdc5ab8b550da2083c5158f870ca127ae2c28b5d08162cb41f28b510f9603145ad89a7032e2a145228a01139e27344d08c4311ce38f436d89eb0fae38ec2ec85d70b7216ec2d687ab06020bec1e38b0315d609ec1c588490f6e205c5db865316b20abc15586ed0c762d4c85f8b549c7b2734621909c93d7102c596858516ba27344f583e5018a2d6c4d38197222a38ec18082fb16062bac1c5881716b21bb45a981d50c5e163c1974e3b96a216ec2dc89cd11ce310c4e787cb150a291450083c3078a2304777824f02361ae44258b5710521b5c36985f90bfe15a45a98b5513de2a7e340862693d7310c62747ff839a0caa2c2c0c5101a2d6a205c0c510362d6a1f0c64b1cb6193a11ec1d50c5d03161f08a01148a2a145a8840b163203145ae858516be08f44d78c43135a308c4db883b0ffe1f2c1f28437189e427c24484870b7216ec84488491ff108f611e8b590b0a2d7c2058b1907c21ecc32991a923722d54325872d13d626f46118d57103a2cb24f5c0c516ba0f843d98a9f1606269c11e8b590ca646a45aa8cc32372192c3af800f0eaa2d5c2058b1913d62d4c3728e8f213e2b4459684611981387e4e789cd12fa23041dd86c093d708f45ac91a916aa46e4329864b0ebe193c26c80c516ba102c58c89eb134d2a7e11e8b5923522d548dc86530c961d545ab875f0c9e1364396858516be03145ae8b5108162c643e589a7060215e44e789cd1182310c2fb8b5313d73ce425c86db0c5a431c0ea8aea87c30f843ffcb2d047a20745ac423d8b0a2d7c0628b5d08162c645a88a85148a28043ff841f0f660f8411e8b2c883f1f2c4d789ad1886308c7bd841f13d61cf460749eb888e3d2c3e58f1710a6415a20fc9ad18463dec4d78c431e961f2c3f58c630bb2214c5db90b520ad08f63bc858516be03145ae8b5108162c643e589a7150a29145008359153e2c0c20f834f1e8210bc230845f001e15144f58aeb07d60bec06b8193118e0f0c12781b10366073c11e8b53021a)) (q (ReplayFast.packedGroup 6 0x1f5a9e7cc4318ea1bdc8c4852d1a954f36016802b0c7923ce14688f2a79720445c053c98aa240129e3c16b027e0652364cf9f0d914f1648a84b29c3f07048414dc1939a387c6e053c39aae0b74897d12f13a14f061be837f15514efe58f874116414c969928ae4a77b26044e851c987ca47226e9c1db1ba618ba9ddc5ff0c714ee684d8555133226846764a9798ee310c8638a97180d4ede574836116014ed61f582fb07853ee63008fb8a7670ddc1c08aaa9e6b07c479a53b1830a21529d7c5311dad4eb61f58cc6a7571fac3f391750e6e4d829d4d2c90fd14e9e6218bbaa7074e0c5ca53a5969a132c5ae53a388ce11940074c3f987e1fa29d0c1930be537066218dc0a73f12642f9539993b24e640ef50b5873642d24d3c00f134d36e69288db8a23b44740ef51e788ae479a9cec853116e0b8a9cdca9514aa284477b8b88a7330a641eb539796720fd457b4e059c0a3ac29cacad116aa2d5c58181f324954e4e5c58af31fba2cd29c8c5f51955443e8878b26a71f1b94598538d962e2b3c5a28b011ad62caa9c5cf9913854a1e9438b34a7134e246fb8af2a71337dc7468ad8a70f2b445aa8d0d16054b2e9658b1ca70b1fac9bd8cfb22e94e0e587843d16714e065988c93160d4dfe10282cc97472e8c1b3836b15994df6177806aa6f72cd46498b0aa6f3273c2fe89a11955356e6ad87e6847708041a7823b03614dde96487e6a6eb2d5c2cf8b46a6e72c2c21e8b34a6e31f0449b536f806200cc1ac836106aa268a9b6c4bb00d54dae67d87311b614da62b5856f0ca14d9e12f81b0a6cb48ac5af4bed8f761b7c5f68dc0a59b4b3456f4d5585f235529b1cb8f0e622e5a8bad17516194d86599843d16114d7e4be86c0a6bb0fd46e05091970a2cd48488ad8a6b709ac1ed523b960e2cc421e923aa6b3101491c535796621b9459a5355836618726fdcdfb176633829a9cb87166a027456c52b5939e268495a525da4ba003a9a8cb45269f167c5aa534da5ea1dda9a5c59f16b14d265c08b77171e2b7c59d8b11268f1cdc041534592322c7299fd33f172d4d0e06b8aeea68308441a749cb96522e0c5c88ae1167a272c589533f96522e0c5c88ae1167a3e8c589533d9766185285ec6ed21794cee2d08ab0a6730b74878533790763992889d113189d4cd662789651aad4cce39b8d569bdb37b43eb92af16522b947ee8b149ad707cc6b55331a55e4c14572532f81b63862996c7d70fa635b436f8b23189e2cda995ce691aad4ca658b859f16314c9e3e28ecd1d4e1f9a992cd5715cd4c8e0668e62a6430d3c07c835695672acc71c85a3167d4c7e58b843716554c7609b848ea6231b7c3c54e019c024c44590531ba59224da98ccb2301ae2bd28a7d14f15e93ac67588b28a62f2c7c21b8b32a62b10f458a531396522e5c59e928b213d4c4667d8b22a61f2bec1b98b3c9d4f3a9c59b530d870e0caa985cdc91dad0a063c882810f1142ce16e90b3136d4c26599909115ad4c1e1e483c5055a096296dc7bf25b54c161fa8b14a607302c4f64e8596322c0c59684311d09082e1058356a6032c9456e8b7f171a2ce47d18b0ea5ff47340e252fd966e10c45865263a4c62b5297dc301161d129625287b2a5f32bac97bc5a315554bd636882c50dad4bce1b0837915594bc60e582429d4726744ac800f1d464812977c99d12b2003c4aa80110dda4622976c1cb03614bae04587769a872c8c6a18af4a5d31bb486352e7840a0d3c1ab839301b94b960eb832aa5c7167c5a752e1960e246458652df92322cda96ecb15087a2bf296dc3eb07914b660188356a5af07cc906510f88622c426b2cd65221d2ace55a859f15654b56593844316214b4e58e843716614b46593843716754b3e590843716694b360e08af89df72c9c5c98adf16222cec1b584311df54b2e2188b30a5934b2439b873116f54b265be874117094b1e59a86df166d4b16583836115dd4b0e13186d69d3b3a745a952c182ee386295fcb0b0dbe2c3295ec72f141d4a3e9478b5ea5772c946a18af6a3230dac8c852b9989e2cb295bcb19019a2aba926d24d15e94ad65c48b4d16ba2e048768b8ea5672b745c68af723e22ce2958c389065d4abe1f583e515cd3bee5938b1117022e4c77d8adea55b2c746278b30a5573be42098415079a01ac29a86d6a553418c19852a7961a2b6c59b903115e94a965af92a38b462b12950c3670f6549b65ba8b95172649b45bf529f960e0db455c4ee59a2237ca4ffc2dd0e5e1b7c77249a793fe269a78bc1a31e2d49865928b8717262e349308af6a53b2e5493f87b2a3db0bec8f65291a5222c9a75cceb915f54a6e58f873716454a665928b9501ae2bda742cb031d0a2b4294bce370f654a565928af705f60f12949cb27172e4a4606b8af8a51f2c6406b8aeaa51b2c8436f8b22a5172e2c36f8b90a5132c642d18aaea50f2cb45958b3321da2cda942c2fb07be0f12606cc0d13e94a0e59a8df316654a065af8b4f0b3e2e52885d10b15c945168a28af0a4ff2c4c1b08afaa4fb0e14517527b9646433c57a52798b3e2caa93bcb890e822e0293acb530b422ae2939c39f06592f965f28dfa974b07cc5e84b9b97362c3c1ad8b3897372e6c5d24cdd96f22e2c5c88cdd172949c67048b270f922e22937ca630fa949b648c8b8ca4d7019c034842aa4d32cc41fa8aeea4cf) (ReplayFast.packedGroup 6 0xeac6f04a5394a6350aa73cb910dda2de2894caf115f62be48948aeea9cb0e743db54e380ce019439554e19422295454a8854a9bf28245268a8d10a953761d38de0a9b70bac102824aa8ff2c9ca3f8b3aa7f34fe41ec50db97022be459d8adf21b62c42a6cc6e515e5535ea6b93610fd5535e6d3937aa87b50f459154d58686398c98a42bb8d360e8415d5481a9022df456b86791689534e5c48af916762e3c8f78adea9a32ccc9148b34a99f11948804ee59dca33b2a66c6dd1b15532e1ad8363158d51a6a348af499b30d6c66c54b9a9724d84a5c8da726e5532614c81e6a98f0a6c0f354c5853a10b2a61c03100660d4a68acd150fd13c9679287d6a9830ea450354bf907a2732a5ec305105152ee5b78b7316f22b54330923aa9734b243f654b78e2a36524b6c72f12d952d603380650e4d52ce0ea9404974b01940ee8bc292db19845d2896d19fd52c689f8b0ca95f3e9c13753bb899e4eeaa56c0d319b552ae1ca8de093d70be41ad89eb28dd52a617c88c09f2f20ec2464bf78e6e2fdc37886ef05ba0dbc32a85f512ce22844d08619004226a49f18f3f093a12cc486891510a6208c02b844105fe0fcc63d4bf79f2e2fdaa53c2d50f155296352946ca9471fac3f3842f29431cb4653546f8f720be421e835b28dd527e9ff8b52a5c34b84588549d902e513aa3ed2df1661390e3e283011c850aee0ed947d049a092415d821aa9370e846f054998caa362c4b68d18a3cb0e4c8f2549796f21c245c549eb93d63f7a4afc00f12bd52561b88aaca9270d6c86e831d03763942a48c00f249e082aa47c2ed03b243e2a46c9811169521e4e68d568a9715642a5878e9bc7161c6f153c3886a4a129c8c6f10386300a6e0c6df1b81415e7a59056a70b1cc49e1503786de40da040c6dd01014aae38492aaa42f386490b505386fa414a83dc7c320f545b620c916c9c1f1a0c707532d8cb24e425d2c66117494b6e3bc92daa26f3f2c89b51118f86444279dcfcb1e7537063e48dc09ecb02647b250578f7e415a8e4c7e3270927ae01589eaa06f19c481b4ff9812e3fe2040c7c10101363e7e58d8e93830d6c4e051958f7e4722704ce09265904968ca8124a42f439c90b50538cda414a303c7e30c0d26ce7e589b2a8831954a20541b8caa506a9cec09727394d763dd935ca5cf022c9734a9b8cae2a6a022c30d008951663009486a7af196c9eb52078bfa481a8dec7bb237947768ee8106a19f0bec86752db8c6251628bcc2fb25b5321e3df8c868a8315048bc4e05876e3812a3bc47b28ed4f2629093c897370c345cd4ab38f5e2aca802c5212009016614e8058a1f30e9487c548b812a025c24754898e1218a28dfd05d040211bc8df54878e7607d431d54858e722edaa41c0a5260d5206a4086670cbe2b6aa40cb490cc22b3aa3fcb111ad62b7aa3ec1d520c151ee3a08f69139a2a4a6a6c1f306c6353468c5479899e2c0aa3bd47106ca2aaaa3ac8a7133d4bd697a89e70dad51ce1d18a0699c70c041b28ce2a8e30d6c1af8ab0a8df230477b4f0f9e1e3bdaa36c3ab0f6d51ae5a98aeb165a2b448f78b56a8d32bbc36e8af2a8cf2bbc5638d8b15cd519616e8c7a9f9315c47e4546386ba0dd455649c193823dc2760cec11955518698c8b90a8bf2e3c39b8b96a8bb2dcc39b8b78a5d70234975545b8a821caaa2cd2c90e5e2e2aa2bc00f002151562ae85330b11514e40d8b3ca8a3302462881e9085e3b945e8429585260a541985163a2c61f4aa27cb29268b4d145915027817a0e8c813483d98ea310c41e544d938636f2a25cb5f0e822d5aa24d14515f5511e91b8b78a88b0d7457b5443819a0da41a251eb86021efc1f2909f086247aaa20c2d50e7643c2a1fc71f03a618baa1ecb7d28772cdc5868d6b15b5109662587e10c5e0a642124fc3963e2c8c58b8b211f862c62a1cc1db203922be24384890546055445753d58a5a4f52a1bcaef0bea2bc23b9c08d01161dcaa1ac1910be51b3e36781b09ba70e646e94dff8bfa37fa147ca4f051e10aaa19ca09151a2dcc58e8b3110e22c1aa18c16f02ee042a956d2ad0fa61f5c88386ed07ca2cdaa17cbdb136a460aa16c2ed093550ae591909f166d47b63df91eca84f509c5bf494994e60fac4a453b58f7e4ed2a14d2510da6279c31754279ad62c3aa12c7c927ed28de1bb8a36a84703547d75421801e2552030c46900c1507e37389b8867718f419d8c12a83b2cc484f8b1c94074abc5014c6d823e31b4170541b97be266c39d8977054a1e2aa0cc157030d505e6778df2a82b2b941bc8aaea8230b040d7821a9cbb1f14a088e5ca827093c5f954118f8a391aa07c0bb02a15036599837315e1367e05c8d9ea8171f8493980b91445502655d85a316a9501e1b08cd8a80b09ac0d8540386e62aaa999cb8f16764ccc5935401828e052419653ff96b224645ae53fd8b4a2d3a9fdc1e924194fe616183d4a7ef0bec60953f594fe26ba9f9c8a91f3d369e3e08da6a7e32c6417d8aeaa7df04dc6f353ed95ca3b3457353eb92ee0ac43f453e9881a4b929f3c6f907da36f29f2cd0f108d4f8e3a584d10c712ece7758bb327b14f8604a809709194f7e2a48638a7bb38a43f053db9d5237ac15382b104554f6637c83f71b794f5e0f8874d12ed4f562988614a7a7207453e53d184c601aa85cc9b7107626bc62183f92172))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58c65898b8303e6336ab17c1dd00d558b60d583e09f8b140c3cd8fc51db558ae25c8593015e18b4b14c1b30645589e0e0866d0dda3e2ab12c68d0d322e0c5bc81c118bd131626284c91771588e601878b17ba09f410f92feac4318144854f0f87ea3c3ab0fcfb7017a1f7c714961d896a164aaa7c68f2a9d586e67f8d331b0d4ec6243848905a24ec25f5cc81212611845f550f9874a00fc87c824aac2b58546ce5619831e3772b0bcb8d16fe2f445c35615874a584e05e9186ac23160c035560f840e0ba41254c7d811e022c174824b18fa126ab06d49f16bd582e0e682010491435e1bc82ff21ad582640d8bbb1679581e63a9083188617dc670831312155806b008f3703aa2612b00d6012459581605f838b19220cbc1968623029e164ab01c39d1c4958066a18c29230b02fc1d19185021957fe2d08b5e97d30d8c0f98be91a3157f61969065017e0a6c03548bb83320a9413e81fd11760b7aafdc803165140e61fa82dd2072121a817c3f5087a3f7477b89c7119a236441d831b205e3f7aafcc371087a425cafbc8d91ded57d63f887f302f9423e21e908f254157ce0f4864c82af05640ab8342abe3095c36355ef8bd241ca612d2a1184a457264bc5f70dba325c67d436586ca2b02af6c1dd0c5157ae2be8dacabd33e7453855618eda5582af3c6851f39579645882569e0b05540958f04abc7265c3c955e18ae23512aefc6e90dd6212a4b0c00f12c1577656683811561576e7b28d44abb332cc1a055d7807a0b7c45f8930abab4abc5724c1f8c72307c95055d38bee2cc2ae8c8e7250941161019044ab9f06bc10950f9a1f206ac10d55cd97be3462ae5cb0306c22baaae4cb0d06c22bd2146c28d04dd478e16d86e30f152efe84982092b8e478c5df55c7841247daac5c0db2b15571678983c2ab8719d433b8aceab83080ca8855a1836a2e34ad08b72836b32340da8adcaaef55d45c68b730cde2d22abad5772aea2d2aabbc6692aed2e861b38ba0ab7f22340e255bd8e7625daaddc85307ee211aadcd583168a19bc5b755b787be21f2adace2b166156ce7c48b30ab6317dca1255658d225592ad7d589168a19d45be55ada3261ecaad5c03f02094636104918cab53081cad3c03f048d082e237820aab4b0e4c01f94daa6ff29c47bb8a6c85d70bac9bf55a3807e41caad0c67115b5567e5bb8edf15bd4b2e9658aeea2fb01648be52f396ee322c5c04b9d97362e7457b45098d3a14228a1d2f322862aaaacec57d0aca17cc07f84fcab371a0ca7555998ee605cc3fb4daf874a36ba616cc2d0f6555f657c85c916211b16abe8b1e8d871b0c362559789e6091a5fdcf0717f64012a9bcb890bee2dda965cb07259654daacacaf50cd22bbaac9caf315ea370c57c55918d220912749c1dd1d25563eac186630cca1c047ce8aceab1b3d2c1509138ab170e241a855898cba198c5a4558796560dcc574558583a618a2ac1c6570cc62d0aabdc65d2af556061b99568aaff0bbc126829b0f49496e007826524b60f4aabecaf107d62e02abdc675168955e65bb8af91fb22b7a361c7a70d8555de33a8b42aaeb19ac5ba5573971e19a45bb55719c6e1292ab7cb8f15be33fc59d541da4b249c4621897d2ade49bc6b68bf1283955be5c78b8920d22ddaab6cb8716ea1b945c9556b8cde19c4567556987ea1292ab3c20723ed5596103864caac740841ab556188de1fdaaafc36f15513f0e4d08fc2aabb350c56f52bd8f764af2aadcabb16aa16845a2555996b2555e2d08b48aaab26fc46b55539602168458155519e7a1b629f4c3a127d123561a188d523bd408e3b49022aa2b1364a8a554f84120e54aa6d0fb1b1947c658a8b2315962c8459391f115c9552e3b486d8aa930e8c5155547a4c6121aaa2c8d919b1550e661800e9a5b1ee469687e6aa832cec21e8b10aa7f15ac2b78648aa7b2e445bc866b169d54ee3eb86ed24d152bea5783daaa730b04162864aaa6f2d4c5838d5d157154d65af8afb1626357456254d3a9a62ddaa35d46b16b145a62be9168aa672e445708d8b16f10c564b3861b062a2302a98c2630e0e1b4aa95cb972a562c42a97cb490e622d1aa96cea116f154ae59d843d2a0d37a60338de8aa5340c43f455278bee1cc49de55258ad21594679552384be0f62a90cb3d1ce22b82a8fd51518fa2fac325551d85961dd29dec7c12779546e39887c10dba17dc9dec6bf277a2a4a019c033006a193a8b4c4d722d135565bb8b8f16222b7c6aa8af893830b744e0551995de0be458355178c9e19241648774aa2b193c87a8648aa2715a42b28648aa23192c2b6864ea92b51dca4a550fa9e22b0aa86c91901062b6a65cccb925bd542e2fe86c0aa13198467f5507972e2ddc5c78b3b15be02045c4550597062e4459e8b1315f62b841fa82dd03e6270286dcb81172e2e3c59d8b1115f2436c56f945f29960be446d866103e62f7c31d87a71a29540e3308a0ea5bf4b7c5994e4185f23902a80c57d0be553fea5a94c4a9fb07cc39b8d14a9f71ee43f589651b7953e681083daa71f38849b9843d271d2a0e3dc8a82a9ef2c7458f8b291646246459354f58dbe4daaa79c2631c221b5a61fc7b9187d527ea4f8b54a9e32aec55f8919157151f6a3e8b32a9df03ec2f954ed81221222a75c62d0536189a65cd2c9197153a658992e1161148be9178b4c9a87) (ReplayFast.packedGroup 6 0x1ce49ef8788ad2317d42fd81fcad1f18243bc953315c215343368d4492bf02344af4a5b94b62cbc6828b04ad1b20942578848ad171b4c2b486d6ad131b4c36c85390a315a1e7208c92ad0b1b7c16e8d8b0cda37dc6a7872d0e661e4c2dc864b1e7613ac0f48d0689271edc24984951b4941062329040ad070b74336822a98ab0e8c62a5623811a023c23b53918caa4e443789622ad032d245a68b4312322d12b3fc3d907a605cc23c567d87564092b3dc73713f559e6236846b001d530e40b94c3244b48949bb54c3a2b6528ca61567797062cf45898ae11ad62ca2b3ad2b1065a28bc0e8842aace709ac1ec44458e9a11143f45153a2a61b52b38c5ff121559b6043850989721422402c1cb100a4bb27accf59157d0b36007820d04e21da416652679566499a639d66d1582021c71c81d516961a0c639566dacda1a0c559566f82da17ca9b6c6290c4e07749b6566d810e2acc0ea8c72acd72b143988abcacd3473c3688fe30a2e003ab33c68522ed594eb298b608d9714e48a986caaccb3f2c504566394ae1f5222dc45b07a559863b38769001d597e22d800eacbb174c5ae565b8c9654443ba5659958a0db45895657961a59561b68abeaca719a45b342f187320bc420d96509fff1cc45c642f19c0214fc6ac83992ca6021c10181cd219606c417887210d9a192c34880431ffd0bc634582f1048947468e891caaca70e64b28c32b25cb07340434e018732389482392e499bb26bc4d68c751846380466e564fa2b626bc4d68c4318461f4c8c58b5c8d971b2c324564d8d161acc1018984abf3168c5af55d184121a2c35947618ec21d7c007545789d21e22a10cb5d25df168c56152d789ae382a90cc7b9188619c45db88311092264c37b93cf0e9e1f4c90bc5291a8948165c98d2d172947165b0866d15a546365be8b0d25ae2b6a8abcd1313b51ad64d68c23135e242435a50e786060c14414851102bd3fae01f807e9e1f06ac1094e4d83760014009831b0272393276ac7cb165d3b4e2378471231a003a751cea30da61b448ab806922a53a8e385870d22a6455c36c4d39805200ac66d8a349a2f1f9c15a87ea88a723e45db84530e7254225f2c69d0e3529de58989fb1605292e2e990111495269e34c8a070972415428185eb1a72164a4d2cad9072a2c2a4d1c77f091d2676238800e92bf023c23c47ed8fda257c3f5496187160cb24afc7c30e6e2d9a044d025217e23ca043c089010e256e042800e92b310448cd906a92ab09c4369494996861b745a349458ce2387a47ec6eb07f636f2143c31f063604e41438fea8aab32843a585550c7d23463d582fd05fe20a473c88570e9a18ea42fc72f2a1120fe4d68bc703e60dac4da8bdf0cca18ec3d583450682058c2ff863f1e7e31342cf80cd01a63ebc411883f1e690bde14b82f690b30dcc77b48058516091a352ca230fc101fe2c386a30a0100d60f987e91a2a273c3d5807e80671fa4734902c805f1f2c08c8183086a175406595d110bd009617d811b018e02c475f885911a1007617c95f8801f00744a4801d238a00d44af80330b42256c401880d103648144ce89a50d4a29dc0078945005e23f40128e19021202f405784ff14e51a9600794c289ff10f41ad82f91e1d00ce01a895f238a16844ad801d100648143da800f0066256440d89a5101a267485883a3075629dc5398ed503e610f41fa89c0806b1de400e800f006a00bc35287b509fe203425c880300663a8a352c779003a28ac50386a5134a20144078ea28d4b003c35294c313451a96007801d140e255451589590f6e1a9476a8961268e48124b0c803003925762e98d169293205ca2b401d801e2f940088ed3243200bc70c91c50b46256c545833d003a48142e9895d0f861f9c4e78c6f0f660d6490b8109017a29ca19ec0bb0322041200eced3001e2f948e285a312b600bc01a89a724323864091896109fa1ff44ce801d067a041200ec00f015e02f45399217003a1294ab483dd1292269422e83d492c3003c0088035005e386487384ab0972163c4aa810906b22eac7d689af12c231d487587fd25dd3eae2c18d5297cb3b4cb268fab1da6003c01a802f17ca269c6f8c58709f92f965f2895b0b4647125f2c9ef09564864007802f1c32163c4d3810906b2003c34a8955102237c44ce87b317ca25827d5ced3134e003c01a8faaa433003c01a802f0ca659444ac92191da6198c32e964ea43359444ac8653001e00d401788170022195432f94212432257a7d5c02f1f555946329800f0065593ea2b8fab12bd59360078035005e269c2c386890a01592e2cf80c49ab71f0c2e987371ab5592615c809f048536a62e08da8a2df158c2804e2da2de38b2b23c0410a0559164238f9108720be4181834703de4bfab21c50f0e861afa623cc470f6559063de8b04a89b3e2ca264a4b8fd61f9c6c2937b085e1cb46538a4aaba7463c70c52dda6e610f4ae9506d95fe41b45884eb187b20f4c0b990329c0b3ac470292dc9c4338845884e039c062e5ab1fcb6116d61b945b2563d94b62d42b1dcb05087a2cba98ac5a1163144c66c389cf11b20d1c8989314899307cc26487390c7d4c1639687f6a1ff433c982815c9f4f3e9c87f83d4ac73324c21e9545139d361e6c392dd0fd158de3e087c316c94b96972806aac6b456c460409b8dde026ab19c1e919b5)) (q (ReplayFast.packedGroup 6 0x145238ed1fb23f10d3638e84bb0b96150a008cb67069a2bd40088b0d10362cdcb348b7d1532296450a880317221f0c5ac85d32756273c46c880d13d62e3ab3acb8f0f7a2d9a1a6c34d0022530e5d48f02a04f46140354ba9817a2ea40434f039852409a008c34d2cd20e5c3db8f0315ea02f4b70801103aa2ea43554f0396b2206c4018b91069a2d24b348b7d09960c341cb87b70ca62cdc4068b8f16ce174ca6189cf139a26846218ced1bde2e1436d96751e061a6c98c54c3901a2cdc5c883972cd2530cb525675869a59a485886ab072e200c5c88b4916fa2d9c5ac84cb0ba6004482e8201085e33dc4ed80c31e4f3c9c4e754239e7a282c368434d903652944018adb2cd22df41a68b0d03e62cdc1b196d71532296450a8b9122ea508cafb947315e957deafb8f70a847285454c8b3715b60d345868b9122ea2dccb348b7d01061d3432d81f306c62d645b385f513b641ec4e78303060a23644d0834728463222a50c36305f25b6a1a6d67515b65b5c872834d15ea200c5b981c1166e0dbc1fa966916fa196c5c8944d0db6298c781c3972cd23c0a5e6c5b10b5e04b424f8bcc869b59a4b6b87cd2cea2d641cb8b672dc62b6c5be90e516e6196c4018b910ba6530c00889cd107a2e144e789a116fa5b940f4834d294225dab72cb7d139e27344b3883d170a09ac7818ccd999a06c2b71c39706a6017c0d596e1817a4ac2b3ad6752dbf200c5c85675adae2cdc59183e50f7e59a407096df16ce5b5c3e690e51646035c57a8c9116b20e8c59b85d3222616dc05e96750b2613e48c256df96462cdc21b8adb16fa2a6452c8b0d287a0c041b181f31a2a235c46c874b0e9a239c48183c51e0a1222781c08704d65a2c369877727463c0ab6ec7c32d0d59a6b6b92a790061f3440d8b910f7259f49538c292dba2bd41d18c57017a409c62a91851a5e2dcc61a92b101b659d42f781b31f6e164c54783dd0956282cb3492591da15b76b3e880310362e443dc8b3716b20c34b6e8b730d022d9c85885d32dbd4a9eb3e880310362e445ac868d2a9242c48ba92a68e9f01dc03c874ea54f4a9c4ed8b66adbb2cdcb3e8adb06de07044018b91061a4c645ac87b907ea2d9c2e996dd2dbf2c349538c92adbb18241cb90b10ca6513436d8a63010e083c135834f2d164e8ab6dc1c11bb53abe17c81c11d5d5b662b38bf4992b325418d4ddb9dee0fd46ed56d7901a2e3ab6ac17b2a3d5b4e40b86aa9da33b4430e5155a2aa2ab4571837115fd5b46573843d15f55b3e2be8500a92b206c74f4d3797760fd4a4a8d36aa2f1364a8b4ba987422ea2b66d6cb0ff2483e6fc920f17115b2eb1b8b8b0f8e2db261ccae705f230e2b64c2c704315b1e13581b10c425a2ab62c81716195b0e40194e898732b3461c8b34806b18c45738ac715f63aec21e8034ad83200c5c1502f85f20dbc81756bf85f210f463d562786de2ef41fa962713855af628292f4ad7751f459d56b9a6662e02aeac9011e414ce657a95d5158e4ce4577550faa1e2b12b5bc6f507ee3f32aafd6b51562557c55556b5ad6a0dd41b88accad6b2b9c1bd8ac6a8ef3ea41ed547195562b1406b8aaea41f1f1c5b5476d8ed61db40075155a8ee51c45734d318a1e34c2271c8db17be313446b8c750bea07cc8aa81c1241e138c76f56b3965e10dc58d56b193b62baab57c8cd038235847c596ad959619cc58b523f95b22b3c91f8ad09d7b3af457755f3897e57cab55c14507a95aa659482fb15f5328e6518b210f962d92826cb550ba62d8a5f1cbe316c12566208904d07b205044ac51d5a3de2bb48f78081087e11045188a710cda1b7467f87c1132e25f45f990690a1e2edc45591d5037e06dc12b56a78aa2095c458892700fa17649e451d58bee47527bacf75133152de34a94b6a6df2b643728ad485eb2b1c71b83591c6a0de440e880915c2035c56596a71552064c14584091a420d3c09183db035e4dba145c49b05ea0a2c1e942f585ea0d3ab53c46308ae2b8406b8acaad4b2e445918b6716b25a8e2e98eccad4307cc68a569f8e5a293ab4ecd111a3102e605c969c97d30b745f4569d87120cb238fc71f2bd95a6e2f0969a98af0e8c85f4c3b8cf20dec16e83e5086e315c61d569b8bc6003ab4cc56b2d2f05e40075695aa9a0e541c98ac52bf22e52aa6c2090d165532b04c38721f6472a8f0c39323c154864298723916e379a229cb29130a39145af84531a86073c56294890c522e5c36d83eb2a421edca5589c3074e2c4c46c8ce31679114e5948e4505f60c343918b9707d65a5436d84530c5a06cca9089c3119a25a418d55218faa2e5a229ce1102521c045c886db07d62b84722898505f62a945328a2109722d3c3db867906b2206cb048b3d138627144e382dd141e23344cd883b1c5a1e4c3968e6d091e54842bb8e3d02b210cc424845317055a56313862925ea2764a4bc9ef0ad21b4a391c7092912189c97a89d913de15a4391475b8d622de43ad89852d2a124ca4b8b9689272614b4a8b6d06b21ef42499554ad2b09ac313968b13de419aaaacb3d07ea1b6c3808e1117222eec4e3883b2a4210bc6d2814326b51d6e1ac8b791a860e541d38ac5167a2c4c4c28b5f04d6073c06694890c5206c45cb915b0db607a41fa955519b51d663ac875b001d05b60b7816d06ad5a4e76487d29cb71a4472d53df8caa) (ReplayFast.packedGroup 6 0x4614697806b09322034935517187163a14b8880bd22e2164a779c38b041e3bcab88d70d1d0945c6043858d2bee0cb41978d770fbe07448b8570d87165c4a95bce850b6e4adcb86838b2e22164c05e9713abee3bce1a78ef318115c46742881716464adcb86880d164e32443408b1d0dda1a3458b86532a9e2b2c40d8b15095612f49358ce91f6e06cc55790a118fe1872b86ce85256e553c565880d16324adc40d8b2726623a1440b8ae5162a2c8cb809627163a200c594970d163627ec396970fabee20cab86ce850d02206c58a970d155e0dc42db89cf119a58ac2d08b16ae1b4adc40d8b151d0a205c59197012cfa42c44068acb0d022c9cb138b1ca56f3a144fa8a7914722bf4406880310362c9c5948e05162a5c34572835b1dee236458d8b1919b2276c95b90312cfa2b2ab86ce85248f416456588031652206c58a880d164e205c591970113ea29e458c924709ba269c58e8f8f14962c6a923cb191d0a416458b8f03248d5c2e33c8d4483bf06ac0ef5709ae022c54b1396fa98b7176c62d549d8cc23f0e5eb87ab1a313a1640d949d1f86232c74297058d321c6a742c817164620345939701162a2c7c4018b290e6e3a1456586612e0a2b9450786f305ba5adc1b7933113ea29e458b8b1909962c6c2e9967b0b4234b44e789d50b762f9c41d88490b3a123c4419418ae0b52744018b29102e2c8c7428b1f134e2c5c6148b1b1632132c2e9967b0b42273c5578be718aa47c6061859c9f872c7ca4e88171646200c5948737101a2c9c58a8e8515960b743308b2123e24c444d38fc313314c5698a8aaeab9b1cdc33095cc9d0b5c1cb8283a115ca203459383a726625c0cb8483ab155e2c7c4018b1515fa2ca470287371d095c16a4e8b19140e2c5cb829246ae1352aca4e5707902e2c8aa4ecb1f10065274b7d5705963e5bec3e68817164e200c6a1944eab9b0dbc17c843d03e62f5c68a88db0f4e57329c5d38b17755c06b80970394ae2c9ab80ce330ffa2ca2b7fc20906ad5bf62ac82a910a55bee4068b269003200459456f983b2171a2c0c5812def075404356f58f161e3c33a803cade716dc2c94723826e1c8ab78c74d2dd521569e78a9b10a95bbe37883f103863d8c5e24d7d888235f2b76c73f2dd710fc3f44beb8d0a2fac85456e9913207f2b72ceb70c2e18540dd968cadb32c1c3348b0cad7f38449b64d03a18e340c9da56b985e23e72b57cdff0b561f4aafbc20f010d439e3d490e6979b005c5e653b186f64ec29c8c055272149c61ad95f69a6f0c3469b4cb98f7232e235ac7c10d6944c6199913091ab0be446a51f1a4e247c29d5c7e327553ee63d58fb8ad430d6cb5f53df8bea4f7ab31c21d2d5d48963f19224aae30c34ab854998bea5262271c67309c540e61b79038ac871ebc303559982ea566295ec661257911163e28444ab1f17f4b2152dd86664b72ac4d58f2b112fe63aa8bf8aaab1d9436855059c225a2a999cbaf0f66199456d5327a2b62e5ca2f95410fd13d5e38488cb16ba2e4c977870911962e4c7ab8e10997f02ec2e28cbe9eaf2d7405d85c50b2612e47ab4bb1807e2ec2742cbff0fd1232e40181490d3637841d394ab1a8659b474287090e021b6c304915b2466232c57d875b8eb65a92465c8cb15d62c0c5ac8b2d087a5ae2465c8cb0ba6296c57648cba756273462188cb0b422ba45dd8b2a91972aac5dd8ab08293232cb72881b0e021c243858e111006232c24986db290205249938b8128be4ccc699956ea64f1c043858e111006232c0a4881b0e12124c8ad8e850db64a3c99385d32a072bb406b8b1aa64f4cc494d89cd1886598a94dc7e7264e4a6a0a4c5c5010e04fc0a485f30b1215742b18bf4829309ac0a4814302420f4c2f291d32db105269ad96690ace4e8a09fc149027e59ca4c2c011157d124e4018e850926187c70886db0e122e5c57d898515c2456c40d85c5167a164c1fa836f015e0574aaa96a889271edc57d8709172e124cb5244538e122e5c34c8a070926114aa7ecad329fa2d8a465c81b0e12200c8ad8e850e021b6c46594812a0a3814b6895412a062b8459e836f2aaa2612a81c70910061b6c3808e8511965204a8295412da245d48ad93612c761cdca818acd15fe2cac0f98b2d1a7727ec2658d3aaa0b456c86d95052dd23a9c5998ae7159a2bfc17c835d2d415ba6a8296e9142a296454c8b7d00222bd456d8b0d2abe07ccafb56e9aa0a5ba45718ac916121cdc50756e9a9965ae401a8af0ad7337bc1fa89bd29f6308cb5c87e891973a144658e10aa8355045cb56d1ada22b8aa81c737087a540c56448cb8972281c46583acadcf04849ad56e5a1ca5b8e34c84b900823b6ab0dc0bb02093a164018e84ac0b299c5588acd06d22bfa7d1cb0316ba2d5458c8ad11f462cb2a3fc1d503613a16742870b28fe3842b01c5d3160610f4596547f817e171495486250b253a1670896031c221c2438096051c0a580405f86db0b8a269ca4d8593290251fc30f86250f6e395c1ac83dd2cc653ec4e189bd209a2364611961b13b63a1261dcb6715a62db455b8b1b165e30ec5a0561b96ce2b4c58d8b2f0e6e586ab5cc737209951fe5c0947f1a265ae2b6dd02311a536c67bd82d31b6108361068832ad4b114c57d5669a6b6474c5fa5629885e0f74a7d51fb87ba58a2469c00f0ece234a8fcc5b51e16))) (q (q (ReplayFast.packedGroup 6 0x34cc4fd46b794c61f34a6c80758f9a01d40add71d26ae373cb56815b00e6489c53187cd0f7245244d789b5135a310c5ef8c230d92194c3518ca12c7e4dbc18a8fcf0d6d1b266e796ad14c6161c8a489b7107626b461189b517be26bc3dc971d26ae056c03992270db61f34364936f2bf6464c42c8ca10d6e11040488deb091a1cb46eb46c9ae3a4d5c364837f26fa442a364c15b2e3a4d5c3dc9149135a308cb7889b517be26bc4be8073244e32ecb9287230cae2dc454692370dd637cc6d38d5708822164423971b1dea22a42a886c90c812166b8e93570f7245244d78c430f9a0fe43eb85bb2c7d1c8e10e815b2e3a4d5c3dc9149135a308cb7889b7107626d45ef8073244e5c945318779279a328442c84410e465c6c8858051008e0fe40c2952090b3056cb8e93570f7245244d68c232de226dc41d8cbb2e4a298c3bc93e121724224424971b11720244b9547239c42087439192b72e3a373cb569187271d1c8e8a489ad18465c749ab89b517be1ee4039922702b632849e696f1136e20ec4d78c4318de32ecb928a630ef20fd4664948b10b21104b8d885300a21c8a710d149135a308c637971d26ae056c3e68393073e38849c792b719aa4e6a9becdcf2d5a5c749ab87cd06b20d9c1b98e21256e461e01f960b010d45268a480732326194c6e796ad14c61b6c06285a30b0e442c01f8de31db641cc70384b50b1615b42f987a503224df28a4d71d26ae373cb5687cd0f660d64afd837f06e6442c95b803f017a04268c38108856718f41598638a1ef1104a764dcf8f9a5c7cab6490787123ed235bc073244e056c9e68cbb2e4a5c6cb81920716e1191e2dd8dce82b75c8c039c7cd2e421f3403980759c06201c5314073ae3a4d5c3e686b71c420d9c53186db0f724e3c03990b92542452432996ad0b0e5bec03a872d0f4a0b3c09a88ff18465c9a03ac3f91bd62a0c4ea8137120d01ceb8e86b7271e4d5c3e68e212e52273c4ea8c6f10764a8432991492d5a01cc03a85a32df501d603b8a630b0e32ecb8e93570f9a1adc710836727c25c94844884911061b6c8858187091a477c16782d1256e1e949b7839f1bc6191c87b407394c601d40a9876100f201ccb8e93570d6e4e3c3e68e2106ce5ca44ea883b27c2273c63792a10ca6273448487b90db6161c3d282cf22e21234243815b1e0a1f442d8963e80eb32ecb8e93570d6e4e3c3e68e2106ce5ca44ea883b27c25c9484488491172220c4e78c6f139a24243dc8a630ef25c6c03a96fb0b46176c0c3848d09120b843e88e8f16e258fc69885aeae570b842465729ae3a1adc9c787cd2df65c9e4ed963eaadb4524ab646b78d6e5beab92c6f70dd22dc296bc68b0412193235bca63102e1ada8a4c59f2df51ade3e6956d0b3e298cb5686b719e31d7c96b46b7ad5a33c4b93972907120e3c35b8ded9b06021a35bc7cd14c6205cab685872e4a1a2436d8ded08ce1ada6f6c7612292003a35bcca3085e4d5c95b83f50f9a57ec9b7818d02f611c42f98e030b6e37b46238a83137a19c44728b71163a1adc9da572999e257dc1a9572794c6442cb7d87cd2e5133c6b7d87cd14c61a2467884d72e4e442cb94c5a329b15c9e06d9543006133c6531868919e200c22bfc57f0a015c96b7d8a630f9a1b6cab283952ada0e4c2d1910aaacb08248c786891b1a42740bb800f0ec20af4a6d956509ee1e92901c04324055c8e5b786e516f55c86ab6971f902e298ab8ec81d14c558861819620ae375c245b886f929c15c2637586e529bd5c1e20b9047096a5c52b81c6e50df22a5442a8b7aadf72d5c3728b52ad5b2d1c3728b42abf757ec40e9258acc7117c230800eabf74964b318adf2bf62ceab31d36f2cc62cc41be9315a62a55b2b31d36f24b21b9459a95fb86fa536640b956ca62b205c92c52b7a9b22bba885cabd0dca2ae281ec8470136070c30e4ca199421d2c81e4fc5a1f60d3a7a6c36105f20592752c43d10b13a162558801815e164a18ac5d908821faa189c5f518ea310c4858c5f06261f520f0ce85062a1a047a68aaf03c22b9440d8b1506e24adc401880d16522c9c7ee93311386233440084b92c5630beacd916090033d3498a431590362c547a68aaf03c22b9474289f514f228e418a880d164e200caa78b2915fa007458c4315963a3d340f0881b1d0a442c18a83ad14562034565881b162a3d3455781e115ca2c9c40089c313ea29e451c8ea4862b07848858f4d00822b2c5728b1d155e206c58a8371062a07a461788a72d065c1a752cb172d5a3a92617c1e115962c7440d89c71002202cb7d4315862a271c406880190362c540f08ae5256e2c9cafd8fdd10022c8a18ac1e115ca3d34557881b162a0dc495b8e85185e203459397032bf64cc459183231ec61a1c3598b210dca1f644e19663062a12ac7e2502f874e40927a6c1e11d0a59f481783971e9a42fc40d96fb95ca2c745919709159557ee59397032c4d491e0d98f36a05f206c58a8afd1d0a59f456581e115ca5bec95b89f514f228e481795fa83c33a140f09246ae33552478157179a6633fa98ad315162d077619481dd0c4a5c568b08592ae275bdc314571180721a048508d07036607a431488330db61cb461f517188763bce0c1848c83c345c42c78e8509320e2c197832d0532416485f8ef303c112661c58a2b2cfa5b847db8c290532) (ReplayFast.packedGroup 6 0x1b7c6a887d50b7616e41fb8e9f10922f9c5db85d50b3920ce11a88030e5a044c3bd956d17161cd439991391cb6206c59e860315f61edc1d18ac518562b8416e835916be0ccc65989031332270c7c9917b0c9607a441988d711b631d462696850b422de44d38b4ea2f7200c5b64cb390061edc1d18ac518562b8446c8cb31065180e4018b5f0f9a2a945108a6526ba0be41ad89c311b240ac5db96350c061814325882503d252b272dc81b100608d458991392ada044c39696cd1cb6324457d4e5b90062c4c3e6917b1cb640e495b517b90062d7c5a790b1245544e611a880321a320345cb50399a3a452a74fc903138645c4add87d49cb33b4c8e54d1d897243440434cb78c5a06ac73a4c3d87521eda419cb5f28862c4a3bdd6df046b08d4b6b825da92a08d45ac82350fc611ec12e8eb9022632448ba8b0d25921edc1ac89850e5a03349b185d313b6273c46c8be7068e57cc2ce425d846a261454c8a1514b2044c3db825d072a2c3400e8b5884bb11ec11a811325921edc1fa830d00221cb41d6970f290508d696481132d9a1cc44068b89046a1edcb3e83a915b21dec74f962704ba3a823bdc7e3022632dc75c425d846a044c40d8e9f0e6220345c48a951422295496487e30e5a315c41990b11d7207a4585937324e108d639887e32cd620345c48a951422295408996cd10363a7c3db8359046a097475c9393138e20ec3bd89a5087a13fc68e80e323bd1dee39e873f0e62295454a880d17121f8cb35811310363a7c3db835904ba3ae411a9393138e20ec41c884d10f20fd44e188cd1d7e26f447696cd05ba40e47908f930fca04742d8936284bb044c964873110363a7c3db83a115b20b741c58b0b26e608d41ac87e32cd620345c4872d2d9a192c0f4825d24b254b43e9866d1386271c45088d91076341c1a380e709190976398811325921edc1c583a115b2206c9b9823506b23a7c3f1966b101a2e24b6689a72e2654bc36d86792e2230f43e9423582261cc43db835910363a7c3f1966b101a2e2439e873f2d9a08d41c583a116164dcc56c82dd0ef6240447f8c431846097489c8e5907ee1bd46de513982520fe46de926f0db64db272cca9514225ad476b477ba2723e4c8b894e104bb16e45b2423582261cc43db835910363a7c3f1966b101a2e2454a8a1114aa1cf439f8eb907ea08d44e189c7119a20ec75f877b26c616e441c85bb29c2300403e8bb7227222c421e8437134a45ec0de800904ba0a2241cc4410306477a3bdc77f0de61bd44d18f930306538211ac731101a2e241fa92c902261cb4b668def24de1b6c3be877b1cb23ce454f84bf106618a4a9784ab046a06cc56c90a1007220e29b1cb670e622d924a4cb49168e2b3c5a1894916022ba42fb8eae9fdb032c7f64f9796de2dc43978b728227203440d956d0d021a3ca9c86531006044c9b18f971d3e2cf27cbd5391f2e3ede5a4946313093e5eab68681100654b432995390d1e044c92c96cd0e622b8495b8eb91f2e200cb058b4e9f2f200c5a78ce107ba3edc9b24113900654b492c96cd170a2e2456c8b65166a2e2cb1382dd0e7a1cfc57981131a9636f49ec85bb0b720f74a708b5708823edc6be966b13aa0dec0c18f9682272e14b66880317162d1c4e189c5137a259c4cd8c2311da35142bb96ad0c2a18740df81130b765ad618a94e0822717e454a8a1114aa0c54a708831176e24a475b8515022616cab56c4e9168d582e2fb89c3138a259c4cd861509d23512affd2db170557ee0998e7eaadb55b4afd92c92d8157ee40192daaadb4b24b6f539ba7360e2c57a55398d1a4b24b6f868d259254e44018b8aaa731a34964872f2d815486aff8b4ea8bf517c5c054ed8176164aa6cc6091c36195cb268b82a9971f043989068a90b2d242cf8b8c998b1a4466242d1873620da019c36f05a210fc3a48032981f0c54429900d181d520e4068b8f16ce2e145b996cd130a206c59b837110062e4467089c3137a23346118ebf062a23b461185f7284a2e4454c8a1514b237945ac85d313b627ec68b8747176e057c2888824a8c716845ac53cd9dfe3e9a9cdc80303c22cdc54c8a1514b226141ac8b91086e035c77b839511b22c349918b58a71f02dc0029482a70b17442ea8856a6fb59ec6888c84a6df14542d753578d2232029a3c7e313b6174c70294a323914d0e3e1873d0bae24da99cc1b31dbd449ea9c91270f494b063fe8af8a22f445c97c8af6a22f0eb488b8aeb155628ac2d08ae8a22f2b1c5718af1075a2b9c99c92c115de1edc34f8af5268e445a960d2c115554ce65558a0725832ba42d08aeaa57b168c062403595e22b1c3f18af50cc200d20ecc1d9048d4ade5cb8b3d16f22e44b138ae0a46f2e4485ecb97167a2de458990bd15c1461e8ad9638806b2b9c5788ae3299600d286dd54121b5452609183da93ff27fc876511b8dbe4af2885c73b29093f3e1ee83eb07a6078277ac2cb258139c6376909e9c430dec7384dd7968e370c5a44dcfa8c62aac1b48ae299774c640f087e325264d0c3768cbb1036280a65dc1e126324d0c06b8aeb158e19b45388a310f8a26f44e38c2311ca20ec7bd881b14c64cc499c843705ba35f439e84870916214c5db96b51e0a4e1444088ab078a0f1c0c380512235298e06b8ae690b33f8c043906704d654949d1800f2426360a391ccff0d93)) (q (ReplayFast.packedGroup 6 0x580e40b8a9cabe72a144ed8a88ab77200c552556da92e54e640d8a9ca92f012c023806f00e20124036949729be025c04a8c7718860fac863953914fa0dcc667848f0c2637166e28902aa73012c023806f00e20124036949729be310c86395338dda207454c54ad8b3e2a02a4bca891886431c36d9495295a0dcca4b8a7ca95b2a5ca54c4b92905525e54c809700e201bc036804b008e0264024837706c229b453a8be5150219d45f58e7f10122a9439b86c91509525690494839502167c54240f18c1e03c2249c4b90b2616dc249862ea8c75bcc66454538b76311a9ebc9ab15c20ddc5ca5365983a1e4a9a6c62729d61c9a9a0c5fb060e304a99fc891038d4cbe2fb884f109622c4414849f20d21b1c39a8256a56f5b2c60950378dda40da91bd341265e0d42916d66313c145ee14c814b00d5141e2fc811b1c9e3adc2838bb6a2e310f44ed516f8fce43443f45081a7ae1d3421f9080a2d358345f1904d0ba644e648c8b6aa1ab2afc59b8b0d19c62d62868d6032c7542f62c184b70a0541562b6916e9ccf2b3457f8b331d4e399a7d4d34d0da13cdea44870913b2189c4ffd4970dad26ae0c087d9902e2e42249c6db0fb106063bc823503022de44068b9710362cf44d58afb07ea2b841b7808705ba3a7c24989ff036627640d58f372d524cfcb528c7b0f6a229279bd0670da615a43bb82cb1b723ea49ad4e9f95f62de4340875b217d27fe0438779046a06045bc862f097627fc1358cb293ff06045bc8779046a18bc25d86290f6a1a04043881b101a4cfc6598267035e0d3c1a9817708ed26ae043818116f226ac0ea86290c5e1ed42c791aa93571de411a818116f258047084885810e09ac659968b13fd180e4428186830343444d581e103021de430187cd0c12206c95b923715f6324435584992e1926ae3bc8609046a26ac79b82350f9a182474f808700ce0194135872b196526ae3e681810ef22e0c355905515f6206c4d5505583023244781922c9e6f1d9c3968779046a06045a78ae10cf2180c40d8087167a09ac16e90f107ba20cc7584e5b84d6021a301c7cd22b5114e9968b82830320348ad88171722114c5bc880d172e1bb440d8b3d1cb62e0c570865b09ba28840c08bdb18ea27144cb968f2bb5060672d8b8308a6205c406881b13562bec57084dd16f22e5c5c886ed0cb617d462f8eeb0c2a06cc25581810faa0f7419587b520aa3b6a0c0cae117222cf416e8b970dda2e0c32d8aa5144229944e289c7133620ec30187932d1e1cec293803d125a24bc429884903020fe4247835906f60cbc05e8ac49d3f021c653914d1ceb021c1358a4f2ce526ae5708b3d06de2e445bc8b97256e1bb41fa87a91355396e2298817101a396c40d915b256d396e40b8b9115c22de4336868d101a2e5c11a8afb1036324459e90bd05ba07848ad808704d60b1c1ee840f2d3e43c2229c453134e2bea229c817046a114cb824cb38da61b5c2b485189873200c617c80d22b527fe6f4883291b7174c69646c98d921e42163c3d31d6259fc163864a90670f4c2338465001d12a6047808b0bc9083611a80110226439434c881b041a2cecaa08b89134e281c25c8a9315f20eac4ea8adf21b620ec79c90390c5a45a479084a8841b206c11a811321ca5b344d38a07075608345858b3526e62bcca948ad8841b281c1d589a70022206c08990e5041a2c1457f8ae326ba26f46118a76841b1b7c25c89a7046a044c34c96cd1066035c0f0883d0e3639d431694ff035a30e4b3f8eb1041a2cca41ec43d26ba259454948338972269c11a81130d325b34573803522463ce481c862d22d212a60f094ff2a3a435211ac80d09522bec5cb8b8b046a270c46689672d9a20cc5a7881b167a0fd441e8e8316260be486e81b31e6e236a41ecb971722206c59e83f515c24adcb12911b06de12e4b158c2f170520ce40d8b5f17222e2c11a89c3134243b45c184a915f62e5c36f89c51336044c4198ae12a9e2c4c17c883d11b72de42fb9634907b2b845af8d43245520ce5c886790c051deea548b12895308d44e2899b17162e4408984a915c220cc5bc86dd0cda1dea419c113171608d44e2899b09522b844d38b4f101a2e4433c8b970dbe1dee40d8603972233fc59e44a9971608d45c889c3134241645af8b8321da319c5a74235895208d44068b9717162de42fb81131036180c63383a120b22d3ca9e883d17062d7c4b78caa8c0720345cb8b3d172208d45c58dc307ee5b345bc86dd0fa604f425485f7154a2884532811315c254cc3368999132e259c4be883d21064f545f8838b036e211c76b85111626208c18288c0895320345cb8b8b09522e4211ac80d17162e445cb823509532bec9ae9452846b2e2c5c88b970dbe044cb0089a7169e206c59e949b15c208d433c8cff0d0242fc62b8999133e4db46488359158a228441d81dd162600e4866862d1a0e078425d81e90e4e4d9c0434235934e2d3c5c88b830cbe2e5c40d8b3d17162b844ff8b5e818f032c0638bb8822708d4ab696cd0e5a044c3bd880317161cd439991391cb6206c59e860315f620cc8bd8303060a1eac5af87b707462b140668c2b15c20b741ac86df154a288453286490c9612fc0f488db138627144e388a117ce260441d859d0b4245c47c99385169e2edc41490390a2212a4a9686c72d1a09dcb4148db819a) (ReplayFast.packedGroup 6 0x1ae62458b830db6181e2fa84cb135608745108a65101a206c5cb8b3d06262eec1fa896f1386510464489672c6a379430a82f905fe12b455142f796be30e436d89ab2cfa1a3caa7902520b2408c40d880d158a010c589835915f62cf417b8b97019a0be45dd8d37138606cc46c9633048d122e5bc8817046a384446596011d3d09ee3ec8a9707922e543038c7707d60bec9eb831d04f62b847448a3714ca0064079848b18861efc86387d70a6204ec6a08fba8c0f087430388688c1f20745c84607952e03cc1e48b910fb22e5463b8c430f7e0fac18687d71b92207498743c98d72183c62187bf07d60f243eb8c77061a38dc30388e28d73183c62187bf07d60f243eb8c77043a21a46e485bb06e62cba307cc430fb20f2486387bf07d61f5c298827b050a0064079848b11ce2ce421b93b5190e04c442789871c8e0a1430786b90df5350613d80191886431c3df83eb0fae14c4142848b21de3b5a1e4c81d008a0f240798b6691c73724434c7bf05f6122c13d801918860fac3eb90c70a625a12303c27b1886431c14287bf07d61f5c298801901e6122c63b8a3706ee37243038fba879309ec00c90b284f731dc17d83eb0642005c6b080f30916239c62187bf218e1f5c298813b1ca2182413d882f1f7621b4434837912161ae41e480a5016d21a624580f318861efc1f587d7218e14c463b82fb0642005c7288609027609ec7dd8a970fb2239c5ca88e3161e242c221886891c70bec3ec848b01e6310c3df83eb0fae431c2988c770642005c7288609027609ec7dd96250c621b6c9108d6106b2350459c88e315820dd456e90e91e72480a6a0ca970fb22e5424580f318861efc1f587d7218e14c463b82fb0642005c7288609027609ec7dd86db244235841ac843706de51ec56e8b7f21d21a5cab283e091c703841998a970fb22e5462187bf07d61f5c863853118ee0bec19080170276122c13d884911c603cc72886091f7635841c186079886431c3ec88e70f7e0bec485860710d31ae49da427b98ee0bec1f587bf11ce39449108d6106b20c3413d8377199e0d8417a8d41103a2bfa13dcc7705f60fac19087bf11ce310c863827b0792029477787d70276358454b87d9172a110c21b930b016e21a4471860707054c2e6218e510fb20bec4738eef152e2e542218b0f18ee0fac3df8d6106b20dd46a08adc9ca331dc17d83eb0642310c3df87d70276431c29880171ac21f64245890b1ca20de40588a5d16ea3f549f24e518f7e0bec4858c43218e1adc3588c7707d60c843eb813b0a62488400b8d6101e61f6424588e7061a4c2c5ba8a4d1f760ddc962827b05ea57441e48b6f014a18042ff8e50a617310c3df83eb0fae04ec8638531002e122c47382fb1a1e582a910c0f307d631dc6b087d9171a0de455f8ccf166e0bec1908a97076e0c34a3080af06b2064c5ac8ddd0fb203cca424d41810e073cab6922081e7122c4738c7718861efc1f582fb218e1f5c6e18f490a6235042dd930b1ac20c8400b882f109e21b445880f3271d4c2e6a088e718860fac3ec8a970ef2370c3df8f490fae431c298848b0b76006442788b1112220bc43681b30dda31dc17d890b01e2087402293d716f20c74057938f092638e45a74d4198861efc1f587d7218e14c47a4848b18ee5a94b4780191a820ddc9854d41ad4a5a3c62190c70dda1efc1f587d71e92370c4738d40ad4b1f645b44d419a8204c48bc96a5033640fc4564d418032310c86387bf07d635043eb568f98861efc1f587d7218e14c47a48dc30916239c63b82fb1ac20c841bc80170276582e417884f10da22c49c750b398861efc1f587d70b76431c6a0c53109160becb424a9798ee0bec621880710122a5c6a08c0b0f7e0fac3eb8dc90916431c2988c07050a015c4c48ed72166296459b90ef2c161bea859cc430f7e0fac40388090fae31dc54b8d411b92122c17d8c0b218e14c46038285109e22c4448882f10da0c7405781b311ce370c376938f1216169407780f12d1e42cc51d56a58f7e0fac17d83c522f20ab435e568f9662124c5954d41a18e1b6c18683731c6e2cdc3768b3117ca3dba54bd68f18861efc1f588070fb220243eb90c70a6228645b485bb09162e347a48b390dda2dd442788b1105e21b49ae88e718ee0bec18e8a97271e12e46a08b4aad1f1f644048b3918861efc1f588070fae2da42dd90c70a62122c50c8b8d1e92213c458882f10da4d744738c7705f63d9c1b8938f06425a168e6890aa1df310c3df83eb218e1f5c298848b0f7e0fac17d890b0f7e181437590ee9773297450c8bb8ac4b3da45bf50ef91ce43bc35c8e4f0791582e63b87bf07d60bec1b98fb112151f6640187d8a39b0a148e680f08fb3250c99f8c4316f2431c37687d8abe754fcb6a556d849e06bc45283c2928731dc621956d0f6e0d648638943180d55b699f869b100626aa99fc81b267d27fe12789fea67f205c99f8c7718862cdc86386ed0db62cc4ab683591bc2035aab6c30d180e06cc314869b14c5525e1868dcf15920d7c5544e478f7e391a99fc817188637bc7ee853111ce10dc643813105f63bbc24583eb0f7e31dc9da933f002e212c435884f1122029405b8371180e0114078890aa67f0c74190836f06e200640cd8985109e2ef499f448b87d6025404b9497153a55b453e95bb086e122c47f8c232be5)))) (q (q (q (ReplayFast.packedGroup 6 0x3a4454c4089843a02240f1822729ca2a7438f8a8118521694534839b1547064c697471f953a2a1467b85a314d20e6cb838fb4844f022453e8d41153a0df41138a8d0e3e2a643808e9103663a2433d920915011c7e04b80990cee34dc51d81b3136a18a44cd8c9a844f350454e8a7d0e3e2a8404b8099013a19c44da899b1546089c54c4aa3812e29f46a08a9d06fa024c3388089154602726a0c1e30112205c54c89691a8219b433c8a8d134e2a026a0c817153229f438f8aa11a82522c9f083dd07ca10bc53c845b9b4a021a0f1c71f1542025c038806f00da012c02380990092116c54c81e329be1bb433687930e3e2a84538845b15320124025806d00de01c402381e329be070433686ed0112025c049899911423e647bb822d14fa0d641ae81e914ea5444723d663069d20669b28a3a83c7116c54c8a71011220640f18a9d153f0ddc33b8a3b196e26d40f4899b1c8e192a0f1c45b1532078c38f8aa114e2022404b8099153e18a439687650db6456c3c7899718862eec1f34cb7812e024c1bb8f8c953f078c04486290d961b6240cc089153e20643254a9f83c602243668628903306bc043445b83c6116c74a8a8c88b729c438f8aa101121acc0f4881908b629f41fa8cb688b7022435981e9103231344da8a9f08b532de626890506de522a54fc3771d1d20660e08097012608a41b7837714fa116e40c8a9c83c729c4044821d00e201bc036804b008e01240d989d9153e537c0f181e7299206ac034829b08b62a643aa91530c99116e38f8aa10112025c04c86ed0cda42cc54e864b2a221cb43b4878d001e26644cb8f990fb229f422d8a78953f08744ec81b30e3e2a845388089012e024c04a8a9f14fa0fd41b78cb7153242cc2478a9d1206240445088cd0fb208a486f8a7903d229d432595110c9e20cc6b89476996f1c0479b4a9f843a276404490c1153e3c6c54c4a9f94e208744ec90c103661c7c5508089012e02648598a9d153e32dc36d864b2a221cb43b28769046a003c3c7899718861f646de8a7907ba116a860c6250da61b5c3b389eea1670ddc69b4f378eaa1b4a69bc6771a6e28ea744c7b31a6f305c755471f9a6e2a3404487091d121c7c8da94890e3e1c2431392f50a6a171c9ee4e89843a022469b8f37151934de69b86429a83022404b809312062414450899b1a8134de69b8dcb902a29f269bcd37153219b4044809701260df45d589b5133631346a0cf7d218208c269bc80b153a19c44098a7d06fa022404b80930f662a8e4da8c4d046202e60f486b28113022405c8643901a2a7205cc0891a6e0d64551821d06fa0e041b5837714fa29a453a8a71083645b41958d2111e657dc61c864322c902265508d370092012c036806f00e2011c55194df01122a741be838106d60ddc53e8a6914ea29c4a998809154a1ee43298097013202e44e2899b0f26372c54c40b98faa0f7448340898092012c036806f00e2011c55194df1a6e194c04b80990d0e2a643768793132e310c044881b14e20dbc53e4089900608d43dc87d507ba0d6440d8a7d06f60d8c84f8a6914ea29e467480b9011235ea69bc049009601b40378071008e2a8ca6f8653012e025404c8d37153a1a1c54c8d41101a2a84376881b100629f411a87930f7226644cb899f1142310c41d8eab0faa12340d983dd087a33a453a4d41843a34dc54e868715320124025806d00de01c40238aa329be194c9bf88a113323504728c80d1541391e3968f7c9a83025c04c82269a6f35044da8c4d1a6d372e34494829a830124025806d00de01c40238aa31d1e537a69bc049009601b40378071008e2a8ca6f8653043a4dfc75581b31a6e0cc419783dd2c962a043448a991a8229f41cd8dc9a57a29a26a0cbab18d6522a69bc653154608749bf8d23950a33de2d180bd14d1321e3419482987319448e7835295471a0c54086812c962a7254bd4b3010d28de3f487e702ce176c4d58bb7151227ec54249ab949227ec52245db8bb6175c5a84957a0b60b7a434cb9724ee4bca3ffd4d90cd22e423bdc27b06ee348a3adc39912ad181e30385bb0b72213a303c7d70fa60fe437b884e846b26ac11a881b167a20345cb860707ea0c3410e8a2114ca205c7418b91162659b417c835b16f21bb4a528ac5185e2eec0ae89c3016223645af9535019a58d421c83451d6e1ae644a96908c0f26ac11a8c6715f5122e31482f7839e021a11ac81b167a20345cb8817046a30e45c889ab091630ac3db8afb05ee2ef43ad8b7885ef26ac24587b7072a2c4c6158afb10362cf44068b97102e08d417b89c3119a437c0d98629101a2e5c4d5848b0f6e0eac5628c2b15f60d641ca8b1305f2270c4668dcb10362cf41fa8ebf21be27144cd88d912ce205c61c8b91043a28845328aa516f254f437681c32dca2d7c7f78895019a1decb488cda891720345cb881718722e445a789ab0ca61a6c3478b7917061bb45af860715f6122c4e1952112ce2b1462f80bd03664322245c81717221bb44d587d507ba1ffc04342f798720bdc4d58b4f1722122c304953d16be1ae457d83a1170617d426586db10d22c4c4068b9711c6301464485a103d22b14b098cf691c7258c4de86170faa06cc1ee923490d3122c2fa86090db626ac4348301165220349f4945b0e5614fc2c980bd245521a660989630c2e16840d990cb1589) (ReplayFast.packedGroup 6 0x251620d8669175630747be49418cd21b747d041e3811229b40f18a910d22192a405c04900e2012c037804700da022453681e315221a4435994e1100e2a9440e8a7d1862089c53a841b087a4f847348a9283c725a40448a6d03c61a8c53e89410836118c48188ff11b231bc61187b308aa195c546822714ea0224536843d19aa37ac54a86330e023dc4af44463844e29d420d8097012a123421e845483c729f420d808914da025c04c8a990cba118c5508baf136a26dc4cd883b0f26078c36d86ed128a29c2231c65d044e29d4405843d08c525a620d80970132207454c865d175e26d44cd87910e6e20245524945951a1a747ce48a783b60caa405c22714ea106c405489f90222a62405d2a118d64f82113c22714fa106c0448a6d150a168c5348393010e080482e842f27c2240c63787b30ca6202c87d8a909017194c0448a6d150a168c534859f150200fc1138a7d101629c432b9183151a32a454c414d83260e3434e8d9d007e3774a4780db217a01ac0a5814d18fa003c2be8e2f27412066b368a80844f0224536838d150a168c2cf8a691502064c01f8d9d1bba02ec1134813870e1a748bb480b9b92022438f8a6c88370224536841b14fa0dfc1b98a6914e21c7e97290ca88372a141ac808914da168c2cf8a691502585401f81931b3a29c40868361017629d4113c2270062080420d806b1b52160c7d585030d22381a20dc2ed25e1089e25a806b00620bb410092f08113089c54e808906ee0dac1be838114e229d453e8a69150a167c67b8a8101275c1c483408981121c7c5344089844e2a7420d806d00de012403880470096022473f86650f66024c04a8097136e20ec24693d2812701b4037804900e2011c02580891cfe025c0498227153a199420d881115421ecc4da8c4d046207cc53a81e9136e20ec9e9842f03c629c41c4834e8e3f089c54e85a31509106e20d806d00de012403880470096022473f8227153a199410e8a990e6e3df44cc8c6f2665150633287b28837106c54c8455900e2a9220dcaa500da01bc0248071008e012c0448e7f044e2a7433280970132118c550845514e20ddc65b877b08362ebc0f481f314f22a544da8a7508d2266c3c8879306ae1cb436d86d30da244fc13485672d2d1156552830d08aa202453e4455844e2a742318aa100da01bc0248071008e012c0448e7f0cca025c049809501320df45d78e89136a26dc4cd8c4d10763514118948b091a1bb40f681f307ca072422a88f71115118e3fe8aa4865331344da9332844f205c54c806d00de012403880470096022473f8661150a025c04c8803154a356c54441e387ea522a044c04900e2012c037804700da0224a7080970132078c0d9822729be17dc1948a9d0ce2118c54c86dd178a31d4af1446388c62a841138329153a078c0d98049009601b40378071008e537c3388e8906fa204c53e44638092012c036806f00e2011c11394df06522a7433881e303660224a7080970126420c4b1896b1846229c755822d06b20dac1be81e914ea29f41a7871f085e118c5428aa52016167c54c918f15010ca60448049009601b40378071008e089ca6f81e303660ca42a0866d0f1b205c54c4541809201c4025806f008e01b4a70809701323aac44f88a118ea26648418aa110162a6408986dd0f190ca60248071009601bc023806d0112538411394df0bee078c0d98097013225a432986871532044c36e8f750f19089e0f181b30112089c5408541153a1a0440c8a99022619e419489691d552066b018541844e2a0433d81e303663a241bb96f714e1089e11386831a3a193a194d4751ef9089e1138a99150a1a0c0f18089012e026425c8f3929d61b6c2a08819153a044c515903906b2164c043878f06522a240d68999132a29c44668c232c5627ec55287f90fe63f3c55048199e721b6c1138a9909ae078c0d98097013219dc38f88a113321e4a38fc09701263aac116835906d60df40f48a751c8e29f2113c2272c050f9e34190390f2a3ce2113ca851e721c5c2d18cbf14d1078e0248071009601bc023806d011253840f18a71044e2a741f38aa110321c7c546481986ee0704338894518fe3aaa38fc04900e2012c037804700da0224a708227153a078c538837707ce2a8420d8a990cfe18b411394a91539106e04b80990cee1b7c40c43e7844e2a740f18a7106ee1c7c329841b15320124038804b00de011c036808929c2321c1f3471f953e2a6420dc377009201c4025806f008e01b478894df038219c474443e780e201bc036804b008e0124a6f8f7718fe3e22113ce5103c629c40248071009601bc023806d0112538411396cd07ce0fd41b7839d93e6522a113c07100de01b402580470db65c24340862883c702240f18a9d08360cbc1988359073a0f7453e948b120a266c40b82271531106e0f18a9d017a29a440d8089102e2a64113899f107629f41bd948b27c20f746748a75087a56ea113c04900e2012c037804700da53843bc8113012e02643c78f7d0db61b7432986291519078e0f183591a460cba0f1cd230f5e025c0f186530cee19c433d8a99151a2a0463990610c5252dc1cd83890db61c4c9548a7d14ea2a847168a7883c702240f18aa106620f7420d8a7d1b8a522a0f1c04900e2012c037804700da53843dd87b3135e310c19883dd19c21f546e18a8d0db6)) (q (ReplayFast.packedGroup 6 0xd9c0c08a51005200b406280870e3e080c5248a311a72237446f88c3136e16742cf85d314822994451966d14b22eac526439d845a29741ce837d06e60dfc5168a310e3e28a21cec18114a2021c107822d14ba03141ce8a6508f600ac013859f0b46290451488a314b2125c51686430cee3ce48a58d070db61cb4450899919fd125e348803f072646fa1ceca45045a29741ce8a2d06fa0604528859f0b46290451484970e5a190c34190388c8708b452e802b004e29347478671136a31347bf822f146206ccb704497845a29741be8497149a3a3c4d68c231355125e1168a5d0b4628a42cf8a410302294479c8cbf0db61c5c5248a590cee1c8a1cec39d08c729041168a5d0b3e29121cec18114a20824348839d09ae106c514839321f648da20dca45045a168c52e439d830229443488bac845b125c773841b146a22740c08a51045a29040158027100620345328a61073a28c4aa4881718ce299c52c8a2d1a0e269c3368a4c873b008c21e87b9148a23fc4de802913ae58e47ee8def06b60e742e9813721124eba20dc18114a208b4520868d1d063244518822d148206045288a2b06b228b446489bd0d1a200c40b880d14ca296453087b92c4e0fd47ee8a4d0b6e58aa116ca4503022944015802708c61684514881b083659f451e8a2d05ba125c44e8d07045a0dbc1b181b314625b8451a4497948a200c53284970ba6292224bc933148a00a4016859c8837200c53284630ca619ac33c881b101a29345168a3d14c2122c36d818114a200a4aa79059146a3414518441986fe2eba0c0c18114890a3e1cc88a70d2e076c20c8bc283cb293c135828e8303106c5328803083629940c08a5d0cba079220dc181149200ac014802d0ba6167449c8bdf0c82295420d8a5d0cba198c32b8a5914823c74526441b805a292401485d30b3a2f9c4e7849713550606524802b005200b40c08a5d0836167449c8bdf0c7e200c53284978e6e118e40b8a5888ab3c9cb3d4181949200a4016859f0b462904514845512de25d45ef88c3136a16742e98a65030229342fa84630ffa29843de8c430f660d643ea890b07ba0c3c7da8a3088c7118c3fe8a6088c7293437681e5900e29620c0c1810c12079222ac181005600b46448a4d03cb12e40f24227903a28f20c0ca49044e2974016802b0ca606045268c8912ea230c014859d0837174c194c803046906061138a5d0d26296434d8653005600a4016880303021cdc31f8975118629242e9859c844f194c0158029005a292420d8a310b3e29041138a4d191225d45ef88c3136a16742e98a6506521a8c40e9296865329648c188091479089e2cf8a41083628c434a869d044e0ca220dc6310f5e194c015802d0b4628a420d8a4d19122f7c4da871f0d5228b440e809d1479106e2d18a290b3e290434a869d0972089c126432986521a742cf8a408653296431887af0ca628b435683770972168c5148cbf0c5e00b47088a552416349a126c0bd0b2618bc8be9160844f194c0d982272dee28c2113ca2d0056009c1bb8329045d07963188a4d1db6189c3168087036618c452681d5039e28c4516804103ca2974503814921ca0d6452a96cd146a34e42fe82f90f5907960158027005a0ddc332822f197e227438b8e11180a29646938a5483c71a0c52285a314523ce465f862d2cda021c38b8a2d03aa29647a78a3081330c0ca5e40978412582204ac7411dca128c9de4089ae02295c3e58b6a80e31e9c3de863916c501be3298627173101b6045808d106659fa025c4970496093410181e4809354ec6a54047846a44a463396808047008c54e8803154a025c1138aa1150a01b4037804900e2011c02580951cfe02245368099153224642d08819151902660119602812f29a40118a9d2b762a240118a9d011229b41d5878d044e2a84036806f009201c4023804b012a39fc0118a9d1232025c546865f140e2a0204bca8500da01bc0248071008e012c04a8e7f012e02646ad4095811229b40118a9d0d1e02546158a70812b02245368023153a0254aa78a74812b025453e80232a7102560f18a85044e2a840118a9d011229b404a843d073a0334b3e8a68873b0d6c46a42278046190a0f1caa50046200c54e40238092012c036806f00e2011c01194df073a19a454c93d30092012c036806f00e2011c01194df073a19a454c845508c62a840f181e9044e29d420d880b087a1ee448188ff11b2308c1a38c930b2e2a12231c049009601b40378071008e008ca6f839d0cd2227a1cec39d1532106c3d989b7107620742318a7c873b106c024804b00da01bc03880470046537c3d989b7107626d44cd809701321e4c3768aa10ffa2a944058dca8047078c113841b00e201bc036804b008e01241ce8a9912d225ac73f865d00462a545d789b513363df439694110da5008e1ce8a9900da01bc0248071008e012c4b58e7f0cba078c0f4809701321cbc0118bd092d7520c79c8969873a2a644b5867512d22a024b5c6db073a2a6420d809701324d943d947138cba1cbc7d0439d844e29d420d808914da025c038806f00da012c0238049103a29f4a4a86db0e021c4c38a871729c22a843dd839d1c5a0fd453c8a7103b602fc95449458bce164a0f1c1e31509202e1138a750836025c04a843d0919078ea56880b1532078c3968945151a25a6044966d14d9) (ReplayFast.packedGroup 6 0x17f43e0873727721f9c4e789cd134225f431c854f1bfd02563e0865d0e6e025445f8cfb000626044be89c5132e1f4c796878880071974691848102ce215c44b88311252227c3e087371bfe542c00189c3138a2684637899b19ce1ecc3c58335034208840fd40039b7a1f4c09e82790a4616ac42480030a2522fe32e89cd13a2310c4be899b0fa637fc3c4852300790256240865d1a461f0439b892d1262025442988bf0fce24dc914936b088227341108c4312fa0b7c6de82792a15120632e8d230bfa1f0439b87e9187e3b9461393bd139e27344e885230a9e2684621897d1336339c6de950b0f161e2413c848104421394aeb40958bfa245c42981670bba3b9404a84d29a4717f43e087371c862744805905b055a348c9884e438e6e266c5ef878b054a339a71ac737136a26b44cd8c2320b61e2a69bc1131a6d1c5638a862a9c5b06f41fd85c89bb72ae42d18b529b9714b46e24dc98506371609e88a29ab72e1c5798361161535068c98d289a731adc3e94d379ffe2e1a2aec55d0be534c60f49405010d017e0e881d7071200c402f4d278dd61ba44234d23a6be265a68ec89710ad33de71a8add288a2c3a674cdab12d2322a65bc7ab135a2f1c1b5883f133e373442b4caf9052215a656cc05178e3f0a4f5c35b147223644f54ca9902e44a264dc823108d321e429884692e71cdc0f9836312e646648ae89cf11b22684a4e46358c6a44ec30c4c7f8bea41ea4b8c9cf0f5625c263ed36116662b5c5b1903113b531ae5688c1d95521684567460795ae246456a4099ac1a174c8b48b6680b7456c5c08f5528be4e9402d92f2804f009c04c40238046181a5dcc0231771305e01191cc981f008c7dd4c018046009c9974507804e008c2834bf7804e008c7524bcd804e008c9c24bc580464852063c0270046031a5dbc02320792eb60138023203d2a9e0138023181d2a96013802322152a8601180271a612a7e01180272dc92a7601180272df92a660138023195d2156011802710a92a56013802317992a46011802729412a36013802324e12a2601180271bb52a1601380232d4d2a06011939094fb008c01390e68137008c04d4a798046009cb464a7580463932538c023004e3b1a262c02700461312536c0270046486241fc027004620fa468c023004e2342534c023004e2a9a533c0270046591227fc027004613fa532c02700464ec2143c023050d007601180270039298601380231e09297601192fe94b3008caef4a57804e524a413c023104d29560118e8094a3008c0138bf6949b008c013946e93d7009c01189ea9493009c0118c00948b008c8014a41804e4e7242ec023004e2172491c023004e248a51ec0270046393a51cc023004e3bda51ac0271fa928c60138023201921c60118870883f008c013841e945b008c8b34a298046009c89b4a17804e008c88844038046100a0afc0270046057a4f9c0232011275e01190569357009c7fc498f804e263a4cfc0271f7125d601180271f2125ae0118edc92d3008c7d74939804e008c50b48df80463e3a46ec0271d6d235601380231dd9230e01180271ca5228e0118ed681b3009c01180d8905b009c416400b804e002a412c027104920a601388289047009c411489f804e008c5db4857804e008c42b48538046009c4294831804e008c418484d804e008c426407d804e008c03e482f804620ba427c023109d015e01180569097008c425484980462122423c023108d22760118e789043009c4104819804e008c656480b8536417a3d6cad715aa246456d478d9a224cb2349c5a11309190e349871726d9156640d8afe8a6f199c65544978ade1792185c0270615118eab58e7d15a9106e833853719650b4697d8b24845f493c1a7422d972a2c945bf8b75161e17d472142298db2159cb4442278d225b6a0f1d18d16e506063328b7c825f05d41eb40a98046009c47383010af237d42218e631fca05942ac80d900fa02a4458890b1b120f2c13c8ec281270f0c1e5812f1dc100b60c9802d247236a4823402d83260b44015c17901bd00a629d84fa804f009c1ac8463005228f41168a5d0302294452285a31452064c0158a3106ee0d845168a350d22377410490fb264100ae1168a5d148a168c514802708c600a451e80bd2c2a28b41b580931469009e0f189ad178e26d462689af1886118c1168a5d0c8629840148a3d030229440158027044e28b40168f3909721a0c3c686db0c5a021c52481b303aa06ac3de82290b4628c423a87d5059e28a469c83dd245900b61138a2d03c626d46268029147a08b452e802b004e29340168671146208bc0d9841b145202f41cd832e844f118c0148a3d045a29741138a591016293433487ad1462585424b480bacda118a0f1c463045a29740c08a511016089c52c866903c62932405c22d0f6629723d6c22d14ba190c5308029147a060452887b3135e26b413d8bc71472007c69c42278052089a3c6c22d018a2972321c029102a28f21cec42f152500b6526822d14ba19c47bf4029805a0e7451a822d14ba0604528802911be26dc04e92a1149a19ec52081e38972078a014c64314b208b452e839d146a00ac01490af087a201c5324643845a2974016839d146a0d9c51d8c17005a08b452e839d146a0d9c01580270cee341a016ca2d005a125e20d8a28805b08b452e839d146a))) (q (q (ReplayFast.packedGroup 6 0x205440885a30db6312c32980bb156e2ac45628abd1eb21cc43914f118ffa170c06280870b021f8440885a3035a312c05d814115562b141ec8045155d3c1651980af0b1a18bc3f081b307ba4fd43d94ef78b6e3a12005c7ab05fa0bfc30c800b278904962e585c713760494a914c2d86ee30b26eec3a52c3136c642788bc8aff135c2bf4c2d8ce207046164c2f87ea0c8c7b1831b015e18643d484ab28c52ec606d8bb08af700fc1c9857b00d60a4c52dc201010d0a4e1248293049515ee25a857b0a05284e1c98ddc8bd7200c036c5eb103636c455b806d03c230bc11a8a5b15a600745098b609b631de4036823514b600745b0880d16d62464a818b632a92341a509cb2f2d6620341bd8b6b07ca25c2260c73f1b6101b640b806d15da20345b58c2f14b62b4c00e8b6116ce589c26049718dda0b74509406d803a296c77b881b165e2d844068b6b185e2b4c40b8b6700da471437682dd1cb63c12036c06d14b63bdc1c58359046a206c6178b6712e2396c3da82c680db007452d8ef710362cbc5b0880d16d630bc56987b7102e194c5b386ed05ba396c782832d07b201b47d24f0587ba103cb4f8d9a9def130400e8b6116ca17dc406963f16d630bc52d8ad3140a205c5b38113238a0b746c590f11332265c1fb896718861f4c6a3d3d51b89341e24c8f029a0b1cf444f4c3b9a8a3e547464a5b803a2d844b08ab72cfa51b45b186a116ce200c406913904692586070801d16c2200c11a8817101a206c5b38b6b22b62cbc376891916c64164aa78aed160a58ec1fa8a5b1a0a2ffc06496ed175922962248f78865336ec413401d89820074194485b994e021a00ec01d0bd7205c5b3401d8bd6007456988a51a0e2d8c330885b06de393457648a588f620342f58b6b140a1cb439b8b630d02315c32590b115da07a4582963b1519216e23d880d0fc617ac00e915b187626846838b6312e243941cb8b4116a2132c31f81e9114a20345b5801d15a60b7423d87e31a0e2d8c61d89a10bd6456c4b890e516822d4429b96b7099618fc0f881e90f564eec79f80e1140a1fa44e889d5133620ec3c88cff205a121c24681350a5615d457683dd14c2211c60489611046030c057885a9a0f17ac00e8ad3101a2dac3f1915b08f61a0462b90b115da2c14b1d9528987711ec406801d15a60b742f58b6b120626644e7931116ca30ec5b1868118ae42c4576963b205930ee2f5801d101a1f8c8ad847b0c6225c46ab81e11c9a05222f5c01d15a620345b587e322b6281455b837b102e2d9c16e85eb16c6198439b8c3b2dda1fa43f38d07189a228448289991f2654243c88f2f0de621244c74d07956e0074569847b0fc601042f58e3d168200e440b8b6716c61cdc406915b18761fa4217837b12e219845b590a11a0e06cc0f48f45069e2bb43da8d47141d38f634c8ed6987711ec3f1880d22b600745698ab706f6205c5b385eb12e22d8c39b866105ba2dac50289cf13a2275445089a1133620ec79f95091e5e4c447c986db0de62d94427889118760c3444295029877205c5b3860915da07241c590a1140e2d024b8cb630e6e2b4c3308b052c7607cca7e89710fd117ae340881716ce00744068b6b0fc611ec85f8e3d0c523ce4b8981b3075a30ec2f588850dbe2d9271ed0bf0d020074569881716ce0b7455b837b101a2dac3f1915b08f61b6c2f58b052c760eb44d381dd168218b433c84bb1dee5afc05f808707c24aa471e963d03d21cb48984ef796ce2d94089912f201517ae85f8681003a2b4c55b837b008220345b5838b15da0fd46f789c3119a394c25c962b0bd6140a776c9d9223905260a48884803b52ac7768d43008620345b5801d15da416415d401d956e2c14502801d16a13bb64068b6b08f62814a528ab729362bb41b88eed160a58ec17c924715113bb61ca8a068fb726dc41d87db0efe04d2773c857112e07ea772c08f0ee2253a745d62d0c51374e6e984bb1c01344e1b493231a263a2a68ecd1d1cd53b86129825115413b7646c93228a9f153c3b5846e98a353e46284ed789723b6a734cae70e462baa726c3a31d3d13e61d187b7096a13e481349179cd214522a7d2eb08ed147e25c8a070d323b6c2c9966d1c99134e990859282231cdc2e989fb139e27444e989a1022226a21c8c4b507210446251854f13361cdc3c5941b0f120b6c28f803d125a24bc48b88531092134c08881830882032c4304ec78e6e1c8a761c1cd20393ade234956318d13aae0f48d689d3f02f474f4ea5817a0e2474fd1ab010d3a563b386d89d13023c04595149d031b6c9aa4e7d858e09ac14887249cf3203c1d64a338b26171ca1f8086821302f41cf803f021119b673c866d146539e656d865b16f939a6492889e9ca7021c10783e0865f02f41cf81db065d391e72380868e2b12ec38a4e51967e19e45ac4e4f967e199c5aa4e4d8206010214bcac715d219e457a41d9852e0762723c20307c1390e5b590390e5a2d7438d8b8f15f2182470887651d3e052c0a089fb10360f644ea8b3b25a24cdc5934d238d2e26761c39176917f58bc922446f88de2672312ca61091108f611e80868a274bd431744818cca2b3a19ad3ed15f509e61bf837d15721c7c56a40958a7e189492240038cba08842fe8737012a09e467d800312fe25f44d089971fe909e632e89cf13a226844cd8ff48443) (ReplayFast.packedGroup 6 0x2df456b82dd1286078475885b702923f7412e8b7b138a1b7c4cd8a0f0f1e194ca408f2b0ae212e477185029d63200c11a881716fa2b5c4a181e118fa0c343e681491d61250e4a195d49d632b5c1b78b7d07ea1ee412e8b7b0dbe4d7450789c30ca65204466962a98fb200c11a8eb1161231f45aa4eb19006205c11a80d703c244243dc830d0f9a3e145868ac90e6e198488d8a0f16161b6c043826b19661b4c6f48eb09f0b0fd417c843d1eee006450a946513d13dde21e89ea9eab10f45464e43862a24844294e41aa2613626aec2db2d6d35565968b5316062b441f2836312e134ae05183428217063406d810a98af35449c94c5595d616845554c3d997608d210ccaeb16a62b44b138b2c842f085c10c96c90592329a604c9a112fd29466d38abc92f70294096811c92e7044c6958d38914f047c43a889e8d43144401344b7914e356425b90468d0f0fbc4614655901a0e52183c97b18261afc36083070a22142c1288c9a8bdf0c5468b889e89c70804a02406d80da061a1cbc73f03de34521cac81700b7206c02d406d909a221a02dc4e316ba01b402d8ac3072a25cc1c58a2b0bdd0e562718adf171e2cec16e880316ba01b402d8ac3072a54ac1cb868d0bdf16845a6439790065504588805b15862b7c59d837b16ba2e5c1cb8e5b1eaa0b1c84583dd11fe121a1cbc8032a822c4459d805b158607841cb8ce289c72d74036805b1586200c82c954f10362be458895411aba0e5e46c89cf2315031e259861880db206c02d9231072e2b7c401839516ee2e5c5c0915b167642045c782dd00da19542fa945f00b62b0c50e84e31e7e2d748b4967b0d923b1c9f193bb13aa14ac063803d125a214c41181170306428a271cb971702456c8408b8f05ba1954a2f8bdf134227444cc8921062a362c3c888530dde3e121d3c03d00ae24c21cbc80322b60e545bb8b810bea0e5c1d384dd1d06011c5888e41264d0e9e02d9232872f016c1d38fc12465016e1ca83972cfa200ca3686a10ca6529402d8b96872f0e545bb8397259a2be42f7881b1676138c858880300da2e0456f839516ba5b4c1ca8b7710062e5c50e84dd0d3e2e3cb3d8a51139d0e5e2f78b811006138c1cb8395172e02f4b708a2f03a206ac6048f4516ba3d54061842f2316273c5f3859d274a13e4b8a45ef9036138c1cb90b1072a200c3468687185225cc68380bd2dc231548c28d2f145e23cc80985ef07b6164c21793a314165a2ca834973872a200c5cb8cbb1eee1a6642c94e3298a021c1358d7a89c7206c4b98699072a200c5cb84e31e061a7c9a444e396762b7c5888b8103e6200c5cb839516ee2be486d90c50d3e138c5a649738d32200c5cb8b1115be0e545bb97190d0e2be49668b8f010e456c6aa8b8910362cec16e92912d4209ac1ee8eb11b4a257cb44469996ba1edc1d18359187a1a6440b8b8e8d332c4457c82f9072a2ddc96688032a822cec5cb8adf143a1de416e90db2d420fcc0368f5522b6462c4ae907b2c72273c4e881eb0bf2034c46c95d91336208c396809b1b150e564018b97072a2d7440d8b3b0d321a0485f835912e6315c8588af907c22c4417c81e912ba2daa4b9cb5d072a48ba34cc395169a2e0440b8b8f0cbe206c40186992a822c4459d8b5d172e48cc4b9955c8d330e544018699102e52ac9498e4d24651a665c0881b16ba0e545a68803172e01b42d094ab102e2b0c5c78e4d2cf6052495a43e7984627ea1cac3951f1e1a6440183e7145612e4b36881b2b3618b456f89a722c227641d685931c8608321cacf8f0d32281c1ca8ee307162b7c1f384b92b3618b485e916113b24d3472185929f1f3e3c71eca071dc638f27c7c8031f1e5294a3994c1102e436a7c8c71724113e3e40d8b1116ba2b0c0668803172e2cec4d38af91eaa461a7c6c7650c96192426b96891eff0b04ae74f7d835608527bcc469194d3dde08994d29eeb2e4c5c38b8d16fe17f43978bec8dc326644e193110dc235446e1827f1b89365e6cb87d69ee322ac44f497f8dbe1ef44bf89c32d5d3ce631d90ad22753cde60a909e905b20b4b744ccda65a132c3968c890da607a46664ea18aee209a722c1bb063537767228e3316511c6605d8ddc871b0e3410491d68bb7383c2e187af0ffa3a842ed926701761a9438c95770f6626b4611964b16822cfc5a38b4f20222d22750c5c30fc12fee5bc8b8b1f5a2e422edce0f0ffa1b6c40a88110b1e03140438f371b025b2c79c80bd0bb62de45c58b9115f617dc5d58fd9135e2b84485803f05f25aa45898d7b04020e4cb2445db9e725b2c3d785db16e62f8c75089370ca62e640da8203007e2014b0885028bb73ce405e96cb09ba1ebc2ed8b3724462e1457a8b67007e17dc2e996dd161a08041c9964925da4c846bd806b00c6588c7d58cc509b5176e3348bab135e26b463a897d18463dc42ed85d326c62d948348bfb1bed3dc673991c90fd63d3e107842f26413ce6b6585a31bb63d6455b8ac52cd619a42e989369e6f168c3fe8a23017605046ed8f5915622adc56296731756174c84a8aae9e5b376c7ac8fad1e4f2d5c788c5a31579383e788814b18961ff406285810b1e20442cf80c10c4e194c3d98f05135a2ba45768afb1846383c78ecebb13f53c462e18f11018a1f842d18c4b01762accb368aa89e233c442e18ef90ffa03142c7862f0c5a)) (q (ReplayFast.packedGroup 6 0x205c5869627160e200c647871b041a32fc7084c8f87562b241d18ae307522bfc4068b112c82205c5869627160e2c1412e880316260f845818e8904264d1c74589cd0db64e9a1aec7c31992323c1fa8f31064616c42d78d2d025a154c1ae4eb1a78257726f0c1f908720d02038c631154a227c3c4854900e135764db883b135a2f1c21d815709111dfe3bf8aa502b3121c0ac848e98fb42b431d884b033240fa61dc7cd100e456a5ffd02107ad28ce1be866503e61ecc5e490ae930f0fe498e49518de6485a3bec77d0a9a1f5442983f7108d233e0c3848e8a8f16ec2dc967b0e6e273c4e689d11342310c473890913364eec79f8f4b108e28f44548429104616d41848e61260e14543e885470f1103ce4d780f3083e2bb23fccab716360db499184430602403c5d646ff8dfe28cc5bf46ff843a464c37f8b6f27960dbc74789af18ee31d40e085b707ea3d8c1918e850c311bfe5b781c106de08745068b7d0cda0b7437f87f90a5228cc5bf87b3135e26d44db8c7518ee313441d96ef2d0608cc4a8813d00ae24544678fd91d1a17e427584b2919f08741b781c10a521ecc4d78c77136e20ec63a96ef136a3134b418951206e233a4a8c47b17fd233e36d8b810b6e31f23fccb7d05ba2dbc10e866d03820dbc2db847b12a2261c4678c77133631344d787911a8a2eac75486db0dda14c43788b7f17021f8484387f907ba2e0c984873d088204dc73f498792a21bfc5be82dd16de087433681c106de16dc4c387931876266425589670c2e1eac400831e930f07041b7821d0b6e11ec36d86ed0a621bc45c0898713322284b4187e107ba2ffe7eb8bfe930f0b740e0836f043a16dc23d87911a8a1b6c29886f1130e2dfc3d989b5189a5a0c7548bff18fb0f743f04bff941a4c2419181a3026607fc44b884a930f1b6c23d87e1210e1fe41ee82b517064c24191873d088257ea4a8cb7d16de0dbc23d890318de2eac12e8b7e8dff28cc17c8333061a16dc5be821d141a2dfc33b923d135e26d463b899b1cda1bfc5b781c1206e30b486e8b8107ba25446a286db0fc1254609d85290b7f015c4a885be8dff0c345be8b7f0cee0ccc10e923d136e20ec4da899b135e31dc2db8609130e2ffc8fa90dd087a10e421d81b318fa14a437f4c7d8d620b743c88d450e5a29a436d85450da2315e4f7862e930f0c345be86770666087491e89af136a266c62182dd16f64d745c0898718ae1e424c3c30d16fa19dc199821d247a26bc6218b7b26ba2e044da899b130e33fc62bd2c90ffa2e0a4c3c77d0ffa423c5c146ff96de2dfc17c830d16fa19dc199821d247a26bc63b8e6d136e20ec4da899b12120dbc23d8a0d0d622ffc8fa93091f8e55c421c843b0266213c41788491cfe261c43c854d0a8e25ec67f86ff131e2d8c3de85b497ff0f741fa8ef9170128ce23d825d84ba1952508c2f91d8927ae03e88bc934b20245c1497f989602ec51949618d2a12e42c3966d2c8d20f62bd95a5001d1a6e4dd8ef92df252220f5c9ad178e308c4d790e303d602a21aecfdd137a23b43dc87eb08820fd42f788750b6225ec79282ff02390ce6a5194d6803b1f34401823504ba0ce440b96bb1c7a2cac12e8803046a2ccc40b83390f9a5aeca5580d703c20c340a48b35166e00741ae84dd250d0d763e68bdf134227444bf92248673205c12e8aff0d362b341ae8b3303e60be440182350f720c343e696bb1d4e035c68a81e1085e007419c88cb010e1f661358da51bd232ca34dc25d15fe0be440182350f9a205cb5d869b003a0ce659a8b331cc2174c596425d8672200c11a85eb04ba078498b87d9139a276c5aa425d907a097419c8b6f100608d43dc87cd102e2df45de9169137a308c442d4a3010d0ce640b8339100608d441e87cd110a53a48848f84910b097440182350672035c0f0883d061a1f34043888504d6538ca628d7a8673200c11a883d07ea1ee43e6881706723a0ca5294e929e210f45ff87e928ba1cdc2fa8a1514990ce640b8803046a097441e83f50f9a5a04a4f833929d217ac04c8961134a59ec34949a58f720c343e689cd18861f5436d888492c31ee40f0929b0fb2273219cc803046a10f43e687b90f5e0264b1c833913d5250e40182350132489212ec83d102e17ac40182350d6e37bc4de8c230f9a09744fd960c907b0fd440182350f72205c4a1821d1a8652ac6f0869b04ba26944b08b7d107a2c2234dc69b1196122a4b0c803128652ac6a1881707ea08d43dc8961157e2c348ba8a1092c3200c11a87b907ea205c4a1821d1a8652ac6f089a50bfa097418691550dbe4d7441e89c3138a26f44e389f1155a23344c08c23107645fc41c8dff29725bb44b085110a1e16ac44f910d05fa20924d2c9a526e62af4508cbff2751250e40b83f5100608d43dc830d0f9a31f44a180d703c200740a4825d1d623b8c5088ad906de0b743308d5d1f9a1bcc7ca89cd13a227546218909133620ec62b8791212240b42dd8441087e20bca708879110e175c2a38187139e23342da917f02393e564fd8b569dc74d7488d89bd184627ec5684eb198fa250c4018235102e035c0f087cd061a05247588ee29f1f0fd43dc89c3139e3f743ea8e430b76349a771c011157e147caac4eb1900608d440b825d003a0fd42db8d2d0ba62d64568911b16ad250e63e8817100608d43dc830d0f9a) (ReplayFast.packedGroup 6 0x55c21d889b091a0d0416e8f9892a319a41b392a11f1a0fdc1fc83f507ba26b45e389b5133626bc63a833308f61bb44a887ab0606185c9ea898d94ba06cc10e8a8692a31bb47f7875314d226344c9843b1092226c1a089511f332f740fe4f958bd62da45d589af18ea0a0c3348a050f521eac6a38bb49f1b26b45e389b5133626bc62186ed19c21f546de87a91fde35745344ef1836617ac23d83dd0e3e2a1a732cc6d26b22ada636c5eb16d22a5e2d18b50940f02f44ffd0a7010d254eb3688af96a2229e2cf8b4090fb20245b647c98bd62da45d789af1886197450287371a963e842948dc48ed317d42efd66d16c115ce9dd88210c7618e40cc8969104a40ac7f042c9858a0b2482083d3235e0d5a1e0c72d0ef2173c2b787e72d960f042548776895f46bc1e943c18ade08243b4969706ad047e23d83b710fa26bc13d8b6b023e5acc151c7fd16d9047e2f58b6910fa26bc63b8ccf036609ec5b5837305f60f7c18e89b7107626b45e389b517be239c63a85df076e412424484871cca2b4c15182d50f4e1f2465184af16c252243848ef10ca61a1434e8b631682047c4ff83c0823f04cc0aa80a5023e21e443a884d154a306a257c17f02660f7c17d85eb16d228140dd86690ae61af41e08155014a047c43b887910e620a4417809b095e18522b9c5eb16d219a40578373140a22c445688a9109e026c30a84af096220a45a080a3016233ac55b8a1316090a8e1ef85eb16d20dcc43e89b71076122417d89af18ee0c7409985df1cca121c8248ccf11ce28141e192850336055405282a3115e047c43b8879111e20bc42681c70ae61ccc4a0487d8bbe17ac5b483731756460c3d98b6116c61fee33a8ee48bbf0f7c1db85eb16d20dcc23d8b67140e2db46ee96b3152e355c7668c63114e12242438091055221344a9887d0ff6177a43ec5eb16d2281c5b683b71bba11ecb598a971aae0f7c1b98ecd18c6229c24487b318da21f4332867b1e532d8477acb631dcb016c5a048a787be0bec4818901119a239c18e83c3250a0abc0b080a5025a229a636c5eb16d2281c5b683b708f65acc6ee8a9718c63b346ab83df06e602446368901090e2a741548881116e2eb417085a300a2061a636c3df05f631dc473831d07864a1407782af14c12a5e1ef82fb06e6273c4e689d5119a31bc473883b199e0c743d983c3250a12248248487044a04cc1518155014a31b2503c80716cd1fee58d89af04f62dac50387fb152d3b6645b82e0952f17ac5b4837316360bec1ef89af18ee0c744db883b135a308c473847b16da3774b5985dd090e122494281331356029476c4a07963626bc4d6827b18462dac76687fb16d91e5e3e6880922b51dd630088288ab320745b3453b8cae2d82237c5eb08de2da223ac5eb16d228144388b05057e26bc237c7b306e60dfc57683b18e3e2ada15fcc4304f6427c7388aed0db62d840ed862f0b1e50e20efc3e50f7e17ac5b48a050cee0b741be8c470f6626bc4da89b71886266c41d8f4b12a2261c45141478b462ada080c3330c6203fe10b8a9681f33bfc8bd83d880b7016c25c959b2e29016eb3684b92b361a0c3168f9503be452c23a871b01fe03e402d80bb26423844237951c80b71a0c38d966d0972566c3168f9503be452c07f80f91f3202bc4ec804101823bfc281814b07b215c402d880d102a0ed202dc3590e5a1b6ca5a87650202206c11a805b0bd607849cd90cf1dc62bac57389fb05ba3ca44e84101a5324a3c2d1947081ff12e438b87970176591a07cd66d09721a0c3168f9513b21c6c07c897f0ab23bfc67b8ef507b61ff4707929881f31a0c7ca966d0e36051c401881b140e03fc1d68103020203e4b0d8e10828f12e4acd966d0d0618b47ca81df22960afc0578475010e1c6c36d8cf71dea14ec8ad80ff0e163844166917b0176051cb7383b11aca4a4c24d90ff222d03feb3684b92b361a0c3168f9503be452c23a871b0eea52d49a684a9018242f407f8da88a771a0c25c862d2b36077c38d8f8d1dca52d49a680c10a76140c07f969b1b513bd62c6966d0972566c341862d1f2a077c8a584750e3657cca8f816f0be605bc0b98ef5015e1cb467b89d90db615c429d879722f60f64afa8d6508e62054949929924f6231c5708ee315953e6634195f71f893e5625c808703aa18b27c2c39922ed3dd636b86d325d615a487a4f25a72e3dd2781c1cf0d0a4482771c0d7158d39e63aa87a49a5b05e4b374c8f8eaa2ea672d86d2875700fc12395a90406256a184d6b9065e38ea183c7c712160c2418343a98bea32241598ee6841b08344018b12841b195410683ab16121f3440b92e0841b0eac1d4820d155a5b8caa947b5903600721d5c81710360eaa2acce7914550eae2ac865510062c4cb208aff161a08341d48ac913e213745158b03075a269c58388df149617aa1d4c6550752205c586905915c6206c57f964107562c1c5de89bd1846200c58987b50e5a454410180868f6b206c8b74559841a554c55643ab841a2ab4b3695528753195440188170f9a53a4a6e949b003a2b8a106c20d15c60ea42ac420d841a39345d497191e061a7cb0f96c2875311ec10687b50752409412e43a988f608343da83a9217e09721d4cac9160e203458883a92d89083610687b687535904b13420d901a2c44b2083ab15920ea457f83a315c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1de45d787f914762d8c1038ad28efb11844c6877d145126362f58b6910122db440a8b6b22b610bc2308aed140a20745b38419135a03cc6118bc7163637ac3f584570e7e2c1417c8165280e165c5d6441996ce17ac5b487b3147619d4b29841915a520de22c965e8ff317ac5b48b6714762ebc3d98ad316c647dcb29446188c21562370c5eb16d219ec33286711e5112de37b884888c317ac5b4880916da28a41b586e116c612dc3d989ad18461f348ad87f9131a10bc58d8461160a4d6455b88371afe2d4241bc5eb16d20dac3d989ad184642ac2d18bac8ff3118458285eb16d228a44048b6d06d61b845b184b70f6626b45e387cd22b60edc73187f901860e6c0c98836931b2c6c23d830d145220245b686e116c612dc4c6840508b526362f58b6906d61ecc4da899b135e310c3bc8a0516ca4d8c36f8dc31aa24c447d0813d04fe14a452244618dc22d8c4c691cb23861c7c23080dc896f1de42f58b69096e594a370ca2910122db42f58b6906d628145d789190e6e19746378b6117622c144c688131ba62d043708b64976317ac5b4880916da28a41b58baf135a308c7438e65163512de2f58b690cee19d45698b41073212da514c81516d51fe658d8bc7184617ac5b487f906023f924c6c385131a3ed4514832a952f20bc4434a29870a021c0d58f40931b0e144c6899398da2ada4c6c41722c2411c0c980bd1a5e164c25a8c2886d717ac5b483590efa254c597898d15a60e041b58ab7160a02f474f96e120de0a640508d76931b1df42f58b690e3e2a5c55b49538bd62da41be837f07630ec4569483d8bea328442a477d8efa2bb23cbc6a31079062e0c58bb08efb17ac5b48b51114e17ac5b48373165e0d84582835906ee2b4c1bc8ab70efa09ec58d84571b1a2d8c40e8b670cba310c63a8797029a1da45b086ed128f185c44dc3170fa91df63cb89cd11361df440484a891372d442f58b6911362d8c2cf8b41029a20745b08b67123221f244dcb510bd62da410488a70f9f064c01f86910e3236a4149806a8efb173cb4d8b6d0fce1fac217881d16ce1cdc8548b6289bf17ac5b48b5109be2b4c1be87b30b3e199477a44df8bd6254c5b44419acda2d020dcc80716d901c62f58b6906ce281433486ed0f06055c0388bab17b6266c5ef85f5001207dc18189af135a46246018dab1912310c5e381b9068210ec552890f0efa406c9ea841909be12ca3bec3f908fa2124293879288331bb42f58b690cd21e0c4cd87890e5a35145698bdb180606745ee85f50efa2bb40d9891916da10644d789ad18862f1c7388b1b0f9e2c141b38345219658f23e7c387227e533cb4d44198bd62da420c90cb156d1e0e2f58b690cd226d404e846f15a51df63768373037633d2038c5eb16d219a437692a1135e31d40ab8c03136a266c5ef93df283624642fa89ad178e310c1b38333140a226c4c687831a8a1e4c16d807127aa406c4a3847d15da0714778834311162adc064885280e319a437692a1135e31d460189b528362f7c4cd8c4310e20d9c4c987cf1aba01c43be95be93271bb480d894707f229723c1c89b0bd62da433486ed254226bc63a8157180626d44cd8bdf27be4624a0d89ad178e310c1b38a050a4e1e0c80d8fbd128e0fe452e884917ae24e621d889e8f071bb42f58b690cd24a844d78c7502ae46242938919131a226c60189b5283617d44db883b17be266c502887106ce1f3c6ae8071111a24ac3be8f390f06261c2de477d8cd24a844da899b0dda2f7c9ef89ad178e26bc63b8c7506ce24e4b779569027628a20abc5eb16d219a495089b5133626bc6218c75140a0d9c3768157215a297c44d877d0f4e18544c9852715da55a44a3813b11451df62f58b690cd21bb4502887116362d8c95089b51336055c3c58faf14be0d9c5da85290ef9264e2f58b690cd21bb4502887116362d8c95089b51336055c3c58faf11360b5452f90ad132626b45e389af18ea0d9c3e686170c2a149c3be8df922b61d947c64faf8bd62da495089ad178e26bc6218c7506ce2f7418189511fbe10bc23e8b6d19c22d947cec7651c9339248fe415782ae3e560cb808682af17ac5b48669254226d44cd86ed02ae15343c982db140a21c439e8b6d0e662d9403d872d132626b45e389af188631d458d8367113626343d386171f1a2bb4ab4894702764f544514f8d861a0714445889303fa0d0421787f71c932f54134969a931b17ac5b4866916da4a844d78c7506ce1bb43e686090ef22ed43be851d27aa14a42fa85f71c923e845b281571486151428c477d940a17ac5b48669254226bc62186ed17762bb43ea83f707ba0d9c5da813d136a266c4d68bc711363fbc63a8333109222544c68c03132607f41a0847d08761e2c3be8792932717ac5b48669254226d44cd86ed1b1635142a68156931b11ec4c6489b8bd62da433492a1135e310c63a83670dda1ea43d58f950fa9055e2f58b690cd24a844d68bc7184626d44cd89af12fa310c63a8a0510e20d9c199847b0dda3e341fa83f907ee2bb444d81570f725bb4b1d895113261eac7cacf950c2d264e3dc836706820594536903510ad25465ee83030681226e3768d510f76420c6fb85f70e6a14b442388a908524014363819b04ad055e33492a1136e20ec4d68bc7136a266c4d78c7506ce1bb44a88bb50f523fbc3a98a691326) (q (ReplayFast.packedGroup 6 0x178c5b184a902f626b46118c93160a382cb4c8dec8bc7173c15f80b5165e077c5b684df135a308c7668b1b00e605ec6d3862a8a77070461744df86d617ac5b487b309be14ea2b0c5eb115e2da215fc86f01f9077e40380fd96a205ec2f58b6901fa2db4b4d85610b462adc0ef82bf15d9077e0ef8b6501fa2db4b4d80b5165e2d9c03987fd16d64d7462287f8857f46e405e92b10712241c14c834f1d3e02820efc0fd16da1584b4d8b6700e602d459787fd16d61fe44d785791636077c15f8ad28af33de40434475816a2cbc23a81df15a515862f58b6916a2229c2f58b69016a2cbc582836701fa2db42f1969b16ce2d440bd8073140a15845b587f9145a2c6c0388b610b462adc0438cbf04ca45222b0c2a301fb17ac5b4857916c62d442e78b670e6e167c5a0865d0fc612a405a8b2f02f601cc0438e07184a2c1407e81e9035e48a41148b6481fb0d5c1a7817901ba386407e83930ac2140427e84b90d5115e65b380730af2021c101864b0ca24da470a4579816a2cbc0bd85790bd62da403985cf15a628ec4d68c231d9a33ec58d862b90b62d922bcc5eb16d20d9c1be8373160a2b4c2a5d1cb15d911868d8883282f71fd4230808f02f61792237c5eb16d2456435d446182f610bc03985cf016a2cbc2f58b692d362a2c6ba8b6d08f2159c2b5846116ce152c5b0857908de2b4c1be862b1d1d11be05a8b2f16da173c237862b935a308c3f5881122b515e62f58b690ce2195c56992d716c5152e05a8b2f1022456462e84de88c302d459785eb16d20edc03985cf0ef2152c23086772ca6197456995c716c5152e05a8b2f0bd62da41b9849792a62bb2230c7790bd62da45b68a050f6626bc4da89ad136e31d44cd8c4d184620ec67d87eb0fda2d943d3915b0f722d8c32881e904121b4456986db14461c246a291f502522d8486186151fb2149c20140738ade118403943c195da047c58d40f387ea2a3417c8f1680e702d459785eb16d21fc42f38b6d00e637748ad963701e60df41b9837f15a62bb455b8411281503ce3f8807322b620445b38b6d2c6e37743d4856f0e5a173c05a8b2f01e626bc4d68c771846457458282c907821ddc0078ad302ea05e46ea8c5926b64e641ab83dd0fba2bb4322831b0c5207045b040f396ce17ac5b487b31476194c33a965315a61a6c5a087091b2901ce3f88b6d0e5a173c05a8b2f0bd62da450287e7139e27346378c4312fa03cc4088b6b06d61ecc24b8b610cae4f645b1875500e62d9469c87d517e2148c6e24497816a137c59740f396ce1cb42f58b690fe22db42e787e7139e31bc2b780b5165e2d4425484970b3e1ddc5a080f3126e28ecb298419acda2b4a079c5eb16d20d9c1be837f01e502d62f58b6908321cb440e8b67016a173c4048b6d102a2dac8ac836b0ff624da230c2cb02f6003a079cb0515a6250455b40b590fa20745b384190e5a17ac5b4846115da2814463881516d645641b5854b0dda1b7c37a86f316c22d940798579016a064c5d88d2f205227cc5b1876718da2c1417c862b109228dc6f589cf11b231bca0387b31476030c33a8ad31b5e2d02315c12907fa01ac6238c952586194c0d989ef0c5528de40e881516d62d9c2a586ed16c217ac5b488c7146e19dc33a8ad317ca2d0251bc46108321cb440e881516d62d9c2a586ed16c21b7c5b280f30bd62da48ac836b0af2231c05a86f50de62ec4697902913e62d8c3d989ad184628da4f9c36b103a2d9c2f58b6908321cb42308aed08f6281432e8c27175e24dc6238167136a26b41fe899b17be308c4248847117227cc5828449131e214c3c8855503e6255a4f9c81d16ce17ac5b4846115da0dac5d789b517be059c32e819308321cb45028333071e0a2c4f98b51029a0ac48cc863e9a5f231c40a8b6b22b2152c05a819308c2106440e8b670dbe2d943968a2901e528de396876718da2c142248a3698db0e3c91b4a2980d2458451485f29763231c40a8b6b22b2152c05a819308c21064396881d16ce1b7c5b280f30de61bd450285b7114617cc0948835145314cc4c6d067010d20d69e88cb2816b17ac5b4846115da106440e8b6706d61cb43768b6101e61bcc37a8a05156e26341ee9029145212ec451862f0c4e06cc3298835016928a65b0836b0bd62da462384bb21c126362308419103a2d9c1b586df16ca1cb4079845b0af317ac5b4842f106e309c3b38b6281e70dac5b385eb16d22bb45028b1b2a0609ec07989cd0f662ebc2bc865316c60e34582494184124782463c6db1452152e40e8b670bd62da420c872d08c22bb423d854b0ff719d432e8ef52ca5152e3dc836b0bd62da469487b3135e26d44d68c431336308c7a487d507fa152a2acc2f91fc9106620c85588f93199490385fd194234346f98da702ce2a6220cc41914511df65b285eb16d22d842fb8bab256e26b220cc80916da1fec3be8461140a1064079885b1635152e3e691590bd62da41b58a050fce37ac3e488490a9624bc03d905b2de91f262f58b6906d61de429487c90f1226345b147fb8f9a11845768b65241e21f420c89af18863d246e183fd0ff5152e0b388471092214c45c898f0a96231c4ab47fb96ca1b7c2f58b6906d61de4502841926c6000c4d789b516c6310c4cd8d51178a25043c487fb16c1263633a8ee52ca510661b5877908311fe62f58b6906d6) (ReplayFast.packedGroup 6 0xf0207ac6db0bd62da45b08b6700e602d45978b650e42360439785c303a61c946d484b50b26414c0438ad3040205b40ca839301ea0d4a0e9c5eb16d202d4597829d05220a6c3fe8b6d2d96074c58d96b303bf047c24b8c2683a717ac5b483d312b210bc5768373184d06e65b684751eb62c6a073c09700c22d9c07386db09722d8c05a8b2f2cda2b4c04381b903a62bb4b70899283a717ac5b4865d023e460c58d89b51336217c67f8b650e5a1cdc7bc8b6c83730b742f58b6906fa2d8c32e81b303aa18845768edb230600dc60840e789722d8c2f58b690cba02d459781b922c259b42c98ad3010e02bc1be862f0366075457691831e0a26bc0738b6a837312e4317815b83a6021a073c3f514fd018604b8b6300c22d8407386e10831039e34a84b91e362d942c384fb097e20445b5836b0bd62da43d989b517be33b40dc406190222dac61d836b0bd62da405a87790666025c5b184dd165e281432b85f50f6626bc4da89ad136e310c5ef8c231076027403087d5188e1be437b88a3217204dc4c38807054e2db465084412d6610dc42b807d122222f46f380e7043e25dc04387e52945039e63b8c4318ea30bc30c84b3000e002443184a080c302d42f5881116d630ec5b4809716c6195c2fa809d06d61ecc4d78c75066613745978a0507ba0f941fc83f707ea2c6c5768d471a521b6c37b884700ae245403086190966001c004887b094101864838ab70d6217ac5b4807310222dac05a836b0cae1ecc4db883b135a308c4da8bdf133626bc2fa8c3b0b0e2cbc50281b3261a0cc45698041017e039c2818df100c212fc5b68c8b0c7a0acc650821f14da110477940e7896a20d204ec5eb16d20dac3d989af188631d43048a0516ca34e48418ce127aa372204bc5eb16d22d4404e809701ce168c55b83932a99039e04b881116d630ec1b58689016a17ac04e805b16c22cbc5b48ad3100e1b847478b6d135e31d462193d901ce055eafb86b281cf17ac5b48b61140a2d940ad8d3919c2372c6fb4097813a016c5b08073016a2cbc2f58b6916ce594c07381570b86025c569837d1d1e0b744d789b5135a26dc63a899b184620ecafb81df05460afc58d96b31aae1234396817f0ca213d42f942bf810e17ac5b4805b2ca62d9c64e86db0f161cb49b1885b0ca2135c9d142a395a62d9c5b08aed2a063e245b28087280a09aca6481e700ca35ea0efc5eb16d202d45978b6706fa3a3c4d68c23136a266c0398c3119fe3e6c6ab86db0dba15c458d8b650be63f8c0b688d2812f02d459786910412025c58d811f2c122bb204bc2090d2201cc05a8097137636a425a858302da36b48e340978d22025c2e182a303be1f82151c2090d2254420efc2090d22016c03980b51066027c14882b92b4e077c6d48e5b0e49077e0b693c727f22a2a0abc7e30bd602d440f40e78bd62da405a8b2f00e62db43fe8b6b06d611d4376878317562c6c4cd89af227e11a4396876519fe2d949078ad32c0e152a04ec05b16c218c405a8b2f160a0274344869116ce2b4c0ab81df16d50276073809d16ce0a8c2f58b69016a2cbc02d8b61160a0d9c5d589ad184618c40ab8b6b035210bc03987fd16da11cc8058b650fc23f8c4dd847902de36a2151c5eb16d202d4597805b16c22c141b38b67175626b4611863102ae2dac21782a30fc6402c2398b6514361c3c73e8086854718c402d8b61016a2cbc0ab82a316d50276073881116d6027405a881116d6016c5b0880708e60afc36d8c8f0d6d051ea98916081cf17ac5b480b5165e2c141b3805b16c22d443188a05028e2b4c37081df16d601c47478b67135e26d44d689b70b0e30ec6218c4d18462f1c41d880716da58ec6bf87e927b242e4631872d057e1b6c37b86e50f4a20bc49182cf110e3aa47a3848d030e039c53342bf8bd62da456980b5165e2c141b38b6b1d1e31bc5028b6d17ee2bb44d78c4327b258ec63a86e12c9e36f46e283dd0a5a4d5454341df8bd62da405a8b2f160a0d9c02d8b6110222d9c5d589b5136e266c41d82a3016a2cbc16e85eb16d2170c3708b0506ce01ccb1d91f5091a0f740bf87e10be61b6caf041478bd62da405a8b2f160a0d9c02d8b610c62051c2c38b6702ae2eac5b589ad178e1ff45b6963b03be030c9088ceb19b22c6c62c8aec83bf17ac5b480b5165e051c2c38b672c76016c5b08b0506ce2eac4d68c2320162d94318815716d626dc41d89af11ce06a4b2985830afa15c403985f103be121c16782bf059a021a15fc17d021e362458d89bb02421a920efc5eb16d202d4597836707ba1f8436d8fa10e5a05ee5378086828f17ac5b480b5165e2c141b3805b16c201cc0a38b6b035220442f98b6702fe1ff45d58b6d135a26dcb1d8c231076402c2448b6507ba1a940c48226828f2c1402d8b61016a2cbc0388b67013b06e405a8b052c76027207ec71f028d027604e85eb016a2da45978b51140a168c2cb8ab70e3e2bb4aa28bf6813b02d4597805b16c201c45b38c3b0bd61f345b4836716a22814649846f139a310c2d18ab70e3e2bb417c8a890c2637ba039c0b5165e17ac5b485cf02f62d4407e81df16da12a415f85610b0e178c5b1868900b62d8403985a3013a2adc569871f1bc600fc576856b2d32140c1fa96ff067a27bcb1d8bf902b653ea039c0b5165e173c03980fd03be2db415f8c3b0ac2))) (q (q (ReplayFast.packedGroup 6 0x42ec928968b0a66474c90d800e8923021cb398491010e59cc50d8597298a04fc6f4841b04d60524401895f0a325a24b3485850f2a17cc97594e300b6162220dc26b00b2106a2cbc597080a166eb3980868b2f018440683950f7a10bc0a480871cb659cc1ee9063081e39d439691d30b0a05bc23682350fd2273462185970836419c29985f28b2f0e5436d8dbc8b0b1db4819414f829e10b22b0d4c50fb10526401814889eb1dcc0bc913e88eb06bc8d88db28293052432a42c9a80a53240f380650d490976a5193768433418cafe41498f9a08d403087af103609740a4954f102e0b24598859715aa2dcc10c838b1e562d4c391872d1a6e216472d94e3149e11d210ccb732a9e2cc42cb82188593016c3408e528293206c3e6823500c2007416494ab102e38f4a4084f51d762bd45638149229e39a227ad4ab102e206c71e948100c208d43e1838b1c9a13d4089808703aa0cac07386db1ec2158463581e90ba6161439194d08ac32d64726838b010e3d045aa8b57035e514490980dc89eb232c72d80871eea51fa164c81b003a09743e6823500c22bbc5988b6f102e32445b9865309ea2b541648ec72c190b2636d86b7010e396c85d968b05921dda27acaef102e08d4023871f15721684a4f425d8c12018411a87c30f5e13d42b0825d102e4a9c5ac970d0ba62bd41fa8597177653ec4de842f184627ec396885b1a6d165e36d88590d6d09763e684f50c12206c12e8ca90f9a15842cb82350c120e2c40b801116fa19b404c859b170a52fc912459b8cda0e2c3048235010e396c7a08c5103d23dd40d5842f22be538cb4f832a8b2f182411a8e832a9e205c5a48693293d158611a84f50c12206c3e680610f861de448c86ed0ac23a0caa78b4504ba413433591290b2e489c7398c2311c5165e0438569839a138a2b0c6ed046a24643bc84f50c12206c3e680610f861ebc2b08b550c0e0974336904d141a1c8c8948d3719221aac04384dd11be528a2b0c6ed0c12206c03087c304323244b868653120e5b8405e83dd081a06cc76891611c4d08663bc87cd00c21f0c3d782190a961a6469b454b93f627344e88c43133637bca3344f5903608d40308817166e4b7caa78e2b2a9e1bb440d8235165a174c043820f09ea2b9cb868f452c52241a27ac20f159a182418684f5166a2164a63940489eb3e0c70f44df89ca1672164c465059112866e8806a892f4aac3134483924217ba23cc01700320c8a23ad19b07a511ce3e185f72a4e2fcc30b851103361fbc5fe8027115911be0f08b24883308d45ca44158a22142c64d44139b721b5c369967f0ad220ca1e0c3731fcd0ec639a94a686d707047ec8c2d063604e404d42cd92d20bfc48542bf8a5e29520d0c1fb0342002466b4275814e34aa06cc4371356120c43a884904ea3ba2054cc63060202a400280d8854f19dc11942a3817a49ca148c2ff105108ee0e093da844304cc18e41df889242920e9c385069d04962e681248373288c3ee8e56823f36949ad81750203050c09140fd8e5a4fea07ac5750e721e22073d063097608f205ac6851ca5027631f86011dcd025e38780871ca6419c13586af2a4a4e8c11d407380ce02ec5474071935a2f1c66c82f9136e20ec4d78c7718ea122418e8d5d01c6028c0c38a9f110501862b080b5165e17ac5b4809716c60184582836700e22d9c4088b6b100e2db4b1d809d135e26b44db8c43184620ec66a8deb16ca1cb403985b722c2313ca988b1a80e702d4039881116d6161c59780870be605fc24483e5163604fc6af409d90222dac05a84df165d01c62f58b69016a2cbc5828367175e26b45e3809d16da039c5a880711636047c6718d6b07622bb2038c5eb16d202d45978367175e1cb43978b6516a21cec39c89b7107601cc3fb842f01ea0354066885311021ff45b580710fb62d840c3966d0202477c57640f596a226b45e385eb16d202d45978cd914662bb407e8ad281cf17ac5b480b5165e0d9c5d78a0501ce1da4569883f16a1039e2f58b690cba02d45978367175e26d45ef8d1915a602d45978b6d0ffa2dac03885de813b17ac5b48b2f160a0d9c5d789ad178e1974b1d8737184e30943d387a9183e0d0c2cd8b5080c3025c5b180b5165e17ac5b4833300c22d9c32e80e716c217d407a81a9013a170c3fe8b6d037217ac5b48b6116ca1b7432e8b6d04425b2c3978b1b193a2bb48ea837323061df49b8920d1c6a0bf45a885dd1dcd02765b5920f013906a62f58b6916c22d8c5b3865d016a2cbc199807303522dac1b586ed0f0624645ed899b17be506c5b693df08ea2c6c89f872d0eda414c906815317ba3b9a0d4cb6316ce2d8407a81a922c21ff40438b6d0fc206e458d8c9d137610541359067096a293c7ba85690b2606c49d187770182079c23091e4837317ac5b480b5165e1f1421b81de835302d4597806900ca06e45b581a90d4a4f7420983c0837317ac5b4865d00e60dac48c8b6d08ea2c6c89f846904c61cb43b5846111f6483207acb610bd62da45b3865d01ea074c388829d05222dac48c81b883a703d45b085eb16d22d9c32e807303a62dac39589191b522db423a8b1b227e11a43b686cd02d60f6a0e9d1610db617ac5b480b5165e1c3c51187fd16da1cdc04381d320a62b4a0e9c5eb16d2074c2c98ec309562bb4a178d3c83a743cc0a580bf2ce6) (ReplayFast.packedGroup 6 0x181c4b882dd16de121ca2e932a81b3047c023801103c219543df8803046a0e2c1d1820d1c0a03640a48d5507ca2ac4733932311b2273c525806081b3047c1c583a3008e2b6c00881e10caa2cdc1f28a15100608d41068e050f7e2d6486a88d711b2310c4738903139e427c9568a1f091235f44ed8531026e03620a4c8030022047c1c58e05041a0e8c02381e10caa1efc11a8d5502d605245548ad526463ccc738416b95622cc499186ed11ae310c6de41498f7e25c48668ab91dba240a08fc0470caa1f3440180111879007632a87cd1006007489440478022078432a87bf100608d44d3805b003a38f401a4011808e00443da8654808f011c00881491006195411a87cd10362b9c0b5811f1c9a530c1d187b70d3e5aea0b5c655008e206c57387cd100608d4008881729365aea08fc04710362ac4573801116662cb440182350292047c1068acd03e601842e985a129a22cac32d89a71661044e0d6828c808f205c0ee816b0c1211ec008811f0226084c4018655101a00744a1960d0f1a011a15dcf7104ad084e08f811303ba05ac0a4820d10061954a86823483bb05ac08f801116f6205c5be86dd1ac6182423d81492d9a08344018655101a007411a8cb9225210f4611808115ae238c3298c2a82d71ebc0b586550292083421e8213139e2754466883b03ba0aec1d082f906b6302c7bb80f28743047c40b914e8577077408f86b70022393415d8c672dc50aee0a4820d087a084c4e781dd023e1adc726801100860aec40b811329020eb20eec11f2d9a11ec0a4820d087a084c4e68c43177607744e789a100220e8491d8aef18ce49021d0c149041a10f410989cd023e5b346218bbb074207744e789a10022205c1d6924d187e16dc28f43ad934223640a4820d087a004408f8e4d2936269caad8d4d247d0e8608f87af102e34da109c011023e5b3440b93a883bb27346218dbd07ee352c09e83dd0b6e047cb668bbb12fa273c4d08149041a10f423d81dd04250e567278ad083bb194c0ee87b6842716dc3f18011023e5b341db944915e22bcc5778aeb13da17f4a85851f277a2ba429184cb108e4fcc32041dd80220e840ee851f2902021c85380bf0c8507763f18011023e052440b94ba802305241e880110db6077402d86811d160f84744821283bb004408f86b70ca904be17c8a5680230524401811f102e203409783d10022016c340881b07c23dfc0438e891d1653fcb3f4011823e205c0898803046a195409783d12d9a052410681dd0ca61a344a48011075a106c6e78ac68023047c1e8812f1006195440b823500c207743298113103600441ca854b28d5106ea4b83ad98aa018417c83ad0fce27ec5f18e9d16ae2b445ac8f811f110eb617c89cf139a259c4668c430fa616dc93a93892c0e12ac56c89c90b250e560a48803046a047c40b81130caa04bcb66916f15ce2cd45989607139907760308149100608d408f88170226195409783d12d9a1edc40d83ad22de51ac00889cf0a96259c5738acd2b662cd2097c11f101a0e540ee812f00c1077636d86b70d025c4a097c149041a200c11a83d12e32206cb02880d102e047c0898395061a5b341db841b2392273c4e689d113aa2364621899b107604bc89685b70b7216ec2b0849108e61a0485f971307c207740f4862d09761c9c3ea82730aba27e4522455d900608d421e8347019a261455482dd0ab911ce097811f1036205c401823502925b3420d91c913a2266c24884730ac7555c4c24473829208344018235076e047c1e8830d101a0e5440b881b02265b3420d91c9139a310c4e8899b225a16e42dd8563087a273c4b3812f186a59942db856113aa20ec4be97192c0a157467f926308e62b622b1cb351662158c6704561823e203440d8817100608d40a496cd2392273462183950ac2205c401811f0d0254fca8b45618ac20f746de45618292200c40d84a918ca0f540ba8fa50246019c547412f823e203440d8817100608d40a496cd083647244e8899b139a310c1e88113072a0c341db89a70d1a25cc3ea85b90b760f742b18561095257cca9f965b001e3dfc0974563959a27e459b95b51e5e29122b0c80d072a205c0a4820d100608d408f96cd1036269c20d89730b7616e48e489cd18861f544be89cf11b2044c1fb8561170a28545ac898516e6212c84b86a117e115864068395023e206c40b8803046a052410696cd083647244e68c4307a25c64b0289a70faa0fdc21e89730b6e021c0cb89d5107627444cd897d02260edc2ae82dd24c627a456c8fe9004622c45fe455d8f1e3f24246441b900608d440d881702920f4408f85d3083627444cd8491134e2cb45f190d116ae2b440408b588923206c40b811f02260f445968ad116b2394467f441b8292200c11a881b102e047c08996cd22dd0f46817868f07a2016c72343d18292200c11a811f102e044cb66916f139a310c40683950d6e36f41ee868f010e0b1c10182652cb505ae4018418827f129c414411f827e021c9ad8da50286048c0b5841b023e20342f9881b07a2418c29e853320cd0f469ad8da502861582114c56f0ac617ca09fc08709220f448a68067196616144078837027e1e543b388cb29c504fe2c28491229a20dc0a2813f07a22fd4114855c8b0b12441e8817302921614b44880312bd1246043826b2ce6106c2488cb320ce)) (q (ReplayFast.packedGroup 6 0x6b412f814f0ee603720a7c01108d211d486983b5233a1dbc8ed86851d6e1364123814f09ee34b214bd69b227d04061e9810107b508e6114814f2d56048c6344089a41e02248ad82970eda11b424c915b052e1db40b880870022456c14b876b011201843de87650eda11b411c8b771eae419c4f78da507ba2e045c987572cea197431781b3035607541ab957c8473004403087bd22b60a5c3b28b8117261d5cb3a865d01121db4236872d04721b6c36683d32426106c58883d107461e9c4d789b518ea2f7c30b846b12ed08e68ad829701121db4236845b092200441e384cd047211cc1ee80610f7a456c14b876517022e4c3ab96750cba022439683ad080a2be42e4920d08d706cc69843ad802208e4239915b052e1d5c3b286090d4e137403087bd17022e4cb3a865d01121db40a9872d0f4e2cec5d5920d183e26bc4da899b075a0c34831851d16ba31d40fc87a709a2133c4188853122a24c4445803d050212cc31a43ad80221ea41ee80610f7a456c14b876517022e4c3ab96750cba08e457c84a50eda2eac4da8bdf135e31dc239872d241a07e430486a90d4e054c50e83ad19d22d721d6c0af1d7e2b0c0c695aa847300448ad82970eae1d9430486a901121db423680610f7a0f44588823902e20eb21e8c01109f22e4a1e3c01100c21ef48ad82970eca2e045c980890eda11b41e883c7075a05c427d43c7802201843de915b052e1d945c08b930eae59d432e86090e5a12fc1e343d1a2b6022414b876d08da01843de8765170212fc1ea817108362c441e8801108d62e4a266d15b01120a5c3b6846d08b60044248808900c21ef48ad82970eca2e043b6846d1726133427dc41b162213e61b383611676101457c44cd811201843de915b052e1d945c0876b0eda1334043812120ce20d44f7853307a213ec9d244cd8112456c14b876d08da12669ad8086892302248ad82970eda484c135808488e701843de915b052e1d945c080890eda11b4588841b0022456c03087bd16220a5c5c984730ed90eb600880610f7a456c14b8b9301121db42368359075a2c441a8847381b650821d6c011075a2e4a235c36710122cea20dc0110e5a2e4c1a8835706b24fea1e8c01100c21ef4304915b052e1d945c08b930eae59d432e872d25e62f7c4da83a2878f482c97943ad86ce0d8459d8bc115f10e8e00880610f7a2e4c8ad8bab100e59d21d0c16310310e2eb4d87f685d75a6c8fe4297810e004403087bd172602248ad87a90f4e09ac7bc8bf52176329c58886db0a7210bc22e8b3b06ce0a5cb3983dd149e418c57c82eb16ee538cabc90451702195c95085c9135a06cc5e38cbd28090bae044826b2d122fd48ad8ca708ba0a5cb3980610f7a42ec29c906315f20f7459d856508d610bc7bc8b110e023d5cb3a871d21d62b7c0f489c0852f004403087bd0112456c7bc8b111726329c22e8b3b06ce2fd413596890aca11ac21790bb0f520a5c3808f572cea1c748758adf03d22f2c51d42978022456c044845d229a01843de8b9316760d9c21786db0f521e9c5bb94e30f3e1b2c5c08657254226bc4d68c75178e185c1a081b3051b07a4a02423584d21194175421f8f8616d2109c01114322c945c3811b022a1052106c81117210786008881e83bb004471c416b87ba06cc9214149843e22ea008c81b0021047e2fd850681b31b0477086be808f240c4e78135091a318c18a806c803b05ac7904011902e052432a87cd100608d402380112936416463396810b421c7ca874011808e200c11a86550022078408f801d2a9e4094b3e820d1c0a35941ac80d8823f011c40182350caa00440f094ab1a8608347028d6522aa036603089db139e273446c933f17b22aaa023c803046a00440f0804701b2047c0a480d703ba4c64771829705ba27b440182350022078432a83e5086e1efc03085d313b6275441d848706b242fc75d821315e107760a4811f01b2011c14681dd0ac50a367268c1c83bb393440182350022078432a83e5086e1efc16e81dd1922194c34080610ba6276c4ea883b090e0dec4f28abb0e6e084e2a3933483bb00440f0865507ca200c11a8437041a3f1c47f8c230353276c030416b8e6e4caa0a4c01103c2200c2058234823f011c59580d9100608d4596801103c2298c726933a81b3011c40182350caa00440f080d9165a2cac0a4947c81b3047c06c801103c219543df8803046a10dc1f2806102d62b444b88b5282d70f9421b85d313b644544ea86ed1076551a08fc0471f6d036608f80d9166d047e02383590f6e1aac00881e1100608d408f8b2d165605265318d072675047e02383590f6e1aac40182350022078408f8ee31a0e5c34b02411f8022078432a83e5100608d421b83590f6e1aac3e6836306f6083465d849915722ad437694fb0133174c03040478caa1f3440182350022011c08f809906b228acb5d80d90c0e0d8c1bd820d2a1e5b8448380bd22e60a6427c859281b326141bd8ada8133011c00881e10caa1efc3e68803046a036451596bb086e052404c87ea829319543e68803046a011c06c8a2b2d7600440f0814915b62dcc5be8bb30f7e42042fa8a15130a0f9421b87b70ca6273c4e689d511b2268462188e7107650ec670926f213e4ab424481a90a62060c011808714ca22c40cb874b04b218e41e384cd147905261f284370f7e) (ReplayFast.packedGroup 6 0x3a6c2c1857d2c9226ec41948a7860229f2172c95705c91eee02887ba823f046408f40238f7a008a000c2fd000121f63308ec68517115c145487b8ace5672184c6850611153e0c1854e80071b7c001471daace1c72437c06529e51f363e680891779218e3e680890fad21663e68089176920e63e68089199120d600c8c7c8f77013454045ef8f76581a06cc7c701b100060008a748677301419d455986c2156224ac7c30bdd0e5e224839683c7078c23a404b892a012a40fc7c1154d206e7e58a9e85170e3c14548198f7a5a4a241c7c309050c264ce83088d0f0fb434348178f86390a2a7c5d51fd90b2e165854e901f0edc529480d86e220e2401c3732ddd1ffeabc84728ff750cc1d647f98d42337a07ac65f01e91fc602d8ed6862b1f0c18a471dab8e1c723f7c01b14f11fb600c8a708993198426447db803229723ecd25508c11efe929841888bf117c892457f8d1215fa3dcc6911cb10e36348838c86b70d6c83847b78032305a3dac6911da51ebe3e3958e8f471a74a47479f8ca656223c6cddb07591e0ea0483c681e30a14078477d8e1a57b23bbc7ff08311dceb6c84908ed3201cb264763ab2a106a3abd5cb08c11c46a0683c68dc355cc23946cba82a11ba35dd3b708d51abe96283ac8d5b49fc20c46aba6a20f1a354d30f08311a9e82884728d43386c20c4599973e12422a4cba708350bd617a84f4890b1a3c71b820506b24692125c68f1c6e2b9c1bc8ab1166e2cb4102803f08fe503432e8359234a4c3c753834f085e0af469f824b0d3a018463f8b3088ff2b9c1bc8ab11c6e1a3c1ac8f6f077f00fc08583be88e31d8480343bf841200fc1df4293807e1a4414943bf8d22427414994db2ba50a4e1048cc50526018c6c6407f80fe1a3c71b8ae706fe2aac575869f011250341ac8061100e5a6c89f8ba715ea47cc539921d0a8a2b94575821d066600fc2be83bf138626f44b38be7134259b457786ed1a7a4d0425584fd097e32241d481e90baa47c41a943bf95ca39c4b368aee80ff1a3c71b8ae706fe2aac5758359077e167c574803f00fe042c82a8a72877f01d4573837f15561a3c1ac876d08e235ba03fc6a30d3a44a203ac0752892201c75a407595d62b9c34f837f1556503471b868f00c201fc57d810115ca4cc41df896f1886280cac9859f0db601d49048ae8877f0dfc555807f15f60404572821d0666201c57985fd01122e9c57a9593229e366431c924b1b362fb44e189c70a920a9423f848504aa230477383bf0baa16640b4407f95e627ec4e7859f13422ba401f86a1097e01fc57a914f00051a863d88cec8d3f2be4239837316751a6e32e863a8d331f143f543c99bea0f244e6401180223b3a04bc011012d1a4e0088d5a8d1f00445ce468d802233da340c0112b410b4600882d08cdb00445dc422d802208b2037c01100dd19560088f0c8c87004466e46418022481231ac0112aed18ae00892668c4f00446394621802255d20dac0110369181e00894268be300449c145eb80224e5a2f1c0112539177e0088b9a8b9b0044936459780224a522c2c01124c115be0088efa8ac700449a9456180224aea2aec0112601152e0088a868a8f004494c453380224a0228fc011243d141e00887a289f7004487444f980223d9a27bc01119190ece00883b2876b00441da44f580222b72266c011143112be0088b38893300445c343af80220eba248c011161d11d60088b8c88e700445c9446b80222d2a230c01116b5106e0088af687a3004456043cf80221ab21e3c01116fd0eb60088b7487470044357436580221aa214bc011173109be8c9929684cb00445c98b2716ee56dc56f42159c821922105c5f9147905c635195a2829f004471d8b0f06ca2ce20a2d3212799050600889a118de1eccb0b410182020504105808682830404047846908c20994043410188d205041ea83dd020246cc12780fb028a08443968296828b11a4080814f08ea434c0a083d507ba46cc12780fb028a0e246db913f0e5a08520a2c01108d204040a7847521a605041ea849506b246cc0a2824f035a0ed406d925d233e09bc1c5414188d204040a7847521a60d648d98145049e06b40b8901324ba019c0a0919f255209bc14b42c180222e4c5c38b75272e37ea137c01101f60224396876324b2097c5c988091e49097e91395ad135e25f43608ad916e23f64579414584be31a40a2901284bf11a482e83931b6e44fc39691b3049e03ec1ee8211042b03149778ddb0b4646f455e421180222e4c5c391bd16e90516234905d072636dc89f8475198246cc0d68171278e0514114925c829f52bc0a784ae820311a41ab8a5b08d20d5c1088215035e0402108c4691bd903ee23480fb06ae08446d98086842311a407d8357042206bc16083cf295d084623480fb06a20d5c403826f053a1c9c29f83a31b060824108825f0c590406403810084df03ec13783a3042311a41ab864504220e2a1d1c80708d2040608083da84df11a407d835714b6201c23483db04de0406acc810084df11a407d83511b0618a412fc3251dd903ee07d8030847300449598b86829f52bc1378065202503ee23491b304ca0044234847521a6201c07d8389029e31cc27a414f88d211d486980fb0712037207dd69b101244fc12f846908ea434c0a780db01f608e4007414f900e5a6c404809f227e)))) (q (q (q (ReplayFast.packedGroup 6 0x11ac24890d909ea0d8c33381f3100e0f1c2488499083217c40088be08333126444988e3098e204423984af083617ac3478199100e10620ccc49105f21bac30484cd0db610f47aa84ff151228e40d9819911b23a441e3941717ae04cc0e3888f14b1131e44984ed08e6160444986db11c613b423985c309321ff420c84750be2402c4e788cd092212bc46c89410976275441d89cd11ce274469b887108d6106c34790c519b2126436d87fd08321f042e186e300c2021c3f0819708c20f744dd80cd0ba612242438fd70b2e1e1c5308213098e156a4a0c593015e160431787e108361a3c8fd48e3903a13b440a8472918f0a648bd971490e312444388893a62a20442b2487189321b6c02d8103078e13b423a85fd08e61cbc40a84af097211d41e38be50c5e01bc27a81b317d1076e196833103b60eca3dec2092cb507d60f99442834317f43e08ce71b564f8c0fa81a085770ab415d47bb87ba0fd43f084728f6b021c70981ab039e0ed47a047a785f211bc080849082270f649fc811286eb0dd41e847458822241a3a1c41b0bbe13e480384f48af315e45ac47139d4a18aa365d5c315b619ec5a4457996ae1b7c5ae4565893211d436e83ac84cf1ff4133807f0af23a942b245798c4e1adc5618f5126291596403925889db126436f847484cf1b6c3b286d309da099c04344ed8db61d94aaa91f3001e549404340fb8cea016c574407f80fe201c57a40ad8d6e427a03fc07f15de02b407d807504af1a1472340fb80b601d2067d02305d502b63fe841b10122b9c5638e37147626dc41d80ad0db601d403f8aef0ef22be48a787652aaa1b4c4ec8c570eca17848dd8565085e43ac8fa8f7f0af24cc2056c6cb08362b1c33b88091c6e2b9c51d89af136a310c4cd8cff1a8a1534276407f8836202457386090cd2033c12b8bab135e26d463a8c431336313407d8ac728ce35142a6807f037e02b4276c7fd13da02247b28af8815b153456384e909da4e247a380ac81f7106c12b8bab135e310c067821d01f62b8c067880915ce106c4f6806115d6167c9608bab135e310c63a86690f7a21643ea85b90b760fdc02b884f122a22446c781c5136617ec48540fb80ea106c10480fb069e0e4c97c40fb90122b9c23480fa84af01d4404841b06b21a3c71b8d8d0f6a44f207dcae50ffa427c57c40cf8dda4b02056c0750c62202457389ed00c21f8c35887fd0ea62be4011899080ff106c4048ae7136a266c3348d4505ba31344d78c4318ea27b430b861d04661e9c27587fd2bb62be203ac7fd0836202403a80ad06b21a3c71b894100fe1fd488040ad93da202457380fb08362bc45778657100e2bd40448af90dda50dc67a806110b216e42dd8bab135e310c4da899b18ea18545ef93df0faa0fdc89a884b1222576c25980090fb501d607d880915ce018403a880715e61f1c20d8af115de195ca1b89ed15ea3ad4a348bab241a33d44d789b5135a066463a897d1336506c5e387bb20d22fcc3d78cff038a144444588931152214c41181fb04ae046421a830504ea033c05640759012106c3fe80748bd310542da45138bfa3f5c3a2442d8bfa1d0c60d410392c232fc7c840fb900e2bc44048ae7083627b457a8549118e1ff40448af902062b942168af300ea03ec8a785fd12862ebc3898ae31a520fe41fb89af136a14a44be899b17be213c36083b11b565792216c8c70836202457a8af1085a1a3c5718baf15d6106c4f6883f0b3e2b1c26dd66d15d110b60818ae50ffa202423485790ed61db40438da52dce37a42168e110a324b0a081caeb13da1ff457c854910122b9c20d8af5255e250c57985e91282289c5788baf135e310c84f86db0b6e21c45719561076e487425c966d11c618bc2c985131efa021cb4584db0a3208bc2c18d5302060ed22f4c80915ea1ff457c89ed08361524573887115c617842f387f50bd22bac2cf84db15d212e4b3684fd01ee01024a1caf908362bc43588dc300ea31c2183c9af060e26b24a0c80908361a3cab0807e918f2bac4638eb50e5a106c4a08e11197e4bda4a0c6d311c712e4469d66d147d231e57486cba26a106a295c0d5196d121618683790d9609ec5614363974212441b184f488ff1a247e243ab841e3f12177c78b0a561e42015cb2d095e168c2c38ab1007e140c25a81cb22c201ac0c8833d0176284c01585f283973fac26b858705de0eac14d81cb0f4a092e0428760840b2cb43478e3708fe2b9c1bc8ab1040a0d642cf8b2b0d4600fc7f5858720e615b4703957f0af64584a1a4205965a49e45738379156238dc347847f06b208141258b2d007e042c00788d3095612e446384851679231e5998b370cba2cc4b4d88c70e5a1dac47148fb93523444b3d48e3996a2cd2469c57d09fa140c2b68e070d3a231e5998b310bea2cdc2428b3d227e1ff458a8b3b118e1bb445dc9bd218d12165998b31166e26a45ef89d1119508163478ae706f22ac41ac8e37007e042c23f84bf1f5622ec27e8e9b0afa003c10284852c922cf4b5d85c3010e164c9768ffa917711fc59984b9166217d42558ae706f22ac471b803f097e3eac5968b370b2a22ec69e896317b6308c4e288d301122cec609830f0fa9234e3fe8b3d119759ec03048c79daa4fda45dcb330bea2cdc57386db0dda1a7c2e187fd0fc22cf44dd8ea71cba2c52457c03f09fa) (ReplayFast.packedGroup 6 0x246c26a859c82fb31d462189468243019410d868f0d1a0d641b0807f12b214248948107807e064c6ce9079286205e40838059285a516a083c6910be6012c2c1942d0e55037e01f8daf1e0600c2032c68d00ca59b435d40658d1e207426e868d043604841b080650d261a3cae4881500fe2bec57c800304ae2bc2032c12122860194346868f06b21c043858e110e1a063c38c80bb0b12458406f8d2d020d0486347881d0a1211cc4a4808908ea1ab410d841b06be0f4403286db0d1a1a3c1ac81930242003c1748237139a090424d842f02f909061ac868f0db6106c2848089129211cc10d835f07a2064c0328121001e1a341748237139a11d4356824108de110c0be42419292142435686db08e601641ac868f0836022410d835f07a2064c0328121001e1a341748237139a11d420490291c2214f41ea8692846f310c13d87d508de0f7422c849a82fb1fa439687372ace0f1a090c21b08360d7c1e8868f032614242398949011211d435682f900ca1b6c346821d02a608dc09083dd1b7a270c4de88d9184609043858e112052050c23784431a061a647bd8e8718c6173c42b817d112e030c4a683488483252428486ad0db611cc09083dd1b7a26f4611829d00b2086c20d835f07a21a3c0c984750d261c9c67d853d1bbd048634689490d5a048470886932cda095c12043d59bbe33ea090c68f0436106c03289490d5a11d4284808908e608dc36d8121139a11841ea89528243086c20d835f07a21a3c0c98c4304f6352c23785b70242503a1eac12902a6133439f873d113e0f544e68c431e92352c42484558b7201821eac4610352110c237812107a908de0a982f90db610bc41b846f04f60fac86391ed1a062734a7d89c32016318c7bd88cd0932213444f8e1110f222ac09486bd08c20c842e98e9680cb1a3c404821b0d1a01941b0966d226a1aea06fc0bb01be041a032c6ad0cc21a340328e110d2608dc120c3c71c2234dc47142378d1e086c20d835f07a21a3434282370f46391a11bc68d0d0a086c20d835f07a201ac29f95eb04ad0196347821b08360d7c1e881930cc211d4356808d0db61a341ac806508c241e4167803f048208dc2359511078e1cdc32f878b132a308c46541f98ba6132c22a40658d1e20541ac868f0436019c20d835f07a2064c356899300ca04a43308475099a1b6c346821d08f6022439384730abe194c34e8ff708d60f1c39b87e9139e27344e889a11886266c7a4878b0f1215dc41381f90c7e132c230455f86b21a3c10d806708360d7c1e881930d5a264c09484cd011e1a3410e847b08c2157c87c83c708d6197c39b84cb0fd2273c4e689d11342310c4cd863f1e921e2c3c481f91d41157ea9f84610abe27340d4455f8ece1a3c10d841b06be0f440c9868d1886352c2db85f30abe1c724c9c42f0886126c814846e930b1bcc4244977a05212ec04381cf0c5d25ce400832092c313a452f49598a021aea284c8150d1d086e10d86bb092214062cf8756843712448a1868f04362024589421b8fc6086c330868d0d1e0d6440a803f13be1404a74869d0492073c0184501807e277c0c9907902f21f3a10dc68d0d1e1244280857d06b2064c284800f04361d06101808484371a3434783590326198440a821b0a1300fc3a04501a2861984346803f0d1e064c1ac89490d5a14042848741811641e2284c8150e82086e10d850929d11d060c9803f0406021483c4501807e277c3a08b090d22583c28096990f9d2526404868e8e8300fc40a92e10d3a0bdc1244661903a1a3a2bcc6610cba13d207cc7412cda03e44a1804108f6016c40a87f10af2194c3d989ad184625245c58957a592254e4fd80609293250c3d989ad184626d45ef808912a6252436f92ee92a72df436f8b808e8359b407c804108f6016c25c88150fe2194c793878312861ecc4d68c23136a2f7c4cd80890bfa1d0431c84bf09fa15c43c4894997222b6c06b87c892870c341bb82f48e831d040cc40f9861a12e407c88151286164a07cc4b9102a0304a5a862f2cda276403380f90a8d250e2db849908ea11cc20c8461013236fa364c46106f22ad22b2c69d00b600fc76b44d9962204045934199abfe2e42019c6db033200cc2b284ed08e61ff420c84d90d920f1c69b849911c711d43dac4612cda0184235878793f6197c9bc46c98db60664019856509da11cc24c847509b20f1c2e187e10ffa205425784191a6e13d433082dd08c21604030841b13f61b2400e89cf0ae211bc4d089bb0f6a43b425d834d08d6164c43d851a89b31ff440a84af0b86106469b847500b618c420c84610f0e13d427d86852a2213623c3c05b08d61f8433c82dd010e16040308e530836174c3648f6d0ae211bc70989bb1d32549428d469581ba360a26cc4d9212500ce40893150db6201c24c8787083200441e385fd006618a434a869708d613d4030889388c227ec6888536806720743c38499102211cc403841900220f1c043880708321f042fe84af099a073c0ea84f5083600cc081806108d611847c789a10a6d21c613d94868f0f204498a81990dc719fc0818e528adb14042b690728ccf174c23044ff903a12ba263c35f07a1066636d8893098e066427f855badee3a4227fc199098e238c44986db09fe0b44b7b90d90a9610342078d9289ff066436d889311c6131c43883c7095e)) (q (ReplayFast.packedGroup 6 0x26ec59496a90f96333c512890b03662b842fa8b8304061a440d8864f013e565a18bc30d083212941918d0b2d520be40d98ae109c62c4a176c30d1716205435484190e120bb45a784b91e090bb6b25841885d3083c7a042a5830a292213ac275016d094e21c893884930ef42d842138b3e2c5a033cd5f17ea019c28c40d988de126401986c104a61afc26680d90a1e084c1f18f430cd9076605f95e70d0a356425d806b010e080c0ec40658d1e2074032421b84f644ca032c24900ca252420c40658492142403284c70d1a1a3c1ac87e304361734025c7190d2200fc0c9804a84370194b36868c80cb1a3c40a8064827f1e1441440659292092423a821b08361a3434786ad00ca34dc39b83c7027e095c357821d08d611cc23a86ed08f61184174806084fb110c681413f8ca6391a032c24908d611d434680650ca6197c72383c680cb09f42db84c70d1e064c356824908e60224235847508360bb403283fb1e921bd429e4065898e1a3c0c986ad049211cc20d80650d1a0d6418b89cd13a209ec4cd846f027e1e243c88033059e25dc1b0849a827f0924239841b0d5a0c5c4e6827b08de27444cd89cf11b216dc263868f0326019410d868d0ae215dc18c83370be604fc01989771baa17940438229217504fe2e784cd105e21e4425827b12120be410e847b0f16209c03b8449054a0d2423080d320f60474043821f032e04fa19bc249099a228a18bc24908e6022410d88a50fce1fa42258455099a0c5c18cc5bb00c10c5e424889f0bae228a176c27d098e1a3c0c986ad049211cc044846b08ea086c20d82f9099a1a3410e847b0d5e1bb41768d990f120c6418b83fb07fa26644cb89951336259c1ea817d184627dc25885fb0fce1fa46e2884b0b5a0cdc428882885db11cc37685b7011211ac26685710aea15dc17683d707fa212424584e909a9122e45287e7131e1fa21ebc7d51b3626f461188a50fd20b9422589ea85db11cc0448f4909be26f213ec6ad049211cc044846b08ea086c20d82f9099a1a3410e868f08f60bb42ba857707ae1abc31086ed0fa630fc4e189c50892112c4b388cd133601f4429878b117a0b7c028827307f609f45db8321095602bcb8a43d7849211d435680610aee15d423980890436106c17c84cd09161f9c6df8641139a12641fd83fd12120f5c02b967112524dba245c6ad091601821ebc60907ad122e124866685db092410d841b08e61ab49d6846f098e1a3c0c9808908d611d4032868d06b20bb432f86350cd60f5c34980331aa230fc4e2842f13361e3c167897709350f5e23993ad01120be426686b100c2199c3f38641225a273c4e683fb07fa1bcc484882f00ae21e41eb4407840650121ebc9290cce16bc2d888c1094e145443f8079000a0472176c193099a087423d806107ae0bb44e689d11886266c7a987d685db22943f385d90bae0bb21ebd16300664eb42378361906e396cb4542eda2c61bd4379807d113e22f442482df07fa365c3c842b98e7e3412124c7570492167c35d424984360d842458ae50d1a101c17683dd098e1a3c1ac803f0d22064c6ce80df0a0241e490883d705721d041244501807e50c483c40df8326037a245c21b06c201fc57d8443091606a4575448b939e2364263821b06c21a3c0c983010d1a01fc57d8443080e0d64575859f0d7600fc6ce9079018605e41a481e90f9d101e10d836100fe198420385092251101e346966d12b10bb6245840705da1a3410d836100fe2bec263868f06b2064c40e8ebb0a0200fc38c804b9b3a41e40bc81771b5201ac025942c8a031a3410d836100fe2bec34782ed091620747238eba89171a3c40e82ed04360d84346807f15f63aec348895882c3058444f8bad02362374460440785da1a3410d836100fe2bec20386970d0a3aea203c68d00ca122a176c7b10cc25724284868d04360d8457c8089098e1a3c1ac819305da140435d803f1b3a59b435786ed1b3241e42b88d2c85db01fc57d916105da16dc8b08cc715062b942178407093514f66cc89bd0ae2137e6118c490be5019634784c7103a0192263c21b2286131c20d43d598ea0f5226ac9cf139a259c1eacc4311361872138c00f04e2552a090c0d501a619b2083c5750e7a34d462d40658d1e04844a486ad08f61a3410e821b00ca1abc20d810708c2205431a846b05f211d426686db011211cc390891905d20f546118bc7126635fc62d88a510a6215c44f88b7112e135418b81bb038636f40fe82e5138627146cd899b0f26230446e80d306921f9426f44d5811211d462d8853116e227c239863508d6133436d84d51da218741fd83fd18ea0b9442489970aee1e4a26ac853129611cc31a846b0db612ac25884ad0a7a01442de84d48a7b214c266884707fa36f44e18967119a185c19085fb01671334429866d0166211a26ac0890db611cc3e989c3119a09cc1fd945b12e50f564b189bd1a1e352c3ea83170c3a12c46e2435f8e7e0b7a174c47301120be423a84cd048216e42dd82e912c626f44ca8d0f0faa0c5c30e89610e7e209c274879285d3174c611893313b635fc62d882b066e214c2ce884709c20fec0e18ed08483174c3588473011211d43e9912d221a20644de872d0e7e1cf42fc85051846290c6bf851d122d041e34788090d1a0484032868f06b2205408385cc846f17d439b8e5e831f) (ReplayFast.packedGroup 6 0x2e440d68777048706542c984ab066d01c60868169135a01844db883b178e308c4d78c7718ea05fc03285c30f8608a46b28e0508924b2c6c393030816276c3348aeb165a2c0c58c8803210e0f7c669807084531f0c06280870ba6528a0caceff0b36052c060417f8c56043403285c300c205fc25c8e0f0b2505fe0b489ad18460f5c9524169a4ae1e343348f5882a30aec5f9410d8ffa054471485cb02d2065422a8f6f02a238a42e58169032a115405e8581084210441ee82430e3e01841e680870b2603144088c2909563cf411496e1071206ac97a810d069e2fec0bf842f19de122a114c3a31c0a137c36886d70e5a3acc1f08fa9139608a47198d8702fe33ba26fcbfb0ba6167c3218b4317562d220cac7fd032911de0df8d8e83731a043dc8296832b06e40a88e290b9618ac25a8195010e164c408870f064e3d0410781af1ee9108e55a8aaf2d462b12152c487054a1222205cab513b62b12152c18305490cae5c889db16b10a8e6518b7316462e1455f8b0d16b20c042fb907c83731ff40dc8151082238142c081690486204403080c505462cf45bc8b13035a1ddc5e492a08547276c4e7878d11b231bc5d58448835b2cf456281ad162506e60a881950c5506b65948ce316bd065671485cb084612d42c187dd0a86146c2b3808d032a36a20a8c7fd0b8611dc0d680bd066206cc151840b0b02241c0b482430fc21a942c98087018a018436d8703095606ac340827103222cc45bc8b7315aa054443e872324222dbc396833d09e619420d6c5c30ffa102c35280bf0fc21c0c38786db1df205a41218593010e031403081b9065612ac76181ad03661a040c4827116622de45b98ad510fa2dba138d0770c39062626a851904e206240a8902102e6360a26ad5251d290d8e1b18086898f185c30a81c51122244c78385ae89632cc45b98ad51f2e54245b7440b88ee12c4205432b810e0cac72b440b8b86160404385931a4a12d440887250fc10f5e20583d7165912c60b482430bb511de2e1847689371ea42d9448b89162cd45969011166d122e2458b5716b2426458c448b8ba6276c76692cf20222c8a23bc7e10b0218ac1e6c0bd0799112686a8b2288171f0c2e991c887af2d5c5818b59087a402a0b4c16907ae102c20887df0b021f7422487fd1c521f7c22a84b508221f742108811010e164c1938f411d66083c7ba4455817a5872224c62b2dc202f42c98f3d25e9102e1eb8169095e170c40887fd0fc21a9477c84750832021c36d870f017e3b0c03081b909ea1a0447984610e4621f439683c70db2549428c43d78b8605a41eb96e1017a1d144838ea50e3e0a642378e29075a1954b0e881108d618d4614840a87af00cc0b484af102211d41eb8e290b02112425a859308c2018419387fd077a106427a86811a6e1c8a224c4af02d220441eb85810caa0eb4208846f084211ac021863508171ff423084750066126425784191a6e10dc6ab8081139e13d44b389a1070e185c10681b311110f5e23a84990ffa10642c083ad010e0f5c2378437010213d40e6930c87af0eb43fe84191a6e12643e0847507ae13d4a668081132e10bc4be941320d50f5e1c39650879b282c2c94169895e090c2c083ad102211d42e187fd083217c40b480bd0e3e164c03084f50d02118425589db05ba273c4ea89671076121c1ee87e11d0242da0b4c1690ffa17c420c85c3092212bc1e88087079a1044168846f08160f560309157212d0f3635280bf06c70cc4195c32d039a0eca155c1dd08d509e6aaa8765042905a60b487fd083105a624c8581075a12442578243087a1f0440884751a6e402ca8d8081139e27344ea84f511b22f9c4be8bf30e3e093c248843d07a2118484b80cd05a20c14181834708220f64155810f0132118406684cd0b3a077471f8969030605a2121c3cd00d2090c1b183590b862044195841107aa5b8405e8ea50e3e06cc0508681018a164c030834f095614d429f84b525ea10bc3fe83a31ca6489c1eb827916610f5e30c85332282258a1eac35906c6090c1de8eb08657090c1b18359120e0cac9728eb0879b090c1b183591c52241c196832b017e01ac0eb8eb084871604257836304860f3427a837b07a25b8405e8907053238a42e3961c879b0d641de836284871ff412143bd810e1c7c15ec2011e81090e1de846082ef080482e8353048605dc15e8476877b10641d684af06c601842e9862b0b861c7cb7080bd0e8a241c2c984f511e611bc7148f3d1d9a14fc40889cf13a21b5c23a8c6f1336158c69b94cc86c7053c38f836186c62e8c257420d80224cb41e34125861a083459e86a9024908365bc85f700c21f1c3588419061a021c40a8e03172e3f64570820d1386431c2f78b29135e1ecc2f18359234508364b38c6f1182185c18887b2824b2de42fb841900c21f1c3d989af121631d44be8c430d620d240928ae11f120832092c30d2d520be458982ff16f217dc09281b30c2e1b741064125810e08045bc8419018a06c41278125079a41741c992a28693380c5dd8b96824b17dc03087c7010e065c20c80c5144204943f086db1bee1b1c2888823121a167c78343378ef2170c043841917160bb440a8b79175626bc63a83170fc21b6c8c4861d1d1a2e0c0d98ae104061a440d886cd0c950c5e63b8b3d08320c34043806107ba0c5c0578593096a))) (q (q (ReplayFast.packedGroup 6 0x533c1b9800f15de332cb454353821a083c164829387260a4a037c5d30f860b1414b93772592489c4e7893712ce26841ac8e37040a1c4482e803f06e618e49d1806f097e15f468f42c5858a273c637832b0f664a5c1ac82928657194c340839307550b1610783cd13f6164c3968cf309e2192a121c0c5010e01842e1803500c6043416182c515f62e445bc866902fe049412142c585860c5c4d68c230f86174ca5182c4862f3d645d5878c858b0b0c114829726350b0e1ac82bd1c6d08a61078f41076a1a443de808b08ca1a52037caef15e651a43b18df680c700d4086806f099a12bc20c84750836118403080870f86174c031846f05f60f7c21b8ecd1eda273c4e684f5119a239c10085970786046c12781b10366073c1d6907b1ac20c8451a837110ce3c8a031c08700c21184086841b08ea11ac25780350b8601cc4e789d5134220ec04b862b00c613d427c867905ba08a41e383cf0e6e132c0fc90ed10fa18fc06184990db607a424b83568453021c729820f04521eec70984870c46091621784d2812f0184230847508d60eb43158097078e132c47d4097875a18d4030808700e6273c5f385d308ea11ac729820f07460e4c6c6909d08ce030c2ce84bf09c230e464b849880e7174c3e189fb294634da037c035021a01bc0308087018a18ac039925f048a273c6378097072608040e78353069e06c406d96230586003a122ce33062e174c245872d25361c243688f8719e501ce31580c500de00d42e1810d00c6025c4d68c2300e614ca114c61f12fd018e04383930402073c1a78e1326ce018c4bf861f0489025e365929680e701842e987c3010e09744ed89fb2bee10bc39686511b060d3c4a791ad0ad653ba037c035021a18d43158061018a0cac4d789b5135a31d45ef8c2300de4b8c4ed859f263d01be062808700c218d42e1806f04d60b1403982291376293c5a78b79012e1cb4229406f818a018431a806f02fe167ca9789fa879b174c3e193771e9e276a195c7b30b3e561a18bce3313f61fa4596843716310b161358da5106610bc26a89db169e2de46668b82820b0cac4ed87c3184e2d52054cafb1e3a2baa038c373040901be5758afb15e6404457a40358ffa20440548071021a00d42578491083211d420d806f00b615941e395cd09e901be08680350836124417c8461083217c425784cd0152137403880e1075a018404387c30ba641ec0cb96390bf2034c412893f0b5100d60548071021a01942e1803515f62e440378b79020a1ddc5d586b1135e06b618b83370d4a12aca76406f80b612e465f8c4b00de3c12082cb9116f219a40d64035815201c408680650b8600d41628411084235947028061018a276c4e788cd11b231bc3d983cd0ee60a5c34094d5007e089c061818d02091086086806500c2021c06287c30ba609aca5189cf119a31bc3d986530ee60a5c16382f913760f34b0e441180e202a401a810d00ca2bbc57a8bab135a308c176c3d500c100d6086806500b612e42b28cbf1896018403787c31e0a00d2162c0a900e2043403285c305da0b146b28e0500c2122c4e788cd11b231bc3d986530ee61a041a08343007e07a4061833d079a58740358805010d0f360578f1f0bb50b1608682ed015201c40328061010e1f0c1eb89cf139a236463787b30ca61dcc14b868105f2080cae0803f2cb60b1496e890a858b022c1a195d901865474162833d22910bb65798eb915ce2b8c3b1908e81532044054412f9d7a41ec57540a98152118408680a9083612bc03885f10832019424882ed025e11bc1ef87c505f211d41e68061010e276c4ae85d3139a07a47b688e709ea0f0c0e78e16879b106c23783df0f8a0be423a84cd0c6a0eb40228061010e276c4ae85d320f6065c4e789d12c7208dc2fc88cd11b2266c069882d1f623fba097c461092212bc08680650b8604bc77c87091376018425d89db18822502097c5c308360be426680e1075a01cc35283dd00c21f0c4ed85d320f6273c4ea96390bf2233441d80d3025e0c74099848885db0be423a84992016273c46c834313a2266c4d087c11a6e34540f489cd006611ac2308e7b21da0f1c17683e10ca61a1467f84f485db11d480589d11336273c46c89670f8211ac31a83ad020e0ec44a88120815304341e686b10152104457d8b4f172219d417644118b860f3405484111c0a04346b28ef907ba18240328e3300c203144ed89cf139a275446688d918de239c41d85990b3e0d045958ae916922c5c8fa831b23065712208c7091df2043403289bb00c2021c0628e13097642ec0e7872d0d963c1457d8ae715c6174c61240a9879a01c4070810d00ca18d43d989ad136e2f1c41d80a915f62cf458982f9082238145948cd907be33442528133283245ac13a44118b8601cc3528a2307ba12940578593010e3cf483340a98c6a043403287b3135a2f1c61189af079a01c407082291c0a38cc6c287e900c2276c2ec8b0301522c62114c22900c10f56b6896b0879b497c086806500c203143e183d7139e23642cf859916562ba45a48b472a5e10f48628c27211e07a45a2865307c106b657d817f824a2e2a038c811021a01c425784910be21064230841b05f20f541e840718c560434032817f00e2016c25c966d0e1201bc782911680e305fc358862b021a01942e18169135a2f1c0388afb16f2) (ReplayFast.packedGroup 6 0x17dc2fd81650bc621d445588f1125616f402a825907fe110c0498e628c8701845778ac71d1e26b4611847d15f6451c1ea447d803a022457d8aef15f211f43768859175626bc62187d5027a190c030801d011226b461189b5133626bc621866913da2be420f85b915ca007c57393d92dda0c5442485e28cc34f645e28d448c872bec23e8aef158e007457c89ed00c20b6604488590dda2eac4d78c430faa04f44d68c230cd24d0c20f85b905b2291442396ed062a214a16ccbab136a31344cd89af18ea19a414182d90c3a1e4c15384eb89d63cea23ecaef15ea11f4338866f158e2ba41df92f888fb0074044914715ce2bd457d8aef15f21ecc4d789ad18ea310c9ec847d043a57445798ebd1a72420c67093d5027a1f6c0ce8c1288fb007404487b3136a31344d78c43135a451c57d8aef15f2190c69487d500c2007409e8af9158e2b9c9ec89ed0b72008c4248899227a210461183330c62137457589db087e11f473585a30029190e00e8af9228e1b6c35b8af5227a188e3aa85870d12449c369461f827a185c9ea82831145184604486550b8e304a301c08921ed17b61fd81c31f15178e044889f057231e452f45df985a145405285d90b6901ee044807b20b609e22edc0891079172e032838d128515ae2b583d08b8f007417d87a68b870fec0e1944c8b5b02243a693ea8947022460c8a9b1886343c9e7827b1212174c32389db108e21540af882309464462252c08907fa311c09d84a48b53007403f951905f6040458e4589903a00d2238c01d0922106423984cd0be22a44257439d841211c480391e10e5a0e7211dc0890ab208ec5644581965a2fdc5814571903a01c21dfc393103a0efa2b5c37109fd159e00e808916622ddc35b8bba8113022400ec8150039157e2fe8f3f082a1afa2a0c5fb0c2d14f64048b5e8163237442480b103860c7a29ac39b1b3d14ceb3192368a13030c0f491e68a034ecc17a40df874a037a279c5d3167d0a8e586965517222c3459184430545094ea4686c083df21244278253113e22441a081ef038d0b6e2188cd1090e061c16d8a9689e304742da44e38066413c24c44dface21dd448544d39b9a29a224bc1c307e24372245c96d078d11961c3966688a717dc37381bf0c2d109600d8017003241d44f644218ca6320434044118be22a4a1f4c37d0a810f365a9944713f50e9e1ac80351c6e427406d847086ff1f645a943738fd210f453b436f8a2219b21a9c12326b50d360c38a7a866f1234535848886570b547eb83f304f10bbe34882091f890b2e25783710bbe13e416583d084f30bbc13c40ab92d2227c055892523f10b2e14984f483470dbc0e089af136a306462681ff2d05026e5d589af18ee31d4429836b1dce2f7404d81a285930bf477342c59052180a161c3671ad10a4610e83ce84f30e9c3c8424596de3c0432882090745090e46e82b8846f009c42b415199f6402c398909b02ce0542114c43707be0bec18d8c7b11920b3c6118ff10f49088617d83e9044108163b286d32aaa09e47c3868521d657dc7bf41afa4260d5a0d6c8a9108d065617e829083132e0c9b085ec82ff1f2c08c93c2829710cc78a4125964656c45c241119f0e2fd204dc3f30135043603f835900ca0dbc27d90d281831f040af87470d7d01ce60c82cc80df001c251815e80c70e4c82e401d8ffa204400e4035840a0dfca01401d806a170c0868063010e01bc25c8593287e007465f897f084a01ac709858303560d34990887b2745007603185c300de12e42c9966d00b6021c01a810d2abe0ed40208eff01823d043f8814b035e194c77c83d900e612bc20c847508360f1c27a801d08dd01ce6518061018a01cc5c896a9170610745c540739946174c98d406f810e01840318035021a01bc20c8475083611841d687c30ba60444039846f0a8e0bec1498237078d01ce3e183ad021a106c23a85c3006a01cc4e78967024a0d4c14b83c711f64df42fa84bf03d20b24a028393115e05de0d98da2824b27344be89cf12ce0eb423a84af0066126432a8d3723de2fcc27a824f04020a4c0d882971a910446037846100c210642e987c3075a043420d8475095e1334043819707a20dc4088846f05f60f7c21b8ecd004a41ec4e789cd13aa17dc2fc88cd11ce20ec414831b0786121c45682d50d79044603783ad08c211d420c810d010e01842e1803500c601cc4e78967022206541358593095612d44dd87e10d4a1b6c0c48d3d078d0446230841900e627344be83d1075a11d425784cd09ba00cc24c822929960a5c08883c680df0434043806100c600d42e180c500de05fc0bb8afb167a1aa45c88b792d522ca45d5866907be1f2c4d78125121631dc19b86111ec505de71985d3035a090c14b929b139e259c63787b304de0d641028711007e05dc82e810b06e606ccb1182cb12aa332c57742438ba6083c19582931c6e4a5c49b89ad0e5a308c328864b13b613c412241ad8ba638cc24582c5139e0a5c964896718de4a5c49b803f07260814388817706e606cc5779469180505fe03780c5021a021c030803505860c5c4d68c230b46108c558406f80c6170c086824300de2bec3548b9116f22eac33489af02fe04940d6406f818a04340438061006a170c3e185d300de528c13589cf12ce31bc1a9829704de1ecc271803f0726081438881b30216)) (q (ReplayFast.packedGroup 6 0x89450a8b37147210bc8ba8d8d07263d62112c01d18ee310c1ff866f044a27f4595837f07ea57448db422581121a2c11486b72ba2089400b89f906b627c21ffcc77188631d421285ef044a0ffcae88b350d6e37ba1ffc37f0b3e16021bfcb2b17ee2c02112c0890d16308c1128229977600aa112c6b72ba208942e98580844b02244428d84839706f40498001135e09ec40e8b23003e2d642cf8b491eb20e9402541bd803a00040498b8f07fe2cec0de87b30cde2d3400e80890d162d742e985a315860efc01f81cb162204ecb1c84b501860cf403541bd803a2e3c4d68b5d003a24cc61185d313f6276c396842f2a82082496b8357097e47c2095c9ad0ba61ad450b4001803a024c0008b7716f22b54114818524d200745bb8b311bde270c63789bd18460c544e3883b11da23345b9863116a6174c2d18155025616e440c850b142d055602881bd05ae39b4191848f05fe061c8b580b68257007404487b316622ddc2e989db25a605542dd835d0b620894095848e82ab007404489fb0e5a174c68b831516ee282442394df001215140aa8b70845300740448b7316ee282431886db0d6e1ac41bf865308c62d4c2e9881d0b0e2cc4934822908fa14c42928ec9107108a673c8b3115aa09cc0de82f304523f8c58e447d8112174c60786fb0c8e16ec4c189bd11b6262c3a78a1686ff00745b98b770d6e1d5436d8ad50ef62ea458e4185903a2dca000c09300021a840c241e7895620046164185803a2e5c5708e8f135e310c63a8c770382183c063cc2f1679000604980c703ce000434086710cde27a440e8acd07ea37bc4e189bd138e259c4668c6f184623b441d8315030a220445b83f31bce029402981870b460dfa1f9c273038640048b08f63015e389c30d4185959a00242b1875515a2174c4ed9115085e216c56540a5811222dc49e88471bce16ec0c2812b0b4e174c2d84009862a207c518843f1bd5000604486310f6626bc6218bbb000200245664001811234a42dd87b3135e31d47e585b91886343c4258911109e22f444c884710922eec4d68bc7184626d4626890918ee07047ec800127b628d47a68c9f113e02942eb9019126d079e00e80c701262e3c3538adf259a1ffc3d982710f5654dc2fb85fb0bf226bc2558c2d0eaa24247b580af07e6079c59d82652a625c520f3c01d015e1a9c3d989ad184626bc4738adf08f6079c09643f381120074296852105c759742d741e784e65c52096c01d011204e450e884f108e22c447a882308020294b2183cb0fd20abc12c40c781261b6c063812d0d6e079c340862308c5079e04486f70df218c43d989af135a26dc6378c75188631dc484827b184620ec3238425109e212442388bd110621cc0f383f514720c5421f889f0bae24dc2a982e31bce061c75f84f085c70224685897b0b69079e04486f90dee1ecc4d78c430c8e212c488884f117a22644d68bc7184626d46268c7718ea2b34000855905c504b600e80c7012628743538adf259a2cec3d98265135e26d44db83b718ea31dc4848c4d1076079c053801d16764224096954083cf0224029852f0a62149430c90750bf617e480a85b310ee0294414412d803a2cec56f86a704e61b9c8448fd303ce2e2421781e9280a4b62053c01d01121ecc4d68c23062a26dc41d89af121231dc63a8a1d047611f41f98fb11a160c6c30c80a7025a04cc17e849b091216c424f843f0bae32ba23ec01d01120c5450e8a55108e28c4b75881e8477007450e812f0b7d031e049863108f607fc3d980c7135e26d44d68c7518ee31346118bc7084a0ffc11d800905c7022437c87b3135e310c32386f7109e22f442589111132212437289ad178e308c4da8c4d18ee31d40e080010b923d343e8889f0bae285a0ffc81d0d01031e044833308f6024c31887b3135e26d44d68c75188631dc6268c23084a0ffc32386f90dee213c4258899117a24440008009903a2b6a000c1c127b60b8c11581ff001200042fd8e1d018d0ffe00e881d171d04ee3448fda825f04ec09e8322812700743188af913da2bbc57d847d15c6024c10e812f00c20f5604488590dda2eac4d78c430faa04f44d68c23215626d44cd8669268616e41ea884907fe0c542f143d5811221642dc8bab135a308c8558bc7136a266c4d7890918ea1bb4334828304fe420c67a878b0f5617e40b285e310ae249446e88970a2a5a441a083450fca392a097c061003a022457a809308fa2b8c57d8aef13da2be440e8ae72da216f43378ae90c3e0f544e789cd13aa2364621890912fa20ec9ec8023140622c445e8ae50cc204bc3e946618eaa2bac2d18aab007e17a62bf815580ce021a097c01d01122be42dd89ed0b72212c423821d15e63af43218a310e92176419b812f02aa0c1418185e88c87022436086bf1f3e14440138fde87ab0f5457d461f803a2bbc3378ae908fa2074b68809315f62be436d86b70c161d54575907b0b46359455590bb1fc600fc2bf895a8b7b2bec3d989ad18460f521ffc0890f6626b45e38c23135e31d44248a45112a0c0422190e31fca25440fe4093803a022423e8ae315f62bbc4f68af9158e19c474789af136a310c4cd86430dda216416c87d5027a1984044801d15f221645638e8f135e310c37687d513da2bec16c89ad184642ac5e389b51336239c63a8671011204f4376861f0f56) (ReplayFast.packedGroup 6 0x2dc44038b73024a03c446b89af0f66194c3108b53062e02941498b3124d2159c3b9902b02ba270c4e280af119a23044c0831b0c0a079c5378bcf0c96135c103895a83cf087403086310e5a1dbc3b8800f031a56ac06183451d8a3c4c0fe86c31132143c03e4125836a1ecc4d780f1988620242b340498112000403f8061009219a45d589af18ea310c63b8425024a26c43768859045209ec7a486470faa16dc2f783dd175626b45e389b5133626bc63a86690fc618c44048b1501e22b340b781e715fd05be10490d307263ada067c691044e11b4067412580922eac4d78c75135a2f1c4da8c4d000201fc092816f0476099600e8f5e847700743b2869126ae033c588842f05f257620b7c01d2a6e0526044801d02922e22092c01d0ef201fc56f92cd1f122e244048765167606f4b4181e921d6192c1d184d72cf23922024c01d04760124000807f04ca194c1438635059e04943b29023044e033cb4d808d02de36a428c8a42824b00740448b850bee04940808809161a2cdc17c8c1517750496591812511750b3e36d86b72aaa408c1139513019e5a6c0b78da90a310a1e403800084cb022403f87b3135e310c63b827b0bde201c5c28b2310121d9459b83f517763ec436d8fe312165a6c17c94b08477000411d88070d0108ee024800100fe1ecc4d78c75188631dc403880915b614ec59b4149935e26b4485942505f21362024c001003a201c5c74001803a02243188093000201245cb8b79136219a4376885917562cf44d789b5135a31d4621827b13362f1c7a487d516520ff411d85290a5a405c9ea8a5f0f26187457087ab0552052400f82df162622dc1a08cdb11ee058c228423b811200745cb8bab135e09ec5948c431e9226b45e389b5133631d451086690bde21642db89b1167a1bb431880f115c2007c58981e785f2072e0e583290f15072e42789911b9a209c6da875281e33a340788fd880bb022402e404980920182079cb19003e2c0a024c0f30002024c0f38049039508a604486f30b7234a20f3d64b0259068e04484290f6626bc63a8fcb135a308c4da8c4d121207047ec93db13ee1eac51a85df10a503ce00e80491ebd03be00e92648093000404984dd009203bc09681a3011249a45988a0900021de4049863116a6174c0f3831705262c1c9c08bf7087a2754466883b01e5079e04485d3135e26b46218c230c8e3d243ea8c5b130a12520d1c09300021374077812d00921a440258dda825b19a40d140ef803a01240008b77175626b461180ef16ba00744fd89db0e5a4d5caa040ef803a0124348804b2841012604484dd00021de404981b501ae1ecc9a189af135a26dc6218c23107604b43238f4903462b54077926300922cc493481590b725bb4a6f40ef81122c7450487b3135e310c7a48647135a2f1c61189b513364d0c26e847b01de079c69487d50b720f74424892f007a3e843c982b9059e3d34583845713c21e320f3ca090db61bcc4238849125e00f472a885302a659845d440ef803a28244d68c23136a266c3bc8b7124b254b467d900b01de01ec2ec8a98834702243d989af18863d2432389b5133631d49a189b10dda21647e585b9109e212442588bd125e244401e8d8f14be1e4c0e0835e825b00740448001036a1ecc4d68c23136a31344d78c77268613740498631143a2ddc56f92cd025a5bb416e831510ae08cc429889f1086225c00a90d711ba0dac17c81a2825b00740448b77000206d43d989af18ea024c56f8f89259a26b4611890911ce31dc3bc80d703ce1ffc7468f6b0f5617ec2fc84ab185a02bc09c85930b6e45841398401025a23bc29088732029079e044801d143a137437786f1050e08ec3d5800b0c32127c17141cb9686167c5a941bd803a099459d40f18f56079a052c7b3062e194c0258634800301840498001014a2de40de801d16ee49a45988b7316a6174c0e587b30f1a03c4112c59f168503c600e8b7316ee282410e863109ba19f44bc83bf111a2c1ca8c843d149a53ec0788a88839702244d789ad1886308c2b395d1270106f6052818481df00740448b77135e26b46218c23178e191c3e988fd0ab23d342dc94df0bae1d1c3f340a5803a02240008093014a2e443b4969517162c4c2fb82f9103a2cf460a8348814b08940e587b3037a000404980a50c6a022459b83f516b23d642e9829322ea2c34a7d860b2d0d029611281cb0f6619bc0de80010126029459f89fd165618ac2e983f501de53ec217843d0b320e4c6c640ef8d6e182cae88a4d0b310296044822503961ecc3378653037a000410e80930b0e00ac1fa82291776270c4de89c712ce2334611883b07e60c5405280ef2ba21d541b980890c620b8481682a912450b86217885b1c0903be0448b570ba6168c9bd83bf157902960448bbb137a308c18a83f51386233423c89c7107623b44e289810bee002444088b7014a379c029850b030e2fc436380ef0e921d1c867801305c20aec8164229811206f404981cb0f66194c112800100560fd436d86b70dca1be437b86132ba21d5473c82cf045226f447f88c90c8e123c23c831b0646212c17f80ef1e3108a6044863118462f1c18a822913b6248c2ac8b0284532ea47024225839600043d98653103a18d418b804b874a1c646ce803f0096583c06d857b001d072e0de8001012626bc4d68c6f0396))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ebc4d68c2311962d4a028c8070002004c5778b79103a01442b389bd18460f3403040518112004c5a9881d16f200045b78051126a26bc4e687b304de560c3c685871fd600fc0b884bf011a01842e993810b3a1e5c061833c80a30074358801316a620745988b7716f21de40008b6f15de310c6f786db00a21ecc13786532b061e342c38feb007e05c42b68dc680a3022462188391bde14c44d689b7184620ec7b98d7d2de2227c429893b11021bec0288a7b0b46061a022c0890d6e310c4be86471a7223f435f85b9109614440ca890a80270224000801300c201fc0228657018e04b43d989af18ea310c63b8cb1010a191c0768d0f166e008c5dd88990dee212c09c812516b104e632b853a810b0004009807f008a195c063812d0f6626bc63a89b5189a04e4044801d043a195c3d989af18ea31dc59d8b8f100632c44db883b136a2f7c4cd85f516ba4604485814918322c9c17c8b1108d20514b4d838b260a1db4996869b25e6054c268832b0109051623492e6827300745c78b3b0bea01fc56f92cd0ffe06f4b41959f24b207a40f984ab162211a4869814506ae0ed406d85930eda179c3fb412d9012004a063c8070025026e04489be808b00740448b81100e2df44d891e8802700740008013008a0a5c894809b01da031c5c840ed81121ecc4d786ed0625031e04d82970f6626bc4d68933184626d45ef80610112007414b85f5194231d465880ed27fd026e0308b7d17064d3c096404580260114000881d0136195c3d989af18ea32c40638afb167a018404486570f6626bc6218bbb0dee17d463a8073043a191c011884b113204945af412f8eb208d2092c0890cae1ecc4da8bdf135e17d460c890b05f206542678d73056607ea063c0c700c1024604486570f6626b461189b517be16b44d793cf0bea31d46218073136e20ec0928091088242e46d88336824b022432b85f5194216b42ed807d07f222f49f78c46818f022432b87b3135a308c4da8bdf0bea32842d689af279e31d462180731266029c57380ed1659026e0308001103a004c5c1809b135e1eccadc8653139a01142c38b8316aa1e0c2e9803f02e206242bd8e2f0b8a50d204dc06100022bc45998a0d0ef22d540448c431a1e37bc37b8647105e21b443c80231322212c4248c7707ea3ec4670827b1212174c48582ff032a026c30983230b4602da04dc0890f6624dc4d6874f1846047424a850d0b6901ce04486f90faa0a0c30b40498112195c3d989ad184626d45ef89af00920fbca2940498112310c9f386570bea32849e7885511863efa009c01d011200045c085f50cae2e5c57c8a1d008a08743d989b5135a2f7c61185ad194201240398b3b00262e3ca2f8c27190a24dc0b3843d0592026a009c01d16761ac432b87b3135e31dc63a8af9143a1de40098b5d011217d432b87b3135a308c4da8bdf194216b46be8084802700742fa8657143a0bf40dd801307820c6c601861902720afa042c0890cae1ecc4da8bdf135e17d416683a905f2242a039c01d01122e0432b85f50f6626b46118b97136a2f7c2d689af143a2d7440e8b8f28be26a4613893702ce01ca024c01d01122e045cb87b3135a308c4da8bdf135e287493b8b8910d224dc3f4816712d624945ae80891942215c44b897d13f606841664045810a011400091932b5a26bc63a8c4318ee012457081c1018e56b44d78c7517062b840e08c5f0c1d012600e80012326011402486b1010a56b44d78c75188631dc6588125025e26b44998c23136a2f7cb0680890bea328463a8cb102a904be0448d0f16fa2b5c37688590382405c09788a3108e4d0c0d1812c824b0004ad689af1886464c63a8cb1136e20ec4d68933184626d45ef881d024a02242fa8ca10b5a1de40f380891886343c5688acd1afa3f7442a88531db2261a0f3cc77188631d40e08c2f165a05560768060824b2ccc56b86ff1fb903b604485f512160bfc2514085803a01140009193225250dc578808515d5029e04487b3135a308c40b884707f2514a042c08915f61ecc4da8bdf135a308c6508ac7135e31d477589ed103a2b9c6be885507f20c646234049808a00040428048814b02244238415115257c2042c6b7244e464cad68fd9135e17bc56c404981121adc000919315f62bc45798ac7228a1ecc906893704be26bc4d681f103da31d4621897d184646244dc8dbd17e22a4c1dc8a84808b00740448001170217d45cb92cd15be2be450e91932b5a1ffc4d789b5135a26dc63a8c77189a2f7c611883b1dbe16b46508049010a2e3c022945f220a309c6428c53126e12740b388d101362a62042c089003a1ac45c08adf259a3b7c29785f5194216b457c8779103a2cec0428d7d16b9021641889890dfa0fc416b8a7b200205540768232809300740448b8118ea3b7c29785f5172e32842d68a1d24ee21a45c489370fd2346479f941f0dba059cb218a99059a029c42e4001803a01245bb800100fe029440388090eca2dcc934812503ce1ecc329862114de021411341e7811200745bb880924d21d94403807f0c6226bc4d68c4304f62f1c3ea8b1d0db643f40678fe31f0e0bac8758245085e07a4583951906810496044801d1662201c5b98b77036a2b543d9877b135e26dc58e8c4310761f548fa86db085e03c67f182ea814b0074044804916ee000403f85a90d6e) (ReplayFast.packedGroup 6 0x276c4fd868d0e8e0dbc06040b780260b7c257841908360afc26683c7016e3ddc24840b78026106416f84cd057e0eb420d84af0bd61de41cb82c108c20f1c2fa80610ba6057c1fe84f503821abc3728bb30dee0c8c2dd80511096120c43589cf13aa23344d0836b1076342c9f182ff016e203444f415f88de106415f85b722c2218c320870704c6270c4de872d0e961d3436a836b184623b428282ff02be0b321fec01308c2133415f83ad083612bc2f58779072e11bc16080610ba60f1c2fa83fd0d6a170c31546b5878253ec4e1842f12ce1d0471386148b871b6c2e1808d08ce1d042c984b50a3226322e1c6db09431d645d443fd8026133415f83ad083612bc2f58779072e11bc16083c70bea0d04235812f0db62f4c1e085c30252157c4e1412f825e119c06d818d23ba19f40ba8ba90f3617ca097c759025e003c36883fd1e7a53b21fed53109410d062c386a3007e05c42bd8e2f28690c8e43186c5138626f417e82ff119a412c47686bf06450b0600983c7057e17ac257841b075a00cc24c80110582170ca2685ef17de08440dd890112de27342898340872f0bec13d84371202273434c902d06522a243018a9d055207040e18ed885bf004c20c841b075a0afc23082df093217bc4e6881d08ea4044030437388ae0f4a16fc01308c2106420d83ad057e133440e84750a5e1bb42e1877100c20b7c27a81c1289a0ff41b9849105f20e5c35a801d0bf617e42dc8849108e015c15c8a35122a273c0698967119a23646c7831f0686041c22580b286e70afc1d684750dda0b7c27a81c1289a0f7422b845a86933ab41b942df857e0eb423a86ed0b86246423d84cd043a007c24882f9003a16e42dd8849112a0ae44e789d112ce23644cd82de857327ec1a482b88ee7308c49987491e111dc600982bf075a106c20c881d08ea1bb42e186b108c2133423782fb25d209ec1f589c3137a2734a2688e50e9206ec03089db06d6235446e88ab0edf046c26c47698bb21a623b1c65319010d065428da685bf22e41a0878b1b760b7a1a0c73f05723e6422583408abf259c6728615109612b40ca836a811302242af42538112094a26fc08909bd131e04488a484930224124406f811201ba120c089098d05860448160827f022409f417d811205f206cc08901b1054604481508157022405541078112041a00ec01d0481191e0448646890b0074242469f803a1a7a3abc01d29ed1d4e00e910e8203007408042c1803a0b02108c01d042108e60448238808f0224023425d811209723a7c0892c410ce60448338872f02241cb41eb811207aa3a4c08918b51d1604487c88e8300749e6472b811238d2394c01d29c5079600e81e48e4f02246a04725811225c2390c0891e6d1c760448d388e2302249a0470f811234a2172c08905c91c260448c008927022424947038112309a37fc0891fc91bf60448f4c8dcf0224aed431381120c4a372c08921011b8600e91728dbb0224b7846cd803a517a363c0891da11b160448c948d8702246be46c181125bb235fc08915291aee04496268d6b022475746af81124e2a356c01d2a1d1aa600e8fa28d4f0074aa046a5803a5aea34ac0892ce1190600e86408aab02242aa46938112311a346c0891a2d19f600e8fa68677022419d4675803a41b2338c01d2c1919a60448d868cc300743624621803a54da30fc01d2b3d183e00e92f28c1700746f446058112542a2f3c08929ad177e04493a88baf0074ab745cd811234522dfc01d0dc116f600e941c8b6b0074a7445b3803a44a22d8c01d296916be0448ec08b5b0224a5145a98112458a2d3c0892881165e04492ac801b00740064585811237fa2c0c089270115be04490b88acf02249d5455981124dea2a9c08926ed14ee00e92768a5f00742e645298112165a292c01d24b1148600e85848a1f00742b7450d811224da285c01d262513c600e92d489b3022498344b7811249ba251c01d25a1127e00e926a893b0224491441d8112107224dc01d0d4d1226044911888fb022480a4473811244320afc08902bd10ae0448efc884f02248344425811243c2200c08920fd0ffe044905a87e30224507415d811205720b2c08902c90fbe0448f48879b02247fe43cb811237921e2c0891a1d0f0e0448f0a878302245dd43b9803a3eca1dac08911bd0ea60448d00874b0224523437f803a290a1b9c08911690dae04488c086bf022460943578112242a1a4c0891afd0cde00e8a1c865702243f3432981121fa20f0c01d03c10c6604485b0862f02242d742eb811216ca171c0890b690b8604483c4859f00745c442cd81121faa164c01d16210afe00e84728567007459d4287803a2be2137c01d1585097e00e8b8e848b00745c0423b803a2e5a11ac01d1699089e00e8b5c840f02241e541fd81120f0a0fdc01d084d07b600e842a83cf007439441bd803a1caa0d1c01d16ed068600e8720831302243e9415581121b0209cc0890d7d04b604487d4824b007456f40ed803a2c9a042c0891b4e48a44e68f9f26bd014637c84b6802700740448001002628245bb8aef16de01445b98297175e26bc4da89b7188631dc5ef883b1e9201841148647109620bc4248887010a2cc49348bbb0efe2d4c9dd81951ffa0c6c26f87b722fe0b740ac88ce810b2024009800100a20212063c0a700c102165b78b7316f2)) (q (ReplayFast.packedGroup 6 0x31dc00187370e0659ec9a1832b02ce28044248847109e23e444f887308522244855872b28b20ac402e869b038e1eac2ff831b063e14543e8847c855b0be43d98229268612944d789ad1886308c5e383ef21561bf473f40c985f2212432e80c903ed01ee028808b00f627b403a854915f62b943d9841f00c101ee028847b055a062c4d789ad18ee09ec5e38c0d163e2b2c58c807b1aca2bf40f99191107e0e8466d407b88f60ccc03d42ad802601441188baf135e09ec58c859f2cda2c5a118c0132cda1aaa03dc80900f5077e355814d0f0501ee32e8baf135e26d44d68c4318ee09ec4cd8bdf18460fbc6068b1916521d2439b87030a1a177454c83ff05621a6c31f87ab0996129413c405d8cba1cdc381850d0bb2113402e81f100f63cd4273863e831728ec5d78ad681ef59b4abd405181163d64045832901c2022c5be8af500a2250c99989ad178e308c4da8bdf189a04bc1db8adb0cca004c23d8745170a03dc58681f31c5a077c37e855510ae290442182312696005207bc19308ae0a2c5ac84092052167c70885c114522d2407b8e071f550146404808b05fa019457a8379157e0ab45ac859f16921c640c58d9d16fa2dcc2fa8a1517220184028934508ae09741ab830f069909762e989cd04ba00c21a6c08b188612dc1a9803080a3174c2fa82fb1cba41ec1b5874b11aa270c863864700a10d062ee84470d310bf604582fd00250ca64048b9085fb0bf45ac859f0aca2d2217ecabf0b4a59b45a442ad829a09f69a58b4883ef213c4258891038e435c41440c983ee36ac1a280c9154904be5be8b2315b619943bd408b811601940978631103a1a7c13e841b095e1d0c27c83710e5a1d543ae876109ea13ec1e8803308324784233912308dd09f6045881d00ca0e9c097417da7660dd420d412f900e022c17e841b0ad60bf420c841b057e022c40e84f9095e17ac27a812f02e20ab403041718e02057e13e8086825f0bf420d808b103a13e427a8461078e106415f8065075a05c42358659025e126410685ef12dd04be17e83c708c2022c032841b103a13e427a817108d6132c1d686590bea0afc2f584af08320ccc194846f00c2174c0af83a9025e1b6c6f7817d29f6270c4b7843f08820f2c7738c88865317d421b82fb20f6018217ec08b0b12022c40e8e3705fa2bac032921d02e305c4351857b0b8a0d0217ec5710117201c0454149859e09142fe8148831f04840c7885682f3320484983931ae2363205cc4a3011b276c113408b82f2207405c808d00b60bf461483af0c560ca40c6808a8653326433f907903221c5c0359585010d0bf605c808d00b619fc723417981721b8c04640bb80b618aa045c08b00b619fc61480bb1e1e0f8205dc67f178602ec0bc833c8383016c72940bb8cfe3a4419487a0811b018405c82fd03820afc20d8419078e207425785eb055a133425782bf083610647bb84910e02040c1a6862b08ce02340c680db23ba02ec33e817514520dbe035851910dd0d3638084a0855b0f1c26682bf093200cc00885fd078227144de8981184618143d78139062a369c6f982ad0a2216ac42b819518650b7e2fe89af135a310c4be8c231a9604e42d58da68383018405c881d05be099489e925f0d563dbc31580e106de0d340e0436f9ede0fd4070834d0f66198c59f85d306de0e4c043827d20ba1b6c21794fa869b0fd44d789ad136e310c63b8c231076191c41c83c108f20c5436e88170b7222041a68846872b08d42d2826e86df27f47bb8b0085fb018417e82bf08361064237827b139a2074257843706bb276c23043298b8a2f0a17ec06105be44f492f82fd04c90c8e2cf823485fb4ca413d86ab135e27343d9881d1ede3b3433184f285bf040c05c42c18b4609ba0fac2f903e905c62c3817085772c5458f83e915950abe3328663159d09f634b8d6683831ecc0b0c3950d56167c24040eb9a4e211c2dc81888173201c05c40e981d62792060c2f90dda4ba413d827d04360f2422189c311ae2734157873d23da4c8c0b040b9818202dc32980130832106c1d682bf103a12bc2f580b901d2118427a81c100c2174c0ab80330caa0f044e189bd12ce233461188ed0c36342c77b835c8173133415f8419095e12442f882f9017228e432a836a81d3004c15f841b103a12bcae88061006611841e085d3137a308c195872d0ec5030600983c7016e106420d83ad057e1334060849105f2207425785f11eaa2a243198613065225941e040c1802602dc1d683c70cb211ac32d841908360afc060881d095e17ac07480330932004410883c117de270c4de89c712ce2334611883b07e6180c1958df30aa20aec17e8e4481d30afc2f584af0836106427a80c108de0f1c2fa8779099a018423085d302be0d041e885c3078253ec4e189bd138e10fc2208967119a2f9c1e58c231076205c1f9917f116e25a46f380e90b3903063bc82bf099a0fac1cb84fe816f0b7c0f082df00260afc257841908360eb426680b70182124423884f50d1602e432a8a4c8173133415f80b91ea9030605b8013099a0afc1d6841b08320b7c25785eb0ef20e5c23780c109ea1abc36d8c8f0065030600982df099a0afc1d6841b083212bc2f58779072e02dc23095d10066126432a83c1289a17bc4e189c5137a06ec48089cd119a26044768603073a0f448bf80610ba6) (ReplayFast.packedGroup 6 0x1562049029149e384425d8a3e807b115c42d40058002106415f86411a960f7436d88d306e500064048005007a0a1c00085cb04c9000601e8227000a000402d8322807b0014054803d15f62d7c2e592e2807b02a403280f315d603dc002803d00b6487201ed21d15de140417a808b15ea27b4002806506b200f40c98ae4807b01842e984dd0dda19dc260803d132e27343a4834113b6178c4878167138626f44b388ed00aa047c2dd81150631015602a8476823f21242dc83c3049211cc08f831682cf022c407812d0b721a1a01ec00506b2019403084dd0dda19dc0458c7518864f9c40785bb0b72212402b8533125e24542a2803d1b1e230c11189db1a661e4a07bc00515d62fac90e80050d22012c97b40f38152019404580050b96250c05a827d01e601842e9859f003e2d0c58b86ed07d653ec21790a881e7022c002801f04fa18d41998a0101e64fc459f8b5304f60fac37692e9132e27344e189bd1ef6259c46688e501ee1ac4030814d0bc622ac0ef8167022a13640dd854083bf09cc0e1916106423a1430e41679156259c1f5855f103617ec3b7414d888e1da207bcb570a3e1cc4a2b40a982ce03dc0458061015227b457a8afb15d62b1c2e98a3b0cee14344d6841f1d72308c57280d78b5a021a054c14d00c203dc002800103be035c02d808b0d9602a20efc0050002058e0458b5900b6167c5a4414d96be058c97140d7811603dc06b8005034a053499441a5871e064e64191a1041e00c207bc0f702cf18ac0b1c005029b016c00040a98152166207bc0050002037e06f825681530be43d984a5135e26b46218c7718462f1c1f78017098e1bf403740a3840a2d5a037d3430452321a005c1f3135e26b441f8357178e1ce42958344800b2024002808b04be0914143800b04de0de45d789ad184608ec465822680bb168c11340518b4a08d2005c8090116001412f82870016250c122865d0d9a08ec2868099044d002e404808b000a097c122865d0d9a08ec113800b00ca0264286400b800a089c0288005044e0c8c002808b04be0a1c009822710121b3411d81a3048a197419b800b12de273430785950655002e26e85f518ea0d5c18886170dde018400584cf11f501460a68322800b01744d2805d000a0194578894303be0174002806515e2250c1bc8abb16aa0144045829716de1bb403780610146167c5a240a388ae2d54578808b1b3a097462185ef025a2dec03ec3dd08b501be028805d16de1bb40028af106f22aec045829700ca250c5aa819306ee11ec58f866105f609ec9748997139a270c4de859f0e923dec1a08967119a2394355885300fa215c44f8d9d142622dc49688b11236030c057832103860b943c9878b007a1cc402986bd10364ed400387e50ee50176002806500a2022c02e80750b662bec0018af300de115c57585a30b3e2aac5748193014612e465f828b1c2240a44698da92a0a0f6c0ba85e481472bac03a808b0b66053490e406f80ba01d404585b300a22bec0018af31d7627b432e800515ca2bac0378ac70a02018405485d3139e27342cf89a11886242457493bb1e7e3d2c25c8cbf1c2218bc05185b9147a5af410f40a393ae0c6408d882280df2bac2cf84da80bb0014032805d12860d6422b905d010d017600283791286019402e806f10122b141588b5e80df014402e880916525aa40518b7880bb018400283771286014432e8065066611ec39b806f01ee25bc4cb89cd065659ec49085d90d922c640a68445167e214c45b816309ca01720b1c28105ca1e4207bc94304f612140a6932880df1f8c1bb80650666022c03740a38bea1bb4863807b86d6270a037c7370cba513c338827b12de2734195844506821d242ca805d8c7e18e40d28ee6800b022c00280750a921ecc4d68c230152018200cc6f50f1609fc0964005800a269402e800516aa01442e9806f00324704286406f80ba00145aa85d30fc6283403d83b700a2022c39f873d0146062c56b89af135a19dc6218909184624cc11483ef0c8e041402b8e7f02c62474244859f00de1dca051c00500a201740458013014659b458495af0559028e0ef801280bb00145b14019802603dc286400580f60edc009860900a211ec32e8baf135e26d44d68c4318ee24245ef8c23178e0fbc03082290c8e01740f88017108e212c0b3842904b64eec0ca84df083a0d5c03c80a3000a267c4048a76800b001400b884b032a20bc436884f1122212447c8ac9038e07dc0698019193d028e002801710960654417886d109e224442488f9076e182423d821d038e07dc18f80a30b3e006458085651559096e23d83b700ba14f200cc2751d8a114200bc0170032327c4f8416780c201ec23d8051002618241db805d0a7a07c45d789af1886191c32e822907de26b45e38849154a059c4048b1315c20354b1841f188f6004c30483b700ba2ebc4d78c430c8e197411483ef135a24cc4da8bdf13362424199845710122d7c5108849108e212c47c88a90852059c57082fd27763cfc0ca8829083a096c03c844f04f2174444f82d303e20ada13cca210cba167c13c84d10b4618fc2ce8509158909e644f82d304f101e603c85d5022e145417142fd8e5a216c96d4167802620240b342b1829a4b8a0b3c59f2cda2d3a02ecbaf135e310c323865d04520fbc4d68c23136a2f7c626899b1212))) (q (q (ReplayFast.packedGroup 6 0xfc8df810b01521784af740a98eda55843fb800f1d465b3a01ec00500ea018c017802506b2000427c84f5095e0dc41e8803d00f311a40a283510716036c3b6403d80c6001403a8001095e00941b883d109f213d401786b100c211841e3808b08ea0afc2f584cd08de0bec13d80b1132e0eb42b2846b00f2270c4de836b11ca23b42ff860102fe00f48568045015228f426c831905d622c42e889270a2900f6237808b08ea0afc00085eb0e761ce4336811b0a5210bc01e407980c6001403a8001095e00941b883d1057e11bc1e384f909ea022c23a82fb01620eb42b2802f078220e436d85b7010e00f410081cf0fea1fcca1481b10da212ec1309455286a01aa012c063078e022c23a80250097197c23585792cda0a5a012c025005f001403183c700ea022c24c85c7020214842fe807a804b00140318461078e022c23a82bf000217ac25784cd00ea00942348089075a17d437686bb0f9a169c18984f51386235c4b7814506d63e2c2f6838b05fe1cb42b94025800a01840318461078e022c23a82bf000217ac25784cd00ea11bc17d827b120224d44b7814b00960f44012802f00f2270c466836b063a180409f8969179a039203cc06308c20f1c0458475057e00042f584af099a001403a806107de0f0441c86470de6015442488472776227c41184d10c0218e2025c063057e0004257808b08ea0f1c002806108de01d417d80b1075a17ac13d89010296265c0fd86b1099a01e44e189bd119a0dac4728c070bfe18040bf80b7215a011402586db0e1a384467f91610322503c27a812702e600f2022c5b90b76211c51e8044816f0afc39c8aa50cda22ac08d86bd22f101e60708063057e0004257808b08ea0f1c002806108c201d417d827b12de24042f584cd07de0f0441c86470de6015442488472776021c44188a90852065c51e882309b223a447588cd06d6231460380790f6d02c62fa807b1ce101e603c82dd119d018e0588001000a01d4038801301160224031824504be03b4113918307be0bec4d7814906ae31dc7ab8f63036618bc25c832280c70014000807500e2004c04480b100c602dc58f823104f626bc0c540b7800a01d41fa800100e2004c030865d230608a434989af136a26dc2dd8c4318ee09ec04d8bdf10760fbc23c8b1900aa212c9dd81952b020c6c05781b30926084a031c005000201d403880130112022c591812f04f659b44d7806281630004002807500e2004c04582b316662cdc5d789af04f62c54044c001020211a40438f791b4a4d6c3b5860b02860dba031d5af0f6501564d1877f026e212201ec063010d0016000808b03c100064048005007a01940008055011205f45f584f481130154000808b000a00f40328beb034a151a02ac001000a00f4032805502fa13d41c6862a80ab022c01e8065000a0d6400080e100aa064c2a3405580020afc0458475075a1bb42308419000a00f40328333083611ec10e801f071a0e0c237846b0c6a238413d8107139a3dec1a08852800b2024002403d901200f2025c2bf083611bc1f582fb0c120f1c04585611e62270c4de81b306d62394314862f0c0212e41e7821d1042071c08d888b008b22a426c403d80c2000420c84610ba6012c27a8089008a001404584750836133415f805b08d619e402a89fb139e273446c8c4307de191c01e84ed0932041c9b580eb05a6214c31581a509220be406a844b068500f600082bf083611844fd89cd1886191c045847507de24244e78be700b611ac2e983b70c621ac401e849105f20dac058912d062e1b6c282898c8163182426682bf0b72021c423819710e622cc00384c3094e167417180d5023900f622b803d03825984322808704d606ba02ac04b008a001402d8c2900021064044808b0e5a34dc01e80550c56021c85d96731c22484419e40a98de615dc2d4409d80b6095a044c061008a001404580010832106c15f854708de09ec4e684610ba627ec1e4872d2b8e1242025c005008a016c06f862a808b022c00084190836133415f80610096126469b8655008a27344fd84608097018400084cd057e022c23a80b7036a1064002841b0c6a0e3424883ad0ca6012c1e880c108de0be437684f708c2007406685bb0b7202244fd89cf119a23641b58a1119b602c435c40898ba60be43358631099a0afc396873f0e7a1e0404489cf11b22f9c1b583cb201e17e40c740898ba61bb416682b9085e21245ea83c507f6070c1278289138d00160008419011614bc20d8461013a02a427a808907a2001407c80c2800b00041e8800501871684235400580020f4404e83c70116106423a841b00c259ec2e989cf139a2364621800503ea1242002c001011614bc25c841908ea0f1c39b8457000a16dc2c980871dfe4d6a044c08b000211d41e3857909ea118439b841b099a0afc030967b0ba6273c4e689a1188624244be83ef0c8e030c23580f309da12647b482ff0111030eb3d89cf13421cdc26581f90c7e030c0f481f323ce1242079ccbf0972384446986d72d1618bc2828837043e043c9ad939881530004230809d011614bc23a966d08d60f1c23084190e6e02a4265865f0e6e0184b3d89cf1342021c31f81cf051902a63da8498813b10640458475078e1cdc297841b057e151c237821d2cda09ec10d846b12de273432f84cb19560d047bd87490139) (ReplayFast.packedGroup 6 0x1d5a012d2e50001004e40e8b7c800b0c34000c08b000200143188013083612bc0178065059613e427a8035021a10640128096806b004c237800101160014009841b005e0b2c01a806109f213d403284af06e20f4415f8475177e0eb4376863505f61f344e188cd12ce17ac0ef89bd11ca18c427d84cd06d60f2c30885f90eca43ac7c3837f0db214741278a3d22f100d6009841b057e09ec4e68001095e118420c8437035100be002803d0c12004c20d803509220be40458475057e00042f584af099a016c2358461009613d416e8679005e0f040ae83f1138627144e388cd11b20dac4cd883b21be39b4815819f1a8a123c2a68577026607ba017c005002600bc20c803d00b60afc04586db040a13b2025c03d013a001201ec013083600d424882f9000a00bc20c808b08ea0afc00085eb095e0eb437686bb0f9a057427a89c3137a271c05788cd11b220ec86f81bb007a11bc230861106d61d9406794230bf225143fb842f2cf2121c66c854505aa048201ec013057e00d42488001095e106c0458475075a1f344e188cd21be0be401e860d06d500f60098061057e022c23a83ad0dda00042578035092247ac08d841b0f9a270c46689c71076334411085eb029626f4472817f0862125c46c896705f2057435d80050c62206c4418895030e3e64071833e806b004c0178419006a022401e86530382001201ec013057e00042f5846f095e022c23a841b04f624040a58997006a001403084cd00b611ac01e84ed093214844e189bd119a23940bf803f09ea08e416e8d451cde1ccc2478577113e0884424403f80b602d201ec035000a016c00982bf000217ac257808b08ea106c13d89010296265c01784190c621ac43b282052b8e1b6c27a82dd07e235140ac854d14d100d60008013095e022c23a841b057e0eb43e689bd11ca270c00286310d7613ec27a86ed005e106403084cd0c220f2c3b290eb08424d5c7c385ed06fe1b6428e860b049e05bc23782fb22f2082c1b54025802600143428c810e5a00942378179017500960008013095e106c43882be802700140458001002600940328e37006a0a4c89e4025802601fc0458af5000a024c07d80130f6626d44d689b71336308c41d8025158e00f401f8aeb002601fc57d801700c100fe009807f15f6022c57a800115ce0a1c19a932526621f948fa403d8116004c57a800115ce01fc143914f1d724232012c01300fe2bec00087b3135a308c002809315d60bb4009807f15f60014ae3872d12a5004e012800100e2004c002805b04c90096002800100e2004c045805b009600f4002803f000201c4009805b004a0fd404587b3135e310c1e0935d0db6028c102859f1bad00f601e800100e2004c002805b24bd00fe00080710026058c002403d800201c4009800500b60184045803f007a012e3298e470d9500fe045827c807b00941fa800100e21ecc34989af135a26dc2dd8c4318ee308c41d83ef08f2180c01dc6c100dd00be04580010fc60782012c00100e2004c002805b1edd005e04385d30b59001600b83c7011611d4025800500ea009400b849105f20f1c0458475000212bc26682bf0d1e118401783ad007a270c4e288cd11b2247c4d0836b1336437c1ad8de1205617fc30081b3007e11ac26585a1007603d442b8121111e267c66d81c70c6e42b201dc46b03660eb41e38475057e1b6c37986f50c5e015405984ab112213242ba8845007613ba01fd02b05f2378426682bf097218b4317869d0db613d41f8899f0e72215a01ec017000a01d401282bf000212bc0458475078e124417c806108c200bc1d685eb099a1a3c1f783c11072191c36d86f31096211c447803d08d6132c01f85ff0c0220a4069805521ba23245e3893312ea17442ce40558366071c1488628807f0dac2d7890300a900f600b8005057e000425780750116009423a83c709220be401783ad078213b436d803d097259b438d88d3010e085cb6386d72cf2146430583d2807b005c0028075004a0afc00084af011611d41e3849105f21184347855d08de087413d843111ae56345ec8cd92056034c01e89c3119a0dac41090de807b001403a8017057e09ec48080250922022c23a80010bd612bc266868f00c20f0432386f305b500be2fa807b0f99005e0178001004a1a3c009800500ea022c00b8337048a097c164918305f2089c0a4859f1eae002c11a8be50249005e00080250d1e004c01e8017007e55ec33b966d15ad00fe0028075004a005c58482f9005e0fd4000868f00264a842e49581135e06cc0578c4309264d4200bc03d000a01d401783f50002009434780130c12018432e918304521a4c4d789b5136e16ec6218c7713362f7c41d83ef0782005c424884b00aa220c01f86950636018c16e87ed091e05648bf818680c71edc41a403f8f560be40ca94790c7100f600080250d1e004c0458b7d007a56bc332966d15b500f600280750116009458682f9005e0fd4000868f00264a84ac085c9135e02bc0d98c43092609f2017c00500ea0004159808b166e00943478b33175e26bc62183ef135a2f1c4da8bdf18ee197457f82f9094a018434a822913f2004c3048b2d0b3e002c5958acd019215945584025800a01d4045800100c60afc2578475078e00bc012835909f20dc427a83d100f211bc17d80b1007a0eb4329865f08d6)) (q (ReplayFast.packedGroup 6 0x89c1918001002600d4122880900b21c7c02895ad2dc2241c4d781b3093e31d430f84ab118d0146000871f0a1d00d6051862b000202cc0288093014656bc3d989ad178e00d4197938d287a167c35440b38002028c3898034814700d4028809300c259b402c84b90082028c0c589af188602dc76d86530166000425c823d0db626bc621909f016a2cca05bc0010b6e45847498e08816b00044d78c430972164c11e80bf0db63844387909f166a16ec4fc872f0bfa0c1a059c03500b24a22051c001006a12e4028966d01262df45918b37266626bc621909f0db608f201ac05101260a5c3d989af135a310c5e3803501661fec05a84490dda04b433a80a31ce20c0459985f5079902d600080c50e3e167c9c640b3806a014404982970f6626bc6218597015f16dc02f862a81472abc2d28b1680bf000405e89070b26127c25e403580c2014404982970f6626bc62185970b7616e463a89ad178e26d45ef899b09ba021c0cb805f0ff602bc22480a31ce22ccc57f85f5006902be00082970ff613742cb85b7017a04242c9943d0956028c3768e7123122cca02fc05101260a5c3d989af1886165c2db8087032e137400980610b7616e463a89b517be266c02f8f5901464af4054cab11ce22ae2053c001070e0af2051c005052e32c458f8b1d162a441c2fa93df18be01cc37387da80bf000404382972dc2241c084845500be0e2447981ab07ba06f4117968b0111024e404801281131ecc62284b680b3000425c80bd0b26021c11e8059214d019600080bd069649f2028c807002501367528000809347fc000401380ca0124122823b0946004c381825e8097040c02840138002012411d806509460acc076801300960b242878ca5065e14ec1378669139e236499182268097000411d82451a4604941f489ad184637cc1678f5724121c4a024c06503c200040308065002601245c18b2900962c4c702830123222b841978ac502064ff2025cb3d00020f9451087790c12348c570866507d2289c4d789b5136e16e42dd8c43189a2f7c41d909f1d4a040c5628b4f0072025c0258c0f1092144c216889e80970b5c14282328093004c0268049163e2c240008103168a167c2d28abb065e2b5c0f58e7680930004032804d1c0a018400980a30112012c02487b30ca6024c4de909f0db65c4a025c0010c121c04652920902c21ecc02589b513e227f44f48c4d18c1022600080a30026029c044832f2511029e000804d15fa27d405180651c0a01840098701194a482415d8acb02c22c5c4d69191146632b461187ab06060c1419d874d062a1312051c00100ca01347028013162a2bfc1809191159a0cbc027cf5d1561013603080650026013458f80011666348c0818ad702c2410c5aa404d8002013403080131a46013c04480490f66040c1574049886e26bc4d689b70092310c611883b213e313c4908df3029a1114844853129c10226030806513ea4efc59082bb159626d416f866517be1bac3749207014d013e00981030145013600080130e021ac43bc80610c1248243cf87b3135e26b46218c231242028c18a86dd106226240548089213e013402786fa81531c049049328814701947b74097886a4212049cc23178e19a46f992830c664efc1618b0a811310dc025406580020194122881d0d9a08ec076801301120b2427883010b9a07cc092966d065e0e52044c00100260194752805d80ba09ba032c01300ca2ca440e808917062e445d78a2100e22b840458b130602002c5af408b80020e14712807f117d02265c18b91175e26bc4be8c430cba4a2c5c58199025a18142fe83bb07990196000801300ca2074030808901161eccad7802d1af21e0a045c9ad00ea308c22181048113018440e801300020e147528e25117e12ec03f92c90e2659b406280411db6174c329850c80ff000425d870b047901e60c08ada80eb27c420f8b0c80e3374c0004065802601943d98b19163e26b461180612cf64ca40818b2280cb000458f86650cba2b2c1478b2280c700041cd8e9e805f1cdc00c4013802600bc122823b0346195c02ac7b3135a308c05c8060805f00bc5bc80131706195c3d989af18ea2ca459e8a27135a2f1c2db80011706195c2fa8b5f0b462b1438f80bd2cee164c0bb92b0805f0004009802f16de2cc458e8a0925a6012c8c9871f0f19012e38187b3144e26bc4d689b70092310c611883b213e37cc844803d8a62303a017c013005e283458f8b33262e2d5401e919300c6000201ec7b3144e26bc4d680491886308c9f3909f13b61bdc451402f8cae1ecc4d78c75196200f40174049886e15ba017c0130cae1ecc4d68c230bea26d45ef8a9b135e31d4621807319624f3c0638b148027004c0d182450cae089c11d87b3135a308c03089fb103a1b32009c013005e2dbc5bc8b1d160e110c3818184805f004c0178b8316522c4c2fa8657006b0c041e6402f8002004c0248b550b462aec01686aa8027004c030803516f22dbc5a985d30a1a2074a2e4013805e012c5c1800100aa019450687b3083e004a02ac00100aa01968c980638e3e1e0a02ac001141a1ecc4d78c7518864f9c40e8b7d10b21bb409683dd1b8a490c29693548097000402486570f6626bc63a8c43103a2e443768c5f02d604b2024c02f0cae1ecc4d78c75196200f60248060806b207414b402f903a) (ReplayFast.packedGroup 6 0x16c00d881d0476068c01a82350cde015201ac061003608ec40e84a301da004c01a82c90602089c83d86210182030a00dc001020a01d400d801301f602bc07b801b014d03a65038000815f00140008105002602bc07b807500361b6c13395e701ca4afc36580e9251a4b1c21883010f660f942b789af135a26dc62188e7178e20ec77781fd19d638c41738fd706be211c4548eca820b201c05740f980021194af38d59065e16c429f804300d6076414e81da80df0c5403740af81f2000403080f700ea006c009867f016a326403580bf020a04244e189bd18de308c3d98627065e3a940578e0513b60312084c001025a0f744ff41058002004c03a86db0ab503ee4e18c6f0f661b2c197862681f3078407bc00100ea004c031862681e708f400040e98de61ba45c240e5aaaa1d943698f7f1f0e43aa057cae10cf62d3a04ac0af18520252057c0010cfe3e1204ac0010a6a189a03ac0750d6e02bc04a801b0c6a1ecc4d78c43014f029c9944095900e0252057c809012b01d435b801b012a18d404487b30e1e04f44d789b5135a31d4621899b18465994057850b1ada50ac3988cfb0b7a00643c485ab178902be000801b012a18d403a808907ba48e400d862a812b006c00980950ca6391c231409580c2207403a86b700361ecc38789af135a16ec63a8c43184659940968d6d012a029e84f8f6e812b2ca458a800907ee03aa03ac0a700261d9404a801b00ea02a61d180a880eb006c04a863500261ecc4d78c7500ea310c47380a7015e038c3b287e300c2165c2dc85bb135a2f1c4da899b0d6218c410e80db01d21fec072909f1e962bfc18081ca81d3006c99440db80020e1c1de40af800a1d942cb8b732856099c07240a7812a01d40f04095900e006c92f8075100e006c03080a708c61ecc4d687790d62004c318932901b602bc702809481b71ecc4d68c23029a26bc621870f02564ae2053c01b00261a2c7234095802618c46118bc713b6025458c4075903a006c03a83a30026029c3b280a98c9608544ee40a78002006c40e86350f6626b45e38c23135e310c63a80610d62029c05480e301b604b41ee80e924724a92074c001003618d43d989af188631d407180db025a0f7491c80f281c73084b3240a78002207400d80750746004c1c283ab24fa02f431540759012000400980a7043a006c40e86350f6626b45e38c2300c21ac405480750e3e4a9203ac01b0c6a1ecc4d68c2301c601d420f844313b62802071c005002618c44fa8b1d07aa2bf2053c00105e2474422f8e010ece01a428b86d513ce09b4b7080a68153004c3188b9101522c8a04ac095160502a658680958602110c37f81650939006e009805b003500ae00086830eca1df46ec914b0c923acc26b89e28037000404a80e30056006c05486810ff61ecc04489af07ba35b463a90830366152a054c001012a038c35b80130056006c348871f02d226bc621897d096e50ac6b680870406073453781b10e5a093c6c8878c812b00040718095005606e404483dd120e0004015801b01c61adc04a81b90f6626bc621942b2512427c7ae80a881c70004071809500261d94015801b00521a043fd87b3135e310c4738597010e039409683dd0a9623cc0e886d30db214e40de40e58db6441c3e886ed0da64bf4586824f060207f2071c0050002004c01580950eca099c0dc87b3135e310c09683dd23e600043b28087120e33cc06e84d7292102de000838705dd0256015801b03c100b67ac86ed0f19006e404801a80531a443b2817a8037000400980b7003600b4313401b8002004c05b801b012a189c000959b070a1a0c29990b509ae00a205bc00101ca00b4030801b0db600ac00982f10d021ecc4d78c752cca4a940798f588037001407480b70056004c02d806101c60a8c95280f70f1a3cb400d82d881ef001415180130c621e349008f2d00360f52071c0e3000103d6340870e81e7107c94440e980c2039405b802b0026016c07986810f6626b45e392a51eb24a2403a841f01d2398a079c01300021a4470085c1096a160c04380250a86080c3678a6e81cb02dc000801301c70e1406fc2e9010d02de000802b002602dc01640dba20e1bb420f8b78816f00041cd853309ae3484b0a805b24725b8434083dd082e028461c80888057201c01540b5974a0002015c001016e2074009805b0056030c05a83b901b601041d9813b096a202c0f340db8002033c14d829d216d033e000916108aa01aa05ac0010026207405b802b0186018402d86b71c0a02d4020813b018a163c1b183dd025a168c4de8ab11846108a05ac5870d12016c06487a50e5a1d840c680db019e16dc05a40cf8002021c2f981d10b9e033c85b40db800206348b084550be601ac2e78175281e033e1ee812d29f6270c5bc8c6f0f7d032600080bd0d120a541798cc3010d030e31187550d121c143598cf10a322772015c0010026016c40e80b71c0a1c7c06086b700c200ac20580c30e5a031e344817a818719a4afc402b903a004c34489cd18864a2484f802a81831a243aa817a816f00d400940b58e1e30fc3504035814600d4020813b0afe162c059c5870d12021c107954302da34b42f995f31b05028e0008209070e11fa049c68902ad00d6000805b0d120efc05e8389075628ba009c03500260172028c4cf12d22274ade4013806a)))) (q (q (q (ReplayFast.packedGroup 6 0x3dc05b800b0142004c05e80c3009a2e8c38785b701d2164c25d816a818702f407b80b70016028401080c901ea2e8c2db95ad0b2626bc4da84ab1886313409683dd039606cc1388b7316de498c5838fd115a902de01080b7052d00565818b2d16aa10f4381400b802a002c009804d00b2030c36f80ff26e9030e010827c802b071c005c6db0042004c29280f70186002c04690d308d2062c3b690bb1c19002e06187e300c203dc050802101c22e8cad689af136a26dc63a8c4d17be20ec00d81c90dda1bd49318b3116a62c1c5b78ad50b3e34240f9800b002a08ac1818841111a05120e4cc750036310c29286b116e62cdc56d8b7d161a2d640f186f90dee008c1d285f503e6264431e8557099e1d4401382a9056a04d442540c98026038c06440c380c203dc01085250db60284009867129ce174c06187b3017a14344d6872d184642ec2b3808d02b902dead7856500f302dc03c406f8f6626b4611806e80770c5401d40498092072207ac0a100422e8c07a41d788ce062a010c8070041001600282d883ab00141ea41b9800a0902000c1b90001074e0ec800083a3076c00041cfa47200020e6c00504cd072e85b800081cf039c00041c9acce00020e3c32f000107167498000838722fc00041c19fe600020dec7b9000106ee4098000836b093400041af800a0c2a0d5c75b000106a69218000834b241c000419fad7e00020cad47f0001064eb7080008323579c000418f843200020c6c0050fb5062eac58000830f0a540004185a2fa00020c0d4b3000105fe0028a44801b0034000417da6b200020bcd2a9000105de2a5800082eb395c000416fa39600020b6c005080505ae831800082cf41940004165800a21920b1ce2500010576517800082b3368400041579ab200020a6c385000102fe05f8000817b02f40004149864e00020a2c0050391050e00281c4827f0cc40004137865a0002099c40d000104be2078000825710140004127864a000208fc1d5000104760eb8000822b0734000410d87320002084c387000102361c4800080930e7c0004021811a497c046801300420124084810b02c1042600980210212042e00080bd1932418c4ff410980c202340098021009202840848ba30f6626d44d68bdf184603fc9ba85e70ba64e1a07fc0ff000104260008ea500410126000839f0091023602c8021804209940508021034603dc03281251d1e26b4611823b0026018407186a70119008600080a101ee0084231810917461ecc4d68c23135e310c63a8013017a04342c9810b010e12ac79e8a0b20ce37f2086c0010b6e458438e840d22fa098c209410b8002018405e80a10026164c062808709563cf450585d320ce16042ac86b71bed042601080f7019300042318013017a5b8448381b311e60a641ee906322c2164c06284ab1e7a14fc36b86b70d8e0892010c00101ee02840848ba300c21de400980bd0192464cad6810b135e26d45108b7915c22cf45898b8318ea310c6268bdf0bea3bac68c87f90046155c4c8810d0b6e17046a792a90ea206cc010410d800202f422a8593255212ac99c40c9800202f407b80a10212161c0098689019204348b085c122fa4aa43d281d10495043600080bd08aa418c95488f3058d042e5d195ad135a308c0098087018a174c19c41098026038e00096e1120e0a6420780ce815f15a400040a180024d64009401b81c62852009c0010026042c00d814f015e3ac200dc0010026042400080f70026042c5d1801b06b202f4b708907145e074405086e103da4694117940100be5a6ca80410b9012006a084c3591d3d03e659b837d15b5030e03286a506fa1eb200dc01b0186078205bc65d2381006e000801b00260d6405b80411c46389407c88bf0e26041600085c100b6160c7d580871c0e07549cf924281f3006c00980b71c4600a4061835901be03b607694f107021eb205bc01b00260d6405b8c2901df2a8c00040b7800248e48b68417019d006e0008013016e03dc07780c32cae03e4184929f0dda0d6407d89bd1846006c90040fb800204b41ee96508037004c05b80f72cb2006c221836d0816018200dc01b002503e605b80c3002603dc07c966d156503e62da836d0d5903de38f800081df0b241b6826e81db04941c0826e8187004c40e80c30002053c38f8ba281a70acc1b382c8818720740098359016e3ac405cc001017a241cb708ea5145e127c14c86e1035601ac02f81910b0e0d3c2f984a91ae902de0008013015f0d641de40a7877a0002032c2b306fa0492014cae107022b1200dcaaf06da2bf2009c01b044e0c8c014805b002500d600095e705e203e2014c01b04ca00d400d81a3014e097c5d589af01da004c03282c90602089c1ab86210bf226b438889b710762f1c19b85a3101200a415981250ea633ac8fa82dd01aa034c1f182c50919029e403803480cb0994002800104ce068c3f1863109ba1ee4092849b1d1e26d44db899b1076201c12f88090566175c16e8d4500ca121c1ee80758002089c2d1890704dd01962a68435086620c453489311a363eb201ac01b006a099202ac713000100d6009805b003600d412f823b03462eac4d68c2300c20154278808c80ab00040098061003600d412f81a3175626b4611823b016e089c05c89db085e30dc0e98065058100d600d8035046a006c07740358026) (ReplayFast.packedGroup 6 0x176001801302e203fc001870124120152024c01302b203fc01dc01300da04ac00581a9029a115c8ec8f7d20420d5200dc00b00b9000e005800300b9001600582c08007004c002800300360084080800b0076053c04483dd009208741d98177026e23cc08980bf234e0f4a024c00b0f1a004c00180050036008435b8101001600ec0a7870f00c2495c4d689af188631d402485f71e223a7201dc809000900860c58765010e1ca465391a71ce9006e4038004800f04542034005800e002c00983b700361adc0308021007611ec0628e23000a1ecc387808916f228845c589af0b7616e42fb817f18ea310c03940c58016004c095814d0352115c64180b791e62ffa01dc00703c100a6009806503c1006e001800b00c2008400d80052549006e009800b010e09ac10782e909aa50140938832800b001c00186310016388c3d989af18ea006c7ac8ddb0016388c00281d5159100860308013000e002c014806501b605a40a789af135a1c3c63a8c43184616ec00d812d1eb200841fb803b254900a60148007801618ac03080070d6e207400580b71d621ecc4d78c43025a0f744d68c2318ea1c3c2db8041000604ec2bf84ab016637f40bb81d9036609c205bc0070d6e2074001800b1566002c00980a30b0e053c92b870f135e16dc62180c7010e04b43af811504060f74053c51b027e4d9c3ca80bf00d6163c2a140a18b760fe434940078026000c3aa881d0016001c0208009008e0ecc0648ba90025011e043811119e500263aa85e8800f000c00580c10c55000e00180470016004c00380090d6e489c0808e23011256b41ee89af136a31d44cd80a102ee06cc30b84b081432024001403782ee00b6234845a8013011c00383650006002c02080091d6256b44d789b518ea310c4cd8cb1005200b455c8ad516de2cc45b985a5028a33fa016c00b1eb218ac3c18d3d09563b6a014c00b00590026009812b08ba116a003c8070007011c00983b7000e1adc9138037000600a404487272b5a04f44d789b5135a31d4621897d13362f7c6118cb100e618549ea884902fe211c21480a12592154c2ef80092792110421f8bf10bc62e12050cae117062e4442f8b8a8053002c0768028801302dc0048b7a806f018400380470016207475880c50f06168c562800b0f6603144d685a30ba6308c528400780160284009800b008e010440e8007076600dc05380c98e0a063a003c013103a011c0058eb10082001c39386db014e00de005862a800f0ccc40e804700c2002c75895ad006e26bc63a8cb1000d02de18a85da814f161c04390bb0f3215b2003c5bb0b72310c63a800b00260edc315878d09ba021c2fa819700e6212c488835702ca001c25991890c321b6c0d990bb01fa5012048c12b06e623cc0d4406d88b209a40e040498b7616e40484047808e01b4024821d0016201c06d878d001605a44d78c75029e310c05385f50f05029e030870f0b7616e430b80731f2a0632050c6ad0b4619c2048c0730c2e06340ce835e808f01b40f0806d00920874005877900c2008406d814f24ae1c3c4d789ad0b7216ec63a8c43184600dc658812d008e0fdc5bc8b13109617d444789b306ad01b6032801280072dcc5b78b7900062dc2024c00b00921de40164049801601244038f588093002c0248f5880cb00940d54049801601241ac881d009f029c0a7404980c2087400587b3135e26b463a8c231962207401b80db00424a94023c09103b100de00587828043013c005c0210016097c01b85bf016e19dc0248124806f002c113803700b20c8a01bc0210016097c05082b301ee049401b80d30f6626dc41d83370592068c4d689af121226d44cd80650bae35142a680e118460b7463a822700da011c02891f507ba04d462681cb036609c4153852709d5014603087e30e5a10bc21c843b0fee29a442b85cf0bee229c1af4047801600dc050802101a61ecc4d78c75136e20ec07b812500ca097c15989b5133635142eb854d044e2f7c0d182c9066e07cc6018047074a32240db843b060a0142036c2b304761a9c36086c3026a01b424640478042002c12f89b91a7a149c0234065801603dc09280a1004200dc06987b3136e20ec4da8bdf135e068c164825f05660cdc00986db0a4a1bbc3788047085e1a9c21c843b01e209142fa81f31a3232241138739099e08dc1d240478142002c159802104be0b7419b8013076e47d409a816c806f013405080210016068c023825f032600dc07b81b30c42019467a4047809a008429280378026023400580a1017a06940978061018608ec07b806502ba1ecc0f289ad0e5a0f9c113400b8016008407b868100b21b2a005c0c9001602840108013017a03dc5d187b30e1e26bc4da85b7188631342c9812d09560f740e580e9036623cc13883d907a62dcc9318ad5242205cc1538123006e0cf2005c0130db6002c00bc0bd0391002e00980210016005c36d85250316539a00bc0c901f20184050802101c2004c07b8ba30f6626b46378c2307ae005c5968ad116061b0416e843d008d07665a985d30b0103e636d8061001602840108013166e2d6405e80f701f21ecc4d68c2301922c348b88b91031614940e4c08701e6047c25d817883171d945d440c981ee013406441458e721b9a07acb5516be000c5ab40c3811a0404234835103161db47bc80308017)) (q (ReplayFast.packedGroup 6 0x7741e881c702160d841f08eab08dd008e04480168037004400b8c990cfe02d4035805b0129005e403800b0012000c00b83d1075a00443188419103a12bc030801b0922053c2f88087032e11842e980cd22e2273c4e6862b03ba23645f3897d0d12425c1a3859d060a07a425f8e3f0c9a1cb43aa8bf10931006e00b862b000600240308419002e0eb400886890146161c049804108c215fc28184990ba602cc2db91610b22447c0c3818519f9005e40380030012002c40e84af075a106407b84f500c2005c1db801b092217c41b0846122e2273c4e688d9188625f48cb93d9004622c401284990066195438e907b0b7616e4182884b108e029432180771461009600b881d00221d54025401b8006002405e801101c606940c981d708d60f740b581b30ec219cc2e080470b2600cc25586c6802f000c004800b00c2207420c84af075a11bc1f28437002e124416884610ba641ec8b89113222a17dc2fc85fb139a1be44738044802f03dc40e802c802700241f2843502320b82008c8070006006c030801308320f1c03984f5002e126400885fd0206224c23540178006006c0098701241211ac23085a1002e0f4200dc00308de004c20c83c70076207425784371aae273c4e689a11886239c00d802508c100ee001846f00c2004c20c80110e0205c490484f5103a12bc21b846113b6273c31588d9009a181a012c0030012002c1f286090ef21ac43808171241213d423585370f56313c84f8eef05c204c401e4013800600240058461083201842e98025076e207425783c7075a17d401d8499006600440098da71cc216ec2dc89cf139a259c4d08c4312fa08349ec802302aa04e402b88911162069c2888915010a12cc32d81430c3500ee005800308c210642e983b7095e0eb42fa86b1009213d432d86e5007627ec04189cf139a274c24889a106d6242429b8f3f277618e49f1846b035e02ac071811701a211041e8818310c100ee00183ad083212bc396803b0097051c05e8593010e09ac65380672aa2038c4af404980061184257841901ee0f4401d89fb139e236404380af022a5014248814f0be207a481d403b801201249ec872d0e961d34021803b0311010e004800b0b7616e401d88490085012600184610ba626f461180d68087000c00483d108c2174c44f84950882060c06589d329f621841ee810f0b3500ee36d8ba88053273c4e685bb06d6310c3a7830527b21052012c0030012002c40e84af078e0eb42fa841908de10dc01284f50cb62ecc372802907a2118403085d313b6445488989cf13aa1bdc2dd89a10a9e21249f1889e8063002499e909e8053000c012846f103a0eb420c80e1005200b604680b88053002400184af078e13d4372843707ca12441b086070106235c46c874b11ce240c3128d88804b000c20c806108c2174c06d822c8037000c0048419006600448914015ad3a0caa009c0030012106424c8011223d002e00184cc80130afc001c01b002a002c05d802500061a0440380250006118c340800b00820054009802900120ecc09d84b502d6163c09b4009804a002c01480090d6e000c35084630d02010400a8013027615fc25584b5016605ac2db85911a9604fc4e1878d0366259c63785630bee186a014c02503fe000a004c02500061a042318015001601040048012804b00b401280030c6a00a400080150026194c005802100ca1adc0d08169135e310c25b818907ba16dc0438115040657049b381750a360e44035402d80260bdc00a819102ae14fc0bc800b00b6010c0e9402980520096005862b002a004c016803122c20094043820326cd00c601880150b0e004c04380c7022a080c3af80a680630054009816b096a17040128593010e031c0a482030f3a5642016c0c1002b0054001802d2b5e59b403c402d802a000c00980730206058200ac00300161e3432b8782800b021c08f818b0e1601b470840038006089c0028003805a00c400980150202000c0059257135e310c024803b2cda18aa024c3dd025a1b6c073403b8026000c00a8101006f05dc08f8086805b00c400a80030016004c01d802d03a202fc03f819f1c2201ac0ad826300d20a7c11f8036807701fc0b5403190120052017c12b08b500560058003017600bc0f0800b002a09bc0258002805f0054001801302b20494122881d04be1b3401782c900924924167402f802a004c0958074802b00541ac800b005e013c758402f802a0d64001800b002605640b180411c46070c0828ab2802b000c00580bb00290066095814d0352320c08f8030802b1ecc4d68c2300ba005400c8553013200ea00cc01500ba1ecc4da8bdf133626bc4be8c4300260edc5108b8325162e2c5c881990e1e04b45e886050b0a006409e8f9f0a4606b200ac00b254a00bc02e87b3135a308c00580611eb201bc2b385d3002901be0248002805f0174005802f00764a8c02e802f00761ecc4d68c2312ad00ee07a8b58805f002c952800b0f060174001803b018a1ecc4d68c230dba26d44cd89af1886002c7ac802f00c259ec0508a0100dd03163d989ad18462ccc59688cb166d00ee00981590075017602e881d0f6626d45ef80030016004c03980c501924a8c3d989ad184602642f340c996aa512c9ca40c580060226081805480d301a40ad816680e70bdc34b815f0e2a1c5c036c0bf02f1) (ReplayFast.packedGroup 6 0x7600d8015009a037a00dc00308de004e0308011000a000c004800f0046195420c8d3708c23704808400f800a000c24c4007800a0024008800309d9001600a800f00260014001802308320074257801b0be2001c1b084f505ba1184030849122e2275441d848707ba00dc007401b802a0044009800f00b6008404385070301004e00a800300120094011800f000e13d4358846f00361f8c030802b08d619e4016802f095e00ec24882d106c243344818901120a2364473899b00265c2c67f857509a500ee00180150012006c016800f0eca47cc237802f095e0f9400384f5009a021c1e880dd1b0610bc019809b120100be404801a805b0054007801b0056001c36d81cd01c9006e0118009000611bc007800709ea106400d849105a20074257836107ca0b74866842b1206093c46c8fdf03d20654043401d802a003c03180ba803700440f08007003630a400a814d01de037a00dc01500b6003e00a8011000e006c007801d2cf200b4875951109ae0e8a016c009004600540018011075a006c40484af000e13d400e842f001e11a41b0872507ba11b43b28f7f0da60f643948122803b005400d8f9d001f004400a801b0eca001c05480110012000c011802508de006c3f183ad0dda001c34084f50d6220242578e7107ca46544e289c7133620ec6a290cd0a9a124400783d106f6025c0a58a68801f00543b291f3011a46a400784d719e6021a00dc00300460024008802d0922018400d846b003a10641d686ed000e1a0427a84610ba6041c01784af0be21c8c89594fb0e5a1cfc2db83f72846010c05e8592805f007400d817d0c5500b6008800700360e8c010ce530029006e00580230012000c03084dd003a10641d6800709ea11842e9801b095e0ed406b401b802200240118003002a1064030801d08c2174c1d686ed000e1a0427a817d01220f44020849106d200bc217883713b6422c26b857d139e258c27e88d90956006c5ec401d8012008c001846f08320eb40308021004600240018061000e0074614846f08320eb437684610ba600b4248844329f60f740e7862a805b0534077862a803b008c004800308de10641d68061003a008625784371ce226f4611835c803b008c00880030012002c030846f08320eb437680070d0213d4358802109220b4422184c108c2174c00e89db20f653ec2dd85b9139a17e42fd83ed108e239c51e88a904b2081a010c015029a058c06f8193034a0a640674007802a001c3b280210d0a05ea010c011002a001c010800308de008c0048003075a001c06d8491101203dc25783d11ce2270c46c8ce308c1001e00a809d005a00540038086805b000c2378061075a106401680db09220b44221803d007612ba022c0f70c5500f600480230016448c8f581190236090c390403b8006018420c84610012043401689db139a310c07d402d8046002400a80030db61bb40c883ac804b18c400ac003005a00f400a803b09e9005600480110006008c24c84ed004a124400a848b095d00f600880090006009400a803d0aba03fc016403d800600b401dc1c707a259b4155402d8012008c0018011002a00941d686ed095e12441e3802d09321cbca4c84f501ee053c14b8087032e045401d89c3138a05044c081e91c2e181201dc02300060044004800b00c211841d686ed002a12bc0128491078e00b424c872f293217d414b8d4f096e16ec2dc83f71096063430b834912c6009c60293ba805b00440048023000600b41e383ad0dda14bc0128491002a12bc01d84f529321cb401e403b8022000c01683c7075a17d414b852f010e0454a0281e9007a1cb43b5863b2cf225bc621803a807b00440438ca7217611b439481231ce900b6001800900460eb40128015095e0f1c23782d1016100960168055004900ce00180231c4212ba016c0230012000c0228025002a12bc1e381bb097213d42bc82dd007a00cc27189971886040401640458046000c1e38419004a0054257966d00c213d4022887d08c1011625c803d8db603ca012c0110006005429780250c560036061805f0b820032016d09f08dd009600880030046002406d84f5002a12bc01683d106f6010416e836509ba0f1c1d685f50dda0a5c297802508de0404234803b138627144e389671342266c41d861527be35147c985271e7500ee001802300120eb4376807d02590096001800900461bb42578e71004a00c2016c0110012008c001852f078e0eb43768297002a12bc061846f1ce2270c4b38c030366064a012c9c50956266caf08502802b20240088003004600241e384190a5e1cdc016846b0cbe01840128491007612642fe803d02b2005427a403d80060024248846f05a2110ca3d403b8022008c0018025092201841e3802d08d6197c20c87370a5e01c427a81f31a761182012c00300460184016846b078e106439b802509321e1c230402d8022000c0118009078e106439b852f00c200b4248803b093217f4b3684f50af200566868c09002900ee00880030a5e12e4019c0f3038a38448b080bf0b2500b600880030a5e0534b36805902c601040e185831f561704043811f1c0e4e7c0d440258022000c045852e80470044001847480371eac30a40178006002432a846f05a201ec0564011900e000c00b80110cfe1184030801b095e016c2358419004612448b889cf11b2))) (q (q (ReplayFast.packedGroup 5 0x37da00ec007004600240018013002a001400d846f003212bc8ca84f5037a005a00dc011002a1cb400d865302f61a0200dc0230012001c00780050026002c00180610e6a1ccc32a83ad003611ac230801d1386259c5f3836b210637dc0d9819d095a007c0808491004e04845e684e10b39007e0028003003212bc00b81930c550076011800f002200240028013000601840058019095e006c230846b0e6a1ccc32a83ad1ce2353c25b846f0b7616e41ee83f70202211c425849110a6175406a801d12c624cc1af859d0986009a00ec0030012003c1d690830366072c315401b8046003c0048005001600940098003002a006425787330e5a19541d684610036270c4e289bd138e259c1b5898111da20ec84181b3033a00741db8101092201441828021003e06fc27a80870d2229ba010c013000a0024001802300160404257805302520fe401083d1029e0a92010c1cb0266033a00fc0050006008c007800b0012001c03083ad1bee1cd43998655082a1fbc384889f27aa175440c401d800a004c00a800300c2003c00380230012002c1d6801b1386259c84181b31bee271c41d89c51336118400c84af0e6a1ccc2378017032606f41e884f506f6153c22982dd1a8a227c7c985271091006e011801100060014005800900c2003c0098015003212bc39a87330e5a0eb47388d4f096e11bc2dd83dd07ee040404380eb10a6054c92d808f09ae2f3c3288f0f02ed00664048013800a00540088003001e001c0118019083234dc009805b08d600d427a8679003612bcb8b8410803700744e68c4300350076011800f00061064030901108c1006e00a8011000a002c00780090046000c009841900c2018c00d83b708f6016c235803509ea19e46e18d51027a16e40bf827f0cce53d200dc011000a003c011801500060f44009805b006a13d400c8419092211bc6898460802700440028003000e008c004800b001e018400c8491083234dc1d68655002612bc2f88411187e00a4a8d40138006004400480070046003c009846f075a106403284f50d02006c4e189c5137a259c4cd89811846114c84181b702a1006e00280110012002c0018023000e003c009846f08320184032868108f619541d68d4f096e16ec2dc817f08c20a0c67c9010803300440f0801d0032006a00ec015000600742578061003e042407b80de803f001400180110012002c0078023075a106469b84f50d020b74a668081084a265c21f844107ee0fe44be8aa1084d007600d8015029a320c22b812b003e05f405b81a88037005400180090046003c20c846f003600fc27a801d029a023425783d1086e0f9401982a11b85) (ReplayFast.packedGroup 4 0x4400280030012001c01183ad0caa006c000846b0c6a002c2d484e90801002e0088005000601840048007001e008c00c84af000218d400d8655075a16ec2dc800b04a60dac1a4827713320082005c0110006003400086350016011427a400d800a004c001800d002e007640484ae801b004400980230012001c00a800f00060184002846f0002195431a846b08c2006c1d68809095e00348ca83e51ce200c41e884f5042227144de89c7095a05bc1288255130223942a7842f01b100060088003000a004c00e80010d0220242578017003e45842e0811d0b1a05e200fc013002a00440028003003a00043408809095e005c329801b0342007c043401d800a000c00380610012003c011801b0caa0eb400c84af003a094c1b58473069209dc4cc85bb0b7200860cd94cd031900760098003000a00240078023000e018400e8019095e040424884dd08c2006c32a83ad0606008438e89c3138a26f44b3899b11da420ca6691e3076206e40a1888f1799008600a8011000a000c00e8019003606842db8087001613d4348801f84060454ae081b10c9e4d9c28d824f013e084412383dd220605d4035400b8026001400180610012001c011800f001616e42dd810109220c141818019095e0edc00d83ad1b160b744cc8997084a259c4be83f70e12)) (q (ReplayFast.packedGroup 2 0x19e401a84f4800f0014008801500060034005846f000200d427a80070026000c0048023232a0072006c00308de003400c84ae801b003c0088015000a001c011800900060184012800b000200d427a87350e661184235909f05ba270c4e388a110764334248804d07a2153c1bd80391a39002e00a805b0003) (ReplayFast.packedGroup 1 0x5002200540018013001600640008009000e04042358035010e047c0bb816b097606d40ee83d0801300140088023002a000c005846b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477760 : (runProg 6 (evenMask 217) (s2477760,get4 s2477760 0) p2477760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h44 h58 h59 h105 h106 h112 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s2477760 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3295 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z926,(R Z3919 u107 107),Z926,Z926⟩,Z1505,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z302 71),Z3469,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1073 6),Z3991,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1598,Z2675⟩,⟨⟨Z565,Z3615,Z565,Z565⟩,⟨(R u57 Z1229 57),Z4065,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1850 u108 108),Z2780⟩,⟨⟨Z742,Z3806,Z742,Z742⟩,⟨Z1395,Z4156,Z1395,Z1395⟩,(R u112 Z2045 112),Z2866⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3317,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z956,Z3937,Z956,Z956⟩,Z1525,Z2580⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3510,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z4011,Z1110,Z1110⟩,(R u1 Z1650 1),Z2691⟩,⟨⟨Z609,Z3658,Z609,Z609⟩,⟨(R Z1294 u58 58),Z4085,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1912 6),Z2800⟩,⟨⟨(R u1 Z804 1),Z3833,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1416,(R u44 Z2232 44),(R u128 Z2899 128)⟩⟩,⟨⟨⟨Z188,Z3352,Z188,Z188⟩,⟨Z996,Z3955,Z996,Z996⟩,Z1544,(R Z2620 u59 59)⟩,⟨⟨(R Z468 u73 73),Z3553,(R Z468 u73 73),(R Z468 u73 73)⟩,⟨(R u71 Z1148 71),Z4029,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1747,Z2722⟩,⟨⟨(R u70 Z664 70),Z3727,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1344 u59 59),(R Z4104 u109 109),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1951 70),Z2817⟩,⟨⟨Z860,Z3875,Z860,Z860⟩,Z1449,(R u112 (R u106 Z2366 106) 112),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3405,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1037,Z3975,Z1037,Z1037⟩,Z1566,Z2654⟩,⟨⟨Z527,Z3581,Z527,Z527⟩,⟨Z1186,Z4047,Z1186,Z1186⟩,(R u44 Z1801 44),Z2756⟩,⟨⟨(R u7 Z701 7),Z3774,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1379,(R Z4133 u109 109),Z1379,Z1379⟩,(R u71 Z1993 71),Z2839⟩,⟨⟨Z894,Z3901,Z894,Z894⟩,Z1483,(R u112 Z2416 112),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 (R u112 Z3300 112) 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z933,Z3925,Z933,Z933⟩,Z1510,Z2541⟩,⟨⟨(R u71 Z310 71),Z3473,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1079,(R Z3997 u109 109),Z1079,Z1079⟩,(R Z1610 u64 64),Z2679⟩,⟨⟨(R Z577 u108 108),Z3620,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1235 57),Z4071,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1857,Z2784⟩,⟨⟨(R u112 Z769 112),Z3817,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1404,Z4160,Z1404,Z1404⟩,Z2060,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3321,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,Z3943,Z972,Z972⟩,Z1530,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z379 1),Z3517,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z4015,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1661 u41 41),Z2695⟩,⟨⟨Z633,Z3670,Z633,Z633⟩,⟨Z1309,Z4089,Z1309,Z1309⟩,(R u6 Z1920 6),Z2804⟩,⟨⟨(R u1 Z811 1),Z3841,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1420,(R (R u44 (R Z2249 u42 42) 44) u48 48),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3373,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1001,(R Z3961 u109 109),Z1001,Z1001⟩,Z1552,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z480,Z3563,Z480,Z480⟩,⟨(R u71 Z1155 71),Z4033,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1752,Z2726⟩,⟨⟨(R u70 Z673 70),Z3739,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1348 u59 59),Z4109,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1965 7),Z2821⟩,⟨⟨Z870,Z3880,Z870,Z870⟩,Z1453,(R u112 Z2371 112),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3413,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,Z3979,Z1045,Z1045⟩,Z1573,Z2658⟩,⟨⟨(R u44 Z534 44),Z3593,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1194,Z4051,Z1194,Z1194⟩,(R u44 Z1810 44),Z2761⟩,⟨⟨Z709,Z3780,Z709,Z709⟩,⟨Z1383,(R Z4137 u109 109),Z1383,Z1383⟩,(R u71 Z2000 71),Z2845⟩,⟨⟨Z898,Z3905,Z898,Z898⟩,Z1487,(R u128 (R u112 Z2469 112) 128),(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R u128 (R u112 Z3304 112) 128),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨Z942,Z3929,Z942,Z942⟩,Z1514,Z2551⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3495,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1093 70),Z4003,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u128 Z1617 128),Z2683⟩,⟨⟨Z584,Z3635,Z584,Z584⟩,⟨Z1271,Z4075,Z1271,Z1271⟩,Z1869,Z2788⟩,⟨⟨(R u112 Z778 112),Z3824,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1408,Z4164,Z1408,Z1408⟩,(R u106 Z2161 106),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3328,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z3947,Z976,Z976⟩,Z1535,Z2594⟩,⟨⟨Z424,Z3524,Z424,Z424⟩,⟨(R u7 Z1127 7),Z4019,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1705,Z2700⟩,⟨⟨(R u6 Z642 6),Z3696,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4095,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1925 6),Z2808⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3860,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1425,(R Z2299 u41 41),(R u44 Z3072 44)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3380,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1013,Z3967,Z1013,Z1013⟩,Z1558,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z487,Z3569,Z487,Z487⟩,⟨Z1168,(R Z4038 u107 107),Z1168,Z1168⟩,Z1763,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z682,Z3749,Z682,Z682⟩,⟨(R (R Z1371 u89 89) u123 123),(R (R Z4123 u107 107) u109 109),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1973 7),Z2830⟩,⟨⟨Z876,Z3884,Z876,Z876⟩,Z1468,Z2393,Z3178⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3425,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1054 u69 69),Z3983,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1579,Z2662⟩,⟨⟨(R u44 Z542 44),Z3599,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1207,Z4057,Z1207,Z1207⟩,Z1828,Z2766⟩,⟨⟨(R u71 Z723 71),Z3787,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1387,Z4148,Z1387,Z1387⟩,Z2011,Z2850⟩,⟨⟨Z905,Z3909,Z905,Z905⟩,Z1492,(R u128 (R u112 Z2481 112) 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 Z3308 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z949,Z3933,Z949,Z949⟩,Z1519,(R Z2565 u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3505,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z4007,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u128 Z1629 128),Z2687⟩,⟨⟨Z596,Z3644,Z596,Z596⟩,⟨Z1281,(R Z4080 u107 107),Z1281,Z1281⟩,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2793⟩,⟨⟨(R u1 Z795 1),Z3828,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1412,(R u44 Z2179 44),(R u128 Z2890 128)⟩⟩,⟨⟨⟨Z161,Z3337,Z161,Z161⟩,⟨Z986,Z3951,Z986,Z986⟩,Z1539,(R Z2615 u59 59)⟩,⟨⟨Z459,Z3546,Z459,Z459⟩,⟨(R u71 Z1139 71),Z4025,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u106 Z1733 106),Z2707⟩,⟨⟨(R u6 Z650 6),Z3721,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1330,Z4099,Z1330,Z1330⟩,(R u70 Z1941 70),Z2812⟩,⟨⟨Z852,Z3866,Z852,Z852⟩,Z1430,Z2337,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3386,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1027 u5 5),Z3971,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1562,Z2650⟩,⟨⟨Z496,Z3575,Z496,Z496⟩,⟨Z1176,Z4043,Z1176,Z1176⟩,(R (R Z1794 u97 97) u107 107),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z694 7),Z3763,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1375,(R Z4128 u107 107),Z1375,Z1375⟩,(R u7 Z1978 7),Z2835⟩,⟨⟨Z884,Z3896,Z884,Z884⟩,(R (R Z1479 u89 89) u125 125),Z2398,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3446,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1065 6),Z3987,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1585,Z2666⟩,⟨⟨Z556,Z3608,Z556,Z556⟩,⟨(R u57 Z1220 57),Z4061,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1841,Z2771⟩,⟨⟨(R u71 Z730 71),Z3794,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1391,Z4152,Z1391,Z1391⟩,(R Z2033 u48 48),Z2859⟩,⟨⟨Z916,Z3913,Z916,Z916⟩,Z1497,(R u57 Z2496 57),(R u128 Z3291 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 (R u112 Z3296 112) 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z928,(R Z3920 u107 107),Z928,Z928⟩,Z1506,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z303 71),Z3470,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1074 6),Z3992,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1601,Z2676⟩,⟨⟨Z567,Z3616,Z567,Z567⟩,⟨(R u57 Z1231 57),(R Z4067 u107 107),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1851 u108 108),Z2781⟩,⟨⟨Z745,Z3810,Z745,Z745⟩,⟨Z1400,Z4157,Z1400,Z1400⟩,(R u112 Z2048 112),Z2869⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3318,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z962,Z3938,Z962,Z962⟩,Z1526,Z2583⟩,⟨⟨(R u1 Z370 1),Z3512,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1113 7),Z4012,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1653 1),Z2692⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z3661,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,⟨(R Z1295 u58 58),Z4086,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1914 6),Z2801⟩,⟨⟨(R u1 Z806 1),Z3835,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1417,(R u44 Z2233 44),(R u128 Z2902 128)⟩⟩,⟨⟨⟨Z189,Z3353,Z189,Z189⟩,⟨Z998,Z3956,Z998,Z998⟩,Z1547,Z2626⟩,⟨⟨Z474,Z3557,Z474,Z474⟩,⟨(R u71 Z1150 71),Z4030,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1748,Z2723⟩,⟨⟨(R u70 Z667 70),Z3730,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1345 u59 59),Z4106,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1952,Z2818⟩,⟨⟨Z863,Z3876,Z863,Z863⟩,Z1450,(R u112 (R u106 Z2367 106) 112),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3407,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1039,Z3976,Z1039,Z1039⟩,Z1567,Z2655⟩,⟨⟨Z528,Z3582,Z528,Z528⟩,⟨Z1187,Z4048,Z1187,Z1187⟩,Z1803,Z2757⟩,⟨⟨(R u7 Z703 7),Z3775,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1380,(R Z4134 u109 109),Z1380,Z1380⟩,(R u71 Z1994 71),Z2840⟩,⟨⟨Z895,Z3902,Z895,Z895⟩,Z1484,(R u112 Z2418 112),Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3301 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z935,Z3926,Z935,Z935⟩,Z1511,Z2542⟩,⟨⟨(R u71 Z311 71),Z3488,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),(R Z3998 u109 109),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1611 u64 64),Z2680⟩,⟨⟨(R Z578 u108 108),Z3625,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1237,Z4072,Z1237,Z1237⟩,Z1860,Z2785⟩,⟨⟨Z771,Z3818,Z771,Z771⟩,⟨Z1405,Z4161,Z1405,Z1405⟩,(R u106 (R u105 Z2148 105) 106),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3323,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,Z3944,Z973,Z973⟩,Z1531,(R Z2590 u113 113)⟩,⟨⟨(R u1 Z385 1),Z3519,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1122 7),Z4016,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1693,Z2696⟩,⟨⟨(R u6 Z635 6),Z3684,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4090,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1921 6),Z2805⟩,⟨⟨(R u65 Z821 65),Z3854,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1421,Z2278,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3375,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1002,(R Z3962 u109 109),Z1002,Z1002⟩,Z1553,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z481,Z3564,Z481,Z481⟩,⟨(R u71 Z1156 71),Z4034,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1754,Z2729⟩,⟨⟨(R u70 Z676 70),Z3742,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1356,Z4110,Z1356,Z1356⟩,(R u7 Z1967 7),Z2823⟩,⟨⟨Z872,Z3881,Z872,Z872⟩,Z1454,(R u106 Z2372 106),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3415,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1048,Z3980,Z1048,Z1048⟩,Z1575,Z2659⟩,⟨⟨(R u44 Z537 44),Z3595,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1196,(R Z4053 u107 107),Z1196,Z1196⟩,Z1812,Z2762⟩,⟨⟨(R u71 Z714 71),Z3783,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1384,(R Z4138 u109 109),Z1384,Z1384⟩,(R u71 Z2002 71),Z2846⟩,⟨⟨Z900,Z3906,Z900,Z900⟩,Z1488,(R u128 (R u112 Z2475 112) 128),(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u128 Z3305 128),Z35,Z35⟩,⟨Z945,Z3930,Z945,Z945⟩,Z1516,Z2554⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3498,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z4004,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u128 Z1620 128),Z2684⟩,⟨⟨Z587,Z3639,Z587,Z587⟩,⟨Z1274,Z4076,Z1274,Z1274⟩,(R Z1874 u5 5),Z2790⟩,⟨⟨(R u112 Z784 112),Z3825,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1409,Z4165,Z1409,Z1409⟩,(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3331,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,Z3948,Z977,Z977⟩,Z1536,Z2601⟩,⟨⟨Z427,Z3534,Z427,Z427⟩,⟨(R u7 Z1129 7),Z4020,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1715 u42 42),Z2701⟩,⟨⟨(R u6 Z644 6),Z3716,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1322,Z4096,Z1322,Z1322⟩,(R u70 Z1935 70),Z2809⟩,⟨⟨Z845,Z3861,Z845,Z845⟩,Z1426,(R Z2301 u41 41),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3382,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1019,Z3968,Z1019,Z1019⟩,Z1559,Z2647⟩,⟨⟨Z490,Z3570,Z490,Z490⟩,⟨Z1170,(R Z4039 u109 109),Z1170,Z1170⟩,Z1768,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z686,Z3754,Z686,Z686⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4125 u107 107),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1974 7),Z2832⟩,⟨⟨Z878,Z3885,Z878,Z878⟩,(R (R Z1476 u89 89) u125 125),Z2394,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3441,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1057,Z3984,Z1057,Z1057⟩,Z1582,Z2663⟩,⟨⟨(R u44 Z543 44),Z3602,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1210,Z4058,Z1210,Z1210⟩,Z1829,Z2767⟩,⟨⟨(R u71 Z726 71),Z3789,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1388,Z4149,Z1388,Z1388⟩,Z2014,Z2855⟩,⟨⟨Z907,Z3910,Z907,Z907⟩,Z1493,(R u112 (R Z2483 u108 108) 112),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 (R u112 Z3309 112) 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z950,Z3934,Z950,Z950⟩,Z1520,(R Z2566 u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3506,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z4008,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1634,Z2688⟩,⟨⟨Z599,Z3645,Z599,Z599⟩,⟨(R Z1291 u58 58),(R Z4081 u109 109),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R (R (R Z1904 u69 69) u97 97) u109 109),Z2794⟩,⟨⟨(R u1 Z798 1),Z3829,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1413,Z2188,(R u128 Z2893 128)⟩⟩,⟨⟨⟨Z162,Z3339,Z162,Z162⟩,⟨Z992,Z3952,Z992,Z992⟩,Z1540,(R Z2616 u59 59)⟩,⟨⟨(R u106 Z460 106),Z3547,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u71 Z1142 71),Z4026,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u106 Z1736 106),Z2712⟩,⟨⟨(R u6 Z651 6),Z3722,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1336,Z4100,Z1336,Z1336⟩,(R u70 Z1944 70),Z2813⟩,⟨⟨Z854,Z3868,Z854,Z854⟩,Z1433,Z2339,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3388,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1029 u5 5),Z3972,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1563,Z2651⟩,⟨⟨Z506,Z3577,Z506,Z506⟩,⟨Z1178,Z4044,Z1178,Z1178⟩,(R (R Z1798 u97 97) u107 107),Z2753⟩,⟨⟨(R u7 Z695 7),Z3765,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1376,(R Z4129 u107 107),Z1376,Z1376⟩,Z1979,Z2836⟩,⟨⟨Z886,Z3897,Z886,Z886⟩,(R (R Z1480 u89 89) u125 125),Z2399,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3462,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1067 6),Z3988,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1587,Z2667⟩,⟨⟨Z559,Z3610,Z559,Z559⟩,⟨(R u57 Z1223 57),Z4062,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1846 u108 108),Z2776⟩,⟨⟨(R u71 Z732 71),Z3801,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1392,Z4153,Z1392,Z1392⟩,Z2038,Z2860⟩,⟨⟨Z919,Z3914,Z919,Z919⟩,Z1499,(R u57 Z2497 57),(R u128 Z3292 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3297 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z929,(R Z3921 u109 109),Z929,Z929⟩,Z1508,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z308 71),Z3471,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1076 6),(R Z3995 u107 107),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1604,Z2677⟩,⟨⟨(R Z575 u108 108),Z3617,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1232 57),(R Z4068 u109 109),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1852,Z2782⟩,⟨⟨Z751,Z3811,Z751,Z751⟩,⟨Z1402,Z4158,Z1402,Z1402⟩,Z2049,Z2871⟩⟩,⟨⟨⟨Z88,Z3319,Z88,Z88⟩,⟨Z964,Z3941,Z964,Z964⟩,Z1528,Z2586⟩,⟨⟨(R u1 Z373 1),Z3514,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1116 7),Z4013,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1656 1),Z2693⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z3663,(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,⟨Z1306,Z4087,Z1306,Z1306⟩,(R u6 Z1915 6),Z2802⟩,⟨⟨(R u1 Z808 1),Z3837,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1418,(R u44 Z2243 44),Z2908⟩⟩,⟨⟨⟨Z190,Z3357,Z190,Z190⟩,⟨Z999,(R Z3959 u107 107),Z999,Z999⟩,Z1549,Z2627⟩,⟨⟨Z477,Z3559,Z477,Z477⟩,⟨(R u71 Z1152 71),Z4031,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1749,Z2724⟩,⟨⟨(R u70 Z668 70),Z3733,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1346 u59 59),Z4107,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1958,Z2819⟩,⟨⟨Z866,Z3877,Z866,Z866⟩,Z1451,(R u112 (R u106 Z2368 106) 112),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3408,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1041,Z3977,Z1041,Z1041⟩,Z1571,Z2656⟩,⟨⟨(R u44 Z531 44),Z3589,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1189,Z4049,Z1189,Z1189⟩,(R u44 Z1804 44),Z2758⟩,⟨⟨(R u7 Z704 7),Z3776,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1381,(R Z4135 u109 109),Z1381,Z1381⟩,(R u71 Z1997 71),Z2843⟩,⟨⟨Z896,Z3903,Z896,Z896⟩,Z1485,(R (R Z2434 u107 107) u109 109),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R u112 Z3302 112) 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,Z3927,Z937,Z937⟩,Z1512,Z2545⟩,⟨⟨(R u71 Z312 71),Z3489,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),Z4001,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1612 u64 64),Z2681⟩,⟨⟨(R Z579 u108 108),Z3632,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1269,Z4073,Z1269,Z1269⟩,Z1863,Z2786⟩,⟨⟨(R u112 Z772 112),Z3820,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1406,Z4162,Z1406,Z1406⟩,(R u106 (R u105 Z2150 105) 106),Z2882⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3325,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z974,Z3945,Z974,Z974⟩,Z1533,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z391 u41 41),Z3521,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u7 Z1124 7),Z4017,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1696,Z2698⟩,⟨⟨(R u6 Z638 6),Z3689,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4092 u107 107),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1923 6),Z2806⟩,⟨⟨(R u65 Z824 65),Z3858,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1422,Z2280,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3376,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1003,Z3965,Z1003,Z1003⟩,Z1555,(R Z2643 u113 113)⟩,⟨⟨Z484,Z3566,Z484,Z484⟩,⟨Z1158,Z4035,Z1158,Z1158⟩,Z1758,Z2730⟩,⟨⟨(R u70 Z677 70),Z3743,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1365,Z4111,Z1365,Z1365⟩,(R u7 Z1968 7),Z2824⟩,⟨⟨Z873,Z3882,Z873,Z873⟩,Z1456,(R u106 Z2374 106),Z3158⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3417,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1051 u69 69),Z3981,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1576,Z2660⟩,⟨⟨Z538,Z3596,Z538,Z538⟩,⟨Z1200,(R Z4054 u109 109),Z1200,Z1200⟩,(R u44 Z1817 44),Z2764⟩,⟨⟨(R u71 Z717 71),Z3784,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1385,(R Z4139 u109 109),Z1385,Z1385⟩,(R u71 Z2003 71),Z2847⟩,⟨⟨Z902,Z3907,Z902,Z902⟩,Z1490,(R u112 Z2476 112),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u128 (R u112 Z3306 112) 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z947,Z3931,Z947,Z947⟩,Z1517,(R Z2562 u58 58)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3500,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z4005,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u128 Z1626 128),Z2685⟩,⟨⟨Z590,Z3641,Z590,Z590⟩,⟨Z1277,Z4077,Z1277,Z1277⟩,(R Z1875 u5 5),Z2791⟩,⟨⟨Z786,Z3826,Z786,Z786⟩,⟨Z1410,Z4166,Z1410,Z1410⟩,(R u44 Z2175 44),(R u128 Z2887 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3333,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z979,Z3949,Z979,Z979⟩,Z1537,Z2604⟩,⟨⟨Z433,Z3540,Z433,Z433⟩,⟨(R u7 Z1130 7),(R Z4022 u107 107),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u106 Z1730 106),Z2703⟩,⟨⟨(R u6 Z647 6),Z3718,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1327,Z4097,Z1327,Z1327⟩,(R u70 Z1938 70),Z2810⟩,⟨⟨Z847,Z3862,Z847,Z847⟩,Z1427,(R Z2302 u41 41),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3384,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1022,Z3969,Z1022,Z1022⟩,Z1560,Z2648⟩,⟨⟨Z493,Z3572,Z493,Z493⟩,⟨Z1172,Z4041,Z1172,Z1172⟩,Z1769,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z688 7),Z3756,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1373 u123 123),(R Z4126 u107 107),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1976 7),Z2833⟩,⟨⟨Z880,Z3886,Z880,Z880⟩,(R (R Z1477 u89 89) u125 125),Z2395,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3443,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1060 6),Z3985,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1583,Z2664⟩,⟨⟨Z554,Z3603,Z554,Z554⟩,⟨Z1212,Z4059,Z1212,Z1212⟩,Z1831,Z2768⟩,⟨⟨(R u71 Z727 71),Z3791,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1389,Z4150,Z1389,Z1389⟩,Z2017,Z2856⟩,⟨⟨Z911,Z3911,Z911,Z911⟩,Z1494,(R u57 Z2490 57),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 (R u112 Z3310 112) 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z3935,Z951,Z951⟩,Z1522,(R Z2567 u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3508,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z4009,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1644 1),Z2689⟩,⟨⟨(R Z601 u5 5),Z3651,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1292 u58 58),Z4083,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1905,Z2796⟩,⟨⟨(R u1 Z800 1),Z3830,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1414,(R (R Z2196 u41 41) u59 59),(R u128 Z2894 128)⟩⟩,⟨⟨⟨Z163,Z3341,Z163,Z163⟩,⟨Z993,Z3953,Z993,Z993⟩,Z1541,(R Z2618 u59 59)⟩,⟨⟨(R u106 Z463 106),Z3550,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u71 Z1144 71),Z4027,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1742 u97 97),Z2713⟩,⟨⟨(R u6 Z653 6),Z3725,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1339,Z4101,Z1339,Z1339⟩,(R u70 Z1947 70),Z2814⟩,⟨⟨Z856,Z3873,Z856,Z856⟩,Z1440,(R (R Z2351 u42 42) u48 48),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3390,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1030 u5 5),Z3973,(R Z1030 u5 5),(R Z1030 u5 5)⟩,Z1564,Z2652⟩,⟨⟨(R (R Z522 u73 73) u107 107),Z3578,(R (R Z522 u73 73) u107 107),(R (R Z522 u73 73) u107 107)⟩,⟨Z1181,Z4045,Z1181,Z1181⟩,Z1799,Z2754⟩,⟨⟨(R u7 Z697 7),Z3767,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1377,(R Z4130 u107 107),Z1377,Z1377⟩,(R u71 Z1988 71),Z2837⟩,⟨⟨Z889,Z3898,Z889,Z889⟩,Z1481,Z2401,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3465,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1069 6),Z3989,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1589,Z2670⟩,⟨⟨Z561,Z3613,Z561,Z561⟩,⟨(R u57 Z1225 57),Z4063,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1847 u108 108),Z2777⟩,⟨⟨Z735,Z3803,Z735,Z735⟩,⟨Z1393,Z4154,Z1393,Z1393⟩,(R u112 Z2042 112),Z2862⟩,⟨⟨Z921,Z3915,Z921,Z921⟩,Z1500,(R u57 Z2499 57),(R u128 (R u112 Z3293 112) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R u112 Z3298 112) 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z931,(R Z3922 u109 109),Z931,Z931⟩,Z1509,Z2511⟩,⟨⟨(R u71 Z309 71),Z3472,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1077 6),(R Z3996 u107 107),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1609 u64 64),Z2678⟩,⟨⟨(R Z576 u108 108),Z3619,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1234 57),Z4070,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1854,Z2783⟩,⟨⟨(R Z761 u48 48),Z3816,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1403,Z4159,Z1403,Z1403⟩,(R u112 Z2054 112),Z2875⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3320,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z966,Z3942,Z966,Z966⟩,Z1529,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u1 Z376 1),Z3515,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1118 7),Z4014,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1659 1),Z2694⟩,⟨⟨(R (R (R Z632 u69 69) u73 73) u109 109),Z3668,(R (R (R Z632 u69 69) u73 73) u109 109),(R (R (R Z632 u69 69) u73 73) u109 109)⟩,⟨Z1307,Z4088,Z1307,Z1307⟩,(R u6 Z1918 6),Z2803⟩,⟨⟨(R u1 Z809 1),Z3839,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1419,(R (R u44 (R Z2245 u42 42) 44) u48 48),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3372,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1000,(R Z3960 u107 107),Z1000,Z1000⟩,Z1550,Z2639⟩,⟨⟨Z478,Z3560,Z478,Z478⟩,⟨(R u71 Z1153 71),Z4032,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1751,Z2725⟩,⟨⟨(R u70 Z670 70),Z3735,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1347 u59 59),Z4108,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1962 7),Z2820⟩,⟨⟨Z868,Z3879,Z868,Z868⟩,Z1452,(R u112 Z2369 112),(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3412,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1043,Z3978,Z1043,Z1043⟩,Z1572,Z2657⟩,⟨⟨Z532,Z3591,Z532,Z532⟩,⟨Z1190,Z4050,Z1190,Z1190⟩,Z1806,Z2760⟩,⟨⟨(R u7 Z706 7),Z3778,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1382,(R Z4136 u109 109),Z1382,Z1382⟩,(R u71 Z1999 71),Z2844⟩,⟨⟨Z897,Z3904,Z897,Z897⟩,Z1486,(R u128 (R u112 Z2464 112) 128),(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3303 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z939,Z3928,Z939,Z939⟩,Z1513,Z2548⟩,⟨⟨(R u71 Z313 71),Z3491,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1091 70),Z4002,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1613 u64 64),Z2682⟩,⟨⟨Z580,Z3633,Z580,Z580⟩,⟨Z1270,Z4074,Z1270,Z1270⟩,Z1866,Z2787⟩,⟨⟨Z777,Z3823,Z777,Z777⟩,⟨Z1407,Z4163,Z1407,Z1407⟩,(R u106 (R u105 Z2152 105) 106),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3327,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z975,Z3946,Z975,Z975⟩,Z1534,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z421,Z3522,Z421,Z421⟩,⟨(R u7 Z1126 7),Z4018,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1699,Z2699⟩,⟨⟨(R u6 Z641 6),Z3690,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4093 u109 109),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1924 6),Z2807⟩,⟨⟨(R u65 Z830 65),Z3859,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1423,(R Z2297 u41 41),Z3052⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3378,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1004,Z3966,Z1004,Z1004⟩,Z1557,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z486,Z3568,Z486,Z486⟩,⟨Z1163,Z4036,Z1163,Z1163⟩,Z1760,Z2742⟩,⟨⟨(R u70 Z679 70),Z3746,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4112,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1971 7),Z2829⟩,⟨⟨Z875,Z3883,Z875,Z875⟩,Z1462,Z2382,Z3168⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3424,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1053 u69 69),Z3982,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1578,Z2661⟩,⟨⟨(R u44 Z540 44),Z3598,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1202,Z4056,Z1202,Z1202⟩,Z1822,Z2765⟩,⟨⟨(R u71 Z720 71),Z3786,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1386,Z4147,Z1386,Z1386⟩,(R u71 Z2004 71),Z2849⟩,⟨⟨Z903,Z3908,Z903,Z903⟩,Z1491,(R u128 (R u112 Z2477 112) 128),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u128 (R u112 Z3307 112) 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z948,Z3932,Z948,Z948⟩,Z1518,(R Z2563 u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3501,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z4006,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u128 Z1628 128),Z2686⟩,⟨⟨Z593,Z3642,Z593,Z593⟩,⟨Z1280,Z4078,Z1280,Z1280⟩,Z1881,Z2792⟩,⟨⟨Z792,Z3827,Z792,Z792⟩,⟨Z1411,Z4167,Z1411,Z1411⟩,(R u44 Z2177 44),Z2888⟩⟩,⟨⟨⟨Z141,Z3335,Z141,Z141⟩,⟨Z983,Z3950,Z983,Z983⟩,Z1538,Z2607⟩,⟨⟨(R Z443 u42 42),Z3545,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨Z1132,(R Z4023 u109 109),Z1132,Z1132⟩,Z1731,Z2704⟩,⟨⟨(R u6 Z648 6),Z3719,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1328,Z4098,Z1328,Z1328⟩,(R u70 Z1940 70),Z2811⟩,⟨⟨Z849,Z3864,Z849,Z849⟩,Z1428,Z2329,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3385,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z3970,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1561,Z2649⟩,⟨⟨Z495,Z3574,Z495,Z495⟩,⟨Z1174,Z4042,Z1174,Z1174⟩,Z1778,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z691 7),Z3757,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4127 u107 107),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1977 7),Z2834⟩,⟨⟨Z882,Z3895,Z882,Z882⟩,(R Z1478 u125 125),Z2396,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3445,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1063 6),Z3986,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1584,Z2665⟩,⟨⟨Z555,Z3606,Z555,Z555⟩,⟨Z1213,Z4060,Z1213,Z1213⟩,Z1832,Z2770⟩,⟨⟨(R u71 Z729 71),Z3792,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1390,Z4151,Z1390,Z1390⟩,Z2023,Z2857⟩,⟨⟨Z913,Z3912,Z913,Z913⟩,Z1496,(R u57 Z2493 57),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 Z3312 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z952,Z3936,Z952,Z952⟩,Z1523,Z2579⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3509,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z4010,Z1105,Z1105⟩,(R u1 Z1647 1),Z2690⟩,⟨⟨(R Z602 u5 5),Z3654,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1293 u58 58),Z4084,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1909 6),Z2797⟩,⟨⟨(R u1 Z802 1),Z3832,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1415,(R u44 Z2231 44),(R u128 Z2896 128)⟩⟩,⟨⟨⟨Z187,Z3351,Z187,Z187⟩,⟨Z995,Z3954,Z995,Z995⟩,Z1543,(R Z2619 u59 59)⟩,⟨⟨(R u106 Z466 106),Z3551,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u71 Z1146 71),Z4028,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1746,Z2721⟩,⟨⟨(R u70 Z661 70),Z3726,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1343,(R Z4103 u107 107),Z1343,Z1343⟩,(R u70 Z1950 70),Z2815⟩,⟨⟨Z858,Z3874,Z858,Z858⟩,Z1445,(R (R Z2355 u42 42) u48 48),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3403,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1035,Z3974,Z1035,Z1035⟩,Z1565,Z2653⟩,⟨⟨(R (R Z526 u73 73) u107 107),Z3579,(R (R Z526 u73 73) u107 107),(R (R Z526 u73 73) u107 107)⟩,⟨Z1184,Z4046,Z1184,Z1184⟩,Z1800,Z2755⟩,⟨⟨(R u7 Z700 7),Z3771,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1378,(R Z4131 u107 107),Z1378,Z1378⟩,(R u71 Z1991 71),Z2838⟩,⟨⟨Z892,Z3900,Z892,Z892⟩,Z1482,(R Z2404 u48 48),(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3467,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1071 6),Z3990,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1592,Z2674⟩,⟨⟨Z564,Z3614,Z564,Z564⟩,⟨(R u57 Z1226 57),Z4064,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1849 u108 108),Z2778⟩,⟨⟨Z739,Z3805,Z739,Z739⟩,⟨Z1394,Z4155,Z1394,Z1394⟩,Z2043,Z2863⟩,⟨⟨Z924,Z3916,Z924,Z924⟩,Z1502,(R u57 Z2502 57),(R u128 Z3294 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477760 ok2477760)
