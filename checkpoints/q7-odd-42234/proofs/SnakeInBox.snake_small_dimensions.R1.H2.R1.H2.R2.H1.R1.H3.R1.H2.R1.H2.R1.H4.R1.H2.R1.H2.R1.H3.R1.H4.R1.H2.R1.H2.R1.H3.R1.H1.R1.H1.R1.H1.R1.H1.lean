import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s1811421 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 129207314784459) (lf 139104127639725) (lf 126458199326806)) (node (lf 12819112095) (lf 121510330671253) (lf 2097384) (lf 12819112095)) (node (lf 15906349229) (lf 121510733455517) (lf 3195149) (lf 15906349229)) (node (lf 17114325151) (lf 15638241477) (lf 3441009) (lf 17114325151))) (node (node (lf 1812111379) (lf 15906513101) (lf 69826572574799) (lf 138553498501216)) (node (lf 11208532131) (lf 1777753) (lf 114852675792889672658419772) (lf 11208532131)) (node (lf 11879694508) (lf 69825498701855) (lf 3277119) (lf 11879694508)) (node (lf 55531042054213) (lf 15638257831) (lf 3359103) (lf 55531042054213))) (node (node (lf 5838725143) (lf 14966972615) (lf 9372026984762366017742) (lf 139654889193596)) (node (lf 11745419427) (lf 14564368585) (lf 141304358887615) (lf 11745419427)) (node (lf 1531963) (lf 140202699579599) (lf 3375445) (lf 1531963)) (node (lf 56630687899719) (lf 132506789404873) (lf 1736788) (lf 56630687899719))) (node (node (lf 837756402579759250) (lf 5839167571) (lf 1007733) (lf 837756402579759250)) (node (lf 129205167055019) (lf 68725987057755) (lf 17249050865) (lf 129205167055019)) (node (lf 16980091067) (lf 9445746397716005126304) (lf 3514795) (lf 16980091067)) (node (lf 99135754527523827993837576) (lf 62129722712109) (lf 128656283091016) (lf 99135754527523827993837576)))) (node (node (node (lf 13020446866) (lf 1053955576194228418) (lf 139104396091565) (lf 139652339056726)) (node (lf 14966579355) (lf 120960574849172) (lf 8389615723) (lf 14966579355)) (node (lf 4228243495) (lf 139103322218653) (lf 3162383) (lf 4228243495)) (node (lf 13356277955) (lf 130307766132933) (lf 3391859) (lf 13356277955))) (node (node (lf 10134659219) (lf 6376005711) (lf 69826438291503) (lf 131956697071716)) (node (lf 1368227) (lf 53332287348809) (lf 114852675792886373586534460) (lf 1368227)) (node (lf 3959840787) (lf 123710025195735) (lf 3162439) (lf 3959840787)) (node (lf 117111747322053) (lf 62129454243941) (lf 3473791) (lf 117111747322053))) (node (node (lf 2214780949) (lf 1712209) (lf 1974385) (lf 2214780949)) (node (lf 3288653861) (lf 104576584825608357357961290) (lf 140754602934462) (lf 3288653861)) (node (lf 105016045559963) (lf 9371954918370892693662) (lf 3359063) (lf 105016045559963)) (node (lf 12027736550504854511682) (lf 16175145161) (lf 1867876) (lf 12027736550504854511682))) (node (node (lf 6241361941) (lf 6107619411) (lf 974899) (lf 6241361941)) (node (lf 3288703019) (lf 53332555767837) (lf 1157564759124345056) (lf 3288703019)) (node (lf 16980091037) (lf 1876163) (lf 3457381) (lf 16980091037)) (node (lf 128107668906183) (lf 68726792478765) (lf 117661971955796) (lf 128107668906183)))) (node (node (node (lf 1679517) (lf 7315529805) (lf 9298240007368016167084) (lf 128657491050586)) (node (lf 6509830175) (lf 103367511432038939215151126) (lf 8523833435) (lf 6509830175)) (node (lf 11745452199) (lf 9298167940976811278492) (lf 3326223) (lf 11745452199)) (node (lf 1630403) (lf 1062977070777794724) (lf 3187075) (lf 1630403))) (node (node (lf 1220629) (lf 6375989319) (lf 132507192058031) (lf 131956831289446)) (node (lf 6778363941) (lf 6510288981) (lf 140754468700348) (lf 6778363941)) (node (lf 1540244) (lf 123710025162959) (lf 3375433) (lf 1540244)) (node (lf 1026937276696404162) (lf 7584161895) (lf 119859250413626) (lf 1026937276696404162))) (node (node (lf 50031738707987) (lf 62127843418185) (lf 141303419347177) (lf 50031738707987)) (node (lf 58827831894059) (lf 122610245001371) (lf 70927023841393) (lf 58827831894059)) (node (lf 103366643761306) (lf 106390194929471084095537232) (lf 3359067) (lf 103366643761306)) (node (lf 127007486189767) (lf 13355992209000642732074) (lf 2064508) (lf 127007486189767))) (node (node (lf 10537361557) (lf 1744981) (lf 8389566565) (lf 10537361557)) (node (lf 7315365933) (lf 68725718556701) (lf 3219847) (lf 7315365933)) (node (lf 69823216705567) (lf 1892515) (lf 3424615) (lf 69823216705567)) (node (lf 1044949476249747652) (lf 68727060930637) (lf 126458065109076) (lf 1044949476249747652)))) (node (node (node (lf 1433759) (lf 14832738507) (lf 69826572574827) (lf 125359358771296)) (node (lf 1335331) (lf 122060287959238) (lf 8255135803) (lf 1335331)) (node (lf 16040452263) (lf 69825498701915) (lf 3195179) (lf 16040452263)) (node (lf 55530236715075) (lf 13208400238713586106406) (lf 3416479) (lf 55530236715075))) (node (node (lf 14295408787) (lf 16040730831) (lf 140203773485263) (lf 138554169589866)) (node (lf 125355869642914) (lf 14564384981) (lf 115457138711704186634747998) (lf 125355869642914)) (node (lf 1556646) (lf 140202699612375) (lf 3490121) (lf 1556646)) (node (lf 47833655337027) (lf 7047258185) (lf 131953878499386) (lf 47833655337027))) (node (node (lf 102815008776339) (lf 12396716473473078771788) (lf 8892402629997261095088) (lf 102815008776339)) (node (lf 129204361732267) (lf 120960977551514) (lf 17249067261) (lf 129204361732267)) (node (lf 68723570860061) (lf 123710025179297) (lf 3408225) (lf 68723570860061)) (node (lf 1035941177416278210) (lf 1071986469458493610) (lf 119860189937736) (lf 1035941177416278210))) (node (node (lf 14832345237) (lf 102762974708232082422267924) (lf 8523800663) (lf 14832345237)) (node (lf 12685025453) (lf 139103322218715) (lf 3482023) (lf 12685025453)) (node (lf 17114325179) (lf 1876069) (lf 3457387) (lf 17114325179)) (node (lf 12175256455500821782594) (lf 132507057873101) (lf 139652204838996) (lf 12175256455500821782594))))) (node (node (node (node (lf 1335443) (lf 120410416439491) (lf 132507057823949) (lf 128657222615126)) (node (lf 14966595743) (lf 120960776315076) (lf 2097368) (lf 14966595743)) (node (lf 8707709976289488486564) (lf 139103053766861) (lf 3244301) (lf 8707709976289488486564)) (node (lf 1144019321196232862) (lf 15638241445) (lf 3457393) (lf 1144019321196232862))) (node (node (lf 3422724115) (lf 14832738501) (lf 69826572574767) (lf 139653010145376)) (node (lf 11476967587) (lf 53332287348821) (lf 114852675792889672658288700) (lf 11476967587)) (node (lf 16107577518) (lf 69825364451415) (lf 3350935) (lf 16107577518)) (node (lf 55531042086981) (lf 15503777959) (lf 3383707) (lf 55531042086981))) (node (node (lf 14429642899) (lf 16040714439) (lf 9372026984762366017710) (lf 14429642899)) (node (lf 15503515811) (lf 15101272265) (lf 141304358756543) (lf 15503515811)) (node (lf 34638576115739) (lf 140202699579551) (lf 3391829) (lf 34638576115739)) (node (lf 56630687883331) (lf 15638257865) (lf 1753174) (lf 56630687883331))) (node (node (lf 981871590655615122) (lf 6107603027) (lf 958547) (lf 981871590655615122)) (node (lf 129205167022243) (lf 53332555816989) (lf 17249050849) (lf 129205167022243)) (node (lf 139100906021037) (lf 9445746396616225063072) (lf 3375461) (lf 139100906021037)) (node (lf 99135754527527676485877768) (lf 68726792478821) (lf 131954818023496) (lf 99135754527527676485877768)))) (node (node (node (lf 598025) (lf 5436448843) (lf 139104127590605) (lf 123159932829786)) (node (lf 12819095703) (lf 1761367) (lf 8389615707) (lf 12819095703)) (node (lf 7449600047) (lf 139103053717709) (lf 3211535) (lf 7449600047)) (node (lf 13624713411) (lf 130307766132901) (lf 3424627) (lf 13624713411))) (node (node (lf 10403094675) (lf 7449747535) (lf 132507192090831) (lf 138553766936676)) (node (lf 1400995) (lf 6510288983) (lf 141304224522429) (lf 1400995)) (node (lf 1378133375235407890) (lf 123710025195727) (lf 3211591) (lf 1378133375235407890)) (node (lf 125907840344261) (lf 57731273498697) (lf 3506559) (lf 125907840344261))) (node (node (lf 270357) (lf 53331750412361) (lf 111225898279995991999184976) (lf 270357)) (node (lf 401445) (lf 104576584825608357357961242) (lf 1153061708313116862) (lf 401445)) (node (lf 105015911211163) (lf 1843297) (lf 3408215) (lf 105015911211163)) (node (lf 118210990497987) (lf 1080992019110461640) (lf 1884262) (lf 118210990497987))) (node (node (lf 6241624093) (lf 5839151171) (lf 1007699) (lf 6241624093)) (node (lf 3020251173) (lf 68725987057741) (lf 3162371) (lf 3020251173)) (node (lf 1135011022429847708) (lf 1876131) (lf 3506533) (lf 1135011022429847708)) (node (lf 128107132035269) (lf 68727060930661) (lf 119860995244116) (lf 128107132035269)))) (node (node (node (lf 1679533) (lf 6241755205) (lf 8855504637150434525356) (lf 131956025983066)) (node (lf 6509830173) (lf 103367511432038939215052822) (lf 8523833403) (lf 6509830173)) (node (lf 12819226795) (lf 9298167940976408625308) (lf 3162395) (lf 12819226795)) (node (lf 1663171) (lf 1892455) (lf 3219847) (lf 1663171))) (node (node (lf 5704425491) (lf 7449862223) (lf 140203907735759) (lf 138553901154406)) (node (lf 11611185315) (lf 5973385289) (lf 139104060407996) (lf 11611185315)) (node (lf 1343636) (lf 140202833862863) (lf 3408201) (lf 1343636)) (node (lf 1026937276964839618) (lf 7047274569) (lf 123157785346106) (lf 1026937276964839618))) (node (node (lf 10404368998033204142098) (lf 62128917192781) (lf 132507057856721) (lf 10404368998033204142098)) (node (lf 58827831861283) (lf 122060556427466) (lf 70927023841377) (lf 58827831861283)) (node (lf 104466155389082) (lf 106390194929471084095537184) (lf 3391835) (lf 104466155389082)) (node (lf 127008023044291) (lf 13355992207901063725098) (lf 2080894) (lf 127008023044291))) (node (node (lf 12684861595) (lf 102762974726248130400632900) (lf 8389566549) (lf 12684861595)) (node (lf 11611234469) (lf 105181121531399715726917660) (lf 3260675) (lf 11611234469)) (node (lf 1432179320012783646) (lf 1925315) (lf 3457383) (lf 1432179320012783646)) (node (lf 1663051) (lf 68727060930605) (lf 128657088397396) (lf 1663051)))) (node (node (node (lf 1695903) (lf 15906480331) (lf 62129856929871) (lf 126458870415456)) (node (lf 2885984291) (lf 122060287959190) (lf 2072701) (lf 2885984291)) (node (lf 16040583343) (lf 53332690034719) (lf 3277107) (lf 16040583343)) (node (lf 55531042021443) (lf 13208400242012120989734) (lf 3441021) (lf 55531042021443))) (node (node (lf 14295474325) (lf 13893198023) (lf 140203773485231) (lf 139653681234026)) (node (lf 1368103) (lf 15101272279) (lf 115457138711704186634747966) (lf 1368103)) (node (lf 1556630) (lf 122610245099679) (lf 3162443) (lf 1556630)) (node (lf 56629748359235) (lf 7584161865) (lf 138550948364346) (lf 56629748359235))) (node (node (lf 120407194820755) (lf 123709085556937) (lf 9445818464107209818288) (lf 120407194820755)) (node (lf 102815948431523) (lf 122060489179290) (lf 141304359002337) (lf 102815948431523)) (node (lf 1423171021246398492) (lf 141302345474265) (lf 3440993) (lf 1423171021246398492)) (node (lf 1035945575462789314) (lf 1941613) (lf 123158724870216) (lf 1035945575462789314))) (node (node (lf 14832607389) (lf 102762974726248130400518164) (lf 7986798679) (lf 14832607389)) (node (lf 15906250925) (lf 123709890977949) (lf 3514795) (lf 15906250925)) (node (lf 140200551866543) (lf 13134604257418583777348) (lf 3285391) (lf 140200551866543)) (node (lf 12175328513094859710530) (lf 132507057873069) (lf 119861129461846) (lf 12175328513094859710530))))) (node (node (node (node (lf 1597587) (lf 129207314800843) (lf 132507057823917) (lf 131955757547606)) (node (lf 10671579287) (lf 120960776315028) (lf 1900760) (lf 10671579287)) (node (lf 3288719403) (lf 139103053766813) (lf 3260685) (lf 3288719403)) (node (lf 4765294659) (lf 15906676933) (lf 3482023) (lf 4765294659))) (node (node (lf 3422740499) (lf 15906480325) (lf 69826438324327) (lf 126459138850916)) (node (lf 1351843) (lf 48934106603593) (lf 114852675792889672121417788) (lf 1351843)) (node (lf 16107577516) (lf 69825364418639) (lf 3178821) (lf 16107577516)) (node (lf 11953940565911115702338) (lf 1071984270166769830) (lf 3408255) (lf 11953940565911115702338))) (node (node (lf 14429708439) (lf 16040845519) (lf 8855513644349823500462) (lf 14429708439)) (node (lf 15503581351) (lf 1008925627905638600) (lf 140754603065566) (lf 15503581351)) (node (lf 94905178124558541550665770) (lf 8265145767599913156766) (lf 3424597) (lf 94905178124558541550665770)) (node (lf 56630687948871) (lf 16175145189) (lf 1785946) (lf 56630687948871))) (node (node (lf 1946378261) (lf 5704933443) (lf 958515) (lf 1946378261)) (node (lf 837765199746654370) (lf 68725718605909) (lf 141304224686305) (lf 837765199746654370)) (node (lf 139100906021021) (lf 1892581) (lf 3391845) (lf 139100906021021)) (node (lf 99135754527527676485861384) (lf 59930565189709) (lf 138551887888456) (lf 99135754527527676485861384)))) (node (node (node (lf 147339658756124) (lf 5436448837) (lf 139104127590573) (lf 125358956118106)) (node (lf 14966579351) (lf 103367511432038939215151174) (lf 8389615675) (lf 14966579351)) (node (lf 11879702699) (lf 139103053717661) (lf 3244303) (lf 11879702699)) (node (lf 1614019) (lf 128108474179749) (lf 3252619) (lf 1614019))) (node (node (lf 10403111059) (lf 5302214727) (lf 132507192090799) (lf 139653278580836)) (node (lf 1351717) (lf 5973401673) (lf 140754468831452) (lf 1351717)) (node (lf 12684927125) (lf 140202833862875) (lf 3227975) (lf 12684927125)) (node (lf 125908377247941) (lf 7047274597) (lf 1523770) (lf 125908377247941))) (node (node (lf 1269787) (lf 62128917192783) (lf 111225898279995991999184944) (lf 1269787)) (node (lf 32438747504683) (lf 122610379350219) (lf 140203706269886) (lf 32438747504683)) (node (lf 104466222637226) (lf 53332690051153) (lf 3424599) (lf 104466222637226)) (node (lf 127007083520195) (lf 61030211084363) (lf 1917034) (lf 127007083520195))) (node (node (lf 85837127663781805736280084) (lf 5839151123) (lf 679987) (lf 85837127663781805736280084)) (node (lf 4094042157) (lf 68725987057693) (lf 3187075) (lf 4094042157)) (node (lf 1564735) (lf 1925351) (lf 3359079) (lf 1564735)) (node (lf 128107668906181) (lf 62129722662989) (lf 123159530176596) (lf 128107668906181)))) (node (node (node (lf 13691617436) (lf 14027432139) (lf 1957999) (lf 138553095848026)) (node (lf 10805821596) (lf 122610110881991) (lf 8255266907) (lf 10805821596)) (node (lf 16040452267) (lf 1826911) (lf 3277083) (lf 16040452267)) (node (lf 1613893) (lf 13208400242012188368966) (lf 3375485) (lf 1613893))) (node (node (lf 46731190509587) (lf 14027448523) (lf 140203907735727) (lf 139653412798566)) (node (lf 15369281699) (lf 6510288969) (lf 2089087) (lf 15369281699)) (node (lf 12617810068) (lf 140202833862815) (lf 3424585) (lf 12617810068)) (node (lf 1026937276964864197) (lf 62129454227529) (lf 126456320278586) (lf 1026937276964864197))) (node (node (lf 120407194837147) (lf 62128917192777) (lf 141303419314353) (lf 120407194837147)) (node (lf 10994520702001000833058) (lf 122060556427418) (lf 70927023743073) (lf 10994520702001000833058)) (node (lf 1548349) (lf 123710025179345) (lf 3342685) (lf 1548349)) (node (lf 127008023109831) (lf 130307900137643) (lf 116561655005256) (lf 127008023109831))) (node (node (lf 14832345243) (lf 102762089264516544363790356) (lf 7852564565) (lf 14832345243)) (node (lf 12684992683) (lf 123709890978005) (lf 3350935) (lf 12684992683)) (node (lf 12819325103) (lf 1925283) (lf 3359083) (lf 12819325103)) (node (lf 58829979623499) (lf 68726792429645) (lf 131955623329876) (lf 58829979623499)))) (node (node (node (lf 1695919) (lf 14027432133) (lf 62129856929839) (lf 128657893703776)) (node (lf 2886000675) (lf 118761685827734) (lf 70926889492573) (lf 2886000675)) (node (lf 8781505959783715651750) (lf 69825498701911) (lf 3359035) (lf 8781505959783715651750)) (node (lf 46734412161093) (lf 16040927463) (lf 3473789) (lf 46734412161093))) (node (node (lf 116558702747794) (lf 14966972619) (lf 140203773452495) (lf 138554572243056)) (node (lf 6912532515) (lf 14564384969) (lf 115457138711704186634616894) (lf 6912532515)) (node (lf 1360022) (lf 140202699612367) (lf 3195211) (lf 1360022)) (node (lf 47834058006599) (lf 15638257893) (lf 139650460008506) (lf 47834058006599))) (node (node (lf 120409073901723) (lf 132505178579145) (lf 9445818464106941382832) (lf 120409073901723)) (node (lf 129205167038635) (lf 1810525) (lf 17249067249) (lf 129205167038635)) (node (lf 12685107373) (lf 9445746397716005191888) (lf 3473761) (lf 12685107373)) (node (lf 1035945575865442498) (lf 62129722712165) (lf 125357748158536) (lf 1035945575865442498))) (node (node (lf 4228112411) (lf 121510599237829) (lf 17248887001) (lf 4228112411)) (node (lf 12684992677) (lf 121510733455565) (lf 3383707) (lf 12684992677)) (node (lf 140200551866527) (lf 13134604257418583777316) (lf 3375473) (lf 140200551866527)) (node (lf 120410416455883) (lf 139104127639781) (lf 123159664394326) (lf 120410416455883))))) (node (node (node (node (lf 1597603) (lf 129207314768067) (lf 139104396091597) (lf 138552827412566)) (node (lf 12819095707) (lf 118761551593620) (lf 8523849851) (lf 12819095707)) (node (lf 4228259887) (lf 139103322218701) (lf 3326221) (lf 4228259887)) (node (lf 5033730115) (lf 15369543845) (lf 3359091) (lf 5033730115))) (node (node (lf 3422773267) (lf 15906611405) (lf 69826438291535) (lf 128658162139236)) (node (lf 11476983971) (lf 5973401685) (lf 114852565098911132447113276) (lf 11476983971)) (node (lf 3959840803) (lf 69825364418591) (lf 3227973) (lf 3959840803)) (node (lf 117111478853827) (lf 1908841) (lf 3441023) (lf 117111478853827))) (node (node (lf 117658348609682) (lf 8781650092566125297862) (lf 9372026984762365821102) (lf 117658348609682)) (node (lf 126455515504802) (lf 1794139) (lf 140754603065534) (lf 126455515504802)) (node (lf 94905178124558541550665754) (lf 9371954918371161129118) (lf 3473749) (lf 94905178124558541550665754)) (node (lf 12027664488512367419458) (lf 15638241481) (lf 1835104) (lf 12027664488512367419458))) (node (node (lf 4093878299) (lf 5704933395) (lf 974931) (lf 4093878299)) (node (lf 1053937981860438178) (lf 68725987057749) (lf 17248952545) (lf 1053937981860438178)) (node (lf 16980091053) (lf 1925349) (lf 3424613) (lf 16980091053)) (node (lf 128106595147973) (lf 59930565189677) (lf 139651399532616) (lf 128106595147973)))) (node (node (node (lf 1417373) (lf 6241787981) (lf 9298240007368016167116) (lf 126458467762266)) (node (lf 14966841503) (lf 103366625961301253300994070) (lf 8523833451) (lf 14966841503)) (node (lf 12819243183) (lf 8265136760400524181660) (lf 3260687) (lf 12819243183)) (node (lf 13624729795) (lf 130307497435301) (lf 3449251) (lf 13624729795))) (node (node (lf 84672462880915) (lf 7449731147) (lf 140203907735783) (lf 128658296356966)) (node (lf 6778298403) (lf 53332287332425) (lf 140754468831420) (lf 6778298403)) (node (lf 1540260) (lf 123710025195679) (lf 3342663) (lf 1540260)) (node (lf 1026932878649893058) (lf 62129454243913) (lf 116560715481146) (lf 1026932878649893058))) (node (node (lf 50031738724379) (lf 53331750395977) (lf 141303419363561) (lf 50031738724379)) (node (lf 58827831877675) (lf 122610379350171) (lf 2105473) (lf 58827831877675)) (node (lf 104466222637210) (lf 53332689952801) (lf 3473751) (lf 104466222637210)) (node (lf 118211393167559) (lf 13355992209000642732106) (lf 1966192) (lf 118211393167559))) (node (node (lf 10805813403) (lf 6107586627) (lf 13651140118578578735154) (lf 10805813403)) (node (lf 4094009381) (lf 68725718556749) (lf 3195139) (lf 4094009381)) (node (lf 69823216705583) (lf 1892547) (lf 3408231) (lf 69823216705583)) (node (lf 972891882211819716) (lf 62129722662957) (lf 125358553464916) (lf 972891882211819716)))) (node (node (node (lf 148439304618014) (lf 13758980293) (lf 62129856929895) (lf 139652607492186)) (node (lf 15033704604) (lf 122610110881943) (lf 8255266875) (lf 15033704604)) (node (lf 12819226791) (lf 53332690034775) (lf 3490077) (lf 12819226791)) (node (lf 46734143692867) (lf 13208400242012188368934) (lf 3391869) (lf 46734143692867))) (node (node (lf 5704491029) (lf 14966989007) (lf 140203773485287) (lf 131957099724906)) (node (lf 15369347237) (lf 119311441764553) (lf 69826975096895) (lf 15369347237)) (node (lf 12617810068) (lf 122610245099727) (lf 3457353) (lf 12617810068)) (node (lf 1630279) (lf 7584161893) (lf 128655343566906) (lf 1630279))) (node (node (lf 120409073885339) (lf 12396644407632502292552) (lf 9445818464107210014928) (lf 120409073885339)) (node (lf 102816082665643) (lf 999920078253801626) (lf 70926889525345) (lf 102816082665643)) (node (lf 68723570860077) (lf 141302345490649) (lf 3375457) (lf 68723570860077)) (node (lf 963883583378350274) (lf 15772246187) (lf 117661166649416) (lf 963883583378350274))) (node (node (lf 12684861589) (lf 102762974726248130400632852) (lf 8523800679) (lf 12684861589)) (node (lf 15906218155) (lf 123709890977997) (lf 3449251) (lf 15906218155)) (node (lf 12819325087) (lf 1053968771944300706) (lf 3391851) (lf 12819325087)) (node (lf 58829979607107) (lf 68726792429613) (lf 138552693194836) (lf 58829979607107)))) (node (node (node (lf 13825851550) (lf 14832771277) (lf 69826572574823) (lf 131956428636256)) (node (lf 3422904355) (lf 122060220711062) (lf 114852675792889672658419804) (lf 3422904355)) (node (lf 7583703085) (lf 69825498701903) (lf 3277117) (lf 7583703085)) (node (lf 55530505183301) (lf 15638257863) (lf 3506557) (lf 55530505183301))) (node (node (lf 1237015) (lf 16040714443) (lf 140203773452463) (lf 139654083887216)) (node (lf 6912598055) (lf 15101272277) (lf 115457101795695841518534718) (lf 6912598055)) (node (lf 12752044182) (lf 140202699612319) (lf 3178833) (lf 12752044182)) (node (lf 56630151028807) (lf 16175145191) (lf 1638472) (lf 56630151028807))) (node (node (lf 120409073868947) (lf 1080987069898670284) (lf 974965) (lf 120409073868947)) (node (lf 102816082649251) (lf 53332555817045) (lf 17249067233) (lf 102816082649251)) (node (lf 12685107357) (lf 8302034753247350751392) (lf 3490145) (lf 12685107357)) (node (lf 44535120453701) (lf 68727060930667) (lf 126457259802696) (lf 44535120453701))) (node (node (lf 6375858207) (lf 119311307415701) (lf 17181769944) (lf 6375858207)) (node (lf 15906218149) (lf 139103053766869) (lf 3178765) (lf 15906218149)) (node (lf 17114325167) (lf 13134604255219358924836) (lf 3408241) (lf 17114325167)) (node (lf 120410282221763) (lf 139104127639757) (lf 125358687682646) (lf 120410282221763))))))
set_option maxRecDepth 524288 in
private def p1811421 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1dd43bb860b064617f23bbc319063a17ea3bac6230c120c5c30b40d981b20f62129c253049a14023b9c48d091216da3b8c24103b91dbe24584890c211afe23b86be8ecf1d9c3b6c63b07c618b23b5c63b0c7e18d420b83ce8ed30224030476786f618b23b2c3e306f51b0e361863707c618a23b1c01906911d8624684870b791d7e04680468ebb069c0f74719814a04ba361c3df07d6189a35ec06105b11ac632d83110505196e14380790505168e021813a8b27000c2c94599802201822c9c0390b1f04cc09880fd0171162e16083c3090916261608587878e12122bdc0b106f9158623a86b08aa70a8c3614551854a196a29ec4d30e31148e24486bc873711dc1cd400d8a46003200bc57b002d13ce2bd84f2800315ec000451b8b2614f228cc5930a3111be2c7846e8a2f16642c4450f8b32154a282c5a30a09141e2d1855080db1584036446f8b1611ba282c58708dd04ae28d812a80db145c03640178a1e005a006c5070019140e281800c89e71414006400189e600021bfc47506fd1ac61d586b08d8711cc36141c588f6071232dc4750cb51cde26b87368e3311e438c46bd88e21af23a5c3a90e951aee23a86ba8cd3122433440e9878e1b8a06ac0e901a91c8e10b87228b0b077c2254579840a091a2bbc5850af10f561ea82d887f716642bb43f987f20fec00a45098a12005a3adc0f701cd1d661ef84a08eaf0b842f545838b0616142ae458d890e1282277c4ef0001149e2c685268eab029c0a6475389160b8424f475181e605323a7c42509711d3619c84cc8ddf112c2b6c6ef0ad91a5e13485ea8823165c2bf4405880a1a5a207c40f002610422c8c4890cd514a62c885288e9711dc20f83968e9318d423c86008e8f030c09f47458022003c209474385fe12c43a0c2d505a60404039821b00291cfe08a80e68e7b0c3418580148e770c1c18480148e73023c0c1473784aa105c1d783df08951cd615186d28e6704cc097873180ee00f22c4c58908dd1cbe0c0801e8e5b10d40bd84c68daf0abc13186d687230f141c8472b83021322394c2b905091c9e0c0834309911c9603982d88a131644284472383160822390c2c10bb114461ca851106f50dfe139854306fd1c0e23d87028e3f1364262471d89ba11fa38dc48907c6127a38cc4870d891c5e243849e8e2b0ea41bd4713878a12020f0c00b03c11c46240835b09091c3e23983eb0342127c34882728a8b163c2a2470d8a860dea385c4f706f9159e2c785668e0f1c1c2d445358b1e14d2384c03902611c1e2b983948e0b123c25d43d787ae054a381c28d072a1c062b9854e8dbf0aa436f46ff8dba12e237ec16d02711bee2c285828df311ec0e083ad07291a7634e84b88abf15842af46f789120f7c24f46c9800a017c36446f58de20d4a379c15509451bc629085568b431684377c5a30af91bb61d384848dd71a7c25c46e9877e1212373c3bd09091b961df84808da3123c36840c981921132286c50d002d1b8e15e84848dc30abc36fc25506a11b762d385718b1e15c236dc3c705891b66001800506ed196e23d826103820684146865b04e515262a486cc8daf068413946d589ae127a369c26104e51b4620c84b88d9f06dc0f846cd84c209da365c2f909611b2610482da8d8f10941ca46c5863a12e2361c26105ce09dc34884a689ef13dc2b346c184aa112a35fc425072d06e60cf837a833306640dc81e08d7b0f8c25046bb87ca068c1bd46b9877e1ade270848089df164c27745018a02005a35ac0bb072d13fe27f800c8ad306841bd44ed8ad20dea275c4ed09d51ace0e0828c8d6306841bd854304e514ee2c8853a8d5f062c10b81b28d5b028409946ab896212bc18686808d4f088c0d943b78d4e0eec1db85dc886310c422e46a9899e1202353c6290772178a352c3ad0772177a32cc3050cb114de2c285368d4702ec09e46a1893e1a7e28e85948d3b14b4146454d8b1e15322a4c65b051914862d185488a2319cc2b14173802e05cc287857b0a4108ae0e08394845308a411544f5802e13d4288469b88ee109c25c469980be054a34bc40300291a5608b81828d2715a43384681880e1a02348c4f70a891a3e0bc814e8d1b0c7423c84bc8d1710f42624689897214742ab4687822e007a115c22b09711a16194829a8d0714cc2b2c5990ac91a0620480148a270f2423f439b884a0e6a13dc5910a2509d613a846304f519fe19b820505b519f620680148cf710bc26345978b32165a33cc2b9090919de15c84828ceb10d400f456984f2150e2b485850a8d14e62cc85428a3b168c2d044fd89fa147227dc3bd08fd08ce27d8538838b07141468233072914b62a6858f0b4d1436286858d0a5919ce2d1856c8ce311d40d0837e8437086410d466f85720a6a06ac10501a919b612186668cd70f741e8466987c60f3a2bac5a30ae9199e08d801e8437086c256466582fa05ec00f45738b0a15ca322c6450001198e01882768cc3002432fc05f05a913e627c85688cb7196c2a4465d867a007a32dc4fd0a81196618180148caf0594200465582ca058c00a450b8872007a280c50b09e3003427885008ca7105c1cb44eb89d60002328c3750011193e000800d09d6164427f464d89b2131a200c40107fe0052325c2050c930cf4169464788f60e52322c01709de164c28546438a16005a27bc4f70b35) (q (ReplayFast.packedGroup 6 0x1312175c3ab0752178a12fc2eb0bda0b943054235842a0b6c1698075043e0c4a10ac235042a097a406c6af05b60b4c03a82230625201e0bf880690170d04404c4390989201e21d84c6900b046c2224803811619b23fcc119003d1b5617586d4820f11d408347cf87561f3a3f7c4d70fdd1dfe23b877e8fc313543f0471b87521c6a363c4770d8d110e03880148883110400e8442820f0ed408347cd88e21f323f7c3b50fdd1e4e15387928eff123c3bf42ad882e0ab23b2c4710ec91f8623c87f88f5b11e43f0471b88e21eb2176c48d05d90fce24683f285c71264171424b8552092a114c3ad04511c16238871a838f0ebc0e346fd884a1c12279c47309e50e1623c86fc831f08ec0c7412b870a04aa3a5c02d0e9520060aa87ff806204c239ac2e70e6902d600180b50e651ff618c82e106a11fee26c84808ff30c7436847f782f204e23fac7330fb6000c3e3478587761e1238bc4d30e2d1fce05180b88fe3058425947ef88e2068417387cc8fdb0b9c38b4581854616023f5c47107c6148c3f4c37d02aa02b409747e7814202e20c7c18f03b1191e0e086468fcb11cc177819d04e514c60e082310a611f8e01f813a8fc3010419382908fbf081c16947dd877a1202156c3af05591f6e09980290e65024604883528fb3017c0a847d787c60df23e6c3eb0f9a0dea3eac5730b5214f23e9c2610f011f460c681b28f8311d41da87c08e6f017c16c457f88e61cdc173857f0b2e1bda083c2550342112c083837a8f9f0b9c15781a108e215841bd846b0f9b13e42ce849e8f9706340d747b7862a0984156412b831a1eda000c00102551f260b0814c879f0f741e747c7827a14bc09d470588ee1c123e2c12f084f05740af801484d7127c25183f102b213fa118c6730a421f141468293084e09ac13682308f8b19cc1ca47c383e20b12156c2ad0f011f061ee85688f7f0ae414147bd844e01ec00a47bb896212b40b286808f7310040b484b0837311c41fa81b8845311c41144097812e0b523dbc225035d1ed6248832309711ece03980608f5b0fac1be47a580ea018a23fc2c308fd1d6e16184828e97021402346fd84d21bf2351c03f0d451bf619182908dbf137c24146b384d20c5c148458585ce1b4a2c0c4790f4915f621c833d0999113e266844f099115b600c80468a5f045c063451f832e193a27ac47305ca122c25144f384c60b9413b44db81c2054a1ccc0e702a10d7e08880e686b3061c0fc415b89e6147c0ad434d862e1b7a192c4db098906f619281bc84af0cb4264425186c211f41af41c78382071a118c39900821912107c5050b29025e11e82d88103025c04a835901021322106c47b0d65071e20b8646830b059c0b4801481eb053c07a81528213053c0a881130eb5041e2b2857e8107020c04a40ed82f20532065c181008d032605d86fc80ff13441f58471075211dc20f807f072a15bc2b885650b02032c1be407f89a2107c23b8487019212ec08384b907520fac238807f0b0215fc2b3859706fa0dec24f84a1042601ac077810880ff121c268841f08ee032425c823101da12ec083807f07520fac238844b0a1213d429f852f030a0dec27c859d093e083c1a68256830b08c40c2820d038e0c7412b40c9883e0ea426884710b4e16a42b385710df60322076c41f08ee0ea4268848707d611c407684b90b4e16a42b386fb0b0a0dea0efc2b9053103b6076841f08ee0ea4268848707d611c42c0857f0afa159c2cb851d06fa0dec24f84a1097603bc0cf806b020e042627887ac81db107c23b83a909a2121c1f584710896113412881df06f6158c27c851d0b3a12ec24f84a1020e1eb403580ed09e1041e20f83a909a20fac08481070e9615b422647b186de1ebe1b880088f5b08c403f86428d3b0afc24141bd884206f434e467d83ce06240d7442385ea0a120b7c49302de108c25d4527881619f20f2c2b503c90bb617681590945140e0d285270a050fce0ab83f309411e4e2a685450f26012436640c98e960fac064837c817b02f41cb47ab8316085c0d7470785fe0a1234dc427037e1c1c34d411f823e0fcc22647a984c20a323c3c76905b115ee2bd82d28eaf09543ab42e385c6013c165475787761e422bdc08905b11406060813883cb002c0f1878703c905c60b8816f0c85092e12581bd03c508a61fb857a842312f40b781710946127c1a8822902ae084428042eb85ce1d5a127c2eb049d08a618f82288197032c22647a7896212bc20686588f4b0c743c947a386ca0d9c30d8267884a1872132c26504ce13ba3d0c2610c111e7e3cd829f0f3b0cdc00f479b83aa007a114c22906a11de615e87788f33107c2e547978b9a1e5620c85ce8f2709841484791801607923a0c4b10e8212b23a1c401095d1c9617f84b1095a04043a1872507fa102c00a807300ee0b64144878f847a1c8a392c2ff096212b408087430e4a01dc00a821b05b200ac3b4472582020bfc1428289058208940d7801503161c923c6c26504ce13aa3c5c5c9077a172a3c4c255056a0d423c3c18503911e1612a84190895191605f80bd0c89093e12783508a7714ec27f4689883e1a2437046f18de21b7a3c1c7830bda0a942ed478385460aa42ea452d8a5a12e23c0c1c10e051dfe21285170b4a12e23bec17102de14023bdc0510c9d1de61e1847e8eef124c24885b08eeb) (ReplayFast.packedGroup 6 0x44c04380050316069a043c64b010e044c13e8223035e079c14c83c306ee1b6405480470279021e00d80870e460b6a325c11304461f42324c6af0d4e117600281a785b601d4043806082270e040894117884e04d2089c64910ba044c3ef8855047a045c35e845d034e002222ec7ab08ba192a42ac17502251f7e08981170d7a19863ef86608c931924089464b87b2052c16c41138702044c42e8183022e2174089864b003d214e16982d50f56215c42941138d7a045c08980d9031a1eac00481ed00720a12089c6af10aa036400f82d3048a1f44009811281b3046c06c811290ef1b7437e486f8cbe06d4169423d803e08f439b41e18bc218bc0f0860290a32144130886e8eb3128c17385f30eb217d2439c8730bf116e62da841f0b71045e1c0811690eb13442e948738bce0a94304486f87be180a381c63b0bce18fc30486350382098420b870283c307040f0486d8dba1b1a435c63b07be18fa2dec5c30b7e172c0e385ce86ab190423b8632822f045c35e85bd105906d60c58008822f06d442e8355096620b4256885700e61c1c13281ed0f560b4c2618183022e04f2341c6830f21213e0e0851086ab213c0da885d030621ac1aa886f057e21b4142486f803a21bc1a4487180860022437c4e90ced0d560da885d109e060c435810f02360074437835508b7139c24143578b9a10942e5435586aa0d5c22d486f86921ca4436c857105921ae00e872305a5218631c84250c65213e416808710c20cf442748339066173a430c1b5105a021c42b82d3042e062c430446b8a3a148425e846b0b8e123c2f0862f0c86180a434c2af0bf9219e16c86c380be00220dac1b50c931abc35e82d90b7b017c0c680088b3318ec31f85990c1218d42f385630ce6071a0dac1b50d5e21540c186af0c92007a0dac6af05b21b0c00c81b507861b643d984b2892f125c249848f0b6d125e2de84970c751b0e35782d90d86219a42bc02b10ad219e35782d905a6219c00c81b503da045c41d8329027a1aec023406f80de0252433c019036a07b4432c4c309051f3e3b985bb092e18e2361c019079206d2250c6c309411e1e00c801d10760a5c1a4476d8c5a17e42f386410c6a1db43e786228b331d9c32041b5836206d40028598843b07ac10e81b482d70044009816a8313079c0c481b08d7b1e1c35e885d10bd1e1e35e885d003e0dac3c3485d811e2172431c4770b95212e361884b0c551f5e23887d68f0f0dd400c8787000e000c416806110ae0044430c853035d1e1e1b587870d7a1abc169808f10bf05d400f44d189a2173a425c63907ba18f2244c48910951e1e0038003070206cc35780110f0e0b4a42ec08705a9216e3b084930b75210e25e84bb1086107c422484b9096190242cc03d026120c6418862b08ea17da42ac08f010e0b5a427c17f003d1af642786bd10aa07b400d8003012e0a1442bc07100c121561b5801b109e001c00181af0022018404b485383da0a1235ec36b0d7921462fa82610c0920d641a85ee8d7b213c00d86af0006001c0d980110d79213e0528097029204ba426c6270bfe18942ee81c10d8d20e641c87490c11212e243848f0c71212631384250c49211e3208607063a188241bc8370bfd211630d831d0c01210e31f8605063a187a41ec83d0c1120fe302863f0c6218dc41f8841884a1c0a41fc6310382178a41ec5e70c7e18ec15686348e9311dc3a4483b89d2120a39ac7350c11122624384890c751cd631187350bf120e623d8748906f0c7430c483585ce1862419c4d70b8d20c623884730bdd0aae41882a7055617b2418c5fd056217a2129c42704a520be1fd856e8813059c20484ae89db11d4276482d812e1c8c16c482b8da609cc13185fa8ef704a42824437886e1332027c04f0ef510ce35781f0856f007c0628432849b0adc126466782fe1cba22ec245011e199a22bc043053d03ee22e845701f604823cdc0c50f360a7a414c36f00111aae39985b1807a003c05c4455818a05fc09c436388aa1144081408386c6020c1ae4407892e12542d8430b8d56101c25784ad0616061237fc4250dfe1afa413c4b1095a101e2038184887f10fc263482582a2021c031482382c61cf20adc0f102b51e960a8814d010e1e92410c30105fa005240fc269062e083209bc185026e12ba40ec4c70ff204fa40bc0fd100701ec0b5413781fe04da3f6c2e70e091ee61e181f08e8f11cc26987ec8e03104422546eb80ea099235dc003027a00a42c74643855208322c8c5910c82122c30b4591890e124430a411387b20dd408980e48a330c0c18281850e8511fe3dc84ac80f301e4098444d8e020a4a219c043027d0d3e002804685c710fc2664265810a200a129c05702a109360e7829882b310cc262410584c20a94387405b80b61d1c00440eb857a063a06ac3c909ce11fa04dc2bb053101b60d0881680a312243758704806b135c17387050b3a15dc2c886690b2a141c37d859b0ace167c1f184890f9a1aec1be844b089a066c04d80eb049a041412986430a32146c13284ef01aa07e4028803505c605641a7806c9037031409c449d83420a94130820d0a96159429c837b093a09ca40cc1a10382205e1d585108ac309841528560902b0864104481385460c5c1a8420f84c2083c24f481185b60b4c03a8060901f003c1894803805a01821d4c4c91006))) (q (q (ReplayFast.packedGroup 6 0x86416d40b382ba02ca291c2cf0e450bee17d8638889f203c227451982fe131a227c4c5089e10d439744eb8c9620d417d85c10fda171a259c62b0ce217da237c00f0ea10f5632b84b084a703743ec41ff80ae0f5412941dd83fa07fc0ee43638a3211fa179c07f0c3d0036006855505e507162fa807f0bed036e3c6877b09d502ce06d80b306c504a613085670a9a15c4237837b038a1eb435f81290336191206bc0d7029910a6247874e87ef175c18e85da80d7178421284b900d621b20dcc5650b2e06e4109c21307ee055c2c6425384a60052064c4250e6615bc2d286bf01921bf2070c05f0e5a19fc0a9833b01c2007a1acc1850965084e176877c817f02fc2148396834703cc3f940ef83460fd41bd406b891e12e42d283fb0b2e169c2b380510fae1d942918669042603bc035822d0a760d623f5c5650b2e1faa399c3fb0b2e1c14399866890e7010c0e58008807300e4144439d873a085a3e6c2f105de13fa0f4c29f03d20a6a3a8c03b0ea10e0e1b4836b07061f3409943898712021a432c82105a9217e2ea82e70bb5203e19e81588f97058c32c450b82ee217a235c51d08d6211437e850a823b054c08e805d003d1da63f880b70cb11a8635084ba8ea3208414446af80be1abc32f473385ba07cc169472d80be197c07a814f05b620840c5807b04320c4a0c5c2f703151c8e07a88208e07080c00f46bd8026203a357c2db0432109c353c399029d19f605b87c48ceb0da41b580088ca3216c2e945bd8ba211cc2e045798b3614c62b883d68a4317b412a85d4889b11ec22644a18bba194430c444d845607042264087831a021a24ec245088d0f5e2de85cc871b159c2b8837b10990d5e41c80c085a3079c2e9427f8b9217042e185cb093a16fa111c2a70566175a10ec51d0a42085c2f386090c6a1e84439820c842f0d5c25c41ed81e604ba0f0c261041906be2b8822a835321cc33a40e589ba1cb2071c2d107ad030632484b88147038c0a9408781ca021c05180c104460a0441080df884e1d4408b40c18146039406f80c103da09fc0d7813300261c0a060c0a3050a00e43d780a3050a00e407280df010e06a43d587cb03c20cdc06041e181ca028c06f8087050a06a43d580390af204ea0dac5e10c5e14c40f041a98076037c0d48427002a053406d80dd06ed06ce27383ca836317240c4c3e30b99037e1c681ad0f89028e07280a304461a9c213838d025d028e0728087036a1cdc3f88195074e085c0d981b1043a0624418801307920f0c06f800906ea028c0aa884b10621e0c2e4837b09f2167425085d081470534051812e8943148c25482fb8b8e0b9c2f940df8e6e1fc4121887f0886002441c83750912110417d801f01be05340aa85d3024a060c32485cb023a02ec1cb85d10ade165c250444380ba0cbc16b421781ca021c0da8737071a1cca060c13b10f603020dac2170d5e109c1c6814d029e045c02f844301b606d2072c0e507021af4256847d0966061410b867d10a61c1a33ec0e507021af42598167010e06c41e1886481cb0e0439180e507861eac0d782230cfa09fc1b8858e8ca31e14313457990f6011a211c4710b910e762e3831d0b850396211872307020e7432883c90af21eac0088013044619f415c82d305b215ec3b4834900061b6400e842b01c91d8e00e87628ca30e0432883ca81cb03941ec467d90a60a12328c1ed073a20ec211c723057e108c01c83810cfa194432e486582721f9c3fa4723870206cc009816b025e1c0e05280b88ceb1c0c2fc465d90a620b4391801b10ad0e7604388650cba0ef41e187ab035e06c41118853050a0e7433a486589b21c9425683810d4d19d623e84c68cbb021c43283810cea19723e6c8750f8d19d626e844f098e0cfc19e86748cbb0f2c12187830ba206541d385ad0cba0b742e7848d0f9a1722434c133014a163a32ec1ed0cba0a141ba87de90cb0e0435381b30d5e05ac42981308f0720cc2e8474d8f06175c43485e884af095c2f842cd90f2181a12bc8650c65090e26f825683b30b343a6824303b1220e24f88818b9a0f7c2e7487f86520b4a3ccc4930f3212e243ec02d001121ee046808505ad1e863d085f88f331e642e746438be217a42f686430ba921e62fe82e70bd121d6014800890cb0b9c30d485b8b9621562e485d10fa301fc2e7465d8cba20b43e882848d8b174c2e185c710b61b12429c2d30fa20b623efc0390011030609c80090182007a3e8c08910ad1f2e3d581af04460b4a35ec2ff0d4d19f617a86a68cbb0b4c429801b0e45192e2e487050b99021e0c680868c93192420f84190c5d192631884250c6d0bee1958246810f0e0404341138f3a077a043c1130446021c0d9828105f515e61e283c9035d0e660ba83988a17180c18e861c85f7109c09842cd86720a62043c381010d07ae2e985c709aa173a0c5c2fb0029060e43a85d081b317cc2fc86fd0be1021e043811303160b3406c808f0306069e047865c8317044c0d381ed0c920bd417f818b08b900be01780088317044c04381a703d6088c33e818102fe142c2bc801e810f044c32582f50316021c04786bd06921e1e00e81828d7b021c04781130316192c17f827d05ea088c33e8337053a007c3c3811304460f243e5445d879220ea0f3c5d109a6171a0d3c2230f5611740d7418b8226192c13e8865010f) (ReplayFast.packedGroup 6 0x7fe0ff801487df077423543ed9072210a119c46504650d5e25a835687cf1dcc44141bd88f206f21f2c36507050f4e23b86fe875313543c24137802604da075c47901d5072e23a81ca873b046c39740ef88e203ba06fc01301bd0a06140865c871b09c4428435d88e616121adc4d30ff90bee16f881285db135c2bf40c5818a1e7a154c4770851078615281e0847b08f432f429b8552207a142c32905d90a0e17f828283bb12d43a4410182021ef2075c31d085100b6016803d86ce0142016c03d06b6077416a82d301d600b433a40eb853603ac14f41dd86b600f4142812909c60bec020848505aa0b4c1258215026604c41c3818503ba1f0a1adc03d05aa0b4c125819306ee0294099403d82520a142558659007a02dc097403d82520a14255830502621b6401e4355857a0a6c43982988607171c2e685bf020f0f7408342fb83f20a12179c3b30762178a142c28500821204242824f06b60b52037c36100de0b5a142c24f050a0b52176c2bb0536026c26f83a8859b139c240428585b61af410c880304f301e4189426d8fde16fa12cc6210c32186c1798622838b07142f7424f849604c4099816b0df9092e0158071007908ce23682318cc604c2094c48100830104094872505fe11f414282d5050601c404384010cb906fe0df86308253010409484d903f20d8c38f84c9100a08fc16987f504570c0c32c818501fe12ba094c3830251084e02187c680d31e9c0348184825304a42e541e981fe04ba094c051008207e41e5822903d207ac094821283d301040fc83cb0fea07a410780a50326063a114c4e30eb504a61d385ad055620e424b85d30b92170c2e085cd073a11d41ee81290b4d084e02085cf03f313842048659104d010602085ca83df05b43f141cb88f620620dfc6050bea18a42b085e2835f06bc316400d8c7a18ac2f28607001a18f420f8640836b18a420f862c82e302dc0994041870605c402081bf036a014420786d9010e11bc03083770152032e09e80cb0271018603081930cce083c09d41bf80a2103c04381bb07960b0441d41bb85ea0afc1414171870605c20dcc13d027602ec0b688770ca505c60b881b580820f2c15e81e90532083c0e781cb031e0dd432b8718831f21d42c7417182e21742006c26108f60684152822b109e15bc1f783ed001905c60c7804100a2103c04381b502e217220dac24309be131422288050cda08e41e582c303dd06be41885f90bce06842cc417180a2063c02083cb05860e9c24184cf02e2174a0cfc701093d063e0c785d0833302843fa418f8b920104028884b0f9e20c41d3878309d6166c2b3837d015a04cc097803102aa06642e085c7031e170a0ccc6050bea154c30f418f85ce0a8c2aa859b0ace151438d86cd015a00c4099417180fe032431b406d857201b206dc5630ce103660d08131025e00c40568692817f0b14241406d831e0a6a020c3c5008201461ba88690f8e0dcc43a40418b9617440208451010e139c23e84cf089e0f141d3805105060b742e9847700da192c2ca851d0b9a1094362406d83be06dc325859b0ae21b1c2e64041889e0f143e783c9074e0b1c12c806d008216d4312861b0c6a18bc2ef86330cee20e4422847107c6134c33b860105521fac00585330a9615642d281990496093c346816d02e2084c09d851b0b3a00fc0fc857705220f4c13680d309dd01060368259089e1f3c1e483a7008219041aa85e50c42218433b88470c0e0aa4115844d0ae600fc2d484bf02da04ea020c44f0ba60e9c1e483c5089e096403680d90f9e0b1c23b867701b606bc2db86030c3a0c74269869b09a6180c18e82a9038211dc23881b50462067c2b185950452084c176868d09fe169c2a68571052602fc0208508835f0b1c1d383c90f9e09641e2844f00da036433b80db08ee109416886c50b4e06bc2e140db88ee176c1fb84d300d5036631686270c3211dc2698483057220dc42686dd085101b612c844f078a0f241d3883100da189430d86350c5e17c42ef863309a60f8c0d087ed013b13dc1bd406d84b21744028c3c5089e0f24168876d0b8220c43e78449074e01442e485bf08ee17340d083e3084a1d9403685630ad613e40db81bf037619cc2ba82330b3a0a6435f866907a21d1c150809d01b616ca028c8310f9e20e406c81b90bc2179c2ed85dd10be1ccc1fb84d300a106e63a681b90c5a17fc39188370fa506e641c8831034206e413c86030c3a0bec18e855084f320c41f18425071a213c2cd82cd0e2e17f20dcc7350a861d9a06cc8390bda17a42d785d50bde17e42f9831d0a7a134c34d85a50372036212cc25905ea0afc1ae828308a6021a12cc5cb078a113c1e483a7058e1d04418834b1072170412c86070c8218e42f2862b04c20a940e08861034214441ca83e507ce15bc006c539001a1b4a12cc5bf0b9217042e685c303421d942b1867303821b1c2e9420b8576120a06dc79101b6082c29f8258801b003413c474185761a140c7c299031e083a06cc28b107208ac2b785730aca16a425d80d903421d9a399c5e1084a179a391c8490c5917ce2f984250bf1113e26e844e8dd70bfc3a0406988160c0c256400d80d20032107c2d30dd60b6a101c2e7041d018600d80050406018416d46fd81fa01cc00a465782d60822222c01b00321112322c5c90aab127c1f585ce8a77)) (q (ReplayFast.packedGroup 6 0x34196802d004a01bc26f84c5082a090c14280950cc9049642584a90e16172204ac4391096062a037c00d00460cb4016824302fa05ec26f84c5003e08fc11c809500dd020e16d805f0ce901a639985de801b008c006832902490036011806900460034161808309ce144a041c023001a020c328802304fe00320b2c7d10b95020e16184e305f212c40b2865504b6020a0e1c6a50bba0ecc31241af890e12f434f858c83371d2c0a9400d801a05020ccc151034604ba0a0c0510fea02940a0418b8b82172c2e185bf0396172204ac2f70cfa062a006c00d078a0b34011400d804601a4011800d06560254167818b0a1603d204ac00d062a20e40cd8199035e060c2448094835f008c27181610961066e011800d06560dcc28580e306ea219a0ccc7a1107902560c480c080d7121c350400d835e008c012819b012a12240c18839001a05b40cc400d835e066c36c8023004a1224163834b106201ac00681830386002405481388387212c418819305a60b742bc849e835f008c012837306ea002402f872d05b60814285419b833605b4011802506ce12240c1883906d60da4004805f05b607cc0c481af0c6a18242f3863f0c761904435876b105e071a0d7c6490975066e01180250e5a19d20ccc6490976062629885a6812b18d40d782eb0c590036319862b05d60034319402589c60be436581c502ca1954110821b06c2110c04a40238046009419c8125824a00b20a6c4d902f213220a0c58f0db21aaa096c3cb0901009601281f905a2008c096802d06760cdc18a803d092e05043fa80ad00ae0a5c24283a7079205342e5876d08ee085a0a6c5a70b4a159c2cb84eb096616fa0a0c3c506d6121414b87c6825b008c092c2130fea0294004836910d2068c125812c823b13840e287bb060a1a0204cc2b505621752012c023004a0af43fa809901f3084c43480a50b6100960118025005a0cec19b80df052e015e02b813c81bf037c04cc3830909015e343813a804b008c012805701320af407c410785e618c41dd85de81f3171c2e085cb0b9e1744075c5bf05da1732064c2db102a0b5204cc83b00af07ac012805700461b6406482bd01321924070c0e10b91026604c85f881c3170418185ce8193015c012844103d6008c07083150192174c0ba848502720e9c05d85cb07a61732070c2990322002405480ab01be073c285811d029a03e409240df87961212064c33b0f39027e2e783030b91026631a862d0c4618fc2f381070c750096011837506e606ac00480e100be19fc28540238b8617040cc822b065e06640fc81ff09120b4441c826101be20c411581410046186c31a863304ae0a8c04f402390720b4407580230c46187431083ad01921fac18a85a50551008e41c82d101d612241518189004a0b9c101849f0b3615141ae86cd033600c4011858f01320002075c619054608ca04fc1f10a9616942c081ef0d190096244883904c21904423863910c21dfc07585a70b4a15341fd8581051a0f4401281c3013e00020c4c839046606242e842338912098430c862d0c561c8c17382330a79066611582590fee0664115825902f204ec3fb80df0b1e031c014856c84b307fc06f883903d6097412c806b0912174c4258649063a12e42d285970e8e174212ec25d0456058438c425d81be08ac3e3858f0fb61d2c0d1812d825a0542129c2610a9107fe06f805081fb068c05c80fd0fb106ae0b081ab04a600220d5c6590fe20ffc0ff406b80d617c206fc22b03560d9c0bc87f702760da41b5867510ea017c06f835f02a5087610e85be83570d9c0d58428846716940f8c473046506ae1e2822b06d612141b482c5035602dc1c387c70e9619d435386af084e1dc412e81f083571f1420181ab072110a6115805709d2120c36d848080af0d9c0b0836b025e1da4293805702110ec607a80e6875f0cfc0be84c8865f039426e880f0cca0ba600f833f0991024e174809306a5087620b8255038e0ebc37741c5895a1f2c25741a98762156a035c1c50bf101a62d6806b00d206a42e5406989c601a20d4c1a9005a0cb441c8315043a060c3cc85a70a9a15c413f832f0b7e07842e1432f8bd217d421a85d4835300b41968315043a18fc13f85e7075e0d9c0d4427f8586161a10ec4e70e2501ae2e5806b09c60be42588185043611fc016832f085101ae016832d00d6036e24684930c8101ae0358855005a0cb42e9406b90621704016832d10720c5416384e709020e9c1e480510fea02b42e985c90ba209fc10e80db00d508ae2e585ad0b8200b4115844d8ec61ce409c813b018e000c3af43b18a9a1602115c3b109b201a41b187f5045621a425886d90e610ec6016833f067a113418a84510c0e188400f863d08f60984151817f027204ec05d803f07620a442a785730ca600f431c4451889a170c3c1802d067e0cf418a847b0b8e0984239848d05ce0a8c00f817f027600fc148854b046714e42cb85170de608ca226c02d089a1d8c39c813b02721f6c227c0a1018d1136016833f067a007c204c17f081110d620f83af0c8d10a616c86d90f65102626e8435098d041e20b81068423134c108421d892e0872135c3f304d50fb625a83ec8427000c10943d3891e0f4a1aec2a306b90fde27284090e76209a10ec839043900d6239803484d7123413541b988ee06e2101c4730405) (ReplayFast.packedGroup 6 0x6ea10ec7d50c8d056e0078310818b0c642e240938d72174435c809306da0efc0628481099e08641b288310dd20af42e0864b0b36159c2e485bf0b9a06841f183b906f5024e04181d10126171c2e1831d0ba5024e10c85c10106174c1df8365018a1ae424084cf0ba2024c2a2859b06da192a049c0930b860efc1b280c50dd21ae424084cf04321744243883105420af4108827502b600c42d285970946055409842118b9206842df415b8902133c139827508ce00c425e816d0272168c3568120812707442e383bf06ca031404186b90dd20a8424084cf0432174441885c90ba617042438479043a0d4c04987930b36169c38b84a304220fd40ad421d8aae14742ac8597090e128c346815502da04bc09c813b04370284101421986ca0852062c365018a08562c987b0841f0b842e840c583a21ae40c2805f01060efc2428365041e07f414b833b018a04f2107c1d105ba1ae40c2805f049e0b52101c58f005204820fec7630e7204e409d80c3031e00143af41e18a6a1e420ebc7a1005a03fe0eb80ff0bd107660d084ec83af03fc34b41cd8ba20b942e0418b85ba1efa0c2c25f0c2a188416f85f682f7026415985da81b311d406c415d811a048a0a4c5a70979048e1a2802d0691032607f80c904ed03fe13182610bf5032612f82df0c29004601d8011030a04c2036c4e3095e12b402dc3070309011609887c5007603fc00a402d805a0cb426f804502460032016c02d099e01140eb833f0e5500b6022800d06da0114006836500da05ec3958149098200b40ae84dd00da011402f800d02f6203411a801b0316040c02d80c8831707343dc402d89ba0114016814980da05ec0c084cc80db011402f800d029207640c5806d003d076602281d7801a05240bd868b003d062e0ae8045001a05240bd84dd03ae007c40682350315075e022814902ba05ec26e823500be076426081d703c21af4401801f048e07f413c41e1808a017c16a885710d1075e022805f001a05ec1b781d70476083c022800d074604f20ecc045001a05240bd84cd087a007a0aec17b09b213240c08045001a05ec26c868b02b9074e02e80c880db006c03641cb87e61f3413541c78b9a069e2df87c10b9105f610a843282f70cfc19e815d8292007a0a5c69106b905260228455001904a629085f4822f186c2f685db03c217f206bc17b01ad03ce2fe86f90c3101b619c801d03aa115c036406185fe0a22022c0610b160112030c04500c20ce433781df03aa074c079836d0207083c10480c900220992079c0450672077c0e981d506e2071c1b680448197045c0ae80f302a1020e26e86e480c301141b6804506ca011404180610f560a04065827d105a0b4c3a581030902130c09d40cb8dd21214383817c80c3011404180cb00c20cf419f81030902130c40d801e82070cfc19e847d003e05fc21f4061808a0dc4237859300c20022065c045090a0a1c08180cb067a0cfc3af805680db01b44084123839613241ce84c482070114242865b050e032c03087ae819700a41d0813c810705e41b8813b08aa1d2c0fc406d8e061eba022c083067219bc022806d049a0d543338501003d01b6041833903be0ae4036817903220762041c0830b1201440654083810613642e8812306ce040a091c0510205032e36c80cb0152031c08c852f0f8e1d7c26641038106137426f84cf0205046e2b3871a8207173c2e683df039d02962e684170b95020e0418807014a0ebc0bc857d003d02960418807014a13242be8202814b201c0d381288107046c00d801d067a203c26484c50cda08e411f811305a60b6c41082f50432020c0a4814b0dd6103c0918103014a0ddc10d82c10eb9086e3c1884b039f073c2e7421982360cf4094411b82361cbc1744203867e007a095c12b010d046e08d8518839f073c2e6411b8032046c3fc8138839f172c2e3821d0b85072e19e868a825b04b4160848282fb103c04341218d56163a02fc00d00de017c19f817d086e0dc402e811d82fa07fa02fc06f001a04740e781210396017a0e7c0c30fed072e19e8455003d07160bd843e80bf003403781c50006017c32f801f05b610f410281fd0e3e073a0e2c17b05c50486414800c823b01bc00684df065a090c07ec68b0cc901be006806f06e20db407e805d011e07fa07ec1c501fa047400683bf06da0dc41b7806f02420cdc3d8801f02ea0ada090c3490ec6002411b824500be08f40fc86bd02420e640808458838b03f40e8800c81fb003407e83a106ca1aec3d840fd80de072c07e824106920a5424240fd839600341b2836d06e20dbc03781c5003a002411e80fd090213a4255812e839700341b6837106de01bc194832b0396075c0e2c2030d0e07141d242038406007c1d2800902221a62101c49d022a1a6400441ff803207e61d88152838f071c004406f80de00341b2837106de002432f871103e30e8435d409b83aa026a0f7c4790b8507461df82cc83970b0c24241c780be071c32f406f801a01bc00e836f06e20db4004805f0cbe0b6c10c81cb039f1af418980e700f61f620e5c00d06e20dbc004805f05b6197c10c86590caa07b43ec406f801a0db404a806f00be071e29d86c8838b046c223418b83a21ee204ac7b1001901be006865f0f6100b620a80e0804b0d94006c00d0046137c3ad8023001a0cb4016832f0046)))) (q (q (ReplayFast.packedGroup 6 0x15bc1068315099610540838646824f0b9429c8597033a049c0b0815707d2129a10dc21b0b96137c33d421b87260afc13283c5027204ec10d87f484cb137c24040e589be03941324293887e0992146c4df0fb9071615d85c281fb137c07e81c504590a162b3837a800b189439185dd0c5a001430c418b88e215942cb837b093e06540c54087810e06ea0e7c341039d08761b8808586de21c2002c21d0bfd000e00280850005001643e808500090a0e1e186a8850304e409e808b069d030e061827f827204f40458046808b011411e427988f60aa42d3854d0ae20a4c351839a84eb0da43ef426b862e1bd414d426789c61a72048c3210121099611684c8846b0f7c20c831900f21b0422f8234824b126c092400b84e2002a064c0810191097626a8688818312d406041cb88e6072a0ffc0810eb1018e04086d4801300240ff405988f21ed2004c0590011001600280628007000c03140478006011a021c04306860d0434382648087010c12e82658b4619d212ec1810d0d010e12e80430ce907360e685c484bb006c05a879b0f8d092e25c87990b7105ee04c817b0bd9052e2e885c302961d4a120c6c10b7d01164038181008908f626f84c9098e10ec1164221870a170a06dc0db0ec216ea0fec13d01521f1a0f8c4b1061a1d0a0d9c00d0b12121401c802d090606cc1e284e88367003411081b282fb0b0411541218c36099c311410190c211c4391406185521b1c18a81b703bd00e601c823d001a01bc030409582ce11f4080406f86e207c409040618072018411e82f901f20034016806f012a1ec4434848503fa1aec12582c5074605f416d409581f200e41208061047a0be401681eb0129090601c800d013f0f0c37140618072018411e8240812b173c04a85c10b9a106404f40958bf218ec04a863e8483000c016806f040600b409d813d10ba1a5211ec0390049025631185e7046618b2030c095007300e439284e3099e0bfc07c802d0b9e17342e985c70f2e018414087070e520b042e185bf0fc209542d385a90ae21bec1eb83650b920f7411e406180721c9407c802d0ba61e5c27185c70b9a173c17f821305061efc03082c10b86214c3f081f30b4e16942b883fb07ae0f3c1b285c88427084c01685cd091e174a109c213001e090207ec0fd099109063b782410c71096e1a081588483125430a4079891601e20e3c36506da071a0f7c1ef0ba503e607c85c109c20c2a07cc2710d6e0efc120825b01f21fd212dc2710d6e0f24270848307ee0b1212cc5c104c61712126c4c7011e1312109c4070b6e126430840818426093202dc22d0101004623f805b0021093e405880704871c9c00f42138b7a0d9412182130ce9031606285c6848702d4036824f096a090c22481eb0556118c22f846106ca0d9c00686490f8e1dd425c803f04af169c2a682910b8509461288480849f093c128c4d90ba508fe2a7857307ad01b6271806d047e05a4293424f87ca1202121c5cf048609362e084750b91090e2de824189c21c4a11fc4af0962103439d422d866608b211ec3b5089508e6240806d04521fd41c583ca846b168436842318b2e12920d1c4b9034616aa116c335003d07860f0855a845711742424227885610b400f4225858613a20f4c17509b5072600d8786826f1bc414d410183d20722040c06d064a13241ce843904721d14040825102020c1c09b407f8bc617942ee807f0bbd07ee309822b0c1907b62f186d70c51073e1a1801e8357160c1a841a38abe1e2208bc3010019030624480c0819315342a280ff0e9a045c0648642833f17e42f685eb02520d6a0ccc7c70032022c063813880530dac09983650f8e00a433a416188e6098c15984f304e61f9401b80330a3d05463bb84b8826f07a4209405580aa0b62085c493093204262e9802d0b8903de25c810b097901e612a84d705c2067a022c01f06662022015c3231081004625883090e85003e0cc80390022000c08484e3008a00ac1b3800e80570584008802b0261003e0b081510d4e003c00980f7061e1fc2022c01102c21c2201cc011000a000c08484d900de04dc32f8737007206ac3c74011821200440b0813100f21fc420683fd02c2011412580b50d4d011603c87f102c206642058044833300440844079821213640b081370f4a01e40f6873c80f301e442c410982c212c40848199005a04de17f806e8213058425784b1044e000c03c8743002a042401581368333058425784b1044e1e9407b80790029004626c85d309c6171c0b081990022058409781310b26068c01d88250f9100460b084e30b8e13642e984e103320bfc3f883db099e08940fd80110582164c20087b1039d07ee17f87f102c207ec141422585fe1fc40b087bf03f7089402241998b92017c2e085c505be11d4158831904c6124411885410a0e0b2c026819883c7135c23883eb0ea507260b384ae833b125428b419788f20e14191852c80170b7c1318779013211241db8393051608d42ee862d04aa124426a831900161e242ad85590aba155c2a285350a1e1bec28e879103c60b240ce8197045a0724295851b03f60ea436883e108be13c401b8276846b08d43bc85be847704e409d82378186080a11ac2b105be11d413183bb0342095413985470a6e1e42119c1a107720ac412a86830f8108ae2f5860b0c2a16443f742218712) (q (ReplayFast.packedGroup 6 0x20423085d700d2065c390415b8902133c04082bf0542060c0ad408d811a205c09c8153022207e20adc081057e118c22f84610ba61dd40cf815a8307120426784dd0ba61dd42e181c104f217320bbc08101e2121209ac369029d031601785d1018a108a096c7df03320d3a062c5890101023633384c10986091a017c08d007600bc028408d8076023401784d901f204b4040408d81f205dc09a800f007200ec04781eb0ba6018c22f8461011a15cc2d480c50971023622f85cb01020ae40318395072e06dc05d8299053a02341a381c9027105de1338080826b174c01c80f900c600bc01d808f08be11843ba81eb06ae169c2b885cb072e173c2e680bb0ba606e409c8281011604d20adc5e3056a20fa0a7c8710f8d004e009815a816f118c3c040ab830601143c1403b86ca00ea051c25503561b0201dc215010100be04080b7007600ba047c08f074e020424282c10386024c1db408f81021bb416080778b7e0ecc1b285ca80bb16fc1dd85ce8077020405b852700760202017c08106b206b404080b700e20a22004c6c300ed001e00c805d0012001c01781f9011e064c16d402f86e6002200dc1b1093d002602e800910ca05dc07a40098012023c0468523005e15ea004c05d0036074c047815301560022017c05d029e03d410080a3005e00520cfc41f034506762e381090b8506160e082a504a5060609e81390302011a0bfc48109060af41e5410f878210c4087867a80db1364036414b88f6172a03bc86f0f1e0b6202ac055104607c202ac3d5095900be03d807700aa081c01740ff82960f0c07f414b80da194206dc59100be036a0a4c16d047501b603683c701ff1204112848480db01b41b3803880db174c00785ad09260f1c1b2836b00da046424287c705420af401f80ff0eea20e412b824a8237078c08d859a826b011c0c7411985a203e40f540a589ea20042794063826a018c0a485c280c7025444085c70f2e173c052814902320254109858b0ba6075c04084d7093600b42e2812700c604242e0859b0b3e0aac0a585450a9a157c0ca86cd05f60d4c124804902531ee40db828e812b025409487fb0ba105a62eb86070bd21c3c2ff41198b7e171c04a81290ff6173c1dd85cd08361074094802d014a0d9408c4149814a0d9404a86790102084c2408485099e0aec094802d09b20614425816909f216740a44169812a029433c8485057a173c0e385c082cf1e0c2a2859b0293127c2e840958f2e0252071c2df03d902e62e485cf0b9a171c11985c0812b174c0718415012a02e438f84d90a32073c0228483058a0f94082c215079502e61e183c70c4a189c20b8628812b038c20a871f09b214640e7824d06f204141e18483058202543fa80b90fce011c09e410586f21c7c26c8519039e0f2c10a84d9008a02fa071c0e3005a174c3ca8166813b0684238810505de0bc404e847908e2072c1f98509050a1df4193814882cf038c01687970c7505860d082b304e5038e0718135808a04a63cb85d281c7173407185ce824f083c2e240e3814a0ef407183a7083610742e381198f06174408c82e10b8904661c985c90b8a16fc0f182550b36167c29a855f069a1e240f2831b0a19029605285ce81e301c41c0828681c7173c2e684170786172a04bc37306ea198436181e905b2025c00f885d01c5019e03782b90102019c30980f10dee049c30840f1857a019c2ec86170c2604642ce86fb024e18441ef83a880cf0a8415c82bd00de04642df80670c7e17d418c80f10a8a13cc018813102aa13d42cf855f00960d4a078c55b0269019e15082b9057a0aec03781190b7e04a424d85910516174c12a808106320d6c2ad85590aae151429a85970a1e1474251849f03c603c41f8806708ce09bc13184b90776069420f84210a4a14a40f2406782aa0b2c1648067030e140c3ff84f282b3200425141298102056409485f5033e0eec0f0415984c609cc2a385390a6e156409a87570c7d04d618c87890b9d049e15d82bd09360ae42ec836703f5046615d85c680df126c15d82b904be008c08c806f0046024c274848082330ae415d825f06ca008a08ac48f08320f3a084c317063a042207ec49b0306011441940e581ca02de39e8167016d03960728527007700ec0b48289071e04d2072c071051206b41ac40b78e7a02dc09a807186d609d202dc0710005011636f811501fa01140e880e509be05fc02d8480822b01140e882c301fa0edc1b682bb057e0204150802d0b7e17042e485cd039a06742e840fd851a011615d85c3057e137c02280f904710116072817f0302007c11684df008a03f415d82bf058605642d684b503ae00b42e085d10426020408a85cb08f616fc2e281270b9904562b783d681fb05e4072c2bb09be08f408c80fd098e03942648445045a0ccc08a819b1039046615f84df02321f7411d41198232172a0abc2e502c104660e2847b0726055c224823d096a0aec15f81d705860a8426f8139027600fc3ed80a1018e04642658315047e0a420abc5ad09be086c0ab82930c6106760d083e30e1a20aa0abc2c30bc600b430982bf0bea08f40e282bb09be0e4c0ab86290756067431e884b05ca06fa0cec64d099210543db4157847a18dc0e2847b0586178c0168613057e17d410984b50576075c04082a109be055c093806d0c79055e2f183930a96) (ReplayFast.packedGroup 6 0x9c4000804501b616fc2e7801d0e1d0126239849b02c201fa021c5390b2e029200ec2b30b7d006600084e70e26006400081d104e2007415d808d089e04f413f8202806f15a42df401d88b6000200cc00109ce082c00c801d04e2015c0238202806b0cc404d4033837a0272018c001008a09c424d80d501fd008613882ab06a2170c12486cf0f51005e1de80630036104426b83a7077a06c4120400184e2005c0008021004b11540e78025027604e40218236804b199c0ea821d053d00860008017005a17142e382e708e6008401284f502aa024c02d836d07cd009624d808301550086000849b0042024c05540218b8e0b9c13882ab033a167c2af83510492000400b80210b9e13741df871d018a0b12010c5c705ce167c2af8271055606742e1835104920d4c00b802d0b8a098c239859b0a8a09dc13981950a9a000412a8049025216fa000c5c705ce11cc010819d00020a840128031099e00cc01a8031002e1374267802d0b8a122c2e382e708e6191201ac031099e008400b802d0b8a09c405a803509ea055409887c7033203ea01ac0010062133c0108025054206742e382e708e600ce2cd859f0abe0d4c3c985c28063005c010827100020b142e382e708e612041d383c7079203f43fa802f015a014409240278b2e00b42e2848b094e01440d840258042009a000c021004a0004013c14b0b85009600b8021004a171c013802f82aa00b42e2802f025d009e00b80fd033a00b42e282630b8e0b9c23980310ab2009a018c15501fa00b42e2848b0b2e143c165804d0d1e0d9c1f340018002005c01685c50b8e0b9c010819d004a03f427a859f0abe009e2e786e10b0e16fa000c0250b9e005c01685c5091600840ce82630b8e0b9c01280fd09ea165428382cb08e6141401382c90b36159c24283a700620a8c30085ff021e0fac38a80ef016202bc0c3804f000100c613182e701fa13d42cd854508e609dc018802f0265009601980168043005c0128021006713742414021802e008401685c50b8e09c43fa802f815a173c2e4811b0b9500960108017005a171424585c7057a009426e85cf04da1722012c017004a102412d8242804b008400b824f03620af4150802d0b8a122c13185c705ce11cc24d806302ce03f40718277003600c42cd859d026612042b386fb015a0e9c360837d0bb9008607483670042018c00b802d0b8a171c2398107004a18c42ef862f07be01e2012c5c7004203ac2e74021811e005e2e98017004211dc04985ca8043005c13880210b8a024c00640218b8e174c269849b04e2036c173847304c60c6401080250a3a141c25e82cb02861412012c5c70ba6134c24d827101b60b9c23980248043171c2e9831904c6134c24d827101b60b9c2398021004b15042ca84a302aa04c4018827705420abc11585be8043147428384bd097203dc16482cb00fa08bc0b940178042005c2e385d309a6126c13880db05ce11cc07f874d004a169c2d285450b2e1c5c2518155026200c413b836d0719009600b8271093603fc010819d0b8e174c26980db05ce173c3a680c3058a1b9c101813b02da1a3425e846702d1008600b819d0b8e174c269849b04e2036c1738473001a07742e280ff0e9a009401085e30c621814135804b03090096138800d033a171c2e984d30936036c17384730b4e1694064859702b100860ee83ed097205b420f813b0bbe180401f81a90dc1005e2e385d309a609c400b800d093603fc03380de802f171c2e984d30936005c05b82710936027c0bd85c70ba6134c06d82e708e60db4031802500360edc0d8859d0b3e173c01786fb0abe12842f080910069005e138849b013e05ec2e385d309a6036c1738473063217141b680250036166c010854508ce005a010c1b100c6171c2e984d305ce11cc138814900d5005e138836d00c6017c2d68321063e0c6426982e708e609dc018813102aa07fc2ca851d09fa005c25d816d027604e43568084802f11a425b8145028e019401080530a2a09ec00b80d1019a17843f284fe805702f408f81568023174400785d1022e138c0088363007100462df85ad09c603e42e280110b9a00cc2e480e500ba09642e082b3008a174c241848105761e2c01585c28067138c00885cd01f2018c02285c50b9e16fc2e9849306f20ed41ee826704b217040d382b303b2158c01980370aea045433581f703ea034c067864e822f08a42e8409586da025206ec097000e0dcc08b8821044e0dd41fc80dd0d860f640f48205003d048e140818e8147028c266407380e6000a087c5fd0236181202dc13102f21a3c02d813a81f70d3c43a40f38bb603cc30d40c5878210bc08780fa811b074404687f4816f019c41d40a3803a0064091402b838200aa047c4dd0e2500be26b80a2802b00bc2e880150845023615f845a802b0dac00a403b833604ea00ac36900761f1c43a8015070e04ca00ac0810076031409a87c70e9621d401f836703b605dc15f82a1005e023c0f9828905ba0f94014813102e2120403d8821002a133c10f808d0ba61dd40c180b702b6064c31940b78f4617f405b861a832700ec0628081026a05dc1b387c7007e21d414482dd02e220841f28481099e07cc01781db0e9600a4098807b002a087c04685d303060554150808f08be11840ad862f0c02183c35981970a960f3411841838542))) (q (q (ReplayFast.packedGroup 6 0xb1c0058213002a003c00185d3063211dc12585a70ae20e5c1ca80bb036e04f409c81c901160d1c0ef80470035007600a85c50016172c2d3854d002f170c14d85be8017005c00580f906da018a005c3650015001e00a85c50632026400181510b56157c2e082df000e173a005c01701f2173c10a801f002e027c1b680390b8a007400580250ba5002e00f8015096a002a00ec0f9001e133c070400b8016170200bc01d0b8600ac1de8017042a009200bc021012600ac1de800f006e02ac2e88001000616b4246801509d2120c33b806f0bea0db400b403788461742015c093001e120433c802509d100861e186e3003f170c00ec219006a0a2c10c800f01f20074267836d003e0b142df84fb0171007e141801d86ca03e42e782190b82007c00e85c50786094400a83c301f2126c084828b001e0254010401f8516086400782ab003a171404080150212170416f80070ab61514108882a803b00b400e821901260a2c00780ff09d202fa00ec36d0071006e2c7812d0f8d006609e818102450036008800f001a046400980aa801b00442e7800f0b960044006802d0b8a004c09385d1006a006433c80f1079500362df85cb0022003c2e9800d0cf219dc1e580e509d1003623b80030b5a042c2e0800d0b8a0c6416f825c8027136424083e502fd004600880f90ba200cc1e28678802303e42e880010b82172c07c8011038619dc26e85d30026006c01e85cc8027070c2e8803d0025005600785c68027000c2d6848d0362062c2e44011899e19da007c0110002170415f845b0096003c15f81050909003e008849b008a174c2c4858b10b500262e1819d0b9a172c2e785bf04d20ab2003c35104aa16fa001c037000600b42e98007012e0db41b382ff01ba216a003c003007200dc01680070b120b0424283c9081e021c0be4007800600dc00486790cee04ac3df8821001e001c0c8839f029e02cc1e54007806e000c003811303be05d4291400f86d60d9409a4009806e000c009800f06d60d941b481fd036621d400a827d00110056001803706d60da4361828905fa032c4104013857e06ec0958484801f000c01c802d05a200dc10a8003006e001c0fe800f02da04e4054834f06ed003e00180390ba200b40e1800508e220e40ce81b10ba60fbc0d785630fd1000e0078179006e007400a800309b219340a6873d00aa0914015816301ae007a001c015003a003c0bc8045002600fc03d81390276000c0a98111018e0db40fc403f82f203b43478075000604fc08880c706da039a00ec01d00770db401e401d801e05e40228037002a007401d8871031a1efa01dc74b02a603d40fc873f0145007600781790275005600781790276003c0bc87f7014e00743aa400f802a003c2e840158076126c02185d303ce01342e28491006e013c01f80490632174c00a84770c4a014431740158b8a174c248849b03ce06c400a85a509721c8c02885cc802b165c287801480a31714170849b0ba6079c38285950a3a0aa42e540498362186430e861b075a012201fc1b10936174c0f385c50922067401f85a70b4a15c42cb850f002a04840be80f2802b0b843a98463002a0b2201fc19d107206c424d85d303ce171424884b9097a0484080816d05c21c5c09d859b007e15340be8069056a0882027c03b009a014201dc3670936010c2e981e7009a171401b803b0b12041c2e380310c6218bc11a85de8063126c2e981e70062126c2e981e70b8a171c18c84770312030201dc0430b8e00dc1e286790ba6171418c8037078a126c02181e7009a124441c848506d60a843e3803f025a1d2c098815f084e10140d68289043e013c25c84bd082a05b422c803b021a07e2027c5a70a9a1acc2e1404d86ca085401b4043808600dc025c2bf07ca1212021c0430b9101260c5801a8087174c02184e702ca00dc1bc821480871a7401bc00f006b1744019c0010b8100c605b85d08043170c16f82710556020423c80590b4e16ac2a2854d0abe1b4c0ca80208057022408e401d80e6054a00dc56f0b4a018200cc0010b82171c16082b90b7e067409b85c28003006c00080450ba60064267871309a1006e0008019008a174c018849b04e213442df85c9003a07440d083b9001a09640e6837f015a023200cc02b0b92000401a82bb0062006c02485c5009609c402f85ad06da00ac02180450ba600640d8849b01b611cc0194035800200c400d80490b8a012c138805f0b5a0db40158043008a174c00c81b10936036c23985c9006a00ce0198567006d00ce2d385bf0b9e07bc2e1816f04c200ca01ac36f06da00d2025c27100be0dbc1b682a1044600d601a86850652040a024c02b00961722021c019005600c41db401b8056006401883b7000201142e98019005600c424d807f056609c400685c505ca098c00d859b0a8a01242e4401b84e200342e280430ade0b941318001008a174c00c8031093601fc06d847309ea006c0aa837506e604c406c88750c4a04f423b81b50d6900ae1388365001a1714015859b09ea0554027402b84e200040188019009a0d9400685c506d20dac02285d30a8a15c4027815509ea167437d8107029e20e4015404f86d20dac1b281fd10ea04c2026c27106ca00342e28001008a174c00c83670f2e016415380430b4900ae30286010bae107c015404b85ca098c00c80310936) (ReplayFast.packedGroup 3 0x12042268040801b002c2e54009805a171400a8021001600ec007800d0011001e00585cb007600e42e2801309b2133c0038021001603e408380e5003d004e003803b00721714010800b01f2003c33b8008800f00ec07c806300720084005800f004a120c16280130b96174c08c8477000d009607c84cf09b2174c4318006804300841e384810b1200d407c806c8043002c2e5800b004a171401082710281009601d800b001e00b4011803902f90086005803b042600540078003058e17041608483090a133c1d383c9003e13642e8884b05c200bc252859b0ace1724238837d06f602b40ca812f02d61ac200fc03b00c6)) (q (ReplayFast.packedGroup 2 0xc03b81c28007002c01d8021000e174400080110ba6003c08c88390006084c0ce82170b4a169c2b885cd0b96109400e8023072e1fac05d8005027a04e4140807100521d2c0e4813102ba205c0b5820905ad000600385d10002003c2e0800909d219dc006800f000e0024274800b0006174401d80210062) (ReplayFast.packedGroup 1 0xb0042000400880070ba20054001802d0b8a0b84019808f003600640508423025e0554013854b002e172a001c00b0042)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1811421 : (runProg 6 (evenMask 217) (s1811421,get4 s1811421 0) p1811421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  intro h12 h20 h28 h96 h105 h122 h123 h125
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u76 := (R u12 Z527 12)
  have u84 := (R u20 Z951 20)
  have u92 := (R u28 Z1375 28)
  have u27 := (R u28 (R u20 (R u12 Z1383 12) 20) 28)
  have u26 := (R u28 (R u20 (R u12 Z1389 12) 20) 28)
  have u32 := (R u28 (R u20 (R u12 Z1392 12) 20) 28)
  have u60 := (R u28 (R u20 (R u12 Z1395 12) 20) 28)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u90 := (R (R (R Z4050 u26 26) u32 32) u96 96)
  have u91 := (R (R (R Z4064 u27 27) u32 32) u96 96)
  have u124 := (R (R (R Z4099 u32 32) u60 60) u96 96)
  have u68 := (R (R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76) u84 84)
  have u89 := (R u121 (R u91 (R u90 Z1246 90) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s1811421 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1886,Z2788,Z4126⟩,⟨(R u71 Z720 71),Z2161,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),(R u71 Z720 71)⟩,⟨(R u70 Z1103 70),Z2362,Z3373,(R u70 Z1103 70)⟩,⟨(R u91 Z1579 91),(R u113 Z2570 113),Z3828,(R u91 Z1579 91)⟩⟩,⟨⟨(R u1 Z373 1),(R u70 Z1947 70),Z2814,Z4145⟩,⟨(R u65 Z821 65),Z2223,Z3180,(R u65 Z821 65)⟩,⟨(R (R (R Z1210 u72 72) u84 84) u96 96),Z2392,Z3610,(R (R (R Z1210 u72 72) u84 84) u96 96)⟩,⟨Z1707,(R u113 Z2624 113),Z3880,Z1707⟩⟩,⟨⟨(R u12 Z481 12),(R u71 Z2002 71),Z2853,Z4167⟩,⟨(R u91 Z935 91),(R u124 Z2263 124),Z3246,(R u91 Z935 91)⟩,⟨Z1428,Z2425,Z3707,Z1428⟩,⟨Z1754,Z2679,(R (R Z4091 u32 32) u96 96),Z1754⟩⟩,⟨⟨(R Z627 u69 69),(R u57 Z2067 57),(R u57 Z2915 57),(R Z627 u69 69)⟩,⟨Z1045,Z2332,(R u124 Z3301 124),Z1045⟩,⟨(R u90 Z1514 90),Z2485,Z3763,(R u90 Z1514 90)⟩,⟨Z1823,Z2757,Z4108,Z1823⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1901 u69 69),Z2794,Z4131⟩,⟨(R u71 Z727 71),(R (R Z2168 u105 105) u122 122),(R u57 Z3110 57),(R u71 Z727 71)⟩,⟨(R u7 Z1127 7),Z2371,Z3382,(R u7 Z1127 7)⟩,⟨(R u65 Z1670 65),Z2579,Z3835,(R u65 Z1670 65)⟩⟩,⟨⟨(R u65 Z396 65),(R u7 Z1967 7),Z2824,Z4149⟩,⟨(R u113 (R u65 Z834 65) 113),Z2228,Z3184,(R u113 (R u65 Z834 65) 113)⟩,⟨(R u57 Z1235 57),Z2409,Z3642,(R u57 Z1235 57)⟩,⟨Z1730,Z2648,Z3884,Z1730⟩⟩,⟨⟨(R u12 Z528 12),Z2011,Z2859,(R u12 Z528 12)⟩,⟨(R u20 Z952 20),Z2297,(R (R Z3260 u123 123) u125 125),(R u20 Z952 20)⟩,⟨Z1457,Z2433,Z3716,Z1457⟩,⟨(R Z1772 u3 3),(R u124 Z2690 124),(R (R Z4095 u32 32) u96 96),(R Z1772 u3 3)⟩⟩,⟨⟨(R u6 Z651 6),(R u57 Z2076 57),(R u57 Z2922 57),(R u6 Z651 6)⟩,⟨(R u6 Z1060 6),Z2342,(R Z3314 u96 96),(R u6 Z1060 6)⟩,⟨(R u90 Z1526 90),(R u121 (R u113 Z2522 113) 121),Z3780,(R u90 Z1526 90)⟩,⟨Z1833,Z2762,Z4113,Z1833⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u6 Z1921 6),Z2801,Z4135⟩,⟨(R u12 Z746 12),Z2193,(R u57 Z3117 57),(R u12 Z746 12)⟩,⟨(R u71 Z1148 71),Z2379,Z3390,(R u71 Z1148 71)⟩,⟨(R u113 (R u65 Z1682 65) 113),(R Z2593 u122 122),Z3866,(R u113 (R u65 Z1682 65) 113)⟩⟩,⟨⟨Z421,(R u7 Z1976 7),Z2839,Z4154⟩,⟨(R u20 Z858 20),(R u12 Z2236 12),(R (R Z3207 u122 122) u125 125),(R u20 Z858 20)⟩,⟨(R (R (R u90 (R Z1318 u89 89) 90) u92 92) u122 122),Z2413,Z3652,(R (R (R u90 (R Z1318 u89 89) 90) u92 92) u122 122)⟩,⟨(R Z1743 u66 66),(R u20 Z2654 20),Z4081,(R Z1743 u66 66)⟩⟩,⟨⟨Z599,Z2023,Z2896,Z599⟩,⟨Z1019,Z2317,Z3266,Z1019⟩,⟨(R (R Z1479 u89 89) u125 125),Z2456,Z3733,(R (R Z1479 u89 89) u125 125)⟩,⟨Z1778,(R Z2722 u49 49),(R (R Z4100 u32 32) u96 96),Z1778⟩⟩,⟨⟨(R u70 Z664 70),Z2117,(R u57 Z2951 57),(R u70 Z664 70)⟩,⟨(R u6 Z1077 6),Z2348,Z3320,(R u6 Z1077 6)⟩,⟨Z1550,(R u121 (R u113 Z2529 113) 121),Z3787,Z1550⟩,⟨(R Z1848 u68 68),Z2767,Z4117,(R Z1848 u68 68)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u70 Z1940 70),Z2808,Z4140⟩,⟨Z792,(R (R Z2217 u105 105) u123 123),(R u57 Z3124 57),Z792⟩,⟨(R u71 Z1155 71),Z2385,Z3519,(R u71 Z1155 71)⟩,⟨Z1696,(R Z2618 u49 49),Z3875,Z1696⟩⟩,⟨⟨(R u90 Z457 90),(R u71 Z1994 71),Z2846,Z4160⟩,⟨(R (R Z894 u66 66) u84 84),(R u124 Z2252 124),Z3232,(R (R Z894 u66 66) u84 84)⟩,⟨(R (R (R u91 (R Z1370 u89 89) 91) u92 92) u123 123),Z2420,Z3658,(R (R (R u91 (R Z1370 u89 89) 91) u92 92) u123 123)⟩,⟨Z1748,(R u20 Z2663 20),Z4086,Z1748⟩⟩,⟨⟨Z618,(R Z2035 u8 8),Z2908,Z618⟩,⟨Z1034,(R (R Z2327 u105 105) u125 125),(R u124 Z3291 124),Z1034⟩,⟨Z1491,Z2468,Z3759,Z1491⟩,⟨(R Z1795 u67 67),(R Z2750 u125 125),Z4104,(R Z1795 u67 67)⟩⟩,⟨⟨(R u70 Z677 70),Z2141,(R u57 Z3011 57),(R u70 Z677 70)⟩,⟨(R u70 Z1097 70),Z2358,Z3335,(R u70 Z1097 70)⟩,⟨(R u91 Z1573 91),Z2541,Z3806,(R u91 Z1573 91)⟩,⟨(R Z1874 u5 5),Z2782,Z4122,(R Z1874 u5 5)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1889,Z2791,Z4127⟩,⟨(R u71 Z721 71),(R (R Z2164 u105 105) u122 122),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),(R u71 Z721 71)⟩,⟨Z1105,Z2363,Z3375,Z1105⟩,⟨(R Z1584 u96 96),(R u113 Z2571 113),Z3829,(R Z1584 u96 96)⟩⟩,⟨⟨(R u1 Z376 1),(R u70 Z1949 70),Z2815,Z4146⟩,⟨(R u65 Z824 65),Z2224,Z3181,(R u65 Z824 65)⟩,⟨(R (R (R Z1214 u72 72) u84 84) u96 96),Z2394,Z3613,(R (R (R Z1214 u72 72) u84 84) u96 96)⟩,⟨Z1710,(R u113 Z2636 113),Z3881,Z1710⟩⟩,⟨⟨(R u91 Z516 91),(R u71 Z2003 71),Z2854,(R u91 Z516 91)⟩,⟨(R u91 Z939 91),(R u124 Z2266 124),Z3247,(R u91 Z939 91)⟩,⟨Z1440,Z2427,Z3708,Z1440⟩,⟨Z1760,(R u124 Z2681 124),(R (R Z4092 u32 32) u96 96),Z1760⟩⟩,⟨⟨(R Z628 u69 69),(R u57 Z2070 57),(R u57 Z2917 57),(R Z628 u69 69)⟩,⟨Z1048,Z2333,(R u124 Z3302 124),Z1048⟩,⟨Z1516,Z2487,Z3775,Z1516⟩,⟨Z1824,Z2758,Z4109,Z1824⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R u6 Z1909 6),Z2796,Z4132⟩,⟨(R u71 Z729 71),Z2170,(R u57 Z3111 57),(R u71 Z729 71)⟩,⟨(R u7 Z1130 7),Z2372,Z3384,(R u7 Z1130 7)⟩,⟨(R u65 Z1673 65),Z2580,Z3837,(R u65 Z1673 65)⟩⟩,⟨⟨(R u65 Z399 65),(R u7 Z1968 7),Z2835,Z4151⟩,⟨(R u113 (R u65 Z837 65) 113),(R u12 Z2230 12),Z3200,(R u113 (R u65 Z837 65) 113)⟩,⟨(R (R Z1237 u26 26) u27 27),Z2410,Z3644,(R (R Z1237 u26 26) u27 27)⟩,⟨Z1731,Z2650,Z3885,Z1731⟩⟩,⟨⟨(R u28 (R u12 Z539 12) 28),Z2016,Z2880,(R u28 (R u12 Z539 12) 28)⟩,⟨(R u28 (R u20 Z962 20) 28),Z2299,(R Z3261 u125 125),(R u28 (R u20 Z962 20) 28)⟩,⟨Z1468,Z2435,Z3718,Z1468⟩,⟨Z1774,(R Z2696 u84 84),(R (R Z4096 u32 32) u96 96),Z1774⟩⟩,⟨⟨(R u6 Z653 6),(R u57 Z2078 57),(R u57 Z2924 57),(R u6 Z653 6)⟩,⟨(R u6 Z1063 6),Z2343,Z3317,(R u6 Z1063 6)⟩,⟨(R Z1531 u96 96),(R u121 (R u113 Z2523 113) 121),Z3782,(R Z1531 u96 96)⟩,⟨Z1837,Z2764,Z4114,Z1837⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u6 Z1923 6),Z2802,Z4136⟩,⟨(R u12 Z752 12),Z2195,(R u57 Z3118 57),(R u12 Z752 12)⟩,⟨(R u71 Z1150 71),Z2381,Z3441,(R u71 Z1150 71)⟩,⟨(R u113 (R u65 Z1685 65) 113),Z2594,Z3868,(R u113 (R u65 Z1685 65) 113)⟩⟩,⟨⟨(R u12 Z425 12),(R u7 Z1978 7),Z2840,Z4156⟩,⟨(R u90 Z876 90),(R u12 Z2238 12),(R (R Z3209 u122 122) u125 125),(R u90 Z876 90)⟩,⟨(R (R (R u90 (R Z1319 u89 89) 90) u92 92) u122 122),Z2416,Z3653,(R (R (R u90 (R Z1319 u89 89) 90) u92 92) u122 122)⟩,⟨(R Z1744 u66 66),(R u20 Z2657 20),Z4082,(R Z1744 u66 66)⟩⟩,⟨⟨(R Z602 u5 5),Z2025,Z2897,(R Z602 u5 5)⟩,⟨Z1022,(R (R Z2323 u105 105) u125 125),Z3267,Z1022⟩,⟨(R (R Z1480 u89 89) u125 125),Z2458,Z3735,(R (R Z1480 u89 89) u125 125)⟩,⟨Z1786,(R Z2725 u49 49),(R (R Z4101 u32 32) u96 96),Z1786⟩⟩,⟨⟨(R u70 Z667 70),Z2138,(R u57 Z2952 57),(R u70 Z667 70)⟩,⟨(R u70 Z1089 70),Z2353,Z3323,(R u70 Z1089 70)⟩,⟨(R (R Z1555 u27 27) u32 32),(R u121 (R u113 Z2531 113) 121),Z3789,(R (R Z1555 u27 27) u32 32)⟩,⟨Z1852,Z2768,Z4118,Z1852⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u70 Z1941 70),Z2809,Z4141⟩,⟨(R u1 Z798 1),(R (R Z2219 u105 105) u123 123),Z3158,(R u1 Z798 1)⟩,⟨(R u71 Z1156 71),Z2386,Z3559,(R u71 Z1156 71)⟩,⟨Z1701,(R Z2620 u49 49),Z3876,Z1701⟩⟩,⟨⟨(R u90 Z466 90),(R u71 Z1997 71),Z2847,Z4161⟩,⟨Z898,(R u124 Z2255 124),Z3233,Z898⟩,⟨(R (R (R u91 (R Z1371 u89 89) 91) u92 92) u123 123),Z2421,Z3661,(R (R (R u91 (R Z1371 u89 89) 91) u92 92) u123 123)⟩,⟨Z1749,(R u20 Z2666 20),Z4088,Z1749⟩⟩,⟨⟨Z619,Z2048,Z2909,Z619⟩,⟨Z1035,(R (R Z2328 u105 105) u125 125),Z3293,Z1035⟩,⟨(R (R Z1502 u26 26) u32 32),Z2473,Z3760,(R (R Z1502 u26 26) u32 32)⟩,⟨(R Z1796 u67 67),Z2753,Z4105,(R Z1796 u67 67)⟩⟩,⟨⟨(R u70 Z679 70),Z2143,(R u57 Z3013 57),(R u70 Z679 70)⟩,⟨(R u70 Z1099 70),Z2359,Z3337,(R u70 Z1099 70)⟩,⟨Z1575,(R Z2562 u49 49),Z3823,Z1575⟩,⟨(R Z1875 u5 5),Z2783,Z4123,(R Z1875 u5 5)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1892,Z2792,Z4128⟩,⟨(R u71 Z723 71),(R (R Z2166 u105 105) u122 122),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R u71 Z723 71)⟩,⟨(R u7 Z1113 7),Z2365,Z3376,(R u7 Z1113 7)⟩,⟨(R u1 Z1644 1),(R u113 Z2573 113),Z3830,(R u1 Z1644 1)⟩⟩,⟨⟨(R u1 Z382 1),(R u70 Z1950 70),Z2817,Z4147⟩,⟨(R u113 (R u65 Z828 65) 113),Z2225,Z3182,(R u113 (R u65 Z828 65) 113)⟩,⟨(R (R (R Z1215 u72 72) u84 84) u96 96),Z2399,Z3632,(R (R (R Z1215 u72 72) u84 84) u96 96)⟩,⟨(R Z1718 u2 2),(R Z2645 u123 123),Z3882,(R Z1718 u2 2)⟩⟩,⟨⟨(R u91 Z519 91),(R u71 Z2004 71),Z2855,(R u91 Z519 91)⟩,⟨(R u91 Z942 91),(R Z2271 u76 76),(R (R Z3258 u123 123) u125 125),(R u91 Z942 91)⟩,⟨Z1450,Z2430,Z3710,Z1450⟩,⟨Z1763,(R u124 Z2684 124),(R (R Z4093 u32 32) u96 96),Z1763⟩⟩,⟨⟨(R u6 Z638 6),(R u57 Z2072 57),(R u57 Z2918 57),(R u6 Z638 6)⟩,⟨(R Z1051 u69 69),Z2335,Z3304,(R Z1051 u69 69)⟩,⟨Z1517,(R u121 (R u113 Z2516 113) 121),Z3776,Z1517⟩,⟨Z1825,Z2759,Z4111,Z1825⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u6 Z1918 6),Z2797,Z4133⟩,⟨(R u71 Z730 71),Z2191,(R u57 Z3112 57),(R u71 Z730 71)⟩,⟨(R u71 Z1139 71),Z2374,Z3385,(R u71 Z1139 71)⟩,⟨(R u113 (R u65 Z1676 65) 113),Z2583,Z3854,(R u113 (R u65 Z1676 65) 113)⟩⟩,⟨⟨(R u65 Z405 65),(R u7 Z1971 7),Z2836,Z4152⟩,⟨Z845,(R u12 Z2232 12),(R (R Z3205 u122 122) u125 125),Z845⟩,⟨(R u90 Z1312 90),Z2411,Z3645,(R u90 Z1312 90)⟩,⟨Z1736,(R u20 Z2651 20),(R (R Z4077 u32 32) u96 96),Z1736⟩⟩,⟨⟨Z580,Z2019,Z2881,Z580⟩,⟨Z1006,Z2304,(R (R Z3263 u123 123) u125 125),Z1006⟩,⟨(R (R Z1476 u89 89) u125 125),Z2437,Z3719,(R (R Z1476 u89 89) u125 125)⟩,⟨Z1775,Z2703,(R (R Z4097 u32 32) u96 96),Z1775⟩⟩,⟨⟨Z656,(R u57 Z2080 57),(R u57 Z2928 57),Z656⟩,⟨(R u6 Z1071 6),Z2345,Z3318,(R u6 Z1071 6)⟩,⟨Z1534,(R u121 (R u113 Z2525 113) 121),Z3784,Z1534⟩,⟨Z1839,Z2765,Z4115,Z1839⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u70 Z1935 70),Z2806,Z4138⟩,⟨(R (R (R Z786 u72 72) u76 76) u96 96),Z2201,(R u57 Z3122 57),(R (R (R Z786 u72 72) u76 76) u96 96)⟩,⟨(R u71 Z1152 71),Z2382,Z3446,(R u71 Z1152 71)⟩,⟨Z1693,(R Z2615 u49 49),Z3873,Z1693⟩⟩,⟨⟨Z428,(R u71 Z1988 71),Z2841,Z4157⟩,⟨(R u90 Z880 90),(R u12 Z2241 12),Z3211,(R u90 Z880 90)⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2418,Z3654,(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩,⟨(R Z1745 u66 66),Z2659,Z4084,(R Z1745 u66 66)⟩⟩,⟨⟨Z610,Z2028,Z2903,Z610⟩,⟨(R Z1025 u5 5),(R (R Z2325 u105 105) u125 125),Z3272,(R Z1025 u5 5)⟩,⟨Z1481,Z2466,Z3749,Z1481⟩,⟨Z1789,Z2736,Z4102,Z1789⟩⟩,⟨⟨(R u70 Z668 70),Z2139,(R u57 Z2954 57),(R u70 Z668 70)⟩,⟨(R u70 Z1091 70),Z2356,Z3328,(R u70 Z1091 70)⟩,⟨(R u91 Z1571 91),(R u121 (R u113 Z2532 113) 121),Z3801,(R u91 Z1571 91)⟩,⟨Z1860,Z2770,Z4119,Z1860⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u70 Z1944 70),Z2810,Z4142⟩,⟨(R u1 Z804 1),(R (R Z2220 u105 105) u123 123),Z3172,(R u1 Z804 1)⟩,⟨Z1158,Z2388,Z3589,Z1158⟩,⟨Z1704,(R u113 Z2621 113),Z3877,Z1704⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),(R u71 Z1999 71),Z2849,Z4163⟩,⟨(R u20 Z902 20),(R u124 Z2257 124),Z3234,(R u20 Z902 20)⟩,⟨(R (R (R u91 (R Z1372 u89 89) 91) u92 92) u123 123),Z2422,Z3663,(R (R (R u91 (R Z1372 u89 89) 91) u92 92) u123 123)⟩,⟨Z1751,(R u124 Z2675 124),Z4089,Z1751⟩⟩,⟨⟨Z622,Z2049,Z2910,Z622⟩,⟨Z1039,Z2329,(R u124 Z3295 124),Z1039⟩,⟨(R u90 Z1512 90),Z2482,Z3761,(R u90 Z1512 90)⟩,⟨(R Z1798 u67 67),Z2754,Z4106,(R Z1798 u67 67)⟩⟩,⟨⟨(R u7 Z700 7),Z2154,(R u124 Z3095 124),(R u7 Z700 7)⟩,⟨(R u70 Z1100 70),Z2360,Z3341,(R u70 Z1100 70)⟩,⟨Z1576,(R Z2563 u49 49),Z3826,Z1576⟩,⟨Z1880,Z2784,Z4124,Z1880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1895,Z2793,Z4130⟩,⟨(R u71 Z726 71),(R (R Z2167 u105 105) u122 122),(R u57 Z3106 57),(R u71 Z726 71)⟩,⟨(R u7 Z1118 7),Z2369,Z3380,(R u7 Z1118 7)⟩,⟨(R u1 Z1647 1),(R u113 Z2577 113),Z3833,(R u1 Z1647 1)⟩⟩,⟨⟨(R u1 Z385 1),(R u70 Z1951 70),Z2823,Z4148⟩,⟨(R u65 Z830 65),(R u12 Z2227 12),Z3183,(R u65 Z830 65)⟩,⟨(R u57 Z1234 57),Z2401,Z3635,(R u57 Z1234 57)⟩,⟨Z1721,Z2647,Z3883,Z1721⟩⟩,⟨⟨(R (R Z522 u67 67) u76 76),Z2005,Z2856,(R (R Z522 u67 67) u76 76)⟩,⟨(R (R Z947 u67 67) u84 84),Z2276,(R (R Z3259 u123 123) u125 125),(R (R Z947 u67 67) u84 84)⟩,⟨Z1451,Z2432,Z3712,Z1451⟩,⟨(R Z1768 u3 3),(R u124 Z2687 124),(R (R Z4094 u32 32) u96 96),(R Z1768 u3 3)⟩⟩,⟨⟨(R u6 Z641 6),(R u57 Z2074 57),(R u57 Z2921 57),(R u6 Z641 6)⟩,⟨(R Z1053 u69 69),Z2341,(R u124 Z3307 124),(R Z1053 u69 69)⟩,⟨(R u90 Z1525 90),(R u121 (R u113 Z2519 113) 121),Z3778,(R u90 Z1525 90)⟩,⟨Z1828,Z2760,Z4112,Z1828⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u6 Z1920 6),Z2800,Z4134⟩,⟨(R u71 Z732 71),Z2192,(R u57 Z3116 57),(R u71 Z732 71)⟩,⟨(R u71 Z1144 71),Z2377,Z3386,(R u71 Z1144 71)⟩,⟨(R u65 Z1679 65),Z2586,Z3861,(R u65 Z1679 65)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u7 Z1974 7),Z2837,Z4153⟩,⟨(R u20 Z849 20),Z2234,(R (R Z3206 u122 122) u125 125),(R u20 Z849 20)⟩,⟨(R (R (R u90 (R Z1317 u89 89) 90) u92 92) u122 122),Z2412,Z3651,(R (R (R u90 (R Z1317 u89 89) 90) u92 92) u122 122)⟩,⟨(R Z1742 u66 66),Z2653,Z4079,(R Z1742 u66 66)⟩⟩,⟨⟨Z590,Z2022,Z2890,Z590⟩,⟨Z1013,Z2306,Z3264,Z1013⟩,⟨(R (R Z1477 u89 89) u125 125),Z2444,Z3721,(R (R Z1477 u89 89) u125 125)⟩,⟨Z1777,(R Z2721 u49 49),(R (R Z4098 u32 32) u96 96),Z1777⟩⟩,⟨⟨(R u70 Z661 70),(R u57 Z2081 57),(R u57 (R Z2929 u49 49) 57),(R u70 Z661 70)⟩,⟨(R u6 Z1074 6),Z2346,Z3319,(R u6 Z1074 6)⟩,⟨Z1549,(R u121 (R u113 Z2528 113) 121),Z3786,Z1549⟩,⟨(R Z1847 u68 68),Z2766,Z4116,(R Z1847 u68 68)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u70 Z1938 70),Z2807,Z4139⟩,⟨(R (R (R Z791 u72 72) u76 76) u96 96),Z2203,(R u57 Z3123 57),(R (R (R Z791 u72 72) u76 76) u96 96)⟩,⟨(R u71 Z1153 71),Z2383,Z3456,(R u71 Z1153 71)⟩,⟨Z1695,(R Z2616 u49 49),Z3874,Z1695⟩⟩,⟨⟨(R u12 Z434 12),(R u71 Z1993 71),Z2843,Z4158⟩,⟨(R u90 Z889 90),Z2251,Z3230,(R u90 Z889 90)⟩,⟨(R (R (R u90 Z1321 90) u92 92) u122 122),Z2419,Z3656,(R (R (R u90 Z1321 90) u92 92) u122 122)⟩,⟨Z1746,(R u20 Z2660 20),Z4085,Z1746⟩⟩,⟨⟨Z616,(R Z2033 u8 8),Z2906,Z616⟩,⟨Z1032,(R Z2326 u125 125),Z3278,Z1032⟩,⟨Z1490,Z2467,Z3758,Z1490⟩,⟨(R Z1794 u67 67),(R u113 Z2745 113),Z4103,(R Z1794 u67 67)⟩⟩,⟨⟨(R u70 Z676 70),Z2140,(R u57 Z3010 57),(R u70 Z676 70)⟩,⟨(R u70 Z1093 70),Z2357,Z3333,(R u70 Z1093 70)⟩,⟨(R u91 Z1572 91),(R u113 Z2537 113),Z3803,(R u91 Z1572 91)⟩,⟨Z1869,Z2771,Z4121,Z1869⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u70 Z1946 70),Z2811,Z4143⟩,⟨(R u1 Z809 1),(R (R Z2222 u105 105) u123 123),Z3179,(R u1 Z809 1)⟩,⟨(R u20 Z1176 20),Z2390,Z3602,(R u20 Z1176 20)⟩,⟨Z1705,(R u113 Z2623 113),Z3878,Z1705⟩⟩,⟨⟨Z474,(R u71 Z2000 71),Z2850,Z4164⟩,⟨(R u20 Z905 20),(R u124 Z2261 124),Z3237,(R u20 Z905 20)⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2424,Z3689,(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩,⟨Z1752,(R u124 Z2678 124),(R (R Z4090 u32 32) u96 96),Z1752⟩⟩,⟨⟨Z625,(R Z2061 u72 72),(R u57 Z2914 57),Z625⟩,⟨Z1041,Z2330,(R u124 Z3296 124),Z1041⟩,⟨(R u90 Z1513 90),Z2483,Z3762,(R u90 Z1513 90)⟩,⟨Z1800,Z2755,Z4107,Z1800⟩⟩,⟨⟨(R u7 Z706 7),Z2158,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u7 Z706 7)⟩,⟨(R u70 Z1102 70),Z2361,Z3372,(R u70 Z1102 70)⟩,⟨(R u91 Z1578 91),(R Z2565 u49 49),Z3827,(R u91 Z1578 91)⟩,⟨Z1883,Z2787,Z4125,Z1883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1811421 ok1811421)
