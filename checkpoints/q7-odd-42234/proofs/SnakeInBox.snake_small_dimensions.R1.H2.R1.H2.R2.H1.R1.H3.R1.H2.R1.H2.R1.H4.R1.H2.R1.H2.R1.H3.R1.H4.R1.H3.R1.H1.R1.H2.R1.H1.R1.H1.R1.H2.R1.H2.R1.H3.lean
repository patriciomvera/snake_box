import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131407546245323) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 3408183) (lf 6644097059) (lf 6644097059)) (node (lf 846779546229620890) (lf 119859250413626) (lf 846779546229620890) (lf 846779546229620890)) (lf 119311441748119)) (node (node (lf 1433735) (lf 140203907735787) (lf 1433735) (lf 1433735)) (node (lf 89462576903014139050622984) (lf 3473761) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8338874188302428700867) (lf 53332555816989)) (node (node (lf 118209782161559) (lf 7852564565) (lf 118209782161559) (lf 118209782161559)) (node (lf 1433647) (lf 12483338298) (lf 1433647) (lf 1433647)) (lf 12175328513094859710530) (lf 1843297)) (node (node (lf 981886983818403986) (lf 3293453) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103366442385556) (lf 12483436602) (lf 103366442385556) (lf 103366442385556)) (lf 14027448525) (lf 130307497435301))) (node (node (node (lf 172037) (lf 62129722712141) (lf 172037) (lf 172037)) (node (lf 55528357404707) (lf 3375425) (lf 55528357404707) (lf 55528357404707)) (node (lf 4228341807) (lf 16644735060) (lf 4228341807) (lf 4228341807)) (lf 123709622509781)) (node (node (lf 1543675923) (lf 9372026984762366017710) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034123428) (lf 3359083) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15369674949) (lf 123709890928797)) (node (node (lf 18143619751945) (lf 8255266907) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040452267) (lf 16107217008) (lf 16040452267) (lf 16040452267)) (lf 5436448843) (lf 123710025179297)) (node (node (lf 10805813397) (lf 3375385) (lf 10805813397) (lf 10805813397)) (node (lf 105015642742935) (lf 16107315312) (lf 105015642742935) (lf 105015642742935)) (lf 5839151123) (lf 131407277777063))) (node (node (node (lf 9739988966106397196292) (lf 139104127639725) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 30239321546787) (lf 3195211) (lf 30239321546787) (lf 30239321546787)) (node (lf 140200551866527) (lf 131956025983066) (lf 140200551866527) (lf 140200551866527)) (lf 16711950553)) (node (node (lf 7748434236364146507923) (lf 111225344864161882050265136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102815948431523) (lf 3539313) (lf 102815948431523) (lf 102815948431523)) (lf 118211393151171) (lf 53332690001999)) (node (node (lf 119309428007061) (lf 115457101795695841518534718) (lf 119309428007061) (lf 119309428007061)) (node (lf 1080961229026328720) (lf 12214919222) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15906513101) (lf 7181459491)) (node (node (lf 10805829783) (lf 3277089) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297257) (lf 128653061865496) (lf 136901614297257) (lf 136901614297257)) (lf 51132995510293) (lf 136904835916005))) (node (node (node (lf 1417349) (lf 69826572574827) (lf 1417349) (lf 1417349)) (node (lf 100617059360931) (lf 3408215) (lf 100617059360931) (lf 100617059360931)) (node (lf 1597507) (lf 139653278580836) (lf 1597507) (lf 1597507)) (lf 122610379350171)) (node (node (lf 1237015) (lf 958515) (lf 1237015) (lf 1237015)) (node (lf 3288703013) (lf 3473791) (lf 3288703013) (lf 3288703013)) (lf 15638143173) (lf 123710025162959)) (node (node (lf 50031738707987) (lf 3293443) (lf 50031738707987) (lf 50031738707987)) (node (lf 12282388627) (lf 15704580202) (lf 12282388627) (lf 12282388627)) (lf 14027448523) (lf 64328208785445)) (node (node (lf 6509830173) (lf 3506473) (lf 6509830173) (lf 6509830173)) (node (lf 94905178124558541550665754) (lf 16912810024) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 990910679573217476) (lf 136905372803241)))) (node (node (node (node (lf 1204357) (lf 130307900137643) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 3522871) (lf 11208532131) (lf 11208532131)) (node (lf 4094124061) (lf 128655343566906) (lf 4094124061) (lf 4094124061)) (lf 122609976533143)) (node (node (lf 1695919) (lf 132507192058063) (lf 1695919) (lf 1695919)) (node (lf 89464347826477860678582280) (lf 3375461) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55531042021443) (lf 53332555767837)) (node (node (lf 118209782210711) (lf 7986798679) (lf 118209782210711) (lf 118209782210711)) (node (lf 7449485359) (lf 14362386518) (lf 7449485359) (lf 7449485359)) (lf 120410282221763) (lf 53332689952801)) (node (node (lf 4093878299) (lf 3244303) (lf 4093878299) (lf 4093878299)) (node (lf 34638307581975) (lf 14362484822) (lf 34638307581975) (lf 34638307581975)) (lf 132506252353743) (lf 1062975421309026468))) (node (node (node (lf 1220741) (lf 62129722662989) (lf 1220741) (lf 1220741)) (node (lf 95119098552483) (lf 3506497) (lf 95119098552483) (lf 95119098552483)) (node (lf 4228309023) (lf 123159664394326) (lf 4228309023) (lf 4228309023)) (lf 15101272279)) (node (node (lf 3422740499) (lf 9372022478413690945710) (lf 3422740499) (lf 3422740499)) (node (lf 8560118009301034107016) (lf 3506539) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 47834057990211) (lf 139103053717661)) (node (node (lf 84628054252200188107210772) (lf 16980476124) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8781505959783715651750) (lf 2064517) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241787981) (lf 1013431976714698912)) (node (node (lf 14832345237) (lf 3490073) (lf 14832345237) (lf 14832345237)) (node (lf 855785096552431766) (lf 2064529) (lf 855785096552431766) (lf 855785096552431766)) (lf 14698586323) (lf 131407143297191))) (node (node (node (lf 237585) (lf 139104396091597) (lf 237585) (lf 237585)) (node (lf 56628540153895) (lf 3391821) (lf 56628540153895) (lf 56628540153895)) (node (lf 1144019321196298414) (lf 125359358771296) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 9150593986187843240088)) (node (node (lf 46731190542357) (lf 132507192107241) (lf 46731190542357) (lf 46731190542357)) (node (lf 129204361715875) (lf 3473779) (lf 129204361715875) (lf 129204361715875)) (lf 8486466157489704943750) (lf 69825498701855)) (node (node (lf 7969822190145161576596) (lf 17114579134) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959873587) (lf 14228185172) (lf 3959873587) (lf 3959873587)) (lf 8707854109071898132676) (lf 15369789603)) (node (node (lf 12819095707) (lf 3195173) (lf 12819095707) (lf 12819095707)) (node (lf 16711622809) (lf 139648178307096) (lf 16711622809) (lf 16711622809)) (lf 102762974708232082422267924) (lf 16175145191))) (node (node (node (lf 1679533) (lf 62129856897103) (lf 1679533) (lf 1679533)) (node (lf 6715398561535624495238) (lf 3539287) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5033746499) (lf 16913317990) (lf 5033746499) (lf 5033746499)) (lf 122610245066955)) (node (node (lf 47830836387863) (lf 974899) (lf 47830836387863) (lf 47830836387863)) (node (lf 90673421238059478307651620) (lf 1089543) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1044953874766020804) (lf 140202833862815)) (node (node (lf 102815008792731) (lf 3449251) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416606373) (lf 2031751) (lf 12416606373) (lf 12416606373)) (lf 13893198023) (lf 107598678058756990325784612)) (node (node (lf 123705863954585) (lf 3244331) (lf 123705863954585) (lf 123705863954585)) (node (lf 105016045559979) (lf 117659958689846) (lf 105016045559979) (lf 105016045559979)) (lf 990910679573102740) (lf 1925227)))) (node (node (node (node (lf 1335431) (lf 129207851638955) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 3440955) (lf 11476983971) (lf 11476983971)) (node (lf 16980091067) (lf 139650460008506) (lf 16980091067) (lf 16980091067)) (lf 999917878962077846)) (node (node (lf 270353) (lf 140203773485287) (lf 270353) (lf 270353)) (node (lf 92919941079177) (lf 3506533) (lf 92919941079177) (lf 92919941079177)) (lf 13758931139) (lf 123709890977949)) (node (node (lf 7896026205551489900678) (lf 16712007896) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7449600047) (lf 15033475168) (lf 7449600047) (lf 7449600047)) (lf 129206509461699) (lf 106390194929471084095537232)) (node (node (lf 6241394717) (lf 3358995) (lf 6241394717) (lf 6241394717)) (node (lf 93696104730989123407855638) (lf 15033573472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8855446076609906966672) (lf 108203214782563847118798918))) (node (node (node (lf 188423) (lf 132507057873125) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 3195205) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823216705591) (lf 131955757547606) (lf 69823216705591) (lf 69823216705591)) (lf 14564384921)) (node (node (lf 10403094675) (lf 62129856913457) (lf 10403094675) (lf 10403094675)) (node (lf 58827831877675) (lf 3342701) (lf 58827831877675) (lf 58827831877675)) (lf 12027664488512300269574) (lf 9298167940976811278492)) (node (node (lf 101715094462613) (lf 139104060407996) (lf 101715094462613) (lf 101715094462613)) (node (lf 3288703017) (lf 1187847) (lf 3288703017) (lf 3288703017)) (lf 7315628109) (lf 6913040483)) (node (node (lf 2214846487) (lf 3277083) (lf 2214846487) (lf 2214846487)) (node (lf 3825655833) (lf 100065759117336) (lf 3825655833) (lf 3825655833)) (lf 14430134467) (lf 1071984270166769830))) (node (node (node (lf 368669) (lf 9298240007368016167116) (lf 368669) (lf 368669)) (node (lf 88858040197222780681601030) (lf 3342673) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8657559585) (lf 16644833376) (lf 8657559585) (lf 8657559585)) (lf 50033349713947)) (node (node (lf 117108257235091) (lf 8892402629997261095088) (lf 117108257235091) (lf 117108257235091)) (node (lf 1053937981860438178) (lf 3449251) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13356277897) (lf 69825364451407)) (node (node (lf 1269787) (lf 8658083937) (lf 1269787) (lf 1269787)) (node (lf 3959840787) (lf 14630838362) (lf 3959840787) (lf 3959840787)) (lf 6376005711) (lf 15772442819)) (node (node (lf 14966841503) (lf 3162407) (lf 14966841503) (lf 14966841503)) (node (lf 34638710399027) (lf 117659019165736) (lf 34638710399027) (lf 34638710399027)) (lf 119311307530437) (lf 15638257833))) (node (node (node (lf 647185) (lf 69826438324327) (lf 647185) (lf 647185)) (node (lf 8486322024707295297670) (lf 3440987) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624713411) (lf 16913350762) (lf 13624713411) (lf 13624713411)) (lf 999920078253867210)) (node (node (lf 47832446984211) (lf 811091) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906218155) (lf 1187973) (lf 15906218155) (lf 15906218155)) (lf 1044953874766020744) (lf 140202699612367)) (node (node (lf 120409073885339) (lf 3383707) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685090981) (lf 17046757502) (lf 12685090981) (lf 12685090981)) (lf 16040714439) (lf 128108474425541)) (node (node (lf 1008894837821472912) (lf 3457327) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 103916399583387) (lf 126456051843126) (lf 103916399583387) (lf 103916399583387)) (lf 52232641372183) (lf 58830516477995)))) (node (node (node (node (lf 1597603) (lf 1062978719843958954) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 3195197) (lf 15235113123) (lf 15235113123)) (node (lf 16980091037) (lf 125358553464916) (lf 16980091037) (lf 16980091037)) (lf 48934106603545)) (node (node (lf 1319057) (lf 140203773485231) (lf 1319057) (lf 1319057)) (node (lf 101716168319113) (lf 3424615) (lf 101716168319113) (lf 101716168319113)) (lf 125907840311491) (lf 139103053766861)) (node (node (lf 31337759301653) (lf 136904768684216) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819243183) (lf 15436128358) (lf 12819243183) (lf 12819243183)) (lf 1053955576194228418) (lf 106390194929471083827036192)) (node (node (lf 10805813403) (lf 3227925) (lf 10805813403) (lf 10805813403)) (node (lf 105015777091763) (lf 15436226662) (lf 105015777091763) (lf 105015777091763)) (lf 5704933443) (lf 108203214782563297027211302))) (node (node (node (lf 1237127) (lf 139104127639781) (lf 1237127) (lf 1237127)) (node (lf 15369314469) (lf 3211591) (lf 15369314469) (lf 15369314469)) (node (lf 105015911309487) (lf 123159932829786) (lf 105015911309487) (lf 105015911309487)) (lf 123709622493337)) (node (node (lf 12013723795) (lf 62129722499121) (lf 12013723795) (lf 12013723795)) (node (lf 10994520702001000833058) (lf 3441009) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15503777987) (lf 53332690034775)) (node (node (lf 119307280507017) (lf 115457138711704186634747966) (lf 119307280507017) (lf 119307280507017)) (node (lf 91882494582086001678942224) (lf 10201653272) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14832738507) (lf 7181492323)) (node (node (lf 4228112411) (lf 3490079) (lf 4228112411) (lf 4228112411)) (node (lf 12416639145) (lf 119856968712216) (lf 12416639145) (lf 12416639145)) (lf 8043744303020015894674) (lf 57731273498665))) (node (node (node (lf 1286289) (lf 9298226494919463764140) (lf 1286289) (lf 1286289)) (node (lf 127004935774371) (lf 3473749) (lf 127004935774371) (lf 127004935774371)) (node (lf 11806492702015303909408) (lf 128658162139236) (lf 11806492702015303909408) (lf 11806492702015303909408)) (lf 104576584816600607743361050)) (node (node (lf 10537345173) (lf 974965) (lf 10537345173) (lf 10537345173)) (node (lf 3288703019) (lf 3359103) (lf 3288703019) (lf 3288703019)) (lf 14564253833) (lf 123710025195735)) (node (node (lf 50029725442067) (lf 3195139) (lf 50029725442067) (lf 50029725442067)) (node (lf 1466531) (lf 15301927012) (lf 1466531) (lf 1466531)) (lf 7449731147) (lf 59930162520101)) (node (node (lf 53328528793625) (lf 3375401) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064422427) (lf 126455112319016) (lf 33539064422427) (lf 33539064422427)) (lf 121510599237829) (lf 16712016101))) (node (node (node (lf 1302673) (lf 69826438324271) (lf 1302673) (lf 1302673)) (node (lf 22542605918217) (lf 3318163) (lf 22542605918217) (lf 22542605918217)) (node (lf 14161600707) (lf 139654083887216) (lf 14161600707) (lf 14161600707)) (lf 999919527894007962)) (node (node (lf 100615582834835) (lf 1859795) (lf 100615582834835) (lf 100615582834835)) (node (lf 12684992677) (lf 11275378728) (lf 12684992677) (lf 12684992677)) (lf 58829979623499) (lf 8265145767599913156766)) (node (node (lf 120409073868947) (lf 3178765) (lf 120409073868947) (lf 120409073868947)) (node (lf 103366442500260) (lf 11275477032) (lf 103366442500260) (lf 103366442500260)) (lf 62128917192783) (lf 125909316706469)) (node (node (lf 2885984291) (lf 3309873) (lf 2885984291) (lf 2885984291)) (node (lf 102816351084699) (lf 16912924726) (lf 102816351084699) (lf 102816351084699)) (lf 103367511405016791359471638) (lf 109412288176133265261412394))))) (node (node (node (node (node (lf 548883) (lf 131407546245291) (lf 548883) (lf 548883)) (node (lf 3422904355) (lf 3424567) (lf 3422904355) (lf 3422904355)) (node (lf 855786745484361882) (lf 123157785346106) (lf 855786745484361882) (lf 855786745484361882)) (lf 122610110881991)) (node (node (lf 1695879) (lf 132507192090831) (lf 1695879) (lf 1695879)) (node (lf 89464347826477860678582308) (lf 3490145) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1613893) (lf 51133398294605)) (node (node (lf 100615985488019) (lf 8523800679) (lf 100615985488019) (lf 100615985488019)) (node (lf 3288719403) (lf 14227767301) (lf 3288719403) (lf 3288719403)) (lf 113813212455107) (lf 53332690051153)) (node (node (lf 981886983952621714) (lf 3326221) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1499191) (lf 14227767313) (lf 1499191) (lf 1499191)) (lf 132505178595533) (lf 1062977070778040516))) (node (node (node (lf 303109) (lf 62129722712109) (lf 303109) (lf 303109)) (node (lf 55528357437477) (lf 3408193) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341791) (lf 16913170516) (lf 4228341791) (lf 4228341791)) (lf 14564384981)) (node (node (lf 1812111379) (lf 8855513644349823500462) (lf 1812111379) (lf 1812111379)) (node (lf 8560081976655523119240) (lf 3391851) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377247941) (lf 139103322218701)) (node (node (lf 48930482233353) (lf 8255266875) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819226791) (lf 2031621) (lf 12819226791) (lf 12819226791)) (lf 5167996997) (lf 1013431976714764496)) (node (node (lf 12684894365) (lf 3408153) (lf 12684894365) (lf 12684894365)) (node (lf 855785096552530086) (lf 2031633) (lf 855785096552530086) (lf 855785096552530086)) (lf 6107586627) (lf 131407143526599))) (node (node (node (lf 9740061023700435124228) (lf 139104396091621) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56627600613411) (lf 3244363) (lf 56627600613411) (lf 56627600613411)) (node (lf 140200551833775) (lf 16644784218) (lf 140200551833775) (lf 140200551833775)) (lf 15101272217)) (node (node (lf 1220629) (lf 111225898279995991998988336) (lf 1220629) (lf 1220629)) (node (lf 129204227498147) (lf 3359091) (lf 129204227498147) (lf 129204227498147)) (lf 127007486173379) (lf 69825498701911)) (node (node (lf 101715631349897) (lf 140203773386943) (lf 101715631349897) (lf 101715631349897)) (node (lf 1080961229026295952) (lf 12482723847) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14832738501) (lf 15504023779)) (node (node (lf 12819112095) (lf 3457315) (lf 12819112095) (lf 12819112095)) (node (lf 136901614297241) (lf 131951596797976) (lf 136901614297241) (lf 136901614297241)) (lf 102762974726248130400632900) (lf 15638257893))) (node (node (node (lf 1679493) (lf 62129856929871) (lf 1679493) (lf 1679493)) (node (lf 127005338427555) (lf 3424599) (lf 127005338427555) (lf 127005338427555)) (node (lf 4765294659) (lf 128658296356966) (lf 4765294659) (lf 4765294659)) (lf 121510733439179)) (node (node (lf 30238247673875) (lf 1007735) (lf 30238247673875) (lf 30238247673875)) (node (lf 7315267629) (lf 3506559) (lf 7315267629) (lf 7315267629)) (lf 14564237449) (lf 140202833862871)) (node (node (lf 10404224882845128286226) (lf 3326211) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550824099) (lf 16107044871) (lf 12550824099) (lf 12550824099)) (lf 14027448519) (lf 107598678076773038304280644)) (node (node (lf 6509830169) (lf 3522857) (lf 6509830169) (lf 6509830169)) (node (lf 94905178124558541550600218) (lf 139649252048936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 990910679573217428) (lf 16175145129)))) (node (node (node (node (lf 1335429) (lf 131407411962059) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 3211577) (lf 11476967587) (lf 11476967587)) (node (lf 1423171021246398492) (lf 131953878499386) (lf 1423171021246398492) (lf 1423171021246398492)) (lf 999917878962176198)) (node (node (lf 927837191354318982) (lf 132507192058031) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 89464347826477860678565896) (lf 3391845) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55531042086981) (lf 123709890978005)) (node (node (lf 6715326495144419672198) (lf 7986798647) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3154468903) (lf 14630469637) (lf 3154468903) (lf 3154468903)) (lf 129206375243971) (lf 53332555800657)) (node (node (lf 6241361947) (lf 3260687) (lf 6241361947) (lf 6241361947)) (node (lf 65425170161687) (lf 14630469649) (lf 65425170161687) (lf 65425170161687)) (lf 15101206733) (lf 1062977070777794724))) (node (node (node (lf 1351813) (lf 62129722662957) (lf 1351813) (lf 1351813)) (node (lf 11342749859) (lf 3522881) (lf 11342749859) (lf 11342749859)) (node (lf 8523341879) (lf 125358687682646) (lf 8523341879) (lf 8523341879)) (lf 136904298930391)) (node (node (lf 3422773267) (lf 1974385) (lf 3422773267) (lf 3422773267)) (node (lf 1400875) (lf 3539307) (lf 1400875) (lf 1400875)) (lf 56630151012419) (lf 9298167940976811344076)) (node (node (lf 84628054252196339615170568) (lf 16980476092) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1450033) (lf 17046683653) (lf 1450033) (lf 1450033)) (lf 7315529805) (lf 1013431976446263456)) (node (node (lf 14832607389) (lf 3522841) (lf 14832607389) (lf 14832607389)) (node (lf 855784546461073558) (lf 17046683665) (lf 855784546461073558) (lf 855784546461073558)) (lf 14295916739) (lf 1071984270166999238))) (node (node (node (lf 368657) (lf 139104396091565) (lf 368657) (lf 368657)) (node (lf 56628003266595) (lf 3178833) (lf 56628003266595) (lf 56628003266595)) (node (lf 1144019321196298398) (lf 126458870415456) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 1794139)) (node (node (lf 10182728842672787832836) (lf 132507192074449) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 129205167055019) (lf 3506547) (lf 129205167055019) (lf 129205167055019)) (lf 14027382981) (lf 52232909938767)) (node (node (lf 7969822186296669536392) (lf 140203706269886) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3691405347) (lf 14362001415) (lf 3691405347) (lf 3691405347)) (lf 1695823) (lf 15772475619)) (node (node (lf 14966579355) (lf 3227941) (lf 14966579355) (lf 14966579355)) (node (lf 136901614182553) (lf 100066832859176) (lf 136901614182553) (lf 136901614182553)) (lf 102762974726246480931749908) (lf 132506789404841))) (node (node (node (lf 918828892453732484) (lf 62129856897071) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8486285992611741450374) (lf 3227993) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6644359235) (lf 139653412798566) (lf 6644359235) (lf 6644359235)) (lf 122610245066907)) (node (node (lf 47832447000599) (lf 1007715) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686315) (lf 1106053) (lf 11879686315) (lf 11879686315)) (lf 972891882010476680) (lf 122610245099727)) (node (node (lf 120407194837147) (lf 3482023) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416606357) (lf 2064391) (lf 12416606357) (lf 12416606357)) (lf 14966972619) (lf 107598678076771388835266596)) (node (node (lf 123705863938201) (lf 3309867) (lf 123705863938201) (lf 123705863938201)) (node (lf 105016045559963) (lf 119858981978166) (lf 105016045559963) (lf 105016045559963)) (lf 1761367) (lf 61030211084363)))) (node (node (node (node (lf 1597575) (lf 1071986469458690250) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 3473723) (lf 12013854883) (lf 12013854883)) (node (lf 139100906021037) (lf 117661971955796) (lf 139100906021037) (lf 139100906021037)) (lf 999917328870719638)) (node (node (lf 401425) (lf 131407411994831) (lf 401425) (lf 401425)) (node (lf 101716168335497) (lf 3539301) (lf 101716168335497) (lf 101716168335497)) (lf 14295802051) (lf 121510733455565)) (node (node (lf 7896026205551422750854) (lf 16712007864) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 91277957943850287122169894) (lf 15301640197) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 129207314800843) (lf 106389051217826615441096736)) (node (node (lf 4093878293) (lf 3391763) (lf 4093878293) (lf 4093878293)) (node (lf 93696104703966975552176150) (lf 15301640209) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1728595) (lf 108203214782563847118798886))) (node (node (node (lf 319495) (lf 139104396091627) (lf 319495) (lf 319495)) (node (lf 15369281699) (lf 3227973) (lf 15369281699) (lf 15369281699)) (node (lf 69823216705567) (lf 16644751446) (lf 69823216705567) (lf 69823216705567)) (lf 136903762043033)) (node (node (lf 12013707411) (lf 62129856716849) (lf 12013707411) (lf 12013707411)) (node (lf 58827026554915) (lf 3285391) (lf 58827026554915) (lf 58827026554915)) (lf 12027736546106338197510) (lf 9298154428528259072156)) (node (node (lf 119307280507029) (lf 2089087) (lf 119307280507029) (lf 119307280507029)) (node (lf 62125695672361) (lf 1105937) (lf 62125695672361) (lf 62125695672361)) (lf 100344827939109294114947140) (lf 7181475939)) (node (node (lf 4228128799) (lf 3440925) (lf 4228128799) (lf 4228128799)) (node (lf 31339772715033) (lf 102264782405656) (lf 31339772715033) (lf 31339772715033)) (lf 14430134419) (lf 1071983720075411622))) (node (node (node (lf 630813) (lf 9298240007368016167084) (lf 630813) (lf 630813)) (node (lf 88859811084653856798556166) (lf 3375445) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4094107681) (lf 16913268832) (lf 4094107681) (lf 4094107681)) (lf 104576584825608357357961290)) (node (node (lf 10537312403) (lf 1085498367919390896) (lf 10537312403) (lf 10537312403)) (node (lf 1053944579064430763) (lf 3187075) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14564335815) (lf 69825364451359)) (node (node (lf 32437673631771) (lf 8657969249) (lf 32437673631771) (lf 32437673631771)) (node (lf 11289668611578869858322) (lf 15033171975) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 7449747535) (lf 15772442787)) (node (node (lf 8191210140627843104918) (lf 3211559) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638710399019) (lf 119858042454056) (lf 34638710399019) (lf 34638710399019)) (lf 119311307530389) (lf 136905372803301))) (node (node (node (lf 385055) (lf 61030076833871) (lf 385055) (lf 385055)) (node (lf 1384489) (lf 3473755) (lf 1384489) (lf 1384489)) (node (lf 14161584323) (lf 139653681234026) (lf 14161584323) (lf 14161584323)) (lf 999920078253867162)) (node (node (lf 47832447049751) (lf 811059) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879686309) (lf 10200743941) (lf 11879686309) (lf 11879686309)) (lf 1044953874766004360) (lf 140202699612319)) (node (node (lf 102815008776339) (lf 3178761) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685090965) (lf 10200743953) (lf 12685090965) (lf 12685090965)) (lf 16040845519) (lf 128108474425509)) (node (node (lf 1008894837687255184) (lf 3522863) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 105015911276715) (lf 128655075131446) (lf 105015911276715) (lf 105015911276715)) (lf 103367511432038939215151174) (lf 109412288176133265261609034)))) (node (node (node (node (lf 873787397950718084) (lf 1071985919098699946) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8338730055520019054755) (lf 3277117) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1135011022429847708) (lf 126458065109076) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 53332287348761)) (node (node (lf 1450129) (lf 140203773452495) (lf 1450129) (lf 1450129)) (node (lf 128105521160357) (lf 3457383) (lf 128105521160357) (lf 128105521160357)) (lf 125908377182403) (lf 139103053766813)) (node (node (lf 18143619768329) (lf 8523833451) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040468655) (lf 15704342533) (lf 16040468655) (lf 16040468655)) (lf 1053962173398221003) (lf 106390194929469984315408416)) (node (node (lf 10537361557) (lf 3277077) (lf 10537361557) (lf 10537361557)) (node (lf 105015777091751) (lf 15704342545) (lf 105015777091751) (lf 105015777091751)) (lf 5704933395) (lf 128108608643271))) (node (node (node (lf 1368199) (lf 130307900350669) (lf 1368199) (lf 1368199)) (node (lf 15369347237) (lf 3227975) (lf 15369347237) (lf 15369347237)) (node (lf 105015911309471) (lf 125358956118106) (lf 105015911309471) (lf 105015911309471)) (lf 16711885013)) (node (node (lf 14161207443) (lf 62129454063665) (lf 14161207443) (lf 14161207443)) (node (lf 10994736874783114616866) (lf 3457393) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14430101703) (lf 53332690034767)) (node (node (lf 119309428007063) (lf 115457138711704186634616894) (lf 119309428007063) (lf 119309428007063)) (node (lf 132503030849709) (lf 11274616839) (lf 132503030849709) (lf 132503030849709)) (lf 15906480331) (lf 6913024067)) (node (node (lf 6375596055) (lf 3522847) (lf 6375596055) (lf 6375596055)) (node (lf 12416639129) (lf 123155503644696) (lf 12416639129) (lf 12416639129)) (lf 1744981) (lf 62129454243881))) (node (node (node (lf 1417361) (lf 9298240007367613317292) (lf 1417361) (lf 1417361)) (node (lf 100617059377319) (lf 3490133) (lf 100617059377319) (lf 100617059377319)) (node (lf 11806492702015303843872) (lf 131956697071716) (lf 11806492702015303843872) (lf 11806492702015303843872)) (lf 104576584825607806998102042)) (node (node (lf 14295441557) (lf 1007733) (lf 14295441557) (lf 14295441557)) (node (lf 3020251173) (lf 3383707) (lf 3020251173) (lf 3020251173)) (lf 15637995657) (lf 123710025195727)) (node (node (lf 50031738724379) (lf 3219847) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466515) (lf 15435874311) (lf 1466515) (lf 1466515)) (lf 6375989319) (lf 59930430971973)) (node (node (lf 6509830175) (lf 3408169) (lf 6509830175) (lf 6509830175)) (node (lf 34638576115755) (lf 128654135607336) (lf 34638576115755) (lf 34638576115755)) (lf 121510599237781) (lf 136904835899561))) (node (node (node (lf 1433745) (lf 69826438291535) (lf 1433745) (lf 1433745)) (node (lf 26940786663433) (lf 3375457) (lf 26940786663433) (lf 26940786663433)) (node (lf 15235342531) (lf 2064632) (lf 15235342531) (lf 15235342531)) (lf 1810525)) (node (node (lf 118207768879251) (lf 1859763) (lf 118207768879251) (lf 118207768879251)) (node (lf 15906218149) (lf 12214255621) (lf 15906218149) (lf 15906218149)) (lf 58829979639883) (lf 9371954918371161129118)) (node (node (lf 837756402579759250) (lf 3195149) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366442500244) (lf 12214255633) (lf 103366442500244) (lf 103366442500244)) (lf 62128917192781) (lf 130307766132933)) (node (node (lf 3422855203) (lf 3227955) (lf 3422855203) (lf 3422855203)) (node (lf 855787295844221098) (lf 139650191573046) (lf 855787295844221098) (lf 855787295844221098)) (lf 103367511432038939215052822) (lf 109412288167125515646877738))))) (node (node (node (node (node (lf 548899) (lf 130307900334283) (lf 548899) (lf 548899)) (node (lf 6644129827) (lf 3473719) (lf 6644129827) (lf 6644129827)) (node (lf 1548349) (lf 125356808634426) (lf 1548349) (lf 1548349)) (lf 122609976631495)) (node (node (lf 1433759) (lf 132507192090799) (lf 1433759) (lf 1433759)) (node (lf 89464347790445215167578120) (lf 3514795) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 46734412128323) (lf 51133398294557)) (node (node (lf 118208171532435) (lf 8523800663) (lf 118208171532435) (lf 118208171532435)) (node (lf 3288719399) (lf 14228168788) (lf 3288719399) (lf 3288719399)) (lf 120410416455883) (lf 53332690018385)) (node (node (lf 1286173) (lf 3162383) (lf 1286173) (lf 1286173)) (node (lf 31339772796951) (lf 14228267092) (lf 31339772796951) (lf 31339772796951)) (lf 15101206735) (lf 1062977070778040484))) (node (node (node (lf 565253) (lf 59930565189709) (lf 565253) (lf 565253)) (node (lf 10773096719422698307588) (lf 3440961) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8523341883) (lf 139652204838996) (lf 8523341883) (lf 8523341883)) (lf 136903762043093)) (node (node (lf 3422724115) (lf 9372026984762365821102) (lf 3422724115) (lf 3422724115)) (node (lf 8560118005452542083208) (lf 3441003) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8412670172895966150788) (lf 139103322218653)) (node (node (lf 84626873552489231146975240) (lf 8255135803) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16040452263) (lf 2031749) (lf 16040452263) (lf 16040452263)) (lf 7315497035) (lf 8302034753247350751392)) (node (node (lf 14832378013) (lf 3424537) (lf 14832378013) (lf 14832378013)) (node (lf 855785096552530070) (lf 2031761) (lf 855785096552530070) (lf 855785096552530070)) (lf 6107586579) (lf 131407143526567))) (node (node (node (lf 11342651529) (lf 132507057823949) (lf 11342651529) (lf 11342651529)) (node (lf 30239724216359) (lf 3293515) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200551833759) (lf 16913219674) (lf 140200551833759) (lf 140200551833759)) (lf 136904298930329)) (node (node (lf 46730922074131) (lf 111225898279995991730552880) (lf 46730922074131) (lf 46730922074131)) (node (lf 129205167038635) (lf 3391859) (lf 129205167038635) (lf 129205167038635)) (lf 127008023044291) (lf 53332690001951)) (node (node (lf 6789122479188201341064) (lf 17114710238) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1080961228892078224) (lf 12483354682) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 15906480325) (lf 15772459235)) (node (node (lf 14966595743) (lf 3522851) (lf 14966595743) (lf 14966595743)) (node (lf 12416524441) (lf 16644243480) (lf 12416524441) (lf 12416524441)) (lf 102762089264516544363790356) (lf 128108608659625))) (node (node (node (lf 1417373) (lf 62129856929839) (lf 1417373) (lf 1417373)) (node (lf 127005875298467) (lf 3473751) (lf 127005875298467) (lf 127005875298467)) (node (lf 5033730115) (lf 131956831289446) (lf 5033730115) (lf 5033730115)) (lf 121510733439131)) (node (node (lf 47830433718291) (lf 974947) (lf 47830433718291) (lf 47830433718291)) (node (lf 4094009381) (lf 3539327) (lf 4094009381) (lf 4094009381)) (lf 15637979273) (lf 123710025162911)) (node (node (lf 10404368998033204142098) (lf 3350935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550824083) (lf 16107233392) (lf 12550824083) (lf 12550824083)) (lf 14966989007) (lf 107598678076773038304280612)) (node (node (lf 87046200935750735069642768) (lf 3162411) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 94905178124557991190806554) (lf 102266795671606) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 972894631594852500) (lf 16712016041)))) (node (node (node (node (lf 1597573) (lf 131407411962027) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 3359035) (lf 12013838499) (lf 12013838499)) (node (lf 12685107373) (lf 16644522042) (lf 12685107373) (lf 12685107373)) (lf 999917878962176150)) (node (node (lf 1187857) (lf 140203907735759) (lf 1187857) (lf 1187857)) (node (lf 97318121824421) (lf 3424613) (lf 97318121824421) (lf 97318121824421)) (lf 11953868503918561476612) (lf 123709890977997)) (node (node (lf 7895918115861830975622) (lf 7986667575) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228243495) (lf 14630821978) (lf 4228243495) (lf 4228243495)) (lf 129207314784459) (lf 53332555735073)) (node (node (lf 2214830101) (lf 3293455) (lf 2214830101) (lf 2214830101)) (node (lf 93694038668630720082395158) (lf 14630920282) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16174948557) (lf 1892455))) (node (node (node (lf 1613957) (lf 13429720636300764741676) (lf 1613957) (lf 1613957)) (node (lf 125905424130211) (lf 3547567) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523341871) (lf 126458199326806) (lf 8523341871) (lf 8523341871)) (lf 123709622509721)) (node (node (lf 82814444134824463330082835) (lf 62129856946257) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 58827026571307) (lf 3178861) (lf 58827026571307) (lf 58827026571307)) (lf 56630687883331) (lf 8265136760400524181660)) (node (node (lf 84628054252200188107210760) (lf 16980345020) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3288719401) (lf 17046741118) (lf 3288719401) (lf 3288719401)) (lf 6241755205) (lf 1013430876934635680)) (node (node (lf 8117414157133615939732) (lf 3162395) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515577) (lf 17046839422) (lf 1515577) (lf 1515577)) (lf 14295916691) (lf 1071984270166999206))) (node (node (node (lf 630801) (lf 139104127590605) (lf 630801) (lf 630801)) (node (lf 56628540137507) (lf 3211601) (lf 56628540137507) (lf 56628540137507)) (node (lf 1144019321196232862) (lf 128657893703776) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 51133398212635)) (node (node (lf 10182981046450943836164) (lf 1085498367919587536) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 129205167022243) (lf 3539315) (lf 129205167022243) (lf 129205167022243)) (lf 14564253893) (lf 69825364451415)) (node (node (lf 7969822190145161576584) (lf 70927023743073) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3691405331) (lf 14362402902) (lf 3691405331) (lf 3691405331)) (lf 5436465227) (lf 15504007363)) (node (node (lf 12819095703) (lf 3309861) (lf 12819095703) (lf 12819095703)) (node (lf 1116994424628641944) (lf 102265856147496) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 102762974726248130400518164) (lf 16712016103))) (node (node (node (lf 253969) (lf 69826572574799) (lf 253969) (lf 253969)) (node (lf 8486322021408760414342) (lf 3359067) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6644392003) (lf 131957099724906) (lf 6644392003) (lf 6644392003)) (lf 122610245001371)) (node (node (lf 30238650327059) (lf 1007699) (lf 30238650327059) (lf 30238650327059)) (node (lf 11611234469) (lf 1187845) (lf 11611234469) (lf 11611234469)) (lf 1044949476048404616) (lf 140202699612375)) (node (node (lf 102814874558611) (lf 3514795) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685041829) (lf 2064519) (lf 12685041829) (lf 12685041829)) (lf 16040714443) (lf 107598678076773038304034852)) (node (node (lf 725166411895472272) (lf 3457325) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 103916399648939) (lf 123157516910646) (lf 103916399648939) (lf 103916399648939)) (lf 52232775721031) (lf 61030211084331)))) (node (node (node (node (lf 1335443) (lf 1071986469458690218) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 3506491) (lf 15235080355) (lf 15235080355)) (node (lf 139100906021021) (lf 119860995244116) (lf 139100906021021) (lf 139100906021021)) (lf 1777753)) (node (node (lf 663569) (lf 131407411994799) (lf 663569) (lf 663569)) (node (lf 101716705222821) (lf 3359079) (lf 101716705222821) (lf 101716705222821)) (lf 15369543875) (lf 139103053766869)) (node (node (lf 1253401) (lf 16711876792) (lf 1253401) (lf 1253401)) (node (lf 11879702699) (lf 15301910628) (lf 11879702699) (lf 11879702699)) (lf 129207314768067) (lf 106390194929471084095537184)) (node (node (lf 6241624093) (lf 3522835) (lf 6241624093) (lf 6241624093)) (node (lf 93696104730989123407757334) (lf 15302008932) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 5839167571) (lf 108202919607636519910162470))) (node (node (node (lf 581639) (lf 132507057873101) (lf 581639) (lf 581639)) (node (lf 11611218085) (lf 3342661) (lf 11611218085) (lf 11611218085)) (node (lf 69823216672815) (lf 16913186902) (lf 69823216672815) (lf 69823216672815)) (lf 15101272277)) (node (node (lf 14161191059) (lf 62129722695761) (lf 14161191059) (lf 14161191059)) (node (lf 58827831894059) (lf 3375473) (lf 58827831894059) (lf 58827831894059)) (lf 13893165251) (lf 9298167940976408625308)) (node (node (lf 101715631349911) (lf 69826975227967) (lf 101715631349911) (lf 101715631349911)) (node (lf 7583703085) (lf 1187975) (lf 7583703085) (lf 7583703085)) (lf 14027432139) (lf 6778806339)) (node (node (lf 6375612447) (lf 3490077) (lf 6375612447) (lf 6375612447)) (node (lf 3825541145) (lf 116558433779736) (lf 3825541145) (lf 3825541145)) (lf 14698569923) (lf 1908841))) (node (node (node (lf 630829) (lf 8855504637150434525356) (lf 630829) (lf 630829)) (node (lf 88859811120685952352403462) (lf 3391829) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11806195463340117327904) (lf 139653010145376) (lf 11806195463340117327904) (lf 11806195463340117327904)) (lf 104576584825608357357961242)) (node (node (lf 117108525670547) (lf 1085498367650955440) (lf 117108525670547) (lf 117108525670547)) (node (lf 1053944579064422562) (lf 3219847) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15638077639) (lf 69825364418639)) (node (node (lf 50029859676187) (lf 3162371) (lf 50029859676187) (lf 50029859676187)) (node (lf 1499315) (lf 15033491552) (lf 1499315) (lf 1499315)) (lf 5302214727) (lf 8634112179769926238370)) (node (node (lf 1318945) (lf 3227943) (lf 1318945) (lf 1318945)) (node (lf 34638710399003) (lf 123156577386536) (lf 34638710399003) (lf 34638710399003)) (lf 121510330785989) (lf 16175145189))) (node (node (node (lf 647215) (lf 61030076833839) (lf 647215) (lf 647215)) (node (lf 26940786663461) (lf 3490139) (lf 26940786663461) (lf 26940786663461)) (node (lf 15235326147) (lf 16644964464) (lf 15235326147) (lf 15235326147)) (lf 999920078253801626)) (node (node (lf 84023517546408279781031942) (lf 679987) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685025453) (lf 10201636888) (lf 12685025453) (lf 12685025453)) (lf 1663051) (lf 140202699579599)) (node (node (lf 120407194820755) (lf 3211529) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416491669) (lf 10201735192) (lf 12416491669) (lf 12416491669)) (lf 8781650092566125297862) (lf 130307497681093)) (node (node (lf 1335331) (lf 3178801) (lf 1335331) (lf 1335331)) (node (lf 105015911276699) (lf 131953610063926) (lf 105015911276699) (lf 105015911276699)) (lf 103366625961301253300994070) (lf 109412288176133265261609002)))) (node (node (node (node (lf 1089541) (lf 1941613) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 3309887) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 128657088397396) (lf 1564735) (lf 1564735)) (lf 53332287332377)) (node (node (lf 1712273) (lf 140203773452463) (lf 1712273) (lf 1712273)) (node (lf 101716705222793) (lf 3506535) (lf 101716705222793) (lf 101716705222793)) (lf 14295867589) (lf 123709890928845)) (node (node (lf 48930482233367) (lf 8523833435) (lf 48930482233367) (lf 48930482233367)) (node (lf 11745452199) (lf 15704563818) (lf 11745452199) (lf 11745452199)) (lf 1053962173398212802) (lf 123710025212121)) (node (node (lf 12684861595) (lf 3326229) (lf 12684861595) (lf 12684861595)) (node (lf 105015777091735) (lf 15704662122) (lf 105015777091735) (lf 105015777091735)) (lf 6107619411) (lf 128108608643239))) (node (node (node (lf 1630343) (lf 130307900350637) (lf 1630343) (lf 1630343)) (node (lf 8412490009117514285188) (lf 3342663) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551866551) (lf 126458467762266) (lf 140200551866551) (lf 140200551866551)) (lf 14564368537)) (node (node (lf 12013756563) (lf 111225898279995991999184976) (lf 12013756563) (lf 12013756563)) (node (lf 102816082665643) (lf 3482023) (lf 102816082665643) (lf 102816082665643)) (lf 15503843527) (lf 69825498701915)) (node (node (lf 101715094446217) (lf 115457138711704186097745982) (lf 101715094446217) (lf 101715094446217)) (node (lf 132503030833321) (lf 11275395112) (lf 132503030833321) (lf 132503030833321)) (lf 14027432133) (lf 6913024035)) (node (node (lf 86441664369572614550798358) (lf 3178785) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16711622839) (lf 125354526933016) (lf 16711622839) (lf 16711622839)) (lf 51133264076869) (lf 62129454227497))) (node (node (node (lf 1679505) (lf 1957999) (lf 1679505) (lf 1679505)) (node (lf 127005338443943) (lf 3539285) (lf 127005338443943) (lf 127005338443943)) (node (lf 11806492702015035408416) (lf 16644866148) (lf 11806492702015035408416) (lf 11806492702015035408416)) (lf 122610379350227)) (node (node (lf 14295474325) (lf 958563) (lf 14295474325) (lf 14295474325)) (node (lf 4094009387) (lf 3408255) (lf 4094009387) (lf 4094009387)) (lf 14564335813) (lf 140202833862875)) (node (node (lf 50029859659795) (lf 3227907) (lf 50029859659795) (lf 50029859659795)) (node (lf 12550856883) (lf 15436144742) (lf 12550856883) (lf 12550856883)) (lf 7449731143) (lf 59930430971941)) (node (node (lf 2214830105) (lf 3424553) (lf 2214830105) (lf 2214830105)) (node (lf 34638576115739) (lf 131952670539816) (lf 34638576115739) (lf 34638576115739)) (lf 119311307415701) (lf 15638241449))) (node (node (node (lf 1695889) (lf 69826438291503) (lf 1695889) (lf 1695889)) (node (lf 26940786647049) (lf 3408225) (lf 26940786647049) (lf 26940786647049)) (node (lf 14161633475) (lf 17047683198) (lf 14161633475) (lf 14161633475)) (lf 53332555817045)) (node (node (lf 100615985504407) (lf 1728691) (lf 100615985504407) (lf 100615985504407)) (node (lf 15906349229) (lf 12214902838) (lf 15906349229) (lf 15906349229)) (lf 58829979607107) (lf 9371954918370892693662)) (node (node (lf 981871590655615122) (lf 3244301) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101167016476820) (lf 12215001142) (lf 101167016476820) (lf 101167016476820)) (lf 12396644407632502292496) (lf 130307766132901)) (node (node (lf 2886000675) (lf 3277107) (lf 2886000675) (lf 2886000675)) (node (lf 855787295844221082) (lf 116560715481146) (lf 855787295844221082) (lf 855787295844221082)) (lf 103367511432038389123694614) (lf 109412288176132714901618730))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 130307900334251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 87650737709102135901454371) (lf 3506487) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4094124077) (lf 126456320278586) (lf 4094124077) (lf 4094124077)) (lf 122609976631447)) (node (node (lf 1695903) (lf 140203907735783) (lf 1695903) (lf 1695903)) (node (lf 89464347826474012186542088) (lf 3539297) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55530505150531) (lf 53332555767885)) (node (node (lf 118209782145171) (lf 8523800631) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228259887) (lf 14362001413) (lf 4228259887) (lf 4228259887)) (lf 129206509478091) (lf 70925010329689)) (node (node (lf 1946378261) (lf 3211535) (lf 1946378261) (lf 1946378261)) (node (lf 31339772698647) (lf 14362001425) (lf 31339772698647) (lf 31339772698647)) (lf 16174948559) (lf 1044961022799544484))) (node (node (node (lf 1122437) (lf 59930565189677) (lf 1122437) (lf 1122437)) (node (lf 10773348923200854310916) (lf 3473729) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228309039) (lf 119861129461846) (lf 4228309039) (lf 4228309039)) (lf 119311441764505)) (node (node (lf 1812127763) (lf 9372026984762097385646) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034123400) (lf 3457387) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1630279) (lf 139103053717709)) (node (node (lf 84628054144109948558278664) (lf 139104127525053) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16040583343) (lf 2064389) (lf 16040583343) (lf 16040583343)) (lf 5436448837) (lf 1013431976714764448)) (node (node (lf 12684861589) (lf 3473689) (lf 12684861589) (lf 12684861589)) (node (lf 828762948696850582) (lf 2064401) (lf 828762948696850582) (lf 828762948696850582)) (lf 14430150867) (lf 127008828350631))) (node (node (node (lf 6198790635083801870468) (lf 132507057823917) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628003282983) (lf 3342667) (lf 56628003282983) (lf 56628003282983)) (node (lf 860289795624386718) (lf 139652607492186) (lf 860289795624386718) (lf 860289795624386718)) (lf 16711884953)) (node (node (lf 46731190509587) (lf 111225898279994892218925104) (lf 46731190509587) (lf 46731190509587)) (node (lf 102816082649251) (lf 3424627) (lf 102816082649251) (lf 102816082649251)) (lf 127008023109831) (lf 69825498701903)) (node (node (lf 7969714099905612644488) (lf 17114710206) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1466419) (lf 14227767303) (lf 1466419) (lf 1466419)) (lf 15906611405) (lf 15369789635)) (node (node (lf 10671579287) (lf 3178789) (lf 10671579287) (lf 10671579287)) (node (lf 16711622825) (lf 16912678936) (lf 16711622825) (lf 16711622825)) (lf 102762974726248130400632852) (lf 136905372803303))) (node (node (node (lf 1679517) (lf 69826572574823) (lf 1679517) (lf 1679517)) (node (lf 127005875364007) (lf 3490135) (lf 127005875364007) (lf 127005875364007)) (node (lf 6644342851) (lf 16644882534) (lf 6644342851) (lf 6644342851)) (lf 121510733373595)) (node (node (lf 30238650343447) (lf 974931) (lf 30238650343447) (lf 30238650343447)) (node (lf 7315365933) (lf 1105925) (lf 7315365933) (lf 7315365933)) (lf 15638143185) (lf 140202833862863)) (node (node (lf 87421711769747) (lf 3416479) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685090995) (lf 2031623) (lf 12685090995) (lf 12685090995)) (lf 16040730831) (lf 107598382910851810972958756)) (node (node (lf 123705863954589) (lf 3195179) (lf 123705863954589) (lf 123705863954589)) (node (lf 105016045559987) (lf 116560447045686) (lf 105016045559987) (lf 105016045559987)) (lf 990909030104334484) (lf 9150666052579048063144)))) (node (node (node (node (lf 1204359) (lf 131407411765419) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 3391803) (lf 15235063971) (lf 15235063971)) (node (lf 12685107357) (lf 16912957498) (lf 12685107357) (lf 12685107357)) (lf 972895731106496662)) (node (node (lf 139273) (lf 140203907735727) (lf 139273) (lf 139273)) (node (lf 101716168335525) (lf 3457381) (lf 101716168335525) (lf 101716168335525)) (lf 11953940561512599404548) (lf 139103322218715)) (node (node (lf 7896026202252887867526) (lf 136904835801273) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7449468967) (lf 15033171973) (lf 7449468967) (lf 7449468967)) (lf 120410416439491) (lf 53332287299617)) (node (node (lf 4093911069) (lf 3326223) (lf 4093911069) (lf 4093911069)) (node (lf 93696104730989123407855654) (lf 15033171985) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 16175079633) (lf 57731273252903))) (node (node (node (lf 73735) (lf 13429734148748914294828) (lf 73735) (lf 73735)) (node (lf 11611185315) (lf 3178821) (lf 11611185315) (lf 11611185315)) (node (lf 8523341855) (lf 128657222615126) (lf 8523341855) (lf 8523341855)) (lf 16711885015)) (node (node (lf 10134659219) (lf 62129856946225) (lf 10134659219) (lf 10134659219)) (node (lf 32438613270563) (lf 3309933) (lf 32438613270563) (lf 32438613270563)) (lf 56630687948871) (lf 9298167940976811344028)) (node (node (lf 84628054252200188107194376) (lf 139104060407996) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 7583703087) (lf 139271) (lf 7583703087) (lf 7583703087)) (lf 7315497029) (lf 1859683)) (node (node (lf 1302559) (lf 3244315) (lf 1302559) (lf 1302559)) (node (lf 3825655849) (lf 92369177608216) (lf 3825655849) (lf 3825655849)) (lf 14698602707) (lf 1044962122311188646))) (node (node (node (lf 368645) (lf 139104127590573) (lf 368645) (lf 368645)) (node (lf 56628540203047) (lf 3244369) (lf 56628540203047) (lf 56628540203047)) (node (lf 1144019320927797406) (lf 131956428636256) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 52232909840411)) (node (node (lf 10268876947) (lf 1085498367919587504) (lf 10268876947) (lf 10268876947)) (node (lf 837765199746654370) (lf 3252619) (lf 837765199746654370) (lf 837765199746654370)) (lf 15637995717) (lf 52232909938719)) (node (node (lf 7969822190145161560200) (lf 8658083953) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840803) (lf 14630469639) (lf 3959840803) (lf 3959840803)) (lf 5436465223) (lf 15504007331)) (node (node (lf 14966579351) (lf 3326245) (lf 14966579351) (lf 14966579351)) (node (lf 1531963) (lf 116559507521576) (lf 1531963) (lf 1531963)) (lf 121510599237843) (lf 136904835915945))) (node (node (node (lf 385041) (lf 69826572574767) (lf 385041) (lf 385041)) (node (lf 8486322024707362447494) (lf 3391835) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13356277955) (lf 16644915306) (lf 13356277955) (lf 13356277955)) (lf 120410684874907)) (node (node (lf 47830836371475) (lf 1007667) (lf 47830836371475) (lf 47830836371475)) (node (lf 12684992683) (lf 1089553) (lf 12684992683) (lf 12684992683)) (lf 1044953874094915720) (lf 122610245099679)) (node (node (lf 120407060603027) (lf 3547567) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685041813) (lf 17046683655) (lf 12685041813) (lf 12685041813)) (lf 14966972615) (lf 130307766132963)) (node (node (lf 1008894837821505680) (lf 3440943) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 103916399648923) (lf 125356540198966) (lf 103916399648923) (lf 103916399648923)) (lf 52232775720983) (lf 59930564976683)))) (node (node (node (node (lf 1597587) (lf 1071986469458493610) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 3522875) (lf 12013887651) (lf 12013887651)) (node (lf 16980091053) (lf 123159530176596) (lf 16980091053) (lf 16980091053)) (lf 53332287348821)) (node (node (lf 1187977) (lf 140203773485263) (lf 1187977) (lf 1187977)) (node (lf 97318121808009) (lf 3408231) (lf 97318121808009) (lf 97318121808009)) (lf 117111747289283) (lf 121510733455517)) (node (node (lf 18143619768341) (lf 136904768684216) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702695) (lf 15435874309) (lf 11879702695) (lf 11879702695)) (lf 981897982156300482) (lf 106390194929471084095471648)) (node (node (lf 85837127663781805736280084) (lf 3178773) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 93696104730988573316399126) (lf 15435874321) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6107603027) (lf 108203214755541699262988326))) (node (node (node (lf 1122439) (lf 132507057873069) (lf 1122439) (lf 1122439)) (node (lf 125905692598437) (lf 3162439) (lf 125905692598437) (lf 125905692598437)) (node (lf 96114251522628260181950494) (lf 139652339056726) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 136904298930389)) (node (node (lf 10403111059) (lf 62129722695729) (lf 10403111059) (lf 10403111059)) (node (lf 58827831861283) (lf 3408241) (lf 58827831861283) (lf 58827831861283)) (lf 14430036163) (lf 1826911)) (node (node (lf 101715094462601) (lf 115457138711704186634747998) (lf 101715094462601) (lf 101715094462601)) (node (lf 7583703081) (lf 10200743943) (lf 7583703081) (lf 7583703081)) (lf 13758980293) (lf 6778806307)) (node (node (lf 2080595991) (lf 3359007) (lf 2080595991) (lf 2080595991)) (node (lf 1405154423445192728) (lf 117657945423896) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 14698569875) (lf 62129454243941))) (node (node (node (lf 9887797121271134814212) (lf 9298240007368015970476) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100616656707747) (lf 3424597) (lf 100616656707747) (lf 100616656707747)) (node (lf 11806492702015303909424) (lf 126459138850916) (lf 11806492702015303909424) (lf 11806492702015303909424)) (lf 104576584825608357357895706)) (node (node (lf 14295408787) (lf 1085497268139327664) (lf 14295408787) (lf 14295408787)) (node (lf 1417261) (lf 3416479) (lf 1417261) (lf 1417261)) (lf 15638143175) (lf 69825364418591)) (node (node (lf 32437539397651) (lf 3187075) (lf 32437539397651) (lf 32437539397651)) (node (lf 1532083) (lf 15301640199) (lf 1532083) (lf 1532083)) (lf 6375989323) (lf 1876069)) (node (node (lf 2214846489) (lf 3309863) (lf 2214846489) (lf 2214846489)) (node (lf 33539064487979) (lf 125355600674856) (lf 33539064487979) (lf 33539064487979)) (lf 121510330785941) (lf 132506789388457))) (node (node (node (lf 9961593105864873607174) (lf 69826438324303) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 31338833174565) (lf 3539291) (lf 31338833174565) (lf 31338833174565)) (node (lf 13624729795) (lf 16913399920) (lf 13624729795) (lf 13624729795)) (lf 990912328639266970)) (node (node (lf 87421443301523) (lf 111830139851395718072385586) (lf 87421443301523) (lf 87421443301523)) (node (lf 15906250925) (lf 11274616837) (lf 15906250925) (lf 15906250925)) (lf 50033081294923) (lf 140202699579551)) (node (node (lf 120409073901723) (lf 3227913) (lf 120409073901723) (lf 120409073901723)) (node (lf 12684927125) (lf 11274616849) (lf 12684927125) (lf 12684927125)) (lf 1712209) (lf 130307497681061)) (node (node (lf 2617548835) (lf 3211569) (lf 2617548835) (lf 2617548835)) (node (lf 105015911211163) (lf 16644489270) (lf 105015911211163) (lf 105015911211163)) (lf 103367511432038939215151126) (lf 109411845445267746617638954)))) (node (node (node (node (lf 73733) (lf 62129722712165) (lf 73733) (lf 73733)) (node (lf 55528088969251) (lf 3350935) (lf 55528088969251) (lf 55528088969251)) (node (lf 4228341815) (lf 131955623329876) (lf 4228341815) (lf 4228341815)) (lf 1549287205854937112)) (node (node (lf 1204243) (lf 9372026984762366017742) (lf 1204243) (lf 1204243)) (node (lf 6789194545579406164104) (lf 3539303) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15369609413) (lf 139103322218709)) (node (node (lf 48932092846103) (lf 8523833403) (lf 48932092846103) (lf 48932092846103)) (node (lf 12819226795) (lf 16107044869) (lf 12819226795) (lf 12819226795)) (lf 1679437) (lf 123710025212113)) (node (node (lf 14832345243) (lf 3277079) (lf 14832345243) (lf 14832345243)) (node (lf 101717107859607) (lf 16107044881) (lf 101717107859607) (lf 101717107859607)) (lf 5839151171) (lf 131407277777095))) (node (node (node (lf 1122313) (lf 139104127639757) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 3162443) (lf 1368103) (lf 1368103)) (node (lf 140200551866543) (lf 128657491050586) (lf 140200551866543) (lf 140200551866543)) (lf 136903762026649)) (node (node (lf 14161240211) (lf 111225898279995991999184944) (lf 14161240211) (lf 14161240211)) (node (lf 129204361732267) (lf 3506545) (lf 129204361732267) (lf 129204361732267)) (lf 15503909063) (lf 53332690034719)) (node (node (lf 119307280490633) (lf 115457138711701987074490430) (lf 119307280490633) (lf 119307280490633)) (node (lf 797232803100295312) (lf 12214255623) (lf 797232803100295312) (lf 797232803100295312)) (lf 14832771277) (lf 7181459523)) (node (node (lf 10805829787) (lf 3211553) (lf 10805829787) (lf 10805829787)) (node (lf 101717107875993) (lf 126454038577176) (lf 101717107875993) (lf 101717107875993)) (lf 48933972254741) (lf 132506789404901))) (node (node (node (lf 1286277) (lf 62129856929895) (lf 1286277) (lf 1286277)) (node (lf 127005875314855) (lf 3359063) (lf 127005875314855) (lf 127005875314855)) (node (lf 11806492700915523780640) (lf 16913301604) (lf 11806492700915523780640) (lf 11806492700915523780640)) (lf 122610379350219)) (node (node (lf 7822122132367603810436) (lf 958547) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7315234859) (lf 3441023) (lf 7315234859) (lf 7315234859)) (lf 15638077637) (lf 123710025195679)) (node (node (lf 50031738740763) (lf 3260675) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282388643) (lf 15704342535) (lf 12282388643) (lf 12282388643)) (lf 7449862223) (lf 59930162274341)) (node (node (lf 53328528777241) (lf 3457321) (lf 53328528777241) (lf 53328528777241)) (node (lf 94905178124558541550665770) (lf 16644374568) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 121510330671253) (lf 16712081641))) (node (node (node (lf 1302663) (lf 132507192090855) (lf 1302663) (lf 1302663)) (node (lf 57727649128457) (lf 3440993) (lf 57727649128457) (lf 57727649128457)) (node (lf 15235375299) (lf 17047715966) (lf 15235375299) (lf 15235375299)) (lf 53332555817037)) (node (node (lf 118208171548823) (lf 15168323762) (lf 118208171548823) (lf 118208171548823)) (node (lf 8707709976289488486564) (lf 12482723845) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12175256455500821782594) (lf 9371950412022486253726)) (node (node (lf 981886983952629915) (lf 3260685) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103366039732372) (lf 12482723857) (lf 103366039732372) (lf 103366039732372)) (lf 12396716465226540220432) (lf 128108474179749)) (node (node (lf 3422871587) (lf 3359031) (lf 3422871587) (lf 3422871587)) (node (lf 855787295844155546) (lf 117660227125306) (lf 855787295844155546) (lf 855787295844155546)) (lf 119311441748167) (lf 131407546245347))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x35861aa83b9074d296e4b68a5a9abf189448a4d5d894e183a6adc5c91ab32a3c55e8a589aaf2b5c52a4d558c5e245a6a9c3c7122d354631589109a9f08e41504d4d95b62b626a5c6ed0c25352639887689a8f18dc4884d4586c20d7c00d49d5959e27526a1c7b51a7128364b88a0c9a8312fc6944d3f8f82244269ec839125534ee31d89109a7318bc4884d37895e17cc2af87909a6b298c5688ade9a6712fc3d74a3b959e28ea698c63b1a5f1f644884d2d9212167436584af0be534ae33d86529a53169c311860e9a4f221c46a4d2586aa0ef41d34d238f8e2442690c4bf0f9a18bc3d788f90c1d347e56d8a949a3b150c0354d1b8e621d9268cc6451229345e490859711ed337629c8cdc9a2b169c312860c9a270c0c15c4d118f0e1e142a2884700d5341e2b88d069a1f22742b8808a9a1b0b3440d4d0b8e66207c3fa4d0984b21f3c3d74aa195b62a82683c327011534163a7801a9a071ccc3fe4d01858e100a67fc85f189533f629d8676901f314c4078cfb882224b267cc28319ef2a5456d89d899e70eac1d183c30219337629d892899a323f41f78672901f203c626891b18aa314c4908c3917222d5458886990d3601ac2098cdd19e62524668866119eb0af41ff4cf3888210fc0454cdd99ba0d945aa8b1106c6006c47e880f189a248461c891b18aa1bc4287867907ea252266ec80f189a314c4908c390d322e44588869b00d6104c66e83fb19e30bc44954cdd901e3134629892118721a645c88b110d3601ac209891b18aa2d54220843d087e022c5f68cd119b933be3a788fe99db1d2447f4ceb911a251266ec41d18a6248461c869917222c4434d806b123631544a2885d113622346258c4f1256213c17d8c490f6e33ac66e8c5099d70eb41bc4cdd99ba09246738bd499d303cc0788cbe99cf1f9466fc3c71225337647788eb11c633661c7879319af2814669cabd153532fe126824f1937326c0034cb98ada2512649c0c30b8d203e649880f18a932d622086f71295324e6298c93196a0b2c16682c517222d54588891d197230e428a85130a1a32ec00d808b00d605e41b2869b197d203e65a8c93101e0b2c5c88b5519a61104045856b1289334e65a8c93101e251a65fc3fd03a219ca65ec1790ce5324e65a82cb059a0b145c88b551622334c65e88f911fa324c65d8c39123a31546298cd7102620746538839106631246278cbf07fa110421e808b17da337400d80b5083a247462a881d189230a44a2856f19b2337c6284ce392d62a3a66fcc491622337c3f2823d06fd337620e8c2911fa23e447588db08f224b40d48c5119b2337c66e88ef11c62a244b889ff0fca338c5ea8bbb075e3396075839099c723bc47186470f9a1f9448a8c4b17aa0eb4670c249071d337e47788e31222244c1d68cdf151225c44ff839101d6191c5dd4cdf91d6236c66ec765043a0dfa66dcccd14bd33663da87b70f56312a65fcb1116aa32d41668cbd1976314c47c8cd710262e446538cd3017e05a465f4cbd98a6334c4968cbd17222c440cf8ca719a624aa66bccb519a633646294cd5900e23fa65eccd3196a0b341628cbd1872247462a8c5319ae335466cc8031255335e403892a99ab251c1f988fe997b2e445aa8b110cee314c65e869b00d5334e2088c5299a31bcc378808a999f1d2c47f4ccd92e2294a663c7b5122132f634c8677197716dc2da801a996b2e445888cb5197623e447d8401197a331c62a891d18a630e420a84130cee332634c806a998f32f465a8cbb11f610042018b9116aa2c442208987199a205a65eccb5197623ec200840317222d545888cb918aa110421f808b0a0e331a65dccb517222d545888cbb18aa33244c3881b199e10041ff836306ca32f400d4ccf96aa2e4465d8c551992261c40a8b111999332665d8c55196a2e445aa8b1108820ffc201836306ca006c6648819199b314c665c415194d33265c88b110a16331e6298415082601aa65dccb517222d54588891d18a630e465d851519721004662c36306ca006a65ccc53082a32e265dc819194e105434d840111fa19da65bc81510360bf429d806a996b32dc0ce8b91162232d465d4cb797222c4465b816d18a6330e653892a998318c43074cb796222d5465b836307ea006c6608c39197e24740e5894918a933065c88b1102e232d46574cb796222d546568b9107f6072465b8815103614ec65e801b197e05c4289806b01160bec191821a997f05f40cf892d18a532f65c88b550a2a144461c808b123a10fc62a4cb783922e445aa8b11064e022c44b856d18aa32dc48e8c53187205c46534cbb98a632dc5c88b11033a104c03585391252314a65ccb91162224746298c39082614340354cb797222d545888819102e1d443a9801b02f205cc61c891d18aa261e44c8897011525ee4c3895b80ae256c4bd4cb5994e314a659c85f0f2532c64aa8006995f1d4428a8818995b1d443a9801a9957001c02b895515a625e2654cadb13fd329e420883f00d5329647d8c8c9947241c2188938994312fc3054c9f92121e4264ec4b50a1e120264dc07712b22b544c34c99930e01da64bc47508e2204a64ac3bf0299324e2d885b30035324612c87ae991f04043074c8d84be1eba645c0d70bc93226115837c990f036c2f24c8598ba319c3db8c7499073084619861718a132060bd800900d5) (ReplayFast.packedGroup 6 0xa8c15484ed0782396272fc21d1cbd398e3fe87f50a4a13fa730c1db0852117272fc09b012e2e943f08e5d878e0aa272dc3c71749396613880190991349e04e809b1a4d395e3e887aa9cab25e402b4e538d6e1af43388b8c9ab7356c3b14e518be61724253848309d932c64ab8cb09c9f235c5d04d958b5e3652726c8ff08fa38d433189289c970ac415b86550ca6056c0b084fd09f232aa724c94f084a24f251fcad3147d391e238853709490e7e104839f06f939162d486729c8724b449586a91b893906398873318ce21fc6374e3f8172042a71ec25f054d38ee2a0853d0f0538e644582630f5938de45584bf190938d666e85169c2b131c70a48598a8e01ac35288589c67006426287ab0f5e222c1344e318c5e19046144e2f8a861292716c88b11a938ae61587b7185938a65d0894d1759389e3a187869c4b30dc3128c2499931a6c6644e23897a1eaa710c8f90bc935d63138d749c3f1f243d64e1d892a1e1a70dc91d1bc1386625d860e9c2f095c1d34e1591121eaa709c6b90e29384625387b29c1f221c3d64e0d883e08fc1c74e0b8862378a704c2f900d5381e21589389c0b1cbc11f87ac9c070f244894e018e961eaa6ffc23f074d37f632389169b071ed43ec87cd1b05373e6e78b229bf722044a24df5903a230a6f7c7d9122d379e3618de1920e3766215893a9b9f04745798dcd8c8e36ca6e4cd350be5370e5688a6299b7336c2f94dbf95b6297a6dac647122936ce1e489149b5f0f2448b4da585f20df26d1cd1f1511360e6c18b16823b04745914d839a922c4a50ccad5143135e63a288fe8aa715442a9498f8bbe0dfa4b2c07712ca263a459c93f08ba22cc38c411d9bb204724efcb1f126d047608e80e113be03ac57d8de703c636845874d438b3a1ae432a49df823a03845838d431af2277a6bfc1790cf1277e4ef8b0f0c5635fc595891d161616bc6d949df8c5e008400f89df03c604ba4efc9a712d6277a6a1cb071a8635e631783ad122935ae6e785c49ac7295456b8a7c9a872c1c3178b07023a03840128021003e35ac5818d43083a35e45958d7f161e078c09789a312ce29542e2867d1ac62c2a6bcc0e1023a2c1c6a1842b1b0a2bea6a1cd6b1606350c5958d7f161e35e44a98dc29aff2bb457386e30c2225244a28d070386360a6bcc0250042007c0f1812f134626944b3896914aa28942e284590cf610144968b269ad7008400f891513be25ac4d3812f03c62c3c6b58b2b1a8610ac6bc49df9222277c6c28da51afe2bea6a1c9111b7e350a6bcc3bd15f5350e48887cd0fca361458b8af715f6240c1248dae99ef240c43d893687130ef448b411d9b9a2c8c0708b07023a37d458b88db023e1854011801f1222361467b87b50fca1f6457d8af716260e241438de11a9133de6c28dc915f5278e0bc8402823b0474591498792de278a08ec11d130e2bea4eecad113b92c7e6a68a88930f18546c2438b83a20c8c226428587821f9448b411d960e18540708aed15ce047420e8389071610ac5958d791292251c58b86e30dee1bd4587808b130e18744478b1b16062c7c39c8d29094e24441428dee823b047c08e861501c233dc5958db51af2368c58b8b031216187458789110dc61f7c3ec87e50c222c7c5898af7094e1cc41424cf78c2a24446df811f01c235fc48386151b5d0a16011801f1a860cdc1428cf70f2d37e630a89109bef1b1c49f4df58c2a35e425f8b2b0c1e24742d78b0a9b9335b457b88ef11c609241c789ff12e227646e44d49804a008c6a44df389421e0a6e2c8491b8937c61ae83fc9bdf1f9457b4ded90ce37ae39887908edb1cc43cb47678ece23743b64dd9875a0ed46ec4de78042007c09789a712d6277c6f34de984be1eb26f3cd25077a08fc6d289129bcb0d7421e83fc9bc71b0c482893a9b9b03ac6e68afa9bc3371c4ed4ddf8dea377644d89449bb712fc3d54dd99aca2bda6ebc9371bab353453d4dd38646022a6e8c62f1b09373e52b871b12d229fa666cccd15b1373630a8d851645372e3e989108aa7154c49b4dc992223696011801f0f6a1f946d24db38db218326bfc62f1b6535e630a8d7f0c2a35e26e3cad715153716425806a93532a144d44d7f960618746bf8b0e9b5f245448887b50fbe1f346d78b1f162e219c49c4da396461854011801f1ad6244458787b50fbe1f9458f8af712a60a1c19b89df1b4611726e1cb1f1b831f7c4884dbf929e1f7c58f4daf8046007c56c897113b20a1c6d74dbd90e21e626ddc49d0bc136e64ff8db795b628826dac6151b67244411f8d211b6526b656989ac9b672c5c3f2824915ed36c60e8844e8b9b24ec2af89388b8b171446f85cc9b5f0f1c57b4dad8a2a19da6d5c7c704d536a620883fc9b4f0ddc3c44da5850e2bda6d1c96b144d366e01280211b3536861de8d9f8c8224526cec0e11b31366e2ca85c89b330d541de83a49b2f25ac4ef4d958dd6144c33c4d938dc625226c8c4970bc1363e427806a9b1b221c4a34d8b898a184a6c4c7430f821eaa6c3c62b1b0b0ef448a4d838c561b8c395861109aa24426c0c625122135fe3718d7d897e18426bdc7c1122d35e62d38d77897e183a6bac5a70c1d35ce3e78cde9ae31f946aa4d6f92ce2a5a6b6c7e5122135ae2d386210dc618326b4c85d0f59359e1e08d64994b12e46524d658fca244a6b1c6ed1291)) (q (ReplayFast.packedGroup 6 0x259c5628aa314be25c45448a530b86120c3c48b950e66345c3fa834f0eb6209c4ab4ee58c32165476f8ee3921a2e94770c3bd16f93b7e2fb80eb16fa3b766c28ba49db701e402c80bf02f93b6648a8ba49daf03ac2fb4ed580f22cd405d810c9da736cc5d24ed19d962e92767ca53121a03ac4b88a5f0bed3b3600c80150cba017402c86ad0dc616e2765c07b00f210446c284469d93027404d88811066234a763c6411d8a2e42738cb9d0e66046c75b89790eca2a244b88ac3152a3a943ab809d0136025c02e8af11cf2349c46a8b9910ba1e44253863b09da2e1425284730b2a11d473888fe9d8b0f1c5bc89531d870cdc45f4ea59d362eb44828b9d12363adc08d8733013a026c36189df174225e43b28a8912e22b6446a885d1d493ade08d8b9d1d6e2eb448d89050c822e4436189df1d7d3b0633d89289d6f2ea408d8b9d0e663adc3b2881f1d7f1f7c5d04eb78fbe3adc74d4ebd8b2a170a75bc05b0eae017442a89290e02399c54489711586243c0978b9d0e661d5c03e807b00ba016c02c8af10b76165435687cd0fca228c4a28e7106fa197411e8eb1841e23fa728c11b173a1ccc3ab861500ba016c31d8b851d6e39443ef8ba110aa207c3b28a8f12d629647584e519ca23adc31d8b850b2a046c5ce87330eae185404e809b012e017402d89790eca2a24547897112d62a5452c8dab0b9219ec2418ba909da129c49488551cf2349c46a8b9910ba1e4275bc7b51ca23adc3da8ba10f7a3aee66f8b789d73026c04b83c11c793ade693891317321ee41e38b789d6b10444954eb19b5619ec7374e518c822e4431d8b850c2a2e745d6891b120a1b0c7288eb1174238a4759c861126d3ac630a863b170a2eb4482864117221b0c7288b9d1236027404d88d510ba3a82757c5b702f539462ca809d012e2b6456f897112d2294c5318e509bcf25446f34ead8d2a19c24efc733103e21844a689df0ec93aae58f87649d531a545d44ea790ba2512752c91b0d863a82097c12f1d472dd43238ba4825f04bc5d44e918d862eb26d5c5950b8d07660ec8718825f04bc08a87571b562e9402e805b00b22bc4495892d10aa176c06f8015002e02d41ad88ff1cee1d526d5c12f1cfa3a446d5892c9d43254449b4e9f84ca1eca74cc2650f5d3a4e04e80970f6a13b26d5c05d00b236aa748c115025e39f403e807900ba0164578892d0bb6037c00b80b50162146433c8e990df93a3e347892c9cfb19045d24dab8bb61ab2515c5190cf104be5d281150eae2e7404e809b00b22bc45d4812f103a207c5d088d712521f1c2ed80df06de005400b80b50ec31d5447f412f8ec204ba4b7cae508b225564b78a2a8ec32404733412f822a046c5ce8733025e1ed43b28a8912e22a5448787b500f62cd402c8af10c763a4c3f287df0f9a037c5bc8ba117320dbc00a80af10be1e4c1358249074e2df213ec8710f2104be1b9891282372e7410e876112ce268c4ed8a0114462a5c5d28e8f1cfa046c1ab895506f1046e399821d1d22046c3238b7482372de45c08e9f018618bc5c4821d0c2a01ec59a805915e204541da8e9d1d120384075837916fa101469283a5047e107448987b5025e078c08d8b91051218dc19b80df174200546d5412f876a04bc13e84549d3f087404c809706fa0e041a38355080a2df41d7841f07220e3c0708275028a11545ba81e31d122e443158b889cfb3a3c5d2876112ce28041d683bd07922df45ba8e9f1702107c1a48e7d07213a7e5d2876112ce0f245ba83bd16fa0eb44d1821d06ae3a645c480eb1d3a030c4aa837e9d3b185409481e31d3719045c84e998c5e2e9273ec0eb1cf93a5e1a483909d23026c04b829f055208fc3da87e10f9e2e846598b989d1f2e943b08967144608747478ba11d263a445bc83370c8218bc3238b9117122dd44a981e3121a0ed422f8b7d080a3a561de835506f13a467488b7d121a39f2749c62f0f9a2e244848b989d1f3a3c5d24e918136025c1e082a89d1f39e473e4e8d90e21e4a745c85d0f253a261a3835516fa03ac743c41f0721255e73a89570b8e122473d47618ec22e92742c2490f2d3a0e2cc859b19553a061ac8e7f86b6006a73ac733104a122c3b14e4f80b22bc41bc838106b6037a4abc7330ec617142e188251ce91d865628a55043a1d844ab8e4f1cfb18bc5c44e758b3239ea727c615173a393c7334e5f8f8e244a4ffc9ff15b62682727c7331202165473885c901860df24abc3bd16fa18ec3178b85171216544ab4979813a026c40e881f1c9d255e4868b9d0e66185448085c91ce2030c73a837e92ab10445d447619cbe2de410f8223158a295410e8b9d0e6618545988aed011a016457887610c5e2e2431d86410c8e2e145c88b75091612242ca8e7b0b8e1a245d4805712f2255c4aa8007013e037c738837d06fe0ef42088b7d170224341a6892311ed39c61aa8e71121a2df273dcb3115da023406280c9195539e64828909175a2e6473bc7c71a4d39d65d48411170239ce491834911ed39c61a3835711ee248c5c04e6f92522ea272fc21d0136025c72f8b99174a1f3c72e4e6d894e13b24accad512b139ae0f0897b92f601da734c4a70bf1399607583929cbf2e743998e5f1742207c7328901174a399e31d8b849ccb1edc545821d0ec62e9472cc4830f1a027404d809700fa01ec59a862f0fca) (ReplayFast.packedGroup 6 0x28aa656c66502f232b447f43f991fa145465783f90cf132b603e807b166a2bc46828cad11453c7604c8097079218fc78e4f2983c625ac38a8eb39b7e29ea4b8c8ef071d04be5d48971025e01f403c86950d3e1be24b8c9711d662ea2793c8bd1e4b2b64791cadb15693c8645388129e3f0d5c1fe4f1d81b6053a782c98705153ba604c809702023b161e1814c9d6704bc03e80790d2a1a7c37d4971825e25c47598b7d174a18946c24eb392163c124b8ceb300b2017437186ed0d6204bc4b88ba49cb7217c39c879092e318944888ef30c4a24443718b910b4e3c0c7748b990e621d5c48887b5122a0eb45d08db3077a2dd45be81e30492254c19b8e5b128e21743c98a9512e2288455a845f1d8a3c6e202881d1255396e48a83bd00f601e459a805d00b62bc4765844712560d5c42a88ff0ea632b472d8f149e3321744a34f1793ba29fa78ac0d706fd35d60808d749e27036c1e64eb3825e2e943128dc088e73adc47f412f80ba016409784730dc61bb43564473825e11cc7598ba09e231f7c5d24f0f8c6636ca786c833013a026c46b4df1970237c45be4f0792063c167828ba49df3027404d88d49dcf027404d87c711a93ace5d289698fbe34e2239c05d00b23b9c35686610cbe04bc2d78b9108e619ec77c8b7d12d22e924efc91b1d6525a65d6894d11562e1435b809d012e01f403d8b3500ba2bc43178f031732229c481886713be2e747838b950f6e1cc478684a509d6129c3048791153225a456f8937127e247c20e8b8106ba23fc1d283ab0ea60f041354f0d80f6016c00c8751103623fc1ae82ce93bf219c481894d12361ce449b8ad915be25c44b48ab515323c343da87d90fca1e4c5ca8b791202207c4ef8275117d3c3604e809709e2245c25383c10f221eec5bc4f0780f6016c41c8745103223fc1ae835f059d3be65d686b71df22e945d6891f1702246c5ce88ed11d6236c48388ab170a026404b807d00f618bc7818b99114e219c783861d16ea3c2c30483c902993c2e04e809700ba2bc427584f109061ed477b87d9152a2e542528971192e2a24784c81d0ec53c1e7818b990c5e027404b8f0909d613c42418ef71e0e170a784cb3515e2129c30484b7198a23fc656874501822e5406187b70b8e1e44783cd1f14a53be65d28ef91e0b2e64781c09d012e3c0625f87cd0c5e13c277cc94d1df13bfe1e48b751dfb187477dc1e30e293be64838867126e2b7c4b48a99174a34e477bc7b50fb21f945ca8b790e623bd612487929dcf2eb409786b70e3a1b645c68ba5122a24447708ee717313bce3f28b789de3092447b87931adf35bc5624eef929e10ac6f08eed871e3bae56f8a0395a2280a773cd85078e2df45bc8ee71dd31f645ca4ee7849210ac3da891d0e623afc4818867129e24f43c98ee595be3b8e5688a989dc31f344884edf9b0a2df2766cae314b6170a744c833115139fe3a5881292af030c2e546b382020532239c12f00ba016435a86d90d6504be03c807d1d9a1be432f895708e61adc0978ba50dfe0d6448988fb166a2bc426b84e1090239fa37fc647075a2e145c48b910c2e16545ba8ee306aa0d5c5be8b8112d63b74744412f80f201f476686f90cc22e145c48b910c2e11cc2ca86b711fe04bc46c88e112022e945ca87491db20eb41e483c7077a2dd45bc8b7d01d625ac37f8edd94ce2a145034ed98fb2244a097c47300f201f476686f90cc2255c35b867b025d3ade00a80170ea9259e5308ad7158904be47f8b8900f22cd45d28967199e1d0c6828b95025e03044b6891302760ef4088496d8f6a3ada4b3cb8517122e4430b859500fa2cd44b687470992027404d80970c8e1f645ba84ed03c6120c3ba85c311ae29545d0896712a629f438a496d970a2e2430b86471db22dd448787e50fbe078c5bc8ba1076a254c19b871514fa2a0c4b3896d14aa28a46d5845f080a2bb276cc09d012e3b4c76bc47b08ea13b2769c09d012e01f459a805d15e2132425284ec9da31ed43dc8eba9a0b2cd4578874d1a093b3638e8957974a255c48a4cdb8d1e2ea24abcb89170a1adc33d89569537336c6d5496b921a3b5a4abc5951b0a3b8c1e483c716fa2dd45bc80eb0c3217dc52f8a6512e225ac5298a9b12ae244268bc3370511255e3da809d012e1f643e68b951732240439882490b861e5c24184a709d51bfe03d805b07260e44124841d0856107c5cc8bad1702251c201889105a111ce5c4867b00fa01e402e80590cba1acc37f86ad1d9a1c7476d895712563b445c284730c32345a768c8fd170a01645788901174a2e544888db30efa0dfc05a80de88e711cc68bced316e911ce5c288fd1db224ac2ca86b71a2e36ac061837f08e60ff45c08ee3075a3b7476f8b7d14ce03ac20f834912da281c1c844739dc60eb449588fd0d6e01ec02d841d08e6299c4b68a071dba2df407583911cb60d2416884011701396e02d8af11072396c11e4d179db2294c4b88a5f0d6e3b8c239cb850b2a027404b805d15e217cc25384eb09e21dec23984a495db030c1bd49578cba017402c86ad0e3a1acc03c807d0dfe3b345c688fd11f22e145c486b70cf6249c7688ed316ea3b644a3885d00fa39347728a6112ce29bc5078619080a16545988aed011a01ec02d841106e23b8c5c082cf124a20645ce8e4b12ae23841ef8ba5083e3b824abc92514c2))) (q (q (ReplayFast.packedGroup 6 0x24ac2028f631db109e66f88ba90d1e2e44656812f00b23a2433d8695170a3a442ca861704f2170c4808b9510721d143ec892b0f0a0dc4489427980b22e647448ba104f21ed43dd8eba84f3120c6f88ba90d1e2e440978cad00b22e6434a8b851d122e8466a8cbb0c8e2dd40f18a63134a2a3430b8909013a025c72684a7095a17c427687d90fca2e545bc87311202122c1da8e9d0f2604b412182791cf620ac3b24e4d825e37c402c8b991d122e845d48cbb129232b434a8b850b2a1a3c5c88617121219ec2fc879101d623743988b7d0b8e2e5421e8e4c9de7078c7b184591da3244c1da8ef299ab32b402c8ba91be21a545c2867b025e1a3c5c88e891d2232b402c8b9912122ea46f88695170a2eb4744868f172238a403e807b114e1b0c5d088671da219ec56c8937127e247c20e842b17022df4208835d07fa24ac1fd866519a92b662ca86170132025c56f8ad915a22b6c52b8a6314f6171c2fb87151dfe030c08b80e1028a2dd2768c8db11c2240449b8b9515ba20e43a28ad712562054507840508220aac5c0842507bd3a465d086171732242403d807d173a228c42f8945175a38a448d86c3126e2b6456d8a7b0e2a191c0f18b749d1337c45d48695170a01645cc8cad1e922e544808e891d923704738ced11ce13a265d480590fbe3a22740c7df1ed933ce19b88c699b71edc3b14cbb90ba219c4a28bac92db1f6427984f1092a132237fc35d075501664b6812f1ef625b46f8874b17521bfc47e8af1166a32ec33186651d022e0402c869500ba16d425285b719b62e446568b850c2e16543e685eb00f22eb448286c31e1a38a448f8e911c1624ec5be841d04ca33ca748c09d012e2b7c5688a631cda17ca740c2cd1032249c20046ff9be22ea434a8cdb17221f344b6874b195a17ac09788ff1d02145433c8f8107ea3e0c48889131d221bfa740caf1166a3a0202cccdb0f9a25b43a58df100b22bc459a805d1d521ad441c87830f0a08cc24a8cbb1eed3aa631d8f4e99b7336c6f84e7995a2295a4b6c7cd12da2442662c35d11fd25b66568df1025e027404b8af100ba39e43a68743172a25b45d48695170a12946628f8d09d925b66568df112da3aa45c24e799cf22ea2750cad1151939e65ce8cad0bd637c4578805d0d1e1a545c88b8512da3e4c7a48d27172a39e44898bad12023a94361891b0dfe23fc2da84a51d2637c43478b91195a1b0c34a8b851df221742ca8615094e17cc5338a8515c63a827c9ccad1be21a545c2896d025e01645788b35122633145ca83c91f261e1c3c28495124e3ddc47e85b701be0dfa7c9c369046632ec47f4cc592262e8402d805d0eae240442a892b00f601e41de8411078e111c5bc89490f7a3a924b6c7c1172a24044b64cad97122e943178ba51be22e242d7812f00f601e45788b350c1a182c7c98949122a0e742238cad11fe0fd47ca8cc4995b01ec5d28f931be22e2409789490b5e183448a839d00f201f44a284470c1624443cf88fb0fbe32b4451880b0cf13e4e5d28d851f253e5e56889a49f272eb403d8079089e3e4a7cac4770cf13e4e5be812f1be22e242d78ba50c1a182c215891512223c0c1d68b7d00f22cd47c983c902153e4e5cc87b5120e129c070807d00ba02e405b8f9317021f643ef8349172a2e841c88cd71bd93e4e682840311fe3e4640886789e57188c7954f8f81ae0dea504ca2d14113e363cd87a31df13e2e00b80b714553e2648d89389f0f20442014f8590ce21845cc874b17393e0e09789489f0301e402c8f7f817a05ea6a2caf1166a35127bec7431ef13dee44889449ef30d5447f4f7795e22cd474088fe9eeb02dc1fe4e7d83c61c6a6f8c12f013a026402c805d1cfa37c439586ac9be337c45d24f73910e25127b8c5f30f223dbe6698a649edb027404b8b3500fa13c4279849309913dae04e809b10ba21c4469883317393da620884469be32ea434f8b911cfa04bc6f88bad129224444a28f6b11923da27b5cba112a625144a489110f9a21747b3881d1ed33b2c4954f6797322e8448887b50fca2de47b38ad115723b0a7b3ca991b0a2df47b2c90b1ded3d467a98a269be32ea434f8b911ea239f46f88dc117413a2604e809b00f601f477c8e8911ad37c64a68b8d0d7a24746f884051b0a2df42158de115b22b6c51089151ec70eb422c845703c60cdc5ba83cb16f137c64558b8d0d7a24745ca805b00ba24ac40e88551ec6107421584251be22df45c08edb06ba33541fd4f63929a027404b8ee117321edc48188671ec224ec2538ae1157a2aec45f833716f21f942784f618f6e240c6f68ee512753d7e77289369ebb1f3448b4f5b9e3a2dd27acc2590f593d5e3e087ac9e9f1f647a74f5590ce2e826f8c41d085610946f84f51974a1f647a84f53957a2aea7a8ce7d12213d3e250809d012e13ca7a6c35711fd3d2e1ad88fe9e93210c04e809b0fa6235a7a3c5a70c153d163a182390f8a1e1a7a1c4830b853cd621289389cfb39f479a4f4181d60ec44b5842b1dba0e4279fced51b313cf600a80190b713936097894500f6016c03e80c3077a0d541bd837d1226249c11987d30f821dcc72682cf1032228a79dc40512553ce61c88ce9071d26264c480769e6f1efc3c14f3580b201743568f338c762e92798c84312553cbe6ea87149e5b2a145414f2b8b4e3282682c01702f2) (ReplayFast.packedGroup 6 0x2b3447b49c5959623da4e1cac711ed26ee56188f693732b2447b4533949214ca1a9c9fd06a526de4fd8352862727c418949b593e60c4a4d9c9ef06250ba64f682e8840f270c1034995938a081a0dec9bb0379264e4dc81bc932326dc0de4197936a065a4c6c9b3032d02b64c980ac931726540564983932202b203bc98d00ed25fe4c5807680af260c02b497d92fa015a4b1c97f00ad001e4b1800692c32584003495f92be001a4aec95d000d34363a98d0c9e73242c79c4e4b9246392a7a0c90d1e813bbe4838eee94ab240452a4a8d8e622a32719c0131c6534de4848d3699d300c46744cbf806632fa239c0bd08e53e2e2db8f8a9a0b16dc6824ded920637b2740c63b1d010e7e1af839e9c93247c7244e0b923e382a6dec7391b793f161e58fc49f2b1edc7ca4eff807a3bfa7b1c35f1ec53eee1e58fba9b530d5c6d44e398e9e38e273ac9011ce9343e01e8d0e8673024c19c41e581220792066c0210199328e48f8ca2844f008c11342258046089207ac03101e9094e019825284a300cc128425580660952258c035096112ce01a84b2891f0094247448d804a12322bec0950af934263a78d088083007c020457f812a15fa021c01f0085032e01080ca9ffb1f646aa4ff781363fda774c6331dd13ae63e78eb89c5f00b47174e3f807238fa264c03d0991164604e859081bf00a406f433f81360cfa1a1c09b06850d1604d834483db02640f641f1813207c2023c037008d07ce04c81f29a270b646894d07807a341a085c0390215043601c810c822300e4088410f8072043a137c03b04dd09a601d8268822700e4089434181360d020f7c09903dd09b601d826c84e300ec138426b807609aa252c02d094908f6015823c951f14dc5474e47805a391a7fdc7db122d39a61ca8391047e23d473487b09ff308ac11a82d09fef0bac1a04ff58a2619c27f9c4c70f653fc679289389fdf144c4094fed8a261d2c44988129fd7144c2ba4fe98b5e182a553cabd154d3f9e25f862909d13f96022814e9fc7202433b4aa395ae2a8a7f0c49f0f153f7e0e583fc9fbb20d441b806a9fb70b141fd4985930a01da7ecc2f105a13f5e188830f071d3f56364893a9303015c53c89809fa71b342ce85f29fa323c43b14abb95762af45404fcf8e6230624acc959000d28ce5678a329f9b0c1c182838e9f970b2c1fd4fc991ea25aa518ca4d15aa28c27e3c81f18393f163f28dfc9f8701140a24fc1842608441fd4fbf85a20fea7decf25117d3eee022864702993ee60758bb49f6f0bb41fd4fb59216093439e87929f6721c449b4fb1859a0fea7bac3651ee93ebe25b860a9f571d9445f8793043a3eaa7d6c6ed12953eae195823f053d3ea62d788fe9f4f129c7d14fa589063e8e2bb84ea9e471f6c4894a959e462a527d0c59d18293e7e2bb84f09f3b161c2764f9b893e1e0a7ccc40307f6067465b485380ee26144b9485190a201a44294473817e11ca51bcad3146d3e56398890310ce1e4a7c9c25f07452a665688a990f253e363de8ec29f070d2421883e09eef3ddc483890d186d3dde5f4890517f53dc65f2890d17fd3d9e635890518593d8e13283aa9e9f019c03288549e1b16a434a892d1c8a36de33882fd033a3374035444b897a1eba224c44b010a112252fc3b103c625ac22c8db714bd3c2e36b893a9d331d3c74c4eff8876341a77cc6a90d4e01aa77bc6a30d4a01aa779c6c10e32153c2f94edf87862452765c1d108993b1e30b8ebc9d770df41bc81a701bd3a761d78e9186923a2620f838e9cf71f8466f4ac5958a23da739c73919b1396611687848be3242c12485f10f21374e01d8dd29c9f223c21f89469c9b00a401685e49c531f4c3c54df1888a25226d1c5a70c4a178a6b7c53f1251335622286f7129132ee5b4808a995b19cc33a847d0a312bb6398873318c5259e4868e7312ce25aa56cc8f71ade1e424c2cad313092a3e2388518951b1e446d18762951700a40d38dc4950723dc4b385f294c700a401685e694af01645d24a558b8635643b4496d81c217e213cc43d075501666f88ba90d2a2e144b68b9512023a245d08059173225b45ca87b70e6209e46568df117521a545c285950d1e2e4430b8909025e01ec03e867b14aa2eb471488a70d86219c4d28ad9094e277c5ce8f0b1dbd29565d08b99129232ec765892b12a620747b349a592123dc24b6c279195a01642f5809d012e2cd403e896c8be3335c1c74279975233546f8812f1292107402c8b991d122e8465d867b195a1a3c5c88695170a3a444a98279152e2a5454c8ad715b62b445458ab5144217c45ca87310f6e24043238b751de61014495881d1d8e1d9410e8e4e84f33a245d08df117521a3c5c8895319aa04bc4a4841d00b22e6465d867b195a1a545c28e9104f2295452b8a5915ae2b4455e8a23156e17c45478b950e621edc480864716ea3bcc202892b103a1d943b188bf043a0cdc72c8b7884f33a245d08df117521a3c5c8895319aa04bc4a4841d00b22e6465d867b195a1a545c28e910b2a185c4d28ad1151a298c13c864716ea25ac0f18b7d0e2a2a0c5428a291de61014495881d10720ef47278b95043a1cc43db89010ec926964a985950c2e242404e8097144a17c45ca87310f6e24043c885c30b8e129c241864709da2dd44878ef71de62df4202835515d917c651289531072)) (q (ReplayFast.packedGroup 6 0x256288dca171931446639b873512b1445e36190e8a22b313c4308c4ca22716642cd8958a22318bc306510f8e8a1e12886c985193226244ae8e55219e1212885c211059d44263238d2ea20f165461b5105883e2fea881c6331dbd44060808d778c6235da87fc265098e438a187c08f01260a2a184c309061e0a0a87ec98519323954867848b0b8912162cc84850b8543ee08090f98c621832774cb7d16ea3ba45c450f78c5e3b8287acc5b10c23162879c733185d43c63238ee0a1df18bc27950ed8b321cfc4e150eb8ea60b0c40a50e98b2a17da873c1db08b143962ca89c2a1c7004c007803aa1c31d0c3df8784a1bf20a42bd88bc9b6f24b44948db70ce543762b58a8e9e1b1a54496892905fa16a45318f0d21b6069c0358cdd0cee02c481250db8b521a5431d85e2a1b3092477750d78f86389a86ac9f115c9434e30a8ee0a1a3312c4338c4ea19f1a24343895aa19b219c65150cb9cf2170a864c62f1a5d431e2cc859b196143163178914a1871adc0708d14a18316944ae50bf972e2d6c4bd50bd8202183285dc73f0b46283a85cc2470486326a85bc5770e2142d642188cca16704041d250b1866e2baa857c2491d1942b62d285a302be326a855c337118942a67968710a14f31d44308c6ea14b28445388e4b07bd428e0d586aca14334d449b509f92aa2b9284ec999135d426e2188390a1331ce44389097941e2b7449b509592d62fd2849c8430f0542462d5849b0901423e3a18782a11b0d2483442e98446101c19882b105d1422e31f8edea11305846555087866e31e2842c63b1dc1420e04a80910e31420631d8914a0ff0f0c6da507d989230ac35c8c3a971b2e34009800f0022299a83dc33715cd41e62478007146941de504838ea0eb27cc55090739c961fd2174c82705d141c63e683c3122541be398873720cd41b648f8925188d41ae80f9069941e2b72832c3ad20c9419e01a85550966001c51e50658f9a244a831c81d1d814186343848b0b85417e60b8c150d72304a82ecc2f112230b282dcc99142e140282cc59d0bed415e48f891d1801415648f9022a0a7414c82a8c390d9a30a282ac6bd0d86309a829cc55186e1ae4623505186920e3a811d02920450afe15f8816a09f1bd437b8012a09b15942b784f0a09740cc23d860ea0930b347cc50478af615e44bd504589461e22821c321064a086a820c2630f6540fe7ee8812a07b02242b5903b90362c3416750398f921eaa81bc56f0ad6120281ac07f01061be2819c03d0072183a818c1cf022140be0f18716a05b15bc2644e8d8e72240c746502ba04640a480f890317e140a6212893aa04f217c3f95025839605ea811cde117c940863998762a03f241c218893a9d0b31845f18c6b17f61cc44858e84a03b15cc453901b810a1bf280cc02b00520df280bc753202b0d6447f5013810601fc37e50118b561d4447f500f839e0432806c8ed11de17dc805cedd0725402624e84eaa00f124c2755005839e044a801c74d0f5533fe67f8c4ca0031ef462e4fff86b223fc10783789fef0dec1c083590479081e1a487330482087c15b8393040e2812719cded17960ec45d74ded876a0ebc5d84dbd977203ac5f54b718bca06a42f04b6d86b62da62d688fe968304bc3498b4096cb041c1d24b6188e2125c5a44b5d8f5a135c3d94b5998a230cc30d8bc496ab019c0bd4b51805600a41c04b4d807a00ec3d94b4990262c3442d4b458f6e2f625a0c65f0d2e2c340354b3d86fa0dec17c823c967318ec7ae4b35883e0ebc22b4b338a2a1202594c63b1bdd2c3640982f110352b9e4858ae695d7078c1da845e95cf0d2420f83af04920e3c6dc845695b70ebc12482890082186c4b54ad78446346a56ac7171576231a569c74d1c652b463db8dec959f240c6de401b9642006a565cb0915952b265828ac8958f2bf45634ac596522b12561cb1115852af65928abc95672cb45594a85963a2a1253ccaf514f129d658c8a7494df2c545374a6d95f229b2535cb0114d5299e5868a6681172bc40454a4995e22922522caef148900de0138036943f007450f4acd862a3fda023c027008d010604780408087023c0214041805e0102021c02f0085022e575808a8027004c04540118022022a007c00f0115006e5b2801a95972d3400d4ac99692006a563cb4100352b165b6801a95872d5400d4abd96d2006a559cb7100352a165b0801a94f32ce400d4a7596ba006a537cb59003529b659e801a94d72d1400d4a6796a2006a524cb3500352916599801a8103020400d407f80fe006a01ec03d003500ee01d801a806f00dc00d4a1f95ce006a041c083003500e601c801a80af287c02b4007943e001a4e7ca1f139d267650f899c80ef29e403b496194f22582520ca79148925fe559897e92c72acc4b1495f9566257a4dbcacf136d2576567895c945b2b3c53549cb959e272a4cccacf133125de5678976942f2b5452049e795aa279a4e4cad51391279656989e493a32b4c4e849c395a2270a507cad7158914ce56b8532815b2b5c05649fd95ae29ba4fdcad7141d26ee56d89ba93232b6c4c8498395b6260a4f9cadb14d926d651689b4932b28b44ca41bd945a06f24c5ca2d131527c65168a16935728b44d54993950a264a0cbca85032d27be5428a7493db2a145334313957a0c4a174cabd05d1081e55e820691ef) (ReplayFast.packedGroup 6 0x320437c8695160a185c1aa8b01068e0184006800b00122bf490e8dcd243229e41d6841f244d48be58481450012002c0068ac515e22c44640834700c210740e8922f01161be4221869515fa48745828dcd2432185c53c83ad244d48be47e805f00c61bc4802522b8f9a1eb2578c8fb00c200b4031802b128a252419383e715e2224444d88870116111490e892b10aa1f043c34af187ce23f402f806315e240163568e4d8c7639321f3c949128a0c9c47d8061005a018c015844107ce022c495888d112e460442a4c8191fa003400580090d6e1b0c35c8b2d14ce25144a49005064e2bc422083f5245e022a578c94512920c9c47e8af100c2017c031922b088a022c640922f8ada19e2915c949128a0c9c91588fd088e487404381c91256228c4008678a00b23f400680630d6e1b0c59689451292224444d889d200948ae47e800d00c625146fd8949111e2234802c5190116072433c4145801a002c00481451589298e2458489195505161aa9005165a2c2458888fd14c62c1430b8afd0b2a1b0c1a38f4115ea2544482805f0052009c006800b00120d5c1e48b0120aa2b7c5718dc31e5a43a4070814503aa48ac38a867d14cd48ae47e81ef037e487c33952258ad619da802c355125a2c2458888fd14c62c1430b859500be0034005800915fa2434917921d07ce2524802921f244a29e4075896b245629a2912c029004e191c0a3521d80be0034005800906ce48749128a78a45f24b447e800d0016002435b86b9128a252453383e7064e19cc916c1c9088d48ae1d88347001a002c0048a090722107c1ab8a6aa4531adc57e805f001a002c03180090dda1b8c4b486f70dea299c588808b24522c14356867d0c3a24b44948405001a002c004801b00c2009c031802b0762078c4a98715150e255422c845f083a0cac19b894715f20c9444c82a30fb62152914c8fd0c4a3932913caf1001a002c004890d01d60e4450389ed12d643a42ce8ac91e1a299a912cafd16a22c0420f8405122624541a3800d001600243208b112442488e3178acaa443078c1d8890d01d60e445018a2508b2254c3ef8b208e4307cc0f687210386252290ec9150052009c0048d19243a18cc8028145243f07140f7521d928a25241938447039a070c0a2521b92a21b0c82a521996a224b402c8cc8993f217c64f51b98c4246e290bc83d107601aa90ac3c92427036c1bd4f6f921217e47b787968ac711e42b184c8a42312b42578c9aa41f105c20c806a9a3b24ac494841708323472704c92b12521e140d58e08a41b282447b520b8a8a24a2904cf0d0d2a24b44948413082a151403552078b1e13c2902c46f0991480e54b8792a403067c20051ff87fa0bbc20151fd861607f415c51fb9e3e100418f8fd8a3f308e43c251f791fe02cc1b1803ca3eb1ef439988610ec63e348f9cdc7156d47c61c891db085226128f7c94f1c9247b67928f8ca39f1a7c494892d05fa473c035854123d71c8c39681c503d9473e0d181a7239d47a621e83faa3cf148c24651bfa37e1d8a407c80f180547965c88011001e2b0a8f1c3bd0745478637a889b1295477e0e3810aa3bb1d343a78a84a3b70e441868392a3b31f7402284ee99671ce4659503b91f640ea8ebc011002600e267bc6d119ed47562cb8654857707e416d82baa3a7296c4e251d1865e115a8e7c69f0bd21cb426f8910a39b16545e751cb8b521a2c2f151c9926e277c4338c62a38f190469751c5949615f28e1cb1f13bd47062bb872aa37f338c4dc51bd812a024c4624d8f909a363a8dbcea10ec904be09791b6a37700a40168b050d3e17a2097c099013a04bc39651b98b4e178a8dbc099013a1caa8dac69f125946ce01a80310bf146c639c8a0ea35f015c52851ad8e66207c3b1514d8e8645328d5c6830b8546a62d3912e994318a4650515386be454a8d3cdc31cf243a408b8daaa34b0d441f051a3876a078c22e51a1849241428cfc82b117d467639e82430f25451621291449c4318ec3ec84a11c421e1a8cdc97712f946664aa8a86836b1c440da871aa32f15ec29788bca32b1cfc4ae51938b4e188c2f051918b521a542f1515ba2b607928c7c6471bdd463629b8676a3171f643c251898b4e16a482951878b3e17ca823c095208d46160a5814d034207ba8c1c5950be546063ec8786a2ff1f346ed517d947212c27aec6471eb93b1608086331d8945ee2d791798c5e32828bbc9f314f545d62b18590a2e7409433b51718c7644ba8aed15d0ce145be4188782a2db15ec388516b8b6e0d8447f51698f7e1d0c4218784a2c31a048b0516798de1ccc62e516586be458e3a988fea2c3056c32a4e11847e38428afc1cb018145760e58676a2b725fc4e051598e3214a438a515784ce1eca8aac4f51025454e13083a2a2a30f848a7c9fb144545363e18ddaa29719f46215149907224ba8a3c8390f11426e1a4909aa28b078c22c51438b4e17928a0c1a5029d2cbe2808a4700ae2cbc003513f836e029c0b2513d802229b289dc011157944e64fd83e0a26f3cb438a513590e2319a899c021003e0474095513189421e2a897c4a10bc116862d080a70bed44b624d85e0a25716bc31990bca2533e54893ccd3137144962ae85f29b931b546e48cf6890b26142428c98a2471d2c3d95121925a24ac4278cc8a23f1d0c3c2511d8f92376a242ce55090a)))) (q (q (q (ReplayFast.packedGroup 6 0x13b26ffc0e11bfd39a636685f6965b1f342764b25887a251a590c91d0d9a24ea58ec59d0d7217da58cc6b712912c464829116961316542fc4b018ce22bf62b988128057225c378894a80530c641a0402792aa2972004c00916490076191826a8013002400e802900560ef41be400d847e0eaa005c745228d0026006800b0012009c55e4aef9dba17e213fc34d0b36283a045c71b0aa215fa013cafd001a002c0048027083e2c62030d1371451009e006800b0012009c911800d0016002400e802900560df41e38a6d00c2006c19b83c914f20dfc202802720322bf448680eb16220e445018a2508aa078c5804061801a0024005801d005200ac1be83c914f2009c1bf901915fa01845968ac50822022c58492411601022e317802680c3007457e8061001a002c004827f083a107c53589471c9e2524045888105a2072c201427f801a0024005827f12d22b2a13fc02716020034004800b15de29d457e890b003a00a4015837d078e29b41249019079229e407583951622280c5128a0713520dfc20280270c2a078c22a812d04fe2b14208923b0d6e37ec4a28b1d10ba48fa588c00d0012002c5908afc95df009c5778b018c822c42577cafd20320074014802b06fa25a4584800d0012002c1e48a7915de0dfc56284111ee62c0435b8349247533664868a031b8639a2577c41d1b19009e57e8027164a242c577402795fa00340058009004e2c861a48b1994d62b1400e802900562c56208837e804f2bf400e8029001a002c004802b004e107c535837f08222b12013c00d00160024562800d0012002c00e80290056406458c837d164a0f2453c837f080a2bf40138b1112a62c844b4891124422c22013c01d005200ac80c8b1906fe1044006800900160df459283c914f22bf48dd80270036253c5968b15128a1adc3718b090c32489a58ad01916322c94006800b0012006c4a78b2d003a00a4015837d078e29b457e885d12221ed4006800b0012471c7708b1514ea48cc66c4027964a46ec00e8029005640641bf841116020034004800b06fa0f2453c83c714da2bf46918dcb004e29d458a82490e6224041c78cd914022814503885d19a627b49188b2d1d1a247c5428a0f1066165c494868f14cd48c64b4894516121adc918925d8c3225aa58cc01d00520034005800900562c645018a25164a0df41bf83c7080a29b422b833724b92c66006800b00122af457e838f047e0e44070801d00520034005800900560df41e383c914da29e412480eb16323484565526185c2115a8a1c627228541de47b824920ed497e18e8814a4bb3704590525b864e113a92cc2cb087e100a92bc2d1080149564308f88a4a71adc4a2525189122572927cedd12d549361908402a497190448852498fbe2462923c2690f65491643b8984a4870c741684af98b52179a50dc6bd123a24ec32a841d02a20ff2016c9631435009e01680270f6a2be2920cb0108620d24361923aa47f1ce466c51bb801a002c0048ac90c6e46ea91ec46509fd48ee30d9226a47303cc2fb5231801a002c00485970b2a48c266cc90b0492336480cc01d075a406200ec00d0016002400e8abca46f217c39c8ef0a46b165c2e34df790da37da0c7c45d031e115a0cac5270a523af20c8c19508b206440c68daa832b06540c98daaa467003400580090e661cc4542889116310fb61f682cea4632b2c3768a66a43b1b744a4517585962052894c42b071d3cd648f8f349c9b21fc88e4af98b1e13ca045c88f111a022a00ed12922ea003400580090036007457c87e51c992d4686389c7044900761aa8afd22ea2d441ab921d165a241c580894f083e101400e8347075e0cdc22b8ae7144a2c645019051072208fc0708d20a2eb00743179174a4531eac90cc7af111609a28bac911001a002c0049129003645d43e68b18a2eb00340058009078e29b448887b506aa2bf41ab8b01083e0f2453c83ad003a0d1c124890b071e281466987d9162a1cc47ca8793165a2b1442e9229128944a64b4801ca00b1cd439b8cb09c9b0184013802b1b3f0a9415483170681327e31983cb12292c16371894495eb0cdc141401d801a002c004801d1589017e19b8b34803b017c00e8d9e86cf1ce464f401d803a0d9c4964aef9dc22c62574c6191e8105164a7801a803b017c584800d0016002433d869f0d1e2c1453385951c9a401458a864112223b843da87df0fca29d400d8a6d0e62051400e848915d245d200ec01d15d3186457443e7923a3bba0a2c02d004e003438f902d09d50076398890912021654006800b001200741f3835d07862c0453c892502890f9e3988909068e2bf412483e7165a247489443e795fa0eb41a3894907ce10749138ae987922bd200ec909075a0d1c5778ae9003a1b2c3668b2d12920f9c20e839916022bf4492920d1e7146064868ce4a2eb24042e18a5919c61d8c40e83671255401647d802d00564602726cd9f00bd2bc60a7814b038207ba02fcb0900be2cb4004800b001a2b1447e8e4d15e13206277917509e52bc65888b050c2e1654640800d001600246e68a79068e0d547a08afc828b16541a3800d001600245078a6112d60d54563405f86ae017a031c891128d017e004800b001a2b140a28af111fa017c03192190de64012917c24914d94866584800d0012002c0a28ac515e248bc4a385731622) (ReplayFast.packedGroup 6 0x48bc7c28bad128a251c2238641077a1be44898677016e1f949674f8580b224b42088b81125220749728b8925d22e644848e670136025c7c28f3515be2b847718f531f2a3e3411f8b790fca0f1c15352e991561d5c02c805b00ba1d2c973c8551cdd4b963178e76a5c7078c7974f6588ea1292729c8f91ca53a6e0bc86769cef01644888e770ede39ba73bce77175a245448880591cce016c02e8dc117423e145d48929103a21543a58e9a9d7f3b9449c4e7792223afc73b8ba89d372e545cc83c7077a2de45be8f8d152a3d9273bc8ab122a244402c807b00f2016c02e892d12521dbc42a87ff128e0ef47b44e6797522e9402c89291cce20cc5d08e77025e3a6a73bce6717522e9402c8929106639dc5d04e9b92a62e42733ce671742016c02e8ba9174a016449488550ede244473bc9531d35399e5d48ba500b224a49728bad25c623244888e671ce339dc5cc896917123d245ca89011ce14b8e5d2809d01364b8a972cba9174a3d2404e809700ba4b943a68d231dce1f1c3d1863b094a13b2972cba51266027404d807b00fa22a4971c7df11a94b865078a0119c94b7e2ce906916414b767e0826892bf02ec05c88fe8133026404b807925b90d4e4af8352a5bb053c0a680af02254b6e06d85e2a40b13c490284f2a5b3275c12852d790761264409857109014b56208835707f54b4e40f87f2a5a32b944aa8456a59f0e9c00e83a4a59b240c7c452cb802e037a59ac41f06922cd48a783dea5930b3440c52c186fa0de40d392c0a58f0d5c1bc92c5881a103c03552c386b21d241be83790f0a1e1c0d3854525830bf403552bf86c60d9456352bd878e0f2402352bb808e13b295cd1d5256f27bc57152b38b4e4aca95ac7490f114ace31285e0a563151c0d5806aa183168c86052af86ae484a188c9fd1202247432991d5127615640dc80a3030e0c444bf8989193226c44ae911902c60d3c50752ada5521a9477b8dc52557104c49552a9925a24a420a8dc4a54f329c20c892ca54b237446d882109f21fca951c2b50ff94a8612e87aca53f12e43d75075924241d294ecb7d0022003c0098ac6a5070d641ad9282a537303c7448bf8a53300940118766a52f1eb43d584b904ca00f294ac27f06962572949c8fd1296184c0e6810aa44b16a49128e44a52302ec8074a7996ea0044009800f14f14a3e2bd868724dd4a360f086890e294a2e47e83a3074e0734086456389e6158c2775289a34224341c78391049203ac5df527f866e254c57351a1985a2ffc48591a0a42f0df405a8ebaa30f0cd44bd4d1d88c6461a004c0091a3948260049208a41f002490751d78012475a6c7c0091b1d47de0049216998700246614e09801238228e7c00923ed45c600491ce9b6f00246db51218012448287fc00921fd438e00490e2a0930024824408180120202809c009202540fe004903e968300245a0407f801201fa01cc0090071020e00480828077002401d5033801240ca01ec00900792d360048b4ca09700248254ef980123be277bc0091ded3e660048f989fbb00247ee4ebb80123aea721c0091c85216600488589b8b00246e24cc980123322688c0091a2101ae004806a996f002465b4ca78012329a665c009199540d60d5819f07fd2b0e561863b15792b0e0049171158649fc52492891b8a329c81a892ca51323f456185e3034e24b28b8cac311fa45c455e51ed923a1b3449b503585fa23f442a849d06de179a561cabd00121a7c561927f1492249c721801b0d2a00e401e8d29206a254c5338acb0d721aa46618a8512423be44278a6f103a0204041863b12223b843f28a75114629b4484885f128a2acc8f691c8a4ff2af4494869f158649fc00d928312a64a245655283801223f49415289801224a4354807f0d3e1a9c0f78ac3010649fc2c8869514ce19ec00d8039007a00dc35c85db0c7613c43f28a6d066e051c53c81e30c360ed438a8a8712aa3cec22f52878a6e145a1f6c2ef07d94a1617a8340a5071894819527fa4fe24a2940c19d02f549fe0048a491c8600243538a49241d49f634f89288bb706a435685df0bb613aa93dc2ed059d49c60049270a4f3067c0be522fa45e2af2938c85d10ce2d3453a522f8012292465384191066006c41c8a6f107e210401d8039007a020401b80831a4a2b1c938892d0d523bdc66481a9159212942c88a671c6a24042cb9273068e0d5c81d8a6b10ba22444928a7512161cc43db8a0f152e13b43c987e5245d49ce1bd837f078e08f2938c0090076292465384191066210441c8081006e0d04938927906f249cc11e527988320f1c11e837f035224b293bc59109d549c6004881d1066006c41c88411492329c559841914de0204041835724e229ac1e38a6d125a3bdc6648ac314ce38d435e903b10ba47ba93ac5951e8149c600488411492329c41c9270a4e71f941535271883224b448981a90fca3fda937c6c30e2149ae398926924ce0c24935526d8bf2156c2fb52679a362b5c933526ba172326414182e312b50c2612383090f2549a61119267843e32aa932c0eb0251498e3ef924aa4bf1904770524192a6006a91fc74b112a45d291dc1c7021948ce36689dea463190469152278b3a1ae42f9522382be108c0de52218662088c14151bb8dba25128a3c41d129144de08483aaa22f09ac192925e9cd3167473450198aee)) (q (ReplayFast.packedGroup 6 0x24043ab809d012e017478187cd1712394404684f29a8b42145d241f78e6e07dc3b24b9d974a1dd403e8bad16d22e840978b911d721f345bc87ad0f5e254c19b87bd10ba224425c8b9d1a8a207c45f8ac112aa468c20e91e29d03129c25f85f91711387e11f8ba500b71dd403e8bad16d21d5c52b805b00ba1f343d6889125cd28664868a1917112da64438e1e81333b9449f408d89e211bc252407d81323c745d2807d1712026442e877522fd01f62f58ba501322174046807d1d020d543ba87cd16d24a5a03ec08d01322e9476983bd00f93b4e75c8f1c80fb2e140978b911eaa2dd40f185eb011a02645d28f3f10ba1d5c1aa807d00f22e644338ba10fbe3b4c00b8019021a4b3a03ec595120a04bc5c886c312a21dd403d807900fa1f343d587ad094e09942f98dc314fe1c5433e930117193d560468ba51eaa41c45cc4f55a5fe026279fc12f17223cfc2f5861b0c2e2dd45c283c316723a065cc8e811ea93cfe5c48f031e3b4bfc5cc4ee985c60b9c22f4edb8a6214ac38d4d9d92ea010204ccba5011a02643da8a49877a244a50ccf031749026604c8903120a2e9450c8b98813302645d2411b8e621e4a04cc12f1722254408d8425170202341ae841d07061dd45248b8511fe026456f8ae31b863cb47748d9d162102661ae877511fe04bc5c8807b00f201f478e8b89013216bc76d4f1d825e2e4403d807900fa1b0c49b8ba9123a246c5c68b9d25f60b3496a4ee9825e2e444a88b891dd2078c79f4a49811a29242d38f809db72e3435e8936949302341ae877511fe0d7403c85a90b5a16ac76d8a49080608441d183ab0786043208dc12f1722254408d8b990e622e9478e8b890d8624fc56f8ae51b863b8c4aa8793047e04bc5c48b9112a23dac5c28e810c762e847b687e516f20cdc8d18f5a9ed704bc5c8808d162203846924f1d974a046c5cc8731011a0e0c0978b9112a217ac77481e31e3a2b7c5718ee31e5a1e4c11f8f3f1ed63e063ba8cc49ed724cc03d8079089a3d761aa91e29e7f04bc5c8807b00f201f42d785a7171a2e1435e861d0cfa1c5204cc77500f601e403e891f01313c760978b9112a21dd403d807900fa24e479a8099923a2e0404c8b8c8237023408d8b791d722e9208dc11b17512c4630b8b109dcf082411e411b811a2e941aa8a570eea23fc08d8cfb1701046e046807900f624cc1e7844d025e2e444a88f1d1dce2b944aa811b077a2e8419b91a31eba2dd278ec901170a2e9478e85a71e7d3b9e0978b9112a21dd403d807900fa24e449f8f35123a1b0c5c08b8d171202661ae8fa8811b04bc5c8895116fa02645bc8f6b16622e640468ba49bef20ac72a4b31875e241c21587310f7209243c98a9f19a62824570912911de24e2046cf6b16fa02645bc83af120e10ac0978b9112a22cc404688db11c224049818939170a2dd456f8ae503c6280c4aa8ce508ba2e2419b86251a462e82598c907025e2e443de8ba11e06348c5c486150c8e18ec3618b75170a24fc0758adf1b8643a2046cf6b16fa241c215812f1722254408d808d1741046e04e809b1dce1f1c691887f11ae046c5ce881d0e663aac7c4408d9ed62df4483842b025e2e444a8808d1442353449f86c314333c0c5c4408d81322de419b8f6b1752295c5be83af120e10ac0978b9112a22cc4046818f08ba115c0ed8405125e207445f8ff115722ad447588ef123e3a845018d4d0eca44a46fb8223048a102c50c8c989ed72ea47b58f8117314c0e4808f1d17093e060978b9112a22df404c8b791f022e94572895510ba10ac7738ba1066e468c8788b749f034bfc5cc807900f601f40978b9116fa386c5c68ba910ba295c499844f0eea2e947738ba110c22e747c0891f17024b541ab82cd26034bec47f4f8180f201ec03e812f1722386c5c689511bce37845c486b71f014bfe5d48f6b90ce3dac5d052fd90c23fc67f88f8c9f0316bc7c052fb8b6e16d45244e1b92a21af470d52f9906624a204ccba501324bde3f2862f1aa522ce483842b12a229a46e1895514fe2b7c4594099a5e62e145be812f17222e2436185950c2e02645ba8f4112d623bc97acdc315be379a04cc3cb0c8e0262979c63b1ad92d8624d8b60a5e300540bd5187865e461a977c7c112254bb6227821108054bae692844ea5d316d447f512581d21b5c2fb455f8abe449265ec5b719794b96119837ea35f10bc0de4f8589061e0a7c0c7750ce623fc1ab8f809e0f23f42d980df06fd15462a8855f11793a9610e8d1a9d2710ac6724e778a2a19c2097c12f174932363e28c8c825f19040974e6f9a9a32a449d88ef19c91dd63ba8ba49ccf0df40578eba9ca722bc22d4d2788f613224bcc2e308ad20160bc8400831b06348d7857e8fff29342bf47758ffe2e543a187d9013a025c3a3807d1cee18bc26484ed0eea016473747ff9cee18ec4bc87ff17421d5c73b809d012e01747b2862f0fbe20124bcce930ffe2e8473b80591cce1cbc03e805d0e961d343e38b9d0236349c773851912f218ec5d6885d170a246c4808ea50eca2e24544862b1a9a2e447298f07126d3a4e73b863b0f6a1d5c73b809d012e01747b28e930c5e2012749c7ff17423b9c3d18e928fff1ffc5d448059da611ec27647ffa5d24b9445587571cee016447d88f900f601e402d807d00ba24a44968855100a1ffc20887530ea2) (ReplayFast.packedGroup 6 0x15cc61e8899171a073c37b8d99184e2fac20f907b14be2f4c7e28bb8842f016420283cf0052359440c88130642085c1f69331112e22445ca8015002230f42228beb20f62f4c1e3829f06fa245409f8eba9acb016420283cf11f223ec3a987510e96299c61e9331102e0c9c44b800f088a07340e48beb018241ec1b98d6517a540fe02c903ea66b01644a98c41207f220481f8817128e4cce3a99331863e0b3a743c059124a4a9c99683cf1256330c41986a5265e30e44a98059124a4a9c9968cc30d4a30e43548c15079e24ac419932f0352061469e8c3b1082207433d933117d6310c7438d651fed3a1e49288ed11d6236c1e483c717722f4c20f83370c3a1ef48d18a2514463a8473c8a0300ba1d942e3848909160eb44928b4f171623bc47190b901423a1a998c35506f60ef4621532f98162494620532d80b21a6434d920f19854a9e02c92a712514cae02c8411198624b4994c1a906f544be02c84a1225e1e0c3c38b710a8e0bec035515f91f623e40e7915ea64f15a423b85168a23006428882d09317256c4ac80c702ae262a699c7d11a654c9608383aaa64708b48215321802e043298fc89d12954b260e392c8a63b06840f6531b8f7e1eb298cc7c30f594c5e0b88400a62b12ec3055313849209341125311808a192219dc33b11a54c3e082807ea61b0734060429d80b20a74023530b88620d241cb530983b6411a983c25905494c16315860aa60710c4980ca0f15ba250297fc87116614bee29c8518a5cf185c35c8710a5af073422352d38cf219c40cf817aa59b019435a52c9816e05ea94ac0591292438c4a251d780b2003c8eb52698e6249a293dc73119b549a63c887b90f6e2f7291dc5350cf219c40cf853f0d6914d62b085350b2148de72386790ce2067c2a186b4a4372484908d1271cb5096e12d83a2a3eb07bc0f881a1008a052a8f4c5950c2e2a0c47b84af095a282479c51dd888647728f3c6f523bf225c4a251dd9132251a8d3c327114545865f08fc5178d451632087e509d144a602c80110026003c562512589de13c429e84a4a2170c6415350e3839a341a85fc3251167016445950bb91d242fa848c7bb2175415640f90909e0f240c82a45038ea2140a764c5a71e0d3a4e1d88e9296cb2534764427d920609f2450c36116c9227e02c819b00d51abe44f808911411aae35580670d5d42fe4799294a177242c91b4a5f8c36297a737c90d1cdd42e60119268a13300d49085091929e47d2837c9052435419e30c91a6a0ab246c84c504b806642e2281c50325ad0176480805c9d272414749504192a245125b0c47516c14036486900ca07b2c5c85f5029879e4152764c9051d91407e39992d29fe324148924fd1923e40a27c1c90722513e06492916095af1ee456b4f6d88d2419a236c46d20dd3dae49090ba9eb715cc81e427d8e7209f27aac8f920953d2643892cc964324145904e69920a39a267bc91d19ed3cfe3a790409d53247c80f4e23923e3e0a6e9c75325912eb64489122975311948f34ba586ba47a25d0c74721210fb618e910a842f085c1f64b95841649ea5c8c0b723bd2e263a591dc970b0164008800f002629d25c0ce2316f12df605b923a96f30164007801300222d325bac0591ba522ce00890e2825f308c63f8b111869025e094807b9356297203cc3c3231d016e475893680b32e9404b8b7900b23cfc1d78b7c80b32e947aa805b172a3dac5c48079231e016203ccb89079201665ba8ba900b62e547548b850b2a01645be8f5b025e2e4403d80791e922e844a988b3175a24b420284111ed22e044a4841f0d6e297a459c0eb03c61b0c4598b109ed7016c8648b949eb7016c5ca812f17222e947548b850c2e18745c48b7507923ff27aacba51e7f016c5ca8f338fb2292278ec01504663aea788c6bd0e290a1e7cb89dd025a37fc1434f0386c623fa735c1db1cd53b562d388fe9da718cc6d74ed184121eba764c6c313bd3a8e1ae843d07453a5e69a8de29d030d5408083bb074d39c61aa8ebb1cce00549674e5d802e05ea04dcf3d11fd025e02d8b950fb6026c04b8e1e9ca3036c1e2837c9c3f08e472e4d69842609a26a5c23f1ad1016e5d2805b16ea36cc02d8ea29a8b082c11e440b882224ba016c02d0815339631e85e2973b0b3440a4b9981b60dfa52bc5af1a9501766ab8dc700b9286612b83a28eeb107c74b4307878a18f406d8fe480fb116422f83070671016e03e805b17423ccc7888911174901f65c2805b17422ea45d2807d175a3b247388dc080b7016c5d4409d88f2132202dcba5025e2e444a981e300fa2eb452b8929125a2864202881d00b62e6403d807908222e0404e8b7d1ed20d24485841f128e116442e8a25144e280c7a98ce51f1a2e2497b8b78813b016c08a877506aa0ef46c288ff1226027469287e5259e18ec046c015011928661d68ed0813b180476a405b80b62e92046c2091d7501767e885c280b735cc6a2807d175a2864448808d01861d5c02d8b9d04ca0d541de8b3c80b728643e68d450eae027404b807b00ba016c3d4826909da00642524a199a8a2e147818b890b2a1f340978b910c3a387c03e8bad0eea1eac75c8b7d143203ac74089ed0762281c72883929d731f345244e5191d21f343ba87ab170a3c0c5c48595025e2e4430e8b7d01d63a045348a09128e10741ca408d970a))) (q (q (ReplayFast.packedGroup 6 0x23f41bf93990bae363c497539b880207240be539991fa03741bf53978f862e029cac92f272710549c8c41300d54e3e4968929082a363a9c6c4f912f54e2e47c806b208b363c8224f1386f23c4c1bf497985ce25e2930c2e524c14e261d7834b04823e0a9c3cadd13f6388a9c2c17d00d6072420982c107f54e0e4a38949064215cc00752b1910622140074ce581a233928a5d14b18a1016602c92b0a57b016495e52c180b24b02963c059258d4aee02c92baa55b016495652a980b24aa2961c0592585002602c8008a4130164904520f80b2483a6c7c0591b1d47de02c91f6998701646614e0980b238228b8c05922e136de02c8db6a24301648904f0d80b23c3287fc05921fd412602c904880230164008400f80b2003a009c0590025413e02c904e9df3016477c4eff80b23bfa77bc0591ded3e6602c8f989fbb01647ee4a8b80b22a2a721c0591c85216602c88589b8b01646e24cc980b23322687c0591a1d344602c8d10808f01640234d0780b2341a035c05900d532de02c8cb6994f01646534ccb80b2332a9c0c40107f6072493c537f8b32166c65f537d897a1ec29bdc0591166003c0098011007a1ec2359c3bf0d654de64198816a6ef016434b869300d54dd647e85ab0b5a0df41158038a6e7036c0d181a5242623f42f1415392fa054c4c453718e9e1d3455e536f8e8e1d2455e536d80b2483c495936b85f60dfa89dc059002644ea65dc0590de21bcc65d536980b23be442b536791f215142a385e6a6cb016411c91f90f0e15149605363885631e29b0c60920614d7e5f6824918954d762158390a6b7242c72d8cd707214d663718d93128a0c9c22392d70386184426a872aa6af16cc08552c580b24b129aac1ab08354d4e17e82fb07014d4602c87cd09da13a43238046a69f01646538814a69b182c309863102154d2e02c85b500d633242848670a693016420a841307d601ac664850d0ce944f602c80132279438e02c83a70f5e438c3d653478ada4d162d7867914ae19c49a1c19f25914d0699f860d0b4e16cc06f533f815e042a99ec43f07f60c844a54fdf83a23f7a99dc8fb0f5e400c99cc32504d11a7602c869d0d4201aa85dc953066e468c5e383c90f7a115c202818f174e2dac593873104924ce46078357255e0de4611821d12020a0c4ed89d91b8e347c6548d1b0ed21e5c1c788291056118c4be88ef21754ce639889531cc2115c0c79051080e28147a98cd30f2e1e4c2ae886b208e3264463882912b54cde1b080151a4a0ef40578b3ca66b240c49f93339dca046a04cc90310ce02647ca53318d2619da995c94f207f10ac49f4e878b6e0a6e2da8ac4851f23bc47686c31e81085e63f891d1889009e02c92a7265a009c41c8927194e21040cf81a9042e0d5c9958f1f08020dfc1d6880710060c7c166821d047a49cc1dc83c5051e0a6c743903b9886247463e4e87883a20cc41c881d08823b3c74387ad19093a1e47588db23ce3a1c3b28c5c9d9f01640078013245d3a1e5448ca911de2fdc61991811789085e02c8217254e4cb482b8c11004e20cc9978839180a329c35481a9124e151c40e88eb11c6236c76780190ea60d6480b837f1e7a0874105822b23ce2f3428b87bd10361d9442e889911222a246b28c071a3e3a1c222879304922f92767c059042e4a9c0138ca70d4a20cc996905718223b3c44c8947010a02244a286f910824cc42a385910d5220e40d48927181a49cc47d881b1c8e4c9c81f862f257a13aa767c059042e4a9c0138ca7265a415c6088839035221044938ecf128e25140e88d650ad640ec9398c0c9d9f016410b92a7004e329c3548bfd0d4a300c9969057182220cc9978839180206940d48841124e19ec42e8897112235947678bff0dee25240e68c0d24e618bc47e860ca07f3fdc6b88c0c9d9f301460387b7035e4cd457f8b7f0d7240fc22281cd1d9d40fe6028c070f6e06bc99a8aff16fe25240e7903f1d9f2f947678bb326663f0c7fb503f86aa0eac1bf837b051e09aa767c8eb11da269425684af11c6236c4b58a6114ca355c66985c70f26031465f402780b2085c953932d0cf623b446d892b082e483c2088ef91dee14e482b8bfd180630440139335207e467c47d87511292251c53586b70ae62264007915f039e1bdc0618373019e0e945ff85c717663b3c5f2519f9032204c19082cea07f0164013821712561044953932d20ae30449078539082e3be43a9881910260c8444b8d651d0f252480b86f71e79009e02c821712561044953932d20ae304420b8ef718063be45fe920f0a72147c0d58405001219ec20e829f207e217419388971122250c9978c0712a6359422281cd03922f94013801503ea1d4c1ac901710323cf45ca8789180a1edc743919f266b185430e8c0d1b662eca8cfc7b716862bfc5bf88ed11b6170c2e3848901860df41d6919f17664cce1e48c0ca33f254c0f180c9018a11644ae8a2712fa3d4c19a919e9d0f23ac4718a531a3e1e4c3c88249094e30345e68611078e18cc75d4027883a23b446d9331103223e447d875114d6030406180cf176618741d881e30b8e009c22c4d6580b20044007801314d5085e953932d124a085c621429f90264ccc40b421780b24a9c99683cf20da249474384170356249c90785391dee30e499a8ef9080a23b481f932f042e252403189470d6e) (ReplayFast.packedGroup 6 0x2f9c60c8c1f18362f3c4308b30a2e7006400a949b11f21dc42528e4700ce45cc338549ba93651b63ec946ca95b247c60754ab927624e4a3f88672901528e193831f1029526e5c484df099e138400c8483094a391ca4e8067293600441938813294651b4a54cd8508913ac67588c7ea94f240c4838bf0a94700540bd867500220c64193841d272a1b74376867711a63cfc2c98929294a1ed411587e71b9a528aa52cc5f1202308aa51caed28ca303c62f8c7718e2248c40f94a18ec646fc549834912aa2fb4a4fcbcb27522ec2a4dd49b293b07440e48674a93700540088b7502f60c7c33b88fd04354e56222844300212e265c4939509c2021c2d48015244a525c2f15499845e01aaa4bc19b02f5525603282d2a92731fc6388f5f18d1524627085e2a72b4e543a4877f231651b298ec37906fe0eec98e548f8e721e4aa46d4751865522e60f85951861522660e873918354d7e9af8bd4a90f2ffc2ca8bfca90b1384267860aa8eb24246335395971202240438019002a1294723806702f6113465cc6f10ce92e265c487df19713d9ea3a8f67186d3ac648d8c70997332e47585135a26a31ba758cb890fbe2e243ea8b8900321294034853d0fc64e542b98089067e234a5c4c36328da2e242d4922507d605c41fb87e5093a3ac403553a7878e4e9aa3ec3c706f13ac6758947ca90731fc61a86c318a551aea358c2aa903312c3618c2ca8ff31e461886c3189d51f6044834305fd2e26a3687d9171151ee6358c4b185a2f646318bbf16ca51e684f93a8a8e731e46328f5f18d92e26a368b890032120c3da84a51c8e14f46e984cf0f9a51cc37586db15da24a458f4f6792063d9a58fcc7718fe30d46388c5f1846314c40f89010ec62c7c5b24aed95da316439c8c56a8ef31546128617186d51d64848f66a8e7374c3578574a8e330cc3618c50997332e4912546f963e1d8aa36c92918f54e569ca8c7aa8d71b0c6244cb987d632e2a33c37906fe0f1406f540d881631ea65cc93118f52e26378939518f61f643788b890b5232e43384b8980321bc49ca8c7b087a107424187b5094a391c29e8dd30ce2503427087cd0fca16bc5c48915075a519463b8bf918d231c462f8c2317c2314c40f873912021d8ca3390baa8d351a4a358bb50c36305aa35c6170c322eeaa34cc29182618745db546792aa2a4aa32d465121a242c616546597d224245f85395a8c614149ca54638cea0fac497546197ee2434619540d8ce216a4252853d099e15d2938c41500d52e26a06872294eb49c44338861171229d2a2fccbf071d5176007913aa8b7151c4094fdd86ae205441a8fdd262f4b1498b5459838e02dc089530b920e4c2a73bc5b51ced515e12388750f25515637286e11567004455952118e724842a29c417109624aa58ac3571629356e4808d5aa8a316a49128a8f0ced4f369e6837ea89f220c44291d6a89b234c466831505d61f5c19f544b9d7a170c2cb8c26a60f08ac983544986a226eaa23c8911295511647f835906b600f2a21c8fb06f950663a18259283151063a187ab0f661f14134543f8c4e450c06d85e30a863be49078a1d846a0e0221bca1d086d450e06d9142a87b4c2422e543b8e861f143d6508982b642229ecc4bf27b150e61918268a86f391c27654338dee50caa1acf2b1a821bdc37a91d6a8671bd445953978e864e5aa18c36106be2b0aa17c7430f8644baa16c1cb06ba100c7ef82ef05a1507637b86f52856099ca0e88fb06be507c3d9541d84ce0eaca0e86091e7d50ae1b0800f04ce4c92a14c35f00fd509e080862d0c22364c4a284451a0d5096201831d0755508e4478946a62b188c98a5421888611140094ca58fa23292827c6e71289130600984c1209d4df644d937ca83f131401e541da26e0eac99293d327be505c01c5137888a44daa0dd0bf0f5d32363a18c8ca8331f143d75417898a1ecaa0ad0370a35504e6a09411820e4f7aa07c31911a52ace0078013156550362b981d1064e0042a05c1070b66184aa04c39d06f5501e9ef87b2a80b225444991d6a807222444591d6a803235446682f7067d4ffe4e5897ca7fb1bdc0848445010a3d8c3d4904f0c2616cc03f53fb8a2a467a9fcc35507723e4a9fbc4c5098e003c01e53f5834607b29f9c013001e004456553f186aa0ee49e350ff84ce43fc30953ef8812411a9f6c98527d725cc02153e98352037a9f3c2a7054a0bcc1a053e5912e252a12dc3550772096a9f1c06b27c3128c2f053df8e9e1d3401c53dd9d76037c9edc06504794f663e887b0a7af18e434e85e2a7ab099c22183a2a7a7226c44e91d6a09f413c2d88612a7a312ec30853cf887a252a6ebcdd70e2d4f361ad835915654f2640b881304320b3a922c8792489249e49393c8a79703641bd53c986f603646e253c784be0e9a9e2cda32566069c9e1c54500d54f06339867102e2143403553bf9406270c39d8f38a77b23e440d8b0d07d94eee3128f469fb7104c7ed53b98fca18ec1e08916a76f248c4908c00a76b4a2c12b803aa747390c9d193b0a76718ec6e053b1925624a49d7c6a7241d4eb617782d2a757398482353a992a64ea2116c22d0f0d3d7e4388f5f1d194ea619b91a2a74f08ac1bc53a5925a24a49d1c849241d4e8602384ea85930b24008539f91fa08bc20b837ea73b22744a3538ba73a105c20c938aa73b)) (q (ReplayFast.packedGroup 6 0x1a540e89502a953150c7178f6500323d6c009540f828e0a6c26784e109be503c2d485df0d2a4ddc24994a90892540463d94bb064e1132a5dcfeb21d644a4a51952101025324a5d5501a2ca07340e4807f06c20302a54c29b028e503c24984df099e1a542d494a9128a0c9c22381c90cf2405c4058b6d00fd52ee47d8667018152a622284432952225c89454a99fd644a2a07ce471c5e005c2da8b548d2f0c9ca0741478d2e0a6c0a385d9295252eaa65c95118a552ee14d8147296b1a5463d46978536051c34a93770d1616a434b81d112861bc426f8c7b22520c7c18c844311a6124c3f287cd296a1d5410782ff24ff10146078c5317f231a463b927f17c152d647f8b6d06b2020234bc1470b5252bc14d86950d2e5284a5a8c7b0f9a25142b6867908e605eaa5ad4af151e003c5aacb550cf152be04381c9151e19e2a50c3271289051e14d8543231a051aa10c08908994636907892a99cb2a4452d8c211d7a30ca272cbd9295e315a0a3c29b1c5e150c27084cf1c8e120c26f8f6509ca051ca528c7b0fbe1f94a5d4147a9be529400b8b550b6a10743da867903a2250c37686f10dba2dd400994210d6a1ecc18c9465022606a40d28aed11a6051ca5b8c7b0fca303c62f8c77184630d42ca94a09713371ca5c4b55833e07240bd429b85362d54672877117124524209841507d201ac29b881897130a6c672877129462d545c4918d03a2545c24a8ac4a31b2d5414d8b891cee32f45624ff5a58a0dfa672cb551fea16a4672892f082610541f5918d00d533967fa94cb16aa52d46729517171254a2672d4b51fea532c2d48b5505362e24044843f0872540427084cf09be33942f1933f01aa34a4a9154b59fea532c5aa829b171239dc65e8e450102020c1f5892f22513fd65aa829b1712391ca4e8e9b1fea5404a92857300262b14a5a881907d224baa95c7df0f9a229aa92c813102e23e41fb8676aa030c9c64b80809feb19c433a88f907ee20625aac29b16aa1dc4a518b891fea07447ad8929225152462d795009feb0a6c5aa877129462e2473b87d9244a2af42db8ff5001d48960e4807f0b6e19ca5aac9292a4a2e2414d8b55299616a4a95800f29224892a95cb8905362d54a94c4931589549e2d494910ce554965c4829b16aa16a41938c970102138406b85e2aa4747ac37e4b559c8e5274a908b5529d219c47ad85731eca01a414f4b559c8e2d540098677094a23e4034919eaa430c9c15f829eaa3f24bc2098415093e01aaa8ed4f12a373b947a45519997a541c3385517801e15ac74dc5b71d353c561ad8f14aa2b31c45fc8c69215e2f82a89c6130c1618cc5c85511a98e31f2a87c8a516f154366038867181546865f491a117a1542e6278c4b189a2fb4a788bd4aa071bc489454f381a60302a36c3551cce0e9a899d13315e50a6ea36829aa9cf31fc4818c68a9b30224223429b853616a4a6c8b8928a205e4a83867107d624bc1fa94cb2a0653cca73844eaa1321c44a054f3887e53caa81c439087a540c2d48c7b11fe11d480986252065541e54784710105453e4748c0d18a22f141f0914f208154161aa837caa071b6c89455018dd6004c0079032a9ff035c04054fd951e19c2a7acc7110e231a2a48d497292153be1e2837aa9b30a6ca2881c9292e16a4a48429b92520a6aa31d03320250a6ea7794631c8e52745c494f529b20a6c22752478f9e491aa7dc00f00350a6ea7a8c7b0536391ca4e84830f6a53ec00986eb0db62c7aa7dc7cd0eaa3314a7cc5b7158953de01c92ce8537391c65e829b0ce153d6723949d29e753b489454f1849232caa77d4631c8e2e24a6b867702f20fd4a73c08108ea23faa31cb8928c624a4723949d089a391ca768b5529cd53b637894eb8ce253a62da85b70105539e65c912896ab004c0078b5509492c7e62f8c710e662c7aa72d281125d518e4949462a9c7240462e54dda9ba247c48d8c08a9bb30444918c72a9a3538c63e54cd98ce240c63e546397125364a3154978162525aa03c60f016e501aa31ce4729ae19c4a6e94a509c21adc267841d09061ed463d87cd15da31fca3186d91ece5344a6f94cca8c7518c22454e3920a30caa6ed4df08861bb463d87cd0fca5372a70cc7712a6314aa6fcc0f124631c2a6ed4a5181e31c46118c6918ee2fe45f08c350692536e2ca9090a9b31f7c63d54d78b6a16dc04054d598fe31dc4a68c52a99b24eca62cadf1d4252e6a5c8c5ea8c7021404494c90c1e1bf28b9c06700d2106a5c4cb8922e6532c00894c528c62e248b994cb002251441f5817106320c7ca6654d398fe53464a78c76a99f529c5fd890b18d5533624e806b045e0bfaa31cb8922e6532ca318010a99707440e48e44a9930e7448a54b7a96e317aa63c90717ed518ea3194c58ea6528aa31c08522e616a400a9451292e52428b9cb8922e6518c3a4877f297e530c008817703a219d454782cd102a1f0c3ea88a6a9870d8c19194c1858e086aa5fc43f08820042a31d1731712006424184a51c8e14f46e984e1099e518c0e88011087e50343f287df081652f6a5294bb98fe317c6388be120aa31daa5cc763296f31c440f8c76a96b23e449783eb0ced518e6e987b528c619d433881770b5e0044193843f1e7e2bb463d87df0e462c7aa59cbd718ae31645f78f4929633b9485754af98ca4154631549b983a) (ReplayFast.packedGroup 6 0x2b146e986af1fd644a41638c7f068a534c19482612b3d582e6168bd1185e4bfc5f4560982ee1b7c33a56078fb25032a60d4c1002158166e980832a97204cad388a6a81b5034812477f8efe0d5c24f92c51fea0fec78f954b113d55a61ab85371c8e4b143bf83fb1e3e3fd40bc889f058a0b04a835025aa4a55a481255f3aade52ca812d5230f9a4092ae9d5d302194096a9187df2049406e044901aab8f16a4ac585e2ab5301fc8945025abc64094a9187e509c25354a928d852b4731fcacfcc6918be31dc5f08bf92a2b219c5985025aa461f34a9187df204943aead692cea04b548c81286372396035c2d495252abe1274af195fd21d6571c80b808122514096a9195250f9a1f943ef84e1094a019c2678e471c5e578c3da959f2a2a23e433886772b4611cc81255159c8e01a403391731b0a5354af9823d04162064a8a559faa4654943e687e50fbe1384252806900ce391c26f8e2f2bc6051c8b9959f2be6083c11e559f9c5e391c252806900ce45cc1a295f3047a082c1048015103256a4acf86af0db60ca48945603982231ac63c8be320f62feab00d27f06fd57fe7758396abfb16a4ac59451151e57ee0439496abf32fcc631907b17b53c86ad38b011e4157de3b888feabeb5354a8ad51518fd57ceaef95e106fe57c62db958aabc7548caf887cd2bc557c6a918f0d125224ac7178cc905f21dc48c555ed901623faaf1d525028e548caf187df243a16a427084cf0fca555c6078c5f18a631a463b8be1186a2424af685df2bd657be5fc8e9d083e0ebc5018a25217557b62d4955d0bc6405c06b8ac4abd70d541de950511fe083c59e55e9883e2fc2af1c1472a46120c3da95251c5e129472387df0fca578a52ac5950c2e2952af1d17300ce577c03495e311f2562c1bf820f24e5578e90e8069294a23fc2db95e3047a082c40c8aed296e579ea708c6918ee2f8463894b9066e217c6e38ab7117d57964848c68abc7019c8b995e186fe0de41e480deabbf23f433b915d1efd55c620b9570abbb23f4a9a55db90ce3cd274ec2491d3944ee03f913aaae30d547bc85b72a6550c6a1888feaa2b54547729570a24f30346378bdf18ce30845fb8c33069242bc39c8595224d57667408bc4aad724ecab588712ba9575e05b8038a20b441460855d5884a301aae9c1cf038e19d2883d1071849573e36f95cf0ce95136a268814aba33cd460755cf837e1ca2ae6d01715892c062898b0095fb144c57e55cb86aa0ee41bc531d86aa4c72ae4c19d1efd43aeae386df21d619caae3c5130db619c2ae2cc2d12d62efaae1cc2f12d62f02ae0cc33184218645e255bf97fe2fa420f91a0ab7b23f413083aaab770d2454155b991fa410ca6b55b7a1062e3aadac89922514ffe9ff8224ab67107c5f355b1866e2f5aad7c34917ed2d365bc8f3f169956b60578038ab570f3459e55a98dbe567aad3c81306422062ad2d5a510ce2fd47548c0aab4b301c7548bf0ab4738bc2528e4700ce01a433b915d2592409400a860f203a1bf440b8089059d5686114821aa1d7021445390eaa8530d84a14559f8cea1c940df817aab3b08d41bc555daaba5144abd85e2ab37317482a8bdea1ab1094814891f21aa0f8aaccc42b17c9565ea388c7cab2b43541ef55938c1e02bc81955918ea60b2440a42c38ea60b0c40c50eb82d605d4875806aab1f3b9479a558d8c1e23fc08387530071562e338957b0ced43ae875807eab13525c1bf5587883e2fe2ac2c8fd07560e8c1dd9290ab0730bc626956b1bc556061d283a3007209848eb557f88622f9aabed09f208155ee0e59496aaf33b944a0557784ce0eaaabacc51178a18746105573981e10c45fc5571981e31a46388bf910e2328aab7c425180955b62128c0eaad7109460455699252559e34a8e2eaacb1bcc8945561801e05eaaafc68b1c5d55763389527010e2a3a14dc29b10ce2184631429b98ca21c46364147828e0a6c23a952b8b6a3d327f5c6db0ae90a6eaae95612abe0a6c2a1955d0fbe051c26784a50b521a549bb84df0f9a0b147f5955311f61d4ca958667258a1002ab1c43b087244a2a95c817064e54ac2b98d7f9afe020a7f5c43f08823faaaafd55d2abe55863b8877f2315557e14d85432aba051c25285a90bbe4ddc3e683571fea08bc3b0540f863e0c6417f525788720d7492b4c9788ea11c42da88192946325c1fb867903a2503aaaec29b028e31ec8d6d2ab1991339661094e319ca317463791ad18e9556e3b18dc7156e22fc63b5559858a2062a57c1d1295d43ce8798c2aa89f475ca278513102d3fae89486f1112e3faaaabc6ed1fd13fd61ab8ff4aaab0b045625553a9460b14aa8c8151032144c453554f839a475aa8ed4cd18fa31bc5ef8c6718ea54745fb554d9992104c890554b85822af2aa4ccc918f5551e32f88130ae6229aaa2d4ad18fd550e6dc93a8aa83197c4a1881296ab16d45aa553f86b62af2a9ec8ff202e0d6c03f4b55802e14545aa553baa7625444a78c4eaa7731544a98c78aa731a4403555379846165461a553586b20d6c819553386fe0de41dd80deaa6306a40d5837eaa5f0ee4a82552d97fe03ac5d94147828e54963bf87712316548e0048c7aaa430eec1bc550198a2254c63a54c9983e254c60b54bb86924242a54c3bb2a09503e2b98012828f051c14d940f0cbe54840e894a9089a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc4675564787ea143c33c554d98f6553449456458d1e24a2b21c43b08720042b20c36308060ca40bb8010900b0d94402563f881608ec664563d8a2a120440985712a9558ee6e982cd0436144c40a8325114d54961ab81792a4a32f2b1cc4b7090158a62da86730ce205c4284806aac4705e465e91ff07fa19e49bb9539035614e435a4c9d993a020a393c72909ce1c9a95fc35d257d45d644291749f97528c7e555398d1a54e2afbc5131106204aaf3c68b0bc1556ea05955aabc7143c041559b8a1e004a966c0692599556e5488612aa4b19e429c92c52a473c7c200831f05a12e269b788ff0f1216d41198abc95231d1c3a480388eff319c13e8c6e89cb051c3e69522867716d400981770cf1051e004877f0a862a44a9284a50b6a0cec0a384e5243a48da272c4e515221dfc2a19525094a16d400b84e109be391c19d92370cf21a440bd81bf0e551396548877f0a86549463d87e50fbe529425285b509be3d9472384cf0676051c24187b5246e19e4348930502ee01ac7b395590d5e15d400982bd0d5e52dc57694d318fe2e2414d84e5152e2adc3c9823f06520cacaad88bf18b5557e2129104aa532f446168c2f17d20924a4754db91fa19948ff54c58102228aa5acc6712162fda812cc1717aa3134a6d8bec963f4b141ab95e096032f3c1248be695232a44249902495231dfc2a193770bbe051c52acff506ae0bb4b14465d807a00e430845d98cf22c048ff83652a0d0cee19d87df0bb2051c32e921d0012538232ec77f06761f7c2ec953b0d1e534a2ecc33b0efe198432f865d0d6e150c0a384830f6a295454886d90dda1bac37785d909c2133c3ec87e50f9a183c7b291d72a9652d4a6e8fa906aa2c7ca3995f329362404a625473a99e51caa62d4dd163e533c576829b2be61394b118adf1d423b8c3b1811b103e2f6c1248bf2a96b52d467a8cc8a96b1ed4af3547398d62f8c6398bfb182253c4657ccd71d392c7ea678bdd18ca2fd412494728bb32a4437686d90efe198432e81470bb24ddc249902523fe2c041b294629523002458f86f30de2051c19d921d14aa1dfc32f85430cf6120c3da8caf0d6a01940d481ab296a3d94a5284a50fca1f3400995a718be2bb4a5b87631522296c7fb83c9184630d4a348ebc995f2c7c3bf9377028e198465784932bc532be8ff8b0106ca54a258fc00914aa0cec3bf8543296a531480d8caf094a3d943e69547163d32bea62877f26ee124c3bf8661028e32baa62d4b514aa0cec3bf865f0d6e120c3da955f0d1611d49c894a52b4e1f3463f8aed1d625314b1a54b58fb20cea657d025160247fc1b2901294ab1f7c19dc77f18f61a3c52a86ed2c5632bc52a86ed2bee0ceca5a84830f6a1254b0391c30fa231bc63a959b18f9470e35b9607299a470aaa4c321063a1eca893c6f10de64e740094a558efe31ec34794b519060cec657867b09061ed48938ce486771dfc63d868f067658ac657833b2bee295423a91270f921f8c6378c7d18ce31745ef887116622fdc1aa8fa8a24f1254afb4cf5882633d252ac33b0efe31ec347869b199252d465795f70cc2150c33d814714a90cee3bf8c7b199257dc37886f309be004c447833a94ab005c24187b529a21254b0387c90fc62bb4aa494dd18a230846198c7d18ba2954893920f043a584e1aa9532aa93104c78f4cafabee11d400c877f0cbe150c65795a7272252d4aa4919f00ca0bbc49586b4ac0f538c6105549858a5522a5ad4b50efd57de3bf8147204a150c32e9613094a57dc1b29606ac2719849bb8b012c2647fa580c3630582100a3bfc77f002e16d423884752c722c02ae9c3c32ba558e6497867722ba23fc1f79280ac6f3e345f04b1f8f6a120c24a8b1eab131bac3778012a97b15cc45253918db61b7c0094b01a97a1dfc238958908ea2c049c884930fca125424187b50f9a579aa5ec77f08e211d458081472722562424987e5243a120c24a94bcac6b3d9cb0e5633a99631faac4c7df272153969409588a7231dfc23885b5002e4e4463d867722ba5392732cbe71cca2ed2b18c41f180955aeab58936ac5f31f4b16c94f18e958ae63e895118a14e463bf84912721470e63e8c6f18ba31d440f91c2a7231dfc23885b50cee05c463d9391125d58a696283faa38731bc62e8c7523864082b11c93b2c46277c9b1562788562fdab12c5650ae6234ab11cde117e52c062da915d1602569c00954939d62524ab10c21911fd3e1e74d8ac48cdb23ec3368f869f630d8c7d843f187e220627dbc3631f6d587e2ca8f06ac3b0a6c49b561b88562fcab0cc1770805585e209892eac2b0d9447f561386ca2af27dec9df10c23ef2b08c56f0ae61ecab07c74f1e0553061b1874f2982098c008560d86c6543ab03c363157951ee6358c651fd651eaa87c081010601fca875569a32a26229b1d36317e93fae2158bf0812f03ac04b4fb7859a100a3bfd025028e0d5c3bf8feb0a86177c9bb92c51f6e3fd27f5c4e10efe16a47f585e2a9672fbc21594b29fd7035c06e8147204a102c1ab8feaaaab0d5c3a7822b04b253027f5c49d258a01acaaa83fa8eff40940a38feb0a8638bc96287d91e3e05e43bf540d86fe05041bc4feba04a051cab48e9b0816120c3da9607094a137c2678069281a1f7c3f287cd1fd62b146e995e795da52dca5295e69fd73a6c205921d2c12) (ReplayFast.packedGroup 6 0x31ea02ec4cf178a076463a8c7b2a3a1f9c13987b50c9651c402e877f0772273449689290822483c20c853b1f565414ac585af27692736a8e81d90fce192c3da827318ea133c5e294710efe0ee41aa8c7b00ba31bc40f891b18ce219c39894cd2d6e10446068f3515be2b747508aa31e121d943f995e7043a13d4a8295f11d751dfe637881f1236319c433873117ee589c1d88f4915be2b745708ae51d423b8c5518f5312aa1d8c3b2877f1f6a1fcc45e852724c2153c112923d14822732b5bc92d18f50176637881f1236319c433873116ce2c8ca66864b0cf61a5434c8cc90d1e3084907823518a21874ae58bf72c4e3d2456f8add15c23a847718aa300ba09fc7a98e750efe3ed43f9846312ba22f42a78a43247951c69968c7a9f5731bc48d881d18ce1cc4a66821d046a1d940358a890a763534b0e86b72b2e16bc33844cfaa3a07643f38045078a319c63a88670e6231eca6687b5265a31bc40f84cf125a10446068f3515be2b847508ee31ea63eaa267c1d92a3a1f9c63d932d18de0f1463386950d3233243478c21099e483c11a947118660de42ca83471e0d3f8e0b88fe3262d5ad632183c501b207ac7f256b1ad6224bab59c3570822102cb58d4ef01b2329aa9ac0c326d9470e20e92d4899f31ec0ec932d0b5e54743f387b5078a011431896b12a6a120c26791c30c155ac699685af1b6e24a449686ef1e9e104490781ef19ba562c0a755358c6201141e285af0d323324907823506f223ec1ad83592a6a327425b9276a65b4cb495356af939608920a3c5a92d52036c643814726ed4ed62da85b727695ab6166821aabb731dcaed8c0e834306840d1837a9f5f3ebca9a56ab8d1a162c39141d983b231f2b54c63d25b5051e9a98146a893431ca248cb0ad4f129c3b656a5906a588ab51c23d041e082ca04567186c610020ecc1d918f659c4b1556a1863e0ff2b4fc4e50a913abe3388eaf0ce95a7615e83faa0ef0d2483b54518d2a390c97c89291b8a2a2c0ce945115f1479600991e4ad37005406f41d98fc60762b4cceb72c295a5e2d485e0ad2b47f47314fb392363ecab49c1e301954ab604a80910e3528661af8a18906f20dc9565691881a08d41ab8378ad13020c28c53fb80321d449fd56238a1a374aaecc1a900d54c361b29623261a003aa04d3170a1a206298bc357262e01aa956c40d067a0b1411a82fe83b3076463d884b109233248c6d20f125907665ef8c672a3a53343da84e518f64634637891b10e24ab46069409126e2b944aa81d90b521a5449785e12bce101431e8c51178a266e1da904083b35334637891b18ce21c449b8adf1dc61dfc7508bdf1ebe09245fb8243048e08fc6068c5d1842581c73a8c21123621c449b8ae31e5a2b7c73c8ae117462d9c59188ab05d259c462895d9251a39544b1897d218e266c783835112ba122425585c903b2032aaeccc512bb23082a04d4090d2a579c8c99596a81330345ef8c5d1842319c63788710e622e8c5b38b23299a2cc479a8bf715be2b845728ea11dc60ba44aa8e750efe3a34a2b855b047e59c462895970d923a0464c8bc512b60ed42049040a55b31ec956869508154ab6633918d18de21c448d8c7b17be5474a6687b528123d7c49b823f048e092456f8ae317ee3a847718f2d0efe308462e8e7511564ab46288c2117462d9c591840b0cf6332416b96892bb3320c30e95d8ad134a34388895b0a9e5a0e5269688a8135474633918d18de21c463d8c5d17be2cc45fb835d0d6e5474b3884110816565c34c8cc90d3616bc7d496531d6e040406f940914a9463663d84e52d064632b47c5af02f20d94b118d9508061bbc165800ea0931d4c1b19048ad1b0d94b1141d980ae256c52881d890f721ec257879083b332642bf81d8ad1710ec21c945cad1332642bf81db0e2d58e63a885152c7159e61ab92c52cf15a1e048809308b944f6007913cad0b153c3c8418d8cf633242e387150e220b5c0c65683906614342c686990a915a062c68548a4e359e47ed9270acff483c497567d949615fab3cc3fd07f605c4b3c480f923e203a599c751166559ee123887d023559e6162806aacef00d4019879689af041c26b940aaceb33249e056738a1a1522af3c5a90c6a579a784c7b509063c240a350e792b600b48738c989a8b0bb46a256718d1e4e92b37cbd71dea2fbab36c0e1074d599e08384b7007959166328e8d18d9547663e8c7b2a3a58acb22962caa3b31ecb26951d2cce1d14b35c8390f1259a689082f910721d14119920f0a1a467ab33d51d181a1f5414d94cd1e6a2b847a987dd18ea31ec3da8bdf066e22fc40e9121241e599634c8928acc71f745ef56619816328c5fa554d810e1b7c656551d8fba31ecaa68d8f082a05c43ea8839053620743da8c6718de246c39c951d06ba10041fe82ab083a1fd47a4965f954e2b82a8ed6272a3959164219644acbb19e40cf91f6acb7039484c4c878c7a321ab2cc0f9007143ae1aa878906fa1d1c3a490eaacaf1df441d92c0acab03641c056518e761e42643c5a9190d15462a8855b15723b8c13e5551a22e59441309550aca7184c26bc4d70c1959461089116ac9f0ac472a564d8ef6051a995cc7718d22fe4433932aa6c724ec49b936310ce3faab25ccd31965589eb138c7caa6701948ff840d02f254caa8bd5171979578eaf194ecac93)) (q (ReplayFast.packedGroup 6 0x529402e87b504ee303c62f8c23186a1cc448483db128a21743f2864117c236145fc8caf1de90f6e2ca8909033231dc607805d18fe52b43f2864117c22d246388d8507b52d260cc8c7718fe219c62f805d17c2534caed959f15c24c4c7a988f91f1a20745a44fefa3ae34925a4c3552aa234948f181cd2946113213bd4a5033201743da8c0f184630d448485950fca2f845a494df04ed0f6ea5d8bf884ef31dc638885f296e317c3988ba716d62c9ca7083371d862ae455b8ac11d423b8c4e18aa312aa52e473a876502360d443fa848904ee499c1ed818e969330d44848c5318be066463b8c0f00ba1ed45f0966b2bde4c4c47c85b70b6a2b14b638087112e144c7f796cd16915b1e1aa83bd272a36648f19581041203f4738566b986a24243988c5318ee535463f9483295a219c49b8adf1b863b8c0978f951dea038411f8d2517f1599600796c6ab432f745fa96c914023a72abfc21d01865412a93d313077a37342db85b51ce24a2c1048ac4a9cb36e474e54c59dd60e5276fc6451dbd51c64f689c4a743082401d51cda39a2f429a1c24926154c4e1de901706aa57ac47f92cf0ea256b27bfd12b1ce133c6abf8bfc919330dc4388c2e83331f7c02e418d981e0d245fc405d80ba06344648c7b03322be66fd950093170d243988595137223dc8df8cd3091612243c887931f6a12bc1278ce913163262464c18d00ba31ec57c88c918f52e262d486951b6d2be6b7c950094572134b32466399d651720c6c18d18f508a633893430cf1063611487dd045201740c686632c9a1ed45ef8a2b2e165aecb6d8af917be5be46068c6f18ea52346788b89234e42fc7bc835526de59741d54b898ae215b42b386710cf24e8434d92c902f63dfc00a83bb259d28ae0c68c75045201743318c0d18de59343da88f911fa16dc2d785b5157a5234b848a2b129633c4b7a82d304662e2410d884d07364b02678cc6717ee5a3466b94f0945708a4b2688f90b6a16dc55e9709199223f40c686632db6539445182332085198e114964d0e8a59ac63d4229ae1606343f3805d28e25b6c63d866311f223f42db94c52dbe23f447c8cc904522524adc844704ae56849d68cf08cc70634a3887b518ea30343f38c5d18de207c491970b2db6319c39886630ce619c4a93949709ea15b4b038c21204e2a947508d1b043a54bc5fb96f706924392331c05d031a51c432587b518ea30343f38c7b2df23174637881f12465c2cb6d885d18ce1cc433d869519921a6434d960718420b5c11a84172b9652d45fb8a2b069230cc64190e519ca1654552848b2422283c4dc9027095e2a5c671923d0f26346c52389cf26250b0e664866310820b0ab87c8bf2e1b2a8455a570b928a0172872d48d21ca30cab84c84f04621e22b83cc0b1d862f32b82c56d0a31369e6d3892eae073194b80cbf51d3a2f72b7fcc6317e63a745ed56fd989a078c5e056fb847254ba57cc69515f15be634789452db65bec2db8e8f12924a04b7c91a6adf71a3c6db56df84565b7ab7cc56d0ce953162db85b529d25312515d34714555bdeb2992c9016e019c9a684b70a315366616885f18613e2e04394d89457594c51586311f16042ab7ac44312955bce04380170a1e05ec33c56f190be407ab77c2f90e4f067403541998d1e1c9c4a288971132066433a96ed900224a2b75c41f23010416b2996eb020a475ab75d6390072594ab74d67f0a1a204ab73c8f91992198c58656e5883e4a72b71c2352b955b861dd810ca9cb16dc47e856d29d219d411994e4adbf5394adc86750ada228ab6ec5710ada120404156db810e02144514fef912e3fba9a3c571268d597605b8f8b0cf214e433953a18c924e829fdc5151cee59749fd50278e72409ab6cc51316195aeeb5d8948ad7b252419396bc9693144c5a456d7895a33a2b5dc3270b5e5aecb298d07268e475a20dccb705de106ab6ac1c3039a0532b64d48b2d922fd2a2dc50d28b55b4e451894a9457594caab92c9096e28aaa93d52715f15b3603385471d5d06363ea818cad1b319ca5a96ccabef110403f95618b6e5a320dfc7452bed06660df81992ac15b460ce841aad8b14e433c56c197fa2c048288be69c8b306c5808e6495f33914a4b8af8831b063463d9451a552332442592aa831b01740c68949284632ea0c6c05d18f65b14619945118421654a469607181a319c62e873117462c8c45587b52d962fdc1a488c90d6e1b7465d894318a25b049bc8c6f1246270c4dd8a8314fe2a2452984af1cea06349d25379863e4de432f92f891930174464945319915b3e3628cbead9b3a745fb56cb888a110cb24945cad930d2450756c78022004c53756c58dda5b12b5ccc5317f230d4b5c8bc6ad8b16bcaf896532c922524447954e919325144648928ad87110c4a356c18c2a320caab85af0dda5afe94a860cad7b111489456bb8dda0734b2956b983c64992b5bc43f209202027c8c8f902f23e44402562d99520e52af8c6ed12892cce2da8b32aa3b03ec01c405d80ba31f2182ccd31ea621ac08d8305117d06d643588ad036a32620ecc1b103c9017602e81d92c59017663d951d00ba581caf3c6950b5224b44948411241e151429d958bab162be202ed51d00ba31724b7c96f1e914ed6653869b199624b27d5c2c51009290618e821104e127361558d0a8eff2a8c68544cf9256) (ReplayFast.packedGroup 6 0x5c766dc94d4ae370174488558f98fe31dca6990152b1e2b426aacd552dd7017492554e58b5e18ac3069295260953561a483b12dd54586253857709d135568b08c0f18d2314c63b8d55077a0f1c1e48bf917c22f1c485841f29ca4ea26aacc5f1846303c8b094e1294a017448b86150c8e2f1c6aa971129aa2fe2b88c3b1083e0d24634890b18a6078c63b8ba7164e30d42ca918101d628045038a031aae26a45129061025a42ec22c81912da3010c203919aa9ab0d5494596d12dde4ca633c92cd0a724d5499486b4a2c353544a49649128a0174488862f12260eb420e8dfb15da537ca528c0f18d2308cb5e8c3528ca2fe42ca834911ee28248c08e9d22c155ce1a4920d1d395356ab9971129aa31fc1de83c72b3d5c661a48a0f14023a4ab77d71706f60df48b996ee9aab01746aa56d186aa19cc47f971728860decaf582352da14a2e1aa85b70b6a4a2c9d08ebaae2f02c40cd80deae2b0f2c48b571397c6426c5e54c93868e23d4649837aaae701744898969077a303c7b38c692e2655cc6295713879651a4b895573879255cab89cc7f18463f145fc8c35290649d65e3834924e94bfe6248c5517aa313497f8becaae752946118b2716d62e9c62f8c7f17f22f8461a94830e6252b4ab983491bda47a20ccc54703315c4602e8912833314fc46b405d80ba0664786810580ba1f6408256df92a6312a5a4c0170b6e5c1433c4105820a06644a489452cc24cb48d3856d16921a64b66920f2dbe572cafa56df833201740829661265a25144a491a70ada2d24b668dcd2bea0ef47384b49929224a47a78b48ad9b1a64664920f2d570bec495410580ba1f64082566b820e4b3a8f9d1211456483a8e9d1d30b8511fe4a88c02836b30944a88c16820b01743f291f308fe533c0cc95cf2cc21ed40da8c07183631ac62b8c4b17e22f6448f894d069210c4b3581052dbe318ab35cc6b189625344808b9716b62c5c61694812956165430b8adf15c639e44ee8dc313863cb48308b1112d61cd439b80f112b225d419b83af251a010485c828aa3e701740cc966123e6319223fc05d0fca59ac62b8c6b033259846328c072b9e2f6423f932d2902318c14d881f23dd573e3478e8f1252483c29d85412b9e5b32b35c05d23e71f940da4b49a93a3aba0dac05d033259843da966b169247ccb55953b036a16bcb29862f0452182c23b85690a32019c34c92c90ce55aae3208e8f2d56483aaf7c2fb26a657bc1bc51f3a99e302c63c91e397ba31b45fa90af153e2824b804b49acd601740cc96611b4211fca9d91f323c511fe1aa805d077a16bc7d48b492ca608a4107847f065147ceb3095cd077a1ed46e691f2ae1730746178b11189947ce7b396451ce208748f9564597fe30446028bcd180630243618337103e3ef28f9cf6723e62f8c5e78bd717b63cd4480881f15be3a8468d51f3a9ba47cc630956f18922ef4a3c8f34a3e747cc2129645189a5b7e40f92fca3e730946398901103e3e348f98d1aac8b109479a8ae115ca3d4c4aa8ec32752207c5e051e380ba06641aa966b2cc21ed46058c7918da240c14d8f3515be3b8cb22827d047e129c692933723c60734b6f85af2def18bc30556df9b9a0432b35d32d033106d60da8c11180a2f34a8a8be4836b4eac0da966b179e24045eb566b9d0a2404612951517cd4eae6248c5517aa54545f641b59ece1ed48468e85036a4cd443391cd16622fa299ac33716562dbc5fd96031d3a0ebc2038409140a280c7a98305144a4eac67951cd90ce1b0c8f7508d97c62f5c8e68bcb123e219c79a8731211906d674281b5186e54545f44e8598c251ac5f7891f069209246c1c3af1ddd06d640e8f670f6a1cc44158829266a092474e907b075e107c5008a05140e280c20284091b8e334c7968a25125e360c7ca96771d0a3bd4b43867b12b651dc2ae81b4a66b1cc45fd8be715f62dec59f891f10ce109479a86c30b2a185c99a89a515be2b8c12184ad1b86270c7968b1101524a346555661a8a633249d24199833231a2af7c0b301bd4686a32952919ae4682875c32304e1405663b886718fd321e2a3885a833306643ec805c84ef1d2480a419980ba1f94af7827700ba06648758c872beb25244a28f8b234d321e2d49017190e139424e849310b60bf417d8f151589321e2d490170c7653ec64385e10bca011c34980d724ee2d544a45277807a020c93b50eb84ee01740cc95ef0f6a43ac42884e529f657d2ae6c29b10be31ca875c1990b5243ac272849d0926216c17e82fb1e2a5732875c05d0c7616a42f280d7202e2b14808836b12291dbe3b9876f21d557be02e82772aa318ec6c254fb8b521a2c31b85e084ef01743ec8276a9631f6c1de94b0a9730044a7d54b186aa59343a296571ef243ac2db85b5046653daa42cc6d17ba2fd4a589660a68734946cc823f083a546c6594f7f86b23c72657c7450fb659341de83551ef2595c2db85b50f12554411988118072349213bc05d0fca317c398819918ee09dc4088c7f10ce303ca7385af00ba52943da8be1020a18bcb2994b70c1603842539269152e2a7c6e38a090eca08745a4934317f12d261de8f7e902316bc02e862f2ca60f6e94a860a865356b459e41058b5e0174317860b096e12ec7d79653290a4c4c80b88ff0452041413695ad101620442248329068a0bcc17a837e84ef))) (q (q (ReplayFast.packedGroup 6 0x42ee1d790baa4cf1ee4933555d8b525572ae8c91f2c6952ae49994aaa70b532cae852fd903e4bf296fc8312709060600a8180a517247496f4dc9921237225a8c5af25151dc600a8b508edf1dc43b7560d86ca5832a48c6ef29215076221941ca85b0744a164f5f92363d7a947c94d251d57c6481967aa9e31eeca78543f878a50faae6c8ab2b994f1602c93c4a64b0d849925327912257c43a580631bbe251437b9326ae33514c77b93a4ae1322444a286dd0e961b9c4a381d1264f2dd43d98b79063e206ca51853b264d517e484839101e603c4a2f526b8f7249aa4c5c90d1315439eb4390e68623008418851e9921a47a29dfc90d277d42ee48590baa4cf4a6493350a592424292aaed55d0bc1453e471914eaae30194ab853598c524d62b1ac90d2e314d0e48193429fc73f8c035530d82f24c32a55cf672955486e39c921aa5fb246c97e4c9391c2324aaedc9032bb549de01b9276aa5324ccb1a544da8ca54a29c2c745289906069c28180acd70d6467752df920a4b7a8b8c63722e137262578dc896a30d84b35476f8e861dba182c7b70609008e0118b50ac1b23ecb06552386ae548aa0ec89d28392ba62ca8ae8a85b0214a164f5f92063d7a9b6c06926d94a3e30b928ea3f70d5c8fd56cb8e7a5b2aafac9052be921ee482887a9deb242c77a4c9da9d23272b3dc7b92cf54186480906094ab01a452a55fd8bbe57f2a78c90b29e148960e89224a8af1ce4a2b543f8b4e50fa99dc01926753b3e0088ecea5cf19f497353458dda4d12147c61b051d41be1e7906e9f5f23f47d74fb392063ecab5bc8992d6d57363c695ccac7316d4b1c555b91f2556a5aacb551ced3a764858e9ca74f0d649d353c585fa4f1274fc74f1d3d4c562d39314a6331d0c98c54278dc6509a9b4c54726d14c8e3a49322a66316a4998509b920e426aaafc3cf2abd539636c94e4ad2f1d24b8455c98d2a5a5aadcc8f92b71515637194548a230224288523d8a4648f21f7c3ef2b914a463039290a50f11c4943405985fa0162ba2c95b1caa3264b658cb0a32f465c24750fda1fa2624110895cae870244049845ea21f20e488757418d8a5c7e0ed8714ad9721ac1258792ac8b21a464c548f90ea093ca4755f58d863ecaae2d6cb129154d64218928837f20c40df4eafa8d254ec7b3891f2abe3a0ca558c1b185a52045f88adf0b2a370cae24d559aaa4cb47574e8390ce247ca348f671e6a557c56f8ae115ca280c7718f5312aa5c54a9a8b07170e2d2c6148be91c5630acb8f83491f6a437c4808731080e102474189c2aa6b219c79a8ae512aa2b8c7968adf15c257d450196451b8616548d98ee31406219c48f86c316224a3c34490830be6373c25784ad2a6a078ca6a8ff101ca2fbc48087310f6e270c1a7909912ba0cbc182897d05ce116ab9fc8390e8a5cf63c1973b893e3822b9cc745107259a43c256d19202078c5d58b2b182244145fd94d5076203ac5008a071406355c4d48a2520c204b40c8845927525b42b9bc97d207a12a44ae547398d651cc3dd8be2ae6b5c5c3395095a8d2522c6188bc328fe4252b64cc5b12025b22b99d5c517e15c7e6148be9176e0ec4820571598262ed4a6a8be6adaf318461b8c2518222f248838bfb12020d2490694d4accf14ec42a55f59e6a2b8c7968adf1dc6370c50195f52c8b5c7c5f655f58b2a1b0c588926f21061c542f98dcf0af2078ca9acbbf17622ef43db96d7023551ee317860d2cce182a757cd5500ba573c5248d5528f647cc6aa805d1b6e244c494892d05fa16d42d797151e9e215466e85450a823abc04384c907920f1c95d547b9aaa47cc02e8e031aaa332434c867b2e2a57d402e8cdf1a7251eaa42cc7918ca0a6ca42547baa76526ca67946928f6591474289011c6654d2742cbd71d0a316ab22d53b180a302c3db9644aa6b526c57694cf29ba557cad095cd231e1654b988f3515be39e44e185c7068e54d2b98cc610f6e51caa4dd49b18495cbe89088431252332448882f505f2235c26e8e28ae5b254461455f59aaa01744899715265a0ef4afa5715acc23552b77c9ad02c93ee67dc8c129aab017469c8d54add70adc73154958a761e0a994c2392b954b0e11992c2a343150c3c1518f985a30c45e887bb23413ce648494d51d3a2f1c78e8be09aab5bac6aa4f1d8c8a5c526d7c6451b5d35566aa8c0f18d2308c6298c350c2e24242ca8f1d2c6631fca41956d1fa22b7c5018dc30be612b4257918f1e722fe28c7cd55077a0d5403c928b2dde4ca279cc595174e2dac593834915d23ce45e383ad231d3c766aa805d292a538463b8c53184630d430b8c0f1e3a2fe4b958e1f883e078c07583b129aa281c50189a9144a04b49d4845d007e2f841958e1eae5744245e357298b2a185c0f180eb076253545008a071aae26a44f68ec7025a17e4241803f1cd952564a2888f111a5af4a4a9128ae4f280c4e187392dfd4d56ad38b9510314ca699486729e3b0ef41aa918f1e3a5bbc94593552e4b1d147bc5723a08e1c6aa83cf8b12954d563398679259a14e435a935510ae06a41bd88fb06b6541c3c141f1838607c2b90c41f17615c7ea6a8bba87970f2c8c750cb8cf6432aa4ac94900ba244c4a2888d111e37ec73d826f2e3e23e447e85b70b6a01fc1198d11292a086ab8fc1c9295e19cc33c85390a321d1c47f83690f0d) (ReplayFast.packedGroup 6 0x30bc6268c732ad62b7c6e18b1101c2366494297269d0b406c765953b0d6e30646158c5b18c231247e88adf1b862c440708d9924ea3a126fecd550e621adc6118c3518be3ccc3988c5f2a76314caaf88f311e223744758617164e2e9c5b58c7f17f2576c6e48ae915be1f649df8bc7075a37f27f7cfef204b4cb48f98aec9fdf355437986f10d6e30d43979753184640941de83551ef245ac2da958116ea110c7f7502598a623c430b8bf922a65caa69bc7310e5e355435b8d3720363b2cb308c2318be1f4c61a9025077a0d547ae92c326ca09aa812c8dd11ca1cc462f87d32c661ce447988f10e5e23acbaa91f9204a31545f68bd52ed63f42812d55f2c66185c5938ba716d631fc5fc8be11fa237241d793bf15bd34de6aa86b70de21bcc97c97670e721cbcba98d37185e5d1c9f94d378fa62444701861511e21cbc69b97471d5f2fcc8a98bc09a6f4a748a98a7890a7355435b885316b6312c60d8b17172e30b460386170b2a34dc63296df1d5e406c7b38c6b1d96247c2128fd115be2b745718ae51406370c7968955162217cc947928d01c236645f8834901e603c4507890118ae4a145ec83af2712017c8288407048a5cda757cc1b1896301c6aa86b70de21bcc5c29761185a165430b8bf122a637345df4d37acc231a2429cd550d6e214c5ff8bfd180624247578d371816254c812901b18223b2c4338f5d1b3208fc0708b1114ca370c6698adf1f2a1e4c49b9385180a1ed4b9c94dca04b355437886f32ec23592757cd3718162f946738bcd1d5e301480ed1f3181d3abe6018953181e4cb4604885f1d2f207cbae4d37acc2303a429d75b1a6e3554429901b1d96339c7ae8d9904d600541cf900f02663612741c0e11b072b7c6e18b109a6f5d6c74b88532a763d9c6aa86b71a6e30dc6188be9123e4d8c56f8a031d3a2f449428eae9a6f5d6c4298e971aaa1adcab68d3718aa2fb46278bd526be247c1a48d829a6f55b46aa975b1d2e214c2ca8d372abe54ec7b386b70c96185c74187d92e72537480e94732b9a4d8c6e48adf15ba2b8c5728a031b862a8c79689552dfe2c448d985f32b6e4a3c6e784ad204a4424719945f293d40961a8834f12ba32c4521928d2c9e398a80ecc792e023bac9b14e83aada3554bad8e9710a634dcaaf901d2a763d9c80d86b71d0a4094480908d2d923a0c1e491cd103a5b4447d87530ea22cf40679012a39b1edc8e69334ada3551cb744e838c2e165474196d117915b26b9895cd25fa2cc45f9556d9aaa5d6c74b88532a761adc94290252ada3154757d74d1d5d4a161e38d5520361f6411c92c304e20a84942834106f20bdc47d91f8aadb3554bad8e9710a654ec35b902524eb185c2ca974d1d062f24b688c60a04b3d9c63c891f26c65b2456e4d379d2e214ca9d8d550d6e49d41e4974d0c8e24643ec95a290a73a5c6aa8d370d6e1bc437988531ace47cc9968355077a37347388b512d9a23fcaf5892d1d6e069c06f485390a64cb48f990251852254c6185025aada2fb48128c4eaadb5194673895318b62404ab6485390a630c45f4932d23e630bc615885f103e5d746738bd090a7214c5f68c4f265a47cc812c349189a3124491890119ce4092429d465265a47cc6738dcd0c2e165442989012e232ef48a98bee90a7185c2ca956d10a62dec59f8bf317de2f2cad0c7b7103e217c49186170b2a269476184ad15722afc75089c31e5a39d43b28351251a42e2429d15316e62cdc5d78a790602214aab6cc6d124656828a9c96b1dba535269bcd550de61bc474b86b71a6e30d4629912918ee24242ca8617077a110c8a9825b1eba3664a6b8be1047e03843dd85f714ca334c6598c71249f5c949894e1f932e032a69bd4e1186a314c5d38b6b225231dc5fc85950c2e0c044298be118a630d430b8c770fca35b49278647294a387c5e348538f760cdc74e83af140a281c5018d9719a627b45128d3715b63984429524f98a630d430b8c770fca35b43238bc71c3e5c4462f4e979aaa493cb30901b1d963d9cb19976d1b32038461a8c5318fe55b4097891f1d2d5db6b1986b724ea5d3463f8bf917c240a4bb5ceeb1d3949d6a348c3518fe49d45fc5769869251c44b5524facc2355437886f32ece39ec35b967b28d230d45f08bf9178e16549278e9caecf5d8cbb2d1d711663492bb1c44328455d6e6aa86b718262424bad901b036a30947e88adf18465984765976318321f64bb283bd06aa01e47ae8d99258609ac11c8e66aecb280c8849714aec7406c7658c1f184a10940da86b701325d8c11f8f5caec730942128c1f0d6e06d404c87571d5e5d34580575b982e355437886f32e96308cb3094c9183e4cb48f98c1d1832217c40f975b2ec3110c7ae975f864a251abadcbe72eb65d743f28bceaebb1edc7c68a951de95d6ead98e0312262ed4b8a83c714062f3c51293a8aeb3096c9895757a03e39d427f5379a6f2508abaac83118e15d4e3988c5eaa83359cb8a52f98e5e5cbc576888125f220ccaa08946ae8f5d1ca1152818cee11ce2399280aea3191c924574f979225ac5fd574b801e004cba5574d8c8e01143f2904d0dfa073c0e28fbaae970044564574990be3072b96d72d186d5d1e41894a2ae5f1f4cb97567b8fbe380ab1ac5410b2156f6008835f272a56f447f459f8b3e12b4541498b9202262a188c5970621)) (q (ReplayFast.packedGroup 6 0x55b411c823b0ef2011c9678b7d1522548ca9292c5205a1634276556da58e211424f8e2881f31f4c1de92c329ee1d1c47c83572ada08e407c92ceaadb53e442287d3077a4b0ca548e29019e150c8099518a9ef0ef41ab963b198a45ac96785b50071325eab691f31e66325c611523d866e3ef28bac7bb29e23b6654a8ec2995f0f1c76c4c97a9ee2fe20dfc10523e60d5c3a28caf247a1f4c0df8dfd106245d43c2823304765814b3c92c500d6325c2278fdf00fe16dc069930cac0b14347c3c4990a863e1a91ec10506ae47cc91e92bea9f30f24a7c45038e8a20ec28695a72a963c84aa385030cf205e4b02563b8fb60f1c9b254f986ae4b14963837b0476036403554f78b2a3d9c6349015290640fc56f8dc324ba5caa95fcd791e7253e291ec74506ae08cc166963b107a20ec98b4caf8e8a0ef4b92916b1e722d4465787d310624b0c8fc94f6995f32bc70151958e8a20e4b1f878909ca1e121ffc66707fd081636086c513122594523923d0ff21fcc10291949beb19ec22b845d080a1c346fa892e84f322cc00991d7253a4afc13c55a1ac925592ac0d1ff05a155b6b19972f2a755506213832f08b940fe63f9483207d54fe03c8bfaaa0b24242569650a7d74fac09640f981f22a42a4fc247193137f63e98dfca77f109c84c53638de64d2e2208948a66b22fc7a8845ea5f34484974ca2b27254a168c3895508b94a06077895ca4eb1a240efc1df0e2935266cd8d591a9149662149046812f078c30b9741208e032404b8daaa39b03ac30b859512123a847cb8dc31dc61d8c932925d24da046c24480c52d9d472667988bd10be2f6a8d9c32f117d46b601a803100663dba8b7c6b7228d45168d68928a27f0fdc81291292237110487e5025a04a0d940bc9258a1fb05dc7db908d810a1bccafb906b8a2a0cea812c89905965adc3a8851510350fde378802b0a26225c68694e929da19e49668c8707ee205a80ed2cd190d3fbe28988831e7234340414f398ea24ba26ffce4f2c9255947278949088244a2554c515059a01fa4cbc997203a2aa269bc3af1f052aa66aa86dd1822301c35b8c050e62303cb30868f1a6e24a4605892d254e2f9440e8867129e483ca6e842b2eba15142a08f61179a129c8a24997932e47cc6348aa9077a37ba554cdff1aaa1adc55486dd186a3d9ca698fd115be280c5fc87d91e7137fe6aa86db0fa619042c78919257a48126f7c6411bdd265e6aa86dd1ece1adc4cb8c1b185a31ac62b8595120231a4b30868f1a6e31949538bf1129e2bb44c54997932e59843478929125a4a9c7a789ffa41e15044ff4d378d1e24b49078cdd254e355436f83bd1dbe2d4494049ff8c8236cc8f54997986a355436e89ff2ea6265a4ffc91f18fd265e4cb8595294a355436e8f670d6e1c044ff94d315523f4456f8ae113863d4c1a8834f164e2dac62f8c77202a563c3db8641095e12b46b6895917c2293419b8f8d19b72314414857c9553355436e8c7e93ff265c6aa86dd1ece1adc4ff87df149127fe2ca94a513fe2fe41a48ae9141e2f1c5008daf1d3a1f845f049ff97f65b5c1a48daf141e1f845008e9d17c5265e6aa86dd1ece1adc6128c19123e308cb30868f1252307c996881d129e219c8e491ef15be2f3c5018fc52a81262e48f834920d5214e11c87dd0f0e4b0c9b284952a7d1c0e2bb87128b8308e49618270820b214c63381050e5e1cc439c8c5d18de31ec41c96692e7259343c4410590a631ec8f9810484e30aa4152831704e104164298c0d18f60414491802718dd08860f183b129aa27fc932410590a630846068c7b2cc23214b038c5d18ea3144a468c3304421adc082898b0e064cb41dc8bdf190a581c62e8c5118ea254c6418c67184231bc42f881f0b823e346728abf09063cb469b470390a63084619948d18a2320cb308c7518ba581c642898b181a4cb461986c50d821adc642960718ba31d44a98c210b2a319c5b3948d17462c8c3258c6f10be207c2e08ce5155212245ef89971f1a26e455c83511dc6412c65945c1903e319c42f8c330d8a1b045b3948d17462c8c3448703117a2ae455b8ea11cf23b8c8728aa319b61d9465983511a1612242e0830b21f92aa66378c852c0e317463a8c33184216546338b67291a2e8c3258ce50912265c52c89b91b56324c0618419082e54149a5822b0eaa45ac55e4997903e217c6718aa7060a446cbab498b8d8a16546068c6716ce2e8c5918bf7069226e4553898b265a31ba4c5c85f103e342c158898a8443214c6068c8318f659846428c5118ce5234325932d184230cc5918ba316ce31d462e960704422fdc1aa89530b2a31bc42f95a1103e26945ef84af095a0ee46ff8351069e32c44ae899714862aa434486871caa13fc19a970f203d2aa6b03895319ca48f480f8aa5155239e47968dab251a5a4c38a4dff8b2a27144dc89ed19a643a46ff8cb28443254c2ca8349138a26e42cf8a8314b627b47968ce319a612bc83090e9251a03cc0788ce92e8a046c415886b1a36088484c4dfd8e8a45ba69bcc8318a20eec1dc8bc50c92011c0f184f30aee1c6a429c8531a6e37f2742c737200a257472a89af080e44fc7114dfda04a31a269bc8530e621ce469b8c0518121f64b9c8c0e9a6f214c39c873111e623c447288dd11d6355435b8d371fde406ca9d8ecb1bfa3a143ec97392912) (ReplayFast.packedGroup 6 0x245c2ba88070f6a129c2fc8a651b86334c56f888518d631e41b38c72910b0a6c138946b24d2520209cd53b01f2041409c8ce72b460d5c1de92cf167a37347338b7d1a8a160e1bb8400827300fc07c810506ae104409c8eb70b0606fc0b895e12d5608f2441c6c304e120de60c8c1f184a307497e8bce906b36fc6a6829b1f125c2a403d53b0c2e51dc336cc49189e313497e8bd48b0700fc07c81390eaa04142088357078e51f41bd82351992548cb14974d2e2d04e6082835725be0414208803f01f20d5c09c81bf02e2578411e82fb081619947a6455daa76312c9d58c4e852f315c62d8c6117ae1eeca594271853624fa0dfc3572a46100403480651a8a2c7a09cc10508220d5c1e3947d06f608d4a918fc52e2d00fe08281bf2cc203dc01f90252b4237ea07bc3570ea60b344428fdd110600440bb84012d4a4b1201fc1bf2cc204141ab913f21fa040c80d81bf020a0d5c07c9661227e23e401f931321fa22aca5280f72562040c0bc844f001e545c8ff83fd0aca016419f87df11a103de08186b702f223e41ab81af01ee3f7c0e8915f28d24b1433680c30a3e3a6c33d855d1845040e0bc88f91f2240dc33c403fa27e23e40df9661020a0d5c41b90fd02f200fc80d82cb0cf2143498b403f820a0d5c07c81bf2cc244fc08190fd02f20f1c3f089170c2a1d4447c8f67294a22ac01f92b1089e003ca8b96792ac20ff433d8e2f00b2147c2c186b7205a23446118595052e09c4a218139018636ac2ae8a531b7e5d3c8748ff101e62ec214bc29709d900fe082835701f206fcb30913f2c66040c87e8179078e1f8448b8615106e23e4a5288ab010e06bc07b8f21244a09c496380c30b1a138c01f851f106a1434b3986790cf61adc2ae8c2517ce3ee45da842b076239bc4d0812a8abb58cc7b38595207e2a6c6d580350aba294c6ab8dbf14fa5d3cadb973310fa2614525857f24de314a081c75111f2598408283571fde040c21c97588207040c95883c70ea20d5c00795170a26201ca3e944300b256b440b83e91b31201e081800f02f223e428986790aca4ac43f083c70ea20d5c975880506f6201cad688d1051a3492975c103001e05e428986790aca545c95887e106ae0ddc02c80c1289e23441f4828d1eb9040e21d81031b3144fe0828357227e4b7e2db88fe9537165454d52bf98d2317c63f8be116622fe281fcdab14a6353481f4f2182f216dc1ab808701ee48941bb88051fbe3c82912c1790b6e0304818930c81ef033c07b80c0a27f04140df83572cc243f2442c88505963f7281fd633207e2fe287ecf391fdf3fbc04095a8837f03e408281bf265a44fa64bd025002252fc87e41bf81f20414a9d81bf11f21d443a98f9919ce325a7f1cd45047a0be44024f9986ae10447cc8fab1fb600ec040807f00724baa7ccccc9081620fc7f141bf81f204141ab81bf002a0b3457e922504364afca93826f06460c947cc52bf820a0d5c1e38dcd1d75489608280f9037e2bf4a9d822b192f549cad14afd859a00541ab841125aa4e9c2008171194e5784aa996a2837f04141ab81bf10224afc57e837906fe0f24b8b84011e3e0b14165844f192e021c03f9225114e034ca2d806a95fb4b14206850d192e2b142db817919fa19e457e954aa57f04141ab92bf047a351417d82f92aa60fea95fc10506ae0f1c11a8c97158a16dc0bc8cfd28123c8457e86fd2a963f7c81bc50d258933f642d8c8719f93c860bc85b706ae4f04ab0867907d21434aec837a8273033c09c80c0992f14542da8c9710b6321c2a28e7722ba40dc37e4c978b6a1454790963d2b4e551c91b481186ae06fc2088811162a0de41e4971711fe3ce46d485b729ae01fc227481186ae06fc408823d05f6554c7ed481188220d5c1e3823506f63324b59840b2e2e20fc7f18da90b6a535c912844e837f45ac79c803b102103e608291f301f206fc3e98e4f2c92325c95f87470e9244a437995f6a57f0d5c47f963f0b6a490cb02806b0a3208cc008953102e21bcc33a5243908a3e6a64bc7d3122237f444084dd25bd06fe07c8105037e325c92192bf0fb252c28bac85f22e952c63a4874711f204148f99651195e52c41e4964f00d24b3474d8cbd0ad61462a58c7490e8e23e4082835728860de496380cf081a549424f902d0f16150495d52bfa4861d2447c8c97020a03e40df91f32ca208ec082835702f25494a9186f306ee03048848110a487041407c81bf23e60d5c47f85b71d0e08cc3ec88578f0a1e1c2a28b1f00ca215a64bc10501f206fc1ab83bd087a3a8c6cc8c970e8e1d2454895ad02f229549218402992f04141de8cc500f22d420dfd1f306ae1d14812963b037e09bc64b8f878e8a0d5c11996ac992f0d5c95f41bf8e8a0ef4a5892c329ed03e608291f306ae06fc64b87d301f24424ab68f8711f21d1c3a4965102f2593c8ff884704764b342069225281e545ab28c7490e8e2b12b27c3572a4a05e4818952306e603027c3c3572c7e3e1c00c82331a22019ca98840f02e24c5c78f82c7089e021c28c949c9f0f58fc7c39604ac7f019411d8d10ac0b4b1403581712a4555b688481bf192e1f4c08291f3258658140348f8711f21d1cab6849f0b1a08e495d902d2a4a00f2b02c357258a4b1c1bd823b2e2e548a7c3c8450f0614dc7c340f98fa604141ab83bd258653dc47c874701f2)))) (q (q (q (ReplayFast.packedGroup 6 0x2f649d48bbe81333bb471594cf037e54ec01f85af0c6602646088c6b184a31e45fd8be32c0651cc1e491091d3a0ebc3dd83370492101480b891718c2280450289010e62371c6cb8cd31e121e5c1419639094e0874ac993cc813300fc3198eed1c56533c0df8d550d6e54ec7558adf140644241e4891701322b2eb818c0a81331ed47558ae512aa2b745518adf1dc6280c75085af1e72219c790891f1f221094791890115a20264398803516665bfc40f8d0b25fa2b2c68d81f70562008c4c54b338b5e405c5994f9199e2306458080989e7357545ec8bf1180e0ebc19b909b08ba03840ea860f09b60532599c5af10ce3c84791890115a21cc42538f090c1e2ccca8e4f2397de3a745eb4f21979a30145988be49ddb4bdc01f4eabab4a40a4acc893e9d472ed41d88be69d2f2a8c40f8d0b1202346c1588023141d38ae6e8803e9b2b10bc8234cfd9a4a2dd46cc48c991664f9a0dfc03f0c5e06fa357c3c11e4506fe0df88c92a7636146978d6d073d0d165c882858cf24bec33941bf919200fc2d792f92d3218bc46492f915da54ec01f85af037e0a14a6783450d6e1bbc085860f094e35b414b8cfd04e30a6c1388adf15c23b8c7a992691bfe318a1a2c5af0c1a26dc5c8810b0cf219cc04392fa850b06fc97c88c90d5e00fc2d7835d198a0a141a28d95087238ac304803f0dd6011c2d78cc5228a58d427585451ec938ae7aa82150755385e277847522490d162d78cc506ba3fa423d9033042a086425d96432c820fec17a83449b2b1bac37780112921327ea8d827c837f232497c803f0b5e327c0df8d9499fb31ac63c8bfb17c631ccae68e96837f16bc1e48357082233f41bc81bf047a198417d840a9bff31945ec8dd5903e3e326cac60b096e40cc1e48cfd88223ffa64fcc9f007d325e5f78bf3103e2fd257ec7191baa3eca138c2711fd609c47d9961a95972fcc5fa923d1795286634d8cc91b1e08dc3c249b78b5e182c3068477172219e2464c03f0b5e0d5c80b8d7911fe3ce47cc8ac52d1e05e40818d950dde558c007925b05962014962840d0a1a33f440b488586360a9a441c1011c2d20d61ae912b02020f0c85986eb2c864b3a408d3b52289140e01c803b074d0ffe1ff955887ef3bb449c4353805644a204bc0970e8a20ec286850329d2552a04bc83b2c4500fe082803f012e20441a983f7100e30d21fbc811204a4cb41fb8c97211a4fca408ce4f2c924d8c9f94353807e47cc61a4097807e30d401f8c2d012e30bc39c88c9186e5cb47b38c13020a0d5cb30841123e630c46158e2b103e24041a98be92c1610aca3e8f49043a3aaa1a9c81f0822246c39c8357077a4d0c1bc80e1043a1d945448aa1106a342c20e82ab25a9025e01f8105012e30d207cce791386170c1a6834b24a1025eb30919501f220443a8809681f34654b30875315f9025e56585b71f3100fe04b96611846025cb3081051bfe220c07c80972cc200fcb198353073f31fca7a92be86a7025cb30803f01f2529408283cf18d20e0c3258c532c662bb430b839f06a5220e73d809686a73ac47b38595164e31fca418b6b18e253d478395f515be2b746e18aa3162217cc3fa80a9095a080c1a9439f98a6317c5768eb11ece16545938c7f29062e9c63894f51b9224dc7838827104a2b7c56e8ae31b862a8c7968b110be64a3405484ad12fa39544db8a3f0406398a04bc0f9007e04144038c23007e03e40828807012e31da099cc6929c231dca5b8aed0272317a04bc133012e00fc07c8105100e52dca708aed18be31a409ccbf918e2217cbae8be08267025c01f80f9020a04e4403885106ae0ef421e8ea31b32220c00a80190422082410a839f2d8e23fc20192c71ce21bc4282866502664f3c48b85672d3d220e0828139087a366407083bd1d4608fc04b803f01f2201c1ab8b3d04d602bc0428325021a4f3c09986b7122e1ed463b95e5110a220c63448858c2e314a441c5950bee2994b258c70812f04e408283c7110a220c9d38097087a2862442c03f01f204144038c2291070f1c01f810502720d5c441809728fa0dec11a96052a46019c0bb94592e2e07bc7dd4097807e03e4082880718a6041401f80f915da201ca5294b7080a317c4428c7718d253846b68647012e352642f8c70812f185c2ca87b7235a35245d38bf9178e0ec40f19335239a0cbc19a8a7f012e1c6a442c59529c231a463b8c710f6e217c6b686150c8e35248d6888518a537ee1a6895c910b1edc3448ba717f22f1c1d881e3266a47341978335144a2ae422c92591179220e0828357087a096c44182d105da54ca441c105087a36641ab84031f8a2df2403c357082224ac4968f4f19925b3417888052bc104e601f80f91ece54ec09c8c531d62339c63f94b705361b0c49b8ae11ea6317cb1b8c76827304e4a9d80f9007e2bb4082835708224e9c4038297110a102c441881d18d631e45fd8be32b9a5d72442c0150d36332411795e0910703e409c810508224e9c403855d2a7600fca4d82971202006400a8f6715da0d5c205881d1e9e578410e822f04164c5cb3392d50a8a150420e949d089e220c0448adf09923a843b287b509d2191c95d48078272041420893a7007e1abca9d8f6701f20d5c1de8fff06f20dec2c98b51045e082c1048cc9262e4b542008d25081614ec20e96430cd603840998541106e) (ReplayFast.packedGroup 6 0x1f1c3d7952b007533463e6844a993b12f49a84b2d807e23e43a6874f0e862cb2554c4b924a1215e01f88f90e9a1d3c3a591630f9e34622ecc03f10ae32742d791ff0bb2558480e9237227e2aa47f68f03259a543ca0f84810a721ad481a954905a1199e00980110071176601f8c9d23fe16bc2ec84c72ded176634c85af0bb21d2c682913e8bb3332434c85af07fe33147d48d0506c65834668941f0bb2199c92851ff8b5e32f43398cd1227f1d343a7803899a323fc6628363283e544a64ec03f1552327447d874d0e9e020c0bc9561197a47fc6644c9d955202240438857007e1f3425e8b810ace334489f9561193a00646848e2f26a13276a749237193944fe6688cc929b63d32668caa9007e022404387cd1702159c44984bd10ae32f489f960d010633446849351094a15142058c7f17f23ddc21593cca27f022404385b52b3619c2668c2651d3e3d8c1d1856d2ba52aa642b803f1552558466888f90e9a1d3c596d237247600f401b8b2c99a32aa4ab08857007e48f480e87cd19a2494425c960d2a1e23fc74d8665249a2292668d561227e48fc0098011007a334291ecaa92ac200fc92387cd1226494425c960d2a1e23fc74d88a52b7248f41b883faa4a31ebc3d583251149491eab0803f227e39dc3e68cd1007a412444a801099a3506c5a64aa990ae00fc6688aa90e9a1d3c3a591630d32559c2c88d05007a4d428b1c03f0e961d3c3a688f9197a19c4a8c803d0a6a4d42554ccd1007e2aa466483ff29b6331447f960d0f9a445625c933a8ccf3324a6d83ff0902199c67a902d914a491a7e0c86118393eae88a8c549e3b10ac1fb4aa9807e32f41f887cd155223f42da950f1d36229491e92d49d371eb413182112c324dea668c857007e1f3c66888f90e9a1d3c3a58d190d32559c6aac5911a0a00f401b84ec9a3332f43389519007a00dc29a84ec99a300fc3e78cd11992536c47f83ff2c1a12e468c87af04ba0cea1ffc6992726332434d8ca7058a0ffa668c03f0f9e32f41f88aa90b6a543c12c87ad114a0214aaa44d9922e13641534aa991fe19c43398aa92c190fc666888fd24e220fc286892f07e219d2668c8ff2cea3344420892e9a33332423b86670f5633d445243f9994e0fe2554c47702ee265e3d790bf0f55215e01f87c1132e55843a1835711fe16d442b96791552127c81648578f821d0c42b82332a1d2aa6b3c849f107638ecb394997807e1f043a18997010e02242258b1f097a4e5c2b38d1915524d4465e849f257e4e4c7e04d198e86286412c94ea963f15b42b487aa95531a64664939329b6331496e4997807e20443e08743132e33248a294db092a583447f4997828605c46c7951f0f05050e33a8cad0a6e525201fc097007e1b746aa921d0882251468386450c82244448a87d90fbe160c2c288970e461cac428869109ca07b40a184ea90130f2468c47e18cf205e41fa92df11fd160e2208503887e44a2081c7e11e39025e01f80970db235542d7862b0c1a4c14322896929a60d5c25d8d6d0a06568c47f8d792cba594204bc03f132e00fc3208dc11ece00fc9d593b522c6025c703868f19f5025e01f8811012e040c2c192c510b601947d58b1e8b071a3428696091d36496c2278d0d063e2b143a8881a82070d5c55487530ea22b140bc81030db61b7c894925b063e160c7c840978e8a025c554883d2a724c5c16588092c12113a554d4a32aa64c34a04844f2a7216dc5549608a2c74ed49d5916324a21044a6995a2a2c74ed49d5803f1ece458ca278e06a9031ce43fa54598f763b0a703ceb129a631a463f8c7717c22fe46388e071dca53c2a27c0972cf14f36a698c7f18be31dc5f092fd18e14ed66d0803ea75700fc9b0c6411ad94c36a519553089e54e436f93c0a5f7162c8f552eb8e8e1d2404052e98b2a4972971c9e301014b7e3a3874901054afe64e84950105278e1b289e2a2c71a3c8b152b18492219c1fb5259a58a0fac02c853b0ce949461ab8f1f07f605c40bc8d452bc12c7e17d8b1ea47b32f416382bd2c520202912c745058a47dc40c5163a5d224b28afc29b127145163c382fb0f05381e14d8e06a27f41ac0bb95611f6e01fa835c085010e41aa322c68f1d1e451420a93930a82337439487232c1219140f6403f807e16bc04c86ed0c5e5afcaab512b8e8e3de287ec06700ca216a846c32510353fbe6348be117f209247f74b1b96362d7c5cd897aa07f2c4c5ab8b9312f500e601e80390c2540b62a387829fdf539ca494feb9fd631fa7f4cfe918053fae8118adf14063f727f4cbed1d3a2f527eecc0f17c23a745fc4fbb8b5e0d5c47f855d007a05e408186ef26c2003c06083731f213e663a48f029f235a842004eed91ae233418d833e906b4b8c49d4583a06e205a281c5af06ae23fc41a83bd0ee239c410785030e8e57ac6a297170b0538ae7728e8c966703ec30749b78212475a04cc03f12d202622aec36322c50d162d7860b0c1a26dc25d8344837f078c5e34099837e38ac77680991f2215745998c11220a31ac63c8bfb17c62f247b0d5431d392cce7768e2b1f220264a67803f037e355437786b72a7616bc7558adf15ca280c4aa8acb1666219c790891f084a3c8c7b095a3094e18bc307810b1c7e3ea49968eb69f23432401f4f398c3a078c38c88bb08b914f627884ef0a7a1642599cc4b2baa)) (q (ReplayFast.packedGroup 6 0x44fe87a913ea2c74824ae450f58c7e36ca7f6c9110b5246442f290f51fd944fe2d495e7227e23fc31d8d311222245442884e506d6179289fc327227e579c4a486ed25e6349c2d480472ca2214431d853d09ca13ac66885e0a27f3adc5b650f58b522444b2685e4a05b1bc46ee501380ba34ea75bcd311d6d3fb642884e49aab1f1c6aa4fc1912a4a821e0c25f0782438c7c94f03963e11dc4cb4e9ba7ba2cf2732cbff17fa521c5f2925d176535a644a881a807700f401d8081203a1ec43a588a487df03dc9b180f7007e0fbc3e38e4f2c923556443937a900f4e0c4f143ef807e1f3407b83ef0de200fc6aa88071a32003a26cc3c709b135563a78363002252fc44e8e9a900f00fc40387431aa9346621f939c900f03dc1f786f1007e34649bd8891100e44a268cc89d010212e480143ef81ee00fc3228d190f9a0fba0d0c1a103dd346601f80f70c8a37740074645887e4c7a1f7c03f07de1d3c07b801111362e021f7c3ef01ee00fc32288f90e9a1d2c3a1803d006e020c68c8e2f09da334629f85908c8b407428183f3263e004a281c89b09861eaa1f7c0f7007e1b7490e8ddd0c8a140a07bc03f01ee0fbc3a6874f0e9633440bb81d11c7133467328d6919a2514401f87c707de1d2c3a7874d11f603dc78186eb22c6003c21c942a9e071bf480d90130ade15942b981792a2e1ec418d92cd04be0cfc92b805911a135a67328cd128a200fc3e383ef0e961d3c47d88f901ee458c0bc8d690112222c80d8f911f821ec45ba8f029f83182430180c106e6245a70bc74311f212fc3178e170c1e245c09b80469ccb00fc9188cd1807e1f346684d69889e0c6a668c03f01ee492c668856f1ad1334601f83ef0e861d2c3a7874d11f603dc73280890aca15cc04181792a2e0c6c7178cd1089d39967328b75206a1ec2732ce6526f61ec40408f03863a278a732d4bd06424b8a71cc08500fe0d9418d4dad9c7200426b4c4bf0df9215e6a2840087df03dc01f83ef0f8e51441fa885706c638e400886df0dde05dc0e881cf08063edc7b182110f5e129c7a68cbd8b2647fa42bc03f10ae0fba554c42b17f10fd62b785730f550fbe07b803f197a0fbc1b18cef0cd63c0c04281d11f6e22943e68e9a87df00fc7328fed07ea00fc7328fed197a03dc1f7817703a201fc6b487cd155135a61ff8dac9553399465e83ef007e3fb4554807e87df00fc07b8fed11fe44fc80e8d69132e1a3c23b8e8f07de19da732ccbd01ee00fc7a688fd0cd63994781808503a2100c7db8211114a48aa781c011058e100c743c7cd07e539967438f4c9ad31bf4a0f899686375604201431786360c5c3d64d05863a0c843d6471d8e3a244265ec0f7007e0224b08856f0ae61eac3e78cbd11fe33146b44cbd8112021c47e94e90cd609949764cad9f82307a35ace65182503de07b84a9a4be00fa19dd0f518c10b0e265872481ef00fc161945101ee23e43a7874b22c605e465e83310cf24b3404485050d690cc60bc8d05197903de01f82c30f8e40b471c80f7010e48da07bc0f7007e0b0c3e3902d1c720d8ca28833b083a0f3c1f9964302ee3d342c985af09523c0c65692c5081a496428f858d067e0cc43d488d0866310140fa87ad10ba0cc2656c363002a100410595e100ce54c46564f03802a0f1c1158f0289530d8c0fa87c7079e1eac68487af10ba08442008405258a147c198cc7f1eee58cc758893915be2b8c5728dc31e5a2554a418c53186a2c9c5d38b6b18462fe45f0812f24764a342f983af08ae03c4196833121ce39542548cb0a3ff47fc91dd037184547fe63f8eb123fd03de81680f7058540de6298617186940b601f82c310af1f1c6aa46b58d6a0b440d5880485870b0c42b88f9007e1d3c3a6808302f219e42b4856d0a6a1d0c65e8e2f0112021c19d844f0f9a33463d8825f26a1215e19d8857007e0b0c0448087089e09946684b2d8582100242bc33b058653a47f688ff2c8e020a161c03f058640b447c874b165a215c0bc8d05ad8a3412816c03f0f9a0cec81696430586107401f8f4d0b5e24447bb9037206a49443d684cd04b2082471393cca06f00fc1f9817706c60b342009037293a016440c502d807e1f34816513f8f9a00fa816c03f1aab3d34683c5b50b6e40721f9c99716ea341c3d642c3807e1f3401f82c30e861d2c3a7874d10ae1a647178d54858700fc3e6833b007e0fcc1b18cef058640d43d68b7502ee40b281ac327114940b601f833b07e60d8c108841108010fe648d83f88bb3218448d881f0e660fe63f9965f1f110b0e1b1934905860b34497840102e2329a1f9cfed07e60fd62da88112a1d0fce7f685d911fe33141fa86730cf21a6c1f9950f08ee40b419383230f650fce1f983f9269e01fc92d4fed8b6e58522ecd01d0b6a23fc7f683f50d3619e41fc847724a10cee01f85d90f8e5144ab090350b5e44fc70a960f067540d62ec94512ac200fc3e39163206a021c044923791122e028ffcf772906314c61a8bf925ea17ca8b1c74d0e9e2b1281ad4512ac200fc3e3833b06c638e474d801110fe05dc1fe84030416084481a8067035632b281acf5d1e060f2408781f303a53c0eba88eba86775144ab0803f0f8e40742da8fed1e0611dc19d8679111605c43d686b5062e151c29f88d0a03b00ec01e87ae9fdb19c43398177132e11dc01e4f03807e) (ReplayFast.packedGroup 6 0x34946b253798f821d0c4cb4d6585ca050437986f1005600fc1f78d652e961bb49f991e50c2e165435b929d22a643c453c42e599760506015814105ca00fc0318d01805600fc3a586f30de23a1a3bdc839221e1dec3c44cf591324de2172cc7b265a05060158141111e0b9401f94230f8e0c8c18c89679a461a4e3d884d31c590b960a0966118f5050637686b70056050401f83ef0cd6259c3768141005600fc33582e507de1adc34990f128d233d46809383275630ac3de8bd0a757165475787bd2e213abe5d79153179533661a48cd89a031ed460287bd19be2f3267ac7b518321ef466f8bce85cb0504335802b07de00fc37686b705ca259e60f8c4f291630c46368c5b1816185c48087330d2643c45fa89671785201e4868bf48cd700ac01f86f30de21f043a183f327390b96335802b02820fbc01f86ed0d6e0b946268c2f1812165430b869321e23aba172c02b028200fc3768807028200ac01f86ed0de21bcc1f7866b0d261adc3e690f127060b9467a8b87169630a46158bd11a022eda67ac5952e2238cc44e830119ea2dec59f8bed17962ec4680d39d103e1ccc480841d07e64ea492b8a251452027c7508f2d1a0133d640f873312021654491841f069224348a98e1113722ebc5798b371776289455c82e9066e39840c78cf485cb521c6018aff16fe2ffc6028bcd17ca39945d98e3312021ccc40f833714c229a46e181e31e52371c4aa8a7f08be4564344876505ca00b29c1c14100563a8e6b9803e9c2324342ca8a031b86270c1c791830e5e384267ad04719e533664868a828cd700ac0a083ef007e1bb45fe866b100f43c4a34466b8cd61a4e1de835527a919ae6098c17113a2f9cad987cd21e22ed47dc8ea319b228949d48ce7179d050637986ed00561a4c082843f0cd6050437f8c8482831a4c376802b020a10fc33586f302821bfe1ab88ff100e4dba0a0c6b718ce00ac3768c83186630842ca8c7518de217c39c89a5094e5234082843f0dfe371cb038c5d103e49ec3b28c7b0906087421f866b06ae1bc401584111b5233d458a969906f224bc0b880df028204f4b1a84ea8d2700ac3768c830d6e227468c8c0d18de31d46198c21124616549c194e318ba1a4c39987bd17be097425393ab18665184add8bf6a707227437986f127051a4e01586ed1a323034349868b28c11a4e6378c7518ba207c3998c2129c630cc2ca892318a22e8c5b3889d19061adc9da8bf704ce110cac28f790d26096c92b80e117be027c2fb8a611b86371c53f8d019cea1d943b1928d1a014ed62ca8ba316ce0d244e289bb150646fc4f68f2d1512129c296848921d24a343b2825d01e242e45ef53ab88864fe2349c3550d254e0e3a193190f86098c4cb94d70972511237fc85f0b2a1ce44d284ad095e2e8c5918a61152e43a465980e1047e33a437f8bf684bb1f4412e4d01891242e267accc90cc233d2335c8fd0cd63404a6b536bad5e27a29a4c25f26f94b8e9718678a62f221c3e487b084c3110c130835f07554c3662d8c49177a2f5cad88aeaa60b01649b552ed98d25d4c3c8422d8fba08b2975c221178945163e1874322894b8e2b4847705094936b6d924c82f7019c284807f02f54ad611992b4a5bf10fcb4e52dd83c60ec493247f98e8623fa3fbc7f70ff100ae01595e718f54afeb3f920f26d514b629685270e214a86638873318bd49c625c8480a4b31f9c95d52578e9a1d3c040524d8392252a88dd11b28b9491e40e91f882eb05d433c473b8d2a2104b0b459f8e76167a91fc3bb074908c63a482310f0948f66c7806b125e0be43c242c786c6004416394bf07f548de1e2936491d70bf4b3347f791d61fda5b0c08716c148763a6874f00fd482663b8ec317c147fea6a8bf88ef71dec272513f913a2512885cc7718e2407c62f502591365172281c74d0a0500ae31d8ee10055404e6298bf9186a2f846078bc7066e53546dccdb923453fb6b908bb2845308a428c828500ce4b2212ec25d0f6136d61ab8ff5081a0bb42004b8983c62ef25b0c94b03920a1433c8b4188ee400a4c7cc7718a62fe461a8be1181e2f1c464c41f2e3a4ea2442c89b2a0d20463a688fe8d27110cabb468b88864e7232fc35f19dd0e6621490991edd0d4e0078013006d09e6b728d648267232485f888481673e2c2238b75221500ae97980b302660e0c8ee835326c610f4015827886a716a4059813323ba3c341a98949005655921a9d1dd088a0d4c4a2805d112e244c00783992bda4b4a1a9c4452a0504ce059813326c620448128353016604cc408868b0cbe2512345c6f10b05197e44b8582826704cc31b86dd2e3504ce786868b0166197c09992bd1b6a011a345cd810dda5aec4a2465f9292251c01586f32b6904ce2d480b3202e3c349d98f8b0c76244402e86f31286111c18f81330bc2178c5b094fe82674ddc349865f1682164440b88fb1a4e13ac02c82fb131d02ce2d480b30de259244a489450ada19c49bb868b1fda10f43f08133078e5a42099cb8902653fb605986f1202502ce05993b3114625144a386f31fda579c2c14fed9e1a44a275bc945128e1bcc22340b39d6e4ecc0594eb78b521a2ca7d86dd29f902ce89f89470b5202cc47f863b122a0dac7f640b3887e02cc78692eb10a218ec48889151fda55741b98375281e4dda059c5a91d6e23fc059863b1fd9))) (q (q (ReplayFast.packedGroup 6 0x81402e814100560fc488d88970a263434a7494ed0cf24b340b8817900d60ffc55e43f1a3be5174835844107e22d821ffc75128b50fc60bb8fb707e201fc40689e287e30ffc1f847a592fa39544ae87a501e2476a102c20518f53fe606796fa93471d3c59e46ff84721e2a102c02b00ba1bfc102810502824f3cae296db087a268a7ebc18f2879268e20892d51b5205c40bc94092c2608443c7c2ed05a11bfe102802b020a1bfca288c748cc74d8c33146ff840a00ac0828bf700ba0504455916b0dfe0eb41d883af178a2f7c1ab841129de033c1bc823504563324af146ff82820174102802b020a22ac8b5854b186630842ca8c6717ee31bc6288ba316ce2c8ca468c830dfe268c5008a61152e2adc91c94f117be0d5c2088fd708220d5c42f8367291e3ed4a82878f2132061404f834d28ce517c7fc91c28f1f217c873948f208e326445e882112b51bfe2a58087115600ac0828c6718663144a468c831b8e355c551835708221e3c5328a691b86334c4d5895514fe53c45ef86ff1faf321411c8b1506f2030c1e292dd17891bfe1e7802b184231445b38b230dfe523c36281db08524a3485f478f88220d5c455802b184216546338c5124721bfc3dd8c8517be08e458a837901860f145e2971701d64b746d485f9134210743c7962c8dff217c1e78739005630846288ba316ce2c8c32586ff140a3d4c66990e71966523ca82898912ca01dc64c8a33148e27ac86791fd1cc6236c8e691971d791bfe0158c210dfe4be4a714d9b84720f141bc46ff879e00ac6108c5117462d9c59191cd18ba1bfc20e8d9b030a1a246c78dab0816030c664823b1629366e42f923f069a0d2c7eb8a9f1dc6255455c90e71b364434410832f005a115a91fc85f28be0e3c00180052a0a093c8868ee31572439a37fcda902e2363c37f866508154736208835710be1ce45d18b671646207cbae876517be087458a837901860f146d58bc50d12078c8e68ab91b3545ae4518b6128b935fe2578d7ea1cf0cd441188bea17f456422e833521cd3f5ea828cbf1965366e8de8d9b117e22f40ca918696c311044a54229849e046a102c1411ee631d4102822918de3f5c6068c510282017462e8b6105ca2f7c85f902d28b944ee40f892310ca0ad4761970d1a1542fe19b881f124611144a5885d1d862adc5608aa312aa342c07e8bc527520f4c57540fd86aa03f2812d0611ab239d25b0d3f9088a2d827ebc2050e8645ac114805d1efa16d47eb94e922753f5e1aa874300560994119821b2ae20b4a7acc25f28752d869f8902d23ad03f607e923e961300d40188b091695221622e818f10ca4c22102d1f304090cce4118333117d1e964c28cb101e249b2102c1411ee631d401596070452050444294611ee61e34641805d0c962c8c5b38ba318a251746108c3318de2fdc62e8c0d035e16541a48733103e107c49188f7138a270c5048a5b13da2a94a6a9061178a157c1d683af17be2d8402287d110ba4c1c9f387f50fe608fc3d282b5056e13d41cb8d0701e245747b6867b2306081475e455f8692165449189c3154a27144f68a5b11ee2554504841f0722157c07887f50fe60ad415b8f6d270635fe36091828abf0d2420f85951fae157c9c14d5bac622fba5b0c7d116c223e47ac8d068453050411485f1887a2522114d2f90452110402e902502823dcc63a8d5b02823dcc11484410be200ac02e8c212c0e0b9462e8441083a0f3c6418b2316ce2e8c628945d186631bc5fb8bdf0a961ccc40f83af1f1a2ae45608ea11cf2255473a8765032249846bf4d5b82823dcc6ad8c749aff439c016832d08ad356e0a08f73045211042f8802b00ba1074610960719060b945918b6718a251746198c6f17ee31745ef88650e66207c1d7833706ae10446ad93710e9e3f8c58a8379019e0f326adc41106ae165425e854b079e1ecc47f8269042208246bf8401162a15d406185770b02356c463889f09162ae456082d71cf225540c890e69aff19bc2829393080117c602e814100561f449bd8b810a0612f42f888f9262235fa74bd18708b917c63a78259089511de63a82e5a0022f7a114c1411296017481281771b510176015805d276a00fa02ecc7b28360504a079423186616bc042808904525bd42218899113a42fc02e932525a6525429a8a8f08ee295c08084ed04b6011a114c22911324eaa114d41b181a2fdc20f83490282503c63a9423186616bc042808918de3a5c172805d18ce1ce442f944f04520a1452b860d094e13343188bc5076251149b7816f1b1e1e2c11c8bdf0f7617c274bcc0d18de248c5fb841f069231d42d7802b18422d9c042808918ba1ccc40f82e518ce52d4642885f2eba513c1148a570c1a129c3188e5b178a2a5c54f83b11b8e28241c7824d1d2d513e00b944e85cb16bc0428089263e227425f832314ae0b94114531b8e864c6aa4ac089045209840405493846a0dfa988ce470a6a4f5498884e8a923300c20f8beca90f3324b14544f896e4d32a1bc0450b8150ae688823700d548e63629238a84700ac2f593b5020a506e0a0843f1291503e4478944a707366c9c18c98a8130d541d196e107554f7666b94f0a7ab14d4a1b53b5913a4eae0a08944a70706446b2d687230e256c20384568de3101c4ad42e5802e1d343d985b508ee4b4a0a0c2e50de21bcc0a088b323ae) (ReplayFast.packedGroup 6 0x53e06e83c90c7e4dcc0a74315867e0c5418c83fa93530ebc1248cf91de9259e2cb8c4692af24ac491c9290d8b1a8c90746c197f62f241d881e301d61c045d58b6f2cc231e4a9d895712463044a6a9153140e280c36086c513522894096954127524fb24abd1051247579c07b48eb91fa44b2429c02b1801200610988fd11f6112c3d688951002457400847a38e8a47dc3c4823b0466467c29c806a836700ac3d141b1836606c41c84693866e063c34947a38dd612fc92846dd878a214a102c57d044a273c52840398e66207ca3789de805700ac01c86dd040a00fc1f795cf205a2514b5e8039040a00ac01f87a3005608141f780390dba00fcb8495cf181e2fe41a494e5186a2434611859529be529495088f714125354405d0f1178d1e8e3208d3e840b00e410287a3112e46ea3d1c0390dba08144a28949113251743d18c7a900f0ec45e2480584761e123d1c0390d1e46ecb76949c8f3f004ca5c46f391325bd2331c7c523f1081610286632c9231d2331c2051156198c63d468b92ae0df2331d02d00721b7434596f8840b0814a2e866318f51bb6009800f00222a12349c1e508b91a2e01c86dd12921a3c8dd856d19720fac747466380721b744a4868f0392527466e954c8abf27a4521969487ff0cdc122915b08b90d4e5078e05071d081601c86dd23760c9c4a441418886252202ed4a11b2500e6015805d007200fc03188911a02251201cc14100ba00e465d8af8828331ec02e803915f233d4a80405d807200ac02e85af0dda25144a4832707fe08149a3964907de540202ec039005601740a0803f205a0d4c89486f31ee653821a9d39d113a0c8c18c94e10f8e259a0a1c405056e0f7a0a0cc7b00bb00e4015805d0282050c01f902d0d163554007801306a5050e02e803902825404b24976328b905063798df080bb00ac0a0803f205a01740a187c71a463dcc44386f31d6e251c5ba83190d25050e01c802b028200fc816805d2992157c4a4894510ba2274223922d0286198c664869b0d321e7c5a487a32d9a105c49595e1103a23f41a3867909ea254ca458c0b18da316c49189010e66270c55287f28f47254c335c8071861157e0158039028200fc869805d0d6e1bcc2af84470cd653243cf89531862522c6058bf522a643c45e1479f9852300c2ca90f10a09157e3798039205a4e74893800f06a7004492091e4828300e4b30950080bb00ac1f7803928a2540201cc02b028200e401f8f7b005600e401f814122f600e402e835300560fbc01f814112922514222888721e231dc673850f981e561c80943f1986a47fc5e3417baa62578202ec3f1007200ac1f7803f00ba05046ee8013002205ec47c8e8682f7003c14292d3001e05ec28c43f1828225221a9c02b007200fc0a0894512923774448835303920fc40a1c7c10e864484515814300b238221f8c35307e200ac01c803f028225144488ddd12923dcc28785b50b6e01fc68486630d32559c2c893508a1f050401c894906a607241f8802b007e25144488f73295e19e429a8ce726a10d4e1f8802b007200fc0a08ddd1ee60fbc02e800f116600441a993790f9a4f543d788f925a50fc60158039007e05044a288911bba25243d18d0f0f3e072448884cd07e24514664814287e300ac01c83ef094e05044a4803f128a224468783ff088a1e7c488861503924b8c2c990f10662134c0d7841d10ba3dcc3c683f10a0a157c287867b0cc724a449688eb2939157e5fa8bef192e2ec467386631795143e48983ad0692143c4808ce718b630ac5de8bd72a864602287c9110c2a244c1d6850f0abe238c4919729185d157e4028c5b185624342af4805900a30c44869728900b21742af890d20ba207c6738bd10cc73e342b4cf512751157e1a4972921e6283c6738a2327522f42287c349176e2f045de8bc315e62cdc5b9890d12461ccc40f91d30916157a282cc2917da31345dd8c49121a0d2449194d512021ccc90643f197fe30246058be5180a3dc45d9881f01d617e45328ce71ea63e345e6433198262ff45f38fb92e2a2434577417593da17e2082d09d019500e60ba8105066200e428984bb268900e61988175020a01740a0945d07e2295c9a281cd0a2a00e47d643f1a8ba251425b8038866305d4082814106624d1c4a243318282041402e945d07fe25220bac1410be205d2168d3fd226d05d663d81050b5e01740a083f10cc605d47cc83310ad2295c40585050a1e4e4cb4495ad100a05e46da82d0901716bc2b480870cf205e49a64331820a16bc7cc814100ba198c1f8945d066245ac0bb8abd0cf2521c547914482eb0fc42d78b5514ae4d8c405945d0b5e05d45c8933f0cf219cc2828db519912d561f88b55097645aa5aac5af098e1314a2e81770509211e42388d08fc31d0c3df87aa8ad316bc2b885690fc23eb2405d699269905d62d784c70c62182a01cc5af2a7a405c40581750071278e07f90f88ccf3fa462542a1878a0a821ffc5af039a07249718a56840b003c3334105805608141ff810511221d2c4f185132db2206c1f684bd0f65278e10283ff028200ac0828c511906017463d874b16c22fdca23945d0392070c5aa8891181a30cc4f1850d2a7a483cb7396e9194e06b406180d925d53ede0618fc2845321ac1144b79842209a25b0d44711221d2c2228b7893c75274b73867887ff)) (q (ReplayFast.packedGroup 6 0x2454a2e512fa36a1a7c17e8928a013162c8044feb8d3e178a78ac8130dd9322e03282c5269d23ae1e38e5e873f0e7c405803f18a643dc92e480bac66202c629439f98a649746b690f718d22fe45f0824918a6497431285a7178e078c1d896331e2a0e7c64587451af24a0c475849b16e1322e31285a717f231fc4838e070fa6322a1cfcc690c4a169cb198c5f073e3fac1ab855d2022498456280d70bca150c6d14f1598fe10ac48388ef1d6252b48a2838f06ae280c6bc9011144a2b1422c84051e29322e89787470e9212846458ac49fd72f843dc8bf9049231fc4838feb1fba1adc50293bb19a65a9a930c6250b4e4b142ae8f15158949763808c35178e186c7d0d6331f4135f63148d7c89e314f42b384f0a47f0d549b2418d831a4a6a304c609039e265a916c0c90b8d0c4648e8311126d0c5672f83bd06293b161e483551d8a42cc0e181a0a2ff12fc780917f0ace4942914c7431b12487699c87aea43308e43c0804709e547fe6bb911d01fe500a4dbcc8d098a097c3e2874308963d64992901d06be3d8c99189b6a1b3150c1bf95310bbe1ab2815d02b1d56415cb3094ac9e830d2490c8f4123fe18645e78c1b21b2307a8ffcbbf23fe2eba90ccbd1185a43646184f4186923d047578bbf23ff43645e151db97f630dc6128bc9182218648a951cda40a021c82691cb8e461cac0d281ec90e713ec43987f2a3872e2c0158baaa3771b0c35c8bfb00562faa475c5a716da09dc47f8f4d2066126c3d188eaa32f07840c4845ea15342a45714fe38c6e472a78ac357002a035c2d68f150bca178c939854300ca1ac278acfe31e291bc620486f0a20f31fc35e8c44a20b2fb45dd94d518053e865e38fa117f1424e3a7921d24ae020c9bd500f967a02bc74d4fc986aa0ef480d8ecb1eba36641328329002e403a7d0cc7f29060a3c6f08dd995be280c6e18d2290af1d3442b4d239f923a4a42bc46f2451203e2828c02862b0c543178d2290173adc5e38bf9184631fc62281e30c3a1af47978e1a86a743c45db431582ce0d4c407880b06a60fbc0b3880f042e48c475b836920a60c5408a94692c663ddc0f1871514f6353442b8c371bb22fa242bc11528d258cc7948bf8901f0d5c954841112563714a98819f10ad0c56918811528d20d4c1f7836920a60d5c7bb87c7185231545f68911101e30e4719842b01d625ac5348dc314122b7c1ca8b21128208fca65885d0f6210442699453062a23521a9d23102ce1f1c7d090f128d2424cb308e5f20a60eb4882835318522fb48a98c0286a7441482994691336441c1a9887f22b730ac4808c12a20f2ffc5fe8be5182230044a8867d1e510d4ea34906d20a60d4c43fd153220e2f9a1a9cf77186e2fa4b968349131637848798adf15ba21fc5018352a20f078c8a98bfb17d62544837867d1e5d4416829946913362ec45e48bb317762ed45de8bb71772415c1a489511bce24049458adf0e66384443f8bc0a12748c47d090f1220a424c5e35105a462314a849d633133630d463f8c23295a1b0c6f18adf1b8649745fc4fa186d25984a9b4f758d86378c69a91829e97441c01583689df710041fd81c924b539be20e83fb13352d2613487b086d30da45a48c1293374414aaf959888f310ac5f541678f8e244432084790fc2221c3e3816725860ef43a1823321c225a44888615108620c4758885d108a0f241d683592c76456cb198f7718fe266c0619633178e2fe42159483186a5ae473789a093370dfc7fa90cf080a266a23cc7430f8e059c1198787099a24421b4cb491f41059e0b387430f8e292466f8913232e11bc23c8e2706d223fa65ecbb71df630a25b4d55f20a1059e3a187c7203a0d6cb1d8a491222465c31d8641099a424c3e38743203a0d6cb1d8a49232e129c48983ad12223d2cb1f924300d6133425e84d31bfa389c1b891bb001e09a4a008b6910ba3ddc65e816701c207347ba8c7f17f24e1456f8a032136303a8ddc3171c59465e3a192190fc1266e5728955178e2f844cd8c0e9e971f1c3a1901d0b663d2a0b3c35b02ce53ca788c90712722b7c5718e791e5a171460a8bb503c63c428adcc2922b62fb48b5c3bd1cbd456e3f0888718aa241440787c70e8639ec5ea87af047e222c42e838308560ebc1348233258643841e48843177658cc07594c512714516a56855d1d61449e10b8c7f202a24da890d2c5093a450a88dcbed0d7a2faa87ccc0b180a2b4460350cf9e6a566449c4b2d86c62cb285fc47b11fd4276ace806aa11b03ac486861b163937de4148df6a0d724b44208ef6a0bb08ec035502da2a62fea809c40907c13fa612f8d3283bf1a040ef4fad88c612c2170cd1b117e07dc170827527fd3e6e8a58c209ee3306461d867d18913ade6228c530cfa308a747c6e127a13a1e495892908263bda704c741141d381624e85e887831d2c3e783c09be355fc2e44cf19d863c9479a4837984a33c441b4d3f963e1462687c3ed211934260e786f89a03150c3564cf9897212542764cf580d6363c7cd4cbb91f623f42404cb9984630d4622867d1c251be637c802b0df92d862a386ac96ab31d46338cb318dd2af65a48abd0b8d2d262cb8595184d2be62c584eb1c5e1c92577cc41189e2c746184abd8cfa3112089c01702252a1619684212345295e3a187c30f0528ae49485410e59273e2b385730e55) (ReplayFast.packedGroup 6 0x48542c884b5127e348cace8047217e401a691c78d1a42035c06e8d5500d2164425a893f28ca42fc69144b5a42a00649d384c9008e13ac2ef892c86871e3469080dd1aaa035ca32921514d6022425a893f274e011c117953b068624b434a85df20a635bcb1082fe9adf1e3440e8841052e37041388fa71add3706a398c789adf1e34755829b15be2b847908a031ea65c043db88bc9aab3be4035892f0a8a178225aca6b0f1a348406e9465242a124c25a95c90bc2414c33d8ef91a46567402384ef200e54ec3da857720225374a42829725fe5734a3990cf1bae2b84b7e8f53103e4722691c4930f1a29ac1e392bd2a7613bc80387b50aee24ac661881d29ba5214ae694731e4e433a690c8f10bc533f6044844e970b0d5c20884012a4601945c24b8d9ac6171a5c2c06905e21ab42054ac9877a0dea563c61b1e512b1630d859d1e512b0e73c8daa95672efc6358c3d18362fc4625829b123a187433e8f1094f31e042f44a7581ba329a537c63b2b9129ae208892d14de29ac015869501ed29be208892b125a151c3198357002a29b4661806b23f602c49b64a6d80ca06a49394a6b882224ac49685470c660d5c9c082f11df201ac0bd81a9041649ca533c35702fa3e442278f1e927f020c040807f001d24f61ab841114cd238e49f88e31279299e9cd92d4948b189425f87cd1e56287e826853c93c30ef459c463386ae1044495892d1a7a363c427819f2a6208cca9144db9da618cc762810109b61842459c6bd1fa10176371805c8e77105c49546ed9f8e306232ec52d0b850e6642f945883f724848d840379b1e213c41c84151f7d006e0fd8e868027329c4974011a8ba003e0098011001e197400d8037028a253c55942798d6e26920fdcccb20d50516015803b006e004400780130cba006c8eb8cfd12a6479456289571d9e3f644518947088e3da41ab9381125900ee0098011001e197400d803712a6497c8f2403784f24fcc008800f0026197400d91d7006e47940fd8ab3120a33f494e842b158a0514537803b1ae644f497e86ed245e255a01dc0130022003c0a28a6f23ae33f494e81fb1566197400d8b850076219c5988398828b0044009800f158a07ec55991d719fa4a74215827927e605148f98b8d0d9a2c8456f8a031b86348c8848a7883f700dc8f286410026004400781fb073335b453641fb8022003c00991d711662b1c13c93f303f603ac6d98a7883f73b845c28249075e004400780130cba006c3dd827927e6242419b802b171a167401b91e5028a291450f81fb13da17e42fb86b70d9e0e645028a031ea628944a48945083a217422e88c503aa47021ccc90907260e541a6834b277d07ee12483af12122784503828307260e540fd88f3069a109c1cc403d920a39a436690a0807700dc32091e4806f19740088013001e00f401b87010e762e143e6803a8e771c0432e80110026003c01e80370e7600ee01d853c8e771cec01dc03b00562e340088013001e18ec564867d0c8e29e413c93f30d7216740a291d711663ca4563473b8026004400787d90f1a00ec13c87010df21974562894511461cec9538e2f0bbe2b0c478d36d1df11cee01e803724ee13ac41f8d6e8077004400780130cba006c559803b170a219c13c87010df22acc00780110026197401d873b170a4fcc48286c3028a00f401b8a67126e1ed456f853d1d42370c323976511e229e44b5929c80771f3401d4a6784f24fcc55989050d861c0437c878d0e7624dc56f8ea111e23b8c53a48f184f24fcc32e80110026003c01e803711be23c42ca859d1592299c31d853d0fb229bc8948f092b911cee0098011001e247448d891f158a299c3768a6b007e16a434a873b278129d613c93f32a0a24143618011001e004c0a28a45143e475c45989371b922b7c6e185f714ea1e4c6748ac694eb1c0413c93f30cba05140088013001e00f401b91d711661cc4b3287d90a7a191c53c896b158d09e631780110026003c8eb88b3122a2b1c1e383ad07060044009800f227a2b14008800f0026197400d8337007a475c3088a750dc647944a990330b5e2e3471a8ac90cfa1adc0a28f0f14f2078c38a8a8712aa4ea422f841d04f210146d49279125929d6009800f0022475c4598a75158f34945634a758022003c009865d00362acc4a78a75007a475c71a8037116634845c28d2f14de449459887e514d919764b493b32eca4a749f9890d0022004c007803d006e197437c8e7b227a0ebc8f28ac91b82191c53c80eb1eaa2acc0158d55171a2e14846824914d228248a383949eab03ac14792f516213c5635c8f289d9b165c7668e1a9c6b189471a465d8c82197271ac5a72065051689481450c2a0044009800f007a00dc71a9009241e46d271ad45d028a004c008800f228a475c01e8d2927e6479430d8e34914f253ca8a479f9406289422e4145a8ba0044009800f159205149f986170c3247944048a7887cf1b341f3465d8fbe481a0a2c0130022003c3cf814523ca3c549204145a8ba004c30a800f00221e7c488865d28aa1f7c0a2479f914e1e7c78ac96928b9229ea2e9145114e479430e8e35879229e2453c0130c2a003c008945d206616bc5c6865d28aa247453a86e311561adc8eb8f55116634845c288a7120624dc5708f5312221f643f28a6f225244f471a9459103a207c78a51458c2a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x23fc7dd823d24da1d443128069057e0fbc28b534791f216c42d79341902a206c29d85169f7702241ab855d11fe183c11e926d0ea23eec0348517057d299e1ab8f9105960fec21c8b91087e0214058819b2e2e299c2d386252022345436c855d28c544461ab911106f20dec6a283fb080207249a08010a2230d5c1de93451a8a0b341bf933911fe1d4403f95ad01620ff49a3801103a244429a3c08723ce113a9a2c3fb08024b4c0e491e700214d06058819b2e2e05f42d386250dd64c4c9a053398b6616c403f4dbd8be617e435c8dbca64b23e496283730bc6150c2f25323866e1ef414153118e024be467384f1877a2d447be8a6b2bd63f24b9a428597c629ac6088bc90c3a16ec38084f125f20ef41aa92ff16a223fc7be8cef2bd61d343a58fc9201e5c5c1428d992613021ca1052ff866e078c30e88ab0e0254ec623905320da1c5453e8a8713fa25548ea8aeb07aa4ea297ccf4b186e29ac38092f889e316ec455870119ce1f34878862f097e011c70b84f10f554be68ed86c120a5397e33e8c4689b3397c87887e506aa4fc49fc825f1cce073411a844d00520c9c26c87b0a5eb1cc4244848b004a3b8c2cb891d12063e544338ad1138659dc49b81ff15ba2b844fe8aa31ea6475432991bd015615544ae89e91486140440f8fbd1a16392c68952eb83fe1edc39889010d061a141708a6327fe1da2170c7b710560b82362d2a70d8a349a971d5ef0e7508a64858228a5a710041fd81c9089d4b3643391eca5533cf467752a19e9e24aa94ec441087e00426efcddf12924e7437b8010a537305c33d8fc51ace4bdc5da946917ce304c1b48f28a25b51a47944b4d87de29ac35540d58c6e2d342f1912d01aa01fa893d12718d140ae8159290a4934924a69529198d62fec5f18e9d18214a0e1de92c3047249e41aa92cf071204343008f78a4f30d541de92cf010a07341358f5ca4ef0b34b384133a7ce021409952418b5a16ac03f88f9094208b2913c74f04c6410c3d651738e9a1314892c60b0dc240ee30786090c152d3634e93e295f3178c982936885331e143c1823b094601aa057c6152b82489caba8299015d265e5e4886117810a662d985b100fe23e414c8d7d132e2d3457c903b0f664f4c0e68d92a07709943d0810b039a252a4cbc5b30b6201fc4cb8b4d8f863dfca0c8e990799265e2d985b100fe23e44cb8af9a24a1ebc12c8046932f16cc2d8807f11f21f444cb87b31d3e08241e69216932f23f42d987c92c5e1f445ef804718ea1ed463e85af20760a646be85b100fe23e442e8c7b066e265c27585770b16159c907892b118a2be455a8d4d021207340e395111b52433a57cd4050022215417d9042932f1294717854515f224bc0e093f492473bdc39192a71252150442a42998b6616c403f85af11fa164c47c92910dc21b943718011132e49cc5a6903b2a92098c3da87c92c0e317444a9035208631d463783ab043a207c399951117ee1d9454489bb06920a62057d5752b82489c30a860f0c161adc0e792730db21b8437180af00224f7c08592612a923fa48ab87c910ba225481a8c7518ba31f45ef8c6f103e47bc14ccc0d25aa31ea057c0af0fa2185491395c10c16183c0e78017020e0d6c00a9273079a0ca2148ce2f0e3e13aa05bc01104d25842057c615244e5704305860f039e005c057927724820d6c9399125008e02dc14c829106f64f642b993d30df6248c63d40b7802e489cae086150c16183c0e79273224a011c930874b015e49dc05b835b1cce0dfc14993f527b215cc9e98011206a1bec190840322e6483c63d517380d2162c8b98ef70e5949de93987c91116498489287b1008e0a4c1489442a483570430a92270c1e182c0e7924124e71d0c3e19260a4830054913861524e60bec93692410fa221542a2854109d149ceae08615244e183c057835b002e182c0e7927324821f447a7885124c244940f6944306fe0a4c02c920f27b228ac2b993d30df549ce083835b002a0f34807526d85f608f2930c3f5132d4906ae08615244e183c30581cf0e96501472b522f97922ee401e8bb6a42f23f490b4f698e9622447b48baca44f12fcae0521598c2312435e8c3aa40f4a6458951f58f5a112c45251e58b6e16d403f51df97d619f45f651d7897e184a8e4d057126d020e7a795ef10a9020647d835906b6543a03fc07f01060204008488b9116222400851c18d9a3112668c7e719a213ca8d8c91f124a30dc0158c26a28f34845de8619185545166038bf129aa2efa89ecc490f7a2f52894cc3b0f7a2f4a85fcc5f0f7a2f82850c6f50dee12fc12e8010a0d70ef4690504d97fe0d245f45033877642ca80ec20904d1402606d86391fd53f1e5908d351cd13efe9bb96a89f4f110c222934900213da61f6881a9e4f0f1402287dd047248dc96185c11c4e0d6c24a901c8d67011485e81010d6607148fa4ad98c221834253859315b13c4637b86f500213c2648492269d9f4ddcac54ec58fba37ca755c0110dce477a20ace871b1e1a9420a892c9c6b2dcc5bb8fc5174535be22280109a4f24b43528cc29a475d2460f4d2198565c446024343a42a1e34535834325e624ac49680470a8e3be49b685d70bbe23fc49f85911a4e13aa49fcf8b128e15cc4a44343868616ac2d6893f125a12d677c85d7273d0d0e1a1878d1a4203746aa806901ae) (ReplayFast.packedGroup 6 0x1bb635b870114d61af435c8c79186225143d18caf12920c9c023906b077a24fc45187c10dd941ae1938f7f12264ce43e096db20d6111a6f7c773036a31d44808c5b0fb237ba835c76f1ef137be3b981b518ea31dc6f78bc30c3a29ac60588df122229243178bf522a630c26f7c773036a31d4480910918b51dce0da89010ee63174a5296611bde31243ef896922b641f48358e03177941ae30b890118ba29ac46f8115201741ac489483591b2236cab78951106937beb8c94a48ee71dcc63d81670fa6402c4b48def0b1e19046d792bd2399402e9d38bf918a631ec0b3803f188a31a447088d92cf639ec4b48bc71c662f8461a824901d6402c84653a7a74e31ea9bdc41d2755428e49490a3125502b607080ac9e6f1d0c79b4773a77e08ec42193cf0ee64dea9e7d3cf10861f543c153d1a67233129e7c84300114efe4218009277d4f2e1ac93c186b601fa9dfc8430faa1e2a918c8dd11b6208c15887f496074a9446c88dd0f22237c46d86550ca6392c0af81610aaa13f458149df93be105c20c8d8f24614e6e06c8edca22f445c1d5537b925624a490785430a7e1e2c11c8eeca4633bdc4945103866e26a276ec3bb06f534de86c892e96071fd441197448b7300ac3a187851c4e21346c7846f241e511458084bf0b712c061ad80d306fd1e8e3198839254e34f400481ab0f45277e495892d109e3bda402c0d300fd1ad64278804836b308435a81b5183e277c0b394a493bf308435a81b5183e48c461086b5036a307c5358bfd2cc24e6c60a44d98dce4dea0dacc2109b2492c61081b517fa29ac61146ed8c5e453425f889b0a7906d60da8c250056305435a939b1841136635a87cd184106d635a8c21036a3074430894f13be2b847a984d90f821f3c60c86ed1f1a2f3a26ccc2313be2b944aa8adf1406308449986b51602354460b8a6b09b12c0660989df15be280c61088e11c0629245da8e9317cd277e4a78c21036a307443086b511b2236c79a89df12722ff421583ef17ce305436686bd1826305c3158a6b294a1f041c446b598423b7460f8ce7179e306c0da8c1d11c223645818be7160253c41d78a9f1dc6282455c8d37071e309420e91031b26202435a5103983653249e093b49607308476e8b031b42532460b8c1b19ce2f3c60f87bb036a307446c93bf22062ed49e08ab915823b8c4aa8cb3275208fc20e8f5ca783307c60e839921921bb29dfcda1182e339c5e78edd183e0cdc60d81b51a464ed420e8a4920fe1f645da8c190dda468c7a88f8ca76b25244a396db270715cc37c4b0399ce2f3c76e8c1f183606d4691803f182a307446c8c25129e2c0c55c8adf0732277c79a881d18461af49c14b039dba307c612894f19ce2f3c19b8c1b0f7606d401f8c15183a2c0c5a388d91dc6515c6c286150c82305c35e89df1f7a2b8c57288231e5a25549da907f17694ed635e894f03c62bf40ef8d9527514e0e60b8e8717f934de5e78be7160234da76ecc23270636146738c1b12d24e0c01f8c151b665c6476e8c16a7573c444a453a78fa629229c1cce7007e305460d86410c8e18bc3ef8c1714923b765da8edd179d417682e8378836b06d46114edd96022f9c1d98edca5374ce47a64edd97ce2ed447088d918261ad476e908ca25b33e425c85910ace36220f8cd9d01a605b478f81f103593fee1ab835b233e11c403f4d9d87924f2a2e0c7db0b823fec2718786836b06d46ce920f125620cc99692a714d62ff46618d271082307c0d494c9182a4e6c60d8c17225a4bdc787862f179e3fdc5da8d85066e0eb40f195b30f3e4e0a896cc170cf6305446f8c130d724a6c7fb83bd07922f9c8968bb4a737305c46f87cd21ee434c8788a4918262ed45f3918b8d72454a6cec745107234f449481ab00d60be48c544d9984a2ff421290f1176a4ea45e783c709b235c4b8a41b5836a367447c87452736339c989539b984620fc6ce874514d62ff460c81b51836238446e88db17ce56cc9c18a01140a27ec66989290a72339c4958bcf080a1ee477a83df10ba0aac40b538397ce3a745e783c71ae23f14b8a4d9d984620fc535939b19ce06d4611806700d24e046ce883f14d62ff460c8c1b11b22f3c3dc938317ce2c0474e8a0519a6046c42e8cdd10254e0e1de83890c8e39c26cec83f12ae305c5358bfd1836147c3da87e50fbe307ca648d9d270629ac41f939b99ba4d529c2c01908fa467a6cecbcf066e2c0c5c18be7160256cc74e83af20f6281450184070812365c512895b05124ea46ce53838fca0ef483f8e70a7031f6467a537b8dd200429bcc6bd0ca64adc8e441b59846337441f8a6b17fa255c3a5806900ce238446c88db233e4d5440c8813002a0d64af082ab10ba22442028c25036a1094aca8938a6e7236446e83f886cb0d9403f5297803200549d087a10f090e2e1aa83c321663a041c584da8ae3005474c92970ae222929b8d3390ff107060e181c107554da63db88692d0a22f29b2c7310e6e094a9b1cbc317ea30c407586191f8d33f60438cfca69b18bc99c860c890f2564243895aa6930d5c200534599ae3bd2888c349241a41427f9c59d0b2e30d46c08c229f7723e4533c8150ada20622aec8931fe50afe1ab82bf22221d2c47f85a7267249dc166971706f60ef49a242bf86ae02241658f9107f610e41938b9114ce0dfc1bd93470aba)) (q (ReplayFast.packedGroup 6 0x5d463d8b1300562c0cb0382330472025c45593391ab636e41aa8f791af24dbc3bb8771020e0dc41ba892f0182067c0bf86f7249936e60ba960704722f7c04b8c670f760a5c5818c0d11ba2fdc77a8a9f14125a326adc1752c0e08cc99c82390ff23df41ad807f283e1f0c99d429782ea2174b038097052e31bc42f8c671ab608e46dc901d263136e66ad8b1302ea025c42e829718de217c63396071b7211149cb4db99e322c4a6adc1752c0e025c14b8c6f10be319c04280890e86356c3e183f29ab705d4b03809710ba0a5c637885f18ce2c4c1a080850112252c8a686f89a433de437993392b092c4e58181752c0e08cc11d8c7b012e31f4589885d10ce21846338c6f0e8620e4b349355102a0b3c044928714ad2c4e04b81750682314463e894d160631ecb0388df11b2236c5898c6f10721d14b34935518863e6c27a9378962705d45818c0d02ea31f41a08c5116ce2c8c5d18c7b2c0e025c47088df11ba236446d84250ee647cc56e8c431f3627ec4fe8aa30d7a392c3fa8f1b07bd2c0e0ba96070c6631ea4dac85f135120d63da87bb0f1608e45ef434182ea31ec4ef9606852f05d463d87a32c0d05d60ba94a5052e1b140da890102ea52941a0803f1ee2025c14b8c571892254c5358c05254e339c5eb95b11b9a3e845de84051256330c42081a91fee0ef46ad8db91e450d060da890102ea5294535834118c200ac7f64341836a05d44808c4921e22ef430e82970e961f34a528a6b012e22ac19d83bd06aa0e2447f862f16a251ac7b8883486772ef43e68c4917de3d54615862f097e35b4023853c852f025c0ba81b512023d5c630894f11560cec6d0864124be35b414b433b82ea06d44808f5718c2529453588df06761f348788ee121ee292430a946b1a410cee0ba81b51202312404b88ab1eae0ceca528a6b180a316446c8c610ee62b74551923113fa2b7c7718ae52ade253c5c98b571626237c46d8c57007e30ec90a8f71254a0d047c08e4b0caa395427e84fb160652040af9089130a22dc12589b49eaf05d40da890118b252945358c05012e22ac0158ce71e8a3d5c7b88fed1f4210145b0c92d16c224aa7f6c8df0f9a43c477090f71492185483e8d209f4331244a98bd71156315c6e6907b177a4c345f7861d03c628a46c28f2d0c5e41f438a4f5799ce2f5c5358c051b42497c5f78c5727ba3a727a2c41925410abe47088d911b60f841ef85a102ca26bc4d8895d055e258a78ad0a91fa13c068f391dd19ab33540084d8390ba453269ccd8316c905d688487d91a7205d43ec91c71492025c45594e1036a314c5e38c350c32237c5fc8fa10056311475b8f14943f03ac01e42f78e860f1c11c866305520bdc50f4ef3a67223fa6cfc0d92281287e11c8d9e8a7b287c29e860b0c22021c9ab4e978c5e1f6478084bf229a159c29e4d4f898a51120bad0c902e91f6e38a8a7f14fa3b8c4fe8aa31f022c0a3b7d2b70ca912663338cd72a150f2e24c87888683237c46c88db0cfa1af4ab592b70ca505d60ba83bd06aa0d047bf83cb0f821f6c3b79279259e043405d88fe879729240ba434180f205d20ddce9d187905d688481bb1266277c5358097115606d447088df11b2236ca3483cb2a76266c0ba86c31bc62b7c5718ae51b863cb44aa8b09162217cc947928d2b6e373c2538d4f0e861f046c487af0d6a08fc19283411e8a3bbc5d88ff103c63bcc74b4f458f820eb47198d7b04723d1427182a89a9f06ec1e5809714d6277ca3481750d86237c46d8933115654ec4cd8de315be370c732803f10fe2ec46738dee82eb24cc4cd88ab2a76236446d9105180605d450184a715be52ac3b9885d1b110f2e5f48a6b17fe06ec218809713be30a44a68bb728d224cc45581b511b60f2c01f94ab20a6309c571867d1e5a32f21e5ca6b17fe10c43a187c1079630bc41c910f2e721e0c9aa8b1f250d0f2e1d881e3129a238446c88db10c249541fb8ae5047e25549d4845d17a20cac1e38d4e8377277c5358097115606d447088d907962d2c5838c3718522ffc0158c270f4632bc33e8c2f17a23ccc5f48fed1c06244c5db9469075a078c4a9841f066e11745128a231452280c5518f2d2b7e1dd47448cbd0e361d0c0dd823f048a1ad47ab938110ba061491890469fdb2fa46578bd1185e29ac3e093b529b210741d7918e87970f2c3e08a4907961f044ef8a6b11be47cc7018fed20a6476a7f6c7430f821ad44ef8e03270210640338913075a35cc86987a323e629ac04b90a3125a207433d92f92452129c2dc81751fda21743d68947064640727f6c8d911be36f453489ab2266298455189fd22f610744a486b720e64e9c7f6507391be237446d8b3f16f62f945f5907317e54e9e46f92ad92a63ca20bac8df11b22eec8828bed140e03ac0ba517b91be23648bd8dbd12a64ab297ccf3d04ed4ab65308a6514d2370c4fe8aa31ea626ac4aa8a7f22664ab446f88dd11b60cdc9d488c308ba2cdc5d98bc117721c24839517b979a2f4c35c8eae8797277c535809711563ccc3d183cb276a24fc8add1a7128a41ae0e886f8879729ac62a94771b820f2c97c4f41a5fe2f226f7ce331e811dce4a78f348ddb10646c74097836a24043b98c5b18ee025c4ef8c4e812f06d43b98c771202316c63a87011bde025c62086b90dda3c3c61840978d6e00ac04b917b28fd) (ReplayFast.packedGroup 6 0x23a455a8d4d11c6155c685929913f6192c36986bd0c9e175c15a83e1080a1b7474a8ba316ce19b236ecb7b167e19b63788c988baf207c3de894f1d862ae4750873325fa23643b2821d120e241448d8ab71546342c15589330bae18ac6068bff17ca361c601462b86ae104458a84010162066c49e45d798f62fe4a738c3518a618ac3e683888b8b01fc0089397092a5b722dcc7d52485135e60184250cd90f4e34f893086831084211840727dd0a5e04b85d7125d084e19b81e311ba236c42f8399266a2adc5608aa312aa1fd41e993a8836b20e43a2800b0ef634da0bad21d0f55025e14b817518f6581c2dc8419241e363c7f08175036a581c63d8213012e0d0414b88ab23e63e6c2dc84191b1e483c2e28c512a02310c2028bc509ae598a2e2d4a9019e4dbc36e44d7866e18740f18aeb14523cb438a86b70d72127c61987890f1623e426b936e8b7306d40ba821306aa0d0404b88ab2c0e31ec8f98f9b2a020a5c6288b671646572c1bf837917be030c1d683bb066e2f14aba81e30c6630342e293a908be2a1421184070812411c6b5871b09062a043b885b91ea6207463388c70f6a389a2e2c1b502ea581c63d834104260a5c1aa837f06f20eec3198c0d2aea030c8f98f9b144a39e42e284830b72435c6334777884a22cc84f91a28b7305d4b03829718f61dc46c78b0126de1e1c3da8185103a002c637834118a2084c1aa837907762f140f19575012e572c5ef8337075a22ac8f98f9b188654045b38b2311b2217c1cc85b9266a2ae455f86bf080e3b8c79694572e451dc60ba960718f60a5c0058c6f04260d541bf837907765c5c1a091f3188631443c4878b11f21d0c3a487470f6a319cad68b85181a16e435b86b92ca630ca2dcc09710be05d41a08c51178a078caba88ab2c0e31ec8f98f9b188654045b38b231746237c3ed421382ea581c63d834123e60a5c1098d8f0ee21ddc1bf83791a6e1e243c5936f019e16e41e647779b1e23ec3c48d01125d1dc60ba8c7b0822303420296070426363c5fb8341012e22aca8082970ee21d0c633800920f61e2c2dc8bde8ee305d463d920f2c0e0a5c1098d8f0dbb127c3c4421382ea581c63d829708322c049b786dd0c66084a36ec41900ca20e48a4800b2a620d647fd44cf8d724ab2109c1b502ea581c63d829708322c049b784cf18de30345fb82a1178a0ec41a0957500ca47cc7cd8c5111c2236436e88ff06fe030c1108c33267216e43c382130906410c2e282d314a6086c6548e0c8dbb05d414b8c7b08322c041ac807f2c0e4dbc2678e1d0b7305d43ee960685430f14b2a421382ea06d4b038c7b052e1064580936f099e1dc42dc8c67012e22145fb8c0d083e01940c28341115647cc7cd8c432a02314447088dd11b247e43c3881d09061b7435b86bb0d721afc4a58c330052084c5e287770762129c26882a3047e1e6466b8e8884270a8491b821321d51dde5fb8c5116ce2c8c5d18bc52aea4a4c0f183b106fe030c2e28d6b14ba15ec94246dd868205d404b88ab2c0e31ec8f98f9b1886540462886dd178a55d40f18776910b217442f8c670b731f142dc87aa8ee305d460684cf2c0e0a5c63d841916024dbc5fb8341012e47cc7cd8c4318a22d9c5918ba311be237446d8c7d1c361af43d18add18de27f455188611c961f7492387f4899f1dc4267885d02ea025c5ef8337052e019c5fb8341115654046288bc5079a4b1c6068b03083e28848d1477182ea31ec267885d036a2fdc5ef83af012e0cdcb03829708322c049b78341115647cc621950118a22d9c59180d9162a0dfc6068359083e01fc5818a7b1442017c2038771092a30cc00592e7110a31ba581c17517ee0ebcb0388e111b232a4b468e89047e4c62267c17518f60d04b0391f31f36310c0ba809717be0cdcb03829718f61064580936f00ce2fdc1a088ab2a02314446e88db0c96133c6198771178a0f347bf9217070201fc0d492c7096e12548a4892f181a1204637881d083e13d48d187f3154228823bbc175068231445b38b231746237c46e871520ea29ea3b8c41900ce18c406c837f11fa3ebcaee84b7092a12040059414899f05d40da9607052e31ec20c8b0126de0d0404b88ab2a0231445b38b231746237c46e86170d723ca45e280d9162a0dfc606835900fe125400587890f0e31bc40e87b520ea2ad4761429782ea06d41a08c5116ce2c8c5d18c7b2c0e025c45588e111be236446d821d047208ec5ef8b03181a2c4c0158c431f361dc46198c830d720a5c3c68743099e2fdca808f29083e0ebc3e18cf5030a158c6548dbf13e63a241c885f30ca609040788f6c8ac70ebc20f833714f6276451092e72e8215e42bd8d6512ea326402082450501133e0ba83552c0e0a5c3a1834118a22c4c0158c430ee230cc35c8c831f362c0c606823917be08ec63d80971156237c46d9501066e1f0c67a841927362f140f1871514fa2a1c4fe89550caa2bac1ea91a2852f05d41a0877118f6581c11c8db906aa0a5c2678d8f0eee1df43c0939b1ef2011c3248562852f05d43b88c3318ce0d046288b130056310c35c829711ba581c11c8bdf012e1eec64188df134a12b42578db906aa3e6c5818c0d04662d9c5918ba31156236446d83712a024b3c0708b1d14c229946e189fd19a629fc32a919d0f265d040b08959293d133e0ba84ce8ee3))) (q (q (ReplayFast.packedGroup 6 0x17022dacbd50d7a2f4a254c83910621d14b1d84a92cae244a254c3bd29a6079e63f80d598d23f747758f568133307c9b18c40807720f40158d070076344c0f380d50131079e41e8d071a261f04254802b107200ec8848a49067503563a285a901aa2db40f344a98b5e1d14254851527f61314ac495491ad112a63a28fa904ee4f02225cfc11701079e13b807e82df05bc03f416b900a0dea06ac5a90a2a126c767403b9a2620f4a9c803b002a16dc06a84a8807720f4a9c8745007601fc2da8e770a2a4e4406a803f0f8234146b4403b9a0e00ac8fb883b00760d6411992c107920ef4224816b007e03747f1416b84660d643a288ff0f82489c7d48d3f021e2e040f381d2807720f4a9c8d0723ee20ec3a2889f02d63f8c01f87c1100223fc337803b11264ef42254d3f8dbe1b6c334803b80760b246b44d079a260fbc8fb8171107a341a689c83918f5341e2d493770cee14546bc836586c60d925c0c01111262e02677c6291d1d24f60d48ef90d2a035c176893c99971d2c5868f68842b23ec1d38215259d332624a807e9957009c7584c9d81b652a25a4c3572242484a537c6550ca6061c2328caa828f051c01f49e5914a104c665890f9df224a2452c92d0d52330a05bc4191fed018e3a5889100c65c247bd8db90dba10fc05b86f90ad6343241bc7cd1aee06cc07dc0fb27bd0fce0e883f28cd719ac6328909186231d44858dd117e919ae63a87cd106e29243354837a1ee31d2408c4bf09dd203e5178a3513ca261465880571a261afc2d28f8081bf020406f47a781b62bc232fc8fb1f1e203a2abc88b0f610cee92e8c5284632fb48dd8be88367155c6ed40df805631fa040ca6f01be33244528417010208d41e3947d07020d6c9f4408194de00fc3e6808082f7105c48792e281ef0ef41aa865f1d3623fc3ce9336810322940238a6f01be3324118841702f61a3c14a803f005603dc0d9808111fe203c19d95eb1f924cdcb8b87a727aa19e219dc23101be1a645378295007e332420b817b005603dc33d868f0366020447f8f650e5e33bc45294692a76266c7bb8811106e286419d84a726a216442b38089169128661428c54810300ac47d835901020d5425c81748463229406f86990d1e1a6c664829514de00fc01580f70f821d0c427878304622864683804711fe34fc74b8c9c9a7f341c0158d3f08de5bcc9284d3f9a0e34fc03f80bd0cf1327680d83f5002252f492887ad08de50a41344b418f821ad20bdc8fd0b6a16dc0bd822f00fd28663a18a189667203c3cd8b3281bf037c452ca6f21e200fa0d9c29514de00fc3e685af22f2385c0d946fd97fa2ecc6018be51eaa2ffa26bd2552b050cee75884d7067632247ba92fd17a1037e8f98929125a0bf406f85b71b6e0a54537803f0056599c42a8d7322ba15142a090f70df9204604b8c79181630c45e18bf52916574237ecc9d24be1bf206fd1f301bd203e3a6874f00fd037e452829514de00fc01580f71e36037caef880f1682204278dc0671e9e59fa407c8a514de00fc01580f72bbe203c408c07f0b6a2042407c92d14de037c01f88a5005603dcaef8cef273e01ac3e6920b052a29bc01f802b01ee577c67785930e9e3ea404b8eb112521504524891112263ddc4cd83ad06e2489c9d6821b047e3c6c92f953b0c2a00ac53780f713363ddc0238295007e3ac441b880f262218547368f749e372fa4879911117fd32266178bc11eaa2fca5a0c3c719112296494829514de00fc015853b0f9a22945a090931a7d22962b688a52e0a021492b8f0294df40ac53795fd21b53ac678d802b1d625374815d5e707dd3c6e3ed8a6b1e353fee4a48ddd227e11040084eb38e323acc4b54f1b9e3631c27f6d38f1df2213c9554fe1a2122ee27d0ca0313861ce4b7f8c089ee30c8c1374f1d9216219c78e4f5b99fa4d1a703d4cf1c0d3d5eaed8c689e531bd46754f1b9242311278cd33905924d1a776c89711320042766d395098e3a7a72fce5f18493a2604b8c1f179e307460d909117cd39ee35e8fb29c8b09646994e29a86652f2706c4fb271936e63a5806311223dec0e886f9127e3d6c2b78e9e9ad7107c88842958fbe0a526adc833102934de61e85971835340661d859718312c4e5e98597179d2c0e5f4859d17d529b661b859d188d296e57687db141d259e608902d1791235e33e8ecc910b10c48c04295852a4e923e9c42518010306060807e8ee313644a446dd928e07444a242f5ae5a32f214ac9110c2a244c1d682f510963be466482951066216402c867b1b8a21241de8a6b1cf6380c3b8893312d224fc7a586dd0a3623ec47e835906b601fc3e9885724e11f4e3ed8aed0fa51f6e9db8c09124a30fa3e9d465068e025c47b89c51412296c4f686672b7e3914a258dbd0906129c65d4771862a5374576862f0ee11dee4b38c248ee3533c04b905306d2476c36e8347138623dc56f8a092056254433346ddaa6229b4107809a8cdb2fcc6268e1b187d1376218950885eb24a4495920f00d214fc73d8eec852b1f4c42184dd122624a449581ab05ea01ac2a1853f1c520a5477645d7812e2ff46098be729125da226ec8430fa6235c4888929125606640d5806b09ba0be471445578c5e1f3425f91790ae640ea291c81f0f7a253c7618ab91d421ccc97e88d90eca087448d8ab71546407c82a8523120e) (ReplayFast.packedGroup 6 0x301440f8bcd1afe0ef45f2485997fa00fc6008c07180a165c0418c030cfa0a5460587b7012e2bfc5bf8b4319ce37345e68bb312a6078c1da83370c3a21647508e7913ba41842e385c30192031424490b924ce20ec415824314c521665128a7f08ba45bc38a40838d8a020a38ec63f122d151e82b86bd12060d6a041cc0d0106471c6024083852a302c60487330106251c4a286b709b21b8c2218be50a8e1a7c38e87b524be1f946038bcd10be3bd454e880913da39922a3c0830dba24b4907880927ea19045154083852a1d5c4ab8f4f010627fc496408392ae217460487330eae0a5460588590a8e1a7c02c82fb17fa202474a808317662f9449f83c7179a1ef492f8c071146469c7ba890b1dea01744a4904d153a54b435b861913da43a27bac02b18022ff42cb80971816302478c8c07234e42444a48bcd0fca1c7278ccc0f004e1f6e78c87da9ed3097c1b083aa90a7214c6084f65a7960dfa6cacc0b10ce240c7678bcd0f7a0cdc57f8b430c96472456f8ae115c62b947718f531e5a2554af89707118a077c9d4882b1b2928c62478a310afd3d5e9c5823302f93ce637280ff1af93c2e2178f0a9e3b21bc21689389e3300aca6e46b3877e18c435940d381a647743b84f15852a303a767cc0f181a253c14a8c0a84a7275c1294ebb8f7a0cdc730818f1d3626146fb8cf29d671d343a795ac8ff71fdc3fd886510c655a23cec79d04ca3aae0be88fe8ac7254c2b147a5921a1e921ffc3af07fd3a160188e8494df00845374ab3aa762aca170c05505c137d64a98df481f3240407c45d7a8ca175a74dc9531fad33c64a78cf084e3529c1384e8f92a63ce209cc731027139fe48697689cef185c7ba4e6f8c363aca71cc94f1e391dde4a887769b7b1cc49b44db792a23c526cec29527690fde48383f69aff1cc4bae4d7981ae5632291c8610a45137648d84dc9a7f241c9ae4b6987062da242bc01910ad34863de913a8b3f24242cf498b920e262a194d3cb0651344e4a792fc9a1f240c9664ccb9122332a442c3491109341e9248c7a90e71ce44394ce192163382682c905246522ce4a888b29993185c6bf4ca58c364b7264ac90d24712f0e2d8944e96db434c641488386be220a5a8c1731c712c0630e92748443186c1104af5a3ca5462554c35527352a462d8917294f316a47df48eb920a47b218ac8eb062908a63db8228931f242ca47495fa67251ea450c5a916a116b61aa90328b57224473f4361994a035a0bec5ab06c1035e1af817c80ff035c03f416d82da01fa0b9c17300fd041e083807e81a3034403f40cf819e01fa0bcc17900fd02f605e807e817f02fc03f40b9817201fa05ac0b500fd0d862d6807e816302c403f417d86c201fa04fc09f00fd005e00b817c8307005c0c14015802a05f22e2c0150305042e00a810a821b005408645b3804216542dd8097004a1722260c3550b66130437b86f516ea2282260c3550b6613042e288a1874a22845488f7890770ed457a45c5888a2dd2260c2771efe0d542d98087011212ecaad940b0b8a3aec11c826a84ef0d542d9903302023a042228443098250cc87f827704d63fe403f45b391fa169c2d993390b6220ec1d383a504c24e849ca9433242e20f625d86310c2120ee99c85a702023dfa418d309089a0c9c78c477d8c22183c37b86f51e311bce33e971e8d57022404286f90de516de0228c94899f539c883912686b724dc7e8950c859f37345e1426f97a64ac461e41f1955231fa0f3cbf117b2017c603400f9e224d2c00741bf837e314a087c95f021d051630d84ce81a747742228eaa8077471c01d83550e8a16dc884883900760d641ad807f06ae0d54069883b1062011c4c782cf0fb2125487740bb98062fb45dd91531851027661a8c530d72311201dc0d310761d14b1d80bb028a011c04e92c50d421df40f3803b1289079e3a282331f0e4124a61826e807720ec9628fdf0fb21d1447f803b23ee20e499c81e70df21aac2b7856503e23324276477d9132225c401800f08820fea350c5c1088210fc755409d8fb202722e0c949128e226426c409da4961d14b1d8145008e02ec06988ff0b2600ec8fb883b107220c416785c11f161df4317863b25f21a843c0809d09d91df60239205243213cc76a8483012e3adc3be8c230b96030cb00477d94a632a47ee8c688b8320c406980bb12261d14b1d803b23ee20e42e089111a62251c31786ab27064be40e581c50d420dc41ba81ac8d431e1c24a807f24fe2c022e0c94901a50b3e2c885651f164f920f3cb6d202201fa0a2c0bb0e8a58ec8fb883b107220c440494f924fe367205dc74501a623fcb1d883d10760ef4b2b92c1258649e496780bb250601fca7c847d028a110c6878d20828b0b3c0a288971035034e8fb883b0e8a079c1ab92c529f217041de8e952cae0dec06992828b831d140f383572c7620eca7c8047258a00ec41e91f7107220c440e85c1253634143508a79083a39bc78f82cb113e05a40088ff50f021df4320858509e529e6a6794d3042e29e463f8c6910ce24e45708f5317c21eec9044a79813231e2350c0dd0d4218dc53c8ff49a0b20ec0f394f910721d1496285c125360cea400cdc31b7917061ab8745059a08cc7d894c325a512a66328c07187a2f645df8c4b066e1dda0f3c83910621d14254835529a6079c2dbc3c70472)) (q (ReplayFast.packedGroup 6 0x33bc4e78135239517063718d510b824d344a494bf272a4d622e0cd510f9a190426f872b0b82017400845c1adb607342e0472b8dc6223c44688cb00221cac0e18d9294b700ac7e946a18b3a3cba26fc9471f9219046c289110f6a24541e392630f9a20247eb94651a02251426c83010d6e4af4041802b09be2fc45f58b7b15f62fd45e58bb117d22fe458187310d420cdc4ab91710d8a207404b8be717e6186442f89a5094e1c7c1a8834f2132075c73280e9244629a238fc9c3237e2ae42418fa31181137e7e486411b0a24443e688091fae5194680808300560d2426f8c3d185a4514634859d140245c4362809714b5137e7e480830692107432088091b0a244448a83ad24c63f5c015873109be4cbc62082cf18ee3f7c61844df8e623f2404183490c82361448887b5122a0f1c93187cd10123f5ca3283ad128a136418f8f711f16107435b92bd00563a247fc8249251228145038a031b2e334c4f68a250eda129c3628c35178e311419b883b1a2e4ba4075859d043a308c2fb812308aa10141b584eb200e4a1c9e5881b06fe1d4c03f436b8e3e137c2f485e106d623e410d817c9ff3190448a83c7075a20240158bd3175e2f445f086a11fbb167442c8fdc9d13020c1a4802b1d623a245e98baf17a22f847efc59d22e23f7604b8f2e9d133ac4041834900564a245028a0719a627b4a788c3f185e2f04638859d25d245c47444fd79f924d627eac73122213f4e1b49171186a16746224fc9928e251421f84d89f7f413c36e96c300213ea614a8c5e8d433ac449286a11e3134066808c5e952b2a541cc4d018c823614404802b22e229ac6808c191f7e364c7d489489f7f20248b88c190056340453586411b0a3e3c193805d128a3ea635b91469f1f29ac3208d85127e255c14a84d9128a248c92f884111453e1e47f8b3d242e02d49ed92ca9ef70d649544f2f921a4b82792c29517f13c861248d6a8ee34e743b84d199ff6346426c4f1585561002786cec31e0b3c944754ecf8c9a0f82735c74d020d0a7614e91cc9ccb167436780e90bed38861e287a69c2710bc7ea4e0b8776484a007ce4f1e52003a704c9051fa50e8674f810707421d343d94df38f96097c3d84dd99dd6382a6dcc34b1c113656648860e81f73244307860b01fe03ec9304c9191f2324499c4c119aae2af22c3c7c90b0e23320e3cc11038e0052608d5d7038e005a605c22f06fd302638887150a5639aa5ffd0e307452ece0418c0c968718e42f44b418da610bc49d412b86aa333a041c0830f9a04aa429d3271b7104ae0958a4917c905ae03c87c116820d541de923f27024b0c0238067083244b40b5412b81061f347018bb31e2a302c0958c0917fe214c5a14c09a1ee020a603c21d1c41214e1478853028b16740a24c03877a0d541d18d25039a4c825fec3bd06aa09945fe4c0191fe1d3403f4bfd874634945e6c1cd021913c680b807e825704ac5fe9085010504ae33d812b0cfa303c600808321e213c24ffc76500821bf67828a9289e300ac608808301021d2c4ff87010b761bf41e084f093ff1f342d781b287830d841e0470bae720202095c08324be300a03dc5bb012e039406285c900f604aa041c08313fe2ff401f8c010fb21c2c33e8b43a496300a385c0830fb227fc01f8c0116862f34601870b14fe370c603862f17fe1ae45248e64980f34bc041470b93fe00fc6008bcd18061c2c04187d91c2624422a3c6bd1e5e151a602cce111e63bd25e6d1c701052d0e884808295ff1f646f949ff9a62020a23fc74700fd020e23f92f30105229694a93ba81073c5423f8083180e302c31d891513fe303c42cc8a5275e4a9a041c08318061c2e78a89531815020e3858083181d1c2e78a8c0f0e163004786847e851f0a3c6f3861b0d863762385cc11180e303c42c8d9518061af448e864b1816219c60287b708fe2bfc5bf8b431d9e151c56f8add15c23b8c4fe8f5321f2437c2538c091f8a2f347909707066e57c46ba882b103e23145ff85790e161674a8286530caa1404523805702aa2592604cc111d9e300c30a8c0b10ce30143db8bb30c362ffc97985a7277634a47909707008e042440f86fb181215947bad0071af121666088c0f10b2300c6cacc071816219c23f91711d9e301c76f8fc51e41216660886bd180e11fc602885917664bcc6ca4859980a302c6038c110d7a24744818867129a24dc56f8ee315c23d4c5718f2d10b21a0487c84a70f6e437c6e1847f15fe2dfc5a18fc5179a3c84b8383372be246746ba882b118a2ffc823897d163a54149404859980e304443387b7129a437c57f8b7f16861c5438881e303c2076c2bc8bb3230e3f1445f8bcd105657c4823447f980e2ff401f8c0110b2304448190571b9a2ecc7bd8f75180619f435e847f03c61c5453d8d4d1e2a0d6a7bfc6bd0cfa165c3db894d1a1e2b7c73c92f50b853dd67ba8da117c93dee7ba8be51b9a2ecc5fe861d1b42300a7bacdcd176621646088c0717fa30147ba8f7b0c2a18645ff8d6d12d22f34a8a8c0a9ef7301c01f8c0110b2304482b8dcd1e2a3dd41c18bb31822240c5fe8597012e30143988aff16fe2d0c60587b710ce433ca8a8adf15ba2b847508e791dc6270c13f8f531f2a3ed497585c70b8603241708a629eeb3b3c608485990b2303a709c6150c8e18bc5d98bff03c6384a4ffcc0910be) (ReplayFast.packedGroup 6 0x1c7c55b83d70efd1dee8428c2489b703a40728c9a87370e6c3bd80df18fe16ec3d38ce7165631846398c7918d62f8c3dd806109b62862595cce717c61e9c2dd8c551cbe31e45958a1900f22f2497f89969657339c3178389143329ac6e047a798f216ec62a8e5f19ce43c450c477b9a5e31cc1cd87d918f216ec04b80611d621dec63f87e517c61e9c5fd87cd18d652ec4cbca6b01051e9e2dd8c610f6a1f3426dca6b01060ef45f18c551cbe1dec623873318f2207c04b8bab16562dbca9d8f8d15722ad475090750eca1adc829821d09b639c21cdcc7f050b492c63c8a6b0f9a1f946d0947280c3018492f8c8880c31e9c644817b00c221741428c37128a0e6c36e86f901120fd49be874f19be09a2322c40521610a4e04480850df21912142cc8902f6018442e80df05260e6c14244bd9a120eaa252cfa727f10a160bd80df052632244cb8fab18fe339c83884a5184a397c14244a593c23222149c7a702f601841498d3b1e950a4e42e806119121e9c69a84bd1aaa251448889470c76074448986f9011215bc1fa937d0a0615943a78269052624fc2768b4d241612926aac7a7191205ec7d5905321e229ac4b3cbc90c36259a25ecc89132e05ec030885d0e86362498c84bd1a92353c7d58c251cbe35526c0d18314c2355c75e4d5599ce442450c4d4f928a0fcc4a34d498c7650bc250817d0412389a69ac997191242146228bf918a63adc8788145178d348e06780c099ff03ac1d8890d12fa39544cc898523e2075c1a680cd24c90e6e4a28947088607444898011073615bc3d8471d87861c72656c56f1289291647d874f0e9a01fc4d147a78f4e3224030885d1aa24bdc6ed8a451c2d1e9e3d38c8982f6265c6d380611a92244442e894512261b740698a6b077a24fc31786f8932f05ec030885d1d6231b463c899718ed31c64f78a06958b1ae45624b9b81c22e5e0a880c0932f00ac62080d3128a251c36e891112260eb45358a49078e020c223893f17ea2f7419186f91b02180c04b8c1f0f62165c632873903cf242c790417b80c224cc0bd82cf132e2fd40f38c31172e32b46a3828f1f552e5e0bd829b172e497c6274b9782f6079c61882cf132e3d545fa4a45808e29124cbc0611491218603f8b3c82f721840bd8c70906f24147858d351fe119b63a6874f00fd05ee030886102f6351c4998fab0cda265c41b863b071120de5f9828f1b0230ba336c06102f619ae1e4871c82f7253c040817b10da21bc430829b126601847588097195a19ac6d78fab106e30bc8388617120a19f435e859717362d7c3368bf32c362b7c56e8ae311ae3f1c6e189fd1e5a14b468e80f320b6194a41bc29b0cd61e9e42e88368cd732b4430829b00c2244c0f3866b24be3132335c3bd1911079e87b829a82f731044308c3e8173371c6ab8df10ed1018603087cd053501863d380d310ba353c36e894500c21be40bd894714d63e2a030c7d91b9a1f346f48aed0f4e353c42e8947128a3c44180858301061bd40bd841d0d6e1b7406980810f6a3ac43f2862f008e3d1403093b10b4e2074b1a93c5125a355433d82fb03ce2e5c3358bdd17ea2b2c1248a0519a61db425384eb1a52401c86c810b01712e5e67f885f17b62f047b08bf283cf31946318b17172e2d6c61e8c4b2dbe2efc5f88bd910c6078c19b93a915aa288c510857b13f627f40f386f11932057c073899083cf0d2459a83e1056e42b472540619c66025c6918b61080a38f46328c3d18965b7c5df81e70cfa078c30e80609c7b38f43358bdd18822fd42cb8f209c7b33fc42f89532bf1348e6918c1a82f71e9c83f8d6702f61f343ec8de998ae316442f8c5a82f7353c42e89452d863c4436e87570f9a0ef46c28f450c7605ec738823d1dce043469247a798f21f346d3414f879218fc0a787a69b4f57346354d4f8f9a35266348d4918ed34be0408c7e9a0340546344be98f82423a564c91b10c2407a367c7d11c791b2e36586cf1311296e6878ee51f29273e280865292871f446f448378f9a376c47c883691970d54564479b8f361cb677c84170e591e6e7ab879b1b1e037420c85e70f02126c7b2479b91961e6c6d3847f8e9211fa465cf570bce1e6e251967e8e5b1aa477c8d8f04761cb41bf88fb2796126c3c4472d9df208ec3548d8f0bbe1e24b4b847e8dd335dc31880ff24e6182a2c1c945128e10fc78844df87de020a264ccd719c10dae3cd8d4e85233d3499c82cd1eb64122069c6411a5e034a0f6cc2f29b2463a09ac86b2c89034e1b580830c82245448887b526c2137c06984d9113222745768eb1111e1b9c374813510ba340401588091b0a4af4a328a5b0e5645c44ab8f45012e20740f684c9125a3bdc351851b05224b2c98288fb11fa0d1c4dc8a0f237e334c5008483289a2b2cb7f8481228a129c90844c9a41e0164515436b8c82245426f80d309b20c8444e89430dce1ba409a802b06d6202495e835707f6100c962840f27ea005c2c5872d05231324148436b89be034c26c8321064a250c3208915122220241ab83fb081a0dc4207869d06d647aa069c4df12920c9c7c786411292034c2c184410b0a20248e540d38c8224443da93611dc2498c26f894910ba340404188cb01a61cae5fc8c6917c21cc439548cba34e36147c5472ba68a3a722e0c3272a9d04d626f86410dc624542e080870b0a)))) (q (q (q (ReplayFast.packedGroup 6 0x22c38a4a1f80d61a746dd40df99ce037a4bdc6430291259e08380c087eb2d9c5918c9a87e70fd41f9495f9756034c5c7487f80562d3a418d339220100761aa8e81003a42ca402c17908011c2e8f28af521ba19da379c5790d761c42337c8fd25ca4ce22dac8f50ca9156e7958d41039e042a27bc17d0c46450c8c985e516e2011c03f806b096e34d2224c4650a010fc67ab872d01b6179a1f7c6bf0de5098e25885550ab6194a0f9c737069e26ea068c0d10bc9074e34a892e82f71cd40b09089223213dc64c410f8b6a043c3178f0f1b0a0e7a087c5b501aa037c0878a490f9a0fc2087d4d301aa037c08787cd2b3d043e08785b520a63adc06f817b1eee534c04b8c2318a630d49958bf9051e2b7c5718bc71cf2370c7968647017505ee08785b521e2202a087c5b501aa037c01f83ef0f9a43c453690f714921124385885d02f61d2c1a187ad11fe043c1088263277a20545c0850d0cde19a442d81d300ca07ca2dad25f0b691c2e06f94d309bf3ddc29e8c23178e07c45fc8c35127203ac30c8adf007a280c62294d509bd16d638094d30a7a035406f803f184616d463b8d0129ce24dc56f8add15c23b8c4fe8f53164e2dac5d38be118be311463490bf25da0cdc76186c1118a20a4415854f0afa292c526898512b61a140aa91d48d8357c443e842d1d7d16d635b80df007e2ca43208faf01aa037ca6994e718d2567c1de895f0b6a020c83f80471ce202346a2820f1eba1074b2193cd0b0a12ec7a682bf09d63eec2a292c48b6b0ef462f80df079e1094ac793cd094e182c3088101021202344188f5c8ac700e497a8ade8a7b085c1f7954487e300fc04b8c2318a630d430b8c5f18ee31147bf8c688667310435e8c4e836706cc25f8e992671035688480470132534c3ec80df149203540bd8333007e0fbc29e80831eee3cd456f8a0307e10cce06a87d90132292488480470666381c29ec7d90e8645fa199c0df01aa05ec75887d90132292488494d3188a2fe46118c35178e186450f40d58fb202645249109008e03548e38e97067503563a2803b0fb21e143c1823b04660ccc24f806b092a33f406a92c502da3c7a06ac09929a6035406f4333807e4a1caa542f58f762b7c5708ee31ea6515c199897a81773b1c30b84830e2245848c140998fb229ac38580df14d6020c48f91090fb2053c0bd80990e5e23ec3a187470e92277c64480bb07120ef496786150c5e0384ad6836920a63d9c917837b06b6101456f8ae51b8625542fb8aef1c6242c45e840bb9912037c0bd8083123e011c04b94cf1c66266c86784a915be280c77186672e0202ec317853d094e1e443dd85b517962c4c4c540bb923e51a41b49053231e37bc43f8bb081331f6435a93810832026474a8a6b0f0e12549e5899b06fe20140618785103a120c06f814f02f6020c48f9109008e025c4ef8c8911fe4be42c98e97299e2acc8678adf15c2280c7d08f532e025bfc1a48399179502663ec86b5270206140339109008e087411980bb13be44b404c835507120ef493c92cf0c5e4c8204cc9df0fb229ac0a79109008e0bd406f817b01063224719809885eb18bc25b853c817729ac3ec86b5029e08cc9c08419030a44249e5880506f6232c1d68233043a037c0bd8a6b0106277c6448ef30133266c48f809928d20da48298f7709ae02ec56f8ae115c62b946a68f971406370c7a98f2d12aa44ccb8a8b0905ea19f46fa833717a50bd682990830e2a0bd40f18eaf1762158c5dc414f8e8a443c41c93550f064a1c24f849501122e5459540df81be1f64623814f2e7e31fa1a1d1e511fd037e1a190f7068643c406f83bd22d62ce4697814e81bf0d0c8788b4d12ce037c5a690f112ce2f2462a8c370c361f34536874b11fe164c3608c7e94db0d5488a93ca86872d3462a8be306860d541ab92911336280c5128dcd179229b463f4343969a31545f18c2506863c3c5e48da72522266c5018c7f144a29b614a93a918f10d0e5f18c2517f60ebc63582491a7631843988daf14f229b463f8a6b0686020c04b906d1ad529e61e4803f14f2036c6d292129b5f30945a68967007e31fc1a1c63b184a31ac5a6829514d654ec1a184052c05259e61b8c5520a629b44b38da794d631fa612cc7f1ba22d3462a8be3052a29ac63c80831b0a18ec3238c25007e397c7a043098c361cc43dc89dd1b863b8c7848b1d095a039426d90b90611355630d8a7f150e370c4aa8f091cca2c74542965a9a77533c6e88f669a6b14fc2754329821a0ca2697c74b180d3226b1982952a7531ce0f183b50259311e14a8c7e980f0ef41aa8bfd1f0d2d3692587df029e1b1463f4b2b902a20642b685169653470461a4a199e0a23123d3c7af042205d23bdc3fb1df64b4c19187ac8e3f458c01f439b87f60a1621d84390021053e63f8285073631fc612877b0e3e053c6738be2829f31ac639806118f21eec39c953b029e0cdc3d38c61165254fc09e8c0713511e9e31f881f1afe36145fd471f984a1dec6358bc919ce2f8c843871f1c4a31ac63c8be30f763154639806114d6020ca9d9473076a078c1c487d918c2207c10988bf266a2ae42028ea11d4a3a5238fc08119ce011c5f18c4718aa1ae42ce863b14d6020c0308bc918aa186c63c87bb18e61ce44d284a712123ac4a9d8967076a078c1c487d918c2207c10988bf266a) (ReplayFast.packedGroup 6 0x43145a5403396ce00cc20d81128067016c5a58b6700661cc48648b568067016c5a58b6725ee2d9cb3b8a9f00b62d2c59d80331ba22cfa019c05b16962d9c7878b371412261c019802f00620ecc1c983950692020c68b842b16c6003c5b7441b96ce016c8648b4a853b0efc44141e9996e0b3420d4147898251b2089cb570f6e051a02dc1e9169e16744848031006a2d9c3b685fd14d226ac02d8b6f01a62d4c38f8113005e244430a8cdf16761eec5b1967b18e62cda11bc23900121e2a081d131046e3be202dcb67006a07a45a7859d121200c436685fd14ca334c6e18adf0206016c5a94103806a00cc0f48b4f0b3a242401886cd0bfa29946698acf16be044c08187990e6217ec5ab4103806a00cc0f48b4f0b3a242401886cd0bfa29946698acf16be1c7c08985eb0f1a21744338b630b122d5c3dc8b3b0c82163c0818919053a23522c4c745007637f44668589250e204a38fc71f16d51db636686b901be034c5a9471f96ce07a45a7859d022600cc01880350eda2d7c39c871e8edb2d9c0f48b4f0b3a044c0198031006a5cfc5ab87310e3f37e47b745fbae7e2daa0f4cb670f1a07a45b58307807e18dc38f41e980562dbc4848b530d8607a45328dc319a62b7c02dc147006600d4433894d00b61e620f4c02b16de2d4c361878d007e044c4848031006a17f42fd88ed11ea186c59b871d167e2dbc01980311912378421595fe82272d9c089814796c60a545b54113806a00cc3da890903d22d5c3b68a9d13da2d9c018814716a6034c5b78b6b0d8a02040894147806a00cc3da890903d22d5c3b68cd315c22a744f6873116ce1e340188307235a17f430d86b9166e2d3c1e48146860f2424476859d169e00ac5b788670d86253449b41e98fb22d9a089cb4f0b3a1b342fe409181b60c1c0488045078a07a49e583550226052a068c7490e8e03425bdc7c30e8612fc6ed87af09d2389c1048567267240ea5bbc34b1bf52dce3e48e2d063236325a6c3bd11fa23e4603900f259d2c6e609867d18511eae1aa825f27f20ee49f890e31d660dea1fcc871193e11a41fc47a9924a31120b9cc4f17aa4d7c68b416988820ff40b48cc282671ed43c18c8480f30b34162817302d2142c0354071810a021c1cd92d280df310414a8c4280db1ea4099404d91221d2c3d58cad1a9d012e6298c4517f22f1c0a28c34803f012400f919b008501265d38049174601e49798b7680932e8c5a6803f17162dcc1b48b83012e2e1c036806f009601c4024804d207a01e45bb8a6b16fe24945c0861917262e3c06986c517562c6c36687391cfe2dea5c9cb8316e62e1c5c08ba3169a00fc5c58295173e01e45bb867d028a2dee6b38b7a970301e471a4b73974601e497b8b76969b01e45bb8d7317452cae99c86e9897e1ba2584c623094249045b84ad591f24ce4104878489371cb42f384a30936483c7b2495fae76295a3b4c7dd04720de447d8e1d27950c3e0b6806a851308943b442819cce182c11593388123024c04841b3923624ea04ac7dd247d024e728822b02f9024606d8e51046a4f5a03cc0791745023e070812480f32e9c14a8b9f011e2e3c4a98ba703662eac01591c3011e2e3c036806f009601c4024804d00f240f414a8b9f0f76024c0488095050221740308947128a1adc1448b830cfa2b5440e892b214601a466e881707d20a7a144cba705020a5442c806085032e9c0d991c3011e2e3c036806f009601c4024804d00f240f414a8b9f0f7646f455c8abf1dc63cb4140903f0e623bd45bd907f16e60a24aa88b828513024404a861d0cfa1c6a140c0951a6243245c192e7170d06ce0478b8f174e0a545cf8273126625340d98b931a6203520d9c06d00de012c0388049009a01e481e8ba7052a2e7c43387bb237a2ad46a68ab91dc6240c3988f951dea08fc5bd8a6b1eba2dfc20e891f1271023e5d38295173e01e4038806f00da0134024804b01a6471c3208bab207e1c7c5c58a6b0d8a368458d899b0a4501e65d1828900960134036806f00e2012403c903f12be0874832808f0f7a2f8a047c04b00e20134037804900da2c6c0498095061e277455c8ba7052a2e7c030881f118101e64af8b2b16121f0c3a1821d04e6024c0478095173e2e8c6c487af064a08fc6a4901d170603540d980791266034c5c38b7323862e3c1da895325ce3c5c1404b2b851209cc25f8b0916562e8c5c18097173e2e1c0498091012a035403089330056034c8e18b8f0cfa1ae430b871314fe2a0473c8f532896120c52b881d12a6230a595d08517452c265e48ba292bf2d345b98ba71746257c144829514d62e7c5bf8b81076a2b044aa968716562c224afcbc9173e253c4a9895e97c72e7c5e4c295174d2e060258071009a01bc024806d163622ac0308093012a230c8de881d103e1ed488f8b92969b43c45d14b2b880a5d0a589c0d90d6a33d2144cba716260a24b9f8b92922f443c0a791952cd10a265958b9f0512254c4a7895f17450a265898ba305120eb41da89170c8e2dca144cba316562e7c3de82892e8610145a6428996261d2c049808f144a289c4ee8f530512352c8de4b4d94d62dfc0498091012a24ac40e88c715722b044ee8955061e117410e8b09883e2c22595c29517452c4e3e68ba296133a545bd4af582125012577c4930bc92ace6228e09186929e63a58e4c8117)) (q (ReplayFast.packedGroup 6 0x225a2cdc10f7a2d126e0cbdd0f7231926dfca17167536ee47088d9071e0e44120824501e203cc0244dafaa621ac26d3ce1b1dd63e0a6d2cc7b198f025c31d8cc69b1318ec04b4d6f888635ba68fc0970e5a363c20c8d1e9acb12848c9455991be23742ac85551349347e6c780971eae037468f4d5b839e38fa6aac11329dd353e0ed8ba29a975aa404b40ef81de2cfa6a4c63d0bd134ee24e919297431d4c40c4299812e59fc25180971eae1cb42f380dd08fe0a643c4823b046601ac03f854909aa2e8268fcd1f0f02179a2a8c7391236219c4818551126e2b7c56e8ee315461e442aa90268e1705e43854d3580c2429a697c7470e92033a68fd39901ba126a18dc35d063600421f5c1c9033a0fac978431b88760c6a64cc903074e0e9411f8c9899ff21ac8d94ce986a20d3c0244cbf98a230ccacb86b90056310a5b7c65b0cae2dbc340897c996f07840ed96ef166d02ee79680ba996325744c44cad852a31943988c5a99373f3c60d4c99883a2dda602cd1f1952301263ccb3f166d316e7d48c5a98e7261459b4a9995be23cc54c4b77aaf2046a1fac0eb07660e52017c02f16ed012602483f482f700bc024817a85eb00bc02482f48d9700bc02486ca98d701246aa44db805e012426d4309805e01241844c09805e01246044c61809200bc67f4135805e012409a480f805e012440747fb809200bc3fd4c55809200bc7064c47809200bc75d4a6f805e012453742e180920b82378c0490de10d060178340984b00bc02492ea980f01246fb4487809200bc24342af805e01241574311805e01241884a63805e012453147a5805e01243d24be3805e35925e6c02f009244321ffc049005e0ffa5e4c02f1d352eae0248e84974f00bc83c40f9805e03e25d1c02f0092461a5cfc02f2891008e0178022972700bc0249682971f00bc0249088971700bc8024b87805e01249224153809200bc0a94b83809200bc8f44b8180924dfa016c04900592dfe017804920e92dbe01790c096d700bc02490b896cf0124017926a96c70124017926696bf012401791f096b7012484c4b57805e444a5a9c02f218d2d3e0179118890b00bc0248484969700bc8234961805e2582003c02f000d25660178958968f012401790a492bb00bc4ae4b3f805e32c259dc02f009232624c4c02f009226224c2c049005e26124b2c02f009225924bfc02f009225fa03bc02f009201da4b1c04912c52606024898080af012402b497d809225f24adc04912b52cde0248e5495df01248254ad9805e01247254ad3809233a253ac049197d25a634a967f126329d48c84919893a152242ac61519064b6c5ac47c792323172316c8d30d2e0cfa2ffc5ff18f618042ff800f045e08cc77b92a70f8e58bc3718929124621547a7862d0a821c84394491998ce1cc434e472b8e56317a46ac643257517160e485c48c03003c04d97190c011a7646a8c6681371a742ff820f06b258bc015809a8d3b003c117869d0c0246d493e920f06ee151431a85e88f8f5c640074605874e2f341d1460198f617fe007822f0466034c2ff926329a517fe3208ef70d8a0a54404891506e224c47a792fb10a9003e10782090c0a003c300800f0c0a0a542ff96df18c917fe1ac86051912083c47f87cd0bfd1c761678c312316313a2ffc02b041e08243d789110bfe421479e46019912538463487c71c1d003e302860114d653841ac8c89041e23fc015800f27663cf2303c9470806072c9c146018c0a08bc300871d27665382300c3590c0a322410788ff00560824119820b0456006479e86071a4a18046c24607991200ac2c48083127e23b448c890b0c0d162675880270b1124663c68aed0e624d1c4408c4912a6316a476cbed12a6220e7928bf48c0f181c4b494e08c0f3c3c0238097191200ac10e8295218a0dc4496892b16c238bc40e96351e9e4d1c42e88991e2200444a481cd0c5e43bc27587b5094e2b643c88349152e2fbc6e387648c0b083c1048233041608ac1ac950118f658ac9d1802b274a025c43f88830fb618145768c6711fe181c2c98f3d111a223c008913711d9181e1ac8209041e540463d962b0c0a319c105888304662bb49d1802b274a21fc3ed8097045623fc4a286dd0b263cf43038f292b7a23b6a5a88d5981a2f7cab98bf68c0b36347b9888703a2584447f87b30c0a1be2441c8811ab521fe208920116c11ea6a5a89bb0edb56bc606471fa72a0e8a38ecef9125a0dc484045fb8fc613a2225c7d10e96112a2fac19f1e35163e3a6874f261d16263d48c0e88373cfc7884149819e54740a4413f8c6247fc25f8ad30c1e1d3ca8e4113a79623f431e8112825b4f2c47e811381b62bba07dc6e10dca004202dc4950e8e1f0c25c8e3b09d204fc276402f805e2d9a01ad2970f5d00ce25f87d119223282018c7d1097e18c407d402f806200d402d8b4b005e36fc20d8b5300662d1c2ca8617022500ce019908516b500be4d0805b169600cc5ad8589167e106c5a9802f21e22cda017c02f0062078c1d8861b025916260198b5b0f9a492c2c48b47134200cc5ad805b169600bc0188b530c2e43c459b8c731ae62cea2c4c9a100662d6c3e6805b169600bc01893b90e3a2cec59b841b16a6186c639441b8066497c5ad41138bea2c443b6887f16dd016e01990f716b500ce5b3803312162cfc1de8b6700b6) (ReplayFast.packedGroup 6 0x60e04b818311f205f410d8371045e0b520c1c09711fe1d3c3a6807f018105fe0e485c502fe060c033838089a7107438e8bdf06aa13d4400829918ba5a2c21e8c7d0e16310c6e08c750a4631bc3a584d28e17025c2d486952b923314667874f0e9a1c2a18fc4f510020a6404b8d45063e0b4c2088b15052e0b5677c892c852f104404b82f105820a5c03f874d19890b4e14c8d4506aa025c424837f01ba0b4c03582f1052e333c47f874f05a90b4e04b80690d4e004c169484986e6201690786a71c09200663d871d8f9a074a32fc6f107c11756a6980d329c1134e449881a85ff24bc17f8ef884430a544a9871d00dd074e0e99085012d074e26982210e9e025c3a6807f11f613d463d82990222074c09dc13b0703025c03f920f07020dfa09dc8f9012e1a9c09d41d3812e31ec110874f0e9a01fc47c952f0f5608d49078ef9027712742f3411198661d2c637874f012e1d3403f88fb11f213d414c88df11b62fdc0889009197e04ec6068411255e2c54a7783ad17be08f46a2926d14aa1004402892f083a0544400413b812e23e48048cbf17ee30cc3a58c6f0e9e1d3403f88fb09ea0a6446f88db083e04ec0a885d50cbe0dfca7783ad17be49b449781d3100319ec62184fd09f619546388dba8bab025c47c920f0d4e5aa209dc41f012e23e48048cbf18661d2c637874f0e9a01fc47d84f505322c8c47088df11b2236c06080e10276101490786a72662215462185f714c2370c4fd8ecf168d04ee070874b18de1d3c04b874d00fe23ec47c8c5d1646237c46c88db0cbe0dfca7783ad02762f7c11e87750bc6464410382d7140219ec62189fd09fa13e45c7865482232fdc619874b18de1d3c04b874d00fe23ec47c8b2309ea238446f8bc5100203040889031039a19e45a88c43181a107ca6a85d5140e280c327864d13da2d1c4b58405092e2d62400c74f012e1d3403f81510baa3034208816d162a197c1e682351df201ac9b3892e8bab2f145fb8c3311c2237c46d841f29aa280450389fb13da0f842028497197e2d644b544d384421d3c04b874d00fe23e463d84d30c46178a269c0970e9e1d3403f845591f623c21c0d36d0479088663d84550702088404b918d1df208d45364497a36a025a1c0d3cb11fa13d404b849724e1088622a93cb253e31ec9078455279613d404b8221070217542698c328bab115463d8097236a08fc62883ad06aa2fdc1ab8c0d012e23647488a07140627b456f906f18fa00ac621908d02262f12110c45506aa2fdc1ab8c0d279613d463d80970186036c06e8bc500d61754619880104423142400d12f012d175604b84d3898a124c65d445598f6025c47f817d09a61154907837f27320a5c03582f1043609641328f1288ab134c2ea809711fe169c61985a9188605f463d818b11c2237c46c88db0d4e200411f8259042209945ef862b17ee303442485e901b62f1407583b3072628045028a07140627ec6cb89ed144a4234628971918ea3c4c19b8d17083e101422a812307c2193c4b54849812e174c1be863d07992006034809711fe05f426992270baa169c2d484f518f60a6462e821b055e4ec441f880105a6174c58a4801812e1a9c2f480db18ea1ebc25387ad10ba0aac0348c3311be236446d883f0a8231bc16984f31a1610448da8047154a572c6288b591001134e2ea809711fe05f463d822b041208bc3d687af1df2134c2f480db01ba0ddc023806b052e150427944d3894e025c0be822f1df2169c61984f511be236430a84d30c6a32fc2f98a651ea618042a4967e8c03217404b817d045e08ac5ef85a709ea0a6462e881d1a3e212463a86011f19347e04b8ef92319175604b88ff18f61754663c49d23192e6e24e920e95f3025c9828ef88317062c6d284f50533025c3968d1f05310f4e698809685cb1be400894a11291062e6d287b5012e331c57c8c33031631f401593a3188631d4642900105ca0f4c2528bf70296212c8da863516bf483c20c92fa909730cc5e280eb0762238446f88d918a232fca808b5903c642347378a690a9a26ac5048b5f27d5052e06d83c50c7a0114b54937502950f4e04b867b0d4e1a7c9078c512a021eac6aa8bf7158a2f120c5cda5012e13d4663818b05ca31d4157920f1c86025a157c6a710921274b40418b9b4a331c57c809707a61014208920f0832303428f86a71096062c31a92fa83172f14212893318662c8c47088df11b2236c628962b197e2d640f18de3106e2b7c56e8ae31b8627ec79685f307c21c54234864d03160aba425c097109624c647e80929097025c06d84250d4e24cc61988e111be236446d900910aa179c628962b197e125c6f193cb15be2b747288dc313f608ac2fb8b9b07c10f4e6d28cc715f230cc4988d55186636945e284f5012e0f4c31a8c51051e2fdc1aa83b92b3a0dec77c80dd0bba3714b40806a87a7025c42583d318a20a3c5fb83550772567477c892e9097025c4258dc51df203742f1817d04564e62498ccc712661ed404b88e111b231d4642962f0f562fdcb138d55178a0a3c7498c5114061a7c31a8adf125e49545908c6f1262310a6aac09701b635526f7c6f116752be66d28cc7012e2be46f4d3a318e9376e62886b70d7a3ab46214dc1a746025a57cc0970b4e331c3da88ab05ca38dc64286231e5635040e792611d66112c47d85e515f2))) (q (q (ReplayFast.packedGroup 6 0x13d41d1885d10be31bc41f88128747025c24e8bdf027631ec9d18c75066e04343f38c670316237446c83a3103a150445f8ab91dc61e4425384e90c7a49621d1cbdf012e31ec1c093a318ea05fc12181d3093a0cdc0be88fd021a319c0c584f511ba2364497927d0a92101462885770b02231455c8ac11dc625543c990b1047e2f141dd871e8703025c63d817f0486169c6198bdf025a310c0868c67031613d463e8381241e0e8c63a962f066e219c14c8a19103a15dc48c43a398f60e04907809709ea0aba1c0c09718f605fc121892c8533219c7864243896a05f20bfcbdf18f6090c0bf892d18fa31ec0968c43021a319c59184f5012e238446f88d911b610142088c0d084a0e046288ddb11662b744fd89fd07c20f7c3268ad905310e0663e8411181a1094202809711b25c648048c752c5e2f1443383370ee60ed4968417f848631ec04b817f236a49f4907854505ab18d42f0417f812e04ec63d93a318ea090c0bf88fb17be31740868c670316236c628950105aa0e04637881f10be0e6455c8ab715823a8455189551a160aac1d180db178a0ed48588213080a2e9460643a38316025c2f384830ece087464e837f0c8a2f121c0c8fb18f6025c8b2875100fe179c5cd892f24da0dfa16ac24302fe23ec5ef813b021a319c04b81d310be352c63783cd0ea61d44430424382fe23ec5ef813b18f60434633818b09ea025c46e86a71df21a7c9078243274631d4a80833705aa2fdc789821d1a8a0bec4d4885d10be205c63742d5812e04ec63d93a318ea1a7c62886a7241e19ec0bf88fb17be04b4621810d11be236c7058bc503c60e0416a8cbf0e2a29f454389fd12aa195485893a902a20f546f28c0c85ab31ec04b86a7241e23ec705804727461a7c31182d4870331ec04b86a7241e23ec705804727461a7c30a8b5905ab0b542ef8cd106d71bd498a42d588aa025a121c09718f61a7c6288ef905ae1a9c907867b02fe23ec5ef812d188604346338b23031613d447088df11ba236446d8c7d2c56376c16a8381178a011c0f183b5205e1c542bb85210c2a2d641b58bf7074631bc27e88711cf63d7c56f8add04863b8c4fe87910caa129c0a88b8f0bb636d460643a391f6025c8b2875100fe041c6bc80c10c1a12ec0e586fa8703025c4708e0b24262fdc1d6836b8492369a16ac8df11b20b520bfcf7902fd0b5653e8a7b13fa353450d8fd1181905fe63d80971bd2025c63d817f1df204346338bdf03a6217c14cc85918dd074e5fb8c7b021a319c0c588dd1dea2a7c504968d19f630320bfcbdf02fe0434633813b18f631745fb8249012e0ebc9d18c7503a62a7c4c38a0926465a3410e8b151819074e0868c670492062c27a88dd11b2074a0bfc10d18ce31ec5ef8bf700d209240c584f5012e237446c80db178a4e8c63a83cd02fe2a7c0e9cef516aa2174586417f98ce2fdc1248987141220ecb46821d258e303209dc4f5053231ea096cc7b2bce025a086c1d30f9a043404b8623025a2f14591810d0c2a074c3c6818b09ea025c6198c7b0532317409d88f911fa05f42d485d303ea310c0bf879d05a62f7c3e4863518ea2d746288cbf2a020cdc42e82d514ca29a46e18f5312aa29fc46290df1d864ea457581df10560d0401642d591be23642fb85f301ca3db2169c22b2a5d05fe08680970c6a30cc0968bc517ee03ac04b813b0b52310c63d810d0ba605f49cf85cf0ba223f447c84f503a6238446c8c51211a139c3e88a6514d22f7c7a98a0907660e4c11f8b5d1a3e152430083cd06f904ee08684f5012e04ec2ee866d11fe49c49e5413b89ea31ec14c817f06aa23fc3a7874d02761f440e9417f986604b463d810d0c2a074c04b93b109c2179c57c835702fd04b6086863d012d04461aa8e0a821b025c086812d02210a5e1e28a1c8223200408682d303a61c7414b88ff16660442169c801021a025c06d817d273e3be466385e8852f025c06d8355100a382a086c71d03a6025c0868c330b4e0dac307829706aa504447f4297812e20040e984f505321c740868c330ab63cac6a087d1039e4cfc71f95aa835b483c0c1c6a71a75043638e8801012e17ac0868b590d3e2d7c24b8800821b0b54400871d021a0d5c20881830e16310c496841106ae17ac04b88df11b2236c33d86a71df21a7c6288cbf163a29844fe865502a2100414b8db483072004086841106ae17ac38e8bc5012e237c46d8bf7030619ec35386951df21a7c6218c51197e423453089fd0caa05445968db502fa30020c1c80119f604362f5871d178a13d44008299012e237c606810d17ee454c35b8cbf2e3244bc491417f97ee30342f58bc5012e237c34f8cbf22a5043638e84f510020e0462182d50bd62f1404b88d9021a19ec34f8c51197e2c746e18a7f03c61c549d19500821b05fc9fc93f1039a04320bfc80109ea0a641c0835503a6025c3ce817f03060eac1d1810d010a070416984d311f205f410d837506e208bc2f4892f035a4f0a269c09711fe3acc2f1410d812e0434990831f82fa01fc2f14183900213d414c838106aa074c04b879d02fe060c1ce81cd148a0434755418386aa074c04b879d10020e9c18f818282ff0d545be93f102fe0eaa1c0c0970d2a571a16ac71d178a13d4400829903a6025c07080eb17ee0d543ce93f107560e9c18f84d3030607240bf94972321) (ReplayFast.packedGroup 6 0x26662282951a62026225ac349086209ba24cc06f1889125e6558c4288ab022404286f887a73cf480b43b3a54e58aca808881106624aca29920f08220a7e29c829f128d0d7e63396df052a3192199c1a908320dea189c1ff04060c4a194c98913aa0942184cf8122ee077a143d11d1e5635043e488890c1109ee15a82b118a909d656f8a031109062e75490c32135043602b8a3481270d7c302403b81ae041c96740018126025c01d80012aa22fe201dc093012e000401d92f317c100ee0c5810d000200ec13a80930baa01841e988dd18ee31a4a5b8ed91de900ee01d827581264ecc04b403b84ea0e0c6f68001012604340c584f5012e238446e88db0baa00ec63b833704f631a41248e3901be00ac0698d89050e20645d0881711f223ec3a8807f10ba178c2f289a90a8608746d742879b1209cc04b881d18be35fc42e881b11f223ec3a8875300fe49b41bf80590bc509ee000803b18ee024c2ea8273070609d40868097061209ec14382f110b6321c2a2959f2566037c069850e861309cc6a282ab18ee0cdc2ea809711b623ec3a8875300fe0dfc59e8405166a020c6c49324850f000401d809304e60e0c086818b09ea025c409827b10ba1cac041403b8126043401d809684f70d5c1668eaa80771d1401d8afe84eb049404942199b7e1402000c09710b20002109ca3f166d074e4c08aaf1059049687a8096811f1324a784001821a024c0478001032e0a1c6ce809714d655447c54001811e025c049813b1e220c040e9810d25e60a5435b8d5f075a18942f58287010201840c588d914d64ec47878d85010620749e28499125a19ec77c82d7024a254c000412591ba23646328bf517ba4d14b8040018316237c46e82750002315c58b8c631bfe03365bf8ab48003000462c8bdb1afe2fca000c18b012e16ec47088df11ba13f427d84f904262bdc5d78bcb16fe078c20f89a10432007c4be8c5501c626640738001019a0492109c8df11ba3b0c1098ab515e62dfa13acc3d187e2f4c1098bb8811f024c6e68093052a074c143809704ea54ec53580830b4e4bcc06f808100c204340c588d911b612a41848c5b189e0b3c636806f290a0ccc5ee81e30eee0ed47af8f35077a0d54af5827b15be32640618f97011d0c2604180df00c223641848cd315c21dca184c0df2a7623642548083012e18942d3806111ba1e443c984a7047e3d1c30786b7039e03847e886fb15be4c245018f5d2dfe266c71994b31a265c4a143c0970c6e36cc8b842758126037c040829500c2074c086818b012e237446c88db20a654eca948adf1d42280c7718a6b25e6020c6e684a90f221e4c2aa84690612313c1678c3100de2b2c5ee81e30eee186c1de8355076a09d413d82868613020c06f88d9061230fc5e08bdb066e1ddc6264309847e020c06f88d9061252cc4cd8e33103e344c90397132b7e2b4c5e54309877a4d0c7ae8c03039a0ca20e9c1d3012e18ec04941d381261f644888092832f034c6ce829522b504ee4528d148207108462a409b8fba35945848d8f0205024e04b8c7b1bd231ec04b93b1013631ec04b809301b60f149a9812d9df2052a049c09318a2074c04d813b18ba31ec0968c43021a319c591818b012e238446d8bc503c6065c33d86a91df2016465382d7046a5b8c1788c6f17ee18ac27e84fb09f2217c1d88145181a107c10c80e31f6a0adc3bf8a968433238446d840902b6454422c4197812631445e281e303a6026c09d8c5d18f604b4621810d18ce2c8c0c5809711c2236c1d98493093a4f2c90783090bd6169c3118ed50bc6030c06e807f194e01ac0fa820f04323ffc63782d72dc618ac1d684fd09f613e45fb8c0d083e2e3c07186810812065c50a83e081c7256c4be8a3912ba12c4071935a86132f1462888ab04e630cc65f8b5910962fdc1dc830906f50ece5e28c51115609cc04b9193186632fc5ac884b17ee0c24169838182fa179a184cc670316156440e8273012e236406180dd194e0c2402189730702077c53f8a811b860c1473289848703010c4b98c6718de217c27c88ab0316236446d801f0702439c5328ab9156e39947718aa3130a2d541858d0a8613319c637885f09f213f45fb818b0ab2078c45582731646236418481df0702269c53281271cca03845d18d61117e08fc55c83a39dc62d521c0cc6718de217c4558b230316236446d8f5319a62a9c18290e716aa342c59b81fd13a20942184cc6718de217c4558b230316236446d8a7f14fa2a047cb8ee315460c140938b551a1607f426d4093813631ec04b869f236a49f4907841901250b5623485551ea6219c45f8305117a0cd4290857d1496293451b898512b612c40aa81d7085e03a44c941d3812e04ec63d885911563d149d8809b2a021a7c8c680938a8a150416a809711fa024c0bfc63523d5026e63d810d18ce025c5ef817f11f223f40be85a704860e049d18c750612026ca808859276224b48c68c6f0a82217c0e98fbf193a5b6c82193f509b21ca2184c3a317be025c09d8c7b274631d419b817f0486169c619817d03ea23f462e812d188604346338b23031613d446c920f2cfe46d440e8c51197e0ecc0e988bf1c162ae455f8bc516b23cb41da81e30ab2077c8ac83088767090cb3f920f11f2217442f8c6f1036329c6a293988747025c63d93a318ea05fc47c810d18ce)) (q (ReplayFast.packedGroup 6 0x2fe43e68c690fb2317c39887b518a6217444c88971dea004454e8a9f1dc606bc4f6898712aa2ae456d90bb034323144b984270af226120a4c5290fca2f843ef8c77066e17542798bf90f9a31a43ec8c5f0e621ed40698c530056026431781e9024a06341ab8b4902923adc611885d0b2e3bd46bf89a9152e1d7c10e8d570d1506365fc83af0492242c041818d083e280c51290ba829300ac65a83570342052400c8753059a41246869341102a3dc428390fd2932086a0a4d33902921d447a641e98c5e14a43f28be109e62fe41d787df18ee0cdc2ea87cd18d2092448587d918be1cc43da80d318a606fc2ac885d03d22fe4041818d083e1e7a0f4c2bf06ae32d4202840f08be07a45129339167a3b8c99f8d5d0f2d15665e38be117f231a462f87311dea1cac54f8c0f12aa191415f45298fca2f842798bf9075e1f7c63b83370baa1f3463482491216034c62985291b9a2f1c0df855910ba22649bd84e68ab3251c2c1841d0f3e0632294c7e509e61f7c2ea87cd18d21f6462f8c770f6a00ac04c80d3079230d42ce809d17c22fe41d7824918a62c9c025cbc7037e012c846861b1cde19f4340852914ca29a42bc8d9719a626ac504922104523182287c20904d513ce6e887cd0fbe1f9406984f3181e10f41ae85f1128e4ed43038573100620341668d09222d13ce3e6907f18d230d448480d318a62f1c30d802b013216740df87df0baa1f945f087d918be2c9c4929551012e32e453d81f318d5130e00c84c32881138e3a385b11e9911c63a384710f050d661ac92e489c321148d042f784721f3c6a982f709c6389a269c03f0b52493a264cc4b093230b225ac00126e5094e4b0825289331b0c35c80df0056026224bc2ed1df1071634f81a705fa01ac51585410e46071406d93f488f31aa46e241818d4e3be434a939303022cb2068c8f901a10fce3f1858d09e50bce02283c51b3e3882152c92110be409ca4090df117e203c5d441bb854a0bcc153418b8f92221c5b994008133026461d8ce717a601bc0698c390316134c6208c4512a60cdc0dd8c3f00c2207c45f8ac11e8a25541f98b61080a2bac6e68bb887e731140dd8c3f09a6310404c8c3b19ce2f4c03780d31872254c0308a6b0106062c40f8337117e2b044aa8ab91dc655445f594f1083e0fcc61e41bb988a21642698c4119ce2f4c19b806f01a630e44a98c45013211e4495892d16c221040d48a6b11963fdc0418beb0792107c5dc91a3119228946138a03264e06ea23ccc4508f220fc9074479880a134c6208ce717a60cdc03780d31872254c6228099214633742d58c3d14d637340418ae717d64c4c7808f3d169911be4958f4f16c107a63a981e88317339c04c9129093101be24c806f01be2414613890717d6062c6c38c3880df01bc237818b1872037c6738bd3013230ec3e98d13187e349c622406f88de062c61c80df19ce2f4c04c8c3b0fa611e45f58907188a01bc68986c5187d11e62028c4508de037c3e9818b1872339c5e98099187601bc14a8edf066e253c5dc83b508ae289c7a986c5187e01846ea446f94d631121adc0df1d62085c00d90568317037c1ad8c150316085c82b89e51d61062e24c818b188909be4368b3a83170d6c60a818b17d611bc535826e88df339c5e983b521162ee2137c0df0fa6020c0c58beb19ce2f4c19b894d013244a461d8b0b04de30f448188670d823cd45708ae51ea62554a2c88c510562f22137c35b13c230520c5cce701be25341c18bd3075e09bc4838099187610ac6898c3f0e960d6c60a846f1df20fcc2158ce717a60ebc4838a251442280c6a68de71272309c42e818b1916020a237cce701be25341c18bd3075e09bc4838099187610ac6898c3f0e960d6c60a870108f228945108a031a9a379c49d8c270d6e46249598da303164eec23791cf010511e66738bd307e74ea48788bb886b7037c622835b14d6415a1adc0df188a01bc4a6835b17d6241c2dd8ce717a629ac041847906d20ebc1f990f1096911e61ad8beb19ce2f4c1d7835b17d6037c6228a6b010601bc4a689070b761c0467384b521e243dc5dc9469184e414c8a9438b979233ca1adcc4506b61c0406f8a6b071629ac041806f07e72ee46738bd3084a4ea45108d4d21ee30f448188670ee502ee73c8dc301750d6e3809053184e037c75c8c45187a01bc433894d052a339c5e9809918761ee44828a6b06aa0ef482b835b1d0632621b8c977131109d6999893884df30f44338bd30f76240c5f58479049209bc54c893881330dc406f809904ea30f46228caf07e509d6622809922122ee41b880df2192309c1478c390f820ec4215890700de5cfc20a894f187e020c13a925487e71e345e983af120e01bc24b894f096a265a04cc37117d61abc04c437189a6034c61c84e122122ee41b88949099230f420e8c4100c23ccc5f583f309cf0ec49d487bb180a2882270d10906e225246ee8d6f17d63fec04180d3187231045dc84e12192309a270c8c907e732bc5e9437189c21d0c3e083f31b1a310427384e125de1d0c3e083f301a630e44a38ddf2706309c88481cb195e2ee45f587c10e862f4c46480831e3e0dc49628e270a8a1e12273c4e10f822922270cf3309a62fac2648c3d01a630e4620806121924ed420e8caf17a60ebc3dd8c0514424ea47f044d3852a3112264c7a31889) (ReplayFast.packedGroup 6 0x184a0f8cf850b8507b677e82ce82bb353447141498146061c0b1412f9a9a27cc50d4125a3324ea2072caa113761fcc3fa834f017713f427c82b118f101be404804b1b42034c92f94cf0c8224541d689110fca1f643da830706b601bc06f8701052a29ac36280831336018405d81ed01ca1adc0928c5717b231946898c62824b533c8f1899b299e1dcc4a78adf2be6280c7718ad12dfe129c689861101c25c4a072c94115be2b745708ae31d42280c5518acb2dfe3d4c4a795f31bfe09c4564881f1a26481c16a8bae81772bb42ce86cd12822b7c56e8a031dc62a8c8a28acb2dfe59bc564881f0002253c678898b1795012e02580e502ba0c54072926302ba308c025803f00de165c07287df0a7a025c0928c5f18fe314c75b9107029230d481b94cb037e02ec0978de301c210746cc81f0829318bc07287df07123b4c0a440e581ca18bc6b6815d0096043a188c7311de103960ae80e500963a8c08740bb95c63cb456f804b18fe24140ae8c23012e02ec38a864720ce2f1a0dfc90514c2370c6ab8adf1d7a171c244831081772b7c05d8ae281cb012c63f8b29186a05740df80e50c2a35b408741bf8baa012c0378c7f02ba14f46f088eb17f2340403083c1021d03962ea8c3518ee012c0ae853d024a31fc56f8add15c2370c5518f531566039443684af0a9e1554634910b037e2f8485f90aa837f05740258c7f07823f1426f40e5824a317c0ae8097184630d4025806f15be39e408c853d2a6e31fc59481171b862acc2538ae31e5a2b847a98ea10baa31dc59380e512b620ac19a838518d21f341e184b3146e292c1fa8f8d11862f842be87010cfa1c547e281be87eb21747008060878739e47508c3502ba308c04b81250786317a072c12518be057404b8c23186a012c0378adf1cf2046429e953718fe2ca408b8dc315662b847a98ea10baa31dc51c80e510560e1425983c389121cd475e87631d6e4d8485f438598ee31fc593901505c2296a08cc48b0d063af208bcadd13fa2b7c73c86850b8e061c32a40e5986a012c0378c7f15be370c73480e115ca255457085d5165224140ae953718ee14f46118097024a317c5938b3701ca2f1c1e18bf903e203c40798b8b1746262c4e1802d070a115a072cb371cf2241441b80e517462cec5c5886f085a270c1898a630b92046408b845c8787012c63f8c35120a0574a9b853d012e049462f83c307ea43c463443f598ee31fc39890150f6e270c1a38c98873f4b2c3b04217842e07921c9c86f048a0fda1a2cb87166d0cee5a8801085ef154c15fc9852cf905769d9804b29a6057210bc97f138107a6b35807e82bb42140ae41679bb2426a0aed2f317c2012ca73812518be31fc63481e9042e1b0463b833700de1edc3988d0102ce2f1c59382f724d2467415f8c351652343c50c829910f65414572852b09b600f430d857d1496261459f815d03ae46ba17bd4e718fe31a410b86c118ee0cdc3db8d0119a63b8c5708ab9099e33dc5a08f8d118a261441491c4857f169c0258c7f024a18ec0b392f317c231dc19b959f008e07a410b8c5f18d21edc68094e7094e3d1c35b893715c23d4c7c688c5296e15dc7ba42a58afa015c52841e9a5e607a4025863b02ce0a94269839e854b07a402581250c76317c63b8c690f6e059caa88fef0d6e0d14a4141e9824a53ec0f4885109ca351a0f4d4fb09263f8c2d484f082cf3f1484581670cd618fc092804b18fe0f243ef8d072b3d059e3e6866a8293354402589110c4a00fc4054125a19204940b3804b1a62049417b80d4824b3ccc884804b18fe0cec3208dcb0baa340469884de813b5bec967404b8096034c0158149178e07a4317863b186a3adc04e812483d3012c48841a192161edc54b8ab71bd63ed46de895922f9063648587b70e62283c4dc921b138a46fc54b8ab7154e0c1423189ef1f6a36f487382a48293012c7014139863a2de204ec09d01a6314c0158ac501310276025809d19be2f8204ec04b013a04965248bf881db34241d2409d84e603b463490f121ee30d4069802b013a421491d8eb718a602645e3908d1b8629fc2ea81bf0e06062a076c02b0132012c7f980d318a62c9c48582491222244c30a862f0c76191c1d6809d186a025c75b8c23178e42340758a6114d2370c8068d5713fa282453f81bf157a170c8ea865307ea0e4c38980a503721194213834b0a9a32c2025c0d30fbe53843ec87df009652dc3e68c6918be1f9463b84f30271012e3f28be10f9a31a42798bf904921f7c63b87d918be1ed40698c530056026459385d5075e052404e8c350b3a012c0158099029230d42ce80d3013a14a43f28be109e62fe41d787df18ee0cdc2ea87cd18d2092448587d918be1cc43da8c53164e06341ab81a110d221ac10d8797095a04945128a2113ba370c9918adb043a087c4b9897506fa25644c280c301da0d340ae8982824b1f3463487df18ee034c62987b50fb2317c3f28be109e62fe42ea802b0292027461a80990b3a04940d0886b10d207a40c68357022a14a41d78337049242ec730841d130a41244b98b3d0082030c06d8d17184648ec60889da84370ebc54e8a9f13da261c4aa8adb1cc20dc20d0c3af066e1cc477a8a9d153e3b8c4f6898712aa2ae456d90bb1cc206820f4c02b0132052461a859d01a602743f28be10fbe31dc19b85d509e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32f231bc905123a0a5453f8a7b1b863534704893707eb129c1fa462d94d6012a183c67d0b7651a404b890511d62b7c5718e791b863cb475e8483060d18ae0ed842f08b1126e23f849a8c4b037c63e461b89fa13e463c4609843a002a303cfcb10322054969856d0735181643291b289470d541d3808d259d126e2f3849b09461e04b3f460192b61ffa2f8c753173917761ae8cc5199e1d3c3a68b51020e43fc1d540a1814a02822edc355241e2aa484e45d387760d549078aa920b917461328b3d2672362c06743cb8e921d0c6979659077602721b6c8fb27960db41e545cf8e861fe43e18b130cdd171627195d6838f0d5c1dd843d155237940e383a48b6302e40f98489173d16ae0708774876722041d989468b032f0ca8e4557898e155a2b7d339059a3eea0c0c6a90301026604c8c428acb0d543a584e526720994166855d0735156e1628ef68ab31cd45d5451188221eaa283d1b524fa18d40e28fea861f0eec6d4971716290b2e19381d10ae6004203cc2cb058a01e400885070a220c3a2a9cf2b1a8246e4372933e863f05f46c8831e85e718f4179814a88bf1f7411c845f247e3c9a0fbc1f706960e3a2a3c3c50fba50da29fc94919d635ba294ce4509e712fc99c861289e3012c63d44378f861d0c25f93390212041c24a8f03090108c67ab849b0bba11fc3c4413b80ee10da069cbf700c72fe42948bfb01a62fb40318bf119ce2f2c2798bef0f7208c46e68bb115f60a545fa863b122a0eb429f813b0d6e13c419b81e314d621649d88be500c2325c9e28f8d266a24b455f8ac10cf63cb44aa902f06824ea229fc52917f608c40318a6b10b2065e49f81968a53018c5fc829517ea01bc5f689330a7e446c4a694a70a5114fe5fc8231010218ecae4849d12d113ce5fc823107ab18ec250872d1eae1782118c4f317ce01bc5f68bf9052a2fd4031803f17d6165c4a987d9122218bc655823107a913ce5f3806f17f20a545fa8063007e2fac2cb84f3046213c41ea8a6b0b1113ce5f7862f09e514f62038b4b0e3513ce0318bf10e62339c5e58be717f20a545fa87bb1b9a2ec40378bed0c3a00fc8ef8beb0b2e025c57d895303c629ac5f28547124a2fec1ea86b70d7e1aec58c89451d4e107419392d72752184451284a71cf23b8c2e185c70f2a12240628aee80c743dc0378ce7046213c4441853d00562c0c5fc80631d6213cc1eacbeb17da339c5e58dcd1762477c77e8a7d150e29ac4fe895517ca19549d483d5216114f644184f117f23ddc1188bed0a5329ac5fd8ce7179637345d88be5133651e481444f3a10a2f9a278c06f11d913963a58f4c87e3128c1f844cf9242270c5a3445198f654049d1800e83173dcc0e884550df2111c2b282eb0315040e49289c5138627bc5a38f810206194a1f4cd6f051b5894675400fac5600aca808c7b001e0a341d984f127490ece220843f002222344198ceb0ad6205c1f4892a851b003ca80962b033231ec4a389492706072c6d441999e52393c0088f112695003e007962b2a0231ec26784e4801f58aca809763001e3ca466a400fac565404bb1802b18f6003c62e88432a6a24ac0d586ad00d214fc1aa92f903320a344468d6f002225240e783a507560ee4135428d9086251c85a87d70c59066644387bf2169003eb159501001e3dcc6c682eb1ade15940c5400f990632fc6198c0d09e658aca8097630056310c4928c210b2e3e6c04b8c7b18a2319ca4681990e622f7c3dc83b3274a514c0078c6f067e483c02c828d0b1a39e46e18ee31386234c2e18cc928ae223468e8ce9035e0042175cf73110e36346f9856f1add066660684f32c5600ac621892519063e6c6108c330b3a32fca80976318f63144633948d0fc60664538865309ea0a3463788331102205c9e482eb119d0a364928a710ca629fc29483c1084613ec2284199ac5600ac6218f9b1842025c2ce950118f6314473c8dc30b8e2c7406180e11ac24e94007952f241e0a340cc45298e6224945918a71154a2d1c1e091d50ca62b641a8834f02be13ec27e8b8f0092209c43a87f489e758ac015950118f61014007445192a6114421082bf0e25003e1aa93a528a624ac5b08843066654c41dc800f047913c6208835716c221fca98819f04162e12272d4b517ee0ecc6378c670e723084b15802b1886165c490914b274a314404b8b23181a1db434e87a9083e23dc4e18a5313e213c4202892b1086139462e44f18b2e24841f083df168e056c0af816105620ad415b86bb0e0e1212272cc511842025c49085970e72270c55281fb14c2280420f881d1b8a21cc0d481a509be2f14aba83b10b86171c888877508ca1224062824d01ce012226fc3c51fca3f0c30a863101c22c7461944d3a74a00ac319841106ae24ac5b0892710fe54c41e28d44899f363444386dd1ee624fc5ba86f9096712fc98b41fb812e30842cb81fa854308e46c7920f054111961278427071d117e6979442881f34c460d840f22122efa207d0c901a6312c30e81e3005631a43d18c3d0cfa319426493b50e2a10745438955195e4ea45ec43c381b234bc68843c189f21a0c32943a18d660a7499c40f797fa2d3407b4391811a024a1c4c74f0e9a033c4d140a181420e421c2c0110dc2472a1add71724ed0c1e2dd94690e2232f42bb8e6d23050b56a0e8f1084e33b3426393390742) (ReplayFast.packedGroup 6 0x2efc9a693a903ea28945138e791ea6171c2e18ec3019203144158a62824b023c33e862d010606fc5ec8c65177e57a40928efc837f165c047867d0c5a020c0318349124a242c0b38a7114fe194c32a87110e2a07b4379852102be2e2439889b923a6334c24482290431037e316808300c60d2404c8925011e01bc06f899b299e1af449d84a902ce2b7a0bacdcd029e339c719416b995a3c845ee41679406270c3988f22829f0084091803f1b9a012c6e881211ace00fc1e98b4d2625048631687d9029d043e9e58faf096e356c69440b783c2353a040c06501b202da026cb6f0cfe195a010d0f7210a43c4026862500560264010806f16363d2c0258b6d1826025c14a862d10a601846178d7317a2023c6188953010646c45838bb703c60204031893f083e0b949d481af144a288c5138a291cf22a8c7a98f2d2896171c38d8483019203142bd8dd518562fa440e80f70e7e059a07bc7f504f61fca040c3bd14924bbc07b404d804235cc5e8808f00960a54618895300de18b40418933084a01341de835521e22edc5fe82cf275202648298a21145235347968e4900c21d2c7558c1316363bf2026c021009635cc5e88353011e0a5461889530c5a020c03183af084a0cdc4998f7727521ddc5128a210132280c6a6808116d2328c3a5823f10ba48aa010c04b00de0084316810f210a17ac04790f128d2020c1b487cd1492088403140218bd6421403790f128d20a543168083021e02644928369012e023c24c804d0eae1f043a186b5122e24440b58cf500c6019c20c8349121a048449f8d73231a3dec2c8804702ea19ec67c84a7013e17cc1988a9b150636046e1802108ce29fc38a852d2dfa059e3a08ba68243059c3b4863a809b17ac842806f21e251a40878369011e126431680830f9a01345da91531492018a026c7cd0242013495e89128243043c04785eb210a01bc878946906d21264316900a809b043c04c808f0cfa1f342f5908500de43c4a3482950c5a020c4928369012e12640df8625009a29242378063080a0d2448681210d062bcc5e09721168d06fe047867d0f9a0a5424c85eb00de24140df8637060e0fd42f9417391f60e22087d0f1210a00ac18a816701be24140378c89011e12642f5862d0106043c167902902e62b7c6e19094859f2284167410fa10a0c546b9810e859f04ac040417395c63cb456e89fb15be370c5018e790bd6421403794690056037c4828c890c96025c04784990c5a020c03197150b66165487492e9251e4a34025898b01e215640408bbd0f82245a0b3c0df120a01bc6448097011e12642f5862d01060eb41e383c9077a51a4031899b20520d240b38adf15c62b946e78fb901d603cc73c8a031b863cb44aa859523060b3c5d7819113164a3c9c4805f08d6101c3d2412390b2012a090c59d22a5023e17a808f077a012c09086b3210a048403782f5077a023c031862d01061bd435781151852441402586b310a600ac04c859d140e27b4075890d182e51a47bd85050bf21f04253922882430bd41de806300de191c627862d01061abc08a808f18524414501804b15be2434a4880df1912247c75484d7265a414a047c06f0c8e18b40908c890baa00ac04c858921ee18b404182f5077a018c1a4806f2922191c62786af0dea2f541da8c4b26be242c04788590f46025c60b8c490b2e3f52090c62d01060bd41de8063069201bca4886f517aa191c62783370d5e0ed41a186250056026487b8c4b0cce1eec047907b1402281450184051aae365c512804b02e61174090812310b224b404b8c170cf648d21a1c2f5077a01bc37a86af17aa0ed43238c4f00c618b40418349123e43dc625935f1c710bd6037870300de0bd4624839101be1b0461489050c5a020c212891f19121abc37a8bd5022a22ac6898c4d0e0e3cd449d94ab10ba414c3a587cd16721eb4536808d06851c1e37a82f500de44f45ea862d01060e4406f83370d8230a42128c890d5e0ed408a8adf15ca27745018955220a115c20288cb1d2a0874141823f1a4a300c04995ac85eb0e4406f806f0d8230a4482862d0106109448f8c890d5e1bd45ea83b5161e1d5c3838c4b0c8e313c86894ab066e1eec56f8ae115ca3b8c7a9895528b2231422e818f12f214ac0eb81d30e7221ec17a470780de1c0c6bd83910dea22ac31d46c19ffa18b4041806f0722037c212891f19121abc37a8bd5076a2c3c62490f71896240c3dc86c10c8e313c86883370ee62b7c5708ae51dc63d4c4aa8ad128b2231422e818f180e153c0eb89848e07191c62743918722357c1c88b390722012caa886b287231bd435781150096244c86287d90f9a1acc1aa84a30722403a37ad2f70c8e359c6b9806f18521abc08a862d010652448828a0315be1bd406f8c89123e52aa37acd7300961ace316808300560264492806f0d5e018c1d883492922312c61481970f4631243988fdc842f289456f818f08ba17345a082168d5f01bc6e68bba8a1f0cdc316808327522bac20e8425080a3d743128e952ebe143a0cbc62d032d1aa64858e72811f0e0c6269491011d18ee31d80d48d3b082c3c7440f98ae191c207468b975e42345e846839b86270c39995c28ae715cc2b387248cd71674a3885f68c8f0a5402546458102012a320c04b052a2d1462d8c570f762f5a31fc8df0002194a183c3070cfa)) (q (ReplayFast.packedGroup 6 0x142628480988d331a6404c46df8dde026236dc6df01311b6636d80988d9f1b6404c46918d220262347c68f01311a3634680988a27144c04c46c18dd6026228ac5150131143628680988d67479404c45af8b5e02622d4c5a901311abe1d78c468173240405c42d985b2203a170c7b725e9013e02782e081ef248407b4393886a0e4a0e2c1c523690a664a782988ae31d3c2b846a187664352087c113021d045e2cb8116827f00c409f407b8b3601ea345c9051ced1a0e1d990ce8cf30ecc81146758c6a287a315c7d72855071e4a8862a805700ac0e344e98a4e28c21e0c5970781119648584648233240408c44c38112130a048c643012100761dd801c89b72354274411d823a136a333c9511c25198e4828f0a8cb7253c78e448791f24e12012c025090d137648584dc807b247401e4649804a298a323c0691b6919160128ba68c830ecc79a45db8776176a1e5d3cb079512963e884a4812b0ee404a463f8e9a505a1cdc35d0735161e44485868c771d0c5224637864a38a22aec74b0ab918be49088728c5b1f0c67c461d92123322116c7490459175e3a58fc08bab1d2c6b4429d877e0a722d9c8db0c7d117e1e2845e86c7221c98d418186c606022d2c74f1c8916263a18662804f009c2784569892a4762165c96125b10a76080829d26720b2a014c0450fa200a21d4c67501310b2e12f93c7075223ec06b84c5282e0b2c30941bb8cf20262014c25f06c21b3c0dd80291f25156614d829502ce0a7c0f68fb31236597c68544df91f61d3c133874d09bd143e3a38749020d141614a816705ca1eec20644ed923e24ea273d51d1981137e08383aa800f001c89a400f800e003a228c00708a1135e00384de83f7001c0fd4477800e11da264c007197d12a60038dda8947001c3d44499800e56aa249c0070ed90126003804888df001cb174133800e04ca235c00722cd119e0038834815f001c057440f800e55d2206c00716a90fd6003950087ab001c92c43d3800e5a321e6c00721c90f2600394b4878f001cb1343bd800e58aa1d9c007298d0ec600395108747001c6724391800e53321c4c00729a10e1e003914e86d3001ca71435f800e57021a9c00728c10d0e003948c8663001ca3a4315800e4002188c00716b10c1e0038e4085eb001c1e642e5800e2f7a167c00716450af60038648853f001c6374295800e31d213dc007186508860038c828433001c610420f800e2f120f6c00718b906fe00387e68343001c6424197a0b2167405485a1138a27bc32a418d800e30842cb817b800e52d43e34175800e31420b5c00718f620cc1d9888128a624ac953829f241d059e0038c66829f001c4038bf6824b124c2404123800e0e8a090c58b09d9037e6f2971706b101e640a80791025035648e865a811f001c5918c0d18de05840ad861a811b001c2d385e506f60dfc23a820f046a547408383cc8107103415e934880df0d24906877480c7167c486867d0e6219ac50789c51706474c0798387152e27bc24582291966086432940618e6e05ea025cb8f009900fe4a990b0800f3734003402180560262003c0070fb2339c5248647000e037c010804b07aa03548648196800f037c7588021011e18b40418aed000e315c5df806f00c657a41d8803f17b2191c631806118ca254c2b48dd4807f18b40418349078e4bcc6b88097007e34dc7978c2c80df00840038bbf1ace008462b804b00422f6406f8c63011e01bc14a835f00c231940928dfe800f00840918099000e16ec09083bd06aa359c251900f011a3744049412199ce048c04c80070b2e16ec04b80df1d62018c485802115da18b4041834911ee28244e289ed1372334c4dd8a8913862ae4025829500c2023c023864102425bfc5658f2324361a2c4a9881f117a1d8c253862f1f49048e06f8644800f001c091955101be0084047806f183a2ed460c8bcf00960a540308c1f2992207c7c681259ea2143a091cd67000f192c06f8eb1004201bc3168007078e4bcc6b68d71176a18541b4905f0bad001e316808300c60d2401080df15da3ac40478e3302462bdc5e78bd7175e2f6c20f864700c22f745a28953103e1aa4126804b024a1a840c685a30b4a001c0d08a351b8e2a8c3b18ba9203d049640f808f12a6037c03080630c5a020c20f890b1d62008400084b5024a407c3129269154a065c2538a030b5634a2092c0631216037c75880210c5a020c54b8a9f15462824b7f8acb2de23c8a091c0630c5a020c20f8e330c5a020c031834901be00846708a0519a6012c090caed052a01843208ef481bf0084047862d010637340918097007e0264492814f00c60d240258295024205d406f8c1b176a307cad98c9b12161a84609862f1ada2f3caa196c081bf05d40108123007e37340a7804b0242018c31680830132249404b808f0b2e037c30a861d1ada2efc5de9721175e242c398907681bf0084091803f0132165c0ba8dcd029e012c090862d0106018c49280970fd2023c0378ce701be0d7c48582950c5a020c4a9816a81bf00fc0258641012e02642cb82950c5a020c0318349124a023c06f893f024a1adc35d86bf16322514753841d0b8206fc4858167144a2ae411081ed02d508864858bbd06222eba0f6c4e703c62bdc5eb84592a82437c6f741bf8d6e00fc04c8597011e19f404b806f17b22c5c20784c918ca) (ReplayFast.packedGroup 6 0x13614f84fb0a961af448d893715ba27f455186530cae1ff42c9859d02a20aac13d81832726146c20088fb06ca12dc092400d855e08640008bb302ea040c31286bd08a213c414f891b104e209440f82cf103a01340b383911f662b745718ae513fa3cb42598c090386375c300857f1496293c4c28a2d02aa19542ce861f001a10bc0de80e701a5003648d86bd1f662b744fe82cf0386375c300857f149626140aa86550b3a09ec2c9861515ca0d74006841d050a06f40708e18838707840ed8c72801b1af47d98add13fa2b7c7718ae512360b3c6eb86010afe292c51b8985085e05540de86570caa038427e859d09620034567404d89e200045d981750206189435e8451053e246c4138825103e207425982f703c2070c21783c712ca29440ba804d0c4a0e242bf8dd680fb0b9403e83ad1f25070e0ba81e10c4a1af422882cf11c62b745718ae513fa3cb460487170c2a0afc0ba86250d7a06bc0aa81bd0caa03842c9859d04f618340e1860e85ef207425986bd059e256c59d842f11c62b8c7968b92855f13c410c8001176605d408186250d7a0a7c48d8827104a207c40e80070fd60abc17b83310cae12ce33d840a866305d422889fd15ba2c8470d827b009a034a17bc7eb0c4a21e40ba86bd08a2246c167842f126a2e1c59b868103c2195c4fe8a7d15ba0bdc38b42af853e1fac0818625000e1d5c278821900022ecc48d871f02a20abc20e8da8855f05440ba86250d7a114410c881d055e24ec56e89fd081619ec77c86530c8e1674336828704f50abe1c483b1009b169ca098cc4800305d408186250d7a114414f891b104e2094167842500022b7445988e311ce23a443b88790fda1fac259804b87be0f9437883308003040c3128425079e05d435e84510eae13c414f891b0e3e209c4128733059e20744fd89fd01aa012c00087ef0ca2262c069804d0caa054439d808f25164c040fa827b07224ce432f866d11f61d344b3404d8cf61934497840507c5012e0818625084a05d435e82cf053e209441380d5154627f43ab84f112361c7c399881d0ffa168c15a82b70cf61a04025804d125e256c230815f1676152c907851d055d03564fe89fb0d7a246c43b88790fda1fac2c3868112b62cec0af80d511ea0f9232fc00108a205d431286bd053e246c21289fb0ca227f41e786550e764a2c980827b050e0e42328c8f50ca20f922d1c7fd0ca60adc2d1804a8b0f246c43b88790fd6195c0af815b18e512ce50a89ef1f0203544ad833182be2cea18cc45b056a0ce20e1c4c70dd5040e3ab871f09e2040c9d1821882070a7c01089210eae1c7c40e85bb0b2e0da408186150442103c37a81991e52070c4a289470dba3c445ba83190966233c3f1817a83873ca40cc86f5111e221c788801102f6252407f804503860f140a6410382ea008433e875706d2165c14f892109e21c7c41388250e660b3c081885d111e221c446833102ce004413d86f70dea06644a483c901a62ecc249841d141e474c47b89c3152e1d6c24489f114e237ac7da826384c62e3c32f8a388207494c40e8103128e1b743a9858706851d4e37a8f2907921a5e5ba84b2820705d4010867d0eae0da42cb85bb104e209439982cf103a040c13d86f50b06251c36e800f1766111c395869714fa42da198c7570e3e0a7c19884f08e772ecc1a7808e8663221c0ba86170662040a2c3cf731b1a11540e885870021040e010859d104e209440f87330bd613240ba82cf103a4e8c9d2892b012e0864007867b080a10445d9872b14c229f438883ef251a1cec0b3810305aa124a39dcd2d0c011cae49089fd0e1213f4329470b895a12246c0470993fa283c8ea834f171d110e37a8f010e3d0e7e1dc8355125e572c1bd8333045608d499c8ef9073d0b5638484f108861c2a138cd6f11360b541384443903a35bc22182eb053e1cac14a42eb85d60a3439d833e8e5735bc44d84450886207c9cb81ec8e171c243858d8d0e3f0a7c14a881f03d91c2e278881d0e151c766b18efc8e273c5c68b470b8e863df41aa82d1001225244a387830f4256120b9c74f0e9a0d541dd9659278e05ca168c2d523c2252c98f82d100211c264489709164a214a383c7c30e86257a077c59d138e272c4c286cb0bee34740774703897e3a64418452981c214a2293c7c30e8612fc76893708893149c0ed870d0e122cec3298a1708911bee2588a39147a2564b6589648deb14fcbb18f108adf4ce42b7929d1f611bbe3a0873f1aae27f46d58ebd078247540518644875f034c1d782e48d630d4c13d80d3176611ac2ce9110827f1f2499c813e82e71d0c0b946af917e14ac46245578f96097c2ab42818c5203ec00884bb05010c8e74083230b590c0e4a986ae85b30c0c16c42e192020b82027c051009d01860af806083cf0ebc0f345f1ae32248a0e2c1c524f90a663dd8298821f188c087413fa20204fa03dc61900f5130e03492be80f317c403c43c192420f02179c89b0985024604882f287971d1c1e5406580ca4892325c64b0d611bae32586fa8d5b192c35640158c96005200bc64b002d19de3258f3c8a37192c28d45178c96145a28ec64b0a39026633b80988ce319c404c46738ce602620bcc179013105be0b780988d371a6c04c46618cc202620b8c171013105de0bb80988cd319a404c46658cca026234ac6950131))) (q (q (ReplayFast.packedGroup 6 0x270c87689fb1546166c08482b5056e0122084c3df1cc6102410940d58c4a109426481750d7a16bc36386c90d6e246c3ab966b01720ec406980d52796131430980e102122174445893901fe2b7c0a78a030ee90426262846101a61d5c1b48733200618fc3e5823f04d20b941d791110602081c2cd804881ab16bc8eb85af11fe1d34b35951d2bae3acc33984990d361a64907949300d502e61aa81808047207414f881f104a209c3ab84f10e3e040c000807d079e0da439980230172062406a93f927e21f2c12f9309021217046d6863f020d03562dd800f0c4a10941aa83cf06d2246c0ba82cf103a0b940ce80af041e0ed406a85af11fe59ac3a6810723ae073c13383a702ba19ec497840506e641040608a2302a244e20aec91b1dfa29fc53e8a7b1cf227ec6a684ed11c6239c3f685c707ca030c5cb40d58cfa3bf453e8a7b01aa05720e7c6df0d8200420e5c5970cfa2e3477e419d86aa0eec2d683231d02040476585d08313189413d83890b2a109448d89c315be114427641438f921c0a05cc6250762034c3ab83691236209c4128733103a02e415b8189086205d42ca827b08a23aa456f8add15c6280c4fd8f2d27120f7c1728405125e19ec77e8031041d02e60698431017221dc43c87ed02860626228898a82870b3c2cd859916a6257459b845102a6102435040b98b76246c0ba82cf260225042c9859516a62b8c228827b166e3cb49468099acd604fc2074023903a0a7c40f8825104e1d5c278871f0206000403e83690c4a246c3998175059e059c1c880070132034c26e843115be2b7457293011dc627ec4aa84511662008c05c8b5716a627dc59b840903c20c641ef40b9856e02e2011c75d1f6a008a05cc24d132902663ab84f1053e209c0818001103a207c412871f00fa059c1e7875706d2189448d8175059e11447838fb30b26166c2cc859515ba2b8c13d89fb1e5a0674212820f1dfa2c0433d8b37125e050c59f407d853e01f43128007069e0f3c249835111d223d41a3875706d216ec14f873302ea0b3c0078f3501322b7c5718ae51cf23b8c796895501721adc26486c90d8e16bc47f90fb0eae0da42dd8175041e103c0c481c98d1248b20c4c1670eae0da41678b370c922f3459f85c92be2118406182e505a61d5205cc625084a16ec0078167079e1d5c1b4829f123605d416780b90b5e23fc0ce820f081e3bf4580867b166e19244978b3f0b92101423080c320821d541698188833b16b4191844d1d96278a05cc5bb02ea0b3c13d82210d164a342568c78801b0384080800c80fb0d3c1e7849306a223a41a3875706d216ec312873302ea0b3c0078099033a2b7c56e8ae315ca370c7968955030201f41dd817311fe16bc359827b04420994b3690e880fb1894212834f079e124c1a888f5068e16ec16780af041e4a3477e81e31302192433d871913f224bc2bb84052082116c1d683b5065602e4172807d0f6a4fc498485c111a1060635b84c90b5e23fcb35874d03010676212891b02ea3f4479a86670b9a1adc2648879009216bc230966b0303041c8eb409991d223d435e867d0131049647488f502ea0b3c495920f125219ec34c86bd013322cc3958adc801b2c4413d40018eae13c410c81030e3e207400085a90d2a24bc0068181033a179c09286710132072c239419d8c4a2ecc2128451053e059c7a48add13f610142d482af033a17840e486730ad6188c35b86150c4a109414f81671e922b944aa817508aa22a431e820f03c6410422d8afd076a0cac2bb82e50fc623420e4c1a71766101448d8151292e4b2471183e10392034c1a38373074906063128bb3084a1a5449785a908a20a7c48d81750302069c157819d0bc2073c33994972592072415f8613098a07a20e7cbb3080a114431281750d6e15ac0e7888b0df200443138603041e0bdc33c814f2af90bde3369156839f18945d9842508a205d436f81cf03a20afe13d8de315ca255406d8405041e41041d6814f06de0e92157c6712af602620ced0dd151e57ec33941818c4a2ecc2128695125e10142d48451053e179c2f181250ce202640a881cb033a222c9648e5d03020e241d886270c06083c1c38df303130ed417241818b5212a45d9842502ea01340d980d315ca50c44aa93f102e618ec10783ad2081049629b967e809b1a542d48099095205449c381b2801b1a54205400188a21d5c2788219053e040c312891b0e3e209c412881f02ea0b3c40e86bd00022ecc157800d060201d421688e315be2b745718ae5140627f47968955009a049415f801105ee04540f1902f0e2a185418886010b4e060c9c9892f03020624084942d0c190bde180801104322ecc107840b08220d5c5cc8ef905da01c215fc1750c4a1af4228842d11c62b744fe8ae512aa2b8c7968adf14062ecc10c891b057e083c17b832d86ba104470542f7841e086467e840b08220d5c5cc849725a90afe03a845102ea0b3c08a81e3205e1c542bb86150622060c30084bb272624bc0c082bf0313034c0a7845908ba06242da8fcc857f169c662860f020e11d480385fb008d0496312842d07120e441d88125010e131c2ab8d7505ca083c19691a2809b12cc5d9400d855e13c410c8001176605d4081862508a20a7c399881d001a152c09284b3009a2eca092c38907220ec42d38cc5050a1d343a784df0675) (ReplayFast.packedGroup 6 0xb541718979009225640b389b31416091c1db402f81560b3c1e7841102c600ac4d7802f01a504f6000829f09e207b4319817511c2114413d813d09e223cc0f6881d1766124c1e585d303d2208c09241e983da16e414a413d8a5614c4297926f1ac63b1a08dc82310422cda081c057156220ba04ccfed09e1022e39684f081071ed43df820680fb3df4895803a8047185420791a90621003e47488f511de1af43b78936801b05e4332874711fd000640e829f104a209c3ab84f10e3e040c00080230132046c2dd800f11d223d41a38bb306d2189448d881f02ea102c33d800d01162c54a9880c300fa103c965969b0b8e56b405a8a531a9a3d246f1893b02ce09ec35b91d680fb2c54061881d081619ec20888e911ea0d1c2dd891b0eae05d41dd83c5281a04f406982e506960d3403e80191c5e07a456f8f491bc6386c0b3808304f507a63ab83690b7639e477185c70b9608843ad90af02ce1f24408407d81861d5c1b485bb02ea0b3c067846112b207a456f8e791dc6171c2e582210eb64ce403e820683d3246c7c4887903d1022e1d6867b176610442dd800f068e1d5c1b4829f0c4a246c0ba82cf06ea0574109819f0416022c1dc83bb047a083c20780d500d2078c1ce86ad0cc219940bc88ff0e9a11ec0b386131e9225bc13d8adf005a064c561408b8416067c0a8867b0c4a05d4069808b00d61a6435e92b91c35022e2dd800f0c4a295411a844f0602022a105c19f002a08bc0f7c69900d5022e069834d0696067c33d88e90eae16ec0ba82cf047a01a4356866102f211840178959149e25f40f481e115c63cb40458bc3044100360118bb30eae13c440e840b0cf6104414f871f0206000404c811b0b76003c1a3862506f20dec199815d03de084cb8b800d041601ac34c8017002a033a109d3491f221a72105c0d3069a0d2c1a3837b01860de42dd800f11d223d43ab83690c4a246c0ba82cf046a0bb411782e525a6033c180846112b207a456f8e791dc6324c2e582210eb604fc103d0af02cd07a633385cd167500361a3833308220de433d88e90b76246c006869900d60bb411793490d6619840c48c9314a635347a4893b0302059a0c4c615217a0882006c34706f219ec47485bb02ea1af4356893b00d22b7c73c8dc31926003430a82210b6e3b9c740415d810a1a74038411b868e2ecc3ab841d078e046c205841107764b546d4819f06f20dec6a2869d0416176c04280b1002e1a6208dc41d0b760d1c5d9875701ab104496a8da92e2e0dec1bf83b91a8902663ab84f100462ecc00085bb0206207404c80d50b2a09ec08d841d078e16b420892d5073e35140a6c30f1ce1046e0a680d3000203542cc859b053e1ccc3ab81030c4a0da4011809902ce0e4400381090b76246c41382cf001e3d2456f8add1dc62a8c0ae82e50f72467408d8deb12ba27a452191fd1a061554731415d800203542ca827b0742000406a859504f602643ab84f100462ecc40e8411073d053600080d50b2a09ec08186250132001c1c8816700462ecc14f891b09e2209c4128175103a0e0c0ae86c712822b7c56e8a031dc62a8c0c48b77072e0e3c56787b901c20eb425382e5029e18c4022814d0816367c90f8610831318940ba86c70b32166c003839102ce16ec14f891b059e09345a9895d166e27a434491fd1a06153400781e11bad05762ca827b0b32166c399875706d2042448d882702ea0b3c0ae86c912822b745518189049a25742af4189923605d4364894115be280c0d78b77072e0e3c3dc80e101ce0eb4172820f0c6201148c2415d8eae0da408482cf170206246698ae102b906262ca8599123620943998acf1d1a1d742588a39147a285c5ab896509fe0acc681899515550356081862501320e440b38757004600041b4829f1236209c39989c315be03540aec4511e9103563128175053e059c1c8800701aa1b1c36486c30e66246c3ab8369141e2a5c4e18aa5021210ac2168b3b1312279c51d815d057207f400284b1159d057659d8a1712361ccc6818e63000a11a413e8acf0f720ca206ac75706d20352084c1750d7a165c06ac4511e0d02663ab84f1004600041b485bb053e040c312891b0e3e1ccc0ba878d01321af42cb80d50212103c03e88f90f9212fc81c870310ba0ec41e3930082131e3406a81750cfa165c31286bd0b76246c41382cf0212294c6ab8d4d13e629f432987eb09f6003c471842d1811042633e85970c4a1af45d9875706d2246c41388250e660b3c2e385c3090605741d889c314e247540c38963136204220aec4bf0f92030c3818411162a1eac6a280471f3a0e6a084c5971236270c5388adf0ca647543f580a302c606e44a040d582ea19f42cb86250d7a1d5c1b485bb1236209c39982cf04f608841c48a830cd6270c50789bb11ee474c5388adf14c2294c3af865323aa065c2e387eb0fde3db40db8187128226541868c5481331d5c00083690b760a7c08186251236209c412873302ea0b3c04c827b099208841c48595138629fc56f800f0cc64a341a28936813313c40118bb3103a020e2d7840b06ae59ac47f869b0d321d3403581790c8e020c75981cf23ad01f62dd809880471d5c000829f02061c7c2788827104a207c40e80230c4a05d436386c90d7a01f43ab8369053e246c39982cf08a2109406a81670722001c7a48adf15ba)) (q (ReplayFast.packedGroup 6 0x360038167027a086404b829f1236008c00081ed02ea01f45d984510132022c00685970d7a3c1a006c5af06ba33147cc87470a1e00ec0bc800d0ce61b040e78285284900362d78f99198a1d1c0bc835d0a1e03041b9800c81170b9449980d3078e022a006c5af06ba33147cc800d1f220c6c0e784bb2ab5026e9c7892b0d324e4a04cc27b0992587a03ec2e5053e059c003891b004601f40698431011709240698451075e0fda03ec29f02ea008c09e8097043224cc1c88007000207b42288f3501162b8c03e852b0a623cb41dd820f081e39f2045c2e512660e440f68175059e01f41dd820f1e6a10945728955020501f60b383550e7224cc1c8891b02ea022c56f8e7b1f6613242d7807c81170d541e689c30b2601f6676807c805f1d2472c4023800207b414f802f041e026c312812505ca053404c808b004502660f68193084a02620c9c45103da064c04cc0991765064e0ba81e303da0b3c1e7849309e23d5c0c98ae315ca3cb44aa8edb0205064e7a48f7d02cd040e1da81e31dd24ea422c84090205053610c809b0c4a23cc470800103da0a7c40e814d052a13c44118206829b00040f6802f081e08641078451103a053411981930e861efc3c1848309e223d41a388e102ea07bc118867b0cfa102c3598f7d092508c638e85c283df4dc42644193915600bc2078219041e049417283b5013618940ba81e308a223d44708001053e0b3c0b3819312de3d241738adf15c639e47968edb0392040a0c9c09b0c4a001c00081ed029a08ec0ba8451103a10742128bb309e2102c6d4867b02a2067c00781ee829b00040f6802f081e049404d817508a223d4470829f103a43843ea81670432083c17283b50c4a078c40e878b090613c40a6896f1e92101456f90cb125d0536312841d084a0f1c0a68bb2824b00040f6881d09e204947f6849304723d5c39695cb04624f8490741898d3607ba092c02f081e086400084f1013618940ba820f03c6114447488f511e623840f6829f103a162411c8167000e06245d98493084a3cd4ae58ae5080a483c4aa845b0a3e0b8c09241898c4a102c2088b150cf6572c06183c70b8e33347a4409b800207b404d84930c6613c2091cfed082203d61bd83792e2e084a04dc00103da062404d802102ea0acc35d86bf04ee00bc1078219081e0b540b380210cfa0b941da83830bd6078c47a88e1053e0b3c37a8295104620840918247130a25fc08d899f0192171c52e89ab025202a407a412382ce0b9414a87bb11d223d447082cf0a0a048c54b8a251aae4ea401f85c707a2064c016409b84ee00bc00081ed0136051e0f682390772051a04dc09b09e10ace13b82b30b4e0d1c00081ed05725bec23f88fe8573008440e85a70c4612848c992b516e21cb427b80690c950ace0108175005e083c0f1845111ea2384477800103da086420781cb0cfa3bf40618a7d150e27f44aa96fb23aa194c1728151076a3ba439d84f1087a36a213bc021005e083c22888e911ea238400081ed02ea0b3c13d84c90622062410c82bd039619f477e80c3014a2b1453f80d31cf2370c77196fb05aa3b1c73285f305ca011c0b384831a3a129c2578aef0a0a1f54277418989e23fb424981639eae1cb424d8f78805f00bc10c813d800207b43cd84f0813b0fc42e9402f91e60d1c00081ed053e20742dd802f0442058c09e8493013a13c209ec5bb027a08820b1c625103a00040f6802f0c2a16ec1108035000e059c22888e911e623bc14f81632672082c35b893715be3b8c0c4826709ce129c5678e8101a60924136c45f05c9099e01a81670e8e125425b85690f06323c17287b51dea034a0c4c221267200d411f8189159e129c2738747092a11c4240420ba67242f430689e30b01062611f822126721ed43ee8f5f04da1adc0c44163800207b4312881d02c623cc470829f04161f5414a84f1040f2084103420b8e9208cc3c240358e861f0c595914d097e00d20b1c625005e16ec110861508a20d1c00081ed053e2074411829502c6082c29390e08417208c14a87d505ce0b8c40e81671e922b944aa897908b60eb40ea81e9020216dc1d392cf15aa33b20f4c547075d058e0f48220805f20742788ec1000213c40b18625005e1144474834711de07b40ba829f04ce082c0f4827714a635347a4893b02ce1af413ec5af0ff109de411829511ea238440e85c309063cdc47088f50b86120c2e380c3068e20740b38f4915ca25544bc83ad256a324c1be841104720074249426788a223a447a88f3068e2384477800103da05d414f851f0a56149429785c314a6355c6a68aa114fa1c4435e85af0ff2059c0038f491e6a1ff420e8bb305564e4c1fd420b89e2189447988e103da2074103c633024a2eca0f4c41d0b5a0f1a0b1c02f0b7600040f6829f103a13c44798347013a124c09ec3bb04ed027601084110816138c0158d9b1e62034c1728295013a036406786ad0a864ad204ec337082219bc58a88ff0ff208743bc816708ce26d2017c45111d223d4479834711c223bc00081ed02ea207413d84c909e204f431280210cfa00bc73c8dc30b8e170c2fb81970186120c2978d1d01c24ad404e80d30696191204ec3bb05aa0272017c0210cfa045447a88ef053e0b3c5128a7114fe1954329928d07de02ac3f587ef09fa13ec0178bb309261cec1a4834f07ba) (ReplayFast.packedGroup 6 0xb3c4dc89c326022a9c53884330fea03dc3428ad885bf034c49983b11766124c98140d1884a246c4a080d115ba0ac4551948085a705d4a9d8e7b0c490b4634a85a90d6e24a449682fd0ce219cc66e87268593144c33842bf848a0982104cbb3053e00043fa82b50fe60b3c07b84fb011e10248d2804883e31f5c37f41cf8e861f0c25f87af04124ce48a683250b76025c73c82bf086e184ca5e81cf1086165c33e81f0857f08e480e42b98e5e0c1c40a42b38a1a206213ac43510fa093c13a4063895e018a041d5a71ba6004435986db0ce1019628980651ba6020a137c86f04dd058e3a5889302c509de409850d00d5096637084c70aba182c12c933884e3004416485d484c303cc0788048840f167433e861721d2171c0708fb682cb1cc4433909682c7144c40941598e863852041c0830d66144c36c8670828f2cfc603413390ba4f22094c67b0ce1046e4ae8a4e82131a3c084410d9ade364a068c597123610944a08add13fa0f0439540c18b2e0b3c4fe872b23aa2ecc0a88400816300643a684c526721202041c68d0d2201aa01dc017016100363eb800c80471a3c205400d81060b92002c73903cd0006000800509e25c6438f40058002277c2784001853e207400081ed001a1894010803b02ce1ce4103829509e2208c42f800508a212840b180d30182008c31e80d08183128414a81671d8a1e2409982e5043a440a011c20f0e5a05d40f182cf125e3594202827b099216745628e6f14be1a042148427169500160008023001a1894010829f124200ec0b38739040e0a54411882102ca05d410c867d0b2e025c42f82cf000a0f240948057041e103c228810d03c61afc35d81470182171c52c8a5d1aae365c4d5895514fa046c38d40c180421aec35f820f043219f42cb8921059e03240608b3712fa288c4d6898514662a8c0ac848f09fa19620a3c021043219f42cb809714e229dc73c89550182171a086c175043219f404b82cf08a204ec0e58a7d13fa0432094c03b000a0f240008023001a1894010829f1242059c39c8207052a208c41081650252051c02bc05706463c420a3c1750042086433e8597012e083c20785c31aae29f409dc17508a23bf2094c03b02ce00141e48001004600343128021053e248439c8207052a208c410816502ea086433e8597012e0b3c35b86bf0d76114402b820f081e078c2e18a5914ba355c6cb89ab12aa29f438d80c1023722e445a82610236083c0f1816712160f2431281ed028e0d5417283b5007e4ea409484050812107409d80e117660eac18080df04d50986107845109e207b40ba8985028e0d541728a85076a4ea41238bb305061074091821d061d03061078219059e03240a38b3705ca2614542802d007d015e3188101041620f413088a31ade252a002c00d0c4a00040118021053e248401d81670e72081c14a8823104205942f58175043219f42cb809710be13c40f6881d03f626ec4e28a9714a627bc0028615081e015c2e580c301821adc10592b506b2099e24f920e84971eec17241599242193c95181488183030c010867d0b2e2484167865323aa054405181870c3607d499c820b04ce064ca8e80c106ca2eca02bc29f02ce0a542f580050b2e1ce449089c513de19f442f81ed059e120c138865323aa13f427d848f145e28d451b8057096205540ac8799130a092c32242718c2a1adc95a820a800b248439c859713862a944e289ef1376294c33e885f059e474c2e3810d0d7e1aec1388003000a13f423186590ffa1e640c3830b090909c624181ed091e28bc51b84b108ce396a086c5971242194c8ea84fd021905960ba82190cfa165c04b8167059e09ec26483cd068608840b2859f14e226ec8ea8a530b8e043624781870219081e0cf93a309e107be32991770e29076e1bd837f04720bd20cfc45111560a7c01d81670e72003431280211242008c00081ed103a025c10c859709e2067c37a819901a62ecc0f382e50fae08da0cfc175043219f42cb809702ce09ec26483cd068608840b2859f14fe2a0c97384af09d1064e010867d0b2e248435b8f1123aa194c7c0830102be31520b2c3430442474a0a9c27105a105362c487430f7e43841b188870f0608cc13487e1062e132c468413d8e861efc42b8782806b103c01a8220824b0d5c208840b042613840cf86ac807700040f6881d0e0e13c2006c00d000207b43e1800103da003440e803a82131acc338410384be47d201dc7432e7a13c2006c13d004600040f6881d0076003404d84f081331f5c017809902e205e43a384710f0618ac2a1867081331f5c33981bb0d361a6423885192e0a01ac2b0833d108d00360008023027a003401d800712660e440b38219012e0a7c0818bb301a609cc39c891b02ea0b3c40e845109e2190456f8add15ca43b44e189fb04fe25548318f3b0862246c71183df01320ad416f82b71042257465b81530d8e15e46eb4103976600040f68023027a003401d8273053e059c39c800712660e4410c8097123605d4167838308a23cd42128adf15ba2b9487689c313f625542cd810307be0f8404c82b505be0adc410895912ba32dc0a989d308b61b1c12888b71ebd040e20293288133166c1ef83e1056a0b7c15b8b5312ba27d455689af067220bc22d805303b6059203ec9650092291cb75403b853e059c10c80970211)))) (q (q (q (ReplayFast.packedGroup 6 0x204a014c3bf005101fe0b88d8e803f007c18b869f00fd027623b84a50341024e0eb81dc81230d5c0b48eed19150236010851b0ad615b4a83407185822cb40388014810b0214388408991de23d432c40858d721af461b404d804202240428f91058e005c3aa403d803247ec00b80851fb201c200fc859009a0d54167803d053e000400f867b0d3e1a5477c86a704861cb40ba892105ae105cb71811105ca083c0f193a3052a11dc19b808d11fe024413d84c90622167438a81ef14fa2a0454389fd1ea6255432a8605275206e48cb8c5481230444b71804706aa188c1b581530b2206fc6408ed70bbe302c3aa408d8002007c34f8175009a3be420b93a3052a1cb4b71847705ca0cdc0f682430d2a0a7c1aa86250a461af47de842507220e245d9808d1989007e00f807fa36a483c31a849d038a17a201fcab7083a2a8c4e692d4803f013400f80db00fe044200fc17500020a7c167803d041e078c9d18295125a1014208920f176602440c1862504f6132418880210f3616740f68309003e0b9423b8d21007e024c5138a2101ba0ba45a5815f01d2264200fc03d02ea083c9d1892d08220244312879b009a0084907818306222ecc20b800106aa0ee40be84a5013a007a06ec42306822d2c01f82e9144d024e38c8abb19e502465d98405052a34d48208a211a9a392435e82d0809b2164026407f80fe483a026c79b2746013434f927d236a3c6c90785450a8205fc06d8b42809b4e8c14a8001053e1e6c0f680d3007a05d40488ef90486105c026811501b60c341728477066e044c31e8b990bca087424187671526371c4c38955156e0a2c7308cf30c0a01042bc8370809b024477c841705ae090c33d8175009a18949d1829500420a7c3cd81ed01a600f4107814504f6188c0878ed5012602340b381a101c6217c35b80dc81c70f6c306408d8c4602346a040dd81a62ecc20f8493052a05140f182cf02ce0f24176824f049a03745008a2314fa1dd422c871701ce10245a540dd9766107c14f892100020b3c4fd89fd154616cc80f862f1ed613e4047901301c5024e1b592df253a3c44a1a96d281234e8c3cd8f1b0122036c089807f098601aa048c79b009a18949d18f1b02ea0084069820f012209ec2648311211a1674534915313562ecc652841106ae030c261837b06fe01ac17a822b093a0e02048c1ad12590136000829f0f3607b4069803d076610ac48d8091052a34d492a85d91a2612d456f8add15ca0b947508a031b862a8c685804d012624c480440938d3e0aac27a80d308560ecc107809304f63a4c07588f509260d341a5839508224d24185815101ba1adc36685a90ce1037613d80eb059e17f47b68b5b03ae06f2049c295000207b42d386210bc2120c93d855302cd01360488d350f3607b414a829f1236034c21583b324aa2b745518d0b15ca25545718f2d13fa2b7c5018ea11a260b942ec84f5000212d423582cf007a16ec0ba804d125a19ec34a8ef90d7a024c10780db052d024e27e84fb09f2078c817845d117640840fb82d9091901360ba842b059e10142088459038e2ecc0f080f700990246b8c829f1236034c215879b08d605d49d2867b0d2a3be470d86bd15ba27f42d9809104f60a3c2ce928b041e195424980db02a2191a048c175274a1a5435e867b01a6386c56e89fd0b662b7c7508ef9082e1e6c235800103da02448a184830ed608740898b988123034c0ba93a50d2a386c572895515c63cb456e8aa31df2105c35e84790cf610ac3cd81ed007a083c0f1845d0e2a0cac30a80911a820a1c087808d8cda0232048c417053e246c0008167000e520459882ab05ca08d417f407f893a352201ec09106aa0eb401e845100fe083c1da82e5063203741d68091007a114403f820f076a0b940be831900ce19d203fc69f193a044431c85ff063e483a01ec09100fe0d541d6803d01c2024c64e811105f2047c77383a6823f024c0488111193a0be4096409381220d541d6820f076a0b9418c809301bb483c03580dd06f5024e1d68091041e0ed4172817d06323be41aa82570122083c1da82e506323be4496809308222ecc03383ad0122083c1da82e502fa01fc01e80e127e20c6477c811f06aa2074545853b194e0abc04ec29f02ce0a5442f81a100ce07b4398820f01c20b3c1d3823f030619d413d8343099205d4074859d081a0c2454b8aa301ed024e048820f076a0b9418c890e80ff027410783b505ca5bec11c932908fe0374822920e807b024401e82e5076a083c64e80db022218f417c920f1df2381201ec3ad0122007c31283191df2052c1aa817d04ae037433a806b030609ec049831100fe00f42848cfb055d007e18c8ef906aa4e8c25281a102fa095c06e806b03060d5418c8ef902fa095c06184a502ce4e8c14a80210296083c139827b01260d0c283817509920c4458e81e314ca29a46e18f53135629fc0ef915900fe049c808801f053e217c873425786f62e6c2f3417d8b4e05f4498809384ae024a18cc4172dc500f62f58355007a3f1c20e8425176610441968f1f25aa0dec1bc8b7d0336351449e93f10026001a048c14f075e50fc0484317a7460fd2186c417052d07760ee8ba285ef1afc59d42ed86920a5414f8167083e217c35442e7913a428205dc9210fd2000416787f301761fd2171c2190b2e025c49087e90002) (ReplayFast.packedGroup 6 0xcc2378701003e2174433886d10de059c3a5804315be2b845728f5312aa05141d6814b128604ac1728337076a083c0408ca7269e204c0b18d4508fa19dc06794a882971d2c1d68a03003e08642ca8bb3037a025c24980d3029e0ebc02a89c3008a1f449a787370e6a2b3413082a7047e4c2a0a2cdc31cf21d2c5d9842504f6007c10c859503da0a54167838908de025c041894308ee0b941aa833708ba115c0c78405029605141dd808106f235149a7414b930a06dc4de8c0703ca231c30c81948107280c24980d3138634fc39b8082808700cc14a886702ce1d2c42e8bb3084a11bc590868f0086052c20c805512862aa4172807b876a083a02ac14f2d6a0eba021c29510de21b423781ad130a26f44c489d512ee2ecc7e886b704de1094590886710ba007c10c859503da0b3c0de80330e02025c0ae80d302ae01545108315116211740c78be300860794245807b169e57420aec68f0066059c3a581ed052a11bc1c1894305ca04ac1aa814b066e1acc20c81f51d3e099412a87ad16ba135439281d503824c7422e821d144a27749914055852a21bc436846f035a26144de8bb3084a2c84347826f1fa2219c0b3874b10ba007c10c8595059e06f4380809700aa0cdc0a58163030a20740ab8a53156a28840db8cf308ba065430c81e482af034c2498bb3195207cc4dd8d3f01071cd4130405581a6124c4e48bb3084a165416781bd02ae2a245298a2102ba17bc84d806f14021cdc5a789fb010601542458829044a1d9a0aec9c90322301c5f1805509161d8c3b387370449055e0698493037a077c4dd414b994e055c034967e828b086413d859506be0512096c42d065e063c45f882b02131abc0e2401b803600ca01ec50d0a9100ce00f803d021218945d9842508d607b469a8219052a0a7c00087db08de1c0404b815d0bb2344c09684f505ca0684019814b02fa1adc24982e282bb18945d984251a6a0a5414f800107660e440a582e523de148c35b85af1941052e9fc8131261240d2096c4251e6a17646898adf15ba2b847508aa31ea639d40968764826312fc12e80fb006504b668588bd21ce15340fc8204821318941c4803d0fb611bc00f809702122bb40d0829b059e000414f8295043207b40b38bb3084a3cd468983f915be2b8477183cd060a10341a48121869e0d441654109871200f43ed846f003e025c3c682cf053e0a5410c8d3503da11ac13d8bb30b2a109479a85d91a262b7c1728dc31386124c1a7835100524fc47b6835f12d900f601e862480e312fc31480330b4a1f4437280fb1522365412e83652bae041c190925b080500f6000801f007a01c41c8829b03422bb414a85eb079e11bc14f8167123615440609255193e0fe456f8add15c212c47718aa31ea628e420687f521ce279c8fe40c1803e107401f83c680e310441ab8e871e9e01c458a8379025a04c479c8cef1aee530499c40719d0e3d3c208835704260bec0ae806b2cce162c2a2817d1fce00543e8823c807f0d5c0a5403d871211bc00f809700e20684000829f0c4a0a5410c8d3503da09ec0b3891b007e0b9401e840b004619ec366856311d500f67a7803d018100fe48d8d13007e0e62060cf4f0342025c0609667024208741158d1b15123534b0e88eb02110486208835702410306208835705f603042614121962a03061bc83c5025901c62088357071211bc00f809700e2102c011867b1dee0b5c14f8625052a086469a81ed08d609ec48d8d050d9a2b744fe8aa30782342c15580c080e310441ab838908de007c31282951a6a07b42358071083a0f1c075d2d527f203546a2952080e309ec10c8595053e246c167878d0822025c92a8d130bb22b7c56e82e51b86270c55187d10242342c288835f041e080c06980eb04fe3db42fc403d88220d5c77b868f260a01c401e80cf025906de52581b682431f441ab83c529de01141bc930704260bec067889f09721244090417986ae1044205855b0c0d058e5d9868f02c6062cb3f84050832105c28682b3233e09c415586db166a0ea406992c907d63d8a0bbc68f0b5e05f40b886cf0ce60b2428a8413058a05dc008817906ca0fec1939590845f4ce44978ef70d4a08bc764416f8d1e16bc0be86cf03ba59ac339851502de329a0ebc74b06ae10440eb8f4d05224ce41668efa83bf1cd439b8bb3037a353465481ad0cb6262413089d526ca4c2a0eec68f02fa1434b3f41d7882215920b8cef70d9e16bc0be86730a1a05c403541c7930a2e8c60388be80cb1dcc49c891d00ca3c620e2c2a5118906f648f8f18836f301c0db41b98b2e122c8d541b78afa2e8c46341ad8dae198c7e88f1882af329c13b40838de22f8c0ab83e080cb1d1441c80650d1e062c041850d2725062e347892e82071d0c3e28f59136e0c9c0814183954607ec81384f502f9042635b810882ff1acc7bc417d8d9e1a3c2d78670814f029c0db87fa829716b406a41459fe2083a03fc07f004504b6b4d971723f5049e0c58d8c823f0b3c000829f10be03da08ec42123a101ce039886501ed044e7b9888721420442012cbb302b605840af8aa3059e000414f808f056a02ec5a58863167600944ad867f0a6504466c68f73127e41aa087c22919ae1192074ccff0239039e38a87110de615ec0e140dd998a1d3c66285dd0e9a10e421d810727ee184a06dc7510a16)) (q (ReplayFast.packedGroup 6 0x2c95a8549080a0ddc285845b2cb207544bd4033871211bc3128295000234d45d98f3515c23d4c02182e5076a3b0c10787b5079600ca021c7dd2df64ca40d38d8f046d00ce35a85d300ce33d2014c0230712006c23787010c4a0a5413d803d176606f4014802d02ce219c79a8ae115ca3d4c4aa803310ce1d143f48bb3084a0b3c3ab8917012a1ed417283370532063c357897903a500a63128bb3084a007c10c827b0b2a0a54167838908de025c000829f1a6a495456f8add15c22b945518f5312aa00a40b38739290251641e682e507ae117c994845708b20d7c107920f1b92147c04940298c4a2ecc212829508de0e2414f925515ca25545708f5315be370c73c8d35000209ec00f8219059e025c3e187430052025435a82e519ea0cdc0c284191552230c22b835f080e38242a78042807b105400d402d807a00b2021c195054900f63a288390f86295c887849f092a4d5458f8516805b1a3c41c802d03161d143e18a57221e48f424a93550346035c66786b30cd23a6426682c280531d0c3e1835502fe08cc91385708047006c011814f08be0eba011c389003611bc380801f012e189414a821904f60f1c06980231766124c0de8029053e00f459086cd15be2ba4501820f007f2ecc48b845f0f860f4c172403d803600ce41c868f0316483c016c58b093e00f2014c595059e495456f8add15ca280c8768db912aa1dd4a6a80f301e2083c59f845f137a1a4c1724023803600a41e780d3078e007c10c82950c4a0b3c00d846f0e02000414f8d351236495456f8add15ca280c6e189fd1546255401186cd07824ba4107845f05ca0cdc0c7845708ba00b416e87f50fee23cc27d83e703620ffa014c745107205e2011c68f06ae104403f802307fa3e448fd884d1b6233f400c85190751006e2378701003e025c019801b0bd618a403682cf0c4a0a5410c81ed008600a41c180750722059c433873101f600fc48e859717663cd456f8ae11d423b8c4e18f531f2a08fc0278e8100f60222014c043075a07b400f8219052a189400d803308de025c1d8814f075e01540188ca702ce077401488670e6224742cb849320d21a0a021c1ed003e086414a8625059e00cc00d806d0c5217ac2378701012e010c1c180750722059c4338731007e06f45d98f3515be2b847508ee31ea62b447ca84a7047e013c08e859713863a040448273066e06fc0238f9f118902261a8859710ce3cd456f8ee31f2a2b445708f5315ba27f47508c25011100fe1ae80750c52104401f811b050a3bfc3708cef0c1604041ce933906b60dea021c1ed003e086414a8625003618a4019846f012e0ec41e380d3008606f45d98493025a059c39890cd15be280c77189c30eea2b442cb80e1094e1b3c308412d89262ecc31281bd01a60ec4098893907ee2b7c11f8a030b5604b2098c4bf09262ecc31281bd01a60ec414a86290e0221744378121026208fc09c82e51dde3a440b783370d6e280c308860b042e4ce49a38115010e042a021c0d3078e0ec40f6801f04320a5431282cf0066006c03685eb08de025c021891d0b2e051449c8adf15ba2b847508ee313fa3d4c0a581670e62229c13a8ad11f2a3ed44e1827f184a013c08481570da6194c8ea82e108d205540a3876282af1cc44c286fb138e1224144414b8066075c00d41458c4a219c0eb81668113042404486d302be4752084c91d0da21554329408986a20d3c19486fb065e11a4084815b011100a61ab8411081600a41bc411d8b5e1b3c30540fb8b5e1b3c0be860d0a2a4594083407580ea03ec08e412d9afa048407dc89501f5048625f9122823b01d457a8d7c80eb1d2c03a411b807e046c21c80fa82370d7401f843b087200446778585097604041ce85750502391c1ea4075897e3a7c8ab933901f63282036c6290f6a068423b84bf0e960964648903a808705c442081768037006c3124029846a3bda00dc389006611bc380801f012e006c0de82cf052a08640f6827b17661654021877315be2b745708ee31ea600a41d6806d00ea11dc1728337076a3b0c46286af041e207408e81670e6254148ce887b141e15f41a8811a823b0d54172874b0256058c33b8b3d019e121c23e841726aa0de203ac383052a1dcc5708f5315be3b8c7508add03da0b3c13980750342059c3988f952a0a013c43d8a0f069e0d4459f8961138e292c4eb822504a2346c1978cda80eb1d2c3e8825f06c22ffa036c3ad03da007c04b8493029e0ebc4e180550c8601143978731194e059c3e88075102a206472384ef14ce01b203acacd054e0aa411a83ec80530e2414a801b1766010c3b98ae512aa2b847a9827b003e08642ca81ed059e06f4019846f0e02025c0a28121005201d408e812d080a1ed43d581a082430a545d9877315ca25545708f5315ba27f421281ed059e06f4380847705ca0cdc76188c508ae063c40e882b080a04240c5892f0daa1534695402987060a543b98adf1dc62b7413d82190b2a07b4167809704e600a40d081670e623e54a828121141d00a66e1827b043216543a587d104be00a43d7835f094e17e407093f0828b2ecc3b98ae512aa2b847a98adf1406277421282cf0926034c1fb89c31a7e3a4c10087310e6a03c45a78975137e01040a282530f7a0cdc7618759051505161979541031e0762021c27b03da0a5400d81bd0712) (ReplayFast.packedGroup 6 0x1f0cb9f4033804621740198038804f1e3401c81ed003e086414a800b02ea0b3c01187e90c4a0ef404b92a7004e00a433d85970d7a00f456e8ae313fa3cb48ea86530276083c03881d700622ecc172819d23de034c24982df105601841d7839280e308642cb81750d7a2b744fe865323aa2b7c73c8ae31e5a370c57082cf012e0e24110827b022e06e41f780851c121c542e186f30b422e8c23684491eda270c2168312807b002c0ba8625004600a435e8295077a23ac724827b03ae2eca01cc023052a002c312886702ce1d2c437886d10ba07b400f821902ea0ef404b92a7004e00a433d85970d7a00e456f8add15c6370c4fe8f2d0ca604ec27a820f1026206c653883f00b206a40d28aa90762135c6a281391fea048413d83af010500e601486bd004e0a54433816710ba386c069812b06aa00e41c48677127622cc20e8bb327f203547ed8eb5077608f441f92c080734ce41328120806720e44948d3d03561d1440a881305de33740354029a54e1a6c34c920f1985008e0058625077a0a54014839102ce00cc011802902ce000414a800b077a189469a829f072200cc01c8ae11ea65164172891b15ba2a8ca408ae31e5a2b7c00f809704321ce40ba82cf01a609fc01e863317660b7c15b82b116a601b422f840e80db4a3459b868722d900f648d86bd0d8e1b2401e8bb309260ad4876807c80730b4c79a803d176500ce14f802902ce1ce41c8800b0c4a246c69a8001003e0a541de809703da06842a880330bd600e456f8add15c23a847718aa31ea640843b28e5b2902375487381f91f5a28e44e482248073007c00583bd0c4a00a4019829f1a6a0e4448d915f1e6a03045d94033834207b414f81670e720e44000829502ea025c13d84c92bea3d7c2ac8fbd00722b7457181fd066a3cb403a40298016189469a8001052a0ef4036807115be2b845018f53006601ec3da807f02060b9419b8029118501fe019807115ca25545708f530016189469a8001003e0a540ba83bd078e01fc207803105ca0ebc19b845d0e1e230a03fc3c700160ef40ba86251a6a01b40388adf14062b847a9803300f61ed457289551cf21d0c000801f04320a5404b807f05ca0ebc19b91a308ba230c107870d039e1ba43c385931e8501fe005862502ea01b43a18033077a34d40388adf14062b847a9807b0f6a2b944aa8ae31e5a007c10c8295229a12fc0189251192215b4044407b8e86000414a8ec305ca040c6998031229a0ec41e380d3047e18dc0a78529072900ce0388ae512aa2b8c7968ae11ea62b7c6e18e7915ba01b43a187570f1a002c312829f1a6a000400f8219052a05d41de80970712088413d84c90b2a34e4947928d0be60384253807b0f6a01fc0698c8d24a218cc5d98033261210947478a6d074a0eec107407f8b2a2a8c48d82cf051e03c46dc8f6d0fe61cfc3228b3f1c3e172203dc2cf1d86439c30288bd05ca2d2c6468c9501a501c6036800b0c4a34d414f829502ea0ef45b2806500e209ea014c5770e0600a4023862d01ad01c60388bb306ba00a2038c07102e901b63c6800b0c4a0a7c48d8d350002007c10c829502ea0ef423581ed00da2b7c56e8ae115c62b947508dc315463d4c79689550fe61fd46ea84f505ca1f4403d807f097e00c42d28c91081e02247f48e6b27e1022610781e3029e0f1c22e8e8f11761adc35e81290e3501fe48d821902ea0b3c04b8389044209ec26485951a7217cc50780a904063db203dcdd505ca246c55187f309ea1fd410c8175012e40843b290e70c0a22f4241848903f2153403a80b10062169404f840f00921924364928c80eb246c10c8175012e0e24110827b0992165469c928d141e02a4324406d852a0a7c00583bd02ea189469a806500da2ecc038ce490d7a02e2036c00b02ea0a54312829f16ca09ec1de8d3500ca07b41ae806d05ca03044718523030101b625f87d10b4a32447f4825f0e9a1ec406e8107297a10e47b4406587620f1c7c4403da71e026c34d8d8e805b0394544401b8b2e0a7c39c84251236000416780d126022504342834f06a22b7455180ba80271224324895d171e1a1436591d480175c64237801b0016189414a801300da0e4401688390e8a010c038402d80da059c011c29f12360004433804305ca092c7618ab7156a2a8c6a694811f121dcc155841d25aa2eca009c2950c4a004c0b38867078e0ec400d846f004620e43a2806502f22b7c5d9891714060f4c3ee82e48047004c0b380d3078e0ec414a8625001618a400d846f003e000414f891b24aa2b7c56e8ee3030653c4249802305c9004e005801b002600f4016407180da01547bc9339045e099c95a406d8c521f0c54880d7005101562e9801d109a127c95a403d8e8a20e4314914d0f8612fc5bd8893221e2a4408e849f0a2e4d52016c629229a1f0c25f87430f5e4494928933915aa021c677810b109e363c77b81eb0ae500a63e184bf1d324dc2009c00b0c52006c3e18b7b1522127c1b293930025008e1ab8411003e1f7422f823903b65c5c6d493491f2233f46d88acd1482004415181cd0c22134411691fb0f15004e3e184bf0e8601c43d3877a8017006c2378389004600a401e8033005a189414a8bb302ce06f4212886712722b845728f5312aa20e41d6891700861ed417283b5066e083c46285d30aee019c351849f0026))) (q (q (ReplayFast.packedGroup 6 0x2c0428770812718540038d93284e043402e84450b0a0e12048c45f16f61f0c24f8a6d241e173a046c54307e5022e003801f09a50226003971912ae1b8c6c98b0500ba3d142f880e300160bf417d893f088e3b2479c91a6810b1f441e280452daa02ca041c3b904721304740946c80ff4ad419f826b051a0fa425e407d851a0fa407e801080570d5400389df003e104421e802b174a379406f8123061e1a7499e831d08aa17141d540239086008a03dc4110ade3d3203ac7451122162440a8139263101c6421814c80d7162442682a080cb18cc00380210b2e007c04b85c30b8e120c061806526e24f2c058808d109a14e41b6892e80cb0d6437692b480771d0c4ef841106ae0a4c47f8b1506b2084c34e80bf00764b5201ec9210cb21fc41f240378e86001c4ef8021003e10441ab840b052623fc4278d8f0cee548c01b816d00770bcc94e4039803a214c00340358822001c1ab81690042007c3a58ccf0896024433b823c805310441ab81691dda160a013c021199e0a4c2258bad0cee09a2011c0072ec636341758d6e803b0d54003801f082210f401580d480371c8c39486430e41003e7df8771113635ba005c957004210441ab892d1dee0bc498292d52692110400a803a800f003c0138023000e20cc00583bd003e05d431286bd123a006c20782210776040474085ad047e107453c83a10722059c00e821505ca015449d821103da2b7c15c88150f723b8c745401b800e1e8c0138625123a003c0f6801b00ea0e4200dc027003e08642cb8625123a002c0ba867d0d7a001c3f4809700362ecc4598db715be2b7457181171cf227f479685c70b8641848ea865302761224051854d0a02032c4ce8a468037009c00f82190b2e002c0ba867d0c4a1af40078355077a025c208812f14a629ec2e3813b01863b74107400f800e1e8c1d880270046001c419800b077a007c04b800f124a05d4312821903da034c35e867d1166165c4c58add13fa1cbc18391550ca5003e1d88027000e002c00f809702ea189410c83c701a62ecc35e867d123a165c70d841106ae2b7c56e8ae31cf227f47968655027605441078da924ee3e446d8844f035e073400d85c7001e030c1d6837a803718541108611267212dc691400f95be280c73c8add0b2e045c2e3803901420412006c1e108121162003c0230016007c0148843033e0a7c0078035081e08841c881670e72001c006803c800f002c00f800f004600a442180350442103c003800d87420152003c00b003e003c31280230052210c01a800702ce103c14f891b001a117c249808a801f008c005801f033e08640ba802910860ef404b802700ca08642cb81750cfa189435e829f1236025c1aa806b0722059c00387391cf6006c783800f15ba2ecc0a88aa308223c543fa406b8432165c0ba867d0d7a0a7c48d82cf1086025c8b487bf0e863cdc09284831766170c2128a531a9a28344f988b311c60f0456c88e910f221dc02540658b2e19f431286bd053e246c16783b1078e034c0d988d715be2b7457184831cf227f45518db91e5a3cdc2e391d50782194c1f78167000e028c53784fb09fa1ce43fa8959055a2cea017c6870cb900360148023053e034c312806515be3b8c0068ae31e5a007c10c800b02ea210c1de8357081601ac33d820f02463bf417a86b7005d0196069829f0c4a246c00581750052008c1de80651bce3784003827b0d6e01c201cc5971aae00e2035c84308161a6c34c806b04760f0c58a40718b5e210c3df8f3704fa05645478070805f210c04c87d7005e1aca038d169041a1d0c421867103761a6c34c80bd0c5604f2014c0230016007c312819f053e11ac0f680270052103c11080710766050c1c84071801605d431286bd00460ef401e83a105ca050c0b387b90b5a3a0420e823f1c5606ca01ec00b02ea007c10c867d0b2e189435e891b059e008c45583bd012e0f1c06981b313162b745718bb313fa2a8c13f8db91e5a10441e091d50ca6054427e84fb269225641558b9310f21fd2014c00b02ea007c10c80270c4a0a7c48d81ed08d6008c0cf88ab077a025c038803d005201d61c4800b02ea189435e8023077a007c1aa8075041e05cc14e8e81033a09949e8407582ea086433e8597012e078c0e5813b046207bc0618a7d090613d44fe80b10f9212fc8ea8e9902a24ce44b3403d8cfa165c35e829f12360b3c0b380071cf63c1c0078adf15ba2b8c08b80ab1cf22a8c79690610b8618bca4083ef0e2212243008203055a0122014c00b02ea007c10c867d0b2e189435e891b03da008c45583bd012e00a456f8add15c6045c73c89c313fa3cb483085c70ca604ec01e40718cfa165c31286bd12360b3c1d883c701a606cc4c58adf15ba2b8c73c80f913fa3cb42e389af23aa0fbc0a44027804e008a030d3cb019e0df2014c91b1bc2034c7e881b31766107401440338e66209c019403d8e22029427d857f01962674528403993fa171c0a491d48067088c3b2402986ba10440754027a74a514c0c4402380461e8c0138167072200cc00f8219052a002c0ba82cf00461fa431283bd012e07b40d080390052247433e8597126e059456f8add15c2003c0558ea11cf23b8c17089fd1ea63e5456885cb0ca6437c02781ff0212061c2348b2e805300a40114039801605d401186250d7a00a2013c023004e) (ReplayFast.packedGroup 6 0x20fc030928d0e2a1bcc02d81d5180e016451f8a71139d0186492867d0b2e29fc53e8a7b1cf2370c4fe85b10b8e065c7c08e1e80b7001c0108bb3124a007c10c867d0b2e0b3c04b87150de6075405b805914e22ae432988bf09ea04ca02cce791b86081a01dc7310cfa1c2c492859704623bf42458a7f14fa2a0453d8dc30e123d4c0f98b1d0c3a20ac074403987720d540038021003e14fc3f193a506661ab46e2858d119a22346b780ec806f0a7c00081ed004219f43988597059e0a5404e885f204a26945bf84af14f62ad41f7928d0c0a071a01ac027003a2ecc003801f003605d4264845100720a7c23584a5024e0b9416a81ed0042086433e83550b2e0b3c04b829508ee34848128033041e0eec0b98f790cee2cf406185c714b2355c1748a7d01cd00ce33e85970462122433e859703960c2477e80c516d646dc53f401b804e0d54003801f2e32255c4ef86c5001e3d1400d8ef700b20bec9b6837907765a6c9658755016a3de200dc007004e003cb8c89df003e0864362895702ce00847df885d005e06fc0d0846b1e8a09ec2cb918d0a8a162c26d801b094e09e2017c00713be1b14b8c8f45001e3efc4ab802f0282228c2c2801b1dee0164b71402f8dce13646b7825a804f09ec0038021003e08642cb82cf012e0d4c069809508a205d4264867d158e083c01380331766124c492841f006a05ac41c829500ea059c2cf845f03d200fc1728b831402281c83d873d1aae27f47968407005e2e3c8ea4035800e008413d8353012a009c0198bb3124a05d400f82190cfa165c069845109922b1c1078097053e00d40b3800504d900d614f8007004209ec1a98095004e00cc5d9892509261d5c0ba801f043219f42cb80d308a21324563820f012e044414a806b075e0b9401a873f0e821bbc5008a7d1d221dd437982be806b336403789c523a635ac23180f11e5a14b41208644806705d40038021003e086433e859701a609ec22884c9158e083c1a9841106ae022c6cd8295075e0b9419b803310721d140b481b500ea3bb410e8167102601e4124824b09ea36a4141841d13b627644fe8ca912e2194a019c175000e008400f82190cfa165c069827b08a21324563820f08220d5c6cd82e501160a54000829f006645d40b3403382ea001c010801f043219f42cb80d304f611442648ac7041e0d5c01b87f9007619dc06c80b500b61ab2013c27b06a602540ba80070042007c10c867d0b2e034c22884c9158e0b3c04b81ed00c20ebc172803302d60a5423b802702ce1cc4124870b00c600d4249406382ce092433e8597059e043c031882b01ce29fc73c89dd0b861d7c991406382ce043c13d867d0e16092439883370b2e2b1c6bf88690436018c80680f304c2261410f897313fd018e13d867d02ce1c2c3988597059e0f345c18a0f137619ac8e98a7f0852276c54480f109164a345b34035869a0d2c0318b3f105625cc03680410e25009e03082e5000e00cc0b58295066e0ebc0f68021003e086413d8353012a05d433e84c908a2034c2cb82cf012e22440138bb30926249420f8e11144a29c453f805f001a39846a1865325ce101c5a581610a422cdc1228b8b1ad5009e00381750042007c10c867d0b2e034c13d845109922b1c107841106ae139401a81690cee2c5401384b9019d00ce03082e5075e07b40038021003e086413d8353012a05d433e80d30b2e0b3c04b829f08d624840198bb3092635ac03789c51372474c120824501e227bc174848b002500ce0038021053e2484235800100c20b941d7827b06a602540f68175003e086433e859701a611442648ac7041e0b3c04b808b052a11dc1d1848900c6283c4dd89c50cd629f455b8a8913de03cc9468605006631543294063866e0d341a58959167e25d40208063043a088c58a806d01862e32031c6fd0ec901860f6827b06a602540ba80070042007c10c867d0b2e034c22884c9158e083c167809700c2059c398809b02d60a540d0809f1766124c492841f00c6336204fc3c5000e008400f841106ae021c0b496b129de0de440e8eed06661ab411580db019d026e0f681670e6202540ba80070042007c10c867d0b2e034c2288ac7041e0b3c04b8001053e24840438bb30926128c20f84cf14f62e0c2298714810f059c1e281ed000e008400f821902ea19f42cb809708220d5c04594ef06f20684061821d0b8e356468d406184f60d4c04a8175000e008400f82190cfa165c069845109922b1c1078045078a1f44983809b11221d2c22585d70f5a395c04384b900c254f401a8b95277a205429d8516813709ec1a9809502ea001c010801f043219f42cb80d308a21324563820f008a0f143e89307012e0a7c235892101362ecc2498cd9141e474c2538a7d09064064973409b878a10441ab829329de0de4067869d0a064a7496a409581a6001c010801f0432165c16780972e32255c4ef86c51e8a20740f6829f08d6002c4908bb30926107c50789bb138a26e45008a5313de046404a83af05ca11dc828806f0482091417491bf013303c40094095803e086400386c5053e5c6414a89df03da11ac04b80211242165c7a2800b092626ec54480d31766283c50094d5041e270c5528a9714c2255c40e82cf04e602140b381a11a5a263c42f8fb524f652043b280ef05620892042c643000e277c36297191e8a)) (q (ReplayFast.packedGroup 6 0x27f43b187651cea064c2df8489043e2dac3088b8f01590046069800d1766107c2498009003e02bc0038021053e2484235800103da185410c8597059e025cb8c808904f60d4c4dd89c51372283c54489ef140202141d782e508ee1ac43ba81f705d246fc73a824501310036004801f000e346400a82208013001c004800d1e02007c00380090022003404182e506aa054c0b386f5052a008410c89df02ea19f42288597059e025c000829f0056248439c885f07322ecc55c8ab7006a39e455186bb0d7e171c3fa87f3023e0adc15a84fd018e0122006c0070042007c10c801113be05d433e8597012e034c00c8bb30926107c0068167003605ac48b82950f6a008c1d782e519c2092419b8a01140a355c6cb85c30506120c30440238036004400c87dd122d006e00681670792001c01080191766249424980d3003e086400889df02ea19f422887570b2e025c000829f0e7200140fd89bb23a626e41728a7d14a6120c55383ef0b8e006c14a885f023e409c3fa8053018e13f415b86448037210c0f8400d8022001c006883900e90036003801100e20a5400c849301a6008400f821913be05d433e84510012165c0328a5314ba355c00d8aa1195228344f9895514fa0ebc17283ef1766107c006829f00022494167805f080e008c4728741007a1dd41ec808f014d008e1678d8301ed006e00f8219000e00444ef845102ea00846ab8a7d07de29744aa80d300322ecc20f867d059e162403581131b1e083c0a78295030a078c22c95410a79006631980118012001c00f8219012e07b400d801106aa1bd40a98443003a06845d98f01004205d40b385970e620a5422882cf053e217c812801903c210240118057041d006633e8597003229f453d8aa316fe1afc07b40198cfa0fbc3798018804719f42cb815b0392032473c898c803303dc5d1970e8023001c010801f0432006c0ba867d08a207b400485eb0b2e0b3c04b80d300320f240b3873100221fa40b582950342008c5d98493124a107c4dc91d31386283c4dd817b19c6334c24584891422289453f8a6114a608a41f786f30b8e259403b8b3b0096030c01b8a3d13d61bc426b84b1057607546f58e531a35008e003801100520022008c1ed0032059c39883c901a6001c010801f0432006c0ba867d08a200242cb809700020a7c49080111766124c0bd84a303f626e447b91d31512294c53d8ab5152e2a9c4f884890b8e0fbc31780c300464e9401b8631008a0f146cf8af0806f034c167820f029e031453a8d6a80472ecc20f829f124207b40b38731052a0684206885f049a013c1044011800e006c00c816703da000414f80d308a200240cc829510be35fc172808706ae104401188ff006600447888f910bea0132008d33d002100ceb6d8cb480232f0c00887550976042c309402388224ce41158b151d9206a478d401981a6001c010801f0432006c0ba867d08a207b40048597059e008c0b5802911221d2c14a8bb3124a107c01983af05ca11dc19b84bf0242332c11f813909ea4d3c40a8067103a0064a2386b71e22194c1808a7114e629dc4ee8f5312aa48841c540199f1650e400c851680671d2c44884bf1cad008e004800700463ca46c68f7303a21a5a011c46b053e000406980070042007c10c801b02ea19f422881ed0012165c1678097052a00545d98493083e008c17284771a42409401284070de2009c0738a8114f62a1c7a98b7f12aa218c18140278d760bda012c3371766107c14f892100be2cd451182b70562009489c402381a62ecc20f84930042248433e8597059e00c410781e3004608c41848efd03de122c53e84fb13f627f45518ad900e6012a011c031029e169425f80210b2e1adc35f84f301c2008c2c78e571a66217411f838d1402355c55181c901ed008e9e9894b04ba111a00ac4bf000e007c20883570046009c31880151e2210fc7c8889d1e7e4b5499c8139280d00563188357082212fc010933d041618443a780ff27a61ecc09c901d26922c540cd8014804f0d5c17a80f480470d5c25f80310fa2169464888ff0e9a008c30982e71e21008e5c895ad0c8e548a00dc009000e364c582805d0036509c08684450ace18a41c2401b800e1b14b8c8f4500160024582805d1b261b8c49f92d71afa469a004c027003600cc01187a302ce007c10c84c9000e00840ba867d00860b9422883550b2e0b3c0158001053e2ecc01a82950a7e5d8c4219453001201fa01ac73910be03341cc40238066009c0118007004e007c10c801b004205d433e803308a2165c3a180970432132402181750f861ad467a80670ba6083c15e80470462120c6404033800e008400f8219003605d433e84c908a2009c13d8597059e025c0f6801d1766249401a834302ce1c2c398803905ca1ee401987e902d60a5401d820f077601841f792e7251a1bcc2bd8037105622b40738709048e480a01bc731006e3a846e1819716c500de5388ab90ca63e342808a17026900ce0f6803502ce00e417287b90e62009c00e8bb3003613240ba845106aa001c13d8021003e08642cb809700020a7c01b90252ec600cc9d29453067e083c1dd892700f900e600f821903da09ec0038021003605d433e84c9006a059c398809706861c2c013801d176624942288597059e0ee401c8295013a00dc3f486ab0076083c2ed80690a3e) (ReplayFast.packedGroup 5 0x13c40038021003e025c10c859700121854001875713be103c1108451022a117c04882e502ce015406981e9049200040b588390e8a0a5403d824b066e2ecc01f8ae7124a281420381e71b2e1cf468b82830082089c4e489748003001c004801f0006277c20782210c2a0864048816708be0b9402a80d304920f2422880210b2e025c000829f124200145d9808b052a2a5428240038012007c00380030016103c11081010b5a0c8c6b78f111079002e0f6800900060d5400581670e62001c010801d1766249400f82190b2e0b3c04b971912ae1b147df8093052a068440e829f10ba09ec1a1802f05ca06fc19b800f001a284c5398013137200441a8801480271cc493d8a8d151217b45bf4011869e0d44492848b0026108400840158e622494028802d15ad00461a8834f09122cfc245892500262cdc5c782b508120f8a006cce31ea6334c81088c11cb6120c2bb800c801f002400183550016001cb8c809312ae20740f68167003e08647df885d005e06fc1a181a1012e19ec2de918d151a162c2a2800d894e136a005c007003e054c0078220800707b400480070042007c10c8597059e025c069800b0fd205ac3628295044211440ba85eb0cfa00341e4816703421cc40088bb30926249420f81e7137627144dc89c3151229ec51089ef19a628441148015105220ac00b8fb51bd6006400184ab08d2055c35f865280332494131401790d222bc45681c30e2e116c3788026802b1cc42cb8925138628444dc8cd313762ad454491bf0eca36f4245804b05760b6c0fc936a8023002400f800700161b140148220801b002400f800700161b14110840f02d6185401488910e9612fc018812119961df409c85351c8e4d3c27581370101002e06980090c2a001c010801f0432165c04b8001053e11ac490800d0792002c5d98493031a128c4e289b9156a27bc5538011081e11440ba8045078a19f400a93a51b3e0234356401582ce24840f682cf052a068442f8d0b117a1c1456c4011800e008400f82190b2e00341e4846b053e248404b80d30016124c4dc8aa7138a27bc0b381fb152e128c5448bb3000207b40048615059e5c640448295034209ec42f927b06ce342c2de85ed15b1002e0b3829f000207b40048615003e001c010841106ae002c207822108a2022c019829510be35fc1728045078a53bc1bc918501b208ac10980172b59002eb8c8f45001500360698009003e08640038097015e00342498011044211440ba84bf00620ebc00a88871ee6106c09f401585ca2ecc20f846b053e00040f682cf00420a5423b8025066e34842048407002a288c55b838a802b185401085971b8e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  intro h32 h60 h62 h90 h100 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2729,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z808 1),Z3574,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R Z1479 u125 125),Z4081,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2200⟩,⟨⟨(R u71 Z309 71),Z2834,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z972,Z3761,Z972,Z972⟩,Z1687,Z2333⟩,⟨⟨Z510,(R u57 Z2954 57),Z510,Z510⟩,⟨Z1110,Z3912,Z1110,Z1110⟩,(R Z1875 u5 5),Z2435⟩,⟨⟨(R Z631 u69 69),Z3378,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R u90 Z1321 90) u122 122),Z3988,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R u100 Z2038 100),Z2586⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2756,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z852,Z3614,Z852,Z852⟩,⟨(R u32 Z1536 32),(R Z4120 u60 60),(R u32 Z1536 32),(R u32 Z1536 32)⟩,Z2250⟩,⟨⟨(R u1 Z370 1),Z2854,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z999,Z3801,Z999,Z999⟩,(R u100 Z1733 100),Z2368⟩,⟨⟨Z538,(R u57 Z3122 57),Z538,Z538⟩,⟨(R u71 Z1152 71),Z3932,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1909 6),Z2468⟩,⟨⟨(R u70 Z670 70),Z3432,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1365,Z4008,Z1365,Z1365⟩,(R u57 Z2080 57),Z2627⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2788,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z900,Z3663,Z900,Z900⟩,⟨Z1576,Z4136,Z1576,Z1576⟩,(R u100 Z2266 100)⟩,⟨⟨Z417,Z2882,Z417,Z417⟩,⟨Z1035,Z3832,Z1035,Z1035⟩,Z1783,Z2387⟩,⟨⟨Z569,Z3237,Z569,Z569⟩,⟨(R Z1213 u96 96),Z3950,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u70 Z1947 70),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z717 71),Z3472,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1410,Z4027,Z1410,Z1410⟩,Z2135,Z2675⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2808,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z935,Z3718,Z935,Z935⟩,⟨Z1640,Z4152,Z1640,Z1640⟩,Z2306⟩,⟨⟨Z474,(R u57 Z2918 57),Z474,Z474⟩,⟨(R u6 Z1069 6),Z3884,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1839 100),Z2413⟩,⟨⟨Z599,Z3325,Z599,Z599⟩,⟨(R u121 Z1258 121),Z3970,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u71 Z1988 71),Z2561⟩,⟨⟨(R u32 Z755 32),Z3514,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨Z1451,(R Z4046 u62 62),Z1451,Z1451⟩,(R Z2164 u122 122),Z2691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2736,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z821 65),Z3579,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u32 Z1484 32),Z4085,(R u32 Z1484 32),(R u32 Z1484 32)⟩,Z2214⟩,⟨⟨(R u71 Z313 71),Z2838,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z976,Z3775,Z976,Z976⟩,Z1701,Z2342⟩,⟨⟨Z519,(R u57 Z3013 57),Z519,Z519⟩,⟨(R u7 Z1120 7),Z3920,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1883,Z2444⟩,⟨⟨(R u6 Z641 6),Z3385,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1339,Z3996,Z1339,Z1339⟩,Z2045,(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2765,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z872,Z3618,Z872,Z872⟩,⟨(R u32 Z1540 32),Z4124,(R u32 Z1540 32),(R u32 Z1540 32)⟩,(R u100 Z2254 100)⟩,⟨⟨(R u1 Z382 1),Z2858,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1003,Z3808,Z1003,Z1003⟩,Z1757,Z2374⟩,⟨⟨Z550,(R (R (R Z3205 u122 122) u125 125) u128 128),Z550,Z550⟩,⟨Z1158,(R Z3936 u62 62),Z1158,Z1158⟩,(R u6 Z1920 6),(R Z2485 u128 128)⟩,⟨⟨(R u70 Z677 70),Z3437,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1373 u123 123),(R Z4012 u62 62),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u121 Z2096 121),Z2639⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2793,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z907,Z3672,Z907,Z907⟩,⟨(R Z1582 u96 96),Z4140,(R Z1582 u96 96),(R Z1582 u96 96)⟩,Z2272⟩,⟨⟨Z434,Z2886,Z434,Z434⟩,⟨Z1043,Z3839,Z1043,Z1043⟩,Z1798,Z2392⟩,⟨⟨Z576,(R (R (R Z3260 u123 123) u125 125) u128 128),Z576,Z576⟩,⟨(R u57 Z1229 57),Z3958,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1952,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z726 71),Z3489,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u90 Z1417 90),Z4031,(R u90 Z1417 90),(R u90 Z1417 90)⟩,Z2141,(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2812,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z945,Z3724,Z945,Z945⟩,⟨(R u1 Z1653 1),(R Z4156 u62 62),(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2313⟩,⟨⟨Z481,(R u57 Z2922 57),Z481,Z481⟩,⟨Z1079,Z3897,Z1079,Z1079⟩,(R u100 Z1846 100),Z2418⟩,⟨⟨Z609,Z3333,Z609,Z609⟩,⟨(R u90 Z1297 90),(R Z3974 u60 60),(R u90 Z1297 90),(R u90 Z1297 90)⟩,(R u71 Z1997 71),Z2565⟩,⟨⟨Z772,Z3521,Z772,Z772⟩,⟨Z1456,Z4067,Z1456,Z1456⟩,(R Z2169 u122 122),Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2745,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z830 65),Z3593,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u90 Z1514 90),Z4089,(R u90 Z1514 90),(R u90 Z1514 90)⟩,(R Z2221 u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2843,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z980,Z3782,Z980,Z980⟩,(R u100 Z1720 100),Z2359⟩,⟨⟨Z525,(R (R (R Z3099 u122 122) u123 123) u128 128),Z525,Z525⟩,⟨(R u7 Z1130 7),Z3924,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1890,Z2456⟩,⟨⟨(R u6 Z648 6),Z3401,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1345,Z4000,Z1345,Z1345⟩,Z2061,Z2615⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2780,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z878,Z3633,Z878,Z878⟩,⟨Z1547,Z4128,Z1547,Z1547⟩,(R u100 Z2258 100)⟩,⟨⟨(R u65 Z399 65),Z2866,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1013,Z3817,Z1013,Z1013⟩,(R Z1768 u36 36),Z2379⟩,⟨⟨Z556,(R (R Z3210 u122 122) u128 128),Z556,Z556⟩,⟨(R u32 Z1174 32),Z3940,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1925 6),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z691 7),Z3446,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u32 Z1381 32),Z4017,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u121 Z2104 121),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2800,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z919,Z3696,Z919,Z919⟩,⟨(R u32 Z1597 32),(R Z4144 u60 60),(R u32 Z1597 32),(R u32 Z1597 32)⟩,Z2294⟩,⟨⟨Z451,Z2908,Z451,Z451⟩,⟨(R Z1053 u69 69),Z3861,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1829 100),Z2396⟩,⟨⟨Z580,(R u32 Z3274 32),Z580,Z580⟩,⟨(R u57 Z1235 57),Z3962,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1967 7),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z732 71),Z3498,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1429,Z4038,Z1429,Z1429⟩,Z2145,(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2817,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z950,Z3737,Z950,Z950⟩,⟨(R u65 Z1673 65),(R Z4160 u62 62),(R u65 Z1673 65),(R u65 Z1673 65)⟩,(R Z2323 u125 125)⟩,⟨⟨Z490,(R u57 Z2926 57),Z490,Z490⟩,⟨(R u70 Z1093 70),Z3902,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1850 100),Z2422⟩,⟨⟨Z616,Z3341,Z616,Z616⟩,⟨(R u90 Z1306 90),Z3978,(R u90 Z1306 90),(R u90 Z1306 90)⟩,(R u71 Z2003 71),Z2570⟩,⟨⟨(R Z790 u96 96),Z3540,(R Z790 u96 96),(R Z790 u96 96)⟩,⟨Z1462,Z4071,Z1462,Z1462⟩,Z2188,Z2719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2751 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z837 65),Z3599,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R u90 Z1526 90),Z4116,(R u90 Z1526 90),(R u90 Z1526 90)⟩,Z2227⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2847,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z991,Z3787,Z991,Z991⟩,Z1725,Z2363⟩,⟨⟨Z530,(R (R Z3104 u122 122) u128 128),Z530,Z530⟩,⟨(R u71 Z1144 71),Z3928,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1901 u69 69),Z2460⟩,⟨⟨(R u70 Z661 70),Z3415,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1349,Z4004,Z1349,Z1349⟩,(R u57 Z2072 57),Z2620⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2784,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u90 Z886 90),Z3644,(R u90 Z886 90),(R u90 Z886 90)⟩,⟨Z1571,Z4132,Z1571,Z1571⟩,Z2262⟩,⟨⟨(R u65 Z408 65),Z2875,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1025 u5 5),Z3828,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1775 100),Z2383⟩,⟨⟨Z562,Z3233,Z562,Z562⟩,⟨Z1186,Z3944,Z1186,Z1186⟩,(R u70 Z1940 70),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z700 7),Z3465,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u90 Z1403 90),Z4023,(R u90 Z1403 90),(R u90 Z1403 90)⟩,Z2112,Z2651⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2804,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z928,Z3712,Z928,Z928⟩,⟨(R u32 Z1610 32),Z4148,(R u32 Z1610 32),(R u32 Z1610 32)⟩,Z2301⟩,⟨⟨(R u90 Z459 90),(R u57 Z2914 57),(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u6 Z1060 6),Z3880,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1834 100),Z2409⟩,⟨⟨Z587,Z3319,Z587,Z587⟩,⟨(R u121 (R u90 Z1251 90) 121),Z3966,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,(R u7 Z1974 7),Z2548⟩,⟨⟨Z746,Z3508,Z746,Z746⟩,⟨Z1436,Z4042,Z1436,Z1436⟩,Z2154,(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2821,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z954,Z3756,Z954,Z954⟩,⟨(R u65 Z1681 65),Z4164,(R u65 Z1681 65),(R u65 Z1681 65)⟩,(R Z2328 u125 125)⟩,⟨⟨Z503,(R u121 Z2942 121),Z503,Z503⟩,⟨(R u70 Z1100 70),Z3906,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1860,Z2430⟩,⟨⟨Z625,Z3372,Z625,Z625⟩,⟨(R (R u90 Z1317 90) u122 122),Z3982,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,Z2019,Z2577⟩,⟨⟨(R u1 Z798 1),Z3550,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1471,(R Z4075 u62 62),Z1471,Z1471⟩,Z2194,Z2724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2730,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z809 1),Z3575,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R Z1480 u125 125),Z4082,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2201⟩,⟨⟨(R u71 Z310 71),Z2835,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z973,Z3762,Z973,Z973⟩,Z1693,Z2334⟩,⟨⟨Z512,(R u57 Z3010 57),Z512,Z512⟩,⟨(R u7 Z1113 7),Z3917,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1879,Z2437⟩,⟨⟨(R Z632 u69 69),Z3380,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1322,Z3993,Z1322,Z1322⟩,Z2040,(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2757,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z858,Z3615,Z858,Z858⟩,⟨(R u32 Z1537 32),(R Z4121 u62 62),(R u32 Z1537 32),(R u32 Z1537 32)⟩,(R u100 Z2251 100)⟩,⟨⟨(R u1 Z373 1),Z2855,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1000,Z3803,Z1000,Z1000⟩,Z1736,Z2369⟩,⟨⟨Z545,(R u57 Z3123 57),Z545,Z545⟩,⟨(R u71 Z1153 71),(R Z3933 u60 60),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1912 6),(R Z2482 u128 128)⟩,⟨⟨(R u70 Z673 70),Z3433,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1370 u123 123),(R Z4009 u60 60),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u57 Z2081 57),Z2632⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2790,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z902,Z3665,Z902,Z902⟩,⟨Z1578,(R Z4137 u60 60),Z1578,Z1578⟩,(R u100 Z2267 100)⟩,⟨⟨Z421,Z2883,Z421,Z421⟩,⟨Z1037,Z3833,Z1037,Z1037⟩,Z1784,Z2388⟩,⟨⟨Z570,Z3257,Z570,Z570⟩,⟨(R Z1214 u96 96),Z3951,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u70 Z1949 70),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z720 71),Z3483,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1411,Z4028,Z1411,Z1411⟩,Z2138,(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2809,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z937,Z3719,Z937,Z937⟩,⟨(R u1 Z1644 1),Z4153,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2307⟩,⟨⟨Z477,(R u57 Z2919 57),Z477,Z477⟩,⟨(R u6 Z1073 6),Z3885,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1840 100),Z2414⟩,⟨⟨(R Z601 u5 5),Z3327,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1260 121),Z3971,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1991 71),Z2562⟩,⟨⟨(R u32 Z758 32),Z3515,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨Z1452,Z4047,Z1452,Z1452⟩,(R Z2166 u122 122),(R u100 Z2692 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z824 65),Z3582,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1506 u26 26) u62 62),Z4086,(R (R Z1506 u26 26) u62 62),(R (R Z1506 u26 26) u62 62)⟩,(R Z2217 u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2839,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z977,Z3776,Z977,Z977⟩,Z1710,Z2356⟩,⟨⟨Z521,(R u57 Z3014 57),Z521,Z521⟩,⟨(R u7 Z1122 7),Z3921,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1884,Z2446⟩,⟨⟨(R u6 Z642 6),Z3386,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1341,Z3997,Z1341,Z1341⟩,(R u100 Z2048 100),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2766,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u90 Z873 90),Z3619,(R u90 Z873 90),(R u90 Z873 90)⟩,⟨(R u32 Z1541 32),Z4125,(R u32 Z1541 32),(R u32 Z1541 32)⟩,Z2255⟩,⟨⟨(R u1 Z385 1),Z2859,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1004,Z3809,Z1004,Z1004⟩,Z1758,Z2376⟩,⟨⟨Z551,(R (R (R Z3206 u122 122) u125 125) u128 128),Z551,Z551⟩,⟨Z1163,Z3937,Z1163,Z1163⟩,(R u6 Z1921 6),(R Z2486 u128 128)⟩,⟨⟨(R u70 Z679 70),Z3439,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1374 u123 123),Z4013,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u121 Z2098 121),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2794,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z911,Z3689,Z911,Z911⟩,⟨(R Z1583 u96 96),Z4141,(R Z1583 u96 96),(R Z1583 u96 96)⟩,Z2276⟩,⟨⟨(R Z442 u26 26),Z2891,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨Z1045,Z3840,Z1045,Z1045⟩,(R u100 Z1826 100),Z2393⟩,⟨⟨Z577,(R (R Z3263 u123 123) u125 125),Z577,Z577⟩,⟨(R u57 Z1231 57),Z3959,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1958,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z727 71),Z3491,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1421,Z4033,Z1421,Z1421⟩,Z2142,Z2680⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2813,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z947,Z3727,Z947,Z947⟩,⟨(R u1 Z1656 1),Z4157,(R u1 Z1656 1),(R u1 Z1656 1)⟩,Z2315⟩,⟨⟨Z484,(R u57 Z2923 57),Z484,Z484⟩,⟨(R u70 Z1086 70),Z3898,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1847 100),Z2419⟩,⟨⟨Z610,Z3335,Z610,Z610⟩,⟨(R u90 Z1298 90),(R Z3975 u62 62),(R u90 Z1298 90),(R u90 Z1298 90)⟩,(R u71 Z1999 71),Z2566⟩,⟨⟨Z778,Z3524,Z778,Z778⟩,⟨Z1457,Z4068,Z1457,Z1457⟩,Z2170,Z2703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2747 u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z832 65),Z3594,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1516,Z4113,Z1516,Z1516⟩,(R Z2222 u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2844,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z985,Z3783,Z985,Z985⟩,(R u100 Z1721 100),Z2360⟩,⟨⟨Z526,(R (R (R Z3100 u122 122) u123 123) u128 128),Z526,Z526⟩,⟨Z1132,Z3925,Z1132,Z1132⟩,Z1892,Z2457⟩,⟨⟨(R u6 Z650 6),Z3403,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1346,Z4001,Z1346,Z1346⟩,Z2064,Z2616⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2781,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u90 Z880 90),Z3635,(R u90 Z880 90),(R u90 Z880 90)⟩,⟨Z1550,(R Z4129 u60 60),Z1550,Z1550⟩,Z2259⟩,⟨⟨(R u65 Z402 65),Z2869,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1017,Z3823,Z1017,Z1017⟩,(R Z1769 u36 36),Z2380⟩,⟨⟨Z557,Z3211,Z557,Z557⟩,⟨Z1176,Z3941,Z1176,Z1176⟩,Z1926,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z694 7),Z3454,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1383,Z4018,Z1383,Z1383⟩,(R u121 Z2106 121),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2801,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z921,Z3707,Z921,Z921⟩,⟨(R u32 Z1599 32),(R Z4145 u62 62),(R u32 Z1599 32),(R u32 Z1599 32)⟩,Z2297⟩,⟨⟨(R u90 Z453 90),(R Z2909 u128 128),(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R Z1054 u69 69),Z3866,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1830 100),Z2398⟩,⟨⟨Z583,(R u32 Z3284 32),Z583,Z583⟩,⟨(R Z1237 u26 26),Z3963,(R Z1237 u26 26),(R Z1237 u26 26)⟩,(R u7 Z1968 7),(R u121 Z2532 121)⟩,⟨⟨Z735,Z3500,Z735,Z735⟩,⟨Z1430,Z4039,Z1430,Z1430⟩,Z2147,Z2684⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2818,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z951,Z3738,Z951,Z951⟩,⟨(R u65 Z1675 65),Z4161,(R u65 Z1675 65),(R u65 Z1675 65)⟩,(R Z2325 u125 125)⟩,⟨⟨Z493,(R u57 Z2927 57),Z493,Z493⟩,⟨(R u70 Z1095 70),Z3903,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1851 100),Z2424⟩,⟨⟨Z618,Z3351,Z618,Z618⟩,⟨(R u90 Z1307 90),Z3979,(R u90 Z1307 90),(R u90 Z1307 90)⟩,(R u71 Z2004 71),Z2571⟩,⟨⟨(R Z791 u96 96),Z3543,(R Z791 u96 96),(R Z791 u96 96)⟩,⟨Z1465,Z4072,Z1465,Z1465⟩,Z2191,Z2721⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2752 u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z840,Z3602,Z840,Z840⟩,⟨(R Z1531 u96 96),Z4117,(R Z1531 u96 96),(R Z1531 u96 96)⟩,Z2230⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2849,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z992,Z3789,Z992,Z992⟩,Z1727,Z2365⟩,⟨⟨Z532,(R u57 Z3116 57),Z532,Z532⟩,⟨(R u71 Z1146 71),Z3929,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1902 u69 69),Z2461⟩,⟨⟨(R u70 Z664 70),Z3417,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1353,Z4005,Z1353,Z1353⟩,(R u57 Z2074 57),Z2623⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2785,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u90 Z889 90),Z3645,(R u90 Z889 90),(R u90 Z889 90)⟩,⟨Z1572,Z4133,Z1572,Z1572⟩,(R u100 Z2263 100)⟩,⟨⟨(R u65 Z409 65),Z2878,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1027 u5 5),Z3829,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1777 100),Z2384⟩,⟨⟨Z563,Z3234,Z563,Z563⟩,⟨Z1193,Z3945,Z1193,Z1193⟩,(R u70 Z1941 70),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z704 7),Z3467,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u90 Z1404 90),Z4024,(R u90 Z1404 90),(R u90 Z1404 90)⟩,Z2117,Z2654⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2805,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z929,Z3713,Z929,Z929⟩,⟨(R u32 Z1611 32),Z4149,(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2302⟩,⟨⟨(R u90 Z463 90),(R u57 Z2915 57),(R u90 Z463 90),(R u90 Z463 90)⟩,⟨(R u6 Z1063 6),Z3881,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1835 100),Z2410⟩,⟨⟨Z590,Z3320,Z590,Z590⟩,⟨(R u121 (R u90 Z1252 90) 121),Z3967,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,(R u7 Z1976 7),Z2553⟩,⟨⟨(R u32 Z749 32),Z3509,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨Z1439,Z4043,Z1439,Z1439⟩,Z2156,Z2688⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2823,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z957,Z3758,Z957,Z957⟩,⟨(R u65 Z1682 65),(R (R Z4165 u60 60) u62 62),(R u65 Z1682 65),(R u65 Z1682 65)⟩,Z2329⟩,⟨⟨Z504,(R u121 Z2943 121),Z504,Z504⟩,⟨(R u70 Z1102 70),Z3909,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1866,Z2432⟩,⟨⟨(R Z627 u69 69),Z3373,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R u90 Z1318 90) u122 122),Z3985,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,Z2025,Z2579⟩,⟨⟨(R u1 Z800 1),Z3557,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R Z1476 u125 125),Z4076,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2195,Z2725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2732,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z811 1),Z3577,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1481,Z4083,Z1481,Z1481⟩,Z2207⟩,⟨⟨(R u71 Z311 71),Z2836,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z974,Z3763,Z974,Z974⟩,Z1698,Z2336⟩,⟨⟨Z513,(R u57 Z3011 57),Z513,Z513⟩,⟨(R u7 Z1116 7),Z3918,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1880,Z2440⟩,⟨⟨Z633,Z3382,Z633,Z633⟩,⟨Z1325,Z3994,Z1325,Z1325⟩,(R u100 Z2042 100),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2759,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z866 u26 26),Z3616,(R Z866 u26 26),(R Z866 u26 26)⟩,⟨(R u32 Z1538 32),Z4122,(R u32 Z1538 32),(R u32 Z1538 32)⟩,Z2252⟩,⟨⟨(R u1 Z376 1),Z2856,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1001,Z3805,Z1001,Z1001⟩,Z1744,Z2371⟩,⟨⟨Z548,(R u57 Z3124 57),Z548,Z548⟩,⟨(R u71 Z1155 71),(R Z3934 u60 60),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1915 6),Z2483⟩,⟨⟨(R u70 Z674 70),Z3434,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1371 u123 123),(R Z4010 u60 60),(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u57 Z2083 57),Z2633⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2791,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z903,Z3668,Z903,Z903⟩,⟨Z1579,(R Z4138 u62 62),Z1579,Z1579⟩,Z2268⟩,⟨⟨Z425,Z2884,Z425,Z425⟩,⟨Z1039,Z3835,Z1039,Z1039⟩,Z1786,Z2389⟩,⟨⟨Z574,(R (R (R Z3258 u123 123) u125 125) u128 128),Z574,Z574⟩,⟨(R Z1215 u96 96),Z3952,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u70 Z1950 70),(R u121 Z2519 121)⟩,⟨⟨(R u71 Z721 71),Z3486,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u90 Z1415 90),(R Z4029 u60 60),(R u90 Z1415 90),(R u90 Z1415 90)⟩,Z2139,Z2677⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2810,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z939,Z3721,Z939,Z939⟩,⟨(R u1 Z1647 1),Z4154,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2309⟩,⟨⟨Z478,(R u57 Z2920 57),Z478,Z478⟩,⟨(R u6 Z1074 6),Z3886,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1841 100),Z2415⟩,⟨⟨(R Z602 u5 5),Z3328,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1261 121),Z3972,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1993 71),Z2563⟩,⟨⟨Z761,Z3517,Z761,Z761⟩,⟨Z1454,Z4063,Z1454,Z1454⟩,(R Z2167 u122 122),(R u100 Z2693 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z826 65),Z3589,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R u90 Z1512 90),(R Z4087 u60 60),(R u90 Z1512 90),(R u90 Z1512 90)⟩,(R Z2219 u123 123)⟩,⟨⟨Z315,Z2840,Z315,Z315⟩,⟨Z978,Z3778,Z978,Z978⟩,(R Z1715 u36 36),Z2357⟩,⟨⟨Z522,(R u57 Z3015 57),Z522,Z522⟩,⟨(R u7 Z1127 7),Z3922,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1886,Z2450⟩,⟨⟨(R u6 Z644 6),Z3388,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1343,Z3998,Z1343,Z1343⟩,(R u100 Z2049 100),Z2594⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2778 u62 62),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z875,Z3620,Z875,Z875⟩,⟨(R u32 Z1543 32),Z4126,(R u32 Z1543 32),(R u32 Z1543 32)⟩,Z2256⟩,⟨⟨Z391,Z2862,Z391,Z391⟩,⟨Z1008,Z3810,Z1008,Z1008⟩,Z1760,Z2377⟩,⟨⟨Z552,(R (R (R Z3207 u122 122) u125 125) u128 128),Z552,Z552⟩,⟨(R u32 Z1168 32),Z3938,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1923 6),(R Z2487 u128 128)⟩,⟨⟨Z682,Z3441,Z682,Z682⟩,⟨Z1375,Z4014,Z1375,Z1375⟩,(R u121 Z2100 121),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2796,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z913,Z3690,Z913,Z913⟩,⟨(R Z1584 u96 96),Z4142,(R Z1584 u96 96),(R Z1584 u96 96)⟩,Z2285⟩,⟨⟨(R Z446 u26 26),(R Z2906 u128 128),(R Z446 u26 26),(R Z446 u26 26)⟩,⟨Z1048,Z3841,Z1048,Z1048⟩,(R u100 Z1827 100),Z2394⟩,⟨⟨Z578,Z3272,Z578,Z578⟩,⟨(R u57 Z1232 57),Z3960,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1962 7),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z729 71),Z3495,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1426 u96 96),Z4034,(R Z1426 u96 96),(R Z1426 u96 96)⟩,Z2143,(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2814,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z948,Z3733,Z948,Z948⟩,⟨(R u1 Z1659 1),Z4158,(R u1 Z1659 1),(R u1 Z1659 1)⟩,Z2317⟩,⟨⟨Z486,(R u57 Z2924 57),Z486,Z486⟩,⟨(R u70 Z1089 70),Z3900,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1848 100),Z2420⟩,⟨⟨Z612,Z3337,Z612,Z612⟩,⟨(R u90 Z1300 90),(R Z3976 u62 62),(R u90 Z1300 90),(R u90 Z1300 90)⟩,(R u71 Z2000 71),Z2567⟩,⟨⟨(R Z786 u96 96),Z3531,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨Z1459,Z4069,Z1459,Z1459⟩,Z2175,Z2704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2748 u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z834 65),Z3595,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1517,Z4114,Z1517,Z1517⟩,Z2223⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2845,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z988,Z3784,Z988,Z988⟩,(R u100 Z1722 100),Z2361⟩,⟨⟨Z527,(R (R (R Z3101 u122 122) u123 123) u128 128),Z527,Z527⟩,⟨(R u71 Z1139 71),Z3926,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1895,Z2458⟩,⟨⟨(R u6 Z653 6),Z3410,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1347,Z4002,Z1347,Z1347⟩,(R u57 Z2067 57),Z2617⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2782,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u90 Z882 90),Z3641,(R u90 Z882 90),(R u90 Z882 90)⟩,⟨Z1552,(R Z4130 u62 62),Z1552,Z1552⟩,(R u100 Z2260 100)⟩,⟨⟨(R u65 Z403 65),Z2871,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1019,Z3826,Z1019,Z1019⟩,(R u100 Z1773 100),Z2381⟩,⟨⟨Z559,Z3229,Z559,Z559⟩,⟨(R u32 Z1178 32),Z3942,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1935 70),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z695 7),Z3456,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u32 Z1392 32),Z4021,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u121 Z2107 121),Z2647⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2802,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z924,Z3708,Z924,Z924⟩,⟨(R u32 Z1608 32),Z4146,(R u32 Z1608 32),(R u32 Z1608 32)⟩,Z2299⟩,⟨⟨Z454,(R Z2910 u128 128),Z454,Z454⟩,⟨(R Z1056 u69 69),Z3868,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u100 Z1831 100),Z2399⟩,⟨⟨Z584,Z3317,Z584,Z584⟩,⟨(R u121 (R u90 Z1246 90) 121),Z3964,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,(R u7 Z1971 7),Z2537⟩,⟨⟨Z739,Z3501,Z739,Z739⟩,⟨Z1431,Z4040,Z1431,Z1431⟩,Z2148,(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2819,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z952,Z3739,Z952,Z952⟩,⟨(R u65 Z1676 65),(R Z4162 u60 60),(R u65 Z1676 65),(R u65 Z1676 65)⟩,(R Z2326 u125 125)⟩,⟨⟨Z500,(R u57 Z2928 57),Z500,Z500⟩,⟨(R u70 Z1097 70),Z3904,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1852,Z2425⟩,⟨⟨Z619,Z3352,Z619,Z619⟩,⟨(R u90 Z1309 90),Z3980,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z2005,Z2573⟩,⟨⟨Z792,Z3545,Z792,Z792⟩,⟨Z1466,Z4073,Z1466,Z1466⟩,Z2192,Z2722⟩⟩⟩,⟨⟨⟨⟨Z35,Z2753,Z35,Z35⟩,⟨Z845,Z3611,Z845,Z845⟩,⟨Z1534,Z4118,Z1534,Z1534⟩,Z2236⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2850,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z994,Z3791,Z994,Z994⟩,(R u100 Z1730 100),Z2366⟩,⟨⟨Z534,(R u57 Z3117 57),Z534,Z534⟩,⟨(R u71 Z1148 71),Z3930,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1904 u69 69),Z2462⟩,⟨⟨(R u70 Z667 70),Z3420,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1354,Z4006,Z1354,Z1354⟩,(R u57 Z2076 57),Z2624⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2786,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z894,Z3651,Z894,Z894⟩,⟨Z1573,Z4134,Z1573,Z1573⟩,(R u100 Z2264 100)⟩,⟨⟨(R u65 Z411 65),Z2880,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1032,Z3830,Z1032,Z1032⟩,(R u100 Z1778 100),Z2385⟩,⟨⟨Z567,Z3235,Z567,Z567⟩,⟨Z1202,Z3946,Z1202,Z1202⟩,(R u70 Z1944 70),(R u57 Z2503 57)⟩,⟨⟨Z709,Z3469,Z709,Z709⟩,⟨(R u90 Z1405 90),Z4025,(R u90 Z1405 90),(R u90 Z1405 90)⟩,Z2128,Z2660⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2806,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z931,Z3715,Z931,Z931⟩,⟨(R u32 Z1612 32),(R Z4150 u60 60),(R u32 Z1612 32),(R u32 Z1612 32)⟩,Z2303⟩,⟨⟨(R u90 Z466 90),(R u57 Z2916 57),(R u90 Z466 90),(R u90 Z466 90)⟩,⟨(R u6 Z1065 6),Z3882,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1836 100),Z2411⟩,⟨⟨Z593,Z3321,Z593,Z593⟩,⟨(R u121 Z1255 121),Z3968,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u7 Z1977 7),Z2554⟩,⟨⟨(R u32 Z751 32),Z3510,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨Z1440,Z4044,Z1440,Z1440⟩,Z2158,(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2824,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z963,Z3759,Z963,Z963⟩,⟨(R u65 Z1684 65),(R Z4166 u60 60),(R u65 Z1684 65),(R u65 Z1684 65)⟩,Z2330⟩,⟨⟨Z506,(R u121 Z2944 121),Z506,Z506⟩,⟨(R u70 Z1103 70),Z3910,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1869,Z2433⟩,⟨⟨(R Z628 u69 69),Z3375,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R u90 Z1319 90) u122 122),Z3986,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,(R Z2033 u36 36),Z2580⟩,⟨⟨(R u1 Z804 1),Z3559,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1477 u125 125),Z4079,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2196,Z2726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2733,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z814,Z3578,Z814,Z814⟩,⟨(R u32 Z1483 32),Z4084,(R u32 Z1483 32),(R u32 Z1483 32)⟩,Z2209⟩,⟨⟨(R u71 Z312 71),Z2837,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z975,Z3764,Z975,Z975⟩,Z1699,Z2340⟩,⟨⟨Z516,(R u57 Z3012 57),Z516,Z516⟩,⟨(R u7 Z1118 7),Z3919,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1881,Z2441⟩,⟨⟨(R u6 Z638 6),Z3384,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1330,Z3995,Z1330,Z1330⟩,(R u100 Z2043 100),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2760,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z870 u26 26),Z3617,(R Z870 u26 26),(R Z870 u26 26)⟩,⟨(R u32 Z1539 32),Z4123,(R u32 Z1539 32),(R u32 Z1539 32)⟩,Z2253⟩,⟨⟨(R u1 Z379 1),Z2857,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1002,Z3806,Z1002,Z1002⟩,Z1746,Z2372⟩,⟨⟨Z549,Z3204,Z549,Z549⟩,⟨(R u71 Z1156 71),(R Z3935 u62 62),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1918 6),(R Z2484 u128 128)⟩,⟨⟨(R u70 Z676 70),Z3436,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1372 u123 123),(R Z4011 u62 62),(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u121 Z2093 121),Z2636⟩⟩,⟨⟨⟨Z188,Z2792,Z188,Z188⟩,⟨Z905,Z3670,Z905,Z905⟩,⟨(R Z1581 u96 96),Z4139,(R Z1581 u96 96),(R Z1581 u96 96)⟩,(R u100 Z2269 100)⟩,⟨⟨Z428,Z2885,Z428,Z428⟩,⟨Z1041,Z3837,Z1041,Z1041⟩,Z1789,Z2390⟩,⟨⟨Z575,(R (R (R Z3259 u123 123) u125 125) u128 128),Z575,Z575⟩,⟨Z1216,Z3957,Z1216,Z1216⟩,(R u70 Z1951 70),(R u121 Z2522 121)⟩,⟨⟨(R u71 Z723 71),Z3488,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u90 Z1416 90),(R Z4030 u62 62),(R u90 Z1416 90),(R u90 Z1416 90)⟩,Z2140,Z2678⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2811,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z942,Z3722,Z942,Z942⟩,⟨(R u1 Z1650 1),(R Z4155 u60 60),(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2311⟩,⟨⟨Z480,(R u57 Z2921 57),Z480,Z480⟩,⟨(R u6 Z1077 6),Z3896,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1842 100),Z2416⟩,⟨⟨Z607,Z3331,Z607,Z607⟩,⟨(R u90 Z1296 90),(R Z3973 u60 60),(R u90 Z1296 90),(R u90 Z1296 90)⟩,(R u71 Z1994 71),Z2564⟩,⟨⟨Z769,Z3519,Z769,Z769⟩,⟨Z1455,Z4066,Z1455,Z1455⟩,(R Z2168 u122 122),Z2695⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2742,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z828 65),Z3591,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R u90 Z1513 90),(R Z4088 u62 62),(R u90 Z1513 90),(R u90 Z1513 90)⟩,(R Z2220 u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2841,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z979,Z3780,Z979,Z979⟩,(R Z1716 u36 36),Z2358⟩,⟨⟨Z524,Z3098,Z524,Z524⟩,⟨(R u7 Z1129 7),Z3923,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1889,Z2453⟩,⟨⟨(R u6 Z647 6),Z3390,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1344,Z3999,Z1344,Z1344⟩,(R u100 Z2054 100),Z2604⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2779 u62 62),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u90 Z876 90),Z3632,(R u90 Z876 90),(R u90 Z876 90)⟩,⟨(R u32 Z1544 32),Z4127,(R u32 Z1544 32),(R u32 Z1544 32)⟩,(R u100 Z2257 100)⟩,⟨⟨(R u65 Z396 65),Z2863,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1009,Z3816,Z1009,Z1009⟩,Z1763,Z2378⟩,⟨⟨Z553,(R (R Z3209 u122 122) u125 125),Z553,Z553⟩,⟨(R u32 Z1172 32),Z3939,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u6 Z1924 6),Z2488⟩,⟨⟨Z686,Z3445,Z686,Z686⟩,⟨(R u32 Z1380 32),Z4015,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u121 Z2102 121),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2797,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z916,Z3691,Z916,Z916⟩,⟨(R Z1585 u96 96),Z4143,(R Z1585 u96 96),(R Z1585 u96 96)⟩,Z2291⟩,⟨⟨(R u90 Z450 90),(R Z2907 u128 128),(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R Z1051 u69 69),Z3854,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1828 100),Z2395⟩,⟨⟨Z579,(R u32 Z3273 32),Z579,Z579⟩,⟨(R u57 Z1234 57),Z3961,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1965 7),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z730 71),Z3496,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1428,Z4037,Z1428,Z1428⟩,Z2144,Z2682⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2815,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z949,Z3735,Z949,Z949⟩,⟨(R u65 Z1670 65),(R Z4159 u60 60),(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2320⟩,⟨⟨Z487,(R u57 Z2925 57),Z487,Z487⟩,⟨(R u70 Z1091 70),Z3901,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1849 100),Z2421⟩,⟨⟨Z613,Z3339,Z613,Z613⟩,⟨(R u90 Z1301 90),Z3977,(R u90 Z1301 90),(R u90 Z1301 90)⟩,(R u71 Z2002 71),Z2568⟩,⟨⟨(R Z789 u96 96),Z3539,(R Z789 u96 96),(R Z789 u96 96)⟩,⟨Z1460,Z4070,Z1460,Z1460⟩,Z2177,Z2710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2750 u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z835 65),Z3596,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R u90 Z1525 90),Z4115,(R u90 Z1525 90),(R u90 Z1525 90)⟩,Z2224⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2846,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z989,Z3786,Z989,Z989⟩,Z1724,Z2362⟩,⟨⟨Z528,(R (R Z3102 u122 122) u123 123),Z528,Z528⟩,⟨(R u71 Z1142 71),Z3927,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1900 u69 69),Z2459⟩,⟨⟨Z656,Z3412,Z656,Z656⟩,⟨Z1348,Z4003,Z1348,Z1348⟩,(R u57 Z2070 57),Z2618⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2783,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,Z3642,Z884,Z884⟩,⟨Z1560,Z4131,Z1560,Z1560⟩,Z2261⟩,⟨⟨(R u65 Z405 65),Z2872,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1022,Z3827,Z1022,Z1022⟩,(R u100 Z1774 100),Z2382⟩,⟨⟨Z561,Z3232,Z561,Z561⟩,⟨(R u32 Z1181 32),Z3943,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1938 70),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z697 7),Z3460,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1399 u26 26) u60 60),Z4022,(R (R Z1399 u26 26) u60 60),(R (R Z1399 u26 26) u60 60)⟩,(R u121 Z2109 121),Z2648⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2803,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z926,Z3710,Z926,Z926⟩,⟨(R u32 Z1609 32),Z4147,(R u32 Z1609 32),(R u32 Z1609 32)⟩,Z2300⟩,⟨⟨(R u90 Z457 90),(R Z2911 u128 128),(R u90 Z457 90),(R u90 Z457 90)⟩,⟨Z1057,Z3875,Z1057,Z1057⟩,(R u100 Z1833 100),Z2401⟩,⟨⟨Z586,Z3318,Z586,Z586⟩,⟨(R u121 (R u90 Z1249 90) 121),Z3965,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,(R u7 Z1973 7),Z2541⟩,⟨⟨(R u32 Z745 32),Z3505,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨Z1433,Z4041,Z1433,Z1433⟩,Z2150,Z2686⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2820,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z953,Z3741,Z953,Z953⟩,⟨(R u65 Z1679 65),(R Z4163 u62 62),(R u65 Z1679 65),(R u65 Z1679 65)⟩,(R Z2327 u125 125)⟩,⟨⟨Z501,(R u57 Z2929 57),Z501,Z501⟩,⟨(R u70 Z1099 70),Z3905,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1854,Z2427⟩,⟨⟨Z622,Z3353,Z622,Z622⟩,⟨(R u90 Z1312 90),Z3981,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z2011,Z2574⟩,⟨⟨(R u1 Z795 1),Z3546,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1468,(R Z4074 u60 60),Z1468,Z1468⟩,Z2193,Z2723⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2754,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z849,Z3613,Z849,Z849⟩,⟨(R u32 Z1535 32),Z4119,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z2247 u36 36) u60 60)⟩,⟨⟨Z368,Z2853,Z368,Z368⟩,⟨Z998,Z3792,Z998,Z998⟩,(R u100 Z1731 100),Z2367⟩,⟨⟨Z537,(R u57 Z3118 57),Z537,Z537⟩,⟨(R u71 Z1150 71),Z3931,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1905,Z2463⟩,⟨⟨(R u70 Z668 70),Z3427,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1356,Z4007,Z1356,Z1356⟩,(R u57 Z2078 57),Z2626⟩⟩,⟨⟨⟨Z141,Z2787,Z141,Z141⟩,⟨Z898,Z3661,Z898,Z898⟩,⟨Z1575,Z4135,Z1575,Z1575⟩,Z2265⟩,⟨⟨(R u65 Z412 65),Z2881,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1034,Z3831,Z1034,Z1034⟩,(R u100 Z1780 100),Z2386⟩,⟨⟨Z568,Z3236,Z568,Z568⟩,⟨(R Z1210 u96 96),Z3949,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1946 70),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z714 71),Z3470,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1409,Z4026,Z1409,Z1409⟩,Z2132,Z2674⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2807,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z933,Z3716,Z933,Z933⟩,⟨(R u32 Z1613 32),(R Z4151 u62 62),(R u32 Z1613 32),(R u32 Z1613 32)⟩,Z2304⟩,⟨⟨Z469,(R u57 Z2917 57),Z469,Z469⟩,⟨(R u6 Z1067 6),Z3883,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1837 100),Z2412⟩,⟨⟨Z596,Z3323,Z596,Z596⟩,⟨(R u121 Z1257 121),Z3969,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u7 Z1978 7),Z2560⟩,⟨⟨Z752,Z3512,Z752,Z752⟩,⟨Z1450,(R Z4045 u60 60),Z1450,Z1450⟩,Z2161,(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2833,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z970,Z3760,Z970,Z970⟩,⟨(R u65 Z1685 65),(R Z4167 u62 62),(R u65 Z1685 65),(R u65 Z1685 65)⟩,Z2331⟩,⟨⟨Z507,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z507,Z507⟩,⟨Z1105,Z3911,Z1105,Z1105⟩,(R Z1874 u5 5),Z2434⟩,⟨⟨(R Z630 u69 69),Z3376,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R u90 Z1320 90) u122 122),Z3987,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,(R Z2034 u36 36),Z2583⟩,⟨⟨(R u1 Z806 1),Z3572,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1478 u125 125),Z4080,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2198,Z2727⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
