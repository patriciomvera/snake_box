import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8855513644349823500462) (lf 286725) (lf 286725)) (node (lf 125905424130211) (lf 15301640199) (lf 125905424130211) (lf 125905424130211)) (lf 35738356211743) (lf 119311441666201)) (node (node (lf 9961593105864873607174) (lf 141304224653533) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 139648178307096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1613893) (lf 52232909938767)) (node (node (lf 118209782210711) (lf 3178773) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030849709) (lf 126456722931776) (lf 132503030849709) (lf 132503030849709)) (lf 128107668906181) (lf 15638241477)) (node (node (lf 14832345237) (lf 1187845) (lf 14832345237) (lf 14832345237)) (node (lf 136901614297257) (lf 17047568510) (lf 136901614297257) (lf 136901614297257)) (lf 53331750412361) (lf 131407411765419))) (node (node (node (lf 172037) (lf 132507192074417) (lf 172037) (lf 172037)) (node (lf 56628540137507) (lf 11274616849) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117047) (lf 6241869851)) (node (node (lf 1187977) (lf 140754602934462) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 139649252048936) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412670170696942895236) (lf 122610245099727)) (node (node (lf 119307280507029) (lf 3227943) (lf 119307280507029) (lf 119307280507029)) (node (lf 32989107363860) (lf 139651399532616) (lf 32989107363860) (lf 32989107363860)) (lf 120410282221763) (lf 1071984270166769830)) (node (node (lf 10671579287) (lf 13422862408) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 132506252353737) (lf 13429788191944442740780))) (node (node (node (lf 1122313) (lf 2040037) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 14630469649) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356260897) (lf 12839366271999406604316)) (node (node (lf 10182728842672787832836) (lf 141304224686273) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15906250925) (lf 102266795671606) (lf 15906250925) (lf 15906250925)) (lf 127007083520195) (lf 53332689952801)) (node (node (lf 7969822190145161560200) (lf 3309887) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 104465954168982) (lf 136353804124246) (lf 104465954168982) (lf 104465954168982)) (lf 7315628109) (lf 62129454227497)) (node (node (lf 106113677910173) (lf 16107217008) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311917) (lf 52232641372183) (lf 9298240007368016167084))) (node (node (node (lf 1286289) (lf 141303956185305) (lf 1286289) (lf 1286289)) (node (lf 101716705222823) (lf 17046683665) (lf 101716705222823) (lf 101716705222823)) (lf 141300197728417) (lf 9298167940976811344076)) (node (node (lf 47830836387863) (lf 3178761) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 117660227125306) (lf 16040468655) (lf 16040468655)) (lf 3837319128084159971396) (lf 141302345490593)) (node (node (lf 981886983952629915) (lf 3211615) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524816023605) (lf 138553498501216) (lf 66524816023605) (lf 66524816023605)) (lf 6375989319) (lf 128108608430249)) (node (node (lf 23092294615075) (lf 12214255623) (lf 23092294615075) (lf 23092294615075)) (lf 106115557138589) (lf 66526963769431) (lf 132507192090831)))) (node (node (node (node (lf 1204357) (lf 62129856946257) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 1916935) (lf 125905692598437) (lf 125905692598437)) (lf 34638576148511) (lf 119311307448473)) (node (node (lf 1302663) (lf 16980353213) (lf 1302663) (lf 1302663)) (node (lf 25841543503907) (lf 105564391079976) (lf 25841543503907) (lf 25841543503907)) (lf 11953832472922519257092) (lf 69825364418591)) (node (node (lf 7896026205551489900678) (lf 3227927) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106114751766697) (lf 138551351017536) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035209) (lf 57731273252903)) (node (node (lf 2214846491) (lf 10201636888) (lf 2214846491) (lf 2214846491)) (node (lf 106115288604825) (lf 138555109113976) (lf 106115288604825) (lf 106115288604825)) (lf 62127843418185) (lf 1071986469458493610))) (node (node (node (lf 1220741) (lf 141303419347121) (lf 1220741) (lf 1220741)) (node (lf 88859811120685952419553286) (lf 12214255633) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 105015911309471) (lf 122610245001371)) (node (node (lf 1204243) (lf 141304359002361) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 109963242962996) (lf 3288703013) (lf 3288703013)) (lf 47833655337027) (lf 140202699612319)) (node (node (lf 101715094462601) (lf 3244331) (lf 101715094462601) (lf 101715094462601)) (node (lf 12148056213) (lf 15302557796) (lf 12148056213) (lf 12148056213)) (lf 129206509461699) (lf 1908841)) (node (node (lf 14966579351) (lf 14362386518) (lf 14966579351) (lf 14966579351)) (lf 104466222637210) (lf 8855446076609906933904) (lf 132507057873069))) (node (node (node (lf 79791760605864921497911300) (lf 2072789) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 15301640209) (lf 1384489) (lf 1384489)) (lf 292768064666533936) (lf 139103322218715)) (node (node (lf 99516339626131) (lf 141303419248833) (lf 99516339626131) (lf 99516339626131)) (node (lf 8707709976289488486564) (lf 119858981978166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393151171) (lf 436900847076180048)) (node (node (lf 87421711769747) (lf 3195205) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515577) (lf 125358956118106) (lf 1515577) (lf 1515577)) (lf 15906480331) (lf 66528037642313)) (node (node (lf 123708011454623) (lf 16912523388) (lf 123708011454623) (lf 123708011454623)) (lf 95509714830349899919622172) (lf 423386749323493398) (lf 69826572574823))) (node (node (node (lf 1417349) (lf 1024059) (lf 1417349) (lf 1417349)) (node (lf 128105521160359) (lf 100065759117336) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595545776) (lf 9298154428528259072156)) (node (node (lf 47832447049751) (lf 3178765) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226791) (lf 126456320278586) (lf 12819226791) (lf 12819226791)) (lf 114912455614661) (lf 9445746397716005191888)) (node (node (lf 6241394717) (lf 3342701) (lf 6241394717) (lf 6241394717)) (node (lf 35737953443865) (lf 131956697071716) (lf 35737953443865) (lf 35737953443865)) (lf 14027448523) (lf 128108474212521)) (node (node (lf 93469629776035) (lf 12885426183) (lf 93469629776035) (lf 93469629776035)) (lf 7084401006900703232156) (lf 66526426882073) (lf 132507192058031)))) (node (node (node (node (lf 1335431) (lf 508967238281003088) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 16643981319) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 96114251527134608856825886) (lf 9150593986187843240136)) (node (node (lf 1695903) (lf 69826438225983) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 119858042454056) (lf 102815948431523) (lf 102815948431523)) (lf 117111747289283) (lf 123710025195727)) (node (node (lf 18143619768329) (lf 3277083) (lf 18143619768329) (lf 18143619768329)) (node (lf 7084346957107568115856) (lf 119860189937736) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262138234951729288) (lf 57181517430822)) (node (node (lf 4228112407) (lf 12080685108) (lf 4228112407) (lf 4228112407)) (lf 9150449853405433594024) (lf 101553901283135817486237712) (lf 68727060930661))) (node (node (node (lf 73735) (lf 141303419117745) (lf 73735) (lf 73735)) (node (lf 100617059377319) (lf 12885426193) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833775) (lf 120960977551514)) (node (node (lf 10134659219) (lf 141304358969585) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 123157382692916) (lf 7315234853) (lf 7315234853)) (lf 47834057990211) (lf 8265145767599913156766)) (node (node (lf 119307817394325) (lf 3244337) (lf 119307817394325) (lf 119307817394325)) (node (lf 34088619008038) (lf 16644735096) (lf 34088619008038) (lf 34088619008038)) (lf 1053955576194228418) (lf 57731273498665)) (node (node (lf 53328528793625) (lf 15033475168) (lf 53328528793625) (lf 53328528793625)) (lf 1548349) (lf 14564368581) (lf 139104127639757))) (node (node (node (lf 7379454313395251101828) (lf 1745077) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3837174995301750325284) (lf 1916945) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 292766964886405152) (lf 121510733455517)) (node (node (lf 117110136316053) (lf 9482770504547611443392) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 15704965174) (lf 4228259887) (lf 4228259887)) (lf 7896134315035445444742) (lf 436899747296051232)) (node (node (lf 120407060603027) (lf 3211591) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279136309) (lf 136354072559706) (lf 66524279136309) (lf 66524279136309)) (lf 14832738501) (lf 136904835916005)) (node (node (lf 123708011454617) (lf 1105937) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187741) (lf 122060287959238) (lf 69826572574767))) (node (node (node (lf 1679533) (lf 2072701) (lf 1679533) (lf 1679533)) (node (lf 128105521160357) (lf 117657945423896) (lf 128105521160357) (lf 128105521160357)) (lf 9445602263833815416992) (lf 53332690034767)) (node (node (lf 100615582834835) (lf 3293453) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450033) (lf 138550948364346) (lf 1450033) (lf 1450033)) (lf 119311039013063) (lf 9445746397715736690848)) (node (node (lf 10805813403) (lf 3342703) (lf 10805813403) (lf 10805813403)) (node (lf 106115288719541) (lf 15705358438) (lf 106115288719541) (lf 106115288719541)) (lf 13893198023) (lf 136904835670185)) (node (node (lf 29140078370853) (lf 1736711) (lf 29140078370853) (lf 29140078370853)) (lf 9298010295745849426076) (lf 66526426767385) (lf 131407411994831)))) (node (node (node (node (lf 1597603) (lf 508966138500743216) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 17046683655) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405471) (lf 9150593986187708924056)) (node (node (lf 139273) (lf 141304358756543) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 15704850472) (lf 129204361715875) (lf 129204361715875)) (lf 125907840344261) (lf 140202833862871)) (node (node (lf 3246879176145877762056) (lf 3227941) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 1482805) (lf 15705112648) (lf 1482805) (lf 1482805)) (lf 1486237360290627659) (lf 128108608413863)) (node (node (lf 10805829787) (lf 12483338298) (lf 10805829787) (lf 10805829787)) (lf 9150449853405299277976) (lf 132506252353743) (lf 68727060930605))) (node (node (node (lf 1122439) (lf 9445818464107209818288) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 1736721) (lf 127005338427555) (lf 127005338427555)) (lf 9371810785588483047582) (lf 68725987057755)) (node (node (lf 1220629) (lf 141304358904001) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 131953475846196) (lf 12684992683) (lf 12684992683)) (lf 98530627489893313900199942) (lf 9371950412022486253726)) (node (node (lf 7969714099905612644488) (lf 3277117) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015777091735) (lf 123159664394326) (lf 105015777091735) (lf 105015777091735)) (lf 6241787981) (lf 66527500754985)) (node (node (lf 53330676293661) (lf 15436128358) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860085) (lf 14832803989) (lf 132507057823917))) (node (node (node (lf 368669) (lf 17249018089) (lf 368669) (lf 368669)) (node (lf 3837174995301750308872) (lf 16643981329) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197744817) (lf 139103322218709)) (node (node (lf 1237015) (lf 3195139) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 139650191573046) (lf 7449600047) (lf 7449600047)) (lf 8486466157489704943750) (lf 141302345490649)) (node (node (lf 120409073901723) (lf 3211601) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279136297) (lf 126458870415456) (lf 66524279136297) (lf 66524279136297)) (lf 1695823) (lf 132506789404873)) (node (node (lf 8265006124671624741008) (lf 11274616839) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139100906021045) (lf 999917878962077846) (lf 13503584177088541343790))) (node (node (node (lf 647185) (lf 68726725247036) (lf 647185) (lf 647185)) (node (lf 128105521160329) (lf 126454038577176) (lf 128105521160329) (lf 128105521160329)) (lf 13356277955) (lf 69825498701911)) (node (node (lf 118209782161559) (lf 3244303) (lf 118209782161559) (lf 118209782161559)) (node (lf 91880723694654925561987088) (lf 117660629778496) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 119310502125705) (lf 59380608049220)) (node (node (lf 10805813397) (lf 57349) (lf 10805813397) (lf 10805813397)) (node (lf 106115288719529) (lf 139653412798566) (lf 106115288719529) (lf 106115288719529)) (lf 16040714439) (lf 9150666052578913616040)) (node (node (lf 88253503491431971867082756) (lf 14630469639) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356244527) (lf 123709622509769) (lf 140203773452495))))) (node (node (node (node (node (lf 286739) (lf 9372026984762365821102) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 15301927012) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956087) (lf 136903762043033)) (node (node (lf 1302673) (lf 141304224522429) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 98967321215016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55530236715075) (lf 69825364451415)) (node (node (lf 6715326495144419672198) (lf 3195157) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751783081) (lf 15705047104) (lf 106114751783081) (lf 106114751783081)) (lf 128106595131529) (lf 128108474179749)) (node (node (lf 14832607389) (lf 1089553) (lf 14832607389) (lf 14832607389)) (node (lf 106115288703145) (lf 136355548954736) (lf 106115288703145) (lf 106115288703145)) (lf 62127843434569) (lf 130857723322570))) (node (node (node (lf 303109) (lf 141303419363537) (lf 303109) (lf 303109)) (node (lf 56628540203047) (lf 11275477032) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117039) (lf 122610379350219)) (node (node (lf 1319057) (lf 1153061708313116862) (lf 1319057) (lf 1319057)) (node (lf 1053944579064422562) (lf 100067638165556) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412670172895966150788) (lf 140202699612375)) (node (node (lf 88520954929289) (lf 3309863) (lf 88520954929289) (lf 88520954929289)) (node (lf 30789882642452) (lf 14363033686) (lf 30789882642452) (lf 30789882642452)) (lf 129206375243971) (lf 127558852591782)) (node (node (lf 12819095707) (lf 1736709) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 8265082710607389065360) (lf 132507057873125))) (node (node (node (lf 40134926082057) (lf 2040021) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322021408760414342) (lf 14630920282) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 35738356162593) (lf 12839492372788972978204)) (node (node (lf 86321931657363) (lf 141304224555201) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992677) (lf 105565330604086) (lf 12684992677) (lf 12684992677)) (lf 118211393167559) (lf 53332555800657)) (node (node (lf 1269787) (lf 3326271) (lf 1269787) (lf 1269787)) (node (lf 101167352037526) (lf 138552827412566) (lf 101167352037526) (lf 101167352037526)) (lf 14027432139) (lf 66527500738633)) (node (node (lf 123705863954589) (lf 16643981317) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311901) (lf 51682952798278) (lf 9298226494919463764140))) (node (node (node (lf 1417361) (lf 1153058409375531192) (lf 1417361) (lf 1417361)) (node (lf 97318121824393) (lf 17046839422) (lf 97318121824393) (lf 97318121824393)) (lf 141300197695665) (lf 8265136760400524181660)) (node (node (lf 47832447000599) (lf 3211529) (lf 47832447000599) (lf 47832447000599)) (node (lf 11745452199) (lf 119859250413626) (lf 11745452199) (lf 11745452199)) (lf 3837319124235667931144) (lf 141302345474257)) (node (node (lf 1286173) (lf 3277151) (lf 1286173) (lf 1286173)) (node (lf 31339638497305) (lf 139653010145376) (lf 31339638497305) (lf 31339638497305)) (lf 7449731143) (lf 136905372803301)) (node (node (lf 11208532131) (lf 12214919222) (lf 11208532131) (lf 11208532131)) (lf 139101174472885) (lf 53332287348761) (lf 132507192090799)))) (node (node (node (node (lf 1335429) (lf 62129856946225) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 1917063) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705591) (lf 136904298930377)) (node (node (lf 1433735) (lf 1153060608667254972) (lf 1433735) (lf 1433735)) (node (lf 1342097980676988962) (lf 109962437656616) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 112713432342723) (lf 105785658228184424664121374)) (node (node (lf 7896026205551422750854) (lf 3277079) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030833321) (lf 139650862661696) (lf 132503030833321) (lf 132503030833321)) (lf 8560262142083443769540) (lf 61029808136231)) (node (node (lf 2214846487) (lf 11274616837) (lf 2214846487) (lf 2214846487)) (node (lf 136902151184553) (lf 139654620758136) (lf 136902151184553) (lf 136902151184553)) (lf 62128917192781) (lf 129758144315562))) (node (node (node (lf 1351813) (lf 132507057660081) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 12215001142) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866551) (lf 122060556427466)) (node (node (lf 1543675923) (lf 141304359002353) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 14228553780) (lf 4094042157) (lf 4094042157)) (lf 47834058006599) (lf 140202699579599)) (node (node (lf 119309428007063) (lf 3309867) (lf 119309428007063) (lf 119309428007063)) (node (lf 846777897163456660) (lf 15436775526) (lf 846777897163456660) (lf 846777897163456660)) (lf 129207314800843) (lf 62129454243941)) (node (node (lf 14966841503) (lf 14630469637) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 8855446076609772716176) (lf 139104127639781))) (node (node (node (lf 110512261243017) (lf 2072757) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663461) (lf 15302008932) (lf 26940786663461) (lf 26940786663461)) (lf 292768064666533920) (lf 123709890977949)) (node (node (lf 117108525670547) (lf 9482770506747171700960) (lf 117108525670547) (lf 117108525670547)) (node (lf 1433647) (lf 123157516910646) (lf 1433647) (lf 1433647)) (lf 127007486173379) (lf 436900847076180000)) (node (node (lf 102815008792731) (lf 3227973) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953558581) (lf 126458467762266) (lf 35737953558581) (lf 35737953558581)) (lf 14027432133) (lf 66528037642281)) (node (node (lf 106113677893785) (lf 17046683653) (lf 106113677893785) (lf 106113677893785)) (lf 95509714816837451367415836) (lf 122610110881943) (lf 62129856897103))) (node (node (node (lf 1679493) (lf 1040475) (lf 1679493) (lf 1679493)) (node (lf 128104447402121) (lf 102264782405656) (lf 128104447402121) (lf 128104447402121)) (lf 9445602264933595545760) (lf 9298167940976408625308)) (node (node (lf 84022336846697872777953286) (lf 3195149) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452263) (lf 15704997946) (lf 16040452263) (lf 16040452263)) (lf 119310502125765) (lf 8302034753247350751392)) (node (node (lf 4093878293) (lf 3211631) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023593) (lf 136354743648356) (lf 66524816023593) (lf 66524816023593)) (lf 14027448519) (lf 136905372803273)) (node (node (lf 1351717) (lf 12886007872) (lf 1351717) (lf 1351717)) (lf 9298023808194401697964) (lf 66526963769417) (lf 140203907735759)))) (node (node (node (node (lf 1597575) (lf 508967238281003056) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855876) (lf 16644104312) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 96114251522628260181950494) (lf 9150593986187843240088)) (node (node (lf 1695919) (lf 69826371108926) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 123156577386536) (lf 129204227498147) (lf 129204227498147)) (lf 125907840311491) (lf 140202833862875)) (node (node (lf 3246879176145877778452) (lf 3277089) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 8855234388183685070992) (lf 123158724870216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560262142083443769480) (lf 495453140528185382)) (node (node (lf 6375596055) (lf 12214255621) (lf 6375596055) (lf 6375596055)) (lf 9150449853405433594008) (lf 114912858317001) (lf 62129722662989))) (node (node (node (lf 188423) (lf 9445818464107210014928) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 12886089792) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833759) (lf 122060489179290)) (node (node (lf 10403094675) (lf 141304358969569) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 125356405981236) (lf 7315365933) (lf 7315365933)) (lf 56630151012419) (lf 9371954918371161194654)) (node (node (lf 101715094446217) (lf 3260721) (lf 101715094446217) (lf 101715094446217)) (node (lf 34088619008022) (lf 16913170556) (lf 34088619008022) (lf 34088619008022)) (lf 1053962173398221003) (lf 66528037642343)) (node (node (lf 53330676293663) (lf 15301640197) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026805) (lf 14564368533) (lf 139104127639725))) (node (node (node (lf 237585) (lf 1135043460841767092) (lf 237585) (lf 237585)) (node (lf 3837138962656239321096) (lf 1917073) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 141300197744829) (lf 139103053766861)) (node (node (lf 6641530511650192507012) (lf 9482761497348356702400) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449485359) (lf 131953610063926) (lf 7449485359) (lf 7449485359)) (lf 8486430125394151096454) (lf 123710025212121)) (node (node (lf 120409073885339) (lf 3227975) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953558569) (lf 138553095848026) (lf 35737953558569) (lf 35737953558569)) (lf 15906480325) (lf 128108608659657)) (node (node (lf 7084274890716363292816) (lf 1187975) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472891) (lf 999917878962077846) (lf 69826438291535))) (node (node (node (lf 918828892453732484) (lf 8389501021) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447385737) (lf 119856968712216) (lf 128104447385737) (lf 128104447385737)) (lf 1597507) (lf 69825498701915)) (node (node (lf 118207768879251) (lf 3326221) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446959) (lf 139650460008506) (lf 62126769446959) (lf 62126769446959)) (lf 128107132035271) (lf 9445746396616225063072)) (node (node (lf 10537361557) (lf 3252619) (lf 10537361557) (lf 10537361557)) (node (lf 101717107974313) (lf 131956831289446) (lf 101717107974313) (lf 101717107974313)) (lf 14966972619) (lf 9150666052579048063176)) (node (node (lf 55528357437477) (lf 1736839) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808193998979228) (lf 123709622509781) (lf 131407411994799)))) (node (node (node (node (lf 873787397950718084) (lf 132507192107241) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 17046757502) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117051) (lf 1794139)) (node (node (lf 270353) (lf 140203773386943) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 131952670539816) (lf 129205167055019) (lf 129205167055019)) (lf 125908377215173) (lf 123710025162911)) (node (node (lf 88520954929301) (lf 3309861) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538930286629) (lf 131954818023496) (lf 33538930286629) (lf 33538930286629)) (lf 113813212455107) (lf 131407143297191)) (node (node (lf 10805829783) (lf 12885426181) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 123709085556937) (lf 68726792429645))) (node (node (node (lf 1237127) (lf 9445818464106941382832) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 1736849) (lf 127005875298467) (lf 127005875298467)) (lf 9371806279240076607646) (lf 53332555816989)) (node (node (lf 29138736029715) (lf 141304358772929) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 136351522422836) (lf 15906218155) (lf 15906218155)) (lf 98531217785703672605851654) (lf 1843297)) (node (node (lf 7969822190145161576596) (lf 3211583) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717107859607) (lf 125358687682646) (lf 101717107859607) (lf 101717107859607)) (lf 7315529805) (lf 57731273269289)) (node (node (lf 53330676293657) (lf 1916933) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977645) (lf 14295802005) (lf 139104396091597))) (node (node (node (lf 630813) (lf 17249018073) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 16644186232) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744801) (lf 123709890928797)) (node (node (lf 30238247673875) (lf 3219847) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702699) (lf 105565599039546) (lf 11879702699) (lf 11879702699)) (lf 1646665) (lf 123710025179297)) (node (node (lf 120409073868947) (lf 3342673) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136281) (lf 15705309280) (lf 66524279136281) (lf 66524279136281)) (lf 5436465223) (lf 132506789404841)) (node (node (lf 8265006124671490523280) (lf 11275395112) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139100906021037) (lf 122060220711062) (lf 13503584176538181550126))) (node (node (node (lf 253959) (lf 17249050861) (lf 253959) (lf 253959)) (node (lf 6789194545579406164104) (lf 15704719384) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 53332690001951)) (node (node (lf 100615985488019) (lf 3260687) (lf 100615985488019) (lf 100615985488019)) (node (lf 91882494582086001678942224) (lf 119859653066816) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128106595147913) (lf 59380608049188)) (node (node (lf 12684894365) (lf 1105925) (lf 12684894365) (lf 12684894365)) (node (lf 106115288719513) (lf 16108044400) (lf 106115288719513) (lf 106115288719513)) (lf 16040845519) (lf 131407546245323)) (node (node (lf 88255274378863047984037892) (lf 14630838362) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244511) (lf 136904298930391) (lf 140203773452463))))) (node (node (node (node (node (lf 548883) (lf 9372026984762097385646) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 15435874311) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956079) (lf 123709622493385)) (node (node (lf 1433745) (lf 16980484317) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 100066832859176) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530505150531) (lf 52232909938719)) (node (node (lf 7895918115861830975622) (lf 3227925) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849705) (lf 131954281152576) (lf 132503030849705) (lf 132503030849705)) (lf 128107668971721) (lf 1062977070777794724)) (node (node (lf 8117414157133615939732) (lf 1187973) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288703129) (lf 138554572243056) (lf 106115288703129) (lf 106115288703129)) (lf 62128917192783) (lf 130857723322538))) (node (node (node (lf 565253) (lf 141303419347177) (lf 565253) (lf 565253)) (node (lf 88858040197222780681601030) (lf 12080021521) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117023) (lf 122610379350171)) (node (node (lf 1450129) (lf 1153061708313116862) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 102266661453876) (lf 1417261) (lf 1417261)) (lf 8412670172896167501956) (lf 122610245099679)) (node (node (lf 101715631349911) (lf 3326247) (lf 101715631349911) (lf 101715631349911)) (node (lf 270246767524872212) (lf 14631469146) (lf 270246767524872212) (lf 270246767524872212)) (lf 129207314784459) (lf 1071984270166769830)) (node (node (lf 14966579355) (lf 1736837) (lf 14966579355) (lf 14966579355)) (lf 105015911211163) (lf 8855378520966094717072) (lf 139104396091627))) (node (node (node (lf 79790579942186610048679940) (lf 2039989) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322024707362447494) (lf 15033171985) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 35738221944865) (lf 123709890978005)) (node (node (lf 99516071190675) (lf 141303956250817) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218149) (lf 14228570166) (lf 15906218149) (lf 15906218149)) (lf 127007486189767) (lf 53332555800609)) (node (node (lf 32437539397651) (lf 3350935) (lf 32437539397651) (lf 32437539397651)) (node (lf 855785096552431766) (lf 139652339056726) (lf 855785096552431766) (lf 855785096552431766)) (lf 13758980293) (lf 66527500738601)) (node (node (lf 106113677910169) (lf 16644087928) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810925) (lf 51682952798230) (lf 9298240007367613317292))) (node (node (node (lf 1679505) (lf 1040509) (lf 1679505) (lf 1679505)) (node (lf 128104984289447) (lf 92369177608216) (lf 128104984289447) (lf 128104984289447)) (lf 141300197630113) (lf 9298167940976811344028)) (node (node (lf 47830836371475) (lf 3227913) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226795) (lf 123157785346106) (lf 12819226795) (lf 12819226795)) (lf 3837319128084159971336) (lf 123709622460577)) (node (node (lf 2214830101) (lf 3318163) (lf 2214830101) (lf 2214830101)) (node (lf 66524279119913) (lf 126459138850916) (lf 66524279119913) (lf 66524279119913)) (lf 7449862223) (lf 132506789388489)) (node (node (lf 11476967587) (lf 12482723847) (lf 11476967587) (lf 11476967587)) (lf 139101174472877) (lf 66526426882121) (lf 140203907735783)))) (node (node (node (node (lf 1597573) (lf 62129856716849) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 16107044871) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216672815) (lf 123709622395033)) (node (node (lf 1695879) (lf 2089087) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 14228455464) (lf 102816082665643) (lf 102816082665643)) (lf 117111478853827) (lf 105785658223678075989245982)) (node (node (lf 1253401) (lf 3162395) (lf 1253401) (lf 1253401)) (node (lf 132504104607917) (lf 14228717640) (lf 132504104607917) (lf 132504104607917)) (lf 7969930299079227113608) (lf 60480119693382)) (node (node (lf 4228128799) (lf 11275378728) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184537) (lf 139654889193596) (lf 136902151184537) (lf 136902151184537)) (lf 62128917192777) (lf 130857655943338))) (node (node (node (lf 1613957) (lf 141303419314385) (lf 1613957) (lf 1613957)) (node (lf 100616656707747) (lf 12482723857) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866543) (lf 999920078253801626)) (node (node (lf 1812111379) (lf 141304359002337) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 117659824472116) (lf 7315267629) (lf 7315267629)) (lf 56630151028807) (lf 140202699579551)) (node (node (lf 88520954912905) (lf 3178801) (lf 88520954912905) (lf 88520954912905)) (node (lf 1499191) (lf 1917140) (lf 1499191) (lf 1499191)) (lf 129207314768067) (lf 66527500755045)) (node (node (lf 8191210140627843104918) (lf 14630821978) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103366643761306) (lf 14832836821) (lf 130307900350669))) (node (node (node (lf 6198790635083801870468) (lf 1876181) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128487) (lf 15435874321) (lf 57727649128487) (lf 57727649128487)) (lf 292768064666468384) (lf 121510733455565)) (node (node (lf 99516339658901) (lf 9482770506747171700928) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 125356540198966) (lf 3288719403) (lf 3288719403)) (lf 127008023044291) (lf 436900847076114464)) (node (node (lf 120407194837147) (lf 3342661) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772813353) (lf 15705260122) (lf 31339772813353) (lf 31339772813353)) (lf 14832771277) (lf 66527500509225)) (node (node (lf 123705863938201) (lf 17046741118) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187765) (lf 119311441649815) (lf 62129856897071))) (node (node (node (lf 1417373) (lf 1040443) (lf 1417373) (lf 1417373)) (node (lf 97318121808009) (lf 105563317338136) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933595480224) (lf 1826911)) (node (node (lf 84023517438318590189256710) (lf 3244301) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040583343) (lf 131953878499386) (lf 16040583343) (lf 16040583343)) (lf 128106595147973) (lf 9445746397716005191840)) (node (node (lf 6241361941) (lf 3285391) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023577) (lf 138553766936676) (lf 66524816023577) (lf 66524816023577)) (lf 14966989007) (lf 136905372803241)) (node (node (lf 55528088969251) (lf 13422362631) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808194401697948) (lf 53332287234073) (lf 140203907735727)))) (node (node (node (node (lf 1335443) (lf 4169459615997977296944) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 16912449543) (lf 1368103) (lf 1368103)) (lf 106115691405495) (lf 9150562459341049888920)) (node (node (lf 927837191354318982) (lf 141304358887647) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 125355600674856) (lf 129205167038635) (lf 129205167038635)) (lf 125908377182403) (lf 123710025195679)) (node (node (lf 3246879172297385738248) (lf 3178789) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 8855301943827497320592) (lf 125357748158536) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560262142083443753096) (lf 131407277777095)) (node (node (lf 6375858207) (lf 12214902838) (lf 6375858207) (lf 6375858207)) (lf 9150418326558640242840) (lf 123709085573321) (lf 62129722662957))) (node (node (node (lf 319495) (lf 9445818464107210014896) (lf 319495) (lf 319495)) (node (lf 127005875314855) (lf 13422362641) (lf 127005875314855) (lf 127005875314855)) (lf 7084410014100092207262) (lf 1810525)) (node (node (lf 10403111059) (lf 141304358969537) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 126455917625396) (lf 11879686315) (lf 11879686315)) (lf 56630687883331) (lf 9371954918371161129118)) (node (node (lf 119309428007061) (lf 3309873) (lf 119309428007061) (lf 119309428007061)) (node (lf 30790016876566) (lf 17047388286) (lf 30790016876566) (lf 30790016876566)) (lf 1679437) (lf 62129454243913)) (node (node (lf 35736342732825) (lf 15301910628) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311931) (lf 14832804037) (lf 139104396091621))) (node (node (node (lf 368657) (lf 2039929) (lf 368657) (lf 368657)) (node (lf 3837174991453258285064) (lf 16107044881) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 141300197744825) (lf 139103053766813)) (node (node (lf 7822230220957683957892) (lf 3162371) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243495) (lf 136351656640566) (lf 4228243495) (lf 4228243495)) (lf 8486466154191170060422) (lf 141302345490653)) (node (node (lf 102815008776339) (lf 3162443) (lf 102815008776339) (lf 102815008776339)) (node (lf 35737953558553) (lf 139652607492186) (lf 35737953558553) (lf 35737953558553)) (lf 15906611405) (lf 128108608659625)) (node (node (lf 8264866511433774596240) (lf 10200743943) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399665325) (lf 122060287959190) (lf 69826438291503))) (node (node (node (lf 253969) (lf 8389500989) (lf 253969) (lf 253969)) (node (lf 128105521225897) (lf 123155503644696) (lf 128105521225897) (lf 128105521225897)) (lf 4765294659) (lf 53332690034719)) (node (node (lf 100615985504407) (lf 3162383) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446957) (lf 109964048269376) (lf 62126769446957) (lf 62126769446957)) (lf 114912455614601) (lf 1876069)) (node (node (lf 12684861595) (lf 3187075) (lf 12684861595) (lf 12684861595)) (node (lf 101717107974297) (lf 136354877866086) (lf 101717107974297) (lf 101717107974297)) (lf 16040714443) (lf 9150666052579048063144)) (node (node (lf 55528894308389) (lf 14362001415) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 119311441764553) (lf 140203773485263)))) (node (node (node (node (lf 1089541) (lf 141303419363561) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 10200743953) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372719) (lf 6376104027)) (node (node (lf 401425) (lf 140754603065566) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 136350717116456) (lf 129205167022243) (lf 129205167022243)) (lf 7822338331541218279556) (lf 140202833862863)) (node (node (lf 84122774184073) (lf 3162407) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538661720085) (lf 136352864600136) (lf 33538661720085) (lf 33538661720085)) (lf 120410416455883) (lf 130857454854342)) (node (node (lf 12819112095) (lf 12885991488) (lf 12819112095) (lf 12819112095)) (lf 279256166205571098) (lf 132505178579145) (lf 68726792429613))) (node (node (node (lf 1368199) (lf 9445818463007429755056) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 14362001425) (lf 127005875364007) (lf 127005875364007)) (lf 1581121) (lf 68725987057741)) (node (node (lf 29139004465171) (lf 141304224751809) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686309) (lf 138550545711156) (lf 11879686309) (lf 11879686309)) (lf 113812943986883) (lf 53332690051153)) (node (node (lf 7969822186296669536392) (lf 3244351) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015642742935) (lf 126458199326806) (lf 105015642742935) (lf 105015642742935)) (lf 6241755205) (lf 66528037642341)) (node (node (lf 87045020344130017658339344) (lf 1917061) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738221977629) (lf 990910679573102740) (lf 139104396091565))) (node (node (node (lf 630829) (lf 17249018041) (lf 630829) (lf 630829)) (node (lf 101716168335525) (lf 16912449553) (lf 101716168335525) (lf 101716168335525)) (lf 141300197728441) (lf 139103322218701)) (node (node (lf 47830433718291) (lf 3227907) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702695) (lf 109963645616186) (lf 11879702695) (lf 11879702695)) (lf 40136939708425) (lf 141302345490641)) (node (node (lf 837756402579759250) (lf 3195229) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953542185) (lf 131956428636256) (lf 35737953542185) (lf 35737953542185)) (lf 6376005711) (lf 136904835915977)) (node (node (lf 2617548835) (lf 12080021511) (lf 2617548835) (lf 2617548835)) (lf 139100906021021) (lf 1777753) (lf 132507192090855))) (node (node (node (lf 647199) (lf 17249050845) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 136349643374616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624729795) (lf 69825498701903)) (node (node (lf 118208171532435) (lf 3293455) (lf 118208171532435) (lf 118208171532435)) (node (lf 97318524526761) (lf 123158187999296) (lf 97318524526761) (lf 97318524526761)) (lf 128107132035269) (lf 57181383196708)) (node (node (lf 14832378013) (lf 1089543) (lf 14832378013) (lf 14832378013)) (node (lf 136902151184567) (lf 16644915320) (lf 136902151184567) (lf 136902151184567)) (lf 8781650092566125297862) (lf 131407546245291)) (node (node (lf 95119098552483) (lf 15033171975) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956091) (lf 123709622509721) (lf 9372026984762366017742))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1974385) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 15436144742) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956063) (lf 123709622493337)) (node (node (lf 1695889) (lf 16980484285) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 102265856147496) (lf 1400875) (lf 1400875)) (lf 55530505183301) (lf 69825364418639)) (node (node (lf 7896026202252887867526) (lf 3277077) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132504104607919) (lf 136352327729216) (lf 132504104607919) (lf 132504104607919)) (lf 119311039013001) (lf 1892455)) (node (node (lf 1302559) (lf 10200743941) (lf 1302559) (lf 1302559)) (node (lf 101716973658265) (lf 139654083887216) (lf 101716973658265) (lf 101716973658265)) (lf 53331750395977) (lf 1071986469458493610))) (node (node (node (lf 1122437) (lf 141303419347153) (lf 1122437) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 12080783412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105015911309487) (lf 121510733373595)) (node (node (lf 1712273) (lf 140203706269886) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 105565196386356) (lf 3020251173) (lf 3020251173)) (lf 1630279) (lf 140202699612367)) (node (node (lf 119307817394327) (lf 3162411) (lf 119307817394327) (lf 119307817394327)) (node (lf 12685090997) (lf 15034122336) (lf 12685090997) (lf 12685090997)) (lf 120410416439491) (lf 130857387475110)) (node (node (lf 12819095703) (lf 14362001413) (lf 12819095703) (lf 12819095703)) (lf 104466222637226) (lf 8855446076609906966672) (lf 132507057873101))) (node (node (node (lf 79791760533807327459983364) (lf 2072805) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 15033573472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 2398355985748246003744) (lf 123709890977997)) (node (node (lf 117108257235091) (lf 141303956119745) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906349229) (lf 117659958689846) (lf 15906349229) (lf 15906349229)) (lf 127008023060679) (lf 53332555735073)) (node (node (lf 10404368998033204142098) (lf 3178821) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 104465886920854) (lf 123159932829786) (lf 104465886920854) (lf 104465886920854)) (lf 14832738507) (lf 57731139051561)) (node (node (lf 123705863954585) (lf 16912449541) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810909) (lf 48384350666774) (lf 1957999))) (node (node (node (lf 1286277) (lf 1024091) (lf 1286277) (lf 1286277)) (node (lf 101716168335497) (lf 98966247473176) (lf 101716168335497) (lf 101716168335497)) (lf 7121298999747529801888) (lf 9298167940976811278492)) (node (node (lf 47832446984211) (lf 3260681) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452267) (lf 125356808634426) (lf 16040452267) (lf 16040452267)) (lf 3837319128084159954952) (lf 141302345441441)) (node (node (lf 4093911069) (lf 3342687) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119897) (lf 15705342052) (lf 66524279119897) (lf 66524279119897)) (lf 4058707078566841499718) (lf 132506789388457)) (node (node (lf 11476983971) (lf 12483354682) (lf 11476983971) (lf 11476983971)) (lf 139101174472861) (lf 48934106505241) (lf 132507192058063)))) (node (node (node (node (lf 1204359) (lf 62129722499121) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 16107233392) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216672799) (lf 136903761928345)) (node (node (lf 1433759) (lf 8523604031) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 117659019165736) (lf 129204361732267) (lf 129204361732267)) (lf 125907571876035) (lf 123710025195735)) (node (node (lf 18143619768341) (lf 3244315) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607913) (lf 117661166649416) (lf 132504104607913) (lf 132504104607913)) (lf 8560226109437932765320) (lf 60480119693350)) (node (node (lf 6375612447) (lf 12080021509) (lf 6375612447) (lf 6375612447)) (lf 136901614182553) (lf 101553310987325458780586000) (lf 1941613))) (node (node (node (lf 1105927) (lf 141303419314353) (lf 1105927) (lf 1105927)) (node (lf 127004935774371) (lf 12483436602) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866527) (lf 122060556427418)) (node (node (lf 14295127719955) (lf 141304359002305) (lf 14295127719955) (lf 14295127719955)) (node (lf 4094009381) (lf 119858847760436) (lf 4094009381) (lf 4094009381)) (lf 56630687899719) (lf 9371954918371161194702)) (node (node (lf 101715631349909) (lf 3211569) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638307581975) (lf 16107864176) (lf 34638307581975) (lf 34638307581975)) (lf 981897982156300482) (lf 57731273498697)) (node (node (lf 1318945) (lf 15033171973) (lf 1318945) (lf 1318945)) (lf 104466155389082) (lf 121510599237781) (lf 130307900350637))) (node (node (node (lf 7379382255801213173892) (lf 1876149) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2066251531580122365960) (lf 15436226662) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 292768064398032928) (lf 139103053766869)) (node (node (lf 117108525703317) (lf 9482770506747171569856) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 126456051843126) (lf 3288719399) (lf 3288719399)) (lf 127008023109831) (lf 436900846807679008)) (node (node (lf 102814874558611) (lf 3162439) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772813337) (lf 131956025983066) (lf 31339772813337) (lf 31339772813337)) (lf 15906513101) (lf 132506789404901)) (node (node (lf 123708011454621) (lf 1187847) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187757) (lf 122609976533143) (lf 69826572574799))) (node (node (node (lf 1679517) (lf 745531) (lf 1679517) (lf 1679517)) (node (lf 128104984289445) (lf 14228324376) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933327044768) (lf 53332690034775)) (node (node (lf 87421443301523) (lf 3260685) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 136351925076026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 110514274869385) (lf 9445746397716005126304)) (node (node (lf 6241624093) (lf 3309935) (lf 6241624093) (lf 6241624093)) (node (lf 66524279021593) (lf 139653278580836) (lf 66524279021593) (lf 66524279021593)) (lf 16040730831) (lf 132506789159081)) (node (node (lf 55528894275619) (lf 13422878792) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401632412) (lf 66526963769369) (lf 140203773485287)))) (node (node (node (node (lf 1597587) (lf 508967238012370992) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 16912539772) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405487) (lf 9150593986187843141784)) (node (node (lf 1187857) (lf 141304358887615) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 126455112319016) (lf 102816082649251) (lf 102816082649251)) (lf 117111747322053) (lf 123710025162959)) (node (node (lf 3246879176145877778440) (lf 3195173) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 8855301943827497287824) (lf 126457259802696) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1663051) (lf 131407277777063)) (node (node (lf 3468267126628559306774) (lf 12482723845) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 9150449853405433495704) (lf 132505178595529) (lf 68727060930637))) (node (node (node (lf 581639) (lf 8892402629997261095088) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 13422960712) (lf 100617059360931) (lf 100617059360931)) (lf 9371810785588751483038) (lf 53332555817037)) (node (node (lf 84672462880915) (lf 141304358904033) (lf 84672462880915) (lf 84672462880915)) (node (lf 11611234469) (lf 15704948788) (lf 11611234469) (lf 11611234469)) (lf 56630687948871) (lf 9371954918370892693662)) (node (node (lf 6789122479188201341064) (lf 3326257) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 279253966913847318) (lf 119861129461846) (lf 279253966913847318) (lf 279253966913847318)) (lf 5436448837) (lf 66527500755017)) (node (node (lf 53328528777241) (lf 15435874309) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504349) (lf 121510330671253) (lf 132507057823949))) (node (node (node (lf 630801) (lf 66527500640313) (lf 630801) (lf 630801)) (node (lf 3837174995301750325256) (lf 16107315312) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691323553) (lf 123709890928845)) (node (node (lf 7822230220957885309060) (lf 3187075) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449468967) (lf 138550679928886) (lf 7449468967) (lf 7449468967)) (lf 8486466157489772093574) (lf 123710025212065)) (node (node (lf 120407194820755) (lf 3178833) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524816023607) (lf 125359358771296) (lf 66524816023607) (lf 66524816023607)) (lf 8707854109071898132676) (lf 136905372803303)) (node (node (lf 8265006124671624773776) (lf 10201653272) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103916399665309) (lf 118761685827734) (lf 13503584177088541540398))) (node (node (node (lf 385041) (lf 8389369917) (lf 385041) (lf 385041)) (node (lf 128104984289417) (lf 125354526933016) (lf 128104984289417) (lf 128104984289417)) (lf 40686628405315) (lf 53332690001999)) (node (node (lf 118208171548823) (lf 3211535) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446953) (lf 14228652096) (lf 62126769446953) (lf 62126769446953)) (lf 128107668906183) (lf 59930162274341)) (node (node (lf 14832345243) (lf 3219847) (lf 14832345243) (lf 14832345243)) (node (lf 136901614297269) (lf 138553901154406) (lf 136901614297269) (lf 136901614297269)) (lf 14966972615) (lf 9150634525732254580904)) (node (node (lf 55528894341157) (lf 14362402902) (lf 55528894341157) (lf 55528894341157)) (lf 35738356244535) (lf 119311441764505) (lf 140203773485231)))) (node (node (node (node (lf 73733) (lf 132507192074449) (lf 73733) (lf 73733)) (node (lf 56628003266595) (lf 10201735192) (lf 56628003266595) (lf 56628003266595)) (lf 106115691372703) (lf 6241869899)) (node (node (lf 663569) (lf 140754603065534) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 138549740404776) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412634141899923931268) (lf 140202833862815)) (node (node (lf 101715094462613) (lf 3211559) (lf 101715094462613) (lf 101715094462613)) (node (lf 32989107363876) (lf 138551887888456) (lf 32989107363876) (lf 32989107363876)) (lf 129206509478091) (lf 130857454854310)) (node (node (lf 14966595743) (lf 13422362629) (lf 14966595743) (lf 14966595743)) (lf 105016045559979) (lf 132506252353741) (lf 13429788193594314162220))) (node (node (node (lf 1630343) (lf 2072825) (lf 1630343) (lf 1630343)) (node (lf 6715398561535624495238) (lf 14362484822) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356260913) (lf 68725987057693)) (node (node (lf 29139004497941) (lf 141304224686305) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685025453) (lf 139650057355316) (lf 12685025453) (lf 12685025453)) (lf 118210990497987) (lf 53332690051105)) (node (node (lf 7969822190145161576584) (lf 3277119) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104465954168998) (lf 15705227350) (lf 104465954168998) (lf 104465954168998)) (lf 7315497029) (lf 62129454227529)) (node (node (lf 87046201075363972919820304) (lf 16107044869) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723839311925) (lf 1761367) (lf 9298240007368016167116))) (node (node (node (lf 9887797121271134814212) (lf 16711884985) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402149) (lf 16912621692) (lf 128104447402149) (lf 128104447402149)) (lf 141300197728433) (lf 139103322218653)) (node (node (lf 30238650343447) (lf 3350935) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819243183) (lf 14228602938) (lf 12819243183) (lf 12819243183)) (lf 44535120437257) (lf 123710025113761)) (node (node (lf 981871590655615122) (lf 3277149) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953542169) (lf 136354475212896) (lf 35737953542169) (lf 35737953542169)) (lf 7449747535) (lf 136904835915945)) (node (node (lf 2885984291) (lf 12080701492) (lf 2885984291) (lf 2885984291)) (lf 106115557138605) (lf 53332287348809) (lf 140203907735787))) (node (node (node (lf 647215) (lf 17249050813) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 138548666662936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 111063963566275) (lf 69825498701855)) (node (node (lf 118209782145171) (lf 3326223) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751783085) (lf 125357211287616) (lf 106114751783085) (lf 106114751783085)) (lf 114912455598217) (lf 486445941139210276)) (node (node (lf 12684861589) (lf 1106053) (lf 12684861589) (lf 12684861589)) (node (lf 101717107875993) (lf 16913350780) (lf 101717107875993) (lf 101717107875993)) (lf 1712209) (lf 130307900137643)) (node (node (lf 99517145063587) (lf 15033491552) (lf 99517145063587) (lf 99517145063587)) (lf 35738356211759) (lf 136903762043081) (lf 9372026984762366017710))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30ea64bc2e901293256253870c99271a3c2ea4c918f7a01ca647cc331385323634c88a0991721444c74c89925a24364ba890c990f06ac21c4c858d4618ba641c6ab012932063c8872b0df531fe296863098fb0d0422e83a898f70c3c2374c7990d221944cb842b139531d663a809498ef212c6224c758d3a22b444e87f5137531ce3508c718a5618ca637c98112f6106c2118425132e025443486ab138e26ec4578bcf113931b61e983a898d70de41a24c698fca227a633c9b718cb08d41a14c6388362eea630c3710681317e1bc8421068931762f986990ba9316e011801f04a9316635285da98af263c62ac8511345314e187847098a314b43194c4f8c8a18ba620cc41135d0f961f28072989b0dcc1a14c4b987226ca624c4a70bad310662089a2988f30b44c74c458646263a621c86d139531062f985d50d321a3c61fc9cb10d626aa61ecc391877213c4d94c39804a008c37e4c378d46176a61ac4ad0e1930ce42189a2924325cc4904c318102156404a4c2f8eb21f943924c2d804600841914c2b898e307a614c49b0a29309e25b85c30aca1c32612c4c70e45308e47c895392e6254a610c4af09c51a0634084b70b85307e2fa85d6983b1f9441d4c1b917617e434c86f098330ee418f4c17869a0c8a60ac7970f32017a605c5791815304e3fd85790129304614e878c981f1f9c04a4c0d8fba1e32605c2ed01293026458889c980f054c0ad8159180e006c148829700e6147404a4c0782a60564290852700e60a3404a4c058a5a0a7400d43d987b22d6a601c5490c61300610e870e97ff10bc216809497fb1fac5fdc8ab11392fe607480e717612fde0a583a887b30f645934bf1885e1ab445343d987b221245b04b1381720c8a1eccb1307b20a6c14e8295148e27fc4d8886510ce2d8c5a3852d0a56149400d809500e62fc40ad842f03060ea25fac3a917e706ac3174bf196260f6414d829d148e27fc4d8886510ce2d8c5a3852d17ce006c5f7c15b0c5d2fae20c83a897bb038c1994b5d843a0cc2589c3d905360a5452389ff13622d745898b6310ca21ac5b08b4702b2054c04a8bc100e61e0c329857b0c552c4e5ae83d905360a5452389ff13622c4c5b08867168e05640a98be7179e01cc3158bd98aaa1e0a589c3d916ba0e945898bd9113d2c4e1ec8b5d053a0a5452389ff13621f1c5e787df0fde052c0aa81a503422d64423883f00e6006c5c9870d094e11fc2ed848b167212bc5894b5d93fe291c5ee8b5d0c662d1c4358b6310ce2fac5b04bed8bba17445c74beb875210bc5e7889d17b321ec3c14b5d97ba0f6414d829d052a291c4ff89b117b22d1c435886716c62d845f487830f1e1eac3d28b5716ba2fac1fa81ab0856106c04a8acb15fa15dc355884b107e2ce45588b5f06961cf419986f901b2038c2408a7508fe006c5e080c3016d2fae5ee83a897d3226c1d44bd9948e27fc4d8863117ce2d8c4328b6117b219540394bdd87b20a6c52389ff07462f745b18be516c2219c5a3863317cf1aa4353809497cb21245934be391562f7e3ef889e97bb0f641d18295148e26c4432886b16c22d1c1ee807317b3194c3184bd18ca601ca1ecc3d9075a27fc5238bd116c62f645e7878d0f0a0f644d88bd516c2219c5a3852b012a2f6e21683ae97b32f445b183d9085e0eba5eac3dd17812f461ec8a47136221945b08bd5075a21945b083dd17a12f563c58bc107ba0eb21ecca4713fe26c45ea817507b205645e48bcf16c621945e88b6117821e2a5e4c7850f1a0b1c2a4807287b32f540ba8a4713622d1c1ec886717912f5652389b117b2056c0a78b47074e219c5ea8b6117821e125ecca4713fe26c45ec815902a60e9c5ea87850f1a2f042958b61012a21945ed4bd997be2d7c4d889ff168e21ac4338b6316c22f7400d83a707ea2f54215841b0f0a2b2c57e878f0f4a1eac1ab8b5d16ae1cf41988bd90df52f765f183a717aa2f743c64be3968e21ac5b1842f074d2f7e4d889ff148e0e9c0d18bd50f0a1e342a48bdd00362f7c0a9852b00e602541628be185d207a25efcb4710ce20fc5b04bdd948e27fc2968529168e02544358bdb885a2d8a5eac1a3148e27fc4d882ed012a1fd42ba8b630f1621944358b61168e054c5e043d9968e219c5b0886b16c61e2c52389ff13620ec41d0817507a60f6c1ec8afd00e62ac4291851f17aa05540d2801b0f0a1f1c3ef87ef16ba2d645ed8b5f115222825edc3610e661c3c18f8bd9842a2f5e0f581e897ab2d1c4358b63148e27fc04a8bd38fee1e125e8ca47136221944358b61168e0f6c2928072979f1fdc3fa8094979b23dc5e5c05f11b7236c4754bc997822d8246ac8d5000d2f1e296878a978b001c02f88d512ea23a25e1c73d0df52f063d987b100e52efe2958bbd8d4e18aa5ddc3cd07512ee626385d0976f12f45dac52708fd2ece43e88a0976308841118baf800e020446c897711ed2eb647b8080975703645d4c0b9016d2e9e23d8782974b144c288854b0b4d2e8e11880950142028c50f8ba186fe04fa5cfc0f90bad2e7611a872297372ad43998ab895870d845614b9996561ccc5974b0f97322ce42f58b0e973317842f28b12972f2e54561836115452e561a88357154d2e4e5c98b6b16ea1cac5c14b9397262d943998b6897271cb439e8b7297232cec2f08b56971f2cc459185e1164d) (q (ReplayFast.packedGroup 6 0x20e2682c2f71025340e3e3870c87030294050838107cd3406327862a99ff1f1c44e4cc5814a02841a4835b198933f6298863299f7163440c4cf9895e1c4267bc0a5014208d413d4cf58f8e1c3a679c4870df133c624184a909c533be1fb833299db08743884ceb836a02fc08948d992ee2362674c1b9179b2f340404ce781c6171a672c0a7014a019403187e5183a1f0c41b4ce3855e0aa42284ce181c60cd266fc58d102133760d98401089d326605280a306c20d4464c8a3299b702fc1904cd983761b3a66bc3b30895335610a870e99a70d84668c3b3063d307605380a511563072665c7610e393326474805e998f106c2364cc5850608d45154cc1884232fe11a8c5a91af1d841b78a2291ab235c46a4cbd895e170a64ccc77145531e639e8a5698ef1084237495592ea25521f6c47b0a8a128a1f5c3ed00da0faa637c37907cf08d414143e587ce0f92633c2390e3d316e1bc833e98af2dac403873f1726131c58e4c55899e316a622c55500e6197c3e14c3f8aa2128a61dc7e9107530ce0318065014e1f0c41e4a8b95162c5c3a38a9695171cbc3988a8a97a319545e84c2d8aea15a441d4c0f884622963f688a4935f1fac2cb883a93371084450498b8712074409f445b81b226bc4cd8c8f08b6262c62b8365131e0d644c98cab13960d24653886d132d2e8e262871c937f17dc2eb49af88b6262c6478c55131e0dac011802118de268a4d3c7e9181d267e3ac871e88b7036462b8349191e31544c783511326116c4cf89af134e179465e49af864a261c4d785f7134526be647832501b226044bd89af18aa263c4df8c5706c20d444cd89930bae17542bb869b18ee02524d7cc8f1746263c4d7845b133e17ac4df80d90bae129c61683511866319a5d1c9af191e116c4cf85eb01b230ea4dfc325130e0d241c38c4688b70c944c38cc713460c944c3804b01b233044c78cc9027e008c010845b197e0744637899a88b726fc64c80d91982263c6648325130e012c09e80c7191e30b41a889931746123422d8510974725ec00e8ba288b733044c78c8f187e269c22d8cc9137e26bc2f08325130e012c06c813f18f2266c0d78cc518721b3c4d9857f185126fe192898701b2012c660898f199204f40638c8f12f600743948cd106a2264c4df8511091a2e8e63a801a937f33044c78c8f19a20d444c98325130e012c06c8cc9027e31e44cd81c50e5225ec66589b70e6631144df856b061e2e8c1414cd19982311a665c98112f6131404a823305060b8438f4c79991e0d846164c3f9982263c19289870096323c06c898112f61804665813f0bae1754261819f012a30fc4cd8c79199f0d446164c3f9302036419289870c02012c665813f027a05e42ea819f087a075c6498699187d33361758282999733044c78cc9804600841a4832299830c944c38cc1198f18244d14cc1864a261c1c3804b01b23302662c66d130225ec0e281d1135e19e44e5889d18162282660c13d01a2268a64cc7691895322e115828088b7116c4d14c75845a0d0a61dc5d7133e129c660899f0e8630ea619c7371981116e62b8c8f193231d462b8349191e0c944c380d91916269c22d8609133e21444c783511866319e633899299871ca43914cc1804a007c271445b991e322c4d38c7518ae0d2406c8851131e0d444c9845b133e32f66198c6688b7315c647885108b6263a645cc8b01b20c944c385f70bae129c63a8c8f004a007c660899f09c61d0c65e4cc198ae323c22dc35113260d844cd8349064a261c06c804b027e116c1a04c759346177462b8c8f064a261c63a89a70bc217944d7899f197e012c64c4cbf8692323c192898701b204fc09e81d101a2266c1b0898e98eb315c6478c751933262c1b28c8a98eb03642ee85d70baa15dc62b8349191e0c944c3898112f631d4370869b02760254068898f06c20d444cd8c79932631de20e8ba3068931d606c85dd0bae17542bb8c570692323c1928987130225ec00e89af0bd6267c25f804b027e04f40bc819f01a2031c0eb8095131e006c22d822b06a20d144c94c5b8fce1c72622c7290e5a145424d89b2988708543934c41894e1c9a61ec215066130ce012801f0e6e30824e1c7df18110c9606c8c331386310c0718993064a0dbc1b3898b131e30f462643259886038c4c98c331386310406c80230042311463b89cb021a26044bd8021003e0c944cd8119134606ec4d78c5b18f210cc2188c75138d31de011802110ca31dc4e34c6191f625b449f4325884231844c780230042007c1928119076206bc1a0834706f208544c5824f04aa0bc43a58c9908d932f642689b2997712bc3864c6f864a0efc42489c698b726044bd801d06820d1c1b982151316013462d874b0e9a1d1439489bf133e26cc30285a11851310e61989c301b2269c62b834906ce0d6c1b6898f1326266c6538c61132e31bc6214c57804600841918c56993322e44df4c3d846a26dc64c8c3c99731f9444e4c53870631ea47fc38318a5237e04088df11fd32de227880d0d9d32d62c686ce9967056c3194ca18cda1b3a620cca101b2269c61989c30bde3102658c15b075d1ede3db8072995f0efc2254cad8cfa224a648c7bb192132ae2108c6099531f243864ca7882a0d02652c2350e3d328e21583a8994317a46474c9f8d5632763fc889c9937131c38e4c998e5a) (ReplayFast.packedGroup 6 0x2cac67c87371b0e2c3267cc379067e08d459582151b0e33e45864d8786f2329c19f8d870f8e08d459587c9165e0c3c06c876f1bc2377c5934de19192168441d4ddf8cf217126ecc3cd1776119c1d381a102e20a5404a8dd700e61e9c3c14d8786f20cfc11a8b2b194e03646ec872917321cb439b830f16522c342e28a3b134a19e46c38b27039e23242d08ddd8f6e20f26edc48f0a21376666a833e9baf147c294807300360f440a783a89b0f28ec4d2866d0cf21a0c5938b25119211ac1e883cf00e6167c32386ee91d30ebc1d3817517911f061a4835115560f3423347b9951a08cc59582e305d61ee459a87c90f811ee6546823316560b8c17582150f822cb43dc8cf916451ee617582e90f72229a3e0c8110f1e1e1459647b98d322c9c2f587490b1a1f1c4f98a3b0d5a1aac04a82e9113e0b8c16586a3164a19b451c89a313e234cc367863b0c7218dc59988af15ee06cc0dd87b900be23a4475897512ee23d447180810ac613940228d870f091ee617a88190f1e1e123dbc7b90f6d1efe3df80710f81375641f8b329ba727cc51d887910ce21a431a8b2515be2cb43178159179d374617c8dcf810235ec4964dcd95ee22bc59988b9165e1f1c5868a3913e21ca46e68a8d0ec21da45958b290f221bec37c870d1022204c23a855b05520be425c892d129f25d44a74dcd843a372e5958dc98fde2cb26e3c7c90e1d371645e88b51b872ccc6e0c865166936fe11a833e9b7b1d046824dbb84760d1a6dcc4c50e4536de25785c89b6b038c2e44db381c6179c2e34db189a215ac2bc88369b5f10a4605465d8cba197c0394dad8cee1b3c6d5c55b0b8536a622e8453067d369e0d584369b4b1cb43884da3883e03d41a04da18a9e168a6cfc3f70661325e01e8c969b3b1fb46cdc42d113d366618287ed10752ffe04a8bff0d5a22826caca13012936463ef8b2c9af725d447a4d6b88f614c26b4c7e514ad357e5278d9114c6357c6b48d810da635ac6bd8d949b2f0d5c1994d9594be294c43487ef145e364e453889d0836234a6b5ca4f1b22298c6b48a5f1b02296c36980a30142018403287e5114e22741fa88b7117219ac5198869145e10ac51588510b7216b41ab8a27077e0c842258333021e35aa6c8cd6910ca297a075c08101d623ec4b6890a9b1f03642e34d8d88560d1a6c5c8a91139362610a87109b0f1e3c6c2c2f71031360e39586f89b03210c51d4d7f8e6234a25dcc5f5177135f66af8d7b8c8a28ea6bcc351066535de06c85da99fb005c05a8cfc9aeb1fbc44e4d73944e35c64288a3a9adf02d41d44d699abe193c51d4d6187ea113a6afc6d3014e028c03080651486357c6b486630cd235844358a62997322ac65c4d69909235a26b6c72b1951348e2ef8d229ad7036409c8a1e9ab3029c052878f1ab220da6b4ca431acf219c52f4d418086095268ecd411a3a28aa6b2c7290e9228dc614c0a7014230a26b1c5df095e16342704d61915a1bc26afc5ad147535761998bf9066123e647c80809ab712bc2e34d598fba294a68bc0a7014a1ca468b4d4b8fde294a662c36f198a288a6a4c8af133534f600b815b19f934ee06c83329a7314b45294d378f221be2655c7810a611b4e51d86d31a791b5606c85c88da7352c52f8d3b1a72020c4e98d5914661b543698d37145632ac08280b51a9134de51d8d39147e356451986d51a6e1b4c50f8d518cda342a6a4c42117763552369c6d51ab228cc6a88a57147619b431a80a3014203441c281410da618246a44d37814602842ee85e9143e03441c281408dab34e451f8d37148e178436a4d379a96297c51d864510ce290a36acd59146634ec31a8d4b0daa34e451f8d5114ae19b40438083148e1ac469986cb0c4a28dc6ad8a2b1a7228fc51d866d014e028c05085c50b86342c06c84a7143e182469b81389ab7297c5138869145e356c1bd8a1f19460ec42e2810f0641356e21080a50146018c030846f1ab6119a36aca271ab228cc6a58d39147e34ec33680a50146021c041806300c20d241a88c9914561b5444c8a470d62119c2f086251ab70fc46848c7c9ab318d46a58a5f1aa2295c51d8d5b1ab221e26adc7911a8d35466a58d3b1a7228ec04380831aa21b5444c88b90d62189452f806300c221441f983a91aa9354e215889e9aa318d451d8d3b1a96354c5198a5f1aa235661df8d5790a2289a6a9ca5f1aa6106c6aac869145d354e52f80a5014611b41d88d51814e029443c8d4f8f1e20e46a6c7df14a5352e69c8a3b010e020c32786590d6135265238d33146d351e4268a4a9a8b20143c14d4387ea0ec42334d41814602841a4835106b6289c50f85f701a2050269ccd391a7734ec52f8d3f90ca298a69ec84314b534ee51d80870106193c32c86b49a7328ec03280610d321a8c42486669a6f16dc2864d3587ea0cc2699c58d0bd61b22698c4a71a0534be4098d2d8f8e227a683c8ab1a0d34462f78d10872f0e4406883969a5707d437d4d2983ea1bf2693c757107534963c786f89847308c0404d238b1a1b22690c1f5063d347e07c837b027d347605180a106920d9c50f8d1b81f204fa68cc4a70b85035e06b80b69a0f341c5294d17907620f43f287b5149e1cb45254d1583ea0c8a689c2f704ad34460dd86ca9a1f20fc52d4d0d908a296a685c0e30b89342606c85c49a0f029c05287df0f4a))) (q (ReplayFast.packedGroup 6 0x11a423582f10612204c3c7888b0cba38d66ff83a89c63227c450857b0d5a1a645ff830308d211bc1e881d49c5b1dc42ff8862980b24c43c38b231b8a30147188b351c32371c6548215094e38b45948a3b04fa07ac37d8791166638ce1e988c31bb538c659489f3147622e44578b2f16661e4470d8e2f85e20c0c40987c719072fc464188a6980b28ec3b78b2f180a2cd465484a70bae17e446583d31bb638b61818e2b8bb6389e4f98a3b1c4e21ac04a86a5164938a614e83a69c4f1a844358b249c3b15ec04a4c058ede2cbc59488af1666301470dc8af117628ec6ed8e0d879a214a6edc3a91bfe119a602c79105e2204c3e38e0c92632ca43c38b23134a1804025813f038a24c470d8b331c3a2c8c6028e0b166924c6300804b027e33e438389f308ca1184498876f05060a140f18247174b0b8c1d349318c02012c09f846519f22b1421e8a3913462cbc5d28b350f92136c1248e070f261e546e38ca9042a088c253827b03d61bf42408475091214344a5857f12e6205c49882f8974b04fc0e288af1c162cca589c0b307511e1e67c8ac5164627cc51d89a501b21e1c4278aab174a2cd44208b3116260d4419a82151bb63882712c8eb122e30540fd80bf0645388e1d88e1f83d60c7a6edc76901ee180402580f305060a041818201012a006c2618dda96271da467c8ac5109e2aac06c8b1314de0d3c19a82151bca27cc70a4b13909e2aac3b48601009621045988351066a0854141828108ca07ac5898140974b1da44f98a3b174a227c45086ad0d321aac5ff830305d611a4237828307a2048c0ea4ba599f22b144278aab0ed203644f988b5117622e45988351066a08545d28de51c2b35bc0818e1183420ea26f2c3b108be38525d2c9f3147603dc300804b1bca1aac2e78ba48f0f33e44f98b291c222cd43c38e1f1c43380c1e9846b1ade066c0814e1f8f0e2ca47088b351646269407b804b1c362ccc6028e1d965e0c3c3b78469050a0a0c1e683cf03c6084270dc04b0c0227cc51d89a507a611a423583030612072c04a80730986164c286848b187e154c4454c058f921e447034787965238445918787180938665978e179182380a70ac31f1c2707ac13e4c05966a380c1e98cf91ade21ac59289f302061a940d08c0507551e1e67c8707164627cc4d28601009603cc7098b2f061e1dbc142828303c6006c12384bf05c60bac288851307da209c3c38b2c980b27cc51d89a510d62cb4592829517a230143154e139652384459a8b230c0203dc4f98a3b134a370459983d310f60e9c5968ca9053a0a6c14a84a7012a17442bd8dd70f05384659189f3147638446f1c89f11421ab46f14e1199f22b1459184db087a22e44578b2f16661e4437d81eb1c1e1f1c409870f05e20b3c10a8dcd04f9383e4578b331c1b2fc47054e078df6204c38781eb1c0d382e4f98a3b10ce2cb45928bcf1c131a8c4534e0785e2381610a827a9c0721945994e018b42073c6ee4dff833205c40ea4dfb80960744306813e9bef2cc459185dd171e17a4537804b131537ce37c8811090237b62bf850c99f30de451d833f046a2cac67c8b311bf637b43948df71082218c594872f0e562c34597860b0c1e0c3c6f94df79bda0de419f8235165633e46fe8b309bdb37ec1bc8ca719f22cc451d89f3067e08b44d28dc51bee21046f68b2f0eda0c3c4318469024e21140bd83cf03aa0844305804f050937b61bc8ca7067e085411a8b2b19f22cc451d89f3046237b46e38b349bf70de46538cf916620cfc11a8b2b033637dc6fe846f061e37ea6fec8c51bf72cbc6fcc72b1be937de1bc8ca719f22cc451d89f3067e08c46f68b35046a2cac6e2846f08d60bc41878b2f07a61f24599884116521e444094df590822ca26f9c46f08d205ec0ea45e78bba178c2f38b27161a231c3b888629bdb22d46f44dd98f921cac3874cf986f20cfc1168231194e27cc51d89a510aa33e42ee8dd916462e3c2f285e9161a29bc078804b1b46074400d8141012a12f42ca851304ca119c6f5c3cd07a203526ecc5dd13e628ec4d280f9020203fc5378095003617bc2648b270d2e174267cccf916460de419f8235165608546f68b0d0e6e33d41bc833f042a08d45958ca7020227cc51d8231012a37ac59a88550e1e27cc4d28379067e08b465380ff003628ec1188101012a08d459587c9165e2cb418785291bb21e0c3d187a510a537b667c8b2313e628ec1bc833f0462329c0808095134a08b407f801b099208d45958ded0e522e64396830f1652123c23f8c2d0a4e22e45928df190d62cd26f6c379067e08d459589f319f22c8c51d8231194e040404a8855042a37ac59a870f0f8e37b26f7c52908fd37b64f98a3b06f20cfc1188ca7020202544d2822d046a2cac3e48b2f165a0c3c3b785971bb220ec41b88c10f46214a6f5c9f314761aac6f24de9913e22842bd81a9012933e667c8b3506f20cfc11a8b2b042a329c06c8de9161a1cdc2578db70cda229c3e387129bd333e459a8379067e08d41188ca713e628ec6f48729173222e4187846f135e066c04a4de999f22cd41bc833f046a2cac1168231042a329c06c89f3147626946c381a1035203ec65183af114e006c1e883cf0f8e01cc15087130a46122c6f3c4a708fd361e4f98a3b1b0e37964538de3979e2cb26c3c66d0b8933e61bc833f046a) (q (ReplayFast.packedGroup 6 0x2aac7108b3106a20c7c0f5828504f61d843b7821516562cbc19a8dc7066203a47204e218ee2392a589c1e504211f0602581368f0f06bc23342778f0e33e456284eb0f820c3c181846508be09dc59488411c422cd45898a6f01c63014717c8c31b852c4e4278aab19f22b1459883511bf62c4a710ccf9158a13ac3c387c104ee2ca4181830908be210459885bf1bee213c5558351061e2cbc23282f1087a0e6c51c89a313e2223445788bb16662c9c5898a6f0c26038c19a833305aa377c70381b70362104449d894112ee259447588fd182a0204409855f1031377e10a888d0ed20e6c51c89f1050208047108b2b0e3e1fbc6ef4e219c32205c386857f094e144a70cce3f0e1606542e44b1395561da44f98a3b134a012c09b80b9064607ac1408e11048e2c4c00b848f09820354287871d00de15bc2d34e1183ce0e9a6efc2a1074d09de3e0830f165e0c0c1788cf9158a13ac6e2827714de038c7088c7f9bbe2cd213bc4eb0f0e1f0413b8dc50b7e37dc1878b2f08be1194184830305e227cc51d89a5009637ec09b8b271c222cd44658b2d1c3208546e38b2b045e2c4c260871d0fe221ac04a8b2517a2056463f4b139626006a70cce11166a19e470c8b2b1a321c8a13bc7c1061e2cbc18182f10f0e33e456284eb0ec21dc413b8b2b1c322c9c45d8dfb166a29bc0718e209c3333e45628e11166a19e471087c91b8e0cbc4494e1193e628ec4578b330f22204c3e388a719cf2f9c5d2c86716491f0667c8ac509d62e943b4884f1556339c1d8846110821f026f2ce1f0509339e67c8ac5174a213c55587690f0e13ac2df8a39134628ec4d28467035e21045988df706a2381c142828303d6082410a831f06460cd40b580e301ce29bc06081cb120a01cc4b9853511da017c1e28e2e8e4b1c945954ba599f22b142758b29174a339c1d883cd07a611845558b331c221f0659887c1063e37940f58215050a0cd402580e314dd384645a8dc099cf2ca45d2878719f22b1427585bf08ce06bc6738b311bee381c142828303d6384459a8e19042a371c59582331c9a29bc719c0e31c6539364f98a3b038a02542628b2d0fe21c72708c8b9115e2cbc5998ddb8f221bea673cb29174a28ec4d288c71c96376a5d2c78719f22b1427585bf09b628e44d18a3b134a1d843b8876f16562cc46fb8b2f174a0ec41e683d307a211841e78aab16661f04039879106420c7c29a86f910f207dc0b6805f11de23b44b68973120e252c2448005096a339c0604ba599f22b142758771166216fc3c38df70ede2cbc3b08b2b1472268c4f88467035e381c5d28b351952371c25b84b517f238825d2c467035e22bc45d8b33174a2c9a703c041009629bc071835b022d2e963c886fb03d627cc51d827b1c0e1f1c453866d0d9618e45928ba517cd1e1e67c84eb0b7e27cc3c3845f1c211e1e67c8ac50f0e213c555876901b213ac2df89f310822cc41a88335042a0a0c6f2804b08ce066c08447878f0e117c4f984eb0b7e33e4708cd6f1c22042a3c3c787166a27cc67c84eb0b7e39347014deb816237aa726c3d308ce35bc0cd810a9c97012c1428283108a392a2f3c9a50bce2114537804b050a0a0c725c1e304220b0c15b83a68f0f2ca43c380d919f22b1445a88b9115e2cc45978b330f221bec0f5827d050a08540258a6f1c670d6c19a4e2b8fde229a710c7c9180a230c703879116651e1e7108787166938863b880d909d6377e6028d879186380a602c5bf164e2e3c6ef47878ee21dbc5978761165633e427585bf13e622bc45d8b33171e1e443c3804b020e04246b781a90762374c453478781b2381c3e388a70352361a275ccf9158a27cc51d8b2309d62cac26387610f0e213c420872315562cc410a823306a224c46028b35066a0364715493193e628ec19a80d91c991e1e4f98b2309d62cac263876114761e1c6028b351262175c2ed86010bf238841818e269c4311a423783d1033e0752498cb230f0e28ec4f984eb16561d846028b3519f2131c4d28931060638cc7104931898e1d84234846f12620f341e883cf0336040c0ea80150bf208442e8827d0d2e08cc04a478793e62c8c2758b2b098e28ec3c383031c9639362ed8e4d1c4e2cd2726c8951905392e3c3845f06062c8c2758b2b0ec2131c67c89f31c663852721c215066938ce4f98a3b0c02012c07b8513012a15b42e84787964613ac59589f314761e1c59a89311c0628ec7194e1b8fba2cb2498c761098e180402582830a2608cc2eb85d101ee15b404a4787964613ac59589f3147622d470d8761098e180402582830466320c44a85d089d72c8c4f98a3b0f0e24c43b484eb180a3922718c8651c5f211c5994ccd84421c3a602c89f114238c4355804b17fe0c0c66644eb980a39241878b2f08ca0c0c3b489f314762694717878f165a320c44a8bcf0bb617540d68155097e13ac00d82010e0930163b4884f155633e4562884116620d446028e431c93211c6e14e478b361baa722c29b1659390e537876910822cc467c8ac5109e2aac1a8843d073628e44f88a3b111a22e445d8b2f1bb6379410a83350662037c720c70f1c7f1f2c3e68c61810231842084c058c02012c09e813f0172119419181eb050924c659189f3147624c46028e31166a38dc71ecb2f061e38ee2348e3987a6380a71bca3b134a1f244328b3307a6) (ReplayFast.packedGroup 6 0x1e5c1788b2d16521fbc5e7884f16562aac66683511aa20ec418f832103f6246c4b288f100be18fc0b286d09aa3119c0e2819b0c321752681c66d0d4634cc47bc639164923d641a854f1075035e41f8b331b82371406b8b2304da22f458648c7833e11ba45ec89f1b9612bc681889e8b9b013c1d78b130509035e06b840d966a20fc70140d781ae27cc51d8de281af035c1368b0d118a22f44638b2f16662c9c2c6840c881f085406c8334881b37d413bc7911021035e1c58a3b134a1f1c6e280d7165e1db4187883508d220ec1e883cf0a9e01ca06bc7c7113e2cd41c589f3147626943e48b2b165a1d7c43188450e3a1c7c2fd86030b9a23a4266822f1bee0e8c00d83d101ad09b6136838b16620e245378383155633e45628277049210f426d834911ee2cd46a880e30bd20ccc4f889a31472103420788f50bd2171247ac6790d0e020447d88f512da25d448988e10092045408b80bf037d374e51d8bf69aa333e4562826d07162cc41c48a6f04ee23dc59a8e3914de23dc6a88b349b8f38c45944d51964621946978b3298ff1a3c2e848f791ee17a449848d991b2001a5fbce3508d924c66a888a091ef27cc51d8de3164509de67c8ac504da0e2c1c48a6f11ee038c63f826d069233e4562838b16620e0c555838914de23dc0718333066a17a413b8b29087a0e6c45c88af11762cbc5998b271262038c19a821516521da45fb8b2b1b921c7a5fbc0e306660cd416a85e904923334685888d1472268c336867b114e10446e3893b12ee374a498c8b9165e223410a8769087a28e44f887c71c32381247bc26d071229bc67c8ac507062aac231845d069209dc594876916462fdc1248931165623dc7248b289907374c17c8977125d1c4e19a871301b2129c2ec48f7887a22e445788bb165e2ccc47b8b2692631da42638723042a08cc49848f793e628e44d189f11476333438782150446320c44a8dc70f322cb45e781871ba625dc47b892f01020be42c288169ba71e647124dc79472268c6e94c8393e628ec6418c319c8a0bba5fbc725166a30c459787c713e628ec4d28b2d0f461e1414a8837053616742cb807317ee0252392c7c71c1d09de136834907162cc467c8ac507062aac1c48a6f049209dc6e385e901c60cd419982d50e4a31fc21e8a39134622e445788bb1bd62cbc5998b27112a1e446e9c8131022374c2c583c7078a37ce17c88db80be236c4974725842a038c3e38deb166a22442e484a70e161c926f5cd51114d371e6e38de5965e377e45c88c11b85373602f848911da252e4b9894a9b8f2c8c136845d0bce2cd46e18d2f90d62c944f98a3b134a2cb41d3829b052a389c5e8862b180e18ba618c7c70f92326c59545e7869233e45628383155610f41248a39134622bc45d8b33164e1e4470787c7112a374c4098811078e0f142c584eb80be23ac4bb892f05f209e616882cf066109de136834907162cc467c8ac5071229bc1cd87610ede09e45958b2f04ee17a40718335066613ac59a888f0b8913ae5378b310bd216fc21e8a3913e2223445788bb1c322ccc309870d0f22129c6f942778ede2cbc3b08b2b04da33e422e838913e62c8c13b8b351952129c2758e271c2a176a275cb2d05360e9a13bcb230ec22cac67c8ac509b610f44f98a3b04ee320c3e3870f0446373213bc8af16662c8c0478e0a84db37941878b2f06120bc467c8ac50bce371c537876904ee13ac51d89a510822cc4618826d1bd606bc23583d100e6126471c8705166a1e3c6974c3189b6092451c89f11346371c53784eb0bce09dc4208b310bd233e4562884f15560d3c0718769066a085414081eb063e0ec423581af022e0124470897511ea0ccc16a8de5061e2cbc184830305e210f44f98a3b1bbe2cd4602840f039230c26efca6f10822cc42f485bf1142377c36d86129bcb33e456285e7109e2aac6e38a6f069e13ac3b4827708d211bc1d881af1bca37ac4208b309bd717a47034de987620e9a6e3c9a504ee37ac593804b19f22b142f3884f15561da427585bf13e628ec4208b311b8e0d446fd8303061237a470e81cb038a01cc04a84990b26143c2538579113e2cd433c85c29c3b11ac3e083b101720c826fdc4691c460a124a4c977129137de71a846a9bd7012c6f58dfa9b8f012c4d28b8f1bd637da2f3cb2904ee33e456284eb147626947108a6f01c6179c178830f06060c245978e4d16620d6c6e38b2b0ec2390459a8c051c3a38de432881316661e3c1e9865d111538763e38e430e3d371e5378b310bd233e456289f31476371c71b8b35113e228434f8e1c9c9b0c3c59782f104ee20fc599879110ca34bc59a4e058e3e2caa2f3ccf9158a13ac7108a6f01c609dc234846f07620f340d78aab069e179c59885e9063e0cd470381eb1c09179e67c8ac514de11a41e68aab069e11bc0d783b101c61dc42f38de51c97010408b4e2184ee33e456284eb0b7e3884178830f06062cbc71f8de91bf637dc6e38b2b0ec2393423583cd07a6214a720cdc9113d371e5938a39134627c47208b351b8e32a425b84b517f23012720ca39134627c444f88a10f8e19b440b870f0e1a161425a8bf90b8937a613b8e3f009613ac4f98a3b134a03646f48b35180a37ae30681d1028237ac2354e3f8ee2183c4314e21809609dc67c8ac509d610f41cd8a3913e2269423483b1079a)))) (q (q (ReplayFast.packedGroup 6 0x2cc406b8b2f0e7a2ca44758847119523ae39a8dc90dc91ee602581408e6b035c3948a3b134a2cac39a87b907a20f3c03988eb16622e64396830f0b3a377459448eb8e5237e4597830f0b3a20f43d38b2c8f731cd459580d70e5228ec4d287b916622e64396830f165211b4700846907122fda3dcc38b1a5e11a239ac0d70e6a2cc46ef8b988e6b2cac6fe80d68dcb035c39487b911d62c3439a8b2b113e2cd43728b310e921d0c5978b29061e20d43da8e028dcb2c343948a3b071621044318b290e3a1cfc597830f106a20ec23786e50ad6368239ac0d70e5228ec4d287350e6e1cbc5978b3116520c3c41a838b0f6e0f4423448eb91d60f4c59987b918c123ae06b872913e628ec4d28c15061e23ac6964c158f72035c39489f314762694234838b166223ac60a4d2f861e34b659780d716562e643958c829a071dfc31847b981ae371459887b9161a1d246f24cf982b20ea23dcc7b9166a38e467c80d7134a27cc3948a3b11d71c7c11988ea99f31ee459a8dc51662035c70b8b988f7322e44578b2f0f722cca673c17108d532863a4873f190737d45984c61913e370260ac72916562e643968835165a1e8c5944be7851a0bba475c71f0e3a384445ec4c5098237aa3dcc80701ae1ca44f98a3b116a2cc45cc88a70e3e08cc67345e7908e2ca2136c1a50751035e2f38a3b134a035c1c4826d165e0c3c45e8b3307a611b45fb81cf182a2cb232fc7a70f5201ca136c26d161a035c1c48383155633e456283490f72179c1248a3b134a2f9c4328b3307a623ac5938b2d182a073c32f846d11160bc43c78812982b2f04445865d180f0a541d34be781ae0e243dc85e70f8e1f245958b2d117a2ccc5f3827504c21c7a5f3c3d3147626942368dd3039e2f043c2888b052a197206bc7b90bce38f45f38b270f72179c51d89a501ae301c17883091c6d301e3dc85e71c75035e6038aab17ce2c9c2f38a3b134a2cb406b8309117a2ccc1e9865d08d6222c0e78bc0917b21943dc40d78f721f245958cf9158a035c59883510bce09b423488bd07a62c8c6fd87551c19301e3dc8c0590ca212c5994be78f72179c5f38e3c97ff35ec0404be784da2c343dc85e70b1a2f9c40b82f11c752f9e06b8b3104da2c342f5858d0d761ee42f38a3b134a1f1c5968be705e20c2440c878f0f06219459983d3111611ac0be854717a2198a5f3c46f035e301a498c51f0f05246e15d82a08f732cd42f38cf9158a035c598826d161a1ee41c48a6f0be2246c5938c8d12622c8a5e7c6931141246e1368b0d166a1ee41c48a6f07062aac67c8ac50692179c69689f31476269402782490d7623ac597830f12362c8c0718335042a2fdc1d8831f03d609fc3ad8be6923722846ce86ab17fd23ae35d8a6f087a28e44d18a3b0b1a204440b82f1055a09e417c892f12ee23ac48d8b3307a62fda48dc72518291ee62f387b9164e27cc51d8b2d113e2f3c34f88a0917b27cc51d89a508d211bc1d881d1063e29bc02781eb01c6390c13d47b981ae2cc42f3826d161a17ac602878f0f722cbc187846f035e364445188390cda15fc36747b984da2c3406b8b310bce1ee41e98b330d76246c45e8b228f7311a423582f1061e06bc3dc8b2e980b09b458680d7166217ac2f38c05165e2f7c5964c058b1a33ec40882f10f8e11bc45181af19411ee62f5858d102e1b3c3e3866d11451e1e38583308bcf179c6f2471385b20b5c19845e799f22b1406b8787071229bc2f387131646361c0718c048e27179c06b878708ba361c3894725817e0f1c1904713911a201c69788ca8bcf035c598826d161a1e1c1c48a6f0be233e45628349087a0e6c51c89f1166a22ec593858d0bce2c8c0718333066a0b54389867b0cee3182389c6cf0b9206c42558c608bcf09b458688bb164e16343c3838901ae18644578b33166229bc67c8ac507062aac1a4843d049228e44d185e70e4a340c40b8811114e0ab459687ef16561c4c666822319051e1e06b826d161a1ee459a8de3164635446c38b310bca2cd44038b271196163433c83d3102e1b3c17887869aa31ee459a8d870f722cd459687c916561f1c06b8b3104da2c346f18b230bca354440389f31476269459388cb0b1a19e41e986cf035e119c178830910321e3c1d38783053a1c746eb8df69bc71ee459a8de316660f4c6974deb9bd602526fdc9f3147626943e387c916561c7438f84cf099a08cc117809500361a6c0e4815501fa06b26a8c0d7166209b458687b9166a378c59983d311862c9c2f5858d1aa2205c1788467035e1b3c33c8d2f1645354606b8b3104da2c342f5858d07a627cc51d89a50f8e1f245958b2d1aa22c8c33c86cf035e119c178830904ca20643c783a70f060a746eb87271bef11f42684d518f922cac59687c701ae2cc41368b0d0bd616344f98a3b134a301c0d78d5108cd37ae61883a8980f27cc51d89a50d9e1b4433686730c6a2c94315862f180e23a2478c05f12ca23c26f1c7b91b81372e34185c29aa30c0c1328727099e133404a88e907520a74618c15500351ee61368b0d115e22ec5998b2712362c8c3dc87c7165a1fbc5f3ccbb16551ee606b8b3104da2c342c6824913e628ec453866d1a6618e45928be706061ee4618491b99f22b1406b8b3104da2c3459385eb0b1a09244f98a39134628ec68188a70f8e204440b87910f32) (q (ReplayFast.packedGroup 6 0x2daa028c0a100a10d4e1a98a8506aa29921a9c36906a629a26eac79116cd374e00a82e3053e018c0074a75959a282c5514a7194e22ce42f48a74940f1b4c3268a069b93219c6e3c86915c5371615a878494e317842f78a709b73276c2f089ea9b6f257431c89da99431c7c39384f70ef131b65af8b410bc629f2589c029005a16f250dcab1155a178455d4a1780de0572509c03f007a1c9a507c78313e61f12105c1e50415282e0fa8c18940f188c32889f300e5280e1ae8d2093ff0fdc1a9844893f714b423f49f38f060aec3c6420b856e082a4f7c3f706a62d720f9c1f30df5006e4e0801a93d726a44f949e7934a27ba4f1c99d13d5277e4ca89e2939327244f349db9362277a4ebc9c513b5274e4e689d693a326f44e949ad934227424bdc99112f525de4c4897692eb26e44ba4973936a25ca4b6c98d12d925964cc896492bb26b44ae4985882a31b204ac985012925164c289449287260c4a14039804e00e2017c97d005d24de00e893693ef00ac589497f85b63282028c02700a10136013804c809f009c02740478132011a022c0990089012604c8048808f00c4023404580620112024c031009102564bf80948027004c04a401180220252007c00f0129006e507801a93e727dc00d49ef93e6006a4f5c9eb0035278e4f1801a93cf285c00d49df93fe006a4edca130035275e50d801a93a7282c00d49d193de006a4bdc9df003525de4eb801a92eb281c00d49739406006a4b6c9db003525964f3801a92bb27ec00d494593a6006a4a1c9d10035022e045801a8113022400d403f807e006a01ec03d003500e601c801a805f00bc00d493792f6006a046c08d003500ee01d801a80bf251402f4933928a250a493c945126d24964a289248103259404048ef92da23ba46ec96d11b924764b6893291cf25b4473400792e6001a48cc973123124264b98908920b25cc48248e592e6239248bc97712b9240e4bb891691fb25dc48148fb92ea249a479c9751239020647e808091df23ec040405f91e6017a476c8ed00bd2376477805e800f23740034db18bca36da5fcc03317f12ec601a8bb09b5f00fc6d84ceb86be33aa619c0a5186531f62158c7c9b470e3c71f4da1807e36ba6c8c37b1b45361e3988d2a9a2f22ac68b4c0f9172303a64cc3491931304e01f8c1281db00cc07642fb813a0bea0dec09b037906fe04d81be8183008406042f9813a0be20fcc02303f107ee01181fa844f00d41134225806a0892114c035045112e601b84b8897700dc25d4489804a12222c7c09f0b1d011e00f8046808b007c0224591813e1642024c01f00912c4e15b8b12994302946504d7b814e36821c0c75f070130fe0168c3e8b53029c2d444d9807e1362268c03f09a1135601f84d489af00fc26b44d3807e134a250c02d0941014601c80508b57029c2d545a3814e168a2d3c0a70b4d169605385a481a700a406940d580520352189c0a506250c460528310862f029418b41d38146074a0ecc0a303b1013601c804c83b7028c0ed404f8072013a0eac0a303a9302e01f8c0a820700ec081410580760412084c03b0211041e01d8106848b00f4122423f807a08fa085c03b02151276016849c862b029418a42138056084a0ebc0a303ad090e01e8242848f00f41234241807a0902251c02d0945127e016849e894b00b4252421180560842106c02b0419083e015820e841700ac1054d6b814637fa6a8c5451ad50fb601683ec9a5f17ec2e84d2d83fe081c1504ca98bd2342a650c2b50629320e0dd835f089531860c1866b186301c41f94c15809604fa2e6c5930a190806267872681af173406b841b166a27cc51d8417083202541008b33147626944358b2d164a1fc429587830f1a2f041d286550c611b961a78bdc8b9b1b9459580d7082a2b1420d8b3507ea08045998847107e212c5948b3115561cb41a8833301b230543868893094e170433685cc982b035c20d8b3513e628ec20b8419012a1f1c596886b0f4a2c945fbc52b0f052e662bd856d10751b963728b271656035c20d8b35165e1f244f98a3b082e106404a83f504022ccc449886b0cda2cb4592852b0c9218aa372cb2b165e2e6459880d708362cd420a8ac507ea08045998bf70dca2ca25fbc0d7083639225ccc2011ba9269e61e871e91d714ac31548038a561fc43c147358a5615f2372c7c90e5a212c55583511952224c19984a70cda19e406c85cd8bb62c8a100c0d70836370206bc0d704022c342e6830f19422cba2e6c201161a1cd459586e501ae23ac4018201161a1cd459586e501ae1ca44f98a3b134a0e2c234846f108221141e78b290e7e2cbc4d38199038a1732401c201161a1cd459586e501ae200c475cb310e922e62401c201161a035c6fa87430e7e2cc44628b2e8e6b035c39b872f190508064758b351c7228ec4f980d70e521b9439a8803182a30c45fb8b31061e2cbc39e8b2906120c0c1004c3186061fe404a826d1141305651d89f30dca1cd4401846d182a2cd406b872917ee2cc470d8b2f0e7a371a60ac7fb182908064f98a3b134a080260ac7f9012a067c4504bf7871611ac4318e3f0c1638d25ccce1b165d200e39a86e51c36200a45ec5f90ba1200e5cc88bb1c5d080610083a9074e22f440182a1045e36e245ec77d0fe20a743828095091e30c2100c20104b622f43914b999b8a) (ReplayFast.packedGroup 6 0x21a44b281591f9b219c4ae4fcb838a0d440c3843d0052009c006800b001219bc33b895d1f96036409b81ad071205644b68999141626d442689e69f97260c4be8f5d1f960cca7e4c00d001600247e389d706a210940c3888d087a260c4be85e901c63d741998fc9114222ec45789b11392342c33b8fcb91de24fc43484109f9319b46544fc7908626927c9c84d13493e3e7c98f8e9f8b106c7e1c3d3074d3f062fb81029f7f0b841894e8b87f63a2a656c7cf1959059e227816708913ef6456889c9f7718042ea4fb9902e110c3684fb785e61c4c4094fb586060bba7d9c7fb01293ec62c686d09f5f08c420e83449f5b0a6c3c24fab88060cc27d4c1b70da13e7e013802b1f3d3e9e3a28d2a9f4b06ac0d283aa9f471a745fe4f839f023e0c0eb4fa1835e112a7cfc30f05093e763f687eb01293e6e034802700560a0414282dd06293e664ba8d7f12d93abe01480271d5d27fe17b89fe9f2f050409e819b03ad3e563d287829df300b4013806b0a223be428a4f938fee26f27c8ce0b13793e3e04a87f513793e3620d88b511413e2e3c8801a9f1315cc3184f878052009c0e280f5026d3e160d184349f0706744504f81833e075a7bfc79d078221e23d7c7af0f5a01ca7bec06f00da1f0a7bdc4b5096e2eba7bcc1530c613dde23c84d89eeb038c5404f73875e0ae41f94f7187520ae41d74f6f85ee1d2c40b4f6d86663d742008bfe9ed710ac1d34f6990d20f645724f67948e004400789da9ecb18bc31981830a8e01ca7b1c3b906413d8635587f9114d3d7e0d081029ebb0ccc16a8334895312a42e34f5b81760c827acc48317893d5e02585109eab0044009803a9ea707440a04f5186ca34827a7c7dd0e3d3d3604f809909ce28d27a5c59f0de53d2652e8f47909228e27a2c30d10713d0e42489f09dcf21247734f418e7a2a5279fc7411e7b1e4440c4f3b94923ce64268a389e6f1d2c12b4f3589da11e424f4f3388fa15c42684f31895e2c32797c69b0d2e3a0a796c031006a28040fa82549e57027c04e88169e4f3a4c0fa8a488da73c9c05180a70da61bca794c1d10bfa347a793c0a3014e1bc2792c84916513c8e01b80330b8d3c86324868f0dd93c7e2c78f1d80be256a78dc84916613c664248b2e922717f473141bf922606fa78bc36506ba2c1a78aca0316913c4e4248af69e2321345994f0f956621345554f0d88f6151424f41f383e62f2a785c8e511d93c26364818f0da13c1e0a186329e0b162c29f88109e0712a42e14f01837205b43654eff815603b277ece651479387604f8e1c9df71e0c440862a9ca70ecc7294ef98ad6169a779cef30c553bde48280c09deb177c2c68d2302d21b3a779c1a50c6106f60de88ef12253bc636785390d953bbe11e87269ddb08dc19f4eeb82e602cc0694ee98bea1752773c84d16d93b9601b80311c8a27b2771c6fd1651336e1db8cda9dc3027c04d86d09d0f0e6c6f28e869dbf160425584e49dbb1e740f94edb8196061276cc53b17993b5e2a185a29dab0ed4769c1bb08953b46513800f002600444bd4ecf909a2cd2766c5e116893b2e4268b489d932cac3e48b2e9d8f210c59a4ec58322063408b4ec3832a19dc5d64ec18e621bf275fc84d16dd3af632088dd12bd3aee008896c9d7300444eb4993999e264a724ce490181397e31e8e5e854f077c153828a9d6f02ac2e24eb58b021b3a759c84314710c96010801f064a0452758c84313e13abe07c813c9d5b21345244eab842a3762754c76b10c53a9e2b185c29d4b2af4751c84915553a863ac8c9a9d3f131c3934e9d87fa3a5a74dc1e7053d3a6607388d4808f011c12a4e978766320a74ac23b099e3a0a749c099013a0962748c2d305ae0942747c847149138ee19987131c7603b2746c2930f093a2e1d98e898366112a743c86d1d022e32742c19f08d93a0e009800f00793a064248b349cff1e4c2c588109cfb07d437f4e7b907e39e64218b329cef030448288f89ceb15cc6a84e73898e1d64738c7dd0e3939be4238b489cdb129c6b6479f8f3e017c4b44e6b90922d4a734ca4d140a2f32733c1bb022d39962fb8e6381f21752730c6371cbf161c3644e5d85ee112272dc0f9068107c60f8831e9cb31b2472bcb7b0b1a2c6272ac5811799394e17b835d0891394648080c09c9f125423f4e4d8e521bea724c90511d939162c684e49c83027c04d86ce9487290c009800f0022257271fc7ef169938f6436886f16a938ee48488f89c7338e41b58361150538e65448365154d38de71b835906ca2a8a71bca8306a22a12501c3b3140538d6436886b15c519ce71a8673168e1a0c59c46738ce619e459b4e3596c62d143378b549c630a3c3c44e2f8d561ab40094e278ada15dc2894e2587ee0ed42244e21853a23a270ec58b0b0a2f32532ca65150a0dbc5344a6586b60d645324e1b96de1d145504e19833e075270bc2e705d607a270ac2390e4d383e14e865f0f09383632f87829c17024c2b9878d13e60a7a703c7590e3938164348aea9c0315dc2b9847e9bff00fc01d85d69bfb06a408445a98ada16a26fdc57709b137e64338b4c9bef06940ae4dd59baa2dea676c04309c91ace5508b7919da2b62357c6b301221aba6fac08d01121ada6f5c81d104a1e0a6f2c86910ca2bca6f1c1a90209377e24b850c98db29c46364ddd8352042a6ebc7410e96))) (q (ReplayFast.packedGroup 6 0x273420186671b6e0932308c01d1fc62622126c24d0c21016633183191b6e0024006800b11ce259402c8983003a262401480271b9e04e442f81369b9f0164004866713520c64331806900ce042c6ee81a71fe6402c450498380d2019c0eb819d033240347c140598012003400588e712ca36dc00e89890cc60c6403480670052009c02c897d07ea279c4c1901d0271260e02c8009001a002c4f38b130cc6199c4d4831900d2019c7f9888907e525f64ca8db7003a2624331899d0696019c0148027066603647ff813880b301644d241f1877607c247ec3bb063e1106154844880b32654331899d0cce26a46db89b1001a002c00489d70bc20d2c7fe801d1312260c4be8609134209341ff901b00b2000c07383350b8a171c33b84af200623e202cc5e1130625f402c8ec31fee2eb202cc98312fa23f42208eb51b9e0162220c1b908820304190405991fa0034005800900b203047d8cfef0641016602c83bd064211440b68fb105f5406e18c866304920e44004800d0016239c4b2824d07ea36dc00e898900d2019c01480272036036409b901d83ae06641d4884907e5406e004800d001609341fa89950cce26a46db89b113ae1784331899d06960cd410e89b90b8a19b445088a70fca406642488d2849b26546db89b1001a002c00489d70cc626741a5801d13120c640338029004e0ccc06c8901049a09241c881371fff06bc0eb819d1fc306647f04901877a06e4225424d8cc62674006800b00123fbc33389a9132a198c4ce834b1b6e26c42f0833301ce0cc47fe801d130625f4190824d0891239e4ca8667135236dc4d8801d1312198c4ce834b130625f4006800b00120fdc1d989e71ffe177430489a1089606e40d9831f06420cc419984490156092c126c24d04f20304480890717fe239c0228ede9fff198c18c806900ce0e6c1f4899d076626541fb8667135200747ff89888ccf00744c486631b6e199c07b90151349405e3ef88d29fc3198c4ce89950696003400580090896335c1d88fe0a02b019c01480270bee04e47c085d48ccf003400580090cce2734809c9e720232124807c865139134ee3ad871e8ccf00744c48db71a761a8c4d28067005a00a403585f71092199c2de500d8752402e45483f2a0130d2c6774ff585360eba7eacf0b008934ee80586631b6e019c0eb801d131234ec1fa8ff51142220c8048fd49a77007469d8988a017198c6db806703ae00744c4831900d20fcc7fa8d3b9a7640262fb89a49a77198c4ce801d131226541a58029004e34ec09c500786960cca7d9c7f91f653fd6331899d132a01a4006800b00120fd41fb8965074e3fd4453500585c61e12801c921044d4006176843897b70a6c5ed4fff869600a40138ff31f4204e26dbcdb713493ff61a584011ff703a41994ff9916e2272126c2f1042a009c0158729049a09fc4c646878d0e3fde25585c299af0d2c1fb8cd69feb0b9c04a87f505413fce4ca85bf0cc626741a5800d0016002406c810b03420ccc0d383f71fc30ea44b24db7803a2624006800b0012181c7ed89c9162614e63228fcc803b003400580091f8e275c6db89b11fc218d44f38ff1135217a44ca8db713623f8431a8009001a002c331899d06963f1c4eb8fdb1392279c7f889a901c60efc7ad831f0e4a0ccc7ae83350802077431a8ff11352260c4be802d005200742de884d0c0a26d44d081f70e8612a446c8007175a23b425585389fe300b401485f30b793f864d28db7136200340058009132a198c4ce834b130625f40168029003a3f844ae88490c8a27242de83bf0bba18142f9884d134226a44da80e310f23dfc18f8f5b0e4a0cd4254879b03ba2f127f7c3bf1fcf21244e44fe1801a002c004884910ce27226dbc009001600346db8fe09db319bc6544db7801a002c0048fc713ae2654331899d03761aec1a58319130625f40348067003a21c41df872507e60c7c6418ce307ea0fdc1ff840112ca0e9c1d48ed90c7a36dc5e58159175a3f9c4e84ed9837617bc4c1897d003a344443c86d10aba3b6275ac6771d693fb63c888789d5323147544feb8ae21c9a331c663139a3fa64328fde9fcf15647eb4539890e14e42704fe587123d4a7eac02d0052003400580091fa93f867f089c887930f2449cc8dd12713f8e30489a49fc321244f34fdf801a002c00489c91fb721244d24fd58b7a279a7e8c84313cd3d4e01480271ea53e464e68f8f90da2662331c6631fa23e3c20d8423084a02540058f909f1f0024005800d1faa3f443318fdb0d521a9c04a8f8f13a20a6c1d786290f193e3e004800b001a3e3a7eec86913313f6e004800b001a3f667e689c89faf0a6c04a4fd58cc63f44457800b113e106c21184251f2202527e8c6631fa13f4e07485c49fa3002c004800d114e227420d88af1f1f266443489c88cc7198c4c8c99110a22692331c00d001600247c784250cc627ac35688a1115e27244de8fcd001a002c004886912ca3f260ac8fc90c65198e4ca86631f1d3f3e354862a9f9705643174fc98f020eba331c00d001600247e389d706a210940338029004e01ac7e48989038a3f2c450869f0d5206a409b838912da3f3c4e48847109226d4331874503ea1bec18f878f0762222a7e7c009001a002c7e64fcb838a16fc212888d001a002c00488bb115e22544d88db913923f2c2e280d9035a) (q (ReplayFast.packedGroup 6 0xcfc7c988070eea1c5c44f486380160074210833f116a218c3ae899d84820bac44f4863916a0074210834100123e7443185ff1339260e00e80291fd227342108341005600244dc89c50ee2260c6d18e2d133926e67c989b5001a00240058029003a3fa44e684211b7e25d401589bd00361cac19f821506823f7c4388da5094e26e438749bd8ede3e7a4dcc7c71f2600741188069005a009c006800b00d6002440387c513ce274445381a9012a363c355850d0c12378a4d2c94d0911137626e8240805700ac4d249a182ba18ba4c6c29f0f0913761759004805700ac7e38029131a13724ccc5ad0c5d26360058009001a3e4c00e8849139221a44b28415067e219c432895d139a1a8c4cc46639d5e007226ec029003a137406c866289bb00a426e89b9136200747c3800d001600247e389a9005626344e68421067e3f6c4d0895c9373181c7a949a1801a002c00489d7134226f400e866d0d4e36c404a823d137126f600e84211f2626624c6c00d0016002480844dd801a002c0048fc700563e4c014801d09ba26f40828de3067a06840cd898d130a27247d989999142229c45c87170ee526360058009001a21444bd80291b123e4c4da801d00d2019c4cc886d139a35244e483f11416119c132898c937b00a400e8663994e3e441a044dd803a002419f8343083e0412015c02b1f8e2712015c9a100523e4c4da801d004e0034005800900561d0c26e898d050208c411a8f9f042a25d400d8dd91b4a198c4e684af0e1e0d044f587c70202025435588a689bb26444d08ded1b123e4c4da8743005207d47e686fb1f2626d40fa878f137a0024006800b1f2626d44d089e70e8600746d789751f1e0cfc10a8da509ba09527c7cf8f00393e462108f909b5f268400e800d0fba39c438f821504a2095417880431b5e2624757c5f71d5d3f367c989b503ea003400580091cfa3b043c789b913a21f74738871f094e085427082510afe0bc441b4ded9f2626d4006800b0012006c4f38ded0f223f9a6f6c00d001600247c989b50e86279c4288d2b12f500a601489a49b1f0074034800b012615b42b488a70f1210ac14f46838d0617124cecde3114100a6421800b001200344ce80291fe219646f64029933a0034004800b13ae00a442489c91b1e3ecc00e842b1fb9363e006800b00123e4c4e8801d10ca27341a0833f1bc6085445088a7116e1f1c3f78b930e1e25d24cec00d0012002c4eb802912ee26744d88d8f00160024006885112f600747e683409b1f26c40068009001600a44bb885112f626746c78fcd87ea21244e483bf1905363e00e8009001a002c42880291b1e27ac0808fcd1fcd3f6645588a09f9b002c004800d00d2019c43883f31f9a0034005800913a221a44b283a7053602547f98fb390ca27326c7c00b0012003403480670b7e04140d381a1109227241f983a91fb900a67c989b500160024006885112f626746c4801d0052009c6c789b91f66181c7ec8137109227241df900d1b7e3f92806cf93136a362400e8027001a002c004802b07ea0cf422482f104f63f96690896c9fb719bc2e24fd9803a019c09381d7033a0d027d9c00b001200340338029004e3eca6c7c00b001200340338029004e363c7d9c141027a2c4c0cd81d71fb637b63228fd89b1f3e4c4da8029004e181c30485f7134226a42578da5042a37b46c781369bdb0074033812703ae06741a24d89801a002c00489e71086275c428897b1b120d844ce4d89801a002c00489e71086275c1a4885112f60d9c4c48365131a3e4c4da8027005640344ba872d1b123f9413d82150e2237b430485f7134212bc4d44ded9f2626d4006800b0012279c42189d7201a25d4396834910a225ec1b2898d004e00ac1b389891b123f9413d82150e22129c7d989b1003a00b401481411d5e2c4c0d789a90c6a12bc3688ded13593f960148027061e11947f28140a01b0d24006800b0012279c42189d710a225ec1b2898d003a36fc7c7c4211f1d3626006800b0012279c42189d7069221444bd836713120d944c68f93136a009c015872d201a18242fb8fe5134226a418784af1b1209ea806c009001a002c4f3884313ae0d24428897b06ca26341b389891f6626c400e8029004e05047578b13035e26a431a86cb0cda19e44cd89cc9fcb0034005800913ae3e4c4da872d0e0e009c01586090bee26843b989a9095e36241404fb38c0e3f927c7c9cd003a10547c7499580163ecc4ca4f9d803a3e1c2108341116a01a44318127113e11bc7ce8fbe9f3714ac3f08782930722c44c14663804e00ac14082151f2626d400e800d0016002400d8f9b1bb2198a805c4211b7d17f607c85fd0bad400e3158fff8af61e0a7f9c7f50d4e229a7f7c4cf0d561c9c19e85da9fc70b7c18a4fe1914e20744504f8381f2329a75ac0f90bfa324a6e7c42b114d36de1748240932b0bac1204983916a3e6a4bec0d9194d239e45c86678842227a331c4211399093616a824c8c23077418f424d859e112202cc80f08a100764c8801d132a198c4ce8059139a100c4be401d849a1844331899d132a01644e684031b6e00744c4834b00ce00a4013833301b204dc0d78fe103ad1846333819d003a26240138029034e1842333c6631b6e199c00e898900ce00a4013800903ae042c308c139026e0936308885f1342198c4ce899500b2) (ReplayFast.packedGroup 6 0x150429d86d0a09b16f451d504b85560bea824c16f1795411e3048a3aa04b1ca43a29024a08341041085045a052297a821c7951991410605280a1050a078c141503f8106018481f8015053a057281fc08500c625140ad829e9afb11f42694cc583ba1bea46bc8d71989292e5258fe914c5292e8148a5f014635f40538a3b149628dc30286eb010a020c0438693207b219c5214d6782d2112a69fc0b90642034451348db91b60bea525cfe914c6359c4598a5b116e295c8148a5f0e9234fc51d86bb012e02140418981010e21444268ed114960d841df8fed00ce219c7b28321207705b475e4d3f9ace40a452f8a33117634fa6b3cd7d2052297c05380a30dde359c3498d3ea07335bc0824d138086344a6b3c083010a021c52190291acd40de0c885c49bff0bcc6ff50359a961c9a3ccc79905ea204a819c66d1139349e05380a50fca349a816c35520593a9e2b28ea6a063213c3ba502f8aba1594408502d88062f72815c52d0c552e763aa8b9ca053212451d50278e4e1c7413487789a0b1d2c6825025994a288a811c0df0362045a810c2ad0891407e1a382690681406e0ad83ac9fe31e4452b4f1d878e0c7a708cf1d0b2125664ac85909acb179465e4d4f8cda19bc7f84cc782b618c2614c0a7014a353a60ec0a50146331a4d3c46f08360fc2369ce11047d103e42a85bf065a406c207843d1ae20e4221fc3b52019103e2df832d20360d247f48a63010a020c043838707123b44519840f077e297c21f8a47115a1b4a21fcfe914c6021c04280830b7e0cb480d83871da20e2451983491852103c1df8a5f183a295c1de83bb1ffa211c4d3878f087d269e05380a1010e212452987ef0e3a1e0c1f6847d0a2a134221fc9cf13023edc70e881110321f1c21f89a6881f029405180a10cc60c840f580b904fe103c09c4c29810e021404185bf065a406c1c38ed1071228cc1a48fe914c6028c0508c2901b204e405c8a3b1aca297c80ec3bf0641359660e8c7914ae3594525501b81460284041900498533fa4531901b14ae1cf43a48a4b185228da80dc0a7014a1f9441d88b7148e17842e38a53202b129c7385011814a028411a837f050540364258a5ea00b050409f80b1021534561b28d149ff307d46ab4c29985228ea7f8c62b14853fa651d88651fcb212452f4fdf8a263ddc28a47ad89b211f43c144938f5a124c3c1857908fd3f7620a8fdd02e62eea7eec84f00da10541b8832b067e0e9c1d481e702e2083412d84669d2b0c3c41a41ed8eaa3a52023c33501ce038c19881910e1e12bc3898f7b17fe07b447080469b6f0d0c6db83409faf0a743c54fcd87aa0f5c0394fc791be25c25f0c77b058a2f844744fb3885a1fdc4534f9f85360e9c17687849f3b1a940ab862e9f2715540c180729f2305c40af4f8f8b4218143744f898eb63e1e119871e9ecb1e6c6794f55884a22827a9c7fb1e5f108c44f4ef9926a0be2757ca2b0022003c00989de9d2b1d6c3e24e918a461e2a741c5a111921bca012c02500461bfa716c71f0e3a130411d803e9c433e243174977943e0044009800f12ed383e1a583309c1b05fc0694d1796ba2cf263ccd1718f137fe17a8bcc80cf07dc0334df588ea170a004c0091ec937b60048f2e9b5f00247aa47af80121eba6d1c0091d29363e0048e829b1300247074c9180123882045c009011531160048df497ab00247064a078012281a044c009011100ee004803a811b0024046403d801200f25e8c0091bfd00fe004803e9427002450947b780121eda32ec0090cb923a600488e88cbf002432f4bc9801231125e0c00919210f9600483e4962700245e84073801201ca4e6c009179127160048bc0938300245ea49bd8aa6127a4dcc5490a6126d63048138936315142974315857e0c524d4c17502b926263e387268d130adc14f466386a20c7a29cc689080e224a10dc3bf10f1063e2e385610b89044e10d8e910e1d009e07085c5031e044a00ec379082a36fa006c1ef0645002e071811280130024005800d004e279c42489c90bba2c4c29c801d001a002c00489b11086275c6dc85ef1312198c07c837b202926763f98fac932b1fbc44f49919156227a013c0271321260e456889e80cf0f1418f40278012003400589e7004e019c7f348638fba1e0a034c1a10209019e006800b001227440348067063210f443883f3003a0034005800910ca219c43489cd12ba25942158ca31ed63fcc0ac8fd68e2f1d6c6524027801200340058f93136a00740138d8913c60de44b681f5063e0034005800913ce0034005800913c63f9c006800b0012009c00e837d13ae3e4c4da837912da1d140fa88750df5172e352809589a6176a035c1f5005b0efc18f402b8d263fe2014c101068d009e014801d001a002c004802b1fd227342108341067e260c43189d70e2e009c44f88a103522652013c215003a10847c989b5005a009c006800b00d6002445c88bb012a25d41208da50126129c2e540959df226c400e802d004e01ac11e8095114e1c6c3fc85cb8b4e143a04ac0d9001a002c00481a90b9626a404a4717805200747f489cd0842003400580090056260c431834101b20cfc7c9899d117222ec3ba89b1047a1c5c45381a9012a3d844d4c6a713523f6c4ae499d805200747f489cd0842002c015898310c60cfc4dc89c10eb226724dcc01d0842))))) (q (q (q (ReplayFast.packedGroup 6 0x297c0328a4f0e560d9c39287911b0e019c37c8fe914c628cc11482550a7a21a443c8a2f0762307212ad02914be0194527872b06ce1c9403387910df2025c4c0805f129a09543868475091109568148a5f0f2201945278d871496291c2f7872b06ce1c944c0809700ce2f2c471804900be253466488f31bb607bc37c89cf0f9a1f2c5ff81b10912045c23a80df044a1c42114c7911496291c395809713023d942c68cfb1796204449782178f9a0be20f9c9cf012e26041af83bf1eb61c945e24111894e292c52380850106021c51f84d90b8611f46a740db8032128a032ca3b14a6210c52d8065146e036c7f48a63010a020c04387ef10a23b441b38111090207cc10b8a2a83e7019451b88d7204a08d46948a228223210c52d8087010a020c4288ed106ce292c523884914be3fa453187ef0bde019451b80db014e028408884a7098e28fc10b8a2b11ae1c6411a8515144616cc50581f3145e1ac46e74217a0a60cd20f9c71f0e0e357c11a8e2d1446282c5178bef02b619b436a80b68223212452f8fe914c61fbc38e8e070e521d8452b8a230f223fe437d406581b61bd43838d5f1fd2298c031806509b6085c0f98a570222296c12a8a33069e288c3af82290f8a294c0428063010e01943f787850f061c7c38e847d045e3a6c26889450a5e056c642434f86d2344a12ac11114b609547f48a63116a265452942559fd2298c20d8a2f045221a452f42299a1e04468148a4b148e07cc52b88550b1a085c2f68fe914c6297c3c881111466234c0dd88110d9e1f1c81941118dea215426d81f304521de452b8a5f0f22292c523858d042e3fa45318cc11456204440c82d303e6295c3c88a4b148e163410b80db0e0e3fa41a781111496291c2f684e50ac6408c6264111869e292c523858d0bda1c1c0888334845307cc52b8a5f0f221bd403180650f8a292c523858d042e136c3838d5f1fd2298c04388110f8e1c743ab8a5283e7085c7f48a63021a029405087e503e6095445c822914461d6c6528d590df607ac1428d71072508a610b82551fd2298c0f98a5b117228cc1b680db045109567f48a6303e6296c3f2821701b6029c052883b0eb6288c1b78229808609547fc8a3a842f3fa453187430e7e296c52b81f39162349a06dcfe914c608545138a3701b61ca439f8d690e3d036e7f48a63045228ac1a78a4b148e289c51b85ed042a029c05283810e4e1c7c253843f0eb6288c10b82190086139427185810b0e120c06d8117037607cc519878f117220e206dc9cf012e260406f80db175d07ce5258a47139e025c4c081b1036e07cc5d6443f94a6289c10a8fe914c60e0439387071abe021c032843f0f1e1d5e3c1878508fa134429786a3207e18ba21fca27146e292c52385ed14ae163410a83810e4e129c1148a2b069e10fc2708a3b090e120c37a871f0ef2092438389cf012e2604408881905ae1d5c0db8cc5044e247c5e588d905563d6c6ab4c4d939e025c49e47579fd2292c5238a27146e17b41148a2b14ae163421f821514c60e0439384a7069e204416b84e1090e1d5c51986f50e3e1de405280a10d9e19b444e88a708aa09ec0f586fa8223292c52389cf012e037c08886cf205e24f67e387da8eaf206453187071496291c04b898103760bd436786d10cda40bc45387db07ea25ac824844a887f295c5258a47144e28dc2c6821507021c9c253871f0bda1d7c6768a2287033fa46a58a6284533fa45318d4b144e28dc1148a5b0702288c02187471496291c2f682150e4e1c7c25387571c8a295a114c229010e0214041843f146608547f48a6308420cfc1b88ed103ea09246268a27146e1d0c42a810d127a28bc655845d07a631a452f8ff10df532ae7f48a6308420d1c37a87071abe020c030808700ca30747b583a91ade22e40af81050ef21a8c315871f1a7232aa49eca0b208910fe5138a370452010c1248fe914c6313442a8a4b148e17b410a810d087a06ec08b80d9068e0d0c1fa842b0732112c21f8a2e8453288c10a8fe914c608a4519855d8842316a114c087010a020c5118d0d1da23fa45318c4d144e28dc3a1832d1496291c2f682150e0e273c04b8981037636d41a380d9022e33ac51d8fe505aa08a448f892311e62484496893d2016065420980810766334c2b285610aba114467184e105f63c145e5500b8e86292c523809713021b3c77884df11da07dc37e4fe59496291c0dd844b077e3f926daca4b148e0fd42158e97145d34367f48a63189a292c523821506e60cfc1fa842b084228bc5198ed5201931361a4836f06da288c8058a32944f08546868a2b11af415452d88d71496291c7f48a63133e295c82a8a5b0bde40d46da80d9068e0fd42158421145e28cc74b81bb089e289c17b8c4d144540d67f4903514c536d637a87071abe3fa45318a4b148e02140418063010e019425384c7098228fc2e48fdb0cda290c51d862f0c56212429887c50fde40fc3c24d0d9a1a3fa4531821501c6415a686cdb5069f0d3c1ad8d0d144d36d610a8db4a0af28fc26390349b6b0ccc1fa8db4a0ab3fa482a8a629b6b3fa45318db514b641563ae8d4b0e3d36d67f48a631496291c2f78a530fde229c393866d094e131c6da8a3e933f1f944cf505381b2038c6158a3ea0a314fc1e44d43814a028c050813f0282036469f8d43066536de0828db6a09f) (q (ReplayFast.packedGroup 6 0x20fc4228d39009a269c00a827d0c5e08442a38d5980da19aa6abc83f0ba217546a78d4d1a4e11f42b888b51cf6211444b8d57011e0684400862f0f0218d41d78d59108235a64348d5f95da1e445734d5990d22a9410d8ada9aaf350c3fb82e70a6201bc038854707e618bc1d38d55816a05726a7c0611142295c44e4d4d908639ec47b8841108a22d469f4d4b954e2a8c5338aa506aa0fdc76a4d47914e1e140d382e51a8534fe69f8d470f22219c5a44d4790ce2d3a6a1c061001e36ba69fc867155e086c57d48f791ee2c9a69cc0611b5e2f4469c810289df13bc27a85569a73217c7764d278baa210c41f86330c56068405a81770c6a19ac0ae855500c222d473d8843108221146938b670f063f5c7d98579002625ca693cb2f0f222aac10d8af69a3b0a5c1d34d139a1a18cc31581771a1f15343354d0d8ad2150c2d34d0787da18cc31581770aa219aa67bc231067d33b60eb81d902f2012c09e4ce980c20a6c4744ce582fe0fca660c431192d32ae3558c998fea227264bc7f7113d3216176880098f31aac626c4c30ba130ce3fa8b7e9853280c54f4c1d80c20044009800f13912ebe26c8bab8a22144c2a584a294b722cc52d8c8c97473a5c53f4a638f1e1e0c6ea4a5f85be0a0a52dc0610bf61a642ea889d0ba2295e0d38c0a90bf0184219843108160044009800f17a236bc42f834294a7012c1424a4f80960a0a175c2eb0795292e08085d4879701841e54a4780c21ab47178011001e3abc01e803b068d1ffe3c88d868ffb01840b980728ccb1ff404987fe8cc319840378664947f1ce46004a3b806e3dea28dc88d1d0d124e28d8492837b026c0de49b7936e39a20f8c35d03e128de2ef8ede946715ec7054a2f8e623b72515c7e91f11289e3f7872694470de47d74a1f85c63a6a4e7c5711af91a260f28688934f02d47af49818a2215ac28a494580c20044007801312e924e60308011001e004c4f1490797461b4a034c0b500d1235e21583a9068e068481c46d380c2003c00980111425103e06380b68817018464b43cb8022363a155ca6f109229fa0f9c40b066106c61df811186960c7a053c21d1c1d02960d98ce8805b0d8401640a388560cfa050c0f906ea0d0a030c0611475025e15782ab04a101866a38d8100c1021e10a8d8c810b17847ed408383ca0832032c939079501860308a3a80c732542864061909207cc0d88065143e3fa453186f514960214041808714be0184403879111a635c47688063069211541c4837b08ba288c0fa8a0b145e361c3698a4f1abe294c3f78e7d0646328424080b92099018e0438085010635c476881b11496018440388d314be1e440f98a5b00ca287c7f48a630dea291c05380a50146028404b898100c6106c23383b110f21bec31a863d0c7e07ac0fa81f70df228ec46e8a230902241c142827b042a103c51f85e111ae28ac67b87730222182428648d786a20cd419080ab0181103e0328a1f1cb617dc5158d1d1a85018e6aa8a5e80c335c40d88a5714be103c40e8fe914c6294c41287851bd622e45198a5b010a020c0318061010e3b441f98361077e219c4348321148628bc296829d207e25146518a2b07520fd45d583328dab0a743c2440f881e3fa453180a7014a1e3c6a68836881f07cc2078a2b0daa288c6958d728eaf40542e346d580ca287c37a80a50142018c6b8837f20820a12207ca5b03e63fa453181b1117228cc0328a1f1496291c4e780a50142025c04280831302021c1ab840f10f21bec31a863d0c7e07ac37c8a3b090234fc2de88510bee18247688a3f146e3e9c03381ef0906288c664827f11aa08540738334881f3fa453181b1117228cc1df8d7283e706c452d8065143e3fa453186f50e521cb43a1873d0e8a293c51b8a57144640446728e71117228ac2638a33147e411c20741b194b63fa453181f30e521cf463c81b083e7296c8148d7103e510fe11a80f9068507ce5258a4714be07cc0328a1f1fd2298c4e78097010a020c4c080871da2326421f8a33077e34ac51186fb043607ac0fb86350c7a18fc664805f11ba1be41908a3b129a241c24080b9018216f400280ab0bba17dc2448a3f031e171c7b684af1456293c1bf8cf6887f3fa45318087010a020c7688a5f00ca287c36a8389087e288a36ac0a50146018c03089a708e110fe0f98d2a86d308b419f434f870e182406887b8836306c452b41f39fd2298c3c88c2914ad01967f48a6300ca295c51d81f3069e0da445888b914b6355c519836d005a297a1c0c62907510da67f48a63185239340d8434f94a607cc52f8a3b00ca295c7f48a631496291c04b808501062604043884310a2296c768836703ea07dc392834f0f3630a45e588b9125e28cc0dd83bf0896114416882fa869f0d9c5258a4714ae025c4c08869145e095451981bb04360efc31e844b08a22f2c168892f05f509563ef88b90453106c44f41f380ca295c7f48d0714c506c67f48a630dea029c052883b0fbe30ca032ca3b00ca293c8148a5f0f221cac37c8ddb1496291c40389cf012e021404180871086214452d8ed10bde07cc1b38d8703ee234c21e872504520954782858b0a7a1f343e586d1103206c46e841f380ca293c5258a472052297c39587910df2376c0428083010e3b441b3806703de0d3c10d863d04aa120c0f9434f810e02140418ed12052) (ReplayFast.packedGroup 6 0x3092865c433219303d41a24d3b8fca34ea863c52d0f053fe600989d0805300a41a38ff9213a430401d4029886600a2862c4cf1b42109c21486d2a1870bac39147e98eaa1c8a3f3c7270fce1fa400850c1899a1c9a85fc415075142f611a83790eb6295e52b8cbea1770b7c41c50b9801e004c4e950b78af606ac1768010a16b214459a50b38fe61fc46a150b1923223b2857c52d206542b63f789d0a1571334267800f007d42a60bd81d2a14f004c007801113d542963f687eb1b5d428e3fa88a686e70dcc67b404386de010c08a4d4186de3502850c23d213f10c419f509d8ff21fec6a1509b91a6227284cce2f0bb53fee34a8ffaa12f0b74189509586f6329a849c425113d42466ce889f0fd6350a1f0c82f104a0b221efc3e107be01ca847c62f0c56054c29280729da70db47694c0787b6301a846c2990021422e3fd889ea1130f441e78072a10f0f741ed8072a0430acc8104441855e1102842c291074d420e44f88a105ce15ec00750818fc21f8c007507f8f061e2c17387e11d7541f630d8dc89f273e4c54a873916c93e4e3968745152d01860308f92801301840044ded80c237b26d7c0611b5d1ebe03087ae9b4701846d14d8980c23622648c06119212f560308bd480230184008400f80c2003a009c061002538be0308e2e8f6f01843db4da180c2368232ec0610cb923a603088e88cbf018432f4bc980c22f225e0c06117810f9603083e4962701845894c1380c2304a026c0610099013e030804e98170184605407380c201ca4e6c0611399271603089c4938301844e0507b80c20e9c1d4829502a601ca83cc72d03ee1bec159831ea0ef1d643f39075898a1c82839c0610796003c0098011007e1c82838c7e5133e1c74262840aa0df1cb437c4d1b86fe346a836c0610ca21934039506b8cde32f26adc5e51ab541a619f8125068d419e1618210a0cb317434c85f301fe040445385d10af2350c82982e7075e05d40af506386fe396a1afc35f1eb53ae603080131d71365603086a70d523652830c89f05d60d1a82fcacb043a2d622d2c6ed0de215342d24c8d80c21a64646889d085e302c2e84fcd80c23f32708c6c91e02384282ec061138a1e1282dc5d10bb618040814ebb80c2004c75d4a5780c20d0c3918a570e3d41662ba90578c6630dc315905582ee3552829c42d074e0b9c453426d835609b2826c017002a128c03882108cb7018432b865b00e541262ef8cbca08f193431850458806224a820c6791a1540fe81c8b8d10ce2d5281cc86510d62d4a81acb8510ca2e1a819c78b0f060b9c14f502980c20044007801312c940961fb8d5d86ae3572811c2e5053d405610e873b0e2140462b8847d0a5d4036325862ea017006429482a09ff7018429280730c9605343174c258ec230927fcc0ff068d3f963fd88a69aab06846aa4fb58e9e1c7a76ec337157e3b745554f8982a60eb2787c2950f093b7642488651579293e3b78a4e9acf031c079813a9a8f33b409f4b9b83562aa60d1862e866f2adc6b98abb1736359c3558aad0d4e2abc34e8a1b156215cc2bb85590126226c33683f5144a263c4ee878d0f0627cc3c78d471b1e1c9c394821503ce287c215841b154608fc5538b950eb61d8419b8ab9155203a467d8ef51cc20bd47f44d479dba2a8c2158d469dbb2e6c6b386ab155a1a9c5578d7315761a7450d85590cda0fd476e8b95083621bc5524edd956a28944c789dd0b8612d46ae4d67973606ac768842d1a8f2a947518f889a7f16144084b9b9d460f061e0842b14c73e2455243c19dba2ae455e83f51ae62aec512898f1546351c5318ab517363c3c7c48aa51b2610bc216841b1da22a9c1e08aab109a2acc3c88c810df2359c69f853d11da24641988faf843a08840fc4d3f909a34fc3228bbf156d3e264348abc9e1f2a8c6b98abb157a3c3c5ca4a63957a298c787c41b1f11298e5518d471ae62aec76e8ab9157a0fd45538b9510d22a94217842d1da215647d78fe51f6a129c2678571155a17941e08f0f1ff2359c555884d14c53c3e7f88f0e9ff328944c789dd1e1e1e447fc43c187820bd42244d678786359c43c4ff99ff63fa27f8c589090e13827f4ccc91f6e2ffa7f2caa9098a3ed661e87269f5f35cc55d87290e921c742628aa89ef707443784d47957a0bb44348aa5085e351a76ecedd157a3dec2178f889ef72af47d78f7b1da13ebe2168f889ef73c3c55e8d730dea3dec4294f8990d22a927bdc061156e219c557852b177e19445ea4f5f8fd6227276fc76f10793b763ef8ab69d3703f40444e69834e02da726c5691dad391615a83108dbf018436f81cf0cbe20e2705c22f0501374607e8157016d36d611e871e9b1f06ac38f871d0aee102a6c0c1e31f6a084a6bec06102b6054c0ac852b0a4a14b4768807312f60a645f0878505da385c16183a697c30184296852502a6056c0398be1011535ce4218845155535c611c81e89aaf14b42684d4d895e1cbc3864d479da21fd455b4d398a8e14c2693caed15ce2a1c3ff8ae8950b2b9c0fa8a8694eb29d45424d13834e10d242fc6330c5605dc0ae485d9086210441f88450ba217546a788591a9a341c6898d270ae2273c23e85151aae229c0d3840b10be350c17282df10ba03cc0258bd103d2084c03882c51a8e14c242ec0610ba211f42b885d51a9e217442c88431082))) (q (ReplayFast.packedGroup 6 0x16d48c551a1877e3b4a8cfc3b9076a2a9a1a9ce3906a62c1a8cecad716ee2d7454f519b90d22b9a771c2450b6a3b8a85dc2ed2175465e049843aa32b004c8c9c01122b5463e5b085e1168544e604881a31aa218ca771c24509020fb461f80172272452431987291dc645128acc30d22b13b8e0d58b130d4e004c17282df11120b240f58ee2a31730fc1f6801722eb18cc89cc17703460572122c701232a21248c79195173644e48cb918b230645d41229193091a466680789d2a3273c348c9518fa32a2e6c89c91972316460c8ba82450902226c3538ba70f063c344248c1d231e25ca8cbd195173644e48ba824520562fbc4b98849232e274c045808d10ca30728cbc24522ea44e45f7902b011602345cd8849183a423c14a8729205612043c287df1a6e006a8cad13922ea0fb48c9c78b074a18c289cc701227123ae475800ea27345d412291391092462c12291751736464c8cb91951466003a8cbc62b0a5640a428d90b8a32b09148ba91391736464c8ca848d1bca27228cacf0d0c6205740369032a327462c8ba8b9b177e464681488691839463e009800f0e521bf437c879100361dbc4b681f5231b2144768518ba29e45d28c4cb8b230f21945c4513987da44e48c29187146618aa8c3c3ed142d46161768782a2e72fbc8b9862aa307003c2b98cc6a303331c4e846038bb6174430189a6a2ff004c8bec00f13cd345e2f28b0c951f2b1c68b8a8e930f2bc428d8b8c864b0c944c3433982720ce40a0517b9d0e2bca8bcc093086945d65969171048a44240ad917310922e6c8ba912ea2ef233c41c8772a2eb10b45de8ff8a2e7354423d808ca2e3452c596516f950a2a928b6cad906a22afa8b5c6a10026003c5e8516989da459e23c84d0a2cb02d4082516389fa152c2d15161841e0b228afc00f00352b0e5618ad506962c1a561cb951585285e3188013001e285c251515d8026456e00789d0a2b3230441c4c2982ea35525afc1eb04f51d4e0598b5e8e071c9c3ba449d957a30a4584427589fa152c2524245848a2e6c008914f04e90f0657f83bf156509d61e0824504ea2e6c008842d22650f061228b9b0022453c17282e904ea120439481e903d61bf47028ee684eb091400c827507821c0c6ea9157002205640d5862d1aa2149414e849d0f0a1d4c3b28804a2af0ba48aac29703d13756216842f00210f0613a824509020fb41e0862a97af37545bf43c18356004414b840b1fae2f5c1e042758e0209d28a9cde522a321b4578514f85da0b943c242758032128c1f6806f04e94536464883887831ca41e0427584ea44e60d581a30c5909d600a8274848b091489c91450a561e0c85b862a96bf05cc0ae4b0f961e2c745a085df16bd44e689c8245177e452e42491499c0a2dfa89cc7012271434e09e813f02f2035282fcb5915d22c048698ab49527417c54951478842426a8a2ce8715d5450e28084ed0ba144e6122809107da005400c84a300de09d60ae8630848b1c0489c8275003209143b5849f0a8a2ef47eb9132a2832d9c89ac6fd156e07d454c4245a272212489a85731fae09d4122912ea26b09d489c8849048a44d4315513f9c420b2289ec86516fd38860f583c18dfa2d9a122ce2101260064394842b0d4e2ef428e849f0eb21dbc12283c0952f22dc37443c188560e941fa848110a20f040f481eb152e1bf45b58a95159a38dc5ae513984ea006489c876b0ec6128289cc70104ea0064240872909460fb425080710a961d643b78fd7012618c431583a50d221a9c2bd913903d207ac109884b225a44ee37e8b6ca273091420a913710963b745b38d2915312a5e54b8d2916c944de18888cf107144c65c68b430cf22d82895cb19095e2cfa893d12716fd09d63808275225644c489ac52b226721248975131a256212413a8fd7225f44b45bf4b9197222daa766cb631d9a2e2a896c865170144ae1f68fd7165909d600c86a7225609d442080190d4e44ac13a88430d4e0fb4315512b8c56147489242758e0209d2894c36116b909d613a83a11c4109d613a86a70c5615d444e51279baa1be45b342758d4e106c215809100320054469862b0a3a15c42b483ed093e388430285d110a216ec28183a502a61bac085807303a604f41c8827504e20b22892c84922471c04251512187ba01ca88fc54b093944761a4835106863aba88dcbb106614466039852517a9445e3c287a70cbe44567e68f88a227069c0d083aea223068405a810aa21f23247bd510d8e5a1c3a85cc01121713d2e4648f4aa2170c0c20e846e98470c3c3ad8282808f08743878563008e0cd419887130972064461151099c42354431851078fc21f8c6a151058916143c881c54308fd382e0ff8e0aa20319bc2f085c2a1ff1c743938755047d43f607e85daa1f71d2417b8cfaa1f3081c19550f78ba2175426780f71a853f560dc81bb1fa943d649682f89283250420950f38eaa1c7a72ec36b1cb943b635690eca1e303cc05b50ef90a22b12876c6ab079543ae45c889e805308f41a380290b9e3852874c791109a2d92873c8b91141439607c837b068926463f68990a1c7212459550e18bea313286fc2310ab9437621884330025432e1bf90caa1b71a747de50d9860609ea86bc43104620d1a86ac01309924262869ce9714f143463b0871ea19f10cc07d8346a0eb1fe483a50cd846a) (q (ReplayFast.packedGroup 6 0xbac8d28804a44b18bc31886a71aa1488e791870f184e088c0405221809e0e4c13d51bda37a2cfa156c817055a204290fc14d00e548760078151241d339e0ba8ce6958f0e4409b4a8f95c22b1c57c83f7151d486e4348adea4332cac5918b2720922c32908c7852422485e036815101160a7a90ace41148935ae234846d071235aa858d0b103f1484e9098ac4a37b342c53d4c3f8da638545094501a37a14044248c3ea39702c401d4c3fa3960fb461f862aa4270fdc57b51bd8a0246764248b2c942f1e0c173878a8dff0b8c3934501942e452437f8501237929a61a8836714d114068ce8693177e4744315862f0a0213f429286eb033205c4908d1c5241f47e4039520b90da2bb28fbc86d15d11bfe50b86ff237b12043949153238545ae0fe827aa27346f460e4d5f851e482c0454c3f987e128c1f6806f00e244e237fd1f7142e452437f8d5f0ee613f427685030a0209142408735236e1aa48b5920f0b76214490892051b2948468fc86a90fee47ac3c18785113e022c1088629143e0b6c46980b704f6316c1c48dfca41f128c1f6806f0c621e0c3fb91c4a41b1fdc718520b845607a2904cacd15660d441905205801e4812903d1eb0115481660e8945002225cc901c01b0f2241ba8fbd1f723c148060fe81e8a3ff26d409e838903ad47f6047880523cd47de68385b523ed35a66b48878a3f721a457651f98fee0a3c3c251f7a2921bfc6af8a170ee613b427e87351a0e125c12287290c5618bc45387c70fee1e048c8814d02ae01cc04491f583fa47ce0f482150e1e2ddc387916590d22ba2819c8692051357e3b0880320663c3424f91d10f06411c03787f3034a47124c3cd5f1c551bfe8a48a170ef21dd42769033048a120439489871abe214437f4d5f900626543548895144e1e1417186d2930f452450b877520660914240872910a238ac37fc9871d0e2b9c8b78d5f0dfd40ce4018c3f09460fb4038878b1de642348194daf9b5e08c419f834706fe45928f8c7fb04661c9a8f7ce171c2947b6453862b20d315d46a84a17a0d2472c50b884909460fb4037862b0c623bcc3c190811bed47ae8468784a3d30a4c3c551398c6237dc00a9032a0d341a48f051379de6149404791e70c5e06a434a80b7227244da8f3c14d02ae44e403951e586020bba8f0ce871bca2bc28efd19f183946d631591df0c61218e78688630eed41a68b59068a33f003c75d90291d723b444b9919f1ea141a650b87df048a43ac8348245142e47848f2850109da46dc27e91b50ede140c3ef8481227e1e0c7f083ed0d5218a442885bb07d60e448f49005030a37f488c80b71d1a25ec8f389e2a3d30e440d781d9027a03648f48aef15aa2c1c66b8abaa3d338dc8f48ae7150e45bc7608ae8a3d329d419983f715fe2a245058aa6a2733a340445069848a285c8f091e50a0213f48da876f177e1f7c4738fe1113e1aa46f5878507da18a442885bb07d641a488c8e8d051e137489c506980da061450f906903b1479e4b6897312ca0ed47a889d6a3cb285c3ef8f0d0f05478e5a18b77197a2c7a8f0c759132a3c346f551df834a1d4a8eec8490941476e42483eca3b308f41a34daf801e36bc1e58346a3af2e545618aa2a3ab140427e86e8a3a717cc649514582ae003a50bca1722894746786849f239f154431551cd83ea2af250bc2452292472c4248fe113220fb435486a7142d472e3278c3ea3930c1c41c51c78d4e1aa48ca51c5801e05728dac693116e1ba48cec645187d44fe5788b89153e2b5c584835907ee467289ccd43068d3b8e4288b2c9a970fdc57f4ba395e22d845848ba315790ce66a58ab0848b1c0412285b51dc646d489f913908f60ce41228551094a1dac3b891c5107e44ba8e2c019085a106c6db83170c6605dc1d283a100e60b24422820ea31700444e8516b8aa216d4251515984362c0a19cc7010671388617282df05910ce677191b5227e44e423c847b048a154419c8b2d0c8a193c24685ab0ee63884897513f88f61e2c8a78ba7074a18cc0d5918a9c4310b400986a70ff215f26dbc42d0d4e004a19cc3390b6a091219cd1b508f63b8c1228e2116260ce4410c2950f150ce67108ee3048a2c4c1ed86550c921544252876f0eb2140c2808275236a11e423d8019090244e419c841722b2004c425857b041e18cc1d2882086730f6c8e28729227e45ac21c8019002e10a40eb884b01aa0ce41cc8db6a27f0b9416f913e9c4309142a88ee3236a11ec23c827509021ca48e38d070c66192c0ac83a5074201cc5e38e2110430f8416490bb104215f400951c79dc646d423d847904ea47140d5912f229e2e9c3f08012a38b10b421780130d4e1fac2be51b5848a16d48da51c396de2e1c69b8b8ca3432d8c5c58b0b171a2afc8d08a80a3831d9c3b7849ea27306ac89c51bf96e22a645ae8ad0a37b219485c516ba2d610e40d381ab0bb145ae21485d10d4200448b551bb8d4646dc605889ca3732d0c55e8ad70dca29fa39ac6a70fea1cd28dbc6a30ba146d612291b38e0230fa8d8d14f052a1e143c5852b100946be1d28632a35b069c6a14ee38e023b8a8d5c86915dd46a61ac8b5ca2eb005c2969174a34f192c03951978122465a8d2c1e90115468e56f851b16693dee45d8f7aa31715ec0094ee39dc609148c58623230a06ac2da8c3f003228cc009518b848a) (ReplayFast.packedGroup 6 0xfb61c0850124ea09145d991232346448c38083ed07021544251850124ea18cc58982751e6a09141ed882102b212943ba86650afa004c17e8fd0894b448c38083ed0702154493a8b131042129424087290ede212c939526f87da49ba93ad12324e249b2939d135165149c689183810aa21c041f685011a0e192c039926f90422cb2563c051158d49b690d8b32a4d72c9c2c68b0ca4d300444f35267951a08745625265857e0bba931cb190bd62d6a930c03f0076176292fd089052a38a4107830d21120b2292ac2b90f15492e84483aa8a03448c59685010702188c2a88bc71ffe285c00986a92246468c14a8073030609b2891c5b5070114061c082450a02154489184958c4a3dc48364381892a20fc1c0523f8d421a9400947638d221a540094381870211ec3b1886309021ca43809126a383216484551bd874e0b6c234514180de37dc3184763892a1d8c1c0847b10c61db42408729108a450224ac38108f61254315498787320d0224ac38108f6261c24a5181961a17ac5935173958a33845374d4b9a962b9a24ac38108f612544319148a26f2aac0fa8a8c892b0e0423d8495130f21244318b2c892b0e0423d88631de611e44c386a70026125489b8b2d091a1dcc8b1d1f10ef144de1c0847b0c62054c43189870d461a4c77986a70026458c24a8479048a1fb489b872705c608f4596875b09220e9c1d88fcd24a144de596849523923e043f6866d091a1244587877700e60bf414682ef04d209ac11891110b7604dc8de8ad0a2672b542018b069f333e64844512584620bba7e8c28d04be0b2224ac49516593e6624888529cfb0a341d34d458ada15ec41c4987870211ec89788639de6400c50b801289430c0c92b438190c60e0431587011cf90e06431883f0a023e641c08e751de6218c6a28245130e3f443538011210a1c0491f88592496210c16184a10ee2084a842c8b11b393f461c0912e9f330e044318501048a20fc7cc9173210a46027ccce75198e3bcc89786a713a23474008438187021404930870110c639f642183ec8703218c2808245107e0e04931862a870309142808e2910c60e0492d8fd0870309142808e2907024952431d13310c614041228e7d0e023e64892848124c21514843913724be496c923512590c61c047cc82450a0244cc73e91370902400c8928cc7245e1e0c44a888b248d44961228501070239f27ccc501226644947cc91c10a8a49827ccd125048a14048998e7d226e1c044318d450eee13f47cc51379fae18a48d94f99890249842a29087226e496c7cc5137a4c218a41d7829505361e0403983d102fe3e6489b9182a24b44cc28082451c5239f48998501048a499444591250a8a37aa932d2650fbe0e043c15265a4aa498e2a2907aa4bf498431491b3075e0a5414d807302fe466492f9182a4c318c41d1878aa4bf06a405b525b8d52056c5ed91829cfb44cc4318501048a1204315862f211e39f42a2852b052a1c0492d91c1074e0a540ac8bef058646940ac8fb324bb481475c525b8e0235148998501211e0a5431781590c5614ac431824509020e9c5f782c31f32324470b80109f3325ec7cc8972a4b31f7c453525784560bba899d133244b467489751dd845a0cfc13881e8a26744cc3808501048a48940ac91dd24ae1dbc7868bbd00221fb414b822b060a0bba92bd1dd0a0248940ac91330e02218c6a282450eee13f492b86a724b226440085259a44a054c8e387ed052e0e9c1d891c907e60c04177823724a147263f688b92391495e12291eca3bb1404912815302b244cc3808863048a1ca43b991ed0d4e004414b83a723b60f6c03984971659476e2409126a30318ac317854502a601ca899c50122e6261e73a918090c714041229133100626743808863130e0a740088d2982b20eba431c7590eb6218a4c3c7010a02351439489871a521d848ee4d29890234a48ed8cc69a5325ec4b68d2912e539f631585452249261e89989870e02140473e87611e1a495666391989cfb44cc4c387010a0226746a284810e5239f48cc815b198e460c1f681a90b7602da73ecbef12f6006c4b689731cfa27224c3c803048a261c3f784ed1c121342928cb7d16ce2adc54c8ad103ea198a899c501048a2cb4884815902b6494489952538aee15ec3935251a3da1a8c353916913a200443fd8c3ea49f455411c8010a49b0a440f4524b9142227c3538e171001097e12f82eea39b473454f4e7d8f2239f28d9c29d075d351642891b31a894926008823722a9491e4eb808b011a02249024d458a0235146638b2d1fae279a316c1590d2a18b28aad155002149164e991552171490e0ac918a952f1a4c54b52418fbe4462917c783142e20126a2c70107d93006917810495072a0c6008aa28ed7285c8018d448a0314043b5523f8ea21d7442184a08a0320fc280476b8a02210c3b54d279a4e2a9269bcb0107ee2b3a3b5c50109021ca438084a10ed62ca45998d37165d127624e8b6c979f22cc5e745018e02140291eca8d13de2b1291dccbb15c148e6347862aa46f0cfc08f834682d305a422852358796350c1a25233816a00ea917c1a9245d48c60d085daa45f068431650038a56400a916d08d03d13ffe2958ffea4572afc1b08b0a98531a3c3178c290bb147f604891fd0d4a18ba914d2270d2a47f431752278a561a4431551a58f0a)))) (q (q (ReplayFast.packedGroup 6 0x2ddc692932123c62af41fa88930f8e114c6c489c917de3e748c18427082e475c58488cf20f23d626c4c29d182236243c2852b00da1e3c54386fb0d4a07ac20591549eb30fd452e8a15138e02a40ad8bef1f3a331c63991830a4a168c21390bb15ae1e3c32f8e0f20de33140b184871eb1114e5b0876f24f218d483686c90f520c2c14a8e8d0afe272441c917708a6406a990c52d2622054c3288630a63f21447015239a636380c3cf81f10ede4c5c432923923c54c5e322868f0be64c5a91cc6450bba17945a19239139e31fa98ec09f013228f425784e4a63707c43b78865163d4c6620a92fca5c7167c971479f8f3e461a878c0c721e11e7e3cf912ea62f48e44e785d0a62b3e6c98a8010a15f006485749e393c624e498ac7e323d54c4e8cd8b6c8f3f1e7c8a953118a5a11fc6988bd4a61f21a4572530783fa0a4c16444e7808a139a982c52d13e54c0e4348adca4ff055c7cd91c48f3f19b43cf87a9150e380a3cfd2790f3e4bfa8d7c5251fad403e292818100e51e7e0f8876f235e49fc97c866d150e0a543cf8e8d260648023cfc66d150e1e7c185829500e24c34807815b250e406c31983cf058614ac46785a3107242ec8408e690852031c1239220a4ff19b49868645189e489c5f7815925b6403a8d7c72903e219b48d79305211e19b4986927f053a0a6c983866b0a4a18cc0ad89e6a60f06040a986330a56279c734d2871cd2003a93fd27f260e19aa93fc15324fd4c362968f9b24e61992985c0731f9a0604195530982a618ca983c5250f15445688a8072a60b2ecc8158bef16560a544f38e8d24021f1c66a51af8cda49e40f891af10a54c0e3e39301842a443296dd273002146be3cf9274a267167c96d479f87aa0c2c14a82070591146e0a9862e83e307c428d878f153a49e45b58b75166221446c38aba8a3707c45be92790eee4c0412292eb03e244cc46083e51096222c7cd8b130a361e7a899c1f124f24c0454e8b6b160e44cc5778a0310962aea899d2790eee07c4980824525d6212c55d91af226644840d584271f3649f28d7c1f1260249e43bb824525d6212c55d9133235e4482899ca9d160e2dd456a9133014d1e7e3cf8aeea60307c48c352f182b23dc495150c79922431c4eb51af8852109c93e852b0fc246bc3c4525f82b64a1c63983af0d4a0a6c007479f8f3e497a96ac7d3096e1c32912cdf509111e7e20b841924f907c60f892790eee48943cf92f72602193c96a92f0a60349e40f892ff90ca2db2543d06d211d14fe296928a83e31e7c42481f087932a947d38a8683e34be43cf880703e210f44368865138e297454f8851157a47341b28fa71d8241e4191831f0a7e05ac1e452fda11241ea97dc5ef143907c643289c714ba2a7c5848851157a47340f852f990ca2dda97bc7a70a4a167424b864d0aad4bd604d809d089d4afe33692bf22614bce787906c8f3f2cac93c92250eee380c3cf8b28a5ab421c3d2888b103a41ec7cd8deb1f3e4b545cd91eb0a5a460c4b952f19d0e2b9a3cfc79f15194bbe0078eba8f3f1e9412292eb10e2201c4368a3913462b7c4258aab226e07c41b28af707ca41ec1fa841516ba2b120f8cfa706d60c7c0f88ec1077a14fc3cf52ed8ab61c32975c7a50a4a16743298556a5d314942ce8556a24341ec60391208e03197c38046df8fc60c1c20b86df08d94b9e0dd85ef209e1b4429b906ea5af212c96b52e5980e2c4a971c7a7048a4b6a970cfcd20f54b7e2a086f8a5bb0a5403952db8f4e14943238556a5b300dc01a8710a5af2894793c3651e4d4b563d292d3052a0f6c5e3901b12e638a47cd9273075a068c00852d39626423a968c7a50c9222fc2d0888b0a0a1ba40bd860d0c5e18ac0cc852507ca074a967c5250aad349639484811a4a0fb2041c2b701054b360dc86d0a5970f4c44552c983324b1e0b881d2a58b19147c752c392921222960c415074d4afe2fa85d0a57b12fc01f52bb90da2b7a95ccb7b16b6395c40852b790da2a9295ac6950c5d174e2fc85d2a56703c401d52b18bb613dc2ea52af82ee18ca956c2f9102d4aae0a8862ea553422485f52a7a06a21945bb8ad716121f248224c01868e0cfc1bd8c00a54b0aec1d35133a2662e2a951d06d0c5d3ae6217842b085a003c75c52a182a60fca94fc629253b11fc045529ba3062fba94cc7ed060e0bba75cc3f5085a10bc75c5123a2462ef275cceaf128a3ae48d48ebaa52f1a9c7af5295963e12bc5a152938fd620e293cc84724f14a46214842700214a3e1d782ef02b20042946c52d08fe1e0c2bc922e93bf056c4ef8beea51712fc23f52898c5e18ac0a9852100e54a1e0ad8bef1ee20ea4319906d234e060c942c5470cd54a0e0ac92819ee200241d445058dde14143764bb7976e023293cd2791d9d49fe0c183aca4fb003c75c527b8022004c00790a70bca26b293cc84d1c0549de008917ea4eb423c8d3c647234d49ce8a7926ea4e3273c2ed526f8fc633a204ac0131a860252894c84d1659448e293808c9ab3149c0094bb380e235624efc6330a8e3f341d483ad05ca0a82380cf4500e514065bb8a9f17122c2456b91291579129616183f28703277c4ba89d7235225b2122c24507da14042528e2b070216d459646658026056431944a58702129432791a3070212943278b130e0249ba252d27123c10fb61f6883f24e9) (q (ReplayFast.packedGroup 6 0x377485c841519ed249e3178a8702b24202466d279025e2dbc5bc8d25171a07c45c38c810e52470c35d879123121dcc3ba861b0d1e17e48a88abf10d207dc579903b225e14fc75a8b350c8a2334627421792c2259c5e589270a6e204410b88189d6b2afc2fc838903a2012c75a8141027e2b648b680b901b2472c1998321053a45561fa8de8a0772afc4e58a61161648ac1df821b064214f481d5153a2aa1baa8a8d0b5025f49e409792fe98d7020470e893525591ff65ac85e1167904be93c81f10eea04bc8c487fd22a240d44328b7716c244c45a187c91bb217842e28c6b112545460f887fd24f246243b9917b263e40d48a8886516ee29fc55e8b7f0f9237641b38d25112608548a9853f07ea497c4e48e29053a0ec470f81e8a2f749e40f887750ee61ff481a872922a221945bb87c9009618046928d6d1126129c89e915307ea143429f925f0afe34348cc88110f1e3f5a8a8c86516ee35b425392bf16651ff693c87fd25fd233677585bc8ffb4be409781f124f246243b9877510ca23343fe50d990a22af23fecb850f9235b46ec8893094e08541fa8d6b0d6631ac2e285dd0bd22ccc53f87fd07120744025869518b64012635c3f5042a03641978c6b15ad35ae34788bc919b07c44328b85025e49e43b987750cda380c3fec8cd0c0a19146928d6d1bb216f4253821510a2313c2e881730ffa3bac184838903a2012c13d813f13ee0b0c88892c11aa9238611590d8919b181432284970b3616f43758851189e07447754509842a05e614e81e8825f07c493c91890ee61dd40978e0325fe4be426d82490e5221945c289c7142a29745848b610f92214455e8361221a08546928e7f1ada4544253913d20f24afc953889307ea101c20281790d6617842e292d501b22ffc1a288e119920dfc0248f010372046453f41798bea14fc92f8bd1053a4772097c1f1119a49e48c487730eea380c097866d0d1e1a4434a8865183a454c89e829b254e109c6d783ae825f1814322872923aa14146b586e90b7a15fc2ca850910a2313c0bc80b301a606643fe815d025e4be497f8865170a30743e482fd221a204410a878f17ae09ec8bbc2c31f3d455627985d0a29b21b4535513994d621a453f5081a056357c89c4d6b8c8e166c37446b390ca2d0a325cd6b075107c68bb864b24f207c45b78729171a1acc3b790811a4a45346f28b7916422d8c59a866d22aa1a8435290b9082e2e0499087e324be32444e9514d83e22e346f2872903e249e45b7864b0cda1acc3b78b2121022e2c5b18b8d16f22cd44678d25216a2afc9158b81264245348aad049168945365c08b2100ce3d9450c89cb14c21a8435290b9060a1f8c14d914d0f1e197c37d906f02c607ac0f784831992235493780a905d249128a6c8391dae1e22840c6b303e2192c3b78b2116f21a3c5a28b8b0bca19b465e46b383e21acc8bd4dcd90a22afa36dd0b5157d1ace93c877709b607c45508b8d0c9619b45b78b791716272c530872922aa1acc8408851157e2e040fa83651f4e4bdc3c7879b0f3a422412286fd26421b6c5a28ecd1bea207e78e8dcc8db71a84352881e8d6745540f892790eee192c34886951192168485c83070db62a845b78b790d66361c55f46db860e1e3c5c087e322991ace34886952172105c5b78729079a46f436d8371094e1aca8aad27903e22a845c68b6f17162c2c1b58b3510a201ac55f4cb38c6a16f2325c1f122f607c4325915517022fbc659902b2112274c3d391aea2ab07c43258b3520da2e041e787a9052a4c348aa83ac8c97192c8bbc1f11d013f2e148820307c1192e0f8927916de2de43258fcb210221441f54fcb87622e045c58b35150e1ea416182bf07aa4c3455f922b1f962e2c5c08a870f524c340388645119e0c8418f80b903ea2a843b791550c6614ac2d188390f8e1f8c88690b91cd208549268088a2ab189c0ad91e913a53f2e5f789d31f964c52325c1f1171a192c6f2508183e22cd2325c1f10c962e04659cbef2056274c14e8e29075a068c0a9865f2629192e5c68b8110d22bcc32587a9150e2cd2325c64b261a420498a881f13a614ac659508182b2420495190c7852a0eb2840c15907520eb40d3829d13a602dc31981812509207e98a90b913a60a6c80d464b8c96469c32f881f052a1f843f190b902b20eb240fc295261a3a3480d89d28c2b185440f4e8583563a127bccf8902a638c617283a88db711b436d81d1009a3494286481fa5c61e94039888b02ea18ba30ac7bd11160f6c036862f1aaa0ae481592d11f361e14269881f0fc6176c37786e9238a071c30a4d8980263d9a40dc65f0fc638c2229c383040e09ea0f8c453233a362422981f11036438c424876f25761ca47bc87a5048a431c90c86a5262a45dc8aa87e3210248fc4f3517780de14949888cc713cd45563c1852d13ce460c14d90872035431e3d288bf25c63e76843888a9ef31e94589864f0c46208495d481b88a607c4424881a9b13114c6c481f09eb30ecc1b084489b132124336881ba5761e9498692d307b60c2c14a93072036279a229c453225d1e7e64890c713ae1ea432f852d20da3de2229d18724f24bfc8a992392636380c3cf81f10ede1ca44328b7716c217ac692932123c6114c92f89c9192246cc40d81592629114e98d923910ca2d842f5879f0e5207c43b78e03263e) (ReplayFast.packedGroup 6 0x3cac4088d6d03ee14dc2ad8f1e8047009c011919c842f17bc5934023a4f207c43b98775004e09144bf8023042e21242e04217842e149413892ce842f085c468888b1092263210bc849131a2124946900309b2468c94692292006222c83d8f9f2362004494d92d300721b6436e850c804725fc493802724f207c43b987750046085c292876a842f091429f884923fa400c95d83e5111641ec7cf8455081646c4008929b007209ba011d27903e21dcc013897f1092008c10b88d111161dac292898da10e4aea10bc2450a7e085c34785f9245218bc963915292ff008c493802724f207c43ba864f0b8219243278ddd229a4adc5938af71d3a2b7a4a8d2c312a11eb617181e7048d008e013802321c5018e4248b8e8047009c8ce927903e21dd43b9802300c618242e0c0d725750fa614e8f8884df084413d830308b22014890898c80c7018c93c81f10eea1dcc025826f0f1e3bb2137c3e900c649e40f887750ee6009c011826f009609143b58d0d1cda14321f4c06324f207c43ba8773004e008c13783890096249c3298b130f660c246ec85c1042a34342d3827b0ade27dc3c4429982b60232031d27903e21dd43b980270046249c0318b7a84e3164c9174063853209c4137838900960fa439482450f5a1dac68680628f5b194c58983090e1e1c3410a84a704f614344fb8d0d0b4e15bc3c4427184e20a663048b2e84e31f1c1378389009609c414c83e9938a072c840814085331ca4122928d0ed61e148018d0d0a4a27dc28684a70f5a1c448fe8215211a09ec00d8303001d09c63278b2e84df0e24025864911860744306898b0a0a3c843488695200a442c6a14023804646740134023804e49e40f88773004609c413789c1048a421c3298525235e4b3c66384f308fe275a138c1f10046009c14c88d107d2271432a827104dd0fa60f88027111637741374299804e192414c89c50f6609bc0a9908f0d221a5493e829b07590a66013864903e249e43b98245042e4a34913922924fa3e7c137c86d15dd008e0138023110e07c413780e500463ad493c87730eea012c49380271092400c3b58d0d0a4a421c59582991d5622f41f4817b02ea05fc00487b90f8206a430086b6917b0b0c15f827a85331f24025837f0b8221b43008adb15ca2b045708679208909be0118027110e49e40f887730c1a03940118eb50eea012c49380270e52091410b908710922cac13783e9039a05fc0a0813906fe03644368adb154a0a64560426f8f920afc1618c391e5637646b68215094e09ec614837f10da2b6c5528ae115824b5425a840317f235e2072c02703e23c62011ceb5004e07c413788d1111621243c789c502c609c459791f724f207c43b984db0eea092439487c90df6008c8378f2b1026204496c8dd91ada0aa41678537198a156c23a8cc911da2f2c479894f11aa2ffc48c892f044a12e407281f905f20a662018d7884e3054c6818f8884df3ad4493802724f207c43b9877504de09c44bf82990f1e22f48fb927903e21dcc306877500963bb63e48729102215fc2e048bd839a01b4306804b211e1a4434a8eec8b831ca43e48d2500c50a664bf81cd00de18340258729048a222c946922724523bb414c834906fe47dc3e4870d10da129c56d8ac10a1a100c82286dd066622f42e08ae0853304fc0a08d430186472c14c91a49ddb01bc7bc907b1a862e8421c497f938a091494692270ed61494039922912fe0b2414a828f10da40a2138d27903e21dd401389271d6a1dcc306804b0e5207ac4fb8271207601b41088eed0f1e1bea776c1cd028205cc03687850f1640342ba88051ff61a3c85b8eed200940ee4e28849200641744028f9f257509be582826f2076482c0e68153030a42060678b2ea07727143b5886d0a4a2bb4039829512fe0b22137cab90e5207ac4fb826f19a61bec576878f20362f1c00d8f89260e46bc0394eb583e2009c3278ddd257525fe3d9897f05fa41743c585751009377658987b30ca646c489049279096009a16ac51d0a42136210bc59b259d04be2d3850c804f49e40f887730eea1ca48c4812f16f22dbc5c38b8d0f22009c5b18217216a2cd416a8a810bde2f0c43481eb15e63494897868b12ce2d1449389d302b637748448525208d37760ad901b07520b9414a841920da4a6a4b3c53f13a6056c92f8c730832105c85c42d5825e1ca493c81f123122dbc5c38b8d16f2009c5b187750ee642d459a89cb14c23204692886903d62bcc897868b05aa2d147668c27124e274c054815b018e02dc06c80f10b8a2b6433d916d0b8e12d44b0cbb10669249e296847f094e170c386866d0f8e23364f98a8685ab0b5429f89d28d170a740f48215045a1c3c56c916d0f8e0cc41fa88e885ab056c8784217825e009c5b181f1170e49e45b78b8d0f222de450c89cb14c246243b984db0e522c2c8a88abf24560efc5e181f72386349410d86350c7a18fc1908b3511da2f2c05c894b0b7a12242ee86090bea11d48d08b450b861c4416a8ec2804f1aec0f8812f170e49e45b78b8d0f222de44e58a6123121dd412487730e52186c8e18c811a4a07ac4668b4522a22afc43481f715e640ec21e892715020d9c2f48725184e085c59a86450c0a16f405c8eeb0642009c1d8868b217e32a456c4927a25e0e240e8860d0096050409f80b1166a191491389270d2a))) (q (ReplayFast.packedGroup 6 0x228c1fa842322ea2632035c02b00461f7c12f8927109223fc035876f13ae218c44e866d0d521a4c92d931512e9275e3ef864520da193430a830b107123fe01180c90056097c47f89d710c61aa498a86930d4e09bc3ef824513b61dbc8ef9315041e0fac431808b13d639b492049eb87d61f7c710889e93b71ddc2d18839060a46424ebc7df140d23fe0118ddd04bf00ac12280c900461f7c45588b7105a275c1f589db0eee23fc35386a90d46226498a89eb10c64b3c8c8808b04be01cc0a880cb0b7a061430b8127016d097e4178c29051e097a4f5c6a90d4e41b4311920d1d3923fe4eb882d048a008c3ef88ff20562efc31792cf13d523fe39489d713b6032401188b70eee092445583eb005609143ef88070c36194483682a51d1a33447518aa916ee2c245788abd16c20ecc1b08cd3262207ac47f83e101520a1c7f0818707ea10cc224844b073a2b5c13c81b9028e322417d4aa98e52008c0648245005622ac45b89d713b61ddc12486350fbe41b47468cd11d46024415286d90ca24c3c8b2919b10d217ac61c8f6515522a9456d931104360d8447f84d30dee3f8451683f5195e43f47ea8c2115c13a8e7cd8e9c955321a45544e9d801e004c47f4cd1805641b439489d70192008c45583eb185207ac92c843123ae3a745848af119a22af274ed19b0df621a443a8aa50cc62b024edc023115603244eb83eb116e00ac12287df0ede276c35386a9262a083c503886323be4bdc0458c2900e639b60a880cb0b7a061430481d898530a3c1f049db80564bdc4eb80230fbe276c8158bbf0c5e27ae8f393152421278e90b815c93b7008c7f0802b20da008c45580c913ae0fac3b787df1d1a083c1f0828f22ea23fc7cd800f08662ce489f49d7804622dc455802b0fbe01ac3b789d70cda1aa4351931525e6496c4318975935a276c4ba904913d5275e3ef89a59e1e2a1a035c02b0192008c71c89a520da423c92d8863177e1aa44f1931512f625cc4b6806b139118566ee86a70b4509be0378071248100ae137802b0ede008c3ef89d71852185494b889d113e1aa498a8e6d11161e1415c90229cdb2c4c329830b0b4620e230ac0230d26192430a4c2980461f7c4eb892704de00ac3b78c2916462c346ee866d1a062cca6eec7df113930a601187df13ae30a2681d30f20924592431c52d10c5275e01180c91156214a137c02313ae2f8c45587df085a10bc98a826e98531a4c44e402b80461ddc015897f0fbe22e43b59315185242bc4739297113e0fd4211898c98531f7c45c876b262a3d142cb88e7113e0fd42118013131925fe12a80228057032401187df005625fc4eb8b1317c61e145cd931520452ce6434916f15532a940168ada93af0324429497f819200ac3bb8245004625fc45592eb16263e724bfc0c90056008c3ef8aa92482054c4eb86a71672008c61489d724b61aa43538e390fbe25fc1d887850536004c7688ebb1a4225ca614d315085e46ca4bfc02313ae1a9c354925b11320e9c14d897e9553008c3ef91a718c22aa494b8b399d72227a554c023155201bc9204aa9804601cc0a989d7113241ea4ebc0231fc231c475c402b80461f7c0368e8d134a00ac4559297113a227c35489d70c46222c15c89cc93af461476880131272003c814907f140625ca015c023134a1f7c746820f07d600ac94b889d113e1aa4710917e8057008c0158bb3134a0fac3ef8e8d041e0f8414789d70d4e1aa460e8013233d275e8158fe113ce2aa447549a580461f7c787498d801e0e02064c851019123fe47f89c892ff004c4f3427188464a62064c0231096032441287a70f52197c138926c924f1a8c44e48d1a43644fa138c7df02a64b8488a8bdb053a09be217889d252e07c66db917c819307c401187df04de032445c876b262a09c43b7830f107223440378bbf0b45234612a89268ed7109435488a284e3008c0f880c9048a09bc3bb92e907be23443b5804d04aa01b485787df04e21e123b5c06d070a03340e5876a91a30324122826f0eee4ba401188b90fbe1c04039859709e63a344fd88b92126227c211917c819309bc0f880230fbe23444bf806f00da42bc3c2898d0ede46044d289e70192485c4f3862f016e19b435180d9164617247988b2a931b008c3ef878511a225fc03690af00de09bc12281f1131a2694026877700da09c68118270931b25fc03680230fbe1e1446890af00de09bc4c689a5a62a1aa48f3862e931b0334036829f242e022c05b80f116562bdc91e8ade84e3008c7f0889f1c1237ec416827092ff23441378023124f49043ef8e8d1f361e0c8fc852d13ce49fc00786a90c5d23fe434896491a309bc01187df11a201bc036815325c244545ed842f0f060a7494d852d13cd234601187df24820a5488b426f909609ba3b5c8b911fe0cac235820d084a4c521f4c42f1baa45fa137cb3303e2008c4348adf04de01bc0bb818320f62f6c7cd83e9085e45fa36cd303163d170659c8b4315c23b5457c42cf81e600ea138c6130a1909be5d9924083e3008c015c7df005503963e6870f059e204a013c7cd10123c245d6402380463a040134023a4f2009c79280271e36008c87180268047009c8ce872924f207c43b984db004e249c011878f138a058c75180e50f9209bc61c86fb20de3cac7828d6d03ee017c23a89a484df1f2461c86fb20de) (q (ReplayFast.packedGroup 6 0x1fdc3878c1d042a061c0a68c5b00e62b5c1528144976329c45bb87291d762bc45c2843d09b6092483682a5192a1f1c3fb870f183a08540c3814518b62b5a0a2cb4316c22db438684b5096e39fc3878a5d142a271c666822317f22ec46358bff028a24544a380af091202f40fc913a992b229c538c423084a307222cc02300561dd43b989a511a61ca422c8a7122c92d7e184846694e33aec39488a70f8e1fdc8c88a71205618bc7e78157029a14943c0808900e633549004a71914e1fdc8c8906d0c9a0c242d38b5f0bba29c41c4804b038a050423385b7058e0ae42868bc709b12d7e8368309054a18d40c387c7087a09243948d6907622d7c64a878f10d21c3c5768a2d15c22b04111881324463be264ac6351ad20ec483683090e5209149838c950f020b240f591fb1902466a64ac7c70c66055c0448c9508fd2d7e1bc846703360d0222cc8d30846109422c84550026003c1e5801112e600e400d8b5f1bb53aee2fa92b1228646dc29f84fb1d7638243e387f71a8603f40d092610c5e18cc951829303fa18d43bd830905920ec422e88bd042a35a45bb910d16d93aee21188ff1a8526964d291489d73191462786051d571d4c2de49a58056008c3fa852b134a283c695c5550c55269629580230fea1e0a015c02b00463aac42389a50d4e1aa44268b2d0f4634ac96d917e934b00ac75589a5004644a43ef87a31f664c343c28f9b053a45f475ac42f250e02224d2c02322521f7c3d189a49d5700ac423802b109a49b2751c19902e24712736c5470c6530860088ff882272cac93391728057044c0158023184236545be8d2ba4e6197c0a98bda8f3f36543f6842d0f3e125492d4c2180463f840158023022610b4217927d18424a5a644c52b0eee4abc5df48cd8a562332610c0230056044c216842f24fa20947cd8b7c945f0f547e541138056008c0898c21145e26446ca4c218056008c0898c211b2a2df4614c7a5229d30860118a2f96fa275e4558ddc92d71fb444f47778cbe3e6a0f8c6350c61044e015806b95de21a45c4402b9842008c03588b903e200ac3948b71167e044c34992c513ae2c62089c02b004601ac45c884916fe07c459f8b67100e22343948b5b0bc230a43bb84db10a22dc454c8a2f1376294455b913506ca07d47d38f1d02261e6c5e5805f12d625342448475184e1f643864c29804601ac45c884900561ca40f88b3f16e21dbc58c8cbb0f8e08a48a449db949a4c7451a406b80d630824bac42b21224182035c85100d5207e008801312e501ae0358c2083e31a8c61489da80d7008c0f886930e5200ac011806b109232243b7897509b607c4336881e83e332243b78023109207c40158ea30fd63ae47f04c89804601ac4ba802b0e5232243498b711632275c59f4c89804601ac4ba802b161e32243368e6c99131ca4011806b109225d458781f100562d9c5b88b7f156e2c0c5ad8b19167e32ec1b087c700ce228c6e783f51cda19dc644406b80563b8c011806b0d4619b445588b700561ca475584db0ede207e71c8b6716e22dfc55b8a5113762d6c54c8b3f226a28bc69581f50bc237d43cd881e9d572c3c736cb71163232f459f406b80563b8c035481da5ea28c2035c06b0ede008c0f8881d1b9e22ac0158e6c9d47373c736cb7f19ff2adc668cb03077e4942035c02b1dc600ac596802303e220746688bef005618bc3158159139e01ac4558b6716fe2adc581836100ce33fa035c06b0ba2373c7e04cd180562cb440e8023116e22ac0f8802b20da0a94668885119fd340e5848b6115ae2d0c3b58a7e99ff22dc587881d11561ca46e78fe123ae0fd45b88b3f184e3222668d06d00462fc47048dcf07ea10b442880950ab20a9439491d719132d9c5b88b7f156e294450489bb16062d6c58c8ad1195e3d947078223014930e60fa8cd29853249c95892971fc21fb48d641f183e22124610c02b16592ce63e387ed128a2aa6008800f0026429c65d89ac93d72cac5918cbb1619276e3518927252e3f843f688ff0129275e67f8cba931b10c444f497f886630724bac6a3124e4a5c7f087ed11fe46ec2fa809491ff1a8c0d381a300d618ca3b5c1bb001507c6015914880d74ac4938402b80461f7c01588250f4a01ac12a81f084bf073c37741f180461dac44e86a71e5e4642064c38908dd01ae01587a9004601ac064869324e90326011802b104a01ac32f815317b61f7c3d280c904be227435386a903e2496c009926883e31aa43538c610c460ea4608842d03e1097e015865f00d6054c01187df104a249c3d4878f01921ca43288a87177e18c433686a924b614b44688ed10022097c4b9876f1a563aea468c42d1922022a12fcf67128a429c0089049135901ae035802b00461f7c41289270f4a1e3c0648bbf113a19b435486930c2a1dbc1e4886904be44fa1e4c3c915cd185658791e304df21a456e8ae915ca4124570406b80461f7c0158825124e1ea432f87a5019219448d38b23252e227433686a900d61dbc59c88d104bf330460e406b9666340c586402b80d625fc01187df00d622e43b5931500562124064826f04be218c5df889d0d2618543b788390e02307241cc8b91e5d1c0600790291da23aec4b983b91ea1185601188b90fbe1ddc30a830f1071097e01188b904de1f7c3b593150c8a194438086150ede165c503876b1336) (ReplayFast.packedGroup 6 0x14b414e8088a10b21547089081a10a22c494b90810d5249da840c8b1210a22844e18dd5085e457283fc47105be11aa754c28505020b7412340218ab600825ccc04d1fbd231e462838b061e2e6435b81ab118d35ee41d8d7b1069325e0078013002221044b9460f8846325a1c6c38d0c1e3aa24b5c8b112d526b60078013002226b2838c7a3229d41ae2a785a6a0c318340e386ec9bbb22dc6ee4e1193422cc2398c79503ee1bea023c731008d00860108e10a0ab1cdc65d43ef809641521b9c37307dd41060ab9040a077350c81d4d819b0208425f0c09b17c100a62188028808717c40214d418e9a35027eec3d71fb9327e3f78927132a327c44e86ad20c141963f788b3113a1a4c34e889f0356418620587270da60b943c6914f0a92404282cc33301d2039c88d4fe9804a3fa2708ce411c21415e00992049cd3056c73450558c1247fa62dc03918b50fbe1c383eea0832fdc90e503b879644726c0c9f71b01039639580e49fab105c8de4be1803e3f52014c7fb0051296e3bf8be090bb296c42e4a478d56291a5ecc01317b132263538c888a37195428d50298e7a376a7f8c73f1fe1408e3519056a01b10ac832500b8eb241c27e7c5e320813f2e1b08900903701b440d48d18fee234276ac69f1da9114e18484529f83496c5f74c7f8be631fa7ded175205536de0d58db69f670de488545df8bbe41aa6b3c5f71acd368e11e8da28bf71a3c2fd4f9f8d263ef2561c31915853e6e049900a9f2306647c849b188f626c2030c2c700c1294e1c48a529d130fec7444f8b813602742284f898cf606cc3654f678f9a09343874477896a11da28cc7cb175911de23b85c30cee14623eac4050faa224a7acc7a31f353d5644e88a1252e1fb42ff4f5185d60a0a7a2c4d3186d3cc63fa8b029e5f1f1c40b4f2582a202da790c5130a2a3ddc2bc8d2f8516229a60bcad7153e473460b45fb8bf6175469788b31a9d3c7e1fb835517b9268690d8e7a8bff17fc04a81a3034e49c4319476b801e004c42f876b00de151c4d04aed96123a5c55e417d95da05f43354aed8aaa2bb20bec18302fa11c2576c54d10791cee39d8a948a4f2bb42938b729e1f005c3b58632828b051441f8f0e9e3b0fd43724f0f828a210c9364f09801e25ca24ec49d15e13c1e1a68a0a9df30ba41234ea38f9232ea635c5550f89316e01f808d025d2b96008915e903f003c40f4ad383c600f24f7c5d50ba2273c4d4c62b20aa18ca442c8af114105160a28f1b11092466153839c911329c45074885828a01aa3b5c5750a61149e5828ad313de2a6a282cb3f17ba29ea0efcc85114105160a2884903be2cb219bcae515b62b04570876b14d50a2e0489178850f10c445342658122005c293815d0c65077e0a2802b03be211c3ba41df828a211c0a2802b00461dcc0ef88ad0c9214147de87f50fee3a8c31741df828a008c48c87f50fee077c457884918b622820efc02312321fdc3fa802b0ee609240a287291092212c143862f205618ac0a185250ef61e0419b91d715be22145c781df1736099443f88a084cb05340ab807304ca02220efced10516077a442d2b118d6350a19bc33705d6003c6a189a9068e225c44543379736068480f4287828a212c4248023162621f4442888911420fd419b8adf050e2bda2b0c5850ac21b22143cf590766334c17881eb05920a1c3c08f070739278e457889c92330514011889d114e21f443d8efb0c5e40ac5df8b9b0f0a149490e91eb13c50b3629e92de851724e41fb8eae83bf2bdc1d98f5903be0b341ce41df988e3be4555844125ea3d641d9844b06420e740b281df051624ac49488fb11e2246449681fb05f61e4c37c8485165627c45918ac5184e409277cccd315553bb61ba81049dc7024404788009dab22ec7aa4bf78fea2fda75dd1a71ff618aa75cc1cd0dd533f62bc9058986702d467e86330a8e18ba0a2c145109a2ccc0a2884d2435116e8f5921d0115102629589f287db451c453414580561dcc1f681450812116c59944098c8a313c8ea850503323ae20a2c45b1666116c578802b170a0fb43ba82490ee6008c75d87c7186625fc56b8b7716da2d8452e8a15138e136c3948e7f0e1e1c342538ed5168612dc25a902517f2088c0a284091af243620a2cb6d14ba28540a28bff0f2a251c244906e92ff2284176897e9dab17d48db4ebb87da22740114c958a56283a62dc42524ed23fe86e843318b5116e011802b0ee60fb4450889d11fe0bb43e383f50e523aec8c884250866325422d91650e1e21a43868a2d15c22b0425b84b517f13aee3fa914891ff0bb447f92b1181641646a143efa46a03d480f42b9939a0ae41f74d97833a069c09f4c9590d22b6c6cb8ac087db0fb459983ed243531ae31781a12561316e007926897b3003c0088f8b12e52ec61c181ff065529c62928bd887db0fb48a449a5884a229a22cc423114d0fb64d2802b0ee61dd4011845911761914627862b0a4a29c41f68b6d0a06349475c4a718c8a18ac8158c4f0ef61e041228eb91ff6055c428808907d609960fe81e904ca4c1a1f6cc4f07da140e0d188a687db18143228eb910a20fb427e8503114e3b743e286eb07ea102c16082c5035e09ec1a48869195e2b6a22cc9a500561dcc26d87750492008c39488d3087a3aec22c8b8516ee2bc45388bb10c5e18ac29288a70f8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c2d486a90f7e46848bd919f2186155c84483a6a387106c24a51c19092210c35386a90bf61a4c4698d9b0ff646f68bd915a94eb29d456049a9935214c4463806f1aa9468635386a92341366e6cd90729d6b229c0d188c70c6611f438e4d2f8ff234ba604c7e5181116be00b815b1d6a04245f785af016d076e217815903b5458621891d885470a8c8b04f779eee33da8dbc069068d45ee35386a9002529ae53588d11da2442e35387f5119931c60078013007129ae048910a92f723448bd897b1da2056c6384a5f95c22b045ee8a6a85170a2c21a840b14bd0bf614782fd05dd2f166fa8bc4a363038c67751a58d4e3272638c6a718e13e1e3f98f86992b1fc464a51a189a20e3a8cfc11308fa0e3a88ac52d10bd41963f9878c84cb18cc315817704c922ce20688b30d522a2621792829167103405388b30d461a9c544875d215a4194007842d238142b600c801109a21fec70a5065881a22cc05386a71cda42b2544c40d11661a9c05385fb1512003c21691148bf700446ea87fb0bf52a2620688b30d4e029c5448e6d91a22cb2544c0131511362e3fd808b09821c72459c8b3081a029c8ae8e6d20ca362c00888591939362e0538751116639b4053840d22ba362c856c013215a1b4a6c5c40d014e1fe404689a11b16341a736c0a7081a457400a815b17de003c31987f90a5614746c58e6ca2bb10b47f25065a0ca00440538d731659419620680a715122f3c6948fe500252f3e3fc84cb0e3922ce20680a720ca22cc3498bcf193a10b48ae519980c220da630cb1318c1461e3148521249545ce584840315ad44568618cb0a1fb15dc2bd871c85c345cc1d742dd85c20b7438f50c385c60b9c38f4b3b8406445253bcb3b159a1b9453b4f8d852a1ea43c24f55942614b45074d3d82b634f45f74e7b8e3620da618c06f18612b2e57e8acb1c1e2ac2736cbb30cd60a840c1901a9ae714ac3f88c109a7b39b469e4d29871e102c605871e83b7041c0ed81ac951300f401f8722938718ac3178159071e11f401f49a189962ed2422c01300224202378c7c72571182e8618c3e8bf71c7c11c81e71a5241ca1c7c72305d61c72089c5750ae21c72053c113081a22cc3498bcf134210b421789c3081a39ec42088451ae620fc089869313422f3c459889d08563e342fd8f550c16029c2ca87f50aea1ba437886330c6a056c88892c9071e43f45808a8915fe1ffc58250fd877e4662053c42f085a350c00780a7071e43f27aac40d1cf621046b9883f02261a4c459889d0f8e26845e78f8d0bf6461c3fa857517ae18ac7aa86350435270e94b89c322bb37548ae519997ae21e28c3c42f085a26b440f89451a9a429a87ec42f085a0fd47689179214e1b944bb40a7885e10b41fa8ed121fa45e44a280a725dd446e2b586f0a23305640d39280a1a715c4285438f80960e3c86950f1a51e0e9c1d782bf2541216e800885b08712d9615d901a95172d1456c8abf0dca2a0239dca8b162a1cec5b24f5596022be457a8d4d15fd22c673e807290bb0aec1be83ac90b70b7c41d47af8f4649ca2ffc2950f5e1e2a0c0c18102b24a1c8d980888303023c04890f08227044c20686a313423e3441f88450bfe06044588f5523762282301c41b114117fe351883f10ba3b8c42d8927114210b42158c0b0c0617fa771c09117e210bc88d8ee2830302440c046038aea180a883c06f00da1f12847c9bb141229445e649b3936628045248bcca10300fc01d85da9c630c1469cc231050534b671883ac8c07180c3194bf784223aa2441c5d10baa220c2618bf699ef144c288854b0b4d31d657b900715552fde4d388c78c6634e431748c5884e33da441c5d10baa11f43b6c9a70c650e2e2e889cf0c550df616383f283ab03e463a417d9106421c2928cc68227044c59140839a5a020a089d18710aa38448408b2d17ee461c42a8e1106fa2cac6b98113107e2314187876d0716231c0be90af211e18bc038806d0f520f3c0ac9273107a11c41e585a3149e0752089ca8d158a0d34883838d0225441e562901516190df65fb88551c2210541be833f06824bf403780710f4e46bc88c84dd220e1db44638fc8a30f21144208bf710aa384441f8b2b01ae2aac5948b2f16661ffc54651858a5618c28c1c42b06d145fe46880111baa446a8beca7100e5300e3e28c6b18052fde4228bf6a2f71aa475a5015895e40524e9ccc713a52fce5f98438a2f30f2c6a18d8d1d5d3f1e7e387d8a2eb0eec70e51739ee20a828b7c3ff05e6113a8afc58d1bfe205a8a9c4b50e194546354914d885e22825fbc84117ed06de0db86caa287450c367514783661b3a8a1c8930886205a89dd2cd1795392e0dd8e4aa253100c1a5905897ef20fc5fb5121983a4476217911a9e133c2488d881f11a323440ad8bdaa23705648d9910a9e1310b46ea842f00263c22885c08f0d5243c475a50fd885a10bc49c50f18a5a1992468c7f705362344296878ca1c71a9c7f9852b0fea2ef43198bb318d643761d2878887d310b41f44bf797ee370a85acb3f217e429a842cb71217e25125fbd08510aa384459690bf216a2efc5fb90d9976631aa85ad0b524ed42fe21687f719d142d63548180a10b20fc8428dc2a15f14ac98487769cd3075c0bd8f788303023c0ac862f0c66151c6308bb30cd60eb40c08e69212614c400c82a0a127) (q (ReplayFast.packedGroup 6 0xd4a332c86916ed16a60088d9a86a7452c42186a30d262c3c33683530c6a39641ec435390860aac2d483530f8e2e4c3498849151116a635486a71b6e10b46ea915a86a7210c1558b93113e0d4c2408849224d0d4e35486a706a611e68bd919286a7210c424869311a61efc351885105561dcc2d486a709ae0d4c23c8d2d075e0ec422f845d05c627dc051827d24a111e6314815b0aae022c8448d1c86a711fc314852121120ea2155c84d055611e464f86e51172322445b86a313ae38ac3328fbd07ea1fbc42186f10ca241b4326865f0b461e14746914f056a4204369883710a210cc0ce875b0722359c1a9833916d62e2454e8aef14162aea19cd1390ed60f2419c886910ea2a1418f476b96c22bb457846f1991238ac7de87ef0c5618bc72a85250346209422d86d28dcb213423c82ab0d4638ac3328fbd23a2268432291d3189e17cc0d38eaa8ccb1fbc351915d119a2fc43694479909a21248a4847905561f94351915d23822fc436984cf0bb617442fb860b934e26622fdcb6d157a3e9c54f44798bf61994327884305561b9423c87c70c15199623c87fb0ff21f1c2fd82ab0dca1a8c421862f0ed6068462c88491512199462b8b828ccb2c643a18b668c1733445be447985561b9423c860b099e1c72305c6a31d6a34a470445fb85561b9423c86a322ba199437887f91a7a17ec836860b0e2b10bc0ac8f708c171fe438c8c130c1517ee31789c302b217ea378c6a322ba210c5f88d9320e6193c8a846e58d46474c6278c7f016a068426784cd182600fc4d48dd51c1111e639484790c9e2f5c378864f10860aac3518be71c12249c46984250da6133c2d685d088f3210c3bc82ab0d4618ac3178f0d08f226f437287f90e2a48c43b546e58d4618bc7048b65034610843a986d30b7a133c2fb89a70bb511e6351862f0c56210c8ae8bef02b23564840884900221fe46c942ab8dca0aac3228693189e2efc8158e2b034613442058a268557213437287ef055611e4715889d1f7a268464484d1144e1c7420582e90eb620940d184330f0a4a8c149823e934326847aac7ef113a38ac421906d0c9e10245f388d3084a1b4a4d0ce2b0fde2efc31789bd03461b4a23cc6e50fde0aac42186a70d520f845038f55134228ac23c87ef1f9614b42688a2708160b8c4ca88250f093f2e8328deb05ca26527aac6a70d5242b437287ef140e0f8415588431f96134442480170a5a45047aa4fcba2c60e3a668ccd11c0a3c1a668cbd71c0a33427c4c74916293ad60488eb49cab18ac0898e549e3f1cfc5b54f07970a1cf45b6425d8612119c12e82c89cab18bc0d18d289a032d0c5848f1f15ad0a8e00a83eb054533465c28b6119be2c7a5f3c7fb1fca227421188d296cb18bc31588a7034610d411a8feb0da52a265eb92b8937b210c3fd8fe5113a108c80c4479a342014400b919f0e3a1c7c8da863108f208f42de815d222221441c8861702e204da2c3c6d91c0a48544e38a1516c22d0c58486cb0d923e240dc85871ca9268645c8f52893b381424e43c990d20f2237fcb6b17122a745778ad51e0e2aea372d14b05570aac3f788d107c22334715842f0da50f8635386a90da5086667f89c714ba28545b08ad716862c7c5b68b09157a2a7c70791cd0dfa3f2c7fe8219090e2f32155c9bd0fca1bfc8ae8b651fc210bc44e88b70836210c65c83e10ca2075c3a783f523821d6c02888510b5a3b741c8900519a22b5c5a186e505551c664d0801287c318ac3178bef02a60e841d28d590da6284c2b8851d0fce01cc56983e08dff2d944de86a70d5242b437f906d0c461c648ad882d885a125238cc7e51b6e45ec634828d0602209417782450e3211fa37fc6a90d4e42b44de86ff22b621246ce808b1172056c6638d2d0a62214461846ff937a2d943f28db722f631a44178825105a2a24314847d0dfe0eba544c24508fe18c42ab871902a62f9c03949bd909a26f45b28a89048a3c3468087be95132d944218779137a45745448645189e18ac5f781591ab22744856822f0ff23faa544c843137a2a247fc864f1b261fe469e88c702b23f427fcc843137a18bc5f781591092364c3fc8fd1a15a2742544c9bd22ba26845448012937b21344de4d9ba2f627424dec6a716ca210c3bc8d9b22d209144de91f122f5366e35486a7215a46f45b288430ef21a9c3fd82331b3613443934d9b90861a4c216908b179e2d943bc87fb0b5247c423e863102a621243df88d30aae42241818fd100e52f3e836864d0c9e1894146924b11a52d965b2884d1b3619968ae91d11e1a2f3c3324d9b96ca1a9c3549167071d2d964218d9b22ba47047fc87e51972227445388b9085e41cc5e79151109a2d928a8c1130c552d9683983f520da2d9438f88511dba08541178cd115ae383c5844b65811a056c31985690ae21c8411f830b106e0b1c5b24ff99b3645447fc51c1a2ba0cb46e7842b0ff24bc48bc5151a2ba19148a88c4e9ff3366c8ae8ff90c9e18bc8a8c62b17de05646ac81130bf627427fccd9b22a2106c6cd88431b261fe469e915d25063fe28a8c8431b261fe469e915d11a645447fcc5fb1ff1366e35386a90d2621348e087e51b3641cc45c88ab1132214486182dd075e0e9c0a9837d1862168c41b43c196da0f049045199a0da1934312828d0602168c8cc83aaa383470442491c30836) (ReplayFast.packedGroup 6 0x27bc1f6870b005a382421280950b5a2efa132c713109209943e384a904324c0c43487c715c235344268ae689530aac42482650f8e2c5c5ac8b7316ee1d242c690e910210996389826507da21240ef870b134a4642132c1df005a0aac5df852b04ca193426a85ab0e690fb6389884903be00b4155884311a61db43fa84a907da22847de81a70b950fb638988490db20aac38988490eda0d4c1f687c7114a21a491d48a585561c4c424876d06a60fb43e38cbb168512a6155870b0e262124016876d0fea0d4c6a1801309a630dc254476d9092210c46981df11391c4e01688490e160aac3b683ed0e261f1c3fa911d1a86004c7a28aa88edb00b442482ab0e261fd488e89448e27077c42488431b251c2e0ef802d0fee1164421802d03be1fdc37bc84921351996426881e8c2b0b6c3c241df805a1a9c34982ab108621243518b0f0d5219b40ef86148c2f1e2415a883689531f1c3fb903304310d4e3328ae883bf23444d68945197a429a016c353055600b4322862b139e31fc016835303be21241af914887db1ccc39b8b1a86bf22ec30141df90862df4424914906a600b41af885103bd0d7e62781590c8a18ac45b835f0b3e16642988d59085a22921afc8b7189e191454b86ef0c0e4b220efc84306a600b43228c4f0c56056408f8b9703be0aac5688b711376294459f8b1916f62adc58185e5077e0c8405c8ffd0716181c53d905501c60d7c3e584a912c10e2e322884d1e1a16f208fcdcf085615d483482eb067e36bc1a38399023e181c2de41df90922dfa016c84316fa21440ef864f229200b442181df0c9e0e2c1a982ab0836249c30b402d83be0e2c1a982ab005a16b44f7402d83be193c1c5906d0c6a0d4c15587130e760fb442692630556210c015835316e226f458c8b67156e2c0c5688cff043600b4185878f0dee1c2c0f5876c8e171f1c704883707ea15fc707870b09c11db6386870f094e08543b6473b88561cea3b6c5db0ba24884095827c8e27210c4698d931dc622842158c85181646ec2ba85db0bee1db22c3c30b040e0a121f6c1df0c9e2dfa1c5c1df0c9e4524428884305560d4c0ef906d0c9a0e2c493864f08364a1c1e786350e260fb47b592a920a61f1c40082910c4e15e40468e4f0b0d249e20d90e68e2710f4568884d161e2e4c5eb8b7f156e2dc443c92d907b20f1c59f8b1916f62d9c72b8d5b184e12bc6d980e50da203a40de46f182b634f478786330ad220dc15a82bf20350e2e4218b0f07161bc421588510556201c446884d0e251bc615583530de11cee1968dcf1ee21fb43f5815922f11bc642688a70f8e1bc2389c6f116e226f44ed8b03172e4b6459f8ab715a23ff461387131f8d1bc65b88b3f163235345b3438b9086077c32782ab11a60e2c1fa842d085e10ac4288b03172e1bc4568803516b62dfc55b92f516e20efc6579007232a088c1908c8302ca06cc05585591ced0e2e1a988a083bf0d4c155862b0c5e273c493884903be0e2c2ed85f7016a06844d390a51b9e45220efc84903be452210ccb43163e353477341df924e077c1a9862f0c562fbc0ac8d59043222e420d89a9114508664268843124e212442883530c56077c31781591ab2054c5f782ab1352373c4ba83f5074a462c2ac851d224601cc152821903fa07a410a8b710e7626f6396873716291cee895871084331cec10c49a98fd6462a4bac353114d249e8a588491086077c1a9862b0c5e2fbc0ac8d5913a200442ba8d928de32b447078ab68c2f38243e3884d0b0f2e4c54441df86a6077c4248423181e0aac421884d114e2e4c3e38a8883bf077c42483532292127e3f6842d114d077e04983530556210c42488d303be22721a9c84316fa0d4c155884300561a4c353849f20da1a8c354858711720c3437886171af5161e1a982ab108600ac349849f20da0a9431a88490d462c3c33691c70596161c34986a70fda10b48cc449f893e452a466c321156d127e421849f16f91bc63f688b9060e35ea24fc3530d461aa435382ab093e22e420d8d9d113e185e4a290a7135a1f1c82a449f8c2e39d48848cc7109a21440a9848106a60aac421802b10921a8c34986a90d4e26a437885a300e6127c8bd8301106e1e3c5b8906f16cd1bc62488c310dca274230bc84d0d261a8c421885106a60aac01588490d4e135c3548617065a25d48bc88950de2168c4cc806d0602249a378c07118621daa30bc6930d46210c4288353055600ac42486a709ae1aa44d486f10b7a185c46685a3133201b44938f8106020c2c6a18ac693331a9c03987c302a620dc4198631113214c41d782db22f5233635486a700e230c437291bd0ed71a9c35486e5085a34b40ad88cc8de30aac35186a70d52210c1a9869310a226a401588490ed6168c4cc80730de2249c185839093531fb459c881f0e5a25124ccc6a702a605fc3188d2d22f614c2378c5a316fe01cc37880510616249c3f6801118e1249e6bd883711320df4952476b85561a8c421869306a621245bf802b0d4e135c354806f00e230c4372876b0de20e4c06388cd1b6e2742466c3a9074e18a494e82a08ed7013c63880c7253e34b2378cad10ed6168c03986f11f260c2c7a887788de31dac2d18b390de21de61858285058a20da3b5c07118621b945fb8cfe8de32dc459f8b19202a2a62372c011052e37541d34353909a))) (q (ReplayFast.packedGroup 6 0x210c468917f1b2a45ec1e5800f214e36246dc803f003624dc0178a27023f01a48bf811f10a229aa08fc06911a230744a29179005a136c4268f0920ae32040f784f31bea12244a38e990b89002e5588a6715462ab40058aa680d300b442180690c8a1a4c3028c4f109a212431587bf023e125c6a882450122024c2ca85710dd21bac28988bb02e2074c039885100960c5c8f6835f054605721afcbd716f61efc1d283a105922d9c0f58bc316f9047e4249149005a01a432286930c0a18ac2de8c4f10a23bac1e780b9108605641af811f08f22df208fce65023d11e65cb919520a60ec446643cf8b2a15c4375812d0a190d562b8847d118d01a6034914a85cf0e2460a406990a201a216ac42d1cf901a64268068851b004c62d4109805a17d430480150b5d01a64218b7d021200b4421806920da193432785ad0b6a364c38a82e7051a10ac94388a111a642240ef8f6b10020a445db428d908600b408480690c9a16b42da864f1b2641b438a82e717261f1c5eb82a50c6a0a345bf888318da0d52146c02d021201a432685ad0b6a210c3278d9320da1c5417382d5051a2002173c7f90b4e0b9a1aac879156e086c1e38a6907b20c945288b7b16ce2b444098e7f1f4e13aa16ac5790ade0b52146c0690c6a193c836828d085a2f5c5bf8de910f101a6084802d108618ac3178bef02b221246c9857520d20bac1aa8eeb0b7a17d403483cf1002321482988a1068e0ec44699089156e1484534808b1c3e385a1e7d15d18410d56084862f02b2210c4248d930c5615d417590691a1a2fbc01686090b7a0b9c4008c8520a6228491b83b111a60f3c944808b1c2e07ac29e8ab685cf4574609801118e21432005c1bb06aa002a084c84d10862df435486a708f22144084889b05ce212424a914885cf042417388491136140c65891488a07210c08487fb172621248ed88492292210c08487fb17262124281453d8cc62b42281c2e711360e9c1d883af02a618a43fd8bd70d521a9c17587c70d462adc842870d094e11fc0458e1703d6129433186fb18022b32084c1090c9e1a9c3548503001e20b48a445038d521a9c2d481090c9e4524421842d179e227a27bc47d1bf513ce29e85370d9104264248109229113be0168843068e157403482191a1a18c226ac6c916c112868da85bd070211660458c3f04720e2e27b871e8703130423f43399bf60b56285850d00961dd2155cacd1a9629da10cc775009a143a084c6a90d4e11e442882ab085a042484481df9ef222c2084c42d113e0aac0ef86a90d4600b40388497043218c429082d50ed60ebc1d8845d052e0b8c04582bf156e0cfc0848ba914d20c8215fc0c70c1216f210cc42d055601c46c0802d092e227c421884904321aa435386a30cda18a40ad82bf08fe1dac04583b1074649242509250857f125c2ab806f17ae129c27984ef09e216f406983391722286c7d38381074e117415f88c515310e0617182db04fe2a6219cc5c3167d0afe22e846120090aae4218849085a234c44f41df909210b435486a7005a210c44f88d3057e0aac298908903bd0aae46980711b02493c045815b196234b417182db076211746d482ab24a10afe24684c10e4e11fc171918685571d8413e421990921efa0efccc70dca022a028c4230fee228a016c84300a221245c4802d235502563fb84590ded00b6028802d108623448858849223a49f2028c1df005a01446ee884d03be01440168645177e313c04a82ab262e212488e81a3114e1f1c10c916510d22b745738d4d15c1086610c8b76812b214402888490c8a00b45df8095057e1fdc8c842bf90860aac0ef8051109219143158c4f012a1d4c1c58607009e00b481587730a4a2efc453840b057e116c8c842bf8f1e1f1416082c504fe09961e485fa812b210c155877300a24c5c01681df0c8a40ac5df8849150e234426a8fc122fe25ec7849179052a0f2c4a289ad18e2429c5ec8943126e006c1a887ff17864bbc0f5827f20ae353415f84830f960e9c1fa905880a3214413285cb0556210c015802d0fbe077c0288e091f7a0ce42698095034e30da19cc7df177e14ac328906d2046197c2b58616812b00b40ef87df1c123ef415589ef0bee134c04a8c370862182a028c02d04ca1f7c0ef8051114d09be815862b0c5e14940a6865f23cd014601682650fbe0aac421802b0b962134137809103be275c1fa8fbd084a06740d18433034e4a8c3858b970f523a34028838107220ce4063813684df00b41328c89005a077c13285030b961f7c15588a7113a3b7445c903307ea10c48a78b970f1e21a4987826f15b6086c35f8cae8a07210c587802d03be09944eb82ab16ee2c7c5a184af0db200b40ef826513ae0aac5bb8b1f0e6e210c01587df0e22140c10a8091005a077c4eb82ab16ee1f7c31992a30e1614b43d48e8d153e022410e90cf15ad1c2e31992a31dae1ea418588368db3210c01681df04ca275c1558b770b962bc45b0802b1dce275c58f84af0e6e1c4410a86d91912307236ccb1f0e6e285452e89c7157a303c5848cd303d64734182827f04fa0104027837f19e228dc8128ad68b9700b40ef85ab8fbe3e3454344d5805a2344885884922410fb6704889d084a234a132c70b03be00b4155871304ca27bc1f687f5012a16b4254d02b0c5e134c0d08c3687db0994155871303be) (q (ReplayFast.packedGroup 6 0x16cc3548e69085a01a43f68849005a055c1218397200a13d40cc81df00e60e8c93241998aae1e3c67f85fa82af01a4421802b0d46033c2d9842d10921a9c016830500963f7c2ce81df094a09fc10a8b711b4a2d9a099c711210902c61c0899f0472022a04ac305224901a603480950d2619143158525108600b44268849189e2efc30280b102a23f0405981570b7a471424087f7057e229c3c783ed076e04cc1a940b190a202c2099d06f262502c603480950d26313c016884d109219145df902b0162210c30281330902074c88e8ebb01122e6c0cc81a1052638ac37586ed172615fc27f88bb0b76229c4da87c723ea0e6415741d38796004401f8a27248d04ce03480950d26313c016884d109219145df902b0162210c30285bd01723bac0e9911d038e3b540d181a10dd638ac4538c5d0afe2e4c0a287c709b214440258133055f0d0489f852704ee466a0e9ced11a860f2c93e8c1d002240ec01c803f144e144480e8775131624e2058c08f0fee0cdc0e9409590a202c4034884305fa0abc2da8095177e451431742bfa08247e495142af85fa00b40588497093601a442186a30d4e1aa42d3800f11a21fdc42485b10b76283c31480b701b2118c15f80f1055e1dd45cc42bf893621242d884970b4e37f415f848107c22e4c24083531a4a0e2c0258fde88c70fb412287c505820aec1778215046608f437f8e3707e111763a28a9a87e30cd453a8ad6848b0914861878487db102c6948f350e4d0e2e83786fd071647340fa879115710e2e54f879115350bf601680b1092e123424d848100d2210c17e838b17260fb442485b50b6216ec04a862b0c5e497488e8089079e2e6c0cc81a1028a0a4c45388a10baa1f1c3bd88d31eee0fc48fa804c87e304ec6c882e70692117423182c903d60d4c1f88d2718322a0a1f8cb6d1d822a7a1f6d10b06710f865c18b6b17121e441db43cfa43e4a8a155c2ab20de2cf453c8ab5159e2c0457480e320110aae1558ab2871700b424b848d093601a47aa8e2b0fde2efc5cd8d291e6a30fa17ec02d0162123424d848100d2210c35186a70d520a3442485b50b620e2c1e780bf0fee0cdc17e8775009a3dda1e7c84300d202c4240802d093612341468849071616ec2d886a90d4e1a8c1e78f770072004484687f70f0a1e3c1db835320de0afa1e7c497091a126c12287750f8a0b140368d5f1a860fba151c6a90d4e0a8c00843b797062dac6c18b7487171aa435388d122fe3c246ca894524063072146c6a90d4e1fbc61f83e1142613b463342199a022bc208fc70d16ed02c603480b1023e3d54327864d20da00b410c85ad0b720a3400b8395028a0e2c3fa85a7001e142c6e884d8871701a442186f7114e1024212800e851b210c03480b1023e3d5442685ad0432193c326802d051a051419c85a70a16129c1db853f24c200441c583ec876f047c2d6806901623d54326864f04320a340a2802d0672169c28584a71086213483684d9260a0e2e3e3838a872b442c88e800e87172e4c386835286bf2d0c53f8abd15ae0d9c6704339812214ac42f428d80d200b4885917f223a0a3210cc069108602520fec39304f9047e428811e83a7023c468815c823f02c431780691086025408f815711d5047e01680b10c5e074c77585bd0bea210c0348095109a21243158d0d0a4a40ac5df811f134205145c984d90a1e086401c8011029a068c03988a703fa0a4c3e391f2857f466c773411f805a02c431781d31dd616f42fa85dd108601a404a884d109218ac8158bbf150e05646c9917922fe35f485a8f09054a49f460e8d8912ee1f1c3f78ccf06b600bc00d873d0f22047c4a288110cf603943928e1c83a700b431788490c563434034852520562efc30482bf0b7a316c067917f1aaa26842ea814509b2142a058c8490162074c03480bf05471fdc503427395862e5c55d40bf8d521a9c8c840b190a2074c42486a90d4e4644421802d00d21a8c0e980b1109a0a8c42486a90d4e1fdc1398339002a005c6fd80bf0862330415788d3043213bc83584dc817f1a8c6fe8f25017d0abe1188cc10aba234a05fce19015201a43fb88430d4631b45c986a90cda37f405b862913e6285c507878d07e21e3c29a82e505b6420c4698467069201ac1a98c47242a298c89c828f055e02fc1c58b85142a2db45a1873120de1bec0f78bc4855f0c8489c828f06460abc1af838b90d232a4570435f942a2db45788b4320de00341db8bc486730cdc6fb82fd0c621dd40268d0d09ee143a19bc06f00da283c3e2852d240d0bf66fb86310a5a1494045807303fa08ac916427380d21fdc42186a3005a074c058884d0546212435486a70b6646d429685251a1a13dc286850b043209cc135922d2396022c86b80cb00e60bf41fa8edd08462e8c18bcac310d2297a151c6090b7a46d42968d0d06710a3e56b80d390d22b02058c851005a01a43f783e1062e074c42486a90d4e1a8c421884d05460d7c3148525071616f405c80d3019602c470c807323f20a3c16382c122c201ac636800b0846119c17782330729002e5cb800b066e3d8c68140d381a6284c0368c0323d50e2e2d98459016e37f4777823d07150d7e8da878d0b7a0b8c861876119410c5e29683808547182415f85bd0942033c2968525142601cc84691eb058a35c20e9c8490d521a9c351866d00d2) (ReplayFast.packedGroup 6 0x576016848d0936210c03488490d521a9c3ef828d0116423492b8199051500be016800b091a126c24086a90d4e1a8c336884300d208dc02687df1092186c3cf88d122fe0e54784897b1b7245e48398d89183a429c4a28939126e00bc4a18b95077e41bc19086630f361e747808eb703de33244aa847711a9002e35486a7108600b40348237009a1f7c424815d0016194483682a3109a188c32f930510361e246ca83cb183a31c434482b504fe1c02005c15d10921aa43539191001601a4424815d0d46210c026821919822f7c099c3f517460c5c76e400b82ba212435486a7232201a4016804d25ee002c082c65f241d002e354804d0432076403487df005a076c44c884902ba0fac3518843046e21341218105026608e419b839318da0fac00580b9030a18a43c68a1705c61e3c0ef828b879244fa121c1511db50866034802d0c1216f4067865f23f249020edc8290c29057635486a70d4619b4421802d00d208dc02688490f3e23448bf839522f6362449c8c711b7200fc28785110afe182466c89768163045c50e404d90a202c4421802d00d208dc424804d0936125c0ae81db0b6a18aa0edc8b920d235442cb89af10660c343e141d3809626d20aed14b005a013424680b100d2057483487ed0fd618cc69e924282bb00b40268497108601a405882371b9e0574328906d0b6e0e040ed824305fa074c45341db9b9e01a4424802d03b610b46a190e12222042c42e86f083b7373c9438e09021505760588dcf005a013424d8481108601a442482370c5618bc6a88571022605640a9859721c244440ae91ed03a70fd40e98abb168229f456a8ac317b9074e5cb850515a1057630482430a2602e40258b7d1f2644d41e04109846a41d2026d14b016201a4426892702ba02c4421802d00d208dc14582190ca241b439d82fd021201343f581db18410136421802d00d208dc058821920da1cec084828b05fa05744248381009904260348849005a04240e9404d872641b43288635046e30842cb804d061620dc3c7837d058a0aec1d3827d1dba08541aa404d809a143c26284bd007e0a4492883b119fe0e9c1fa850084330574058862b0c5e2fbc0ac82190aea308210cc02d00d2210c11b80b102ba08642fa85dd0c5e054c0ac8bef0c560a2c42484db1b9e241c4538c2107ea3b741d285970a3a448c2b88ac300e6143c152804d0616480441b82150f1e0d541af8b4114fa2f7456a435f94ee2b2c1af83250c7e18f45b88da520de11d4244894d103a017a1aacb7d22b20d7a145c0b1108600b403482370c12074c1458159085e0e0431988a106aa208c28541d39a7a056c0e98632851702c4034802d108608dc0ae8609043241b439d865110920a2a1c0c42f114d0a2e30481d71842165c28a804b051643841c880b9021604ea145cb7d078233fc60b8abc843318ac3178bef02b235640e980110a6200fc638859d1bbd074e2cb90d282bb210c0348849016200b4049808f0fda303c0e9865105160a1c0ae80171866231c3a9824304320bf601685f51105090e0eb8609048505764268843005a01a411b87ed03a6023c058828b10be19440ae8355050e303c424849d057e040c61b8219a272381410c42bf8c123d5a145c0690162127a0e9c0b100d2303c3f6808f0126210c0168237109218ac317884d114e0fd416f8edd086210b480587530b7a18241c982bf03a60a2c0ae8507002e26e441b42bf958646fa058c85105fa16d40584265809609fa11bc7590055055e13282368163213442880690d4e1aa4058800f0fda20e403486a70d5202c400782fd002e20b4312863510862124351866d005a16b42dc80b702ae31b46fe8381005637ec285857f057d0e0611e899e82af02c417e85ad0d4e1aa40078017105a01a442488430d4600b41c0802b1bf6055a1c0ca2b093908e62188238866f2aec5778b41160e2b5453e8ac323610bf635380b10d52003c8a5801700d22124016815b198e10b41d485310b3a15248e48c308163214405842bf9c0a1352058c6a90d4e02c48ca423795762dac54e8d8716e90666218823705dd02c603487ed107202c4016848d011621248a4884300d21fb4016849b0d521a9c424842d0dca0a5c1d890f1046e0662157c13b136a012c1c840b18d521a9c2d4884d109202c48a4429386fe012c718424387de0e4409d40b1905a01a43f688390162452a11cd0d7130d077e13e89f705dd074e182806d1efa20dc2838bf704560a0a0abc51100961272099c99f0eb208e46c540b190862df40348843005a1a9c35481330b7a02c401586a30c12378c21687ed1092055c6968f71075e0ec4618829713ee0b8c4cc83470a0e0e4c754925082af1a8c01681330b7a18246f1842d0d521a9c42181571b5e261a0abc02d00d21a9c35481330b7a02c4421842d0fda21240ab808b0dca0a5c1d890f1033308ac9284157805a182442183930c5201a4015842d0fda212400c847f09e213e40ab82430332054c0ef8073074647920abc77917ed02c63f684591c0e11f4058413382663bac7068d2c826710b442480cf02663dcc6964133819e16cc35486a70d4601a4424802d108618a4058802b0266022c6fd86e50a220ec4252804b24924942099c84316fa18a400c847f094e1a8c21686a90d4e055c6d792371f2608540994157894e210c3518629019e)))) (q (q (ReplayFast.packedGroup 6 0xcdc253835506ee0d7e425835e86ef03dc7dd435f86be1c3469b905e86bf1c345744355857600b40a2804d114203ac19b887d09510d4e3868b2a857701340758145005a0cdc71582bb193d08f65bd8bd7047a4ae219bc00f10890c5e96987b3052a0f6c80d8bc7062e38a48404317885e37540099080828b002c0a28b30860314ac60684091bd6287c38f428f914e405c450428b8f9a0a2a0a2c00b028a0a3c9364145805a05143fa804d0a563bec44e4157964e2bdc5558e9714dd05160058b23108e002c5c7802d009a275c075815703b22e4c14783010f8e05146a48b2724ee2cac57b84330e1e27ac10a870d094e0c5c1a3833f01b203d41a4861314de392c5d54317914221f48154301809a03ac00588ff114d076671587ef08661b4a0abc847005a07643f7804d13ae0a3c0758b9300161fbc3e389a3147227c456f8ac524ee2cac38684b702ae2bdc212888485fb087412b41d983b201344f180eb051e10d4171c89d057721f45cd42af8d82205a151c32d08563fcc0c09178851f0a3c016804d05461fd46448d9285470a8c00583e8855729c433542a3851e01340168181001603ac7f9927685231fd4148889c851f0a3c01642918a562ef49698881052a1e22147c0eb009a002c14787f507d23f2493b428f809a03ac0058381114e227493b852b177a18cc44090dc831f23b46648007031e039c7ae428d965e3f645fe88fe8517088c3874285973a08d412290cb1825091611a90f2831f2ffc46a80e7031d090e1218b8308ba2da2121cdd71e822a7211ec2431e3e2c72099c017047903ae0998125009a04cc01687f7113a03ac047809310f647aa075c2450fee229c44e82e501d6453a122c08f222a022a121c73d1f1108f625f905a8473213c55e423792de1f6210cc67b1fa5077e48181f883b70cfc776834683b301344534157a2a64092099c00b1cd903ae82e88812555013635486a7009a002c93b40bf944e4652035c03301d50136016806b0016029c09980bf132a22a445a87f711a22b7c57b8b33151a055c11e804d0e3e2aac3a8835d14162ca20abc00b00d6029c01680bf132a22d457b896b165e04cc54688d115be22a459983b513fe2b12099c75f1f0d02fe00580a70fee1aa435386a305d20b946948a270f1a1d746ab406b805a01ac00580bf115e183a035c06b001600b405fc8d124d901ae01688d10d46002c05f8e11171e2c9c595800b0cda0b2c3518b2311a22b7c57b884b00d628e44d18aab06c20ecc66983211d163adc51d81ef0bcd0496005926c817f02fc082c00b166102fe005802d11a22b7c08284a7017d041657b87f7144e3bbc10a8ac52426034e1ab8330817f002c3518b8f00161a8c035cb230cda170a034cb3115ee2b7c5948aab18722a32026c377214100be9358b2e805b2cb4005c02d00d2002c34988b72589002e034804d0fbe00b4421823702661944836865f001622e4092400b90a204cc8368069009a1f7c328865f1d1a4c14017800b108600b4424810502ae022403580bf0bea03f42ea40bf914e0fd40ce84331a262e5c0ec8ba3017e44e42e080e301a5076630480c7055d0666077840e82af0134421802d00d208dc005802f0266041442487df20da194432f81571d1a3a720abc5970a56185a099c04d177e00bc00580690fbe09bc4248c1d2066013400581058b5601a2017c02d00d2013497b802f0ca2041205fc333051d00be428804d11a2023c005862f205601a43ef8287108600b411b80bf181e024c424802f0902126c0ab8b97026617d470485d507ea0ba406c80b5011648b41a981eb033221a41998ac083332db439686fc82af01344688849108601aa099c02d005e126c240884300d2002c317804d20561f7c1438237017e303c468808f01264bdc2d8810508b62274453806d02a21e3c41382e901163c84916821300960aaa05fc08f012634a4715402f809a2344047800b0c5e1d4c03487df050e303c0168849108608642de85f50266229a005c843005a01a411b804d0fbe1a8c35386a9001600bc6ca917b20e6429c6fd80be824b0c3441a40bf80d200bc3ef918d00d2239c7578843005a08dc8398945117202fc240849b103e1cb483786fd0f1e07d474a92ee817f0044638802d0a2218244bb8f1d113d00be03488b90c1d002e428804d00d200bc005906d0c46206a017c02f109202fa005c069109200bc1f5802d0016126c24088430d4619b411b804d25ee1f7c092819902ae033c44f82df05ca453c6c7883b0f1a1e3c2bf8629030a06bc03581d9172241bc3fe41d986a641bc3678b5682af01a402687df005a4bdc4218237024a06646608849005e0fac005848d09361aa40ec839304860a3404593150f1e055c6cc8305045613fc14141998cbe01cc1808834824b01a4424802f07d600b4005848d0d521a9c02692f70fbe16ec082812503b2090c0c2808b0c5242343c64125909200bc421806b00d2013401692f7020a01b43ef81db001616ec424802f07d6123424d88430d521a9c351866d046e049498a883708b61e14122808b042215fc27f8185081e374c0d780d901e209fc5cb83f115262a3c0aec5e10d9d0496034804d005a4bdc082806d0fbe076c00585bb1132212401783eb0936210c11b878f02ba00540a88243016e084431880d902460494078877f050a2e5c177821507e1) (q (ReplayFast.packedGroup 6 0x63409080f10ee203bc095876901ee03cc011876f0712012c3df81db007607fc47082911a85076e0908275025603e442880ef01e21dc401187690096006425f81db0a1a122c1ef8073040e114c710824684eb0e2406681cb0f71076e13a847f0a8615a4299418d825603dc07981210712012c0c682a5097e143488181210712076c3dc81cb0519076e1c480cd0236076a152c03b03fe23846a184c30a1a15b4626418d825603dc07980ef01e21dc401181210712012c0c6811b03960a446a1828d091600ec0ff88e0852331e481f418d8256214407b81210712012c3dc80cd03b6122c8e581ff11c2350c63c8dc282570e2414880f5031a033408d884b02560a942ca859b1a8610740ed42a5824203c41488851109604ac6e18f7b08421a741b9412b90a203bc07887710046036409542a3897a14320c6c85101de03c43b88023024203641c4818d0f710a665d28b328523214407780f10ee2008c09080d90712012c1489005031b07440c640238012008a148c1a72222212c5dd926c831b212c095cb8f02162c8c7ed8b2482173da45b040f181de048402580f1012203dc0e2884f069e042c00c8bae821704841c480f1038a1ee407780f500960ca475440f181de04841c4804b02161ee414881cb0256350c2618e27097a15e42b5818d0a2a0054078884b1d52091c103828300e6119422b84971146370a095c121052203bc1c4804b0606294c14181ff046204ac07984bf0b9e4202085c0ef02420e2402580d1018a033408d82a323960a6428884bd097e350c08583031a710a8e00c81ff109e322c008818d09862eaa14cd1cb09160f7c0398309053103be090838900961d8409380ef1a8613141488513018a15bc6528c9b021503be3b083890096382c09080ef034e071404487b90982033428985110a96076e1ef8b5f00e5049e119830305050486093860102420e2415182a506560aac20d83a908ce35bc88881a104b6076a155c2a30712183409086090c02049c15282ab115e002418bcdc916650aae195820717620024238846b0606106c21284211a8644444258661030a01cc2c9914914661fd428f8d4f0af90a9615180090712213c09386010c1218342ee80d907620f8c1e682ab054a0c3c45c89af149e314c212840a855700243b782a5854a2d0c5b08fdb16a50a9647b8d68854718244258dc285330a641418467067a091a14cc093011e0c0c141840b08cd0a461c4804b0f72144c28881cb0a960a361ef90f900e504ae1238093011e04aa143c84b047b21446e1418d8076042c0ff822d050104ae26c80170215049607781c50f810416113891f1246236404086770962170a075d07d1bca002457140a7912a225c0d6402d917e3e3a005c18d03160cca004c02d00121a4c0828c990015020e3d48dc51069002e016810500160494075800b80121a4c0058083114249dc0538008820b04ac434802d0016041456f852b0fea00243498c1124ea18cc982829883b3004c57241579492213c51241518fee0a1a0a2ce2b08620762095c009115a002c59941058016002401688ad01d62ccc005921a81d7002c468911d24ed03268178dab1021029e3248b9a810700243498f9f05da2282034c1c5019101363f6898c801300244208009009a002c05380830fde227445a8e2b181201a445980eb02563e1468981050c5e17540a288610e3d04160058009116603ac02680a7010638ac3f7889d116a01a4604812b1f0a04143ae871f0c5e05165d990d9143e1e12095c1d90a56200c6958c94820b002c004804d014e020c3f7889d116638ac7de810509a2216438e4105801622cc05391a5116a34ba081c47d09a1020e005800911664524034c83f001304140268157028a002467e80690016020c6398bbf067205441554083801201a48a44009801601a4075804d00120a8c596400980d2055c0268009005a1fd47ac8d9280571d3c38e400980d2055c0a2800b00121fd42958c731fe6438c608815302b60e94046865f178d002603481570122051402680090056106c70492870f8e1fac82d823c8057051402680090ba230dc00580691a0e055c04880eb10a62ed414680150206416c095812101061474315854d005615f2041cfcd0656020c59d402b8f8e1fac11e40098012002c0348157028a03ac02684a7098615e42b884c90ad638246c9862b0c66106c0158bb302a60e94146866b0aaa20dc188885303fe07a410a8b71137a1c42004c00b028a01a40268d0702ae02440758f61099e1fe48d28719083630dc2e88d93051a00543f381e302061c74429812b024228bc19583a100110a36075804d001602345f78bb30542277c630901a80d3211c0ab8145009a2ff4075800b005a1fd42958c73177e3fcc14889e3204618d45898f851096129c26184cf054a46045c98b27051a2bdc594802f161a01a436884e51fe209245f042e398ea2b1215dc21714dd055e016804d01d6051419b8157223a04920abc847009a05140758337005a0c5c0ab8fbd0576069c61b84d306ee129c219842513ae2e4c17187c706bd0b8e0a2804d01d60cdc1718157908e051470487c7009a00b415d89d701d60cdc0058b9302ae040461b84a706a5055e016804d0016051444280eb062e0cdc1aa8c5901ee212c56f921302ad0d5615d802d009a275c5c981451c121f1c44280eb062e) (ReplayFast.packedGroup 6 0x1ca41e481d9061e04c4141894507121cdc3968977135a207c4f3849b0a2217d476c90a6817f0f2c0088013001e00fc08680be82630c3c61788b90eb61f946bd410d826204344d68d430796317c757800914860f046c4834524fa0044009800f007e0edc6a180130022003c173860913cd04c608689ad1a860f2c62f8eaf0012290c1e08d89068a49f41ca80130022003c4a18039126e0e844bb80ef07123b441a883b5017204c41918bd103d6429c078827b22023f6c340845708ca12d45fc8cf511450ed608683b513590e867578009148636241a2927d0022004c007803f1a860e821dbc97707433b641d090a6876b350c1e080130022003c0e583ef13cd04360048a43078236240088013001e00fc6a185df214e0ed40048a43078236242ef90a709b60d140098011001e04341db861917a10ede0048a4310920eda1f0c5a10ede144a1e0c3a5078242e21e4c34524fa0044009800f007e0f2c39487330e4625121e0c009148622ec0098011001e21bc43389651392465420d83d3113e3f14603877d0cba222a1dbc86718390e960088013001e404a1cbc30f0ede378205fc0bf12890e5600d8345908649da068c59b1bbd006e008800f002617745e8927d074a004400780130072350c853927b1b7217a44f3897710a23b4400d83b703a24bbc4da80b9064607d4332401b80363abc49c927d214e17a44bb80110026003c4f383a50bba00e46a180d1027206bc4248c1d195e100c43390b900122572068c0b91f61006e49c927d214e17a44bb80110026003c4f3927b072a006c1cb85dd007e00e4068837f06ea4bbc76882f7109a25cc0fa83450a22144c240857f1d82205c4a287c71c590d169778011001e004c00d8973068a1f1c4248dbd17b230721a2c011001e004c01f83cb0e05034693e90a70bd225dc0088013001e279c1d285dd0072350c1e5813f027a0d140d780d107ea3b446578fe6874b17740088013001e00e46a18349074a24e41b0836d1da225dc09e80d113cd0e962ee80110026003c01f8d43074a25b42eb83b78bba004c008800f0072350c8538db90bd2262c4bb43a5869217740088013001e00fc01c8d4306de25dc09f85d703a236e21cac0110026003c4f3927d0bba0044009800f007e350c1d285d707290e961d2927d0bba004c008800f076e2f446dc43b78bba0044009800f007e00e41db83c117a249ea1e0c5a10a190ede2ee80110026003c1db89770bd22f4485343b7928a12040098011001e214476883b724f61d943b789731afe4bba1dbc0110026003c01f8d43137d0e9693e80110026003c01f8d43074a26b493d85f1076b279c4df8976874b49f42ee80110026003c01f80391a86144c2d08db90743307c4f343978bba0044009800f007e00e439483a1128a0e9493e872d0e6e0e5a1d2c3a5135a17740088013001e00fc01c87291082210c5d543a5874225143978c968743003c1e58011002600fc6614397903e26b4288849b13cd0e560088013001e00fc01c927b1b7216843ac8512872701b414a905c8717279c0098011001e3f9a1c0ccdd22de45d42284373a07e44bc83687dd1f190a361468b4286bf195c72343558b9e06a41c7435380c2060c2a8847b24aa01ca1a7c86313a50cf60048ac915f62d3c5a687df11cd0ce6520800914c10cde4338ad900122b2216ece710fba40443c142aba0ee350a146ca7f051a2b5a152c1a3086d0a462b98120851b3f3c5c64275875a0e9c0d1900084bb0b7461d42119ee233941d4420996162afc80e8b8c840f21ac5a641db81c6178c7ed41b793f634c4982418d8f26410a093c63b036d049623a84b8824306a4078410b85060a04184821081e732945ce841f181503560258389024e03bc1878c2314a60f2c0e280f300da0b1415b82c3041209742388d97034e182409b80d5209a042c38d84f10ef1042e28788231c0d03ce02580ef061e0e246118a53045e03cc0e28c6f024e01cc108810b15a61304247850f024201a423881a702fe04da090c82321fd042e1c480c3024903ce03780710b3a084424c87b71cf6143a077c84b01de182459980d7243503be0778389009604f44c5827505ce034406281c5109603cc0858121031a076c1468299001210340118206851b076c08580ef05ce07140258389027a03443b0884f024e004c5d542079fbe144467b854b0b0e01ca0edc0ef00960e2409e80c501e60b9c0e2810b0242063442580d104ea262c01f84c108fa0a64004840d004618ac6878fde831b176425f926082170634079804b071203bc09e80d104ea042c004840d0046076c18480730b2614748e7851483b70634077804b071204f40688009081a008c06282750506294c0f1803d040e12f48828072831b09d40258761098a144c2c98073040e0c24529410b909603bc0258389027a034414c40f3909603bc17381af00960e2409e80d1131619b40798e270ec21dc40118dc30d562e3c08586cb025723dc59940f381de0b9c0e2804b071204f4062898b01e2048495e804b01de0b9c0e2898b01e504860ff88e1002103ce2eb80f18d62002435b40ef909606340ed812b01ee03cc07780f10ee2008c090827502be03e41c4804b051a0a4418182e904f6114c0ff80730076122c291928a8523350c21d84c3079a0eb414a829d00e600ec24585cc851b108c63c8d4283b7))) (q (ReplayFast.packedGroup 6 0x11ac23882df0625117634f800e88b706a4007445986fe4322229c7e10fc6003a21dc72b0f964bb4408440991b212145e543ed8ede07f2100c7f104010fa63c2878d0a9214ba1f0c379194d0f3e2138ff484a30bdc3a08250871f0244049843686030eb41d381a308710b76217842d001d0aee356800e817f163405f426f8f4a2d32065c0cb0111098e8158bef0111097e14e83ac84b7232412f420983361baa0f8c2bb16610666007823f24a505f687e838e8117022c5a4403f8a92404401f414990de2b7a089c7f3001d035620c800e811b176c2ea84c70c31022e39e8b4e81130224046808b001d00fe3bd871c807b044c3d28b8d007a21a4579403d822600fc01e81490eb61f74187883b0f4e42243d28b8d0f52197c1f8886716aa054c0be8c2d0efe393406a911707563a841fa8a8a82fb2e344338b5504c618c20a4c1130f4a2e3432f87a70f1e00f41f88ad90fba0924585886716aa054c0a4817d0f1a0a6c0cc83bf157e4b840f8843882fb1e945c6878f16c61e8c3ee8b6f17160d5c4338b550cbe058c4038a6113961dfc88b8abf0436019c13c863d11b50526089865f0f4a2e343c7803d0fba0fc456c8b8b16160d5c4338b5502a61e9c01f875b041220ec0a4877f1c9a05f488b82331a5a2afc71181fc82932e345b1886716aa054c585878d053606641df8abf25c210e40a480911af50826089865f0f4a2e343c7803d07e22b645c58b0b06ae219c5aa81530f4e00fc3ad8305105605f40cc83bf157e4b8442d81f1835618ca0ccc1f110f105f63ee87a5171a197c3d3878f0efe05f4295852d02a6445c0078abf077e086c224863507ea18bc6488cb10d4a31120bed0111ce1044e01f83f115b21d6c3ee8b8b1d2a20cc41a8b0b05e20d5c0898b8d033203f40be419996162b647128af282fb1f743ad803f106a0c2c0398113171a0fc456c8b8b1d2a2c2c1ab830505e220cc01e8b630f0a1e0c2b48e4d001e052c0a483a9076205fc0c1845103762a0459a8609033216f484989b082930fd40d3819d0892113c1df81bb157e2a041c380cd0f81044e3ee875b007e20d4182830b10661e143c185430ad201cc0078f4f0e3a287c808908704da146a01fc3f115b21d6c3ee8b8b041223043d28b0b0f0a1e0c5158f4f0e3a044c10a822f08fa00fc007814900e2287c0aa887f06ae34d41d441498eb608243d287dd0f0a1e0c7a7871d045e28ac089800f029208541f88ad917162304585835700e60e4c6cf8af2829311f401f806f00da05248088a1f0caa05f45fa4209971a00f4467825b0f52197c3ad830f03860fc43ee8a2b1e9e1c74117820910ce2d5413783e1215e0c02137c86716aa003c13786a5079e2cd2137c4d108fa0534131d06d166908263ad87dd1e9e08541f88ad917160fa4104425b8eb60c3c0e1803d07e22b643ee8b8b106e0fb410a871d0ad6168c104c0d51d422a047198b4483871f743d3883701fb150c3c1403d8eb61f745c58209007a03f43d3859f106d03f65c58209117e00f43ad8a2b03861ea422c88bf0eb600f451581c30f52197c3ee871d04b603f4007425b881240fc0a6c14d0c61070e3ee88370dc61b742cc800f04de0b7207ed227207d00f61f88ad90eb620c4414830b060a00f437086e701fa01cc0e181cd001e2a0462a8b450bd2038c3ab40fd860a1d6c3ee8f4f0e3a098c3c185450a46044c28a800f09a2066c2ea403d860a0c2c3ee825b00e600f4498800e807b1f743ad871f01220c2c3ee825b00e60c141f88ad90eb608bc13187830a8e1514291871d007a177437585151bda134201ec03d012210ec6f680fd0baa17cc59a443b894e2d1426885150c1a3dd42e3425b86161d6c3ee806f04b6114c3c1425b860a003c401806f0eb60b72104c3f115b21d6c3ee8b8b08760bc4187830b060a2c2c1ab825b00e6082400784390b3220cc3d28b8d1c4a2bcc22c845b21fa1bba22dc1cd21524b241d442098fba1d6c104871e88b3469c81f425b8f4e167c419420987e210ec187830506161d6c3ee822f04c2096c13182090f4a19743c287831066222c50f8543210d08265c582f115b22c2c1ab8215171a389457984590f1e1e9c32f882b0386116c55f820904362d1431a8ded0ddd116e0e183d7261609b4377420995b2082419a80b901b2038c09b8a8088b31f743c188330a86114a21dc75b0fba20d447a883b0b3228ac007843b0f521f743c68453881239c221dc75b0fba20ec2cc88350f4a28ac00787a90efe1c7c50f8b350cb618b481f440f93ee09fa206d089083211b2204cffb20210b9e0e8860d05cd0fc611a83ed8eb63d3a1f5cc730a561a8431581770fe2200c4f98777138a31aa1f4c4c51c0d0f86049925321fa1d6c11f43c991763d4a132cb290e7a2cba0fec26503f90f0615a8312876f0dd472d43b58c1a012c1f0400d83de000c006831f02d639221d2c86d10de0e86585800915f5042621884330212003a1cac04b1cc603e468d819f19d90e2e0198035066a27821a2c38918f50c8e2f086ca8567003c34e8c9884f710cc00741d995f63c545484131912621ac3e48b4e821b389c67b40bf837617b43684011863e1bec37e832302d60acc828400f8022004c007838b074a42e4004903c807300e41d290b880730f046c4834524fa0044009800f007e00e46a183cb0012317c5218eaf017e) (q (ReplayFast.packedGroup 6 0x1e445c58b63157e04f4766810b1f4e2a8209ecb8d170e1e4455f835517161cf437d81f515422e0409e825b16890d561e3863f10f1096e4e58a610e7a1e4426d86fb03ee09244348af310ce2d5421e8a190df20d5443c831d06360fac29b8e7f09e6206433d825b05a643d21f5c1eb0492136c21e8a6113962864476868111ca252c02484891bea19b433d86c1150e387408c830901ca2a0436c8a5286ab18f4476868112961af4912413d971a2e1c3c88b8b0e7a2e0437d8b8d0f2221a4579886716aa1cf40f586f90902152c34584d316f1042e5c6886915e6219c5aa8b8b0bde2a0402583891f062b648b6813d01b20cd410a8b810dea042c5bc83eb17721d841aa410b97161cf437a87071902008c0f5868b021504f602585f510d22bcc4338b5517161cf4615813d16f2008c64082bf03d6031c345912c8da7105c50b86a38a4a4bf2022c26d03590016740800516de1a8c5c64005970e3a0402286e10dc62e345858b8b0dca001410d86da800b12045858b21171a2d8c53089cb143218d459a863f0c7a214455f922b077e1b4c2d188ed203a2394482894b0172012424485bd000a17d40608b450376320c6d684511d8a37fa372c6e517151b8e5c68b8b0bba2cd44268b6f0dc61204372c73d0df11b8e5858851157e48ac80e80b91966086a370ce81170e2cd45c687911d7d011602286dd9d9e2dba351c84d1b8101165c58b631d022e1c3a48b8d16161e4467d86a30dba120459a8483090e40a46e682f50f2243ec2c685eb0e9229844e58a1906c20efc10d901d03de18d431f80b9199223b42de88d511ca3d6c0558a81008a17dc2728b450ac6171433d8dfe8dbb1e443a486f88977254425d46d98ec22de2369c7911f4d05360c1817f029a14b405b46b78c8a056495a434f869e208483641a383460052358c9cd04bd15d63c2878b0aea14ba354ce17100909d61d3827506020ba438f46a7874e10a4213800e8d472e1c66f8b628d3b227c6c7889c8d271f743c246898dea215470d872d007a2de2342c6851a5a18bc3188573001d1a160ac8bf4883b10740078b5f046222f21f3c76107cd185e07c86171cca288c34b800e8d03204440c82a905a637ca1d0c66f0cf20e82335c7611949044e8d98c911ae605640894665895e2bd2330d0c31c8a20da32cc6591d49197644e889f085a0aea32cc867155e00244328abe8c5b117427645a58d32174488d85a48a331f3428c462985da46b2311c89f113a10b422e44b1a1b612c44c6800e89db13b445040e18d0a03842e2422b860a023c0258a4f04560b3c6a34619857643841bb800e8c2f1a6c52542d78e220b5c3864615818e04f215fc4bf091a0afa149c60100960a4c68f81c51cc6389c00742bb8d560aea305c8c9061e182a309c65b1f1d182e2d08ede8bdb22dc6ce85e788ba22722f1c41919f1176634b869b001d17363ad82350e41172e45c92928b831a94350800e883f0dfc21f417d8bae174407b817c883b107420f800e8b770c3403945b788ba228a114c8b90fca08a21b8cfdd06e210546538bbb0b6b16d40d080148b6b48cc0d080168b6722ec63b44cf8be6133c2e840fb839203ea052c6c90d9614ec05240278f96202489d80268b631f747a78083143d00e64438038868b0744464834488f715cc23d45af8cfe451a2d5c73f0b1a37fc8af88190fa22ffc0c6456583a20dec23744c18ede366221ac4c10fbe1e945f1914f096210d2064cea70191096e2b282d317fd00e618785a10ede0e5c41e87a50f6a1ef45e08bc904b6073c2bd8e8508da0bb401c45a9817202da2d1c79503ee2f0a2c3caef0abb210c56f40eb81d61572079c75501e632fa2bec37f0c020e522b7c8ad056633042b5c45d11411576578884915bd155e37d86f903de10222a6cb610b1a2e122a5c00912cd0d3e004834e86e70dcc8f045478bd632d229fc72b0e6100b632c802c85171cac145453d801240320afc7ef0f05053e0d491188113053c044415582aa022207fc0ff0111030e0618088818f031c04440c5818a02220adc15b011102ce0598088815302a40444017802e057a083c017020d005600a815e886710cc20545338fee1fd400d45318126023c0788150891f22ec660848e8a4f012c5d0452196a62d843378b428a3b21945aa417182f605c412f451ba2e62e32289ce2f0ba1144614d82ee8a1f2d8458481bb14fd0ace660843305650a867c382a08a0f07ac3314503909a140c15a45059a5a003a281c0091b8114068d990b718210ad63d58f108543003c3f88906816b10547e1898507a63f54234846b19ce0f0415a8073194e0da405a808905423e443d892e510c513fe5c28867206a00245a741d7868204fc09e8d97019e075a27cc41b08d513de0dc86ce851b0a345b044f581ea3192278c009166913be266871c89db10bc00744eb9bf22dfa274c865161113663558f5e89ab1fd43fb800e89a708bc612410385ca3bbc081906489a306a484844c19f461304026827a898b2bec1fe8ae2816f02dc04444c1932211747ec44b1913e06ac44e40fb884a11b201dc0fb007512a6575886f169912864508425001d127e0e888c908e11276183842308dd117e41b845f1065123e4cd8ed5091d12660e8860d0de5123e34e800e88f706ac0784479900e00bc408447789d2447a22ec69d08b9118e2bd80f08627) (ReplayFast.packedGroup 6 0xd141a783df07c62974151834d90ca2982151c59f11921274212845d001e1bbc2aa85ca81a3020c51080ef146a29543a4807900ee01d402b805300aa212c52e884f041626ca067c0cf01a22872067c0cf010628843448a2506c228c40e882a314aa03cc79587c70612298445d84211f6616da184c7c70106288404c809f0f92293411a8727194a129c3b084e5146903ce0418a210e7a1ccc07942a38d1228941b08a310106288446483450aca1054530886d14590a7e0418a210e521d544ed40cf819e28c41b086d2819f17740418a21019e28f414f8a350be2287451c861714520d444288a24853f020c510829f14520d441ad8a2501de287214fc0cf147a020c51080d1143a012c79440d186ce1b4a067c8570bba0d240418a210b7e17a42f28a1d147228d4077804b03a20b9c512814106a2033c51480f5053e0344184865b083a1654151430983a2027403c807700ea015c029809f00aa1b8452a884d05fb26cc424858281a30a7c8e5822d05fa01cc1af859b01a214543b08dfa85fb0c248b5429f892e123403991cb061208b48b5419b8cf21b3a041ceb314b2020c1b286d28107020c0cd824f90ca29720cdc19b0621079e77e8a3883373acc17e8a588107020c7a4401b94b217c42f48a35147a28e42d08c5d0d32438460d8c0f0336006a041c6d303ce2954530807500ee015403c805300ae020c4db8eb314b21ce404e809906ca21a41278257145a28a410a842b068e084c51888b909a2180a0f3ca6100ea01dc02a807900a6015c04189b71d66296439c809d013e0a7c52e8689144a079c4348215043a28b45288a290856205c40c83470f8e1e3c3c287831b9e0a6c2b9845a85fb01d403b805500f2014c02b8083136e1ce474981f51d1d0a7e530807500ee015403c805300ae020c4db8eb314b21ce404e809f053e28c4457884b144a205c12787c70cce28a214fc87106223acc52c836b00ea01dc02a807900a6015c04189b70e72027404d809f1d2607d46c2824f1f16113c1d987a1082624cc4b442538f92205a127c07500ee015403c805300ae020c4db809d01320d3417e4213877e3e2a041c07900ee01d402b805300aa020c847420f813a027c3e387dd102e2952041c6890105082e04e809f1e79038e07181168303213c52440838106297404e807900ee01d402b8053013e01540c08a5504163cfc4d9420b830229545128605108229643a581e7042a165c38f41e7813a02641b28f368303082c041860504921f74127820f042629243d18705109a3ed473890c30f062e9c0f3854508ee404441b866103020c3414f420f849e082c5128605049201e403b807500ae014c02a8253041e26ca129c7dd0f461c144268e71174e11dc22f8660849f015402b807500ee01e402985b11366084e512820f841e08540fa809d0132093c129835d06ca0d8c3a38a3114b228741c68a34841f18147a7420b849201e403b807500ae014c02a820b0a8626cc107821303c60b14371869314a91b8e0418a5d0c0a027404f87910e821c7c3e388148a870924105854314aa16c63d186928a8728940f58543108229622a1c3650e963a4a041ce8f010620fc52c4083810629543a086f525ad0c464258a2481071814124883f14b21d1404188c114620dac302809d0132095c10a8f4e81071f743d287850f0620d4419808305b615a42a18311001e0f94039888b02ee2fac2d846058c0a1b4e512868990a228e2302cf391d6629643948f268b2f1f1c7954447813a026c1fb84468b073cf452e44df8e4e42cc1a144558d121cf45c3434f870a127a181c52d10c620848d3403d966a21c481f912d1bca3b1c1a7803d0216197c328815307a21a1201ecde510e240fc35b912d0c8a489c007841705360b2c35d8455154200f45908ec717160d3c2818b6f0e861e3c21e89cb1432298437d86f91eca12044288abf06062a0426f8b872266197c0a9924a86070c0c20b86450c0e0e240e885bd08ce02e41d886e50641137e3a188670be20d9c39280671d7a2f2c34088790b06137c18e8bad022a062c08c44559d8e2e2c438903f225a37941a7850316de1e3c22a403d9bca44b4438903f069e1e3c7638b8b007a2a844268b6f08ab3e9c6e6434f8da60d3c292852b2112178c007434f9fae0d3a01ecebf10e240fc8968de51d8e2e2c302810b0ede1a2418792f7007a422498c86e30832105c229800f0b2e14ac41b883b18221e3c22a8ef91c261bea371d2f720f51816438903f225a37947638b8b0c8a1adc371922721720a6c20b83030c0a2de43b08f868c0b181432287070e5a008c37d906f03d6120452985bd10a23bac1d746e59d8e2e2c1a488c510a245b2371c78f0f22182c5c346e18c0a3a0a36ec8bb0c1e1b82028c6991176014436e46e191761b6c76a87f5001d1b7645d8cab1daa003a36dc89f113a108c22e45e7916e3b54229860f0bcd15961b2835106ce28845148a1d061e10842b240f3949203cc52646d993e22134500468b801227e2237c3071192074424f846f00c242ea334c07100da19a233dc32b0a97213c10644d382b60eb21f5c0091d9d06067ac87af001e1064136818084b7161433886c8827b1d8411a8a5682172cd45c380050dba2e343c88b8b0e7a10f45b18a611396042c590858d10a22afc1aa90291f4e3d94340410b90a22e1c00286dd171a))))) (q (q (q (ReplayFast.packedGroup 6 0x94c53040b19176169204cc0cf14520fd442a807900ee01d402b805300aa100c530869918ba229c07b8533211d01461fa808314420d14518840307ee29840ea8a2c809f006c51a807500ee015403c805300ae26dc39b822b148a033c514805114aa066c0588a6103aa28b404c83f507ee013c5184099819e28a41158a450162298407d8a3d0d32006c51a8737013e026403484e5094e04666bb8332816303ec51e822b148a046407d886501623a3c52e41e78f0e224a08cc68f05d5013e00d80691e9a120451a809f0132139425380fb147a08ac52280cf1452020c510809b068a0c3c4648a1d009e046413f8283017207ac1c18a250cc60ec451c846d0be6174436b85bc833701d403b805500f2014c02b89b700a2295407d8a3d0456291442a80831442008c5208767136602c434c886b14c1014600d8a350e6e01a407d8a3d0456291404e809b1e56066c3e38a6114a21a6402888a71ac228c207dc01b146a17942df80831442026403c807700ea015c029809f00aa03ec4d9874313b6139425387230eb629544c481e681f7006c51a85e50b7e026403c807700ea015c029809f00aa0a7c12784e50e6e1d2452680fb14a9093e0418a21094e12bc3f48a4c8457028400d8a350bd639043368f3b016328f400d8a3500d2026404d809f0e86139451c84a70ba217dc05885da839328f4050c5e10141006e0e48a5500361f1c79d81e78e7a3caa00dc0831442006c8688a4c8393015403c805700ee014c03a80831442006c526876101f73d3c84740d18ede16846cc845d072e182c18787eb001e072407d80610ddd006e00d8a3103ce2914109833914c2020c51080d10ede01a404e809b089e0fd451c884d049e17742f785e1143a28f402582bf0c3208ac18287ed05de0e1c207424f948a4854151866d1fb22972109c0cf042628a20f3ca31019e28a40f38a610427100c10541e7946203440ab8a5d117e01e403b807500ae014c02a824f03ab22dc2f68d9d0fd618b20abc0cf145201a404e809b089e38941fa8403145a298445b8d9d0ad503465188069013a027c52a873301a2075452e881904261e440ab41d58e66033c514809d013e082c1fb8403145a298445688170f8e188a068cf4914aa1ccc51880cf1452215404e809f10e2234c10583f508062984797889e8037027404d809f01a228b400d8a550e66205c3e387c914c20ce420d889f114e22bc45d80e38cda297452286390d99006e7a480831442075450e80d1145a01a442a80990136038c06c811703ce006c52240e3810628840ea8a1d0136027c1528a4503ce1b3c071866d147a3ba451c42a590e2287442a88c9054a006e00d834c854b28740718a3d0bf2324c646903e83ab0c3c0ea40d19e8e0342149c20b146100e601c860a849f10d4847420b80d24bd20f3c08314420c3c2f585ef146a28740eac389149d060604e809f0301066e04e809f0e6e094a0c0c7c90e66205a0aec08900e5038e0678a2900d2026404d80e2819f033c5188689144a01a41098f48819f3ce406740b181b202c2067c05500ae01d403b807900a626cc0678a611e8e093a067c0cf148a020c51088bb21be11743018d4901e728b4068c86914b9033e7a4808314420de403480990136033c52a80d1143a17bc4348a2d12fa045a068c09b013e0a4c1a78a6106b61b3a067c09d013e03cc79e40a19c8219bc33c833880d3020c5108349019e29140348a3106da0d5c50e8a29014217742f085eb147a0e5451a40a180d228c41ab8a2903022984004815d14aa0d84512836d143a033c0cd8a3d076e0284218843321da2ff4732812b01a1066e0c08339019e291404d809f0cde1b3a0c0c0cf148a026c04f8181033628f20c0c083144201a4518835714520db450e8361144a02841a481d504620edc44680cf148a026c04f8a5110d61b3c7708a410cda18d413182a50c5d05760348a3106ae28a41b68a1d019e291404d809f0d9e19b40ae83390cde079a0aec0cf148a01a4518809b013e1b3c1ab8a2906da28740418a21061219e43998a3d083e2932034c35d14aa060452e8069115e2984105815d01e60c22105c0cf148a020c51085dd0bde178434485eb143a28f45128a3506a2012c5148d1f01f2398c5cf81c5144615dc007418186ba29540678a450692020c5108181144a0d9c1a88a1d145203cc10585dd0bc217ac51e8a35147203e40ea8b9f009612fc30a420b85460c2419c418186ba29540c0873d041501a61888069019e29140418a2106ce0d4450e8a2906c639042ee85e10bd628f451a80f920c6115c293406980d205765148351062101a60348a1d06ce0c42034c0cf148a026c04f836300d2057451e430986123caa034c0cf148a0d8c1ae8a55013601a473186010a8e28d2034c0831442033c0348a610106288407c8a230b820bae4358a4080d310846a4889f00d215ec23182eb21c90d760678a450d1228941b38a1d06a228a41af8a5d06ba0d8e3368d4906b629821afc689144a0d445148367143a033c522834f14c20d7c1adc35b14710d7e0678a450d1228941b38a1d06a228a41aece410527020c51085eb05261dbc51a4293810628842f085eb147a0a4c51a435b8cda19e477e434f911a219c19c42a38c723b82068c0cf1dc22912067c349010628840678a2906a20d6c1ab8a25143a28c40e880d1061e) (q (ReplayFast.packedGroup 6 0x3bc1c2885505760bfc21184691172225409e82ff070a180405885d7056e036472182ee8283027409ec4c7206102c6058832a8213212c00b8601070a215408484bf098613ec079813f028203dc066800f00e60bfc101846708e2388421188251195042604d884b002e180407785d1070a215481f82bb084611ac2338103112a0bfc84b87272061040e235882f08cd0286004801723c2178c05040f3818a0b3c09d40e390da03aa067c1230bad02c608d85d681430f3425f84c3001e105c69683a7052e056a04ec6010ba1026e42580090479005e425809b10a200240778385014202c418b88b900120e141e68c63083602746738469038a0c3400b8015018a19ea058c855171e002409580b1019e2b7c1e6841b074e038c23381af0d962c9a071c2db0781033e5918009164a19bc59340b187360c5a050c009070a074445d8079013b0f3427c409b90a23014425803d171901ee4328336808b166c32386ea806f00dc1ac90ee808719a4189403781de2144546403583a20e1437680a109321a5c2cd800f07be41fa019c5a1221e11bc2ec4031819e00cc1a48031008a27a47588a11013a28144ee836506a2276409e89e0806727c4426803502062762018c9f1013600dc0188a0d008a27a401989d9013a28147588a1106a242f44f04037806600d44ec40339d6228441b289ed0e9a27c44268f2c806327b406789dd006e2764019803113a900de7588a111e86285402289e9013a281401a835113c2007443489e4806b3d0c50a804513d202740848a0480633ac45088f43142a02c44fe804513d207443a4803500620d9443489e504ae0e2c178837b212a16cc0718a188067006c7588a110e9202c40228035006201ec0198979006e17c41b780431a82095c2728117055216240b280f2821321a44f2801d071503ee607800e808b3ac4508804513c20d5c1c540cf90a227c2022c9f11d62284402283610135011606789d5008a27d407d8a19013a28144f88eb1142200cc01b85c70bca27b4426810313b208d41bf876102120cfa067c04513ea3ac450885e91e45011607d8a191d6228440a289fd008a27541b680ce808b027450289f10bee39940148044828b03ec50c809d140a27c434c84cf028a2822081c9f11d62284450087451e5a026a07dc9f11092219450a40e393e23ac45088031006600dc07c89f50bca138c27280e30b92372c240857f13fa19b44fc86070c8a1bac08d85bc81e723740df40b19d6228443a480b081c700cc01b85c91fb619e43458a1881a3227c44e914f0575033e01880330bde399a058c4db0bd63b92050c69b20c10276758809c813f273414e82b8813b284496c872d0db1026e42889dc81331d6412e4083871e10dc176810280f303ac6e4886f16a501de68b8b2280eb219c3868b4a80d30a7414a81550296148c0394057811e0244353830080ab0d1c1a0837f09b9014e41f8f1a80a321a42ae404f8f222d22022c2bb21ed007e00d801f1e16012201cc01b003e00c45e6401b80363acc52c401b9472015402b807500ee01e40298f39136601143a18a350e5a293400d8a45014228f42638729177217d4336817d25f6390200dc05500ae01d403b807900a63ce44d980450e7a29543a18a350106288400d8a5d007228c446480d1069900e600d8a5d00aa015c03a807700f2014c79c89b3008a1cf40ab8a548037015402b807500ee01e40298f39136601143a18a350e7a29542d0801b010628843968a4d045e08cc39480cf117e00e4518805110661e943dd891b009e01a434e827480d3015402b807500ee01e40298f391366011439e8a55117e020c5108743146a00e4518801b042a033c51480691b3e28b2027c0cf145201a41d89087009d014602a805700ea01dc03c80531e7226cc022873d14aa1cb452687dd211d013e2238a2c808b015402b807500ee01e4029908f00a22954034805500ae01d403b807900a63ce44d9801b042a033c5148045136e44343e3804f1462026451681f3066229841fa90ea813301a400d8215019e28a469a805500ae01d403b807900a63ce44d9801b042a01144db910d0f8e033c6488ce9048d013e034801b042a011406787ad1452367c7c5820b22aa28b2022c05114aa01a400d8215019e28a404d809f0fba01145188d9f0426082c5168a6106720fd40ea804f01c6229a022c01b042a033c5148069008a28b40f9833114c20fd445c8c68808b020c510875b061e070c73887dd003608bc1198f8d211201cc04c8a45014228f427790ab011210640e08e9b0089026646481cf10761034079405180aa015c03a807700f2014c79c89b3013a027c40c87911e91013e00d8083144208cc10a80cf145201a469a801b113e229c45690ed0392291200dc0831442027403c807700ea015c029809f00aa013c51c801b0e521d6c3aa82fd14a9006e51c8ead009e1c7c00d8a350e86013c03c807700ea015c0298055041e423a027c0510526006c51a804f0be2287451c85dd00ea01dc02a807900a6015c4db80fb147a08ac52281d101321a6462e80b11ef6303c07b80f38b32003a04cc08314420e240e88a6103022954187849f01320f9484480f28133195c7a54051803628d402785f1143a28e42ee807500ee015403c805300ae26dc39b80fb147a08ac52280cf1452027404f805114aa026451881d10162) (ReplayFast.packedGroup 6 0x2cdc0318e8919a60c846cf844903d63adc10a81dd049609341788a91020a0fb40e7426f915609bc44f87df169909be13782b990962aba137c14f07ea08ac5a888ab15c60d841d9844905e209bc15c42eb9fb22ff40a7423384663722170c8711bf2123c81f42db8dba2d3216acb7900122d2a161cb4900122dba104c1a904110afe0408940857b043436742b99a8a2ff215bc22307fe0cc2159c707038a03bc408855b00e90aa6200800b089508ce438903f1bf222dc3ef823282d30f0c0b442a586ae0c8447e8d79190602740558ef6825b037c096419b8d8e11440b7819a85471fdc15d42a18cde0c8a14fc72d2042110437d428185021e2214bc40315890a4e0558332827f071c07a813e851b367426c82bb09d900a601482ba850f05541d442818a56003a02fc1670b1e017c4ad427b8856324213ac70f0f323eba138c14f1141099e5398ae306ce336a12cce3d1c6a2bca127c4c91bdd018e12785e100c6096212ed0a3091a3802031c85500c509667b4918e84a7028449a424f849e2cdc42a8b8f1092219c5a1422d80960dfc12980731302123412b822d2566185212bc281057a0a0a129c4970b261452127c85500122d145c788490d6508f61bf87b88467188c81f422f8f9e03ba115c8431649084e44f847b0f0508366e483a9076221e2047c093011e03c2105c0db12420892101c081126a0bea0cec33b016d04e6167813880572c7c5b085eb0c362d0c29091e322021f94253802a806f00dc5bf414f886209ea0a6c1b30289015e02b801902b2023c0a7814d08324a0410182e0829b0024424814f10a2015c00c8159027606ac628912e827705640478f7107520b840a683f280af213435b81590012082c106862f2546193c7b88295033a069c214841900ae0f5403082c3108616e42d68785016e17543e381e9042a04ec1468865000a0dcc107413b827604e41338390841f2e2c5b7910d16f1083610581ab0352080e24a82031de5082e4248205801244ba101c15907523dc429291b3029a01ca0f9c15b0c61079615b8bc705861a9c269852b23d1078e66681230e1907465a581cf997a2c420e4c0cf00e100c63848faf0df9006e00d8680804f006c0188026814b00c400d80a4838b00c400d8518838700c400d85aa8383006c0188556831b006c0c641bf803600c4204400d80360032008c01b002106f600d80311279066e0188380820b00c400d8104831f006c85841818062006c0c7417d80364162035c01b00d5058600d8df282af006c89441458062006c6ff41418062006c6ae40478062006c023413d803600c47f4406580360192096c01b00623db2091c01b1475047600d8ebc823700c40de410d80623872084c031003638ea081c03100363b0a07dc03111b1001e018800681e700c446a40ef8062006c5d640db8062006c47c40cf803600c45ff40cd8062006c46f40c58062006c47740818062006c04040b180362372050c01b11e1017e00d805e813b006c476409b80362f2a038c01b199101be00d8bf8808b114c5ea404395fa0e8457c40378fbe330415985b6806b1e342b983e880671d841504017802e00dc42581d10c0200cc347804507be02846b54033806e212c00b8385006601b41e68035117608f2019c1d10c0200cc741403590960744300885101de0e14021803480db212c03c4037806e0f34428884b01360c5a01bc09b1096005c30080ef070a01b401b832b013a12fc26180c5016204b408e85d500de01c413686ad23c101c600786b511721272037c07110aa0c4c46586ad00dd02c603781c501ee04fa037c06f002a003c6968e17095242343c6854923d502761c28037065601b4038801710a2212c04d860101de215405885d10bae03dc08e809d01e6213c5d580cd0a1a154c2a280cf020642dc3c184ea819f0c4c3ba88cb112a385415d40cd8b26167400791ef0ee9027624591030a1900de036807101de152c0f5820503ca078c066832900da01bc04d884b002e1804428803701de0e140678015013a0eb415d842304e2036c2e780fb213a1c9a07dc8550c023e4c3ba8123021a119c02082f11656096454d8a9f19022a5206dc4230c0204ec25487f70c1e119417740cf838a03dc09d40cd83ca01b4037809b1096005c3008377189a005400783ad23c2108c45387f70951027600a83ad23c101b604d80170c0203ec08480cd013a01b40e286b5019e389a036c0cd002e18042eb809d019a005c04d80fb0212214430080ef070a03dc35a8e270ada0474285832b01b60e14195809b00da0af415b85b508ce0eb48cb409d819a027400b40cd802e026c07d8109109618041c28855097e130c066813d039601cc2ea811b059e080c195413d90aa0e148f085d501ee003c20b846b08ce0c1c46540cd870a1ad42e781c5035604ec2358467019a16ec46541098c0221441c281090d560aec3568423027a072c03982ff08d222e42d38123097e173c16a8161028204b428a884f094505061958203016d048e30085d70246043209ec2bb08461aac300885101de0e14235846711720bfc2d38073019a04ec19585cf0a16036e42780db04190426300885101de0e142e8837702661754261800f109e303c21184a30b4e1454091846705fe3efc45340fb802e1804877803701de215408481c5050e04f42e88141098603ea09ec1cb00e6))) (q (ReplayFast.packedGroup 6 0x2d2a04bc15d15f608ac5a8811d06c20ae45a94065900e08ac5a88b55135604c45a6903f10ca2d2c3938215046a1e0c548878f138a1eac6c28e5d02c62d2404b86f91f4e14dc03242038466080c5aa423382ca40e2106c0ad0571080e22e87f7169907e696e857483bf0bb40d5857b001d07660b28188839f01a43c1418f9192228c36f85b6831308cc5a9415d82ba05a60b28b5282bb21c416d903e80d30a6c14a8069001e147c7cd815c81fb153c07e40d5882e03520b2c8491649051e45d83c91daa1b6c3fc800e8287212c5a9411d815e0472091c58d0f2209dc67d82d305f104761a4887104562d44557836106ca0d441b38afb15222b245398b25023a2d1c6e48df9207e10547c18dbf0a620cf41b4834116963644959812304ba003a091cf83166e10541158b5116221cdc6b1851d09022d3486f9183194e364400792b31c02428a08ec22b16a20d44564836105c22bea082c5d9122502ce073812280ff01fc1158b5101661e440f78bc280ff08ac5a8873d0f22002c4d581051b0a206417a807f059a086c059407f8e7a1e4437d80e506ae047443b82a9056601fc0ef411d8f223fb410d83c3031d04161158b510e7a1e4400586fb087641bc0728357135614dc0828fed1efe086c1e1818f01362d7420080ee820b1e441158b510e7a002c83785370df603941ab887705520acc481891700fe09d4406845102d21b1c320407f8e7a1e4421d83570b4640740b6813c801708ac5a8873d13560d5c3c8800b0f32204c13b82f30df201fc29b8aaf077e407410d82a902da043408e407f900e08ac5a8873d0f2221a45718b4b0016204c03f82f30f3204141ab843d10e21bec6fc903f0fde051a03fc22b16a20d5c21e8871198a037c7d583f516aa2d343f78142801708ac5a8873d0f22002c37d81ef0165002e1158b510e7a1e44005855f10320bd44d588690f9e2d545a6807f0f8e04145a58ae306ae10f443888070df6051c55783bf203a086c0b682cd023a0a9435d83f511a626520a3c31903f22454479822706620fd40a1c8a711d2265414d811588ba234a082c22b16a21cf43c88dbd1b0a157c005c22b16a2219400540df998a0cc2005c73d06ae1e447db87db037a25c40058401124a113c19882f7198a089a00fc01f077e02ca00fc01f01672abc057c8511649007e1158b510e661bec4328b5515f60ee4571841b04562d445a38b251f4e2a441e283c707621ccc4d5831b03de0c74072843b020a2d3471480af103233ec29b810d1622007c038809d030e21dc479894b041a1224239847524660224059871107de089453985ef01be0452057cfa705f20584406892d125e0b3406781c1041a050c057818b03261b32082c8131e0a0582081c79101720c748378879090232ca05dc2ef102e1c342ad80ee815b0e6c21e80ad098a2d541fb8ac910d22d4c1fc83fb07ea08ac5a88cd306c20ecc1908105100e26ac8b8856f168e040c05d845119c60bdc5488847169207bc0a3866d0a8e06240b28b10828f38ac0a38b4a83133c0415e4165968e08ac5a880630bde15f4539414795222b241158b511356229c0a890a30f8e003c38782150416089422c843b11e6099c0c6410384562d44423808a817702b4221822b16a20d841d9832102ca21a45a9839b087a13145aa83f7159245c42b78b4707ea334c08280bb1622040c42381d8820721a45a9839b087a02b42628b5507ee2b248b8856f168e06ec53981af04562d441b083b3064202e41bf823d0afa1f042ee8b3701b2040c2e240bb84562d444d58cfb0b1a0ac440b87c7114e19b46998541016302c44af8642815b08ac5a88cd310d22d4c1b083b30642041447e844b0892394c54882f31cde06bc0b283b304562d444d581ef0e7a02ec153839d031202b40a3890f1222243400380b1031a121437c40bb84562d4439e80b906c226ac495892911f602840c686f9090a121c5928007162202ac05d8cef14e62b24304823c820b0e6c0828258821f0a145a44105969e0e6c087866d020a2d1c34c8203166d043e5a783b3073608ac5a8836105fa0c0456483f704060aa466983211b3e33bc47e8449049a092c055810f039d0c0617582ff90d22d4a17ec86916a6335c1758ac885df205c40982b10a76026a142c84d1649040e2df866d15c60ecc1158b5106c22d1c03186731d1219dc1018b4f05de0fd41fb83f91592040c45387c705fa11440dd86bf0d8229cc7dc8f6f0e66022c548828516950bf657183f715920fe41158b5106c20ecc5a383210172080c5a78e890b7e018c21e82f705ea110c54882fd02c605b41338b250da20dfc2c68b11009618247cb42fd969e08ac5a889ab021a026c368854110222c94426808a85df08ac5a8836107660c84669890108923a5c1798081125609bc056891884df033c728420395c621a45a983b304562d441b0880705de19b412c82eb197209bc5648b4b168e0fdc15482b7235219dc47e8203089109be571886916a622fc21e826e85df2b8c4348b53087a04144368b4716aa22fc137c4351699041657182ef020a21a45a9886d04de2d52177c5bf05dd0bee3968eca85df08ac5a88ae307660d84403886919a60c845a9886d1d162d541378ac907ee367c67788fd08923a5c125824d0156073e07682fb123a242a082c22b16a21aec1d9831915920fdc1ab843d1356) (q (ReplayFast.packedGroup 6 0xcc1df831f10e240fc6fc8dc910ca26ac10d878f056201d40508021162202b40578a4300ca19b46e78ac9055201b45a58e2b02be0fd42b88e0f042a289a036c737056e0314040896312de1a3465d87d90f2e009a032c03300ea005457d800b168e047410d878f0142008458880ad077e0c7c158832110e240fc6e488651356397c78080a500ca01b415b810f9b9e2b22057c03300ea005457d800b168e047410d878f0142008458880ad077e0c84438903f1b9221945f88b37015e19b472f8f0120920192057c871207e37245f88b37085e061c6fc8865023a005457d800b04562d446e78e2b11462b245a588d3056e1cdc4038081046e32ea056c00b168e21c481f8dc90ab2160400786c917e219dc59b4075802a2bec1df811d04562d440058b4700660c7c10d82b110e240fc6fc886910ca26ac3e387ef0fbe13545a58b4f030e1e4439987971ece01d438786110ac2033c062891500e224fc0fd8901043a104a010c01515f60efc08e800b168e086c3c7832110e240fc6e480a100420fd4215842f195e24042248c831592290c0d98279052615641374021802a2bec115800b04361e3c0508871207e37e40108b3705760a3a010cdf9002a2bec115800b168e0474019821b09b60efc18f82b1064221c481f828f113e19b446986c90b86201c29d8020814337e47d68dc8806721c481f8df91b92002c5a3822b16a217ac2f78063164a2c440198a72811f03e473185db099a431472d83471b7604d40ce81551b45022e279848880db08ac5a8870700162d1c2f584db0cda0aec0e88b3680cb08ac5a8800b168e005457d83610f1e2d341df8871015a2b8c5aa89ab169600b43f7815f133a2b2428b81b1054a0aa415883f507fe028404d828f113e03bc4b7866d0576234c2c08b37100e12ac3eb8566806742fc30c401f84560bec5a84015969a05945a9801f169600544348ae3207e007620d8e2a802b0a140b2903f169205945a9822b015e2abc00a81f510d22b8c00f8b4b16a208a48148b4e802b02bc557816516a608ac005803310d22b8c5a48015030e19b408e801f16962d445a389ab15220074564823316aa1ab41148b3700c62d3c033879106aa2f0c37c81ef09e637d40c04033969208ac005816516a6007c5a58b5101161d0c588886915c608a43578e73169900560b2903f02ca2d4c434801f1696005415d87fb084601b200ac22b001605945a9811d003e2d2c5a880af155e10f45a389ab0d5e023c23180f1005a15dc2b9886915c608a420d8b4f002a2d24045806500ce1e441248355169a00cc5078b110a6a094c09140158aee007c5a590ff002a2d32032c01f1696106c0168065047e289c5a64103987a080205dc161017502661e988af0836180c44f8463034a2fa200fc1691b8e21c400f903e809f04cc167401f803e2d3c12a8b4c803f2c9402788751d96002c00f404f815e2abc1158b510e66047400580990492043c21e8b4713560c8418f804f10f218f400d858d0d861af4588884d169214fc6c18103013a17d44a59225166d043e0058b4706aa013e426804e81332a440578aaf0ffe3b2a00fc01f1b0501fe7b58dcf05360aea00ace29236606940ba801480cb32445a6402d84562d440328ae3085600b465f8a9104522d3c3a580af155e05945a98b25109a2d240fa8dda805b00b43368029166e08ac5a8800b00c634240b28afb015e2abc5928b53077e0194571842b023a0d1c11a8a91109a34845a4406582ca0bfa016c10f15c604c46a4820d15f5002e0ae8afb04662d540578aaf015a2b8c00581d5169d002e0ae8afb02ca2d4c592800b00fe2b22005c15d15f602bc5578b2504562d440058b110e922d340568ae304662d54032853d1b9e2cdc3e387ef19762d2a005cb25001602645a7806500590266564815d15f621245a9807f80fe3b2a005c00b164a02641428b4d04562d445a48b4b169e1ccc0ae8afb065a01944248b530f2221940728b55087621a45718dcf0f8e13546de910d030e3314105409980ca2c94016c02d0311002e0058b250132212481c409980ca2d5404c813196a621a4571810f9c7e373a04cc8ad193a09c2005cb25109a2d24383815d15f62b2404c875900162d3a04ccb25021e057457d884d16920264564410f964a01942d0802d16a621945aa88b70fca20cc30982c1107502665a787070017002c735406583b202641198b5508ba0194101810f115a2d4c434806c821f2d546608b4c8133057457d8b4f159202645a9807f021d02661198b5500ca080c4c1409790a22aba036cae319d22d32032c2030cda0fd40d5806501260ba4172806d012e2d5435c8131169a2d2c86083e8812f01b45a78065086210b45648ae30132025c5a44099908e0bfa04bc15d15f62b8c0568aaf00fe050a036c06507ea08ac5a88097113210c4564806d162216842608099152246a45a5406d84562d441018065012e226434c8b37040e2d242168ae308622b240ae8afb06ae0b7c16583f50cda26ac26d87430bca33bc07480e7047a01b4548875b03a101b60ae8afb15c6280c0368aae847b3c0c41a878f01be001c7fb80da840f41c45a6409780ca2d5481c8c29040d01960d583f50406057422e8a431b4e10e42b9857700ca2d3c5a68f95207d01960ae8afb04562d441cd82030cda201c04b80650e96022c3998a91048a) (ReplayFast.packedGroup 6 0x38402284550a5a054c31288630cbe042c3b1829b20ca1e345bc87c700af1e3c29680f300e61c342a98de68027014430d800923c200ec07080450a5a00640ac815310ca2e2404a826310c61e3c32f84ff1e0e1be4240847f1c02129c0098d6d053641945bb404596da2194161403b808a002401d80dd10ca14b43188c5123c212542784045801200ec06e88650a5a18c462881df140e2cd201dc0510012478402b803b1a5a0ea41d6825f052a1a148d3906d012e003c6398b8f00f6011204bc1ab034e18cc80780b680f700248f0803b075a0a54342906d1b8100ee02b800923c200ec4328135012e00248f080570076219409a806707622afc08e809f0262060c099807a823b00248f080570076219409a8c31023a098c8c2812b079e003c0d581a9027504ae8c282630012219455f8b0b00f604ac039817f016e03640d4800f05360ebc1fa900682570a541638784823b002401d8865157e478402b8135023a019c1d880a500c204ac14a8f7101721e241fa80b70a560364889800f079e35e403d4135801200f208ec00900762194033811d007a48aa08ec00900ae47841e680979f9a0f5c292809f14e207ca01dc009012e478401d8fcd0a4a411c599403b80ae00248f0811d079e04c401d80b702fe08441be839f08520a0201dc0510012478402b8131079e2e24959803b01fe29fc0078b43230a17a40224131982246cc2959290823b01445848abd17120ec402b800923c2146c56b811d0262027c0c181338a0e00248f091b322ae2fca098c0b702470364803411d82fe08441be839f0f09015e028800923c20474292852b0f021dec1d783ad229e035431481df07623f340078057085209cc3178183014a129409180b70172380c095c00906422afa091c05100124784926812310ca0fac429412380a208541398b8d16123eac56b411d8c6600248f0811d0a0207cc8368dc2823b0a541d682c70f15037600491e10a5a3144318811d01ba4c1208ed06d166503762bd829510420b1c1d58fa505da004a04ac00923c2054c313809502b6038406e8bd51111037600491e1012a056c313815901ba004c1768a170aaa018483d40f38df212040db40dd80a200248f0809502b603845c4815908a63c1c5b6862702a615e406e40958c4e00248f0815902a62e3414e8c110f16114c2aa80610a062e14039907b16da0b149268215081635cc6ec8b76808b011400491e1012a056c3138c10812b02543288b32812b00248f08095053a1ac204ac051008a18d45c48097161202542958c730c662d0c336869116c2344453f80ab1a1202da055c0c71665025600491e1001e0a6c4e68d2c808b00248f0852d012a054c0ac80450012478404a80e10c4a02ac31a80f30c8a2cca079c05100122e245c28b4316c244c469985c3163e129c4fd848d1a0d02560558b430a5a00248f08c510cda02540d583a906a6346423f409598a200248f080f3260a281c8d3809501e103ce23191a70ec60c0c14a82c705da0eaa055c52d00124784055809718a21a942e0829b079e285c3c68061015a0eaa055c52d001247840a9815901c2011405540e182b2054c29685030bfe285c0398493001d02ae0288b85001214b48f08b8d17122db478380ab01bb27ec24085510df201cc3c788208157129c2668d6d16ed025e00491e1012e461431880d50d45025e0558b32812b314400480950d223ffc28190d8812b2e3489e87e1171a44f481f852b0c6646145038b32806f0a6c2138094802b01445c4880714fe2c241b68b430bd2271c004800b006e2d8428785211a2218ec31b80e10b8a36b488086cf01ba129c04b8b77197a12d400a859119c6255c06780f3043e0a240f040978fca173201bc8b7006d014641f8e79012e0142087c0090015029e05384d4818306e40a640af837e03ba056c4d5200102ae326906d2112431a04bc843012d02960c183f2812f20fc4598e7910ce002a036c145069611448b783bb0391019e7638b8a80670f6c14a803280cb0ef44808321111e3c02019c30b0591002e0058168805b3bc4365807102da0ef4190402183ea3e9c68a831f02d6063200fc6c909ee0b34038401581362562005cb25012e21c481f8df91b9204741158b5100162d1c00a8afb13560efc0198321004218fc31e80650ab201b400f802d15920a941fa828f0cda019c04e890501422fc459b8eb71a16030200fc00b10e200840958b4b003e2d2c03680650ab221c4019903f1bf237246138b3717e2028685f800e80eb1ccc3e58d3e80db0194010887304562d440058b4710e240fc6fc87c70fde1f7c5a58b4f0e6634fa032c02110e6002c5a3863d0c7e08ac5a8801515f621c481f8df9135601943e387ef0fbe13545a58b4f030e1ccc0a2881280cb37e4438811d002a2bec01983bf207e3724032806d00ea114465783f505a2033c1548191159217146e78b37217e291a03ac9ab00162d1c010863d0c7e0194033809d120a01b400a8afb077e0474019832110e240fc6e481b30376033c06082cb049a3adc0558b37066a0aec0874067801621c4010812b023a019a036c00b168e008431e863f10e204ac08e89ab00e2019e0338eca80cb002c5a380210c7a18fc08e801515f60efc18f8871207e37244d5866d0d7e373c2288caf19c62b2413c8401039100861158b51023a002c5a3801515f6)))) (q (q (ReplayFast.packedGroup 6 0x40fc217800f0a3e14a40fc800b10ce373c56b8b8908362c241ab857107ea004c034811916860ccc5ee80d9006a29fa00dc0170012002c4338079207e1e143c1829b00362c2400e8dcf15ae00ac5f888a7109e003c1fa8abd0ae2048c2ed402b80a20024005886700362c245c4903f00f200746e78ad706ae005c3c280130f0601a414d802b07ea10bc00785290a3e07e442783332372036401ac0c3016d00ae004903f114e0076004903f00f2005c3c2829b057611743c1857301e210bc4d8800b10ce006c009806907520ec411c80510016219c5c48b09207e0d8418f81eb0e0a00fc3b2802a8037002403c80170f0a0a6c81f801d0576006a00ec009207e01e420d88a680370144004800b10ce2e2403c903f002e1e14009878300d2318c55e829b00362b5c1a8845d0ae603c4090826d0762422429185a90641006e20d832d1b9e354c2478c7d148e0a4200bc0090016219c15a878f001201e481f8035002e10ac6e7801b19d200fa00dc051001240fc03c800b10ce2e24247837107b217ec86f83e10576011200bc0510012002c4338b89006a3c1c27f8b6d0f1e01e481f8ad70076005c00d8061001e015c00e8351157a318c0d288a6803b014437c80090016219c5c48bc3030e2d0c4e38079207e00dc5bb8147003a0f642908063034a44046fa84f30192318c55e81ef03ee12ec77a8180806f014421e800b10ce2d0c5c489c710de40e4072843b018a24fc208833106662f748d4803701b200f453f8a9f05ce2c7a02bc0610012002c433805680c3002403c90bf207d006e01d800900f240fc5f88ce9001d005e3c780350012002c4338ad7007640fc04980170576229a00bc0510f1e00d4004800b10ce2e247838b6d0df201443c780350012002c4338b8909fe2db45e180930f1e00d4004800b10ce2b5c01d903f00c2005c45d85b6802f014421e80090016219c5a1809301222b5c5c48f0709fe2db400989c700f240fc1ec852100c6076c88082191fb613cc53f84a7002e2ddc00e871d033209243b08b1f0a9a3bd400d401780a22d0c56b8b89138e0a2c94a80b3002e07bc55e40618012002c433809300af1e3c01a8ad7007640fc01fc051113e0454453403b80a20024005886717123c1c27f8b6d002601e481f903907ea10b4217841b001e2c242ac83571786034c0ee8fb70666036401f8b4301d200ec04081bd124636f4113403f80a201e481f865d11a6317414c403b80a22e248d48a9f06ae0ccc06c8bc308823edc37c80d3138e2f740a080e9006e29fc2398485019e2c7c599813d122a031c7d781d3077a3e8201bd06f090605f201ac7a90f4e197c004800b10ce1e3c0098079207e00d4196842b1b9e239c2f6889f07b2209401d803f006e291c00a837f0682011606c8044807f01445c485fb1f9a328c7b5807f02e60a6c33d824106ea235a01dc051001240fc03c8dcf065a002c4338b891b6a1c5c87e85fb22f23f34136403580a21ea43d380090016219c5c48079207e2b5c01a81d504520f64584835700762a7c69d81ed145639c42538051042a00240058867171240fc198910107ea2d0c8768e2a80770144004800b10ce1e3c5c482490bf6214414c403580a20024005886715ae201c5b68b8920722ddc01a803b06b208746d2910d0ac60b643ec896f066a0644040403b80a2002400588671712197c4038079207e40e454f803b16120ffc200803f1b4a44342b187d9019a25c201fc00900f240fc1fa81d507b2002c4338215065e00fc022c05117122d0c0318fda806b0144004800b10ce2e245bb872d15ae197c0b1878f0026271c03c903f23522a7c01a803b16120d5c069822304421bec37c833308820364022842d085e003c2ac8057168603a407380ae80af435404480b701962cca022c00900f240fc0ea803d007f0a3445388290a220aea01ec0510016219c5c48b430a42018c6fa80511712271c5a18063184e01ba01dc8b908360f44187818f0c9500d602880090016219c56b8b8900f240fc10a825501a62c22009c0510012002c4338b8900f240fc13d8c110daa324456b854907ea106c58483570026097c1d88fcd157a00f433140138012002c4338079207e09ec56b8c911822006414e83e9006a1b5415a80510ad2002481f80790836068c0bb81710016219c5c48b0906ae0fd43c78b6d220e004c01d8825007e2ddc39686fb007b0cc40f58508807701442ac80090016219c5c489c7207e13646ba852100c62d0c5bb906f1bea0502009c8b70ddd002600491e100760564009815b053a00f43c688e90daa296c29580d5252210e201ec00923c200ec009815b053a0114313803d0f150116028800923c200ec0ac845309fe018430d801302b621941f580450216015c913800f1c2e07ac8144061807600248f0801302b605640a9809500f6140c030407b8076025400491e102b2114c27f80570026056c0a9861b008a01843c7877b0c5642dc2bd81130d5207ac5e14061a35e400c039800f22ee385a02bc051231100f602885030012478401d815908a61f1c009815b012a018463588651c520b1401e80ad02f2085411d820e8027014400491e1007605640a9861b0a5a0384022801300ce2e3422a807b0c56025c3e3845309fe042c181879100ae1be416a84810fe61c6204bd30522f901ee02880090026019c30d91e10076) (q (ReplayFast.packedGroup 6 0x760288b88803701445c7401980a22e4a00bc05103e215f48c0401580121e9445580150fbe2fec0688212802b00242f388b703aa10d2009c05116610026004820509d50026004800b10ce004c5b6884d0531004e004800b10ce40fc00987ef16ee01e426a842f002a1df41d39113075e0ec400d8ad700aa005c0238154802f002403c903f0026135421780150efa0e9c88987df0dea441c16380730ef600643fb9099002d00560048079207e004c26a842f002a38a41438015001240fc009801900f2135421783a7052a1e0401b401580a2002481f80130fbe1fbc37a8019002a1dd4124800b10ce2ddc5c484ff00f213540c387c7138e21bc81c83b1005600f401880d9003a11cc886822104460ccc022843d21120f342088535157a24ec01f80fa808b0144004903f00261fbc3ef802b00f213542178019003a06a48898781052a068401e86f50ee61fdc0228fcd014a0844147805700a200741968009207e004c3ef87ef0dea1dcc26a800b10ce041c3068209166613f42de4045803a0064022403f8e6644341908663044602f40fb80ba8063014400c8015005600f41d880090016219c81f80130fde2ddc5c487df09fe1ccc03c84d5085e1f1c0189089079a2af4331910d03d608540bc811f007e228423080a707463a440aa403180a200ac01e8009207e004c3ef87ef0dea1dcc26d80190016219c5bb8b8909fe1ccc03c84d5085e061c3e3910d0e1a00fc14780610d760c647e685350062174c5a14031844612dc25a80cd019e25344ad89150b1e0ab42448030807f00240058867207e004c3f78b7705462d0c25a803e80c301441d880090016219c81f80130fde2ddc5c487df09fe1ccc0158abd064201e426a842f007a1f1c88682230dea1dd43b98019030e271c147806103c6176c5a1406181723d6c53f8b33038e074a02bc5f90a2500ae0288009207e004c3ef87ef0dea1dd403c84d5085e002c433805515ae407c0d0802a80ab014402a8b8880330144004903f0026002c43387ef16ee2e243ef84ff0e661f1c253811e802b002481f8079002613542178015003238a4143401980a2005400e800900f2002c433903f00261fbc5bb84d5085e2e2400c801b15ae01561ab835116120f3455e4019876200540048079207e004c26a803d003205541d1804780a2002481f80130016219c3f78b770f8e2e2451f910d153e08540f481eb03fe0c7c55e4019803a002403c903f0026135421791b30152006415185da80330144004800b10ce40fc00987ef16ee2e243ef84ff0e6613540c387c7138e006200ec051001201e40058867207e004c3f78b7717121f7c27f873309aa10bc0c387c7138e444c0d0829d075200ac0548e9b007a00665a1828b03c5005602886f5001240fc009807909aa10bc00a878b104200dc1d1802b007a00740d48019051e11fc6318f9880330144004800b10ce2e2481f80130fde2ddc3e387df00f2135400a8a3f153e1fdc00c832d048e1bd476a8315008a3f344fb81fd04fa09fc0949220808b11fc0048491053100762398009207e01e400984d5085e1fdc84c803f035a05ec00e403f80a200240058867168640fc00987ef16ee2e2426a87c7138e19b434f80630b86443425b806f0b8900f6004800b10ce40fc00987ef16ee01e426a842f15ae006c0288009207e002c4338ad70762004c3f78b7717121f7c27f873309aa061c3fa87c7138e21bc81c81a901ea04044bf8a7f168617a488682151b52309c5848f67019e020415f89230896397411281b5031a3312015c0510012002c433903f00261fbc5bb8b890fbe13fc39980790f8e0d240158ad719aa028a015c05100562e2201bc009207e004c03c84d5085e1fdc1d481a10296426400ec01700e5006e02887c717124c041a340178012002c433903f00261fbc5bb8017252a122c23f401780a200240058867207e004c3f78b7717121f7c27f87330f8e047a00ac009207e004c03c84d5085e1e041d380510a46004c3c080190dea00240058867207e1fbc5bb8b890fbe13fc39984d5030e1fdc3e38079076242247e68b09062a2af48338361221a085418f8611023e3d9c8e681f5222642645a19295096e07f4196820a8027014400e8009207e01e400b80370f0a0a6c15d845d0f0615cc07882950a4601cc23e800b10ce006c5b68b890426004c5bb871d04da0ec41e88fcd1612234c55e83610eb6473418f401380a2007400b8009207e01e401b878505360aec22e82130cda002c4338b8916860f6488087830ae603c421782950a4601cc0908473007a006c5b68013138e1c1c2ef9295002a2b5c654804714fe2a7c028819f04da05fc7e681d310a500560288c7d068e01544698015048100de00b878300a2002481f8079002e007401e800b10ce2f6c15d8b431712117403183d90cda006c5b68013138e15cc4d8852f01e2048407e842f033e09b401f9101094e01145bb803723c6177c25a8ad7195229fc0238a9f009614343048298808f0d64023404580a22e240059101094e2f6c38e8a27008a2b5c63e8341064e30c2022c05117120cb4654823f14fe09a413580ab026d00fe44f903e807b002400b801300f200ee0e78784806f01441a0834704820f8480f8261106e234a015c35706a22c246318abc803b002400e88a7207d00760288009002e1e0c03c87850536) (ReplayFast.packedGroup 6 0x3c05b80cc820f3c648ce8849020e4aec3e38ac510d6046a08ec18d013611045e140e1938a038208dc393012202b4055800f0536109c4744107820e4aec3e38393023321ac08ac0a70121041e3e48b2b0f8e2c8c43592bb013e0e4c04880ad015640b40078a6f0536267482e89c1039a030a048c09f01220034046908700e6022c05d825e81ef029c04840318bd600c43e6858d020e03dc0894089851602242e240c981921be4279813c8227015c36886cf0c76044a07ac0f50d9e044e04d80f281eb18ec7d4402d80b206ec01686cf0e1a20340cd40598d961b2412d858b00ad00b60dd81270d9e00b4086855b0259007e2e184b5003e03d40d98cb6804f06343c98027120206e41de80591f71042e1de818c820f1e4c6794105837218ec15040b18d963bc405841018a461e0a005c00d0076002a001c361000503f643780ea81ef1f2c61a40f5832a40da079c67501dd03a61b0890105490356046878281070f4c074899d0fe2035404140f185362f4a074c99d0daa1e0c04a808d001a03540079089050d039e3e8822e815f1fc405740e181c21e0a072c7831f1a03860068072807702dc229803a81bb42fc15d40d18396031c061c0bb04be0614061808d0015020e041800e812f025404b40c1801a025a057c0950f05029605d800a8127421c1d44091813e025a045c0cb0199013e73185d506ee013a041c0b7075101e646092ca80d702bc049800e808b04040224057837206cc0e44051829e1fe47f7404d81b203dc19a909d1885010e0b38042804716342f58547004613dc0d9804c803f1f343e5872d038a033c4a4808b20de1e54404801e809b033c021c18d19f50106455804105d500c62c685eb1ede204440b82f3006212b4011867501b6239402180c103763c1427340438da2413c31d81448063163440b82f3055a3dbc2f584e509c23c145f085470da219d4338863b0071008e2c686cf1cc2030200ec8130a76205a001caa70066014471c836714da008c01980511c72010c553836714da00741a485bf00062bd43b7804b076a18342d08fdf0af212f46fd877915ee020c32d8eb8800700cc553836714da00740288b950062010c5808e39009a024458585e50e6e32f46ad868703261c4416b820b000601aa026c4a70bfa0ed43328af8803b2a9c1b38a6d1c720144019801d0047015c57c401d954e00cc028836700862c0400e8af500462c143998b031aca19b40a88ea31615008e582873314da041457c8cbb0f8e1f24585807900110076553836714da38e4028804300660d2400e8023009a041457c404d8c1a012c09f800f01a2013424d8af6809b02940268b0a814b117479880a481a316fc2ca850d0a2a15e425e8dfb0ed202960268b0b1b9e0292026cb0115fe35b4582401d80a200cc553836714da18341a48e39009604fc2538af7003a14342ca800f009a034200ec04316022bdc24d8aff09022c146c18b050f22212400e40d196162124274403b8daa00ea005c63100150336317800a8197056c00540c78caa002a05dc153001502de0ac800a8167194c00540af8d4a002a056c695001502ae348800a814f1a3c005409f8c92002a04ac52b0015024e350800a811b14b4005400d8a4a002a000c0010019009601281c0811303a405940838c1208b200bc017003501a614e806880f7264c6474079915a12c2030c265002501564258008809b014471c82310692427a011c0511c722a9c1b38a6d0462012c0218349213e48ac19f82df0506008c03c4043954e0d9c53680331c7201441a48043009a2bd2021c04b0c1a04fc021404d8692014471c8aa706ce29b427a80511c7200cc5538b0306920d9c536843f09b6013411a805515b636fc4628c6509be40ec6d08f330996304495940558736020c6df404d846a028c56d8869160615bc5844043846a012c04640339c7201441a4865906c20d9c57e8a6d00662c04026805515ea17ac21f8043087e2be411a8b0318ca036407a90b31882172202ac04b0ec20182026c0511c7219641b0803316020fc458140338cb20d84019804d15f219641b0836714da01ec71c404d812a19641b08afd0126412457a40338cb20d84049870706ce29b471c80510692273c019857709ae0294462906301120152020c04d057500ce020865906c238e4028809f16120bac9158033014b0e9456d403396061e947eb886b0016098c58981e50065027e4388008812b19641b0836714da0144336809f0085010632c836101262bd41b38a6d00a22c1404a80410cda027e7328af6812f18ac005404180a219641b0836714da024c57a8b05012a2bf42c685eb0e6e38e42a381af012e129c27280411a3617dc57b40978cb20d840498af5160a38e41b3809514da01ee028807b00a9025657e873715f2010c6d88cbb1dea151c3e687cb0316046a049c65906c20d9c5368e3900a20d242be804b00c62be402185c501b22bdc30481d681230054581408d8ec231940308e31055502260d58577079501ee71c8051046203e42ed90ed0b8248ac03cc86b001501be319800a80c308d41f382571fc636fa02bc9130bb208c402a401d957a00741b08b0880ab03e41bf8342806b0b3c01a405180a209ca023c051048500160288004808b0144046403f80a22fb201ec05103e1008e0288022806f0144813403180a23c5a015c0510731))) (q (ReplayFast.packedGroup 6 0xc840f59137017a009433885850d99009605c85bf01de036c07d890908e63bfc19a821502f2013c7c080908047043c33a81b3080233743669007101a0364624870c800b0adc59785a3164e268c26d85bf000a14d43c98e7f178610ec83781c503d644dc06d8481090a0094025895309721c4410a8179015212fc127812e800b043404d8005038a1b3401a8816800f168c26d85dd021e0b34310861f0c3a1b14361863b013602740008007030e100466e819709aa034c17880d9042a175c26182dd0a22003a003c94b00da071403a85670e1e1e3c25384b3042a122400386fd03d605e405480f10a250066263804d0bad003600a80330cb2043c022802300322c9c57b8ac516522cac597800d0062009c15b81b90c76041448083bd0da2114412d8401101a203c06d870d20de254c0924027856e0034016825b00b219d400280cf021a009c3688819004a110c2228293064100b60068031056e0b3430e8071005a253c000802f007201f466e8113101a203c031870c8073026c08681c5102e1b3c01ac443088a03a2017c0892201008e0198015008a043c5938af7158a2ca4030886f15be008c591802f07ea0374715402f8fde2fc408180a08047005459787ef021e19bc88084a7144e1c7410a809701a61d841ff8b0d0956008a006c1f707760442005c003021e467407e88ad217e188c22e914d09a9001633880f28007000c4248df08007211c0018067000a4674005802f0069002e0018067006a00148ce87a50016467400287a500760034049914f190d00d64368586801b1e9401d9087218e0032001c849166a00148ce8003003a00be3d2803b005e002e059800a805f0f3c84383a9075a10a414a800f00e6025406380a4801b008406680c700e5000e4248b3515ee4aec4248ac5166a100c0018005233a212c01987a5007621240069181003639cc59a803d100e268c5938b29158a2cac55582b706662d7483c802f11261f1c06a86d5006a0392006c849166a212495d884915ee212414b800307b2467400287a500760034424884b00660114403887116522b145958aab05c62d7414f82b7120200bc05881e7112606cc0dd85c30f8e1f4c08480d50daa02a2017c72d0cda19f433c867f005e031429a82cd25ce242c84380ed00de097c04680a8801b212495d919d000a1e943ee8783001a035401d899d0daa039484383a9190e031c045402f8cfa19fc0174037875a031c05992dc805f020402b8935006d008605980c0800b014c423884915ee00bc00c8003000a21244258b2700ba2cbc0198c4b16522cac5558055008639fc2d1910d1ada2b1410a84a700721f5444983f5080e00841a3858501f200f48a140398cda19f433f85db007e036407c8a6f037633ac08b8145007210142274063824a41ba02ec84900060014764802f908e21240178af6808b01ec4c7402f9e32027c8ce8003000a21245948061005e4aec0218ac500aa21ac02e878f133a02bc035800f011e011202ecd05014e11e202ac9a300c62c8c33c85391126450c02a84051cfe16140198aab01de168c032809a8087268c2018357208a32b433f8055155639fc480806d028a0aba017c84900c22ca478c809f233a000c002805d008600bc56240a7a19a2a32017c7d10f9e1f1c4d1887101564604586802f014e16bc3ca87931016070c02b84f70da222440b7844c8157433474f8a8d042a0dac05540a78fa21f3c3e389a30b1a17ac87d8cfb0b5e2a3417a80e7046a107c48b872714de129c0dd80bf1fe2151c07a8643112205bc76940439092000c002919d013e01743e887cf0f8e268c383840306ae02b48c08b0d005e16bc06780431016037c05340ad9092131c74f8ccb042a02ae4258096814f0d5c3e887cf0b1a17ac87d85af0102248c1138faa80bb1f443e787c71346018c591867910da2b7c02e8ac5014e2c34335884b155644dc2d18bc30f26202402b86ce814f1f1c1c986790fa21f3c4d18d230a8e008c31a81af0376038453783dd018501763e3867910da2b7c1c987d10f9e268c201886b06ae086407080e7019e058c08e818d00ba032204fcbe5000721248d18849166a000c8ce886b0f4a22fc04f800b1f39000e42380028123012c09c400390922cd40718849166a4674001886b00bf04543d98090806f113c825844a8007000c740401d90924aea001c0e300a6212457b80a71e32467401b84db0d7621244d1806116522c8c4258aab0006168c435853900ee2cac88692d522a6055c010840505e6205c00e805e8043033c010820b198a042c30840a79e3246743e48849165621ac03b4097951a44dc1284037909200dc0094091813e03dc08a80a7019a025c04683db052a02dc00780cb074e0bb48f54077813e01da01bc849006e2cd203bc11f0726024407080ad01560f7405d8504806f3c4c423810707fa3c648ce80eb006e0fd46038118806f100c1fe83f5109201dc08d8036823f1fcc3f88121023d00de4248b0d16522c8c95d8d4d10d600dc59580910fe61fc4090c0ad001d046e03b83f50f8e1f2401bcb2315be2b14595811b1b961a0c25380d9006e0d02083c847233a041c4248b290242212495d889310d619b404f80f7019a025c0068069017602dc84383a7138a453c007412190922c345918d4d2576224c4358b2b0cda024604f811f0726024208fc7f30fe2) (q (ReplayFast.packedGroup 4 0x2e00e80011092035a001c849166a4674001886b00be038a001c849166a21248ce80030016000446180e300020f4c20a8985016a3f0c714837b06f20a6c12091b680170004002cac516563b244368a3f15be035c546400390922cd48ce886b00ee038a000c8471092004c00580031096196442480330002001401e801b15ee005c02080f9165244dc5468b2f19a609440438ade800b2124001800710922ca40028b2b0e5a002c57b8b27109600cc000832d00061964087888d165e00340dc863b12020ef4365825b1ece19d443782be801b2124001884b0cb2002c0198001000a2c9c57b8b2f1652043c4d18b2b0e5a168c018800d16462cb40a48019013600540c384d51b9e09ec03f82bb07622704843831f020244dc07f90d6803314d473f90870f8e01fa00ac42b15ee238c0e2870f042a028c1a380d901f229bc01581bb022e0924024400d96522cac39689a3021e19bc042801f01b21c3c10a8d8d02910016424800100162ca4424884b00662bdc0018005165e001e00a8b2c800b2c9c0878b2d000a289c2539101164601440148e2a800b085411a80968003212c0058003109246740068ac515ee005403080330cb2177401e801b2302006459582b7165e2ca42d18b271346085c0878149000e008c002805b02c606e41de80010cc6) (ReplayFast.packedGroup 3 0x48849002621240018007021e2cb400287a500020f4c01d803700f1001e00180071be1001674380ea800721240018005165a1b74000400580062cb400088af021e001404c8148800b32ac30782bb0941000e740884710922cb442480030002468c20a8985180e3f0c14d806910d602dc05d800f138a01cc3c1857b0041000e071919d000600044358849001600144e280830001002e00083d301a1000e001800b008e212c5328001087a21c47438ae7132e2a9454280108007212c0018849007a002c532804707360c94000843d10e22ca455591370021)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  intro h42 h53 h58 h59 h61 h64 h122 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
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
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2855,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,Z3965,Z875,Z875⟩,Z1540,Z2258⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3198,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z4031,Z1001,Z1001⟩,Z1693,Z2393⟩,⟨⟨Z519,Z3412,Z519,Z519⟩,⟨Z1193,Z4096,Z1193,Z1193⟩,Z1839,(R u122 Z2581 122)⟩,⟨⟨(R u70 Z677 70),Z3900,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1410,(R Z4161 u53 53),Z1410,Z1410⟩,Z2016,Z2742⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2892,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z913,Z3981,Z913,Z913⟩,Z1567,(R u61 Z2286 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3260 u123 123) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z4047,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1743,Z2419⟩,⟨⟨Z557,Z3501,Z557,Z557⟩,⟨(R (R (R Z1292 u25 25) u58 58) u154 154),Z4112,(R (R (R Z1292 u25 25) u58 58) u154 154),(R (R (R Z1292 u25 25) u58 58) u154 154)⟩,Z1883,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z723 71),Z3916,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1457,Z2054,(R Z2778 u53 53)⟩⟩,⟨⟨⟨Z141,(R u122 (R u121 Z2974 121) 122),Z141,Z141⟩,⟨Z947,Z3997,Z947,Z947⟩,Z1590,(R Z2351 u42 42)⟩,⟨⟨(R Z443 u42 42),Z3305,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u70 Z1099 70),Z4063,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1775,Z2444⟩,⟨⟨Z579,Z3611,Z579,Z579⟩,⟨(R (R Z1371 u89 89) u123 123),Z4129,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u6 Z1925 6),Z2660⟩,⟨⟨Z768,Z3932,Z768,Z768⟩,Z1496,Z2188,Z2801⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3095,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z982,Z4013,Z982,Z982⟩,Z1629,Z2376⟩,⟨⟨Z481,Z3351,Z481,Z481⟩,⟨(R u71 Z1146 71),Z4080,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1820 u164 164),Z2471⟩,⟨⟨(R Z630 u69 69),Z3752,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1388,Z4145,Z1388,Z1388⟩,(R u7 Z1976 7),Z2683⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3949,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1519,Z2229,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2862,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,(R Z3969 u53 53),Z884,Z884⟩,Z1546,Z2264⟩,⟨⟨(R u71 Z308 71),(R u122 Z3203 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1005,Z4035,Z1005,Z1005⟩,(R Z1715 u42 42),Z2401⟩,⟨⟨Z525,Z3425,Z525,Z525⟩,⟨Z1200,Z4100,Z1200,Z1200⟩,Z1844,Z2604⟩,⟨⟨(R u7 Z688 7),Z3904,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1418,Z4165,Z1418,Z1418⟩,Z2023,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2900,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z923,Z3985,Z923,Z923⟩,Z1572,Z2317⟩,⟨⟨Z368,Z3291,Z368,Z368⟩,⟨(R u6 Z1069 6),Z4051,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1748,Z2424⟩,⟨⟨Z561,Z3521,Z561,Z561⟩,⟨(R u122 Z1315 122),(R Z4116 u42 42),(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1890,Z2647⟩,⟨⟨(R u71 Z730 71),Z3920,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1477 u89 89) u125 125),Z2062,Z2783⟩⟩,⟨⟨⟨Z164,(R u122 (R u121 Z2978 121) 122),Z164,Z164⟩,⟨Z951,Z4001,Z951,Z951⟩,(R (R Z1609 u64 64) u160 160),Z2358⟩,⟨⟨Z453,Z3310,Z453,Z453⟩,⟨Z1105,Z4068,Z1105,Z1105⟩,Z1783,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z607,Z3633,Z607,Z607⟩,⟨Z1375,Z4133,Z1375,Z1375⟩,(R u70 Z1941 70),Z2664⟩,⟨⟨Z775,Z3936,Z775,Z775⟩,Z1505,(R (R Z2195 u59 59) u171 171),Z2811⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u61 (R u57 Z3112 57) 61),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z986,Z4017,Z986,Z986⟩,Z1635,Z2380⟩,⟨⟨Z493,Z3372,Z493,Z493⟩,⟨(R u71 Z1153 71),Z4084,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1826,Z2482⟩,⟨⟨(R u6 Z648 6),Z3817,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1392,Z4149,Z1392,Z1392⟩,(R u71 Z1988 71),Z2689⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3953,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1528,Z2233,Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2880 u64 64) u184 184),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z896,Z3973,Z896,Z896⟩,Z1558,Z2270⟩,⟨⟨(R u71 Z312 71),Z3231,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z4039,Z1035,Z1035⟩,Z1724,Z2410⟩,⟨⟨Z532,Z3446,Z532,Z532⟩,⟨Z1210,Z4104,Z1210,Z1210⟩,Z1849,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨(R u7 Z703 7),Z3908,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1423,Z2034,Z2764⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2905,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z929,Z3989,Z929,Z929⟩,Z1578,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3295,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z4055,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1757,Z2430⟩,⟨⟨Z566,Z3547,Z566,Z566⟩,⟨(R (R (R Z1344 u25 25) u59 59) u155 155),(R Z4120 u42 42),(R (R (R Z1344 u25 25) u59 59) u155 155),(R (R (R Z1344 u25 25) u59 59) u155 155)⟩,(R Z1901 u69 69),Z2651⟩,⟨⟨Z746,Z3924,Z746,Z746⟩,Z1481,(R u122 Z2157 122),Z2787⟩⟩,⟨⟨⟨Z190,(R u122 (R u121 Z2982 121) 122),Z190,Z190⟩,⟨(R Z973 u148 148),(R Z4005 u53 53),(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1613 u64 64) u160 160),Z2362⟩,⟨⟨Z463,Z3315,Z463,Z463⟩,⟨(R u7 Z1118 7),(R Z4072 u53 53),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1794,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z613,Z3644,Z613,Z613⟩,⟨Z1379,Z4137,Z1379,Z1379⟩,(R u70 Z1949 70),Z2675⟩,⟨⟨Z784,Z3941,Z784,Z784⟩,Z1510,(R (R Z2217 u105 105) u123 123),Z2815⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3158,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z992,Z4022,Z992,Z992⟩,Z1639,Z2384⟩,⟨⟨Z503,Z3378,Z503,Z503⟩,⟨Z1163,Z4088,Z1163,Z1163⟩,Z1830,Z2486⟩,⟨⟨(R u70 Z661 70),Z3825,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1402,(R Z4153 u53 53),Z1402,Z1402⟩,(R u71 Z1997 71),Z2693⟩,⟨⟨Z856,(R Z3957 u42 42),Z856,Z856⟩,Z1532,Z2243,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z2885 u64 64) u184 184),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z903,Z3977,Z903,Z903⟩,Z1563,Z2275⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3247,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,(R Z4043 u53 53),Z1043,Z1043⟩,Z1731,Z2414⟩,⟨⟨(R Z553 u140 140),Z3491,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1269,(R Z4108 u53 53),Z1269,Z1269⟩,(R (R Z1876 u5 5) u53 53),Z2630⟩,⟨⟨(R u71 Z714 71),Z3912,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1427,Z2045,Z2768⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2909,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,(R Z3993 u42 42),Z937,Z937⟩,Z1585,Z2332⟩,⟨⟨Z421,Z3299,Z421,Z421⟩,⟨(R u70 Z1091 70),Z4059,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1768,Z2434⟩,⟨⟨Z575,Z3602,Z575,Z575⟩,⟨Z1354,Z4124,Z1354,Z1354⟩,(R u6 Z1920 6),Z2656⟩,⟨⟨Z755,Z3928,Z755,Z755⟩,Z1488,(R u122 Z2162 122),Z2792⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u122 Z3089 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z977 u148 148),Z4009,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1622,Z2367⟩,⟨⟨Z474,Z3319,Z474,Z474⟩,⟨(R u7 Z1130 7),Z4076,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1798,Z2467⟩,⟨⟨Z622,Z3690,Z622,Z622⟩,⟨Z1384,Z4141,Z1384,Z1384⟩,Z1958,Z2679⟩,⟨⟨Z790,Z3945,Z790,Z790⟩,Z1514,(R Z2221 u123 123),(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z997,Z4026,Z997,Z997⟩,(R u65 Z1670 65),Z2388⟩,⟨⟨Z510,Z3385,Z510,Z510⟩,⟨Z1184,Z4092,Z1184,Z1184⟩,Z1834,(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨(R u70 Z670 70),Z3895,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1406,Z4157,Z1406,Z1406⟩,(R u71 Z2003 71),Z2699⟩,⟨⟨Z866,Z3961,Z866,Z866⟩,Z1536,Z2254,Z2849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2856,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z3966,Z876,Z876⟩,Z1541,Z2259⟩,⟨⟨(R u71 Z301 71),Z3200,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z4032,Z1002,Z1002⟩,Z1696,Z2394⟩,⟨⟨Z521,Z3413,Z521,Z521⟩,⟨Z1194,(R Z4097 u53 53),Z1194,Z1194⟩,Z1841,Z2583⟩,⟨⟨(R u70 Z679 70),Z3901,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1412,Z4162,Z1412,Z1412⟩,Z2017,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2893,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z916,Z3982,Z916,Z916⟩,Z1569,Z2304⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3261 u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1056 u69 69),Z4048,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1744,Z2420⟩,⟨⟨Z558,Z3505,Z558,Z558⟩,⟨(R (R (R Z1293 u25 25) u58 58) u154 154),(R Z4113 u42 42),(R (R (R Z1293 u25 25) u58 58) u154 154),(R (R (R Z1293 u25 25) u58 58) u154 154)⟩,Z1884,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z726 71),(R Z3917 u42 42),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,Z2059,Z2780⟩⟩,⟨⟨⟨Z161,(R u122 (R u121 Z2975 121) 122),Z161,Z161⟩,⟨Z948,Z3998,Z948,Z948⟩,Z1595,(R Z2354 u42 42)⟩,⟨⟨Z448,Z3306,Z448,Z448⟩,⟨(R u70 Z1100 70),Z4064,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1777,Z2446⟩,⟨⟨Z580,Z3612,Z580,Z580⟩,⟨(R (R Z1372 u89 89) u123 123),Z4130,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1935 70),Z2661⟩,⟨⟨Z769,Z3933,Z769,Z769⟩,Z1497,(R (R (R Z2191 u41 41) u59 59) u171 171),Z2804⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3103 u123 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z983,Z4014,Z983,Z983⟩,Z1631,Z2377⟩,⟨⟨Z484,Z3352,Z484,Z484⟩,⟨(R u71 Z1148 71),Z4081,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1823 u164 164),Z2475⟩,⟨⟨Z633,Z3754,Z633,Z633⟩,⟨Z1389,Z4146,Z1389,Z1389⟩,(R u7 Z1977 7),Z2684⟩,⟨⟨(R u65 Z821 65),Z3950,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1520,Z2230,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2863,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,(R Z3970 u53 53),Z892,Z892⟩,Z1547,Z2266⟩,⟨⟨(R u71 Z309 71),(R Z3208 u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4036,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1720,Z2406⟩,⟨⟨Z526,Z3427,Z526,Z526⟩,⟨Z1202,Z4101,Z1202,Z1202⟩,Z1846,Z2613⟩,⟨⟨(R u7 Z691 7),Z3905,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1419,Z4166,Z1419,Z1419⟩,Z2025,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2901,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,Z3986,Z925,Z925⟩,Z1573,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3292,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),(R Z4052 u42 42),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1751,Z2425⟩,⟨⟨Z563,Z3524,Z563,Z563⟩,⟨(R Z1316 u89 89),(R Z4117 u42 42),(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1892,Z2648⟩,⟨⟨(R u71 Z732 71),Z3921,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1478 u125 125),Z2063,Z2784⟩⟩,⟨⟨⟨Z187,(R u122 (R u121 Z2979 121) 122),Z187,Z187⟩,⟨Z952,Z4002,Z952,Z952⟩,(R (R Z1610 u64 64) u160 160),Z2359⟩,⟨⟨Z454,Z3311,Z454,Z454⟩,⟨Z1110,Z4069,Z1110,Z1110⟩,Z1784,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z609,Z3635,Z609,Z609⟩,⟨Z1376,Z4134,Z1376,Z1376⟩,(R u70 Z1944 70),Z2665⟩,⟨⟨Z777,Z3937,Z777,Z777⟩,Z1506,Z2203,Z2812⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u61 (R u57 Z3117 57) 61),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z987,Z4018,Z987,Z987⟩,Z1636,Z2381⟩,⟨⟨Z495,Z3373,Z495,Z495⟩,⟨(R u71 Z1155 71),(R Z4085 u53 53),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1827,Z2483⟩,⟨⟨(R u6 Z650 6),Z3820,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1393,Z4150,Z1393,Z1393⟩,(R u71 Z1991 71),Z2690⟩,⟨⟨Z845,Z3954,Z845,Z845⟩,Z1529,Z2240,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2881 u64 64) u184 184),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z3974,Z897,Z897⟩,Z1560,Z2272⟩,⟨⟨(R u71 Z313 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z4040,Z1037,Z1037⟩,Z1725,Z2411⟩,⟨⟨(R Z550 u140 140),Z3472,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1212,Z4105,Z1212,Z1212⟩,Z1850,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z704 7),Z3909,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1424,Z2038,Z2765⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2906,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,Z3990,Z931,Z931⟩,Z1579,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3296,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z4056,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1758,Z2431⟩,⟨⟨Z567,Z3548,Z567,Z567⟩,⟨(R (R (R Z1345 u25 25) u59 59) u155 155),(R Z4121 u42 42),(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R (R Z1345 u25 25) u59 59) u155 155)⟩,(R Z1902 u69 69),Z2652⟩,⟨⟨Z749,Z3925,Z749,Z749⟩,Z1482,(R u122 Z2159 122),Z2788⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u122 Z2998 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z974 u148 148),(R Z4006 u53 53),(R Z974 u148 148),(R Z974 u148 148)⟩,Z1617,Z2363⟩,⟨⟨Z468,Z3316,Z468,Z468⟩,⟨(R u7 Z1120 7),Z4073,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1795,Z2462⟩,⟨⟨Z616,Z3645,Z616,Z616⟩,⟨Z1380,Z4138,Z1380,Z1380⟩,(R u70 Z1950 70),Z2676⟩,⟨⟨Z786,Z3942,Z786,Z786⟩,Z1511,(R Z2218 u105 105),Z2823⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u61 Z3166 61),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z993,Z4023,Z993,Z993⟩,Z1640,Z2385⟩,⟨⟨Z504,Z3380,Z504,Z504⟩,⟨Z1172,Z4089,Z1172,Z1172⟩,Z1831,Z2487⟩,⟨⟨(R u70 Z664 70),Z3854,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1403,Z4154,Z1403,Z1403⟩,(R u71 Z1999 71),Z2694⟩,⟨⟨Z858,(R Z3958 u42 42),Z858,Z858⟩,Z1533,Z2250,Z2845⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2886,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,Z3978,Z905,Z905⟩,Z1564,Z2276⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3257,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z4044,Z1045,Z1045⟩,Z1733,Z2415⟩,⟨⟨Z554,Z3495,Z554,Z554⟩,⟨Z1280,Z4109,Z1280,Z1280⟩,Z1879,Z2639⟩,⟨⟨(R u71 Z717 71),Z3913,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,Z2048,Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2910,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z939,(R Z3994 u42 42),Z939,Z939⟩,Z1586,Z2333⟩,⟨⟨Z424,Z3300,Z424,Z424⟩,⟨(R u70 Z1093 70),Z4060,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1769,Z2435⟩,⟨⟨Z576,Z3608,Z576,Z576⟩,⟨Z1356,Z4125,Z1356,Z1356⟩,(R u6 Z1921 6),Z2657⟩,⟨⟨Z758,(R Z3929 u53 53),Z758,Z758⟩,Z1492,(R u122 Z2163 122),Z2793⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u122 Z3090 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,Z4010,Z978,Z978⟩,Z1623,Z2368⟩,⟨⟨Z477,Z3320,Z477,Z477⟩,⟨(R u71 Z1139 71),Z4077,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1799,Z2468⟩,⟨⟨Z625,Z3696,Z625,Z625⟩,⟨Z1385,(R Z4142 u53 53),Z1385,Z1385⟩,(R u7 Z1965 7),Z2680⟩,⟨⟨Z791,Z3946,Z791,Z791⟩,Z1516,(R (R Z2222 u105 105) u123 123),(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u122 Z3195 122),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z998,(R Z4027 u53 53),Z998,Z998⟩,(R u65 Z1673 65),Z2389⟩,⟨⟨Z512,Z3386,Z512,Z512⟩,⟨Z1186,Z4093,Z1186,Z1186⟩,Z1835,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨(R u70 Z673 70),Z3896,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1407,(R Z4158 u53 53),Z1407,Z1407⟩,(R u71 Z2004 71),Z2729⟩,⟨⟨Z868,Z3962,Z868,Z868⟩,Z1537,Z2255,Z2850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2857,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z880,Z3967,Z880,Z880⟩,Z1543,Z2260⟩,⟨⟨(R u71 Z302 71),(R u122 Z3201 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z4033,Z1003,Z1003⟩,Z1699,Z2395⟩,⟨⟨Z522,Z3415,Z522,Z522⟩,⟨Z1196,Z4098,Z1196,Z1196⟩,Z1842,(R Z2590 u113 113)⟩,⟨⟨Z682,Z3902,Z682,Z682⟩,⟨Z1413,Z4163,Z1413,Z1413⟩,Z2019,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2896,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z919,Z3983,Z919,Z919⟩,Z1570,Z2306⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3262 u123 123),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z4049,Z1057,Z1057⟩,Z1745,Z2421⟩,⟨⟨Z559,Z3506,Z559,Z559⟩,⟨(R (R Z1295 u58 58) u154 154),(R Z4114 u42 42),(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1886,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z727 71),(R Z3918 u42 42),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1468,Z2060,Z2781⟩⟩,⟨⟨⟨Z162,(R u122 (R u121 Z2976 121) 122),Z162,Z162⟩,⟨Z949,Z3999,Z949,Z949⟩,Z1601,Z2356⟩,⟨⟨Z450,Z3308,Z450,Z450⟩,⟨(R u70 Z1102 70),(R Z4066 u42 42),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1778,Z2448⟩,⟨⟨Z586,Z3613,Z586,Z586⟩,⟨(R Z1373 u123 123),Z4131,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1938 70),Z2662⟩,⟨⟨Z771,Z3934,Z771,Z771⟩,Z1499,(R (R (R Z2193 u41 41) u59 59) u171 171),Z2805⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u61 (R u57 Z3106 57) 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z984,Z4015,Z984,Z984⟩,Z1633,Z2378⟩,⟨⟨Z487,Z3353,Z487,Z487⟩,⟨(R u71 Z1150 71),Z4082,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1824 u164 164),Z2479⟩,⟨⟨(R u6 Z644 6),Z3756,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1390,Z4147,Z1390,Z1390⟩,(R u7 Z1978 7),Z2685⟩,⟨⟨(R u65 Z824 65),Z3951,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1522,Z2231,Z2837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2869,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z3971,Z894,Z894⟩,Z1552,Z2267⟩,⟨⟨(R u71 Z310 71),Z3211,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,(R Z4037 u42 42),Z1032,Z1032⟩,Z1721,Z2408⟩,⟨⟨Z527,Z3441,Z527,Z527⟩,⟨Z1204,(R Z4102 u42 42),Z1204,Z1204⟩,Z1847,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨(R u7 Z694 7),Z3906,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1420,Z4167,Z1420,Z1420⟩,Z2028,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2902,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z926,Z3987,Z926,Z926⟩,Z1575,(R Z2324 u105 105)⟩,⟨⟨(R u1 Z373 1),Z3293,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z4053,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1752,Z2427⟩,⟨⟨Z564,Z3545,Z564,Z564⟩,⟨Z1322,(R (R Z4118 u42 42) u53 53),Z1322,Z1322⟩,Z1895,Z2649⟩,⟨⟨Z735,Z3922,Z735,Z735⟩,(R (R Z1479 u89 89) u125 125),(R u122 Z2155 122),Z2785⟩⟩,⟨⟨⟨Z188,(R u122 (R u121 Z2980 121) 122),Z188,Z188⟩,⟨Z958,Z4003,Z958,Z958⟩,(R (R Z1611 u64 64) u160 160),Z2360⟩,⟨⟨Z459,Z3312,Z459,Z459⟩,⟨(R u7 Z1113 7),Z4070,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1786,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z610,Z3641,Z610,Z610⟩,⟨Z1377,(R Z4135 u53 53),Z1377,Z1377⟩,(R u70 Z1946 70),Z2667⟩,⟨⟨Z778,Z3938,Z778,Z778⟩,Z1508,Z2205,Z2813⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u61 (R u57 Z3118 57) 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z989,Z4019,Z989,Z989⟩,Z1637,Z2382⟩,⟨⟨Z496,Z3375,Z496,Z496⟩,⟨(R u71 Z1156 71),Z4086,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1828,Z2484⟩,⟨⟨(R u6 Z651 6),Z3823,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1394,Z4151,Z1394,Z1394⟩,(R u71 Z1993 71),Z2691⟩,⟨⟨Z849,Z3955,Z849,Z849⟩,Z1530,Z2241,Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2882 u184 184),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z3975,Z898,Z898⟩,Z1561,Z2273⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3245,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,Z4041,Z1039,Z1039⟩,Z1727,Z2412⟩,⟨⟨(R Z551 u140 140),Z3488,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1213,Z4106,Z1213,Z1213⟩,Z1851,Z2626⟩,⟨⟨(R u7 Z706 7),Z3910,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1425,Z2042,Z2766⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2907,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z933,Z3991,Z933,Z933⟩,Z1581,Z2329⟩,⟨⟨(R u65 Z405 65),Z3297,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z4057,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1760,Z2432⟩,⟨⟨Z569,Z3550,Z569,Z569⟩,⟨(R (R (R Z1346 u25 25) u59 59) u155 155),(R Z4122 u42 42),(R (R (R Z1346 u25 25) u59 59) u155 155),(R (R (R Z1346 u25 25) u59 59) u155 155)⟩,Z1905,Z2653⟩,⟨⟨Z751,Z3926,Z751,Z751⟩,Z1485,(R u122 Z2160 122),Z2790⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3052,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z975 u148 148),Z4007,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1620,Z2365⟩,⟨⟨Z472,Z3317,Z472,Z472⟩,⟨(R u7 Z1127 7),Z4074,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1796,Z2464⟩,⟨⟨Z618,Z3661,Z618,Z618⟩,⟨Z1381,Z4139,Z1381,Z1381⟩,(R u70 Z1951 70),Z2677⟩,⟨⟨Z787,Z3943,Z787,Z787⟩,Z1512,(R (R Z2219 u105 105) u123 123),Z2824⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u61 Z3167 61),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z995,Z4024,Z995,Z995⟩,(R u1 Z1644 1),Z2386⟩,⟨⟨Z506,Z3382,Z506,Z506⟩,⟨Z1178,Z4090,Z1178,Z1178⟩,Z1832,Z2541⟩,⟨⟨(R u70 Z667 70),Z3866,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1404,Z4155,Z1404,Z1404⟩,(R u71 Z2000 71),Z2695⟩,⟨⟨Z860,Z3959,Z860,Z860⟩,Z1534,Z2251,Z2846⟩⟩⟩,⟨⟨⟨⟨Z35,Z2890,Z35,Z35⟩,⟨Z907,Z3979,Z907,Z907⟩,Z1565,(R u61 Z2279 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3258 u123 123) u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,Z4045,Z1048,Z1048⟩,Z1741,Z2416⟩,⟨⟨Z555,Z3498,Z555,Z555⟩,⟨Z1286,Z4110,Z1286,Z1286⟩,Z1880,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z720 71),Z3914,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1449 u25 25) u157 157),Z2049,Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2911,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,Z3995,Z942,Z942⟩,Z1587,Z2343⟩,⟨⟨Z427,Z3303,Z427,Z427⟩,⟨(R u70 Z1095 70),Z4061,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1773,Z2437⟩,⟨⟨Z577,Z3609,Z577,Z577⟩,⟨Z1365,Z4126,Z1365,Z1365⟩,(R u6 Z1923 6),Z2658⟩,⟨⟨Z760,(R Z3930 u53 53),Z760,Z760⟩,Z1493,(R Z2165 u105 105),Z2794⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u122 Z3091 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z979,Z4011,Z979,Z979⟩,Z1626,Z2369⟩,⟨⟨Z478,Z3321,Z478,Z478⟩,⟨(R u71 Z1142 71),Z4078,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1803,Z2469⟩,⟨⟨(R Z627 u69 69),Z3743,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1386,Z4143,Z1386,Z1386⟩,(R u7 Z1967 7),Z2681⟩,⟨⟨(R u1 Z795 1),Z3947,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1517,Z2223,Z2833⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u122 Z3196 122),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z4029,Z999,Z999⟩,(R u65 Z1679 65),Z2390⟩,⟨⟨Z513,Z3388,Z513,Z513⟩,⟨Z1190,Z4094,Z1190,Z1190⟩,Z1837,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨(R u70 Z674 70),Z3897,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1408,(R Z4159 u53 53),Z1408,Z1408⟩,Z2005,Z2730⟩,⟨⟨Z872,Z3963,Z872,Z872⟩,Z1538,Z2256,Z2853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2859,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z3968,Z882,Z882⟩,Z1544,Z2262⟩,⟨⟨(R u71 Z303 71),(R u122 Z3202 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z4034,Z1004,Z1004⟩,Z1705,Z2399⟩,⟨⟨Z524,Z3417,Z524,Z524⟩,⟨Z1198,Z4099,Z1198,Z1198⟩,Z1843,Z2594⟩,⟨⟨Z686,Z3903,Z686,Z686⟩,⟨Z1415,Z4164,Z1415,Z1415⟩,Z2022,(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2899,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z921,Z3984,Z921,Z921⟩,Z1571,Z2311⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z4050,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1746,Z2422⟩,⟨⟨Z560,Z3517,Z560,Z560⟩,⟨(R u122 Z1308 122),(R Z4115 u42 42),(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1889,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z729 71),Z3919,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1476 u89 89) u125 125),Z2061,Z2782⟩⟩,⟨⟨⟨Z163,(R u122 (R u121 Z2977 121) 122),Z163,Z163⟩,⟨Z950,Z4000,Z950,Z950⟩,(R Z1608 u160 160),Z2357⟩,⟨⟨Z451,Z3309,Z451,Z451⟩,⟨(R u70 Z1103 70),Z4067,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1780,Z2450⟩,⟨⟨(R Z602 u5 5),Z3632,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4132,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1940 70),Z2663⟩,⟨⟨Z772,Z3935,Z772,Z772⟩,Z1500,(R (R (R Z2194 u41 41) u59 59) u171 171),Z2806⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u61 (R u57 Z3111 57) 61),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z985,Z4016,Z985,Z985⟩,Z1634,Z2379⟩,⟨⟨Z490,Z3355,Z490,Z490⟩,⟨(R u71 Z1152 71),Z4083,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1825 u164 164),Z2480⟩,⟨⟨(R u6 Z647 6),Z3757,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1391,(R Z4148 u53 53),Z1391,Z1391⟩,(R Z1979 u167 167),Z2686⟩,⟨⟨(R u65 Z830 65),Z3952,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1523,Z2232,Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,Z3972,Z895,Z895⟩,Z1553,Z2269⟩,⟨⟨(R u71 Z311 71),(R u61 Z3227 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z4038,Z1034,Z1034⟩,Z1722,Z2409⟩,⟨⟨Z528,Z3445,Z528,Z528⟩,⟨Z1207,Z4103,Z1207,Z1207⟩,Z1848,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨(R u7 Z695 7),Z3907,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1421,Z2033,Z2753⟩⟩,⟨⟨⟨Z88,Z2903,Z88,Z88⟩,⟨Z928,Z3988,Z928,Z928⟩,Z1576,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3294,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨(R u6 Z1074 6),Z4054,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1754,Z2429⟩,⟨⟨Z565,Z3546,Z565,Z565⟩,⟨Z1339,(R Z4119 u42 42),Z1339,Z1339⟩,(R Z1900 u69 69),Z2650⟩,⟨⟨Z739,Z3923,Z739,Z739⟩,(R (R Z1480 u89 89) u125 125),Z2156,Z2786⟩⟩,⟨⟨⟨Z189,(R u122 (R u121 Z2981 121) 122),Z189,Z189⟩,⟨(R Z972 u148 148),Z4004,(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R Z1612 u64 64) u160 160),Z2361⟩,⟨⟨Z460,Z3313,Z460,Z460⟩,⟨(R u7 Z1116 7),Z4071,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1789,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z612,Z3642,Z612,Z612⟩,⟨Z1378,Z4136,Z1378,Z1378⟩,(R u70 Z1947 70),Z2674⟩,⟨⟨Z781,Z3940,Z781,Z781⟩,Z1509,Z2214,Z2814⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u61 (R u57 Z3124 57) 61),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z990,(R Z4021 u42 42),Z990,Z990⟩,Z1638,Z2383⟩,⟨⟨Z501,Z3376,Z501,Z501⟩,⟨Z1158,Z4087,Z1158,Z1158⟩,Z1829,Z2485⟩,⟨⟨(R u6 Z653 6),Z3824,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1395,Z4152,Z1395,Z1395⟩,(R u71 Z1994 71),Z2692⟩,⟨⟨Z854,Z3956,Z854,Z854⟩,Z1531,Z2242,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2884 u64 64) u184 184),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z900,Z3976,Z900,Z900⟩,Z1562,Z2274⟩,⟨⟨Z315,Z3246,Z315,Z315⟩,⟨Z1041,Z4042,Z1041,Z1041⟩,Z1730,Z2413⟩,⟨⟨(R Z552 u140 140),Z3489,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1214,Z4107,Z1214,Z1214⟩,Z1852,Z2627⟩,⟨⟨(R Z709 u143 143),Z3911,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1426,Z2043,Z2767⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2908,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,Z3992,Z935,Z935⟩,Z1584,Z2331⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3298,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1089 70),(R Z4058 u53 53),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1763,Z2433⟩,⟨⟨Z574,Z3551,Z574,Z574⟩,⟨(R (R Z1347 u59 59) u155 155),Z4123,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R u6 Z1918 6),Z2655⟩,⟨⟨Z752,Z3927,Z752,Z752⟩,Z1487,Z2161,Z2791⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3072,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z976 u148 148),Z4008,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1621,Z2366⟩,⟨⟨Z473,Z3318,Z473,Z473⟩,⟨(R u7 Z1129 7),Z4075,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1797,Z2465⟩,⟨⟨Z619,Z3689,Z619,Z619⟩,⟨Z1382,Z4140,Z1382,Z1382⟩,Z1952,Z2678⟩,⟨⟨Z789,Z3944,Z789,Z789⟩,Z1513,(R (R Z2220 u105 105) u123 123),(R Z2828 u53 53)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u61 Z3168 61),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z996,Z4025,Z996,Z996⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2387⟩,⟨⟨Z507,Z3384,Z507,Z507⟩,⟨Z1181,(R Z4091 u42 42),Z1181,Z1181⟩,Z1833,Z2560⟩,⟨⟨(R u70 Z668 70),Z3868,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1405,Z4156,Z1405,Z1405⟩,(R u71 Z2002 71),Z2697⟩,⟨⟨Z863,Z3960,Z863,Z863⟩,Z1535,Z2253,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2891,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z911,Z3980,Z911,Z911⟩,Z1566,(R u61 Z2284 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3259 u123 123) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z4046,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1742,Z2418⟩,⟨⟨Z556,Z3500,Z556,Z556⟩,⟨(R (R (R Z1291 u25 25) u58 58) u154 154),Z4111,(R (R (R Z1291 u25 25) u58 58) u154 154),(R (R (R Z1291 u25 25) u58 58) u154 154)⟩,Z1881,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z721 71),Z3915,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1456,Z2051,(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u122 (R u121 Z2973 121) 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,Z3996,Z945,Z945⟩,Z1589,Z2345⟩,⟨⟨Z433,Z3304,Z433,Z433⟩,⟨(R u70 Z1097 70),Z4062,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1774,Z2439⟩,⟨⟨Z578,Z3610,Z578,Z578⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4127 u53 53),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u6 Z1924 6),Z2659⟩,⟨⟨Z763,Z3931,Z763,Z763⟩,Z1494,Z2170,Z2800⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u122 Z3094 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z981,Z4012,Z981,Z981⟩,Z1628,Z2371⟩,⟨⟨Z480,Z3328,Z480,Z480⟩,⟨(R u71 Z1144 71),(R Z4079 u42 42),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1812,Z2470⟩,⟨⟨(R Z628 u69 69),Z3746,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1387,Z4144,Z1387,Z1387⟩,(R u7 Z1968 7),Z2682⟩,⟨⟨(R u1 Z798 1),Z3948,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1518,Z2228,Z2834⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u122 Z3197 122),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z4030,Z1000,Z1000⟩,(R (R Z1687 u105 105) u113 113),Z2392⟩,⟨⟨Z516,Z3390,Z516,Z516⟩,⟨Z1191,Z4095,Z1191,Z1191⟩,Z1838,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u70 Z676 70),Z3898,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1409,(R Z4160 u53 53),Z1409,Z1409⟩,Z2011,Z2736⟩,⟨⟨Z873,Z3964,Z873,Z873⟩,Z1539,Z2257,Z2854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
