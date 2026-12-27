import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2173218 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 15435874356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551833759) (lf 15101305051)) (node (node (lf 385055) (lf 3350935) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 128657222615126) (lf 129204361732267) (lf 129204361732267)) (lf 47833655337027) (lf 9445746396616225063072)) (node (node (lf 118209782145171) (lf 14362001413) (lf 118209782145171) (lf 118209782145171)) (lf 106114751783081) (lf 5167996997) (lf 62129722712141)) (node (node (lf 8117414157133615939732) (lf 12885426193) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228358203) (lf 51132995510293) (lf 508966138500743216))) (node (node (node (lf 172037) (lf 3293453) (lf 172037) (lf 172037)) (node (lf 56628540203047) (lf 12214796342) (lf 56628540203047) (lf 56628540203047)) (lf 106115691421881) (lf 12913288357932668928030)) (node (node (lf 270353) (lf 3244369) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 139653010145376) (lf 4094042157) (lf 4094042157)) (lf 127007486189767) (lf 131407143297191)) (node (node (lf 101715631349911) (lf 17046683653) (lf 101715631349911) (lf 101715631349911)) (lf 30789882642452) (lf 15906480325) (lf 1957999)) (node (node (lf 12819095707) (lf 15704342545) (lf 12819095707) (lf 12819095707)) (lf 35738222026797) (lf 118761685827734) (lf 132506789224625))) (node (node (node (lf 1122313) (lf 3162395) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 117660629778496) (lf 1384489) (lf 1384489)) (lf 9445602264933595545776) (lf 140202699579599)) (node (node (lf 29138736029715) (lf 3309935) (lf 29138736029715) (lf 29138736029715)) (lf 1433647) (lf 3837319124235667931144) (lf 66527500754985)) (node (node (lf 1270031589472165906) (lf 12886007872) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 101167352037526) (lf 13893198023) (lf 110621361574202983892762670)) (node (node (lf 87046201075363972919820304) (lf 14630977560) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1564735) (lf 53332287332377) (lf 1941725))) (node (node (node (lf 630813) (lf 3309863) (lf 630813) (lf 630813)) (node (lf 128105521160357) (lf 131954818023496) (lf 128105521160357) (lf 128105521160357)) (lf 55530236715075) (lf 436900846807679008)) (node (node (lf 47830836387863) (lf 10200743941) (lf 47830836387863) (lf 47830836387863)) (lf 12819226791) (lf 8560262142083443753096) (lf 128108541313192)) (node (node (lf 2214830101) (lf 16107044871) (lf 2214830101) (lf 2214830101)) (lf 31339638497305) (lf 114912858317001) (lf 140203773452463)) (node (node (lf 2886000675) (lf 123156577386536) (lf 2886000675) (lf 2886000675)) (lf 96114251527134608856825886) (lf 122610379350219) (lf 140754602934462)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 94569074278532) (lf 17046683700) (lf 94569074278532) (lf 94569074278532)) (lf 9371806279240076607646) (lf 15101305037)) (node (node (lf 1302673) (lf 3342661) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 15034171488) (lf 102816082649251) (lf 102816082649251)) (lf 56630687899719) (lf 57181383196708)) (node (node (lf 7896026205551422750854) (lf 15033171973) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 132503030833321) (lf 6241755205) (lf 62129722662989)) (node (node (lf 4228128799) (lf 688145) (lf 4228128799) (lf 4228128799)) (lf 279256166205571098) (lf 414379549934518292) (lf 132507192107185))) (node (node (node (lf 1220741) (lf 3244303) (lf 1220741) (lf 1220741)) (node (lf 100616656707747) (lf 12482936890) (lf 100616656707747) (lf 100616656707747)) (lf 141300197744825) (lf 140202833862875)) (node (node (lf 1319057) (lf 3277149) (lf 1319057) (lf 1319057)) (node (lf 7315365933) (lf 983140) (lf 7315365933) (lf 7315365933)) (lf 127008023044291) (lf 127558852591782)) (node (node (lf 119309428007061) (lf 1187975) (lf 119309428007061) (lf 119309428007061)) (lf 34638441930791) (lf 5436465223) (lf 62129856929839)) (node (node (lf 14966841503) (lf 983057) (lf 14966841503) (lf 14966841503)) (lf 35738221977645) (lf 53332287348821) (lf 9445818464107209818288))) (node (node (node (lf 79791760605864921497911300) (lf 3178785) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 126456722931776) (lf 26940786647049) (lf 26940786647049)) (lf 9445602263833815416992) (lf 9371954918371161194654)) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (lf 7449485359) (lf 119311039013063) (lf 66527500738633)) (node (node (lf 120407194837147) (lf 1106004) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558581) (lf 16040714439) (lf 132507192090799)) (node (node (lf 123708011454623) (lf 128653061865496) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956091) (lf 66526963769417) (lf 2089087))) (node (node (node (lf 1417361) (lf 3244331) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123428) (lf 1785940) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412161093) (lf 141302345490641)) (node (node (lf 47832446984211) (lf 425989) (lf 47832446984211) (lf 47832446984211)) (lf 1450033) (lf 120410416455883) (lf 7449960491)) (node (node (lf 6241361941) (lf 17046683655) (lf 6241361941) (lf 6241361941)) (lf 66524816023593) (lf 132506252353743) (lf 9372026984762365821102)) (node (node (lf 11476983971) (lf 131952670539816) (lf 11476983971) (lf 11476983971)) (lf 140200686117051) (lf 122060556427466) (lf 17249067249)))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 1335431) (lf 1335431)) (node (lf 30239321546787) (lf 12214501430) (lf 30239321546787) (lf 30239321546787)) (lf 35738356162593) (lf 53332690001999)) (node (node (lf 1433735) (lf 3260743) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 16107913328) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687948871) (lf 60480119693382)) (node (node (lf 18143619768329) (lf 15435874309) (lf 18143619768329) (lf 18143619768329)) (lf 8855234388183685070992) (lf 14027432139) (lf 16175177963)) (node (node (lf 6375596055) (lf 1785873) (lf 6375596055) (lf 6375596055)) (lf 105015911211163) (lf 51682952798230) (lf 141303419363537))) (node (node (node (lf 73735) (lf 3178773) (lf 73735) (lf 73735)) (node (lf 127005875314855) (lf 12483067962) (lf 127005875314855) (lf 127005875314855)) (lf 106115557171377) (lf 123710025162911)) (node (node (lf 1543675923) (lf 3318163) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 15436021862) (lf 15906218155) (lf 15906218155)) (lf 8486466157489772093574) (lf 62129454243941)) (node (node (lf 7969822190145161576596) (lf 11275395112) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34088619008022) (lf 6375989323) (lf 69826572574799)) (node (node (lf 53328528793625) (lf 92369177608216) (lf 53328528793625) (lf 53328528793625)) (lf 106115557187757) (lf 53332287348809) (lf 1040443))) (node (node (node (lf 7379454313395251101828) (lf 3178789) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3837174995301750308872) (lf 139650862661696) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 5033746499) (lf 1843297)) (node (node (lf 83417800140907063963435012) (lf 3309947) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449600047) (lf 128107668906181) (lf 66528037642281)) (node (node (lf 102815008776339) (lf 15033171975) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558569) (lf 53331750412361) (lf 140203907735759)) (node (node (lf 123708011454617) (lf 11274715176) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956079) (lf 123709622509769) (lf 69826438225983))) (node (node (node (lf 1679493) (lf 3244337) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034107016) (lf 15704342612) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 97926090784102505085681668) (lf 123709890896033)) (node (node (lf 87421443301523) (lf 12482723845) (lf 87421443301523) (lf 87421443301523)) (lf 62125695672361) (lf 129207314784459) (lf 131407411765419)) (node (node (lf 12684861595) (lf 11274616849) (lf 12684861595) (lf 12684861595)) (lf 106115288719513) (lf 132506252353737) (lf 62129856946257)) (node (node (lf 55528088969251) (lf 12482723892) (lf 55528088969251) (lf 55528088969251)) (lf 140200686117039) (lf 120960977551514) (lf 141304358904001)))) (node (node (node (node (lf 1597603) (lf 3178765) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 12214632502) (lf 56628540153895) (lf 56628540153895)) (lf 292768064666533920) (lf 69825498701855)) (node (node (lf 1695919) (lf 3293515) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 126458870415456) (lf 1417261) (lf 1417261)) (lf 113812943986883) (lf 60480052314150)) (node (node (lf 3246879172297385738248) (lf 16107044869) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 31339638464533) (lf 14027432133) (lf 15906726061)) (node (node (lf 10805829783) (lf 819217) (lf 10805829783) (lf 10805829783)) (lf 103366643761306) (lf 119311441649815) (lf 132507057856689))) (node (node (node (lf 1122439) (lf 3162391) (lf 1122439) (lf 1122439)) (node (lf 127005875364007) (lf 12483231802) (lf 127005875364007) (lf 127005875364007)) (lf 141300197728417) (lf 140202699612375)) (node (node (lf 10403094675) (lf 3309933) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 139653681234026) (lf 12684992677) (lf 12684992677)) (lf 48933166964805) (lf 66528037642343)) (node (node (lf 1269787) (lf 12214919222) (lf 1269787) (lf 1269787)) (lf 101717107859607) (lf 14027448523) (lf 61030076833839)) (node (node (lf 53330676293661) (lf 105563317338136) (lf 53330676293661) (lf 53330676293661)) (lf 12685107357) (lf 48934106505241) (lf 2105565))) (node (node (node (lf 237573) (lf 3326245) (lf 237573) (lf 237573)) (node (lf 128104984289447) (lf 123158724870216) (lf 128104984289447) (lf 128104984289447)) (lf 13624729795) (lf 53332555735073)) (node (node (lf 1237015) (lf 1106053) (lf 1237015) (lf 1237015)) (lf 16040468655) (lf 7969930299079227113608) (lf 128108608430249)) (node (node (lf 837756402579759250) (lf 15435874311) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136281) (lf 62128917192781) (lf 131407411994799)) (node (node (lf 8265006124671624741008) (lf 109962437656616) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823216705591) (lf 123159866687688) (lf 141304358756543))) (node (node (node (lf 918828892453732484) (lf 3277117) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994520702001000833058) (lf 14631485526) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 109964384813188) (lf 8302034753247350751392)) (node (node (lf 118208171548823) (lf 13422362629) (lf 118208171548823) (lf 118208171548823)) (lf 91882494582086001678942224) (lf 129207314768067) (lf 129758144315562)) (node (node (lf 14832378013) (lf 12214255633) (lf 14832378013) (lf 14832378013)) (lf 105565532897432) (lf 8855446076609906933904) (lf 508967238281003088)) (node (node (lf 29140078370853) (lf 14362001460) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866551) (lf 53332555767837) (lf 17248821441))))) (node (node (node (node (node (lf 548883) (lf 3195139) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 15704342580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7084410014100092207262) (lf 123709890977949)) (node (node (lf 647199) (lf 3178821) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 131955757547606) (lf 102815948431523) (lf 102815948431523)) (lf 56629748359235) (lf 59930162274341)) (node (node (lf 118209782210711) (lf 14362386518) (lf 118209782210711) (lf 118209782210711)) (lf 132503030849705) (lf 5436448837) (lf 62129722712109)) (node (node (lf 1302559) (lf 12886089792) (lf 1302559) (lf 1302559)) (lf 4094124075) (lf 50583441154116) (lf 132507192107241))) (node (node (node (lf 303109) (lf 3326221) (lf 303109) (lf 303109)) (node (lf 88858040197222780681601030) (lf 139650191573046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691421873) (lf 12913288357382309134366)) (node (node (lf 401425) (lf 3342673) (lf 401425) (lf 401425)) (node (lf 7315267629) (lf 15435874404) (lf 7315267629) (lf 7315267629)) (lf 127008023060679) (lf 130857454854342)) (node (node (lf 119307817394327) (lf 17046741118) (lf 119307817394327) (lf 119307817394327)) (lf 32988905898004) (lf 15906611405) (lf 62129856929895)) (node (node (lf 14966579355) (lf 15704662122) (lf 14966579355) (lf 14966579355)) (lf 35738222026781) (lf 999917878962077846) (lf 9445818464107210014928))) (node (node (node (lf 40134926082057) (lf 3195163) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 14631305280) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933595545760) (lf 140202699579551)) (node (node (lf 46730922074131) (lf 3342703) (lf 46730922074131) (lf 46730922074131)) (lf 3288719403) (lf 3837319128084159971336) (lf 66528037642341)) (node (node (lf 1270046982769180699) (lf 13422362631) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 855785096552431766) (lf 14966972619) (lf 132507192090855)) (node (node (lf 106113677910173) (lf 123155503644696) (lf 106113677910173) (lf 106113677910173)) (lf 35738356244535) (lf 66526426865737) (lf 1941693))) (node (node (node (lf 630829) (lf 3326247) (lf 630829) (lf 630829)) (node (lf 128105521225897) (lf 13422755912) (lf 128105521225897) (lf 128105521225897)) (lf 46734412128323) (lf 436899747296051232)) (node (node (lf 47832447000599) (lf 10201636888) (lf 47832447000599) (lf 47832447000599)) (lf 16040452263) (lf 1663051) (lf 131957033337000)) (node (node (lf 4093911069) (lf 16107233392) (lf 4093911069) (lf 4093911069)) (lf 66524279119913) (lf 123709085573325) (lf 9372026984762366017742)) (node (node (lf 23092294615075) (lf 11275108392) (lf 23092294615075) (lf 23092294615075)) (lf 106115691405495) (lf 122610379350171) (lf 1153061708313116862)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 94569275629700) (lf 102266795671606) (lf 94569275629700) (lf 94569275629700)) (lf 1581121) (lf 15101304989)) (node (node (lf 1433745) (lf 3162439) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 1785956) (lf 129204361715875) (lf 129204361715875)) (lf 47834057990211) (lf 486445941139210276)) (node (node (lf 1253401) (lf 15033475168) (lf 1253401) (lf 1253401)) (lf 132504104607917) (lf 7315497029) (lf 62129722662957)) (node (node (lf 6375612447) (lf 1187924) (lf 6375612447) (lf 6375612447)) (lf 105016045559979) (lf 1761367) (lf 141303419363561))) (node (node (node (lf 1351813) (lf 3260687) (lf 1351813) (lf 1351813)) (node (lf 127004935774371) (lf 117660227125306) (lf 127004935774371) (lf 127004935774371)) (lf 106115691323553) (lf 123710025195679)) (node (node (lf 1450129) (lf 3342685) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 17046683748) (lf 11879686315) (lf 11879686315)) (lf 127008023109831) (lf 1071984270166769830)) (node (node (lf 119309428072601) (lf 10200743943) (lf 119309428072601) (lf 119309428072601)) (lf 34638441930775) (lf 6376005711) (lf 69826572574823)) (node (node (lf 8191210140627843104918) (lf 1187960) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738221977629) (lf 48934106603593) (lf 9445818464106941382832))) (node (node (node (lf 110512261243017) (lf 3211553) (lf 110512261243017) (lf 110512261243017)) (node (lf 3837174995301750325284) (lf 128655746220096) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 1597507) (lf 9371954918371161129118)) (node (node (lf 46731190542357) (lf 3195259) (lf 46731190542357) (lf 46731190542357)) (lf 3154468903) (lf 128107132035271) (lf 66527500738601)) (node (node (lf 102814874558611) (lf 14362001415) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813353) (lf 16040845519) (lf 140203907735783)) (node (node (lf 106113677893785) (lf 131951596797976) (lf 106113677893785) (lf 106113677893785)) (lf 35738356211759) (lf 53332287234073) (lf 8523735135))) (node (node (node (lf 1679505) (lf 3309867) (lf 1679505) (lf 1679505)) (node (lf 8560081976655523119240) (lf 15033172052) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505183301) (lf 123710025113761)) (node (node (lf 47832447049751) (lf 1089588) (lf 47832447049751) (lf 47832447049751)) (lf 35737416622121) (lf 129206509478091) (lf 495455339819909162)) (node (node (lf 6241624093) (lf 17046757502) (lf 6241624093) (lf 6241624093)) (lf 66524816023577) (lf 123709085556937) (lf 9372026984762097385646)) (node (node (lf 93469629776035) (lf 11275272232) (lf 93469629776035) (lf 93469629776035)) (lf 106115691372719) (lf 999920078253801626) (lf 17249067233)))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 117659958689846) (lf 56627600613411) (lf 56627600613411)) (lf 35738221944865) (lf 69825498701911)) (node (node (lf 1695879) (lf 3342663) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 1785976) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 98530627489893313900199942) (lf 60480119693350)) (node (node (lf 48930482233367) (lf 15436128358) (lf 48930482233367) (lf 48930482233367)) (lf 8855301943827497320592) (lf 13758980293) (lf 132507057873101)) (node (node (lf 6375858207) (lf 1786001) (lf 6375858207) (lf 6375858207)) (lf 104466222637226) (lf 48384350666774) (lf 141303419363505))) (node (node (node (lf 188423) (lf 3195157) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 126456320278586) (lf 100617059360931) (lf 100617059360931)) (lf 141300197728441) (lf 140202833862863)) (node (node (lf 1812111379) (lf 3342687) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 139653412798566) (lf 11879686309) (lf 11879686309)) (lf 8486466157489704943750) (lf 66527500755045)) (node (node (lf 7969822186296669536392) (lf 425991) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 30790016876566) (lf 6375989319) (lf 69826572574767)) (node (node (lf 53330676293663) (lf 10200973336) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187741) (lf 66526963769431) (lf 876603))) (node (node (node (lf 237585) (lf 3195173) (lf 237585) (lf 237585)) (node (lf 101716168335525) (lf 13422461000) (lf 101716168335525) (lf 101716168335525)) (lf 40686628405315) (lf 53332690051153)) (node (node (lf 83418980732527781374738436) (lf 3342715) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702699) (lf 128106595131529) (lf 62129453998121)) (node (node (lf 120407194820755) (lf 15033491552) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558553) (lf 62128917192783) (lf 140203907735727)) (node (node (lf 7084274890716363292816) (lf 100066832859176) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823350956063) (lf 123709622509721) (lf 69826371108926))) (node (node (node (lf 1417373) (lf 3260721) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 16107044948) (lf 1400875) (lf 1400875)) (lf 97926681079912863791333380) (lf 141302345441489)) (node (node (lf 100615582834835) (lf 12483338298) (lf 100615582834835) (lf 100615582834835)) (lf 62126769446957) (lf 120410416439491) (lf 130857723322570)) (node (node (lf 14832345243) (lf 11275477032) (lf 14832345243) (lf 14832345243)) (lf 101717107875993) (lf 8265082710607389065360) (lf 62129856946225)) (node (node (lf 29140078338083) (lf 12885426228) (lf 29140078338083) (lf 29140078338083)) (lf 140200686117023) (lf 122060489179290) (lf 141304358772929)))) (node (node (node (node (lf 873787397950718084) (lf 3195149) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239724199971) (lf 126456051843126) (lf 30239724199971) (lf 30239724199971)) (lf 292768064666468384) (lf 69825364418639)) (node (node (lf 927837191354318982) (lf 3342667) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703019) (lf 128657893703776) (lf 3288703019) (lf 3288703019)) (lf 118210990497987) (lf 131407277777095)) (node (node (lf 3246879176145877778440) (lf 16107217008) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 33538661720085) (lf 14832771277) (lf 16175177933)) (node (node (lf 12819112095) (lf 1187940) (lf 12819112095) (lf 12819112095)) (lf 104466155389082) (lf 122609976533143) (lf 132507057660081))) (node (node (node (lf 1237127) (lf 3211543) (lf 1237127) (lf 1237127)) (node (lf 6715398561535624495238) (lf 139650460008506) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197695665) (lf 122610245099679)) (node (node (lf 10403111059) (lf 3342701) (lf 10403111059) (lf 10403111059)) (node (lf 15906218149) (lf 16107110512) (lf 15906218149) (lf 15906218149)) (lf 44535120437257) (lf 62129454243913)) (node (node (lf 17044376608787) (lf 12482723847) (lf 17044376608787) (lf 17044376608787)) (lf 105015642742935) (lf 14027448519) (lf 69826438291535)) (node (node (lf 53330676293657) (lf 109961363914776) (lf 53330676293657) (lf 53330676293657)) (lf 12953559213) (lf 66526426882073) (lf 2105533))) (node (node (node (lf 368645) (lf 3162407) (lf 368645) (lf 368645)) (node (lf 128105521160359) (lf 13422592072) (lf 128105521160359) (lf 128105521160359)) (lf 111063963566275) (lf 436900847076180048)) (node (node (lf 30238247673875) (lf 1187845) (lf 30238247673875) (lf 30238247673875)) (lf 11745452199) (lf 8560226109437932765320) (lf 132506789159081)) (node (node (lf 981871590655615122) (lf 15436144742) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542185) (lf 62128917192777) (lf 140203773485263)) (node (node (lf 1335331) (lf 11274977320) (lf 1335331) (lf 1335331)) (lf 69823216672815) (lf 123159866687640) (lf 140203773386943))) (node (node (node (lf 253969) (lf 3309885) (lf 253969) (lf 253969)) (node (lf 10994736874783114616866) (lf 123159664394326) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 112163408068740) (lf 9445746397716005191840)) (node (node (lf 118209782161559) (lf 13422862408) (lf 118209782161559) (lf 118209782161559)) (lf 97318524526761) (lf 981897982156300482) (lf 130857655943338)) (node (node (lf 12684861589) (lf 12215001142) (lf 12684861589) (lf 12684861589)) (lf 101717040758936) (lf 8855446076609772716176) (lf 508967238281003056)) (node (node (lf 55528357437477) (lf 1785908) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866543) (lf 1567305453124812828) (lf 141303419248833))))) (node (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 16107044916) (lf 95119098552483) (lf 95119098552483)) (lf 9371810785588751483038) (lf 14832853197)) (node (node (lf 647215) (lf 3227973) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 14362280022) (lf 129204227498147) (lf 129204227498147)) (lf 47834058006599) (lf 59380608049220)) (node (node (lf 6715326495144419672198) (lf 1785861) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 132504104607919) (lf 6241787981) (lf 59930565189709)) (node (node (lf 2214846491) (lf 13422362641) (lf 2214846491) (lf 2214846491)) (lf 4094124059) (lf 50583441154068) (lf 141303419363565))) (node (node (node (lf 565253) (lf 3162383) (lf 565253) (lf 565253)) (node (lf 88859811084653856798556166) (lf 105565599039546) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691421857) (lf 123710025195735)) (node (node (lf 663569) (lf 3178845) (lf 663569) (lf 663569)) (node (lf 4094009381) (lf 15704342628) (lf 4094009381) (lf 4094009381)) (lf 118211393151171) (lf 130857454854310)) (node (node (lf 101715094462601) (lf 1187847) (lf 101715094462601) (lf 101715094462601)) (lf 270246767524872212) (lf 8707854109071898132676) (lf 69826572574827)) (node (node (lf 12819095703) (lf 16107044881) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 122060220711062) (lf 9445818464107210014896))) (node (node (node (lf 79790579942186610048679940) (lf 3244315) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 123158187999296) (lf 26940786663433) (lf 26940786663433)) (lf 9445602264933595480224) (lf 9371954918371161194702)) (node (node (lf 46731190509587) (lf 3252619) (lf 46731190509587) (lf 46731190509587)) (lf 3288719399) (lf 3837319128084159954952) (lf 62129454227529)) (node (node (lf 87421711769747) (lf 13422878792) (lf 87421711769747) (lf 87421711769747)) (lf 104465886920854) (lf 16040714443) (lf 140203907735787)) (node (node (lf 106113677910169) (lf 10201366552) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244527) (lf 48933972287513) (lf 1810621))) (node (node (node (lf 9887797121271134814212) (lf 3162411) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289417) (lf 139651399532616) (lf 128104984289417) (lf 128104984289417)) (lf 55530505150531) (lf 123710025212121)) (node (node (lf 30238650327059) (lf 11274616837) (lf 30238650327059) (lf 30238650327059)) (lf 16040583343) (lf 1486230763086635074) (lf 1925227)) (node (node (lf 6241394717) (lf 983047) (lf 6241394717) (lf 6241394717)) (lf 66524279119897) (lf 123709085573321) (lf 9372026984762366017710)) (node (node (lf 11208532131) (lf 126455112319016) (lf 11208532131) (lf 11208532131)) (lf 106115691405487) (lf 121510733373595) (lf 1153061708313116862)))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 105565330604086) (lf 1368103) (lf 1368103)) (lf 35738356260913) (lf 1008927827197264028)) (node (node (lf 1695889) (lf 3211591) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 15436824678) (lf 129205167055019) (lf 129205167055019)) (lf 56630151012419) (lf 1892455)) (node (node (lf 18143619768341) (lf 819205) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607913) (lf 7315628109) (lf 13429734148749316948012)) (node (node (lf 6375596059) (lf 14362001425) (lf 6375596059) (lf 6375596059)) (lf 105016045559963) (lf 52232641372183) (lf 132507192074449))) (node (node (node (lf 1613957) (lf 3293455) (lf 1613957) (lf 1613957)) (node (lf 100617059377319) (lf 14631256122) (lf 100617059377319) (lf 100617059377319)) (lf 141300197744817) (lf 123710025162959)) (node (node (lf 1712273) (lf 3162463) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 128658296356966) (lf 11611234469) (lf 11611234469)) (lf 7896134315035445444742) (lf 130857387475110)) (node (node (lf 6789122479188201341064) (lf 10201653272) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638307581975) (lf 7449747535) (lf 62129856897103)) (node (node (lf 1318945) (lf 17046683665) (lf 1318945) (lf 1318945)) (lf 11658630518499585654812) (lf 66526426882133) (lf 9445818463007429755056))) (node (node (node (lf 6198790635083801870468) (lf 3244321) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3837174991453258285064) (lf 131954281152576) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 4765294659) (lf 9371954918370892693662)) (node (node (lf 46732801155093) (lf 3219847) (lf 46732801155093) (lf 46732801155093)) (lf 4228243495) (lf 128107668906183) (lf 57731139051561)) (node (node (lf 120407060603027) (lf 14362402902) (lf 120407060603027) (lf 120407060603027)) (lf 31339772813337) (lf 8781650092566125297862) (lf 132507192058063)) (node (node (lf 123705863938201) (lf 10201530392) (lf 123705863938201) (lf 123705863938201)) (lf 35738356211743) (lf 66526963769369) (lf 8523735103))) (node (node (node (lf 1286277) (lf 3178801) (lf 1286277) (lf 1286277)) (node (lf 8560118005452542083208) (lf 819284) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042054213) (lf 141302345490593)) (node (node (lf 84022336846697872777953286) (lf 12214255621) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 62126769446959) (lf 120410282221763) (lf 131407546245323)) (node (node (lf 10805813403) (lf 10200743953) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 132505178579145) (lf 9372022478413690945710)) (node (node (lf 1351717) (lf 139649252048936) (lf 1351717) (lf 1351717)) (lf 106115691372703) (lf 122060556427418) (lf 17249067201)))) (node (node (node (node (lf 1335443) (lf 3227913) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 14631223350) (lf 30239724216359) (lf 30239724216359)) (lf 2398355985748246003744) (lf 53332690001951)) (node (node (lf 1433759) (lf 3162443) (lf 1433759) (lf 1433759)) (node (lf 1053944579064430763) (lf 17047437438) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 98531217785703672605851654) (lf 57181517430822)) (node (node (lf 18143619751945) (lf 15704342533) (lf 18143619751945) (lf 18143619751945)) (lf 8855301943827497287824) (lf 14832738507) (lf 132507057873069)) (node (node (lf 3468267126628559306774) (lf 15033171985) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 104466222637210) (lf 423386749323493398) (lf 141303419347177))) (node (node (node (lf 319495) (lf 3227925) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 128655343566906) (lf 127005338427555) (lf 127005338427555)) (lf 106115557105825) (lf 140202833862815)) (node (node (lf 14295127719955) (lf 3178861) (lf 14295127719955) (lf 14295127719955)) (node (lf 12685025453) (lf 131957099724906) (lf 12685025453) (lf 12685025453)) (lf 1646665) (lf 57731273498697)) (node (node (lf 7969822190145161576584) (lf 1105972) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091751) (lf 7449731143) (lf 69826438324327)) (node (node (lf 35736342732825) (lf 100065759117336) (lf 35736342732825) (lf 35736342732825)) (lf 12953559227) (lf 53332287348761) (lf 207816154234938))) (node (node (node (lf 368657) (lf 3227941) (lf 368657) (lf 368657)) (node (lf 128104447402149) (lf 117661166649416) (lf 128104447402149) (lf 128104447402149)) (lf 13356277955) (lf 53332690051105)) (node (node (lf 86321931657363) (lf 1105925) (lf 86321931657363) (lf 86321931657363)) (lf 11879702695) (lf 128107668971721) (lf 132506789404873)) (node (node (lf 120409073901723) (lf 819207) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023607) (lf 53331750395977) (lf 140203773485287)) (node (node (lf 8264866511433774596240) (lf 102265856147496) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 34638576148527) (lf 119311441666201) (lf 141304358887647))) (node (node (node (lf 1679517) (lf 3309873) (lf 1679517) (lf 1679517)) (node (lf 25841543503907) (lf 983124) (lf 25841543503907) (lf 25841543503907)) (lf 112713432342723) (lf 141302345375905)) (node (node (lf 118207768879251) (lf 12885426181) (lf 118207768879251) (lf 118207768879251)) (lf 62126769446953) (lf 129206509461699) (lf 130857723322538)) (node (node (lf 10805813397) (lf 426001) (lf 10805813397) (lf 10805813397)) (lf 106115288604825) (lf 8855378520966094717072) (lf 62129856716849)) (node (node (lf 55528357404707) (lf 13422362676) (lf 55528357404707) (lf 55528357404707)) (lf 105015911309487) (lf 1810525) (lf 17248952545)))) (node (node (node (node (lf 1089541) (lf 3244301) (lf 1089541) (lf 1089541)) (node (lf 56628003266595) (lf 128655075131446) (lf 56628003266595) (lf 56628003266595)) (lf 292768064398032928) (lf 69825364418591)) (node (node (lf 1187857) (lf 3178833) (lf 1187857) (lf 1187857)) (node (lf 3020251173) (lf 131956428636256) (lf 3020251173) (lf 3020251173)) (lf 127007083520195) (lf 131407277777063)) (node (node (lf 3246879176145877762056) (lf 983045) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 32989107363876) (lf 15906513101) (lf 16175177901)) (node (node (lf 14966595743) (lf 15435874321) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 122060287959238) (lf 141303419314385))) (node (node (node (lf 1368199) (lf 3227927) (lf 1368199) (lf 1368199)) (node (lf 8486285992611741450374) (lf 109964048269376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197630113) (lf 140202699612367)) (node (node (lf 84672462880915) (lf 3211631) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906349229) (lf 139654083887216) (lf 15906349229) (lf 15906349229)) (lf 3837319128084159971396) (lf 62129454243881)) (node (node (lf 32437539397651) (lf 12483354682) (lf 32437539397651) (lf 32437539397651)) (lf 104465954168998) (lf 14966989007) (lf 69826438291503)) (node (node (lf 87045020344130017658339344) (lf 10201235480) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12953559197) (lf 53332287332425) (lf 17248919773))) (node (node (node (lf 630789) (lf 3211559) (lf 630789) (lf 630789)) (node (lf 128104447402121) (lf 126457259802696) (lf 128104447402121) (lf 128104447402121)) (lf 1613893) (lf 436900847076180000)) (node (node (lf 47830433718291) (lf 1089553) (lf 47830433718291) (lf 47830433718291)) (lf 12819226795) (lf 8560262138234951729288) (lf 131957033582792)) (node (node (lf 1286173) (lf 15704342535) (lf 1286173) (lf 1286173)) (lf 35737953542169) (lf 101553310987325458780586000) (lf 140203773485231)) (node (node (lf 2617548835) (lf 117659019165736) (lf 2617548835) (lf 2617548835)) (lf 69823216672799) (lf 119311374549144) (lf 140754603065566))) (node (node (node (lf 385041) (lf 3211583) (lf 385041) (lf 385041)) (node (lf 10994736881380318609451) (lf 14362116182) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 112163609419908) (lf 9445746397716005126304)) (node (node (lf 100615985488019) (lf 688133) (lf 100615985488019) (lf 100615985488019)) (lf 106114751783085) (lf 1053955576194228418) (lf 1941613)) (node (node (lf 14832345237) (lf 12482723857) (lf 14832345237) (lf 14832345237)) (lf 105565532782744) (lf 51133264076869) (lf 508967238280806448)) (node (node (lf 55528894308389) (lf 15033172020) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866527) (lf 1567303803253391388) (lf 1157564758318907584))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227907) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 92370051022980) (lf 983092) (lf 92370051022980) (lf 92370051022980)) (lf 9371810785588483047582) (lf 14832853149)) (node (node (lf 9961593105864873607174) (lf 3293509) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167038635) (lf 139652339056726) (lf 129205167038635) (lf 129205167038635)) (lf 56630151028807) (lf 59380608049188)) (node (node (lf 7895918115861830975622) (lf 1785989) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751766697) (lf 7315529805) (lf 59930565189677)) (node (node (lf 2214846487) (lf 13422960712) (lf 2214846487) (lf 2214846487)) (lf 4228341803) (lf 48384216432660) (lf 132507192107217))) (node (node (node (lf 1122437) (lf 3211535) (lf 1122437) (lf 1122437)) (node (lf 96218610196643) (lf 109963645616186) (lf 96218610196643) (lf 96218610196643)) (lf 106115691389105) (lf 123710025195727)) (node (node (lf 1187977) (lf 3195229) (lf 1187977) (lf 1187977)) (node (lf 7315234853) (lf 16107044964) (lf 7315234853) (lf 7315234853)) (lf 127007486173379) (lf 1071984270166769830)) (node (node (lf 119309428007063) (lf 1105937) (lf 119309428007063) (lf 119309428007063)) (lf 1499191) (lf 1695823) (lf 62129856929871)) (node (node (lf 14966579351) (lf 16107315312) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 1777753) (lf 8892402629997261095088))) (node (node (node (lf 79791760533807327459983364) (lf 3277083) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128487) (lf 12885721152) (lf 57727649128487) (lf 57727649128487)) (lf 9445602264933327044768) (lf 8265145767599913156766)) (node (node (lf 46732801122323) (lf 3162491) (lf 46732801122323) (lf 46732801122323)) (lf 4228259887) (lf 128106595147973) (lf 62129454227497)) (node (node (lf 102815008792731) (lf 688135) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 14966972615) (lf 132507192090831)) (node (node (lf 123705863954585) (lf 126454038577176) (lf 123705863954585) (lf 123705863954585)) (lf 35738356244511) (lf 66526426865689) (lf 140753327849660))) (node (node (node (lf 1286289) (lf 3195179) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 14362001492) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042021443) (lf 141302345490649)) (node (node (lf 47830836371475) (lf 11275378728) (lf 47830836371475) (lf 47830836371475)) (lf 8781505959783715651750) (lf 1486246156383649867) (lf 7449976939)) (node (node (lf 4093878293) (lf 1106040) (lf 4093878293) (lf 4093878293)) (lf 35737953443865) (lf 132505178595529) (lf 8855513644349823500462)) (node (node (lf 11476967587) (lf 128654135607336) (lf 11476967587) (lf 11476967587)) (lf 106115691405471) (lf 122610245001371) (lf 140203706269886)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 25841275035683) (lf 109963377180726) (lf 25841275035683) (lf 25841275035683)) (lf 35738356260897) (lf 1826911)) (node (node (lf 1302663) (lf 3227975) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 15705260138) (lf 129205167022243) (lf 129205167022243)) (lf 56630687883331) (lf 61029808136231)) (node (node (lf 31337759301653) (lf 1089636) (lf 31337759301653) (lf 31337759301653)) (lf 7084346957107568115856) (lf 3984911095072614334532) (lf 13429720636300764741676)) (node (node (lf 4228112407) (lf 14362484822) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 51682952798278) (lf 132507192074417))) (node (node (node (lf 1105927) (lf 3326223) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 123157785346106) (lf 127005338443943) (lf 127005338443943)) (lf 141300197744801) (lf 140202833862871)) (node (node (lf 1204243) (lf 3277151) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 131956831289446) (lf 12684992683) (lf 12684992683)) (lf 8486430125394151096454) (lf 1908841)) (node (node (lf 7969714099905612644488) (lf 11274616839) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34088619008038) (lf 5302214727) (lf 62129856897071)) (node (node (lf 53328528793629) (lf 17046839422) (lf 53328528793629) (lf 53328528793629)) (lf 11658617006051033448476) (lf 48934106603545) (lf 1040491))) (node (node (node (lf 7379382255801213173892) (lf 3277089) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3837174995301750325256) (lf 12885884992) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 5033730115) (lf 9371950412022486253726)) (node (node (lf 46732801187861) (lf 3277179) (lf 46732801187861) (lf 46732801187861)) (lf 7449468967) (lf 128107132035269) (lf 66528037642313)) (node (node (lf 120409073885339) (lf 1785991) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136309) (lf 1712209) (lf 132507192058031)) (node (node (lf 123708011454621) (lf 139648178307096) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956087) (lf 66526426767385) (lf 8523604031))) (node (node (node (lf 1417349) (lf 3211569) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123400) (lf 15435874388) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042086981) (lf 123709890961569)) (node (node (lf 84023517438318590189256710) (lf 12214902838) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737416605737) (lf 129206375243971) (lf 130307900137643)) (node (node (lf 10537361557) (lf 10201735192) (lf 10537361557) (lf 10537361557)) (lf 106115288719529) (lf 132506252353741) (lf 1974385)) (node (node (lf 29139809902627) (lf 12214255668) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117047) (lf 999920078253801626) (lf 141304358904033)))) (node (node (node (node (lf 1597587) (lf 3260681) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 123157516910646) (lf 56628003282983) (lf 56628003282983)) (lf 292768064666533936) (lf 69825498701903)) (node (node (lf 1695903) (lf 3195211) (lf 1695903) (lf 1695903)) (node (lf 1053944578930204834) (lf 15033204832) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 98531217821735768159698950) (lf 495453140528185382)) (node (node (lf 3246879176145877778452) (lf 15704563818) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 8855301943827363070096) (lf 15906480331) (lf 15906726093)) (node (node (lf 10805829787) (lf 15033573472) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 122610110881991) (lf 132507057856721))) (node (node (node (lf 581639) (lf 3277077) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 131953878499386) (lf 127005875298467) (lf 127005875298467)) (lf 141300197728433) (lf 122610245099727)) (node (node (lf 10134659219) (lf 3195245) (lf 10134659219) (lf 10134659219)) (node (lf 15906250925) (lf 15704457322) (lf 15906250925) (lf 15906250925)) (lf 44535120453701) (lf 57731273498665)) (node (node (lf 7969822190145161560200) (lf 12214255623) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015777091735) (lf 7449862223) (lf 61030076833871)) (node (node (lf 53328528777241) (lf 102264782405656) (lf 53328528777241) (lf 53328528777241)) (lf 12685107373) (lf 66526426882121) (lf 2105581))) (node (node (node (lf 630801) (lf 3309861) (lf 630801) (lf 630801)) (node (lf 101716705222823) (lf 14631370824) (lf 101716705222823) (lf 101716705222823)) (lf 13624713411) (lf 53332689952801)) (node (node (lf 85771907383428) (lf 1089543) (lf 85771907383428) (lf 85771907383428)) (lf 12819243183) (lf 8560262142083443769540) (lf 132506789404841)) (node (node (lf 120409073868947) (lf 1106020) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136297) (lf 62127843418185) (lf 131407411994831)) (node (node (lf 8265006124671624773776) (lf 105564391079976) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 34638576148511) (lf 123709622395033) (lf 141304358887615))) (node (node (node (lf 1679533) (lf 3326257) (lf 1679533) (lf 1679533)) (node (lf 58827831861283) (lf 17046683732) (lf 58827831861283) (lf 58827831861283)) (lf 918844288368394372) (lf 9445746397716005191888)) (node (node (lf 100615985504407) (lf 12885991488) (lf 100615985504407) (lf 100615985504407)) (lf 91880723694654925561987088) (lf 129207314800843) (lf 1071986469458493610)) (node (node (lf 12684894365) (lf 1187892) (lf 12684894365) (lf 12684894365)) (lf 105565532897448) (lf 8855446076609906966672) (lf 62129722499121)) (node (node (lf 55528894275619) (lf 688180) (lf 55528894275619) (lf 55528894275619)) (lf 105015911309471) (lf 53332555767885) (lf 17248952513)))) (node (node (node (node (lf 73733) (lf 3260685) (lf 73733) (lf 73733)) (node (lf 56628540137507) (lf 131953610063926) (lf 56628540137507) (lf 56628540137507)) (lf 292766964886405152) (lf 12913153249393488019486)) (node (node (lf 139273) (lf 3211601) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 15033368672) (lf 3288703013) (lf 3288703013)) (lf 118211393167559) (lf 128108608413863)) (node (node (lf 119307280507029) (lf 1089656) (lf 119307280507029) (lf 119307280507029)) (lf 32989107363860) (lf 14832738501) (lf 1080994218401956012)) (node (node (lf 10671579287) (lf 15436226662) (lf 10671579287) (lf 10671579287)) (lf 35738222026805) (lf 122060287959190) (lf 141303419314353))) (node (node (node (lf 1630343) (lf 3277079) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 12885590080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7121298999747529801888) (lf 140202699612319)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 17046683768) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 3246987285079943315464) (lf 66527500755017)) (node (node (lf 32437673615379) (lf 12885426183) (lf 32437673615379) (lf 32437673615379)) (lf 104465954168982) (lf 16040730831) (lf 110620845065368920025317422)) (node (node (lf 87046200935750735069642768) (lf 117657945423896) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 864795044787617948) (lf 66526963769429) (lf 17248788669))) (node (node (node (lf 368669) (lf 3227943) (lf 368669) (lf 368669)) (node (lf 128104984289445) (lf 128656283091016) (lf 128104984289445) (lf 128104984289445)) (lf 46734143692867) (lf 436900847076114464)) (node (node (lf 30238650343447) (lf 1187973) (lf 30238650343447) (lf 30238650343447)) (lf 16040452267) (lf 8560262142083443769480) (lf 131957033582760)) (node (node (lf 6241361947) (lf 15704580202) (lf 6241361947) (lf 6241361947)) (lf 66524816023605) (lf 101553901283135817486237712) (lf 140203773452495)) (node (node (lf 2885984291) (lf 14631108648) (lf 2885984291) (lf 2885984291)) (lf 96111964126363120197550110) (lf 123159866572952) (lf 140754603065534))) (node (node (node (lf 647185) (lf 3277119) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 126458199326806) (lf 102816082665643) (lf 102816082665643)) (lf 1630279) (lf 9445746397715736690848)) (node (node (lf 118208171532435) (lf 1089620) (lf 118208171532435) (lf 118208171532435)) (lf 132503030849709) (lf 1679437) (lf 62129722712165)) (node (node (lf 14832607389) (lf 12483436602) (lf 14832607389) (lf 14832607389)) (lf 1531963) (lf 48933972254741) (lf 508967238012370992)) (node (node (lf 55528894341157) (lf 819252) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833775) (lf 123709890977997) (lf 3162371))))))
set_option maxRecDepth 524288 in
private def p2173218 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ab25efc20d065d2d66012801f0d7e2d625eec20d06812f6e2b887430f452f66011802106492f5e04383df10ff20ac45f887e97ab083434b4bd38d722f462448690979f24745b9836511d122b646488ac905f0c0421f480f810e203c417480b9056202c457861e979b1f4c5e5c41d17931dd43304bc78ab619825e2c55b1787183c3304bc182ae0e6a5dfc2df07252ef630b87d29777128c2d04bb98e361eb25ccc71b17312ede1f7833e976b1cac3484bb389121a525d8cb8911f92ebe39586b10d252eb61f1833e975708c43524ba987f20e525d3c641174b1d7c3ee4ba389461a8a5d0c2e101352e7e23f8690973b17442cf4b9b8c4a167a5ccc71d00f12e5e16f839a972b18bc3f04b938946168a5c8c1a9080e0b741cc4841919221025c7c1a9080d210e4668842971b13e42f84b8b861a111a5c4c0250042161a5c3c6b90d252e1631b84f70be52e0e1da839497031d2c3ef4b7f84620d025bec60f0b3d2dee31d85a496f30eec03c4b7796da24325bac55b09892dce5b188e896e3167c312890496df11fc2d24b6d804a008c3444b6b8c7216925b4c4870d212d9e1e0834496cb231442f4b63804600841904b618922163c29b869096bf128c3544b5d90522d6e462888e96b312242604b578e961eaa5aac6d50d552d4e1a5832096a311b43444afb8a922bea5a6c7610a92026a589c28f0df52c363a186fa95f70b9404d4af9829e055c0aa8af900360a0c144807909d2026a57cc14f02aa13b4279807904fe026a572c99712a6242c5898a9b0f5e2a245508ae5161a2be43ee87ed0fd2291454f8a9d169a055c2f48ae10fce2a5c1e083f916461bfc3618a1709e6006c34381ed15f52d3657c8ae50bda2a2257ccb1315362a245a685e702ae1ebc5508953132e2c941fd86390c1e2c3448587df152e2a7c3f487bb153a0e4c37f86c30512006c342845d15f12d365898a9b0f5e2a844a9899715122c941fd8b0d0fbe1eec1ca4b1784321a4a586cb1315361ebc5508b4d0fb6254c4cb8a89164a0b7c1c983b5148a0edc1dc8753153a1d8454c863f0e42242c3e1839b152e2a7c0ab8b0d162e08225a6cae516262a6c3d78aa11512265c4a98b4d169e2c8a5a6cae515122d345a7c5450bd12c5e1ce838f162e27f25a6cb1315361ebc55087e10f762a244cb895307260e5416f815501352d1e13f839696470ff41fd809a95cb2c4c54d8a890c0a265c485860700f20edc4a98b2307260e5413f815515c92d1623f845d08b52c8e5918b1315362a2430289971216181c03c83b70f5e2a844a983e907fa0fe41fd8a450136285c5928b3d0732055c1e087af1542254c4858b4500362d1c54c875f16552d2e3a88b498fd21f725a3ca890c0a265c485860700f227f454f835f15f60cbc102821913c12d163d78aa10f721f743af85490ea22a7422d8a97158611745a1c6ff0d092d0607580e9167f087c1108adf95be001a59ec3910be52c8e5898a9b151218144cb890b0c0e01e41db87af1542254c2f28399072a09fc1fe8ae595ca026a58ac0bf0b092c4e58a8b1316460a1c4cb890b0a2a01e43038a88962b2c4c591828d051e265c4a9890b162a2a2427c84f70036026c0ab8b3b872a2ce60d485ec966f055c2f64b3587ce0e5258acb1516452cce23386849663038c1984b2f88da16ac2c14b2d84320cba591cb13051a0a1c4cb895312162c8c5448155029e026c57980790de618142a585e896571ee43ee4b298b4e16745604b2396260a1c5918a88964f1f6c1ca4b23932e242c2f88b230c0e01e2592c63f0c7a026a580c00703fe2c02591c6050be12c863028078963f0fec1cd4b1b87722bca589cb13132e242c58d8399162b0ee458a4b1b8df22bcc1dc83989627265c4858b1302e22c5457986f896331bd437d82bd0a2e01e2589cb131216254c4cb839303422c6437a86fb0a2e2c6c00d8a89029e13dc03c809b05762c7617081ea963713e45444b198342265c4a9890b05ca026c2a286f91512053c5794b1786be1ae4349831d041a07b40f54b15932e242c54483b709e201e2589c15715112c464138b0f80ca2016402881a961b0e74361899712a6242c586801b160a2a6c3d786ff15420ed41db8a4500f227f430284ed06be17a431e809b063a1a140fe845d13c214942a787790f021c8439182e9153208bc1734b0d932e254c0f58b0d15361bd437c854505c6026a586c20d073a1b0c1da8a4513fa0d7c18e81fd13c208ac54c8b0b8e461a4a584c801018e2c1e3ff8006960b13e437c4b03800e2c0603287ff15ff232440c4afd8d861a1a57dc355065e08340f54af595ea209257cca7b14d616b42c78af788fe116a57ac8c911392bce38c871700f12bc627b8aef8c7a17a2576c4a30b392bae2368a5895d31264573c4f308b52b963d78aa1151218f457085450be617a41c88ae38f721f82570c7dd0fce1ee41c885ec95bf021c40188cd104d2b76413808695b7115c3794ad9845a026c05380a912de2b5e1b9813495ab03ec2d04ad3894608c43544ad194021ae45024acf86be2832566c36913a52b2e53786b914e52b265648a7b0b922952564c5b30b6e2962563cac5141a0d7c4f74ac5869e0d544f94ac395862aa455886b115752b0e5618aa30d722a9a561c6b30d862aba560cac11586299c2d98a6a958716fc2d68a7a958329d454285a9153d) (q (ReplayFast.packedGroup 6 0xf041ec8445076a25fa637c7350d2531b6390869298d708dc0f54c698486105a633c46109021302632c3c30661318e10c869498c31c1462fc46f0d090926124811c982b02b405586fd0dfe305262ec3470665316e37f86c30d0906d60da80c9022d31660c88ade98af001c42e8803919a200a62ac0ad014e1b6425184da98a706e4588cb11010d2bfe0328aff10b53146152829f083d313607183329897156c3bc4c4383660f3420e4c19815602a41af834f1832260a61ec0c9063d30be066858698530e7c20c4c1f924a236c04e80db01be2cfa607c5a7134626ac4bb899b181e260c60f8c29133e30f44d78c43185e25ca623c20d0d253116300899298871acc05680ab0112019c0fe86870dfa1bfc4d387e90f521f1c3908693041a08644bd8c3b12fe0fe41ca87e1068a02ec2f1815a98770d7c1cf831c985f30f44d785a71356303c4c1899b183e30a44cf89a3131602b40558c3b0e421c8c4d387e90f521eac37e86db185d30ee6228c3d135e169c4d58c0f1306266c60f8c29133e1acc4d1898b0156029c03580690d261a44106847f188e07b41358267189a310c3ec8c3b130e1b6c4d3871f0dfe1de43e386850a5219942338c4a988702ac10680a71346266c4c585a7181e260c60f8c29133e26ac359897706be11fc62381ed04ce09ac6218c3d135e249446d809d011a022c2d2898f16c2122424789870db61d9c3ee87eb0bb60dcc4bd8b4106613136093833706f1311e05680a70d0e1a245a886ff08ba261c4d386db09b5311661e89af0b4e26ac60789831336307c614899f0d66268c05680ab014e31143498691041a31343f48c4704d61eb40f68c4f8dfa1a1a626c5a7181e260c60f8c29133e26ac4cd86b3134630f44d78c450d260834348898b0156029c046808b134e1d9c37f87790fbe1f9c34286870a521fac23381ed04ce312e30785a7124a236c04e89930c72263c2ed859106e631265a0897a988730f44d785a71356303c4c1899b183e30a44cf86b3134602ac053808d011601a41e08c450d261a4410687b3188625fc4bd8393065a0a4c0f3826b04ce0de462387670dba1f9c2ea860f0b22263a623c6db0fd2261c61d87e0988b1c8439187df0fd2269a621c3c1187a26bc2d389771356303c4c1835f183e30a44c580ab014e02340458345067a0364093896f019a045c0dd840f132e0c943f581ed0fc21f7c13586650ece30fe3c187c6987b1ebc4d14c299356266c4d18c3d0d5e1b0c4d38c2916af02b405587e916ad30f64cd898b12ee26ac1af89a30156029c61e81ed03fa25cc61f826b0dae1b644d3898718831bfc6104c3f811601a4106822b04620a4c4bd832f07820f0c1c9897e987b02b405580a716a21a1c34489870dfa1bfc22e89a718621eb426d87e90fea11fc25189af132e263c309858e983f268c61489ab12ee266c607898306be0e740348067077e169c3dd87c318661f1449288db013a24a446f8c1f133e30f41e0838b071a0fe44bd8331065e0c7c18e80d9041a02fc0f68993017a07ac2f6801b0c72112c4c78b61168130f660f899f135625dc4cd898b181e260c1af839d0f761f0c61980ad0156023404587e10fbe1c843b386930d221eb41068c3b130e1b6c4b981fd04320c944bd80cd067a0d14093896e987712244c786391325307e4d589771336303c4c1835f073a01a403383bf0f761f0c61987c513460234035831d03fa264c4b98c1f071a17b42f887db0c5218e427e85d908b230e636c86a2983f169c05680a70fc21f7c30786290c721d2c4c785d9134e163c36c86ff08fe307c3424c3784620d12607c9a3181e0ed43d9897e986b20640324c33815a02ac35786c31829303e60789a298631abc36a86d7130e25cc615c1fd16a1303e61587af0f66303c4d74c2f9842261a616c0ad01561bf437f89a70f5a1d2c3578691133d30ae05580a9088a1fb4614c7af135d309e05580a9068e0d3c612c43f07c625ea611c26f046225ea610c6c91815307e22e84da960f20045834c1d8c4a264a60dc4890b1d3066608897a982f03342c24c158f5a269a609c6c3134d30461f78446981f0fa44bf4c0d819a0c7a605c46d0d09225646488949813115c289847a980f08c41374b79877a2de2602c36f0679300e0e7860b0cf530063ee87e107e62bea5f2c4ab17c92ffe2918bfd8c1601e2369c51f08f51b3636686d313b21b1c52d46d38da61b144f14bfb8e9e1eaa366caa714c21b344f44bf98be617a42d280bb0c0e05625fbc59f099216925fac199034a1112590c60716412fb62a285390f551f961f887530fc92fa63a885670f552f9e1f787e097630dd40e881349213247448488e516e60d8c4744b718bae19fa5acc4a10d452b6636a86a4921303645b98347123a23a41a788ed15b223e448489010b6e2d62484c9090b4e2ec2484c0d916e22474474890915b223e42e48bed01b2168423f8b63069e2fa45f34bf3861a110256ccad912022fbe5f5891c95b323a45e788e10096247406c88db11aa17545f681350b42167c24f819d01362fbc47a8ad917e30d3c5b14bef91b603645e788e10baa012c5f68135026605d42cf819d08162dc40eb4bed868e2dca5f5cbe311f92fa635f8be897cf2f9c4764be9804a007c2604b5996b22f9e5bf891095b323b41f58ad906852f963a686a297c716b45c44be188fe) (ReplayFast.packedGroup 6 0x2fc4c98601132e329c24784910b162b0433289250152029c04e88db0bea03642c680b1025a19741a38373036625ec59f8693065e1c841e087b90fc509d605f89ab1336123c248810b0d661a3449280a9014e027446d86130b22196c32e80d9016206cc0dc812d04ea269c36f872b06e631243494275896a249404e88db0ede1b6c2af8973113a227c46488cd0ffe209440d8833000e021c03280d1042607dc13a81e2983b264c653858b0c0217d433289ab132e2b0468c85d90bb61a344c580ad0152029c69089af0c26160c2c8845d01b2136c2c280bf025a0dc41ba897b183a1b7a690c9ab0d1a02b405580a9014e1fb467485851a42160c05f845d09b61b7c1ba8447025a30441e080d9066225ea690c7ed1a3b32446074ce98fda33a268cc99b1316346468e89ae9a3f03642c94d1d8d661a342c58925015a029c04e808900ce24a446d808d0b061174236846719ae261c26c8b610d2a164c259820d01b22d0400b845912f617cc0ac8d1b87f20d1268cc6130b06117466b858e9a270bd43c04cd7815a029c23f848919ad34063588684994f329c4d54cb785ea1072657c3c119a931c639a8b16983b26bc4c98601132e262c2df899f124a027446d85f50fee31c460e8caf1a321abc3e986190c2e1a4434985850b0611340588b3e994f263c6538d13135e25ec3328cb70b3a169406c8d011a3325dc68bc34f066132de68989af196e269c23f8d171a31329e4c78cb7134e199465385a50b3e346c3dc80ad01561f0460787430f51346e23f8d13135e32dc4d38d19933e1ee46578c1d0d5e1a4268bc0ad01561ee43e087a90d361eb268ac743181d329e2fa8993131e262c30089970b7e03ec6534d13996e269c33287e9192232a467e87dd133e1c84348847f181e1672683c017017631ea682c96f01f625ea680c3c112f602ac05483d9079e25fc4c183b5087e049c6804cb79a0a25ec33280ab015232dc2d280d90f721f144bb834f06620f043f08445135e0f3c4c14cdb87b2336c1e189af0fda260a65bc9930c02265c4c58cb70b4e11fc68984a3130e1b3c6834d1388fe267c35c86650f722ed44d78c850fb9344606685889a1b1dd420e4d05932618044cb898b196e169c3328d0d0baa03ec4c385a50d9e156c23f8d049a1f11b425e4d0d92de262c2fa8ca312ed342e00b84a9020a1692684c7550fb9332e1ba843e996f332c4d78665132618044cb898b0b7e32dc2ce847f176a267c25189871a0f156c682c4bd1a0711b44cd4d01811224a40828cff81760e52665c665132618044cb898b0b3e036467f80fb12f6332c4c1835506620f045714ccb8fda1f846748cca99ff03642df896f1a0225ec1ac8cff13061fb466587e099ff06ec67f4d0181b216fc66e898303760dac67fcca5022d32de3678cb7130d33f63f4874b0fb932be05680ab0e421cd43d487111345307605680ab0116023460e8caf0f5931c605580a918e133ee3588bb4996716c46594cf9825e25ba65bc0ad014e1abc35c8cb709bd33de23f858e99eb156c25e4cf38b86160a678c7f50cfd33be22e858299db1bfc3434ceb86622d041974ce9868e30644bb4ce79052021a672c4890b25338e1b2897699c302fc66fc0d9025932a605680ab0d5e32a2611c36d184625ca66ec7ed17cd336e05580a907820f0c223898299b3005c0ab8c7a99af13644c34cd581b20cc2669c6f109f9334606c8594999f183c6494ccd815602a421f87d90891332e1e0833099931dac3794c11815602a43f68c10998f1c8c3484cc587820cba661c55b0b92196a660c47f190932fe39087de993b173464e4cbd83fa1a1a404c45d09b1199603580670cca202431786390c1932ee0fe8688983b02b405587ab0f7a1e9a404c9af183a01ac033860d0bc2178c30787af13461f043e286f30e421f4c3d883c1101132e637e8684996f128c4cf4b5d96ba021a65ac0cd064132ce2ad865a983b30743324cb183fa0c72657c7110ed932b607d83710269328e2e38c16992f03ec09a4665811a0224332864d0c02193a404c39512fd20060b0865c8ccb022404686650c8e178c2f0898b131e265c651860f0bea02ac053808b00d2303c3dc87c10f8a32442ec85db0de61be40858755164e25fc148801903b6079c0f48c970dbe099c1b9897b12ee16a449288db015a029c04e85910b1e160c2c280b101d611fc226845d019e001c26d87ff100e20044048849108a21a40a08cad081606f432e4cad935625ec4bb834f13060ddc1e1839f0db61b6419784170712269c4cf82210f660bcc13d4c97815a029c046892900d6237c259847b09b519964c5898f0bea02a40538665192e26ac2d68585017e04bc652896e995702a4053834706d604d44b74ca98f561d2c4cf86b31335328e4c5898f135616b464b85f51946329e4b78585194b03344bb4ca38b5a02a40538b15025d32860fe8320993f16bc60b4c9d8376197264dc0d90b21325e06c898b131e183c64b4c99992a263a64bc9ab192b16b42c84c9381c61642648c0ad01561d1438887a8991f0bd43bd4c8d8bea322e236858299130e7418e4c878c5219f2642c7210d21320e4c38c818d922d4263fc1b10cc1308e05580a7068e0d646114c7d846e1ab263dc4fd0be531e605580a70d5e1b2c138897298ef1cd43484b7588da2dd263ac2430ef531ce2ad878098e3))) (q (q (ReplayFast.packedGroup 6 0x152c321862f10660c042208447076607526b4c8711ad2299c3f68a771afa35c26bfc55f15eb2bd40434d7d976a11fc6be888593160ed43fc88849afb0c046b7c5a515ef25244c58af7013618ec5344d63851e0e4a6a1c54b013522161ca8d5f087d21c65368d6914ce17540258135038a35bc2ea804b026a12643468949087a10e443886db04de09c40f2823f05b60e4a438c5d5009604d421e84991422102c4c488fd14e6350c53b872b096a09046b187090e1634ec5da820d044211fc13381ed0d121174226847109b222142a788c50efe21c417b4d439a86167a6bdc0b9072935e61868a729aef33fc0828d73833e0e526b4c499129235a46b98d75876a110c67f8199020935ce6b48a6701f235be02585d51292262c47f83b50882110c18083070396026c03c849f0ac2136423a86d30a421f1a6b4cd691add35c63fb8a729adf0ed424c8949131623fc67f8105033e069c0cc843f060e29a459085ec9adb183c2ce4d6994da299c4a488ff0baa012c07a8d6914e60c3436d827104de07b40f2801b093613746b5c45d0d1135a65368d6914ee1cac0258a670baa03e44a4898b11fe0ed43db83931ac61bfc5388bb5051e0a34143847f013616742a58d4b0de535a653387ed1acf350c3f04d638d0e1dec34981ed1ac5359631c87e69ac70ba46b0c20d04cd357e0cb816d03a9357602581d10bae04d26adca7514ce169c56085bb137a012c5d84d5582da0e52636c77b03da0ba41334499893229d257bc63714d112661b7833d045208b45d68949131623fc57b85a718da299c56085b70b76294c4de80f3009634640e8801b026e026c24c856509be096421f8d4d8766035a636c5a71292262c47f80fb020604044de809b003617342528a6b0c5a167257bcaf714ce0dbc19e823114de08346aa8a530d7e31b41b7833d041a08c45378bad020625244c5822d0136353453b8693129223fc1b7833d04522eb4080801b131608b4081809b046229bc395873514e629c427a8d598e221bca6aac36f067a08c45378d4f06de0cf41188a6f12922bdc533898b045a2eb4081809b041a353453b86930e4235526abc4f508b535564a4898b06de0cf41168bad0206026c1188a6f0e5629cc18686db0ace1fdc3d54d4d8c82355a5f4c7df0fc2152c0d3809a95ef353453b836f067a08c4537820d175a036457b8a530d7e1224697860f0fce1c8434b4af79a9a29dc1b7833d046208b45d6894913162bdc3578acb0fe20c342238be90332026a57bcd4d14ee0dbc19e823114de08a4116820d175a25244c588ff1aaa067c0d380fd17520e6c3f3801b07660ec4390807905261a5c277847515ed35564a4898b013635546abcc6d0fcd355631e8a689a9b0dbc19e823114de355435f8d4d14a535561b7833d046229bc1068d4d1766294a6a6c36f175a0cf46a68721046229bc3958a73061a036436d8d531aa229aa6a9c7fb0ae21eaa6a8c6130b2135361b7833d046229bc6a68d4f8d6629b26a6cc470679352e27584f500f2006c1d9814b072935261cd839302e22c626a3c2d505b610fc1d98b189a8b1bd45384d438c7229a26a0c7ed147d34fe2498d3d90da222e464888a9a771cac3494d3984620cf269bc231180934d63638c8e9a6708dc1a24d3180ea01cc38f4d2f89121652696c0e30b2934ae1fb8afa97fb18245fe4d298c221984693c5290b1d349603a8077077d348e0d484049a3f16a42c14d1d8d661a5268cc3ed01ee0cfa65bc51d0ae512e61e1832e896f12e425b865a974300f45d04ca78ea60fec3ef4c4986061d4c3d54b23929e026a419c09b164620ca447c4011067190c3f0481b92ce026a40cc8c910491a6e22b84fc84eb1d2c4d3410f933609d433289930c02265c4cf8ca71316162c56080ad014e17d42c1881908ba11b44b785db130e1364270847f0d361b6436a85850b26163c4b989a7021a038c087861312f626bc66e87e713060f0465b4819933e329c4c9898b0b1618045608997015a02a405385f50b061174237846d08ce261c2c280bf1036184c4d7881909b204bc23f8d1e903702fc4c3810b133e249405680a9014e027446d858f0b22196c32e847f01b202c4294818702c2136c09684950db20d1c446888f12e62334462881b1066213403280d1037a30760fc882787520c7240cc665181e1d545954275994e264c4c5858b0c022b044cb89ab13361994492809d11b617d43598d190bb6042c13a858308ce16143488b610d2a164c2c782cf168202c430a87ff810e03b441588bf107d09d6653847f1326162c30085f50cca26ac4cb8ac11a3217642ed899b131602b40538c1d1306160c22e846f09b6161413a89af0ffe1fa468e47ff8bea329c4c98601132e162c560898b0cca26ac68c85db0bb211fc60e898313361acc2c1846f014e02b422e84db0b0a09d44d7848f09221a3449280ab013a236c4d386df0ffe164430a88270d2608346928d2304ce07b4343870b00ca20644648825010e0bb43bf86571891348e492809d11b60dcc4bd8977018e2cfa624c20d0d66249405580a7013a236c13381ed0d0e1c2c3bb8065103223244128087059a10741af8976904f1acc492809d11b61c843978087104e233440d8c490cc61dc43ba86871a460194692c0cf12ed348e152841b1a430f043f34c49813a236c32b81b900ca1c2c17987808fff) (ReplayFast.packedGroup 6 0x29dc3928a710e5629bc3908a750192294c69d8a670b6e22144a4898b11fe29ac2ad8613076a19840d6843f05d20c1c3c086fd07261bcc14786a31a96333a69dc7ed14ee221453a80c914a60ed43fc8a6b0b92156c69d8af795ee1de269dc949131623fc390872b0e4a29bc53886a315f21a9425584a9035a35ec6a3887190e2026a405c80b010d221653a80c914a61fb453b83b50ff229ac2e4855b110a1de43bf82e9087e06b4330861314ce2bde57b8a6c910b29d40648a530b92156c1da8949131623fc390872b0e4a29bc538888514ce184c33081ad087e0ba418382590f021bf41c986f3051e352c3568ccf88b212b2442c72b14de1c94538872114ea032452985c90ab625244c588ff15f206b4442843e90e321c41ca4af99292262c47f86610cc6183c2fa8a690bd217b457c8d48904301944588820910b0c0412c86ad095612a404d8d49072a0a3c438c151003520965e88a6e838311fc2ce40c990e229d41ba89bd13ee126450888850482102c25a8347199e29dc69d80e30b760cc44a388fd13120f6c1ee80c90b761642064c6130c36021c4158825117e232442788110092046408d80c9038134ee4388375110a0ed45338d3b14de1b642518d5b1b3617446bb4d5b84ae1aa269dca671ab621c41ba88851a7629cc18683b51b02366e4c58d5c9b2f073c2224d3b94ce356c1208499142212d44388a7506ea27dc44283b51a7636062e88d809a77102c4de8ccf14ee29ac5368a671312251c57b8d3a9b031a4423f8d7794d235be312859c9ab71264508887114ea0dd44de8885199e29dc3908d5b14de359e2518c389ab71c8439a872b14e229cc18686db0e221e92667cd5b0b76333a401c803000d35766c08444910f22c44434ccf999e1f826adcd6714cd22164428a6c9a8311fc2d1488590e212645088375137a356c442480585ee0194402886e910b35c45338d4110e20d1c24c8a1113ee10cc25a840b048226244a387ed14ee35743fc8a6b15ee35bc69d8a6f0946221469fc20d0d5134ee69d82211a7d35be5338d5d096a09044c48947058234fc53784a3045e1aa269fcd3f17692bde5348949131623fc37f8a7107260a341438af7164217a457c85ec9abb1c843958ba314dd353616382c5065d3506438834714ea12645088375137a35042dd80e306621fb453b87cf0b21350636d8a730db229bc4388499142227dc2198375096a102c12089491312251c53387f914d6350453b8d3b176a1cac110847f1a7e353457b8d770b49353637f8a711a870a341c94d3f8d0e1a143bd877903fe113417b85531a7d35062058d40971b0e741c94b25873a02fc18f487f9292262c3908b250fc521c65368b8d09322844438898b11fe21fc4de80e31aba0ba41868301060e29cc53a83591a8629bc36c8da114ee35bc6a68d838ef61bf41da8bfd0f8d35363908d8b0d49350e24c8a111292262c6a68d8314ee1f7c3f086351a85357624c8a1110e221fc4de80e3171a1104223839d035a27dc1a68a750b760c741998d9703da35825f4c041023521fe5368b8d09322844438887f05d20c341808a7317d235746a68a6f0db2368453b8d9b076a110a6d0c7df0e421d543bd8d9f8dfe29c26a6c98911fa251c6a68a771a762ed4248848f168235ba6a6c94913162c943f04be9971a012c4388949131623fc06c8be914ee35bc2eb81d1026e3534221487f80962e3424c8a1110e2102c1bf8989128e11041ce89f714ea0d3c18e81ed04e2099c36c86db041a29bc53983331a760cbc075887e9b3b02e40b780d69b3311fc3534d9383ce08226c7c04b025935f60d6843e9af707a41c94b8d893228444388b8d137a356e0718d8e971b21c46be8d931b32162c6ad830d14e610dc21e8307060225244c588ff009635740968a6b0fda29dc3d78a711b3a083469d8a6f045635ec24e86a30eae026c5348b2102aa2e326bdcd7b003536763f68a770c2636745378cf70d5135d60718d749b3b126450887ed14ee184c6ba872b1a760cb43e94b25964a29a26c9c3b51b3235f424c8a1110e2162c21f81ad14ea356c6cb826f0fda29dc6b8820d1a7629bc1178d9b137a038c6c94d9b9292262c0e2809b09421ebc53887570d45366624c8a1110e21b6c53986d914de262447e89470fda29dc5da8d3b0922123c5a08d749b2f010402589bd01c60d6408d4d95809613826a6c0b71a99364e1ac83329b231d543f34d8f9aea36226c6c7210fcd35f66be8d898fda29da6bec0d910e235d63fc8d6f8b1629ac5608d50910b0ccc06c8d6e90e3299c4388a6f0946262c4428d750b4216942ea85d11afa0c0457b4d7d8882111c1d9819d03a935d65338885131625244388a6f0db2126425188ff1afa0c046c48d749afb128c36c8441088e35f41d983b1033204140ea80150ba208242ce82690c5a08bc04d488594ce21c453784a3110a0c046b78885086e0c04533887114de1b642518499129236246bb4d8b841a0cca6c4c9491316175402580f909be026c29e859c910b299c4388a6f1292262c4428d7d8db2128c2ea804b04de137c11785a10b3a03e429e809a9ad3087c349487f8d260f86396872f010e21fc1f0487194ce25244c588711ad235f453b8d831b0f29cc1868d85876a11026c1c98b11fe1cac1da844108860ba4183877b0dfa1f1c5fe8d819abe0e526bec7df0fc2)) (q (ReplayFast.packedGroup 6 0x255c00d48cb9262006a464c93d003523164a7801a917f24a400d48b1924e006a048c0910035023e047801a807f00fc00d403d807a006a01cc039003500be017801a9103235400d40938126006a01dc03b003501964408064800f22040034877910221da42cc88110b1218e4408862810f22c404348999162226240fc8bf103d203645f880c912322fc4484873917e21ca40bc8bf102d201e462880690ab231442a483d918a20f241ac8c5106920564628814918f233446348b7919a22da453c8cd114d225e466889690cf23344334853919a214a416c8c910592196464886490b7232442d4839919220e23dac8cf0f69231e46587b4905b231c3da482b91a61ed2411c8d10f69021e4168086903f20ac04340659046019240ec81d00c9203640f8064800f20340034807900e001a616c72118590f8639583e09a5f16dc6974b4180662d0259fc035167d342e0098d0a980300fc60041b586ba06d25e9c72317a534ae01f8d2a9a330dc468c4d9b8d6e32f2654c7e919511f963f887e498071fe46014c19868e30625a6c03f169903be01980ee85f3028c17c41bd814206f20dfc0a1037d034e01080d285ef028c17b420180460802101c023040503b601980ec844b00d41124223806a088a249c0370925125e01b8496892b00dc24a4473804a11ca238c02508e11576052855c808f007c0234045803e01122afc0a50abd012600f804881a300840684d93855a364a6c3c0ab1b0d32de0568cb699231fa464846d3805a1b4a2bcc0ad0af112ce01f84b2895b00fc25644b1807e12c2257c03f095d11e6016847880a300e4028457b815a15ea2b9c0ad0ae515de05685768aeb02b42ba40d78052035a188c0ab06210c3e055830e862b02ac18a431781560c5a0e9c0a903a5076605481d8809b00e4026404f8072013a0eac0a903a92bee01f8afa820b00ec08241078076041a11dc03d0475042601d8108862702ac189420b8056082a0ebc0a903ad08fe01e823e847b00f411e447b805a11ea23bc02d08ed11f6016847c841300ac10442078056081a6afc0a91abd362e0148d9c8d37144c34d4c09805a30226c4c5bb1925361e15583129b0b06ec1ae84189b07012c09a4d3b89561ab25dac67d0cee07442ee40c9976a03241f48a771292262c1f283e70136262c47f87af14e229a43ab84f70de61bec57983910c0e17c25dacbb514de03241f18a1107d229dc1e08a6d14ea27dc359834f066203646c186910fa611fc2c6860f1a75360e53780c907d229dc4a4898b07ca0f9c04d87210e6a29c43888a6909ee1bca6c0c1cb089135e62a5853d0f5535de3d2853f0f592ed65da8a6b14de03241f48a7714e61cac4a4898b07ca0f9c04d83c10fa61ebc3078a7114d213dc30085e8976b29bc5398a7501920fa453b83e314220f045da8a6c9aeb13dc2f44d7189ee1d5c3794d5d8096137a5dac72b0d6627dc1a78bb50fa60cc423f860f0c26036469dc5a514cd20ce1a68b30819320cc69d80c914ea352c3a58743197e29da6adc4a30b49353e2e8859c9a9729cc3618a6c9a8f012c09b4d3b94de03246a78a74906703244198a5314ea1b245364833876a03243578949131623fc53a88331a9e29ba667c6ef0be12be60aa839490671a94117883290e305b422148338d4a1a8c6bd84a1093a21c224cc197072904560d183948193126408a898b11fe20cc1ba80c914e60c341da84451aba073c57c8cbf8f5e29c2442c56f0cf9095e389871500f103260648a5310660dd424c8115131623fc12b83b5110a29ac3d78a7115f2073c30584450f8e0ba437e877a95f32bcc3e38bfd10ff0a1c1c9425790660dd424c81150e421cac3928a6f14e221fc13182570d4921fe1da898b11fe11146cd81cf15e61bd43e3828717f920ce08a8d87106629ac08a898b11fe2be443f82e9060e360a57cc83314d6126408a898b11fe1c94538887f060e0ed45fe84430f8e073c579487f822a3612419c1151066361a40cc819010d20ce0648a53022a156c419877f05d23612419ca750192294c2e4855b0ca2126408a898b11fe1c843928a7110660ba418387810dfa1bcc1da87c7088605e428a8b210c1920ce22381ad15f120961588292893329dc08a849914d629a431487e0893303245298a7710fe0dd44de89f7093228441a38115197e25244c588ff009e19444428a73061a20cc53380e3066608346ae839d063a07b413586d7104920ce3f08ca70c8220ca442c6511316156c3bf82e9076a357243fc1150932284453a80c913ee0d3c4428a6b172a299c66782e906020c1c6bc898b11fe21fc6c14ccf9292262c47f8441088e0e740e8831d137a013c0f680e31b16099a442ca75022a032452983b511092bde2a78660910b110422182e9061a06b453985c90ab61dfc33087210c1e1f8a42fc68f065d045608a8d70905306b4331443385a20b3c1974115893228444428375137a362408a8d7514cd04566c480c914a622141ba89bd093228444fb84330ff229d42e78a6b0ab62bdc2ad83471312251c39087330e561cc43928a6f14e22be40d880871052231442f81150d4a1a8c106847f06660444261411594de0d1c120894704b61ab4536847f0986044408a8333064207dc11248858192294c3f68d3b14ce22143fc8a750b6e29dc535855b0c260ed43bf866105d235f2442c7f90fda) (ReplayFast.packedGroup 6 0x56405d8b9a9dc702a4056867e9dc300dc01985929dbf1804312867a9dbb157476dc06511453b666fe8e2f06422c265848c349daf11bc3848e229dab174c7044ed386c60d6c5274ed192c62a2a767c0cd19413b362e88aec9d9710bc1a1436786ce3b260dd841c841f083c7364ec78e161dea762c1f101853a4610986929c0f1c2438588bb902a2072107c7b113da26b44b48921154222ec55f836314ee16fc70a8e91155637240fe8cb112c60c841c18a51019a031c5a886870d121fdc28584670b022af440e880d102a201c427804703c6094410787771c0e3b0e32d818b0cc53b0609c85f29d7f156428587789d7b06e40b4865c9d7712042c74eb9816203ba75bce9b037d3ad61b08c0c9d6702946e74eb1826604d40ba81d69d5f1bcc756c7bd0bd13aae1cf8df69d53150427e4e9f9d3e17a2753c5590cb5379632e865b030e06f42ac8de49d4b16c42ad8cb302ca1982751c5570e021de2750c20d17c13a7e0d185f09d3b06f474dc81f109d3a6633085050cb93a5e11c86ac9d2b08cc19e4df1806e00c46f88942987b28343fb8a1e874f0e9c61e4e938f7217b2748c3631c5d381e6e78e069d1f26e43fb89ca9d1b14442b94e8b83761062744c46909893a1e4bb800f002600444694e8594de1cac5394e838326184456e4e818d6e1a2273fc011119539f6008892c97e32fc44764e7b8162164273cc30b0f5939de39a8ab09ceb03ec0994e73837a34a2738c20d175d39be29a858e9cbf206472f8adc917722ec736c7b1141139ae502872b140139a650187251409399e0dd89b29ccb16fc40c8add1c2e16142c1846f08ce30d406288029cc711b42604e618daa2e8a061c5bf10322b7470b85850196030c72fcc3508c6200a72ec4a30d5922ee45d8e589cb71cd454d4e598f622a8272bce171c2139560f4829096fb03645be48bb9c561ec44f688bb139e0d84066832103fa2aaa45dc7b111762afa729c0cf018e30d440e8b071ca32054727c2131c9b011c12648bb8f6227b445d8a5112c62aaa677c5f519dd22ee3d889ed06c616fc6fe8e2f021626b44b489210f662aac6e481fd19621a1c5a8868906420e741c1846f0b02119c0638c3500ca207458388bb102a078c38680470422094451182e90eee0dc433181ad089136161cf8d849c9729441e18a229c9303ec5ddc5d51775391e11b84ab1c4d391623685869c87027c05182509c830b24167824a9c7b16fc71e4e3f90322b7461a8e1708de162271ec81919ce2b7461a8e1708c6201c71dc0c70b09118e23185829bd30cc42198de901dd38e606385869c6f1cac5244e35850a1bd2719c39f1c6306cc20c4e2f874e38b6067831e9c571ec453b4e29833a1112713c013001e00f2712c7090ab21de2711c1fd0d1538862a1869a9c3f1d0c3514e1d88ba161a70dc5030cc53866174877e9c2f17e42fb8b0e9c2b0d8c6fe4e1388fe33ea701c5f71c0538462e08c169c1f1bf46394e0d8e1a019445d4e0b933a25645884e0981f6167a0e0c1c10d21381e0de86629c0b085c1098ade9c07155432d4e0185ea105a6ffc0fb067d37f61d281f9063937ee55a855b14bd37e61a8832e9bef0bd41ad84169beb0f641984df39926287a6f8c55b098537be05280a10cc12c8e4c98b229bdb119c24a4deb8f622a526f4c83d19cd379e0de8de5901a213a003c0370a5e125400388929bc717dc6f0c46f0b05377e6ef836906be27426efc9d706c627ca6eecddd06ae0d8c4f74ddd93a20d3c4e94963873e258a6edc7b11459376654a8a891baf184c53c4dd58c82190c0094dd38a7a151c26f4dd1851e35226e7c5590aa62c426e6cdcd13a60db44da4dcd86b20d5c4d84dcb8346056a6e4caab0d9627b26e3c2df05c607aa6e2c2350d59370e12b86f29b8302642a186fb12b60a426dfc6d50d4536f601f803b0b4136ee29e85789b7306ec32f4db787920f645064db5834605626d9c0950c95318e4f68ab318c6288a324c54b0ed6025432646458c92025c3224db18126023c3264daf8f161e543794dad834e041a6d5cdab1b5a17242e789c29b5b29642e689ba9b572a7c4e685cb14c536a60d381089b4f1b1c3688aa880a3029c0284da59b4a274c1a989b09b4b0d9c1a889b49b4727040718a149b430c4415b8d9d85561bd26c9c9310b6625026c3c9fd13f216cc503496b80ea05624b3c03f007a1ab24b1c35b1961257e27c845a92b71bcc15886fa92af0f0c1a88b2c92a70d4410c824f008e16d4649494f83f61a1a2d5c5ab183525363598b6c8037246c00d49419206250249ec8ff127924e647b8938926b23bc49a4931921624c2496c91f125924a64918928924f245c49348d591f62352469c8eb11a5234647188d0919f244c46748cd921e2332465c8e71195232647988c8918b241c462494987c62e0a04dc8df013522fe46f88be916323744584039804e00e2017c8d7005d220600e8880928b00ac6c948d985a6361a028c02700a10136013804c809f009c0274047813e011a022c09f0089012604f8048808f00c4023404580620112024c0310091026e46c809a8027004c04d40118022026a007c00f0135006e4b1801a9283253400d493d9292006a49cc941003524d649c801a9263254c00d492d92ce006a494c96b0035249e4af801a91ab251400d48d3926a006a468c92d0035233e4ad801a919b)))) (q (q (q (ReplayFast.packedGroup 6 0x3345e288f7069200340058009125a0914485832103fa239c2e3810b06f2009c0158331065e0364071820d128209b413386af05d2107408888c50c4a2e6c2d285d108fe398c47d48af801a002c0048c0d1279188e29f809a848b00340058009125a23bc5e2810b06f223dc1a48027005617340dd8623065e107410682e904ce232c1228fcf0239188e004800b001a24f45e288f711de0f2c46e88d7079a00340058009125a334c64e85cd0376198c295881f115e0f3c7ea862299a70024005800d11de2f1447b83c311920f3c49183cd07960f041a488dd11ae007403885f511fe3f5460685f70bf225041ce83a9118a2c3c31c839315ba17a43f3852719a52e5e6e58b9701353f5647780e30b6a2f1447b81bb06923c1a792c3a91e493f4608b81ad0cf52f165e2891e96a703340fe8b52978b2f144754f4f84761ab25e2cf4f11de2f147e84fd383f22c3a7e8c00d00160024465890f06fe07f4365834f06420c747b981670816237400e82a9075a21ec410850b0d113f3e066893c9f9b0e4c16d82929f970f7406f83309f9311ac28284bc9f8f0dd47894fc1805a009c2b885d109c12f164778f4f001a002c0048bc51f8223427e1c5f50b0912ee08e84bb0abd245e3d789169f830024005800d06fe102c49e834f019a303419082a51f7f03342e388dd003a328c2c3816b0a123ef61d68f4d901a21e2707c6c3121d2f16006800b00120dd47e0801b1e9a248c7de890b1e9e0ed4477834f11ba01bc0368029004e00740158fbf025a04cc0d681c50b4e2f14174842b06020e541c982930136056c29384f7121e1b0c7e1826d1c1e233c36e872b175e1a442ea89030c26123c7e2cb410b21383e36c875711f6383c3794fc385d200b4013800d0016002412c823f0eae1bcc37e87810a9e156c46a84a109b52f16006800b00123f0400d890b1e9e0ed4477806f00da009c038802b04ce09c4106832f07820e541c9815b05b60a4c04d823f09ee1b643ab869f11f615ec5e2854c9f833d3c1da8027001600ac1868f6917e6099c36b83e5047d2fce3fb8bf29f7f0dd47de890b1e9e0ed4477834f00de01b40168027001a002c004802b01b20cc419983c1041a0e541c98267033e0b4c186810902b60a4c04d801b0c6e13dc2f485f511fe16fc7df81ad0246198c2a7855b11aa127c26c4fbf876a1ee42214fbd9e9e0ed4014802700121fe40e88f13088604b42e983e702113ee62368f349e2700a40138f129e9f3d34272cf511245113e22784e49e9b3d3c7dc87ed001a002c0048f4c9f772d6c24a4f598fda3d627a6c7df07e20fcc7a6809a9f733d3c7da4fb781d616427dac7ed0fb93d960aa8fb50be53d3e7a78f649f6b1bc41cd4fb3809204627a7c3f30fda3d3c3f04fb182aa23127d7c7ed0fc13d967b282df0eba245c006800b00121ecc7d688c89ecb026c2a585451ec93dfe0168027001a002c00486af0d763dfa7d6c3e91f570ed41c94f658fda01b40048f649f530fa43f04f658fc23d941f481589ecb003400580091ec938ce1e38e329ecf036407d8f669f4f0d946064c018fda30025dec73117793e96398861b0fa53e8e2d6858482c710740b184169f431fac3ee4f9f85da10cc3bf4f9d8a0614142c14f9b9f3210640b281610b093e660b581670b093e5e2ea859e9f2b0834037802700560b0410a82210626239c48986d904d53e4e3bf84110cc53e4617684330ef53e3e18082e69dfb074433d867d0bae3bf27c6c76101353e2e11683eb06853e262e98b9b11893e1e0ff88269f0b0a3437a4f838012002c00688c4822706b406c8029004e169c089812f11c53e061e7832e9eff136c46a4f7d8b020c827bdc7431cc13de619086830b113da6013802b1ed13dde2b884e09eeb128c4894f738d9632f27b8c63316953dbe06c8f6d835a04b27b5c1ad08313da618682709ecf32544814f658be623127a7c00d001600247a74f6380de009c015826d04e20b541894f618c1e3d7e66e89229ebb0bd41254f5b8e561dea7acc7df0c8619041f8809a9eaf00a40138e749eab12246634f538b5e324a7a8c7b111e53d3e31f88c49e9b18f44624f4b9c7607fc0fb8f49819e3d1e237846716053d160148027038a03dc0964f438342100a7a0c63911893cfe0ce81d69e7b07fc3434f3b891e124456f4f39829e17c279bc60f0b1d3cd62d78c2e9e67115425942cb872a0abc1cd41e18596078413c4f3185ea1b443bf4f2f86623c6c1e688189e5b0fe41c94f2b95ca28ba794c9970022003c4984f278bda17cc0bf851500f12c060fb8b009e4b00dc5878f1e9e4719043af87e69e43067c0824f1f8a663c760c98adc9e370cc416683329e3312042c94f1781820c7a78ac011002600ea789c1d1026d32c61b18cb09e231d0c35245b98b9e16e454249078c02264c4834f0f814a027c2628984920f241c5fe4f0d86161ea2772c6251dc93c2e0ef829d04f53c2636189e29e0f033408b4f0581b23252781c0c7100d3c062d6858e9dff0d746064efd8a7215d223bc4c708aa11da77dc6c71de93be630089069def11642a084ac9deb07f46764ef3913a1572778c0bf0b0d3bbe37f8778849b00c401a895503fa0932776c0a501461dfa775ce4303fa2662774c1d106e2110a771c6fd0f8d199677180a9015a19943404ee783a2174c6564ee59806180476f85ed0392) (ReplayFast.packedGroup 6 0x2f14122815f048e23fc47b88ef0692242c18f80c7063a060c2c588dd003a2cbc1988417035a03bc14f81131c2e20ea744cbc5048a238c0af824701f223fc47b88ef0692003400580091c1e24b44858e2d012e01c42ea857311f6060c32187e70fd206ac3908755003606b446784af1efe156c597841f1ad23e7c7444b2f978a23dc4778349001a002c004841918520e745974e0f978a0914471815f048e03e40368027005204bc79f859e848f00340058009127a2f1447b88ef048e248c1e7815f121601b40eb858b048a238c1a48029004e00340058009125a16fc7168331065e0364097812d0baa0ddc47d8241121e11b43648b510b0e0c6c0ff80c7083206cc25f48bb8752385a123c00d001600247a08246902f0a341cd46238b361362123cbc502be01b40eb8e0f073a188c48f8bc511ee0eac1d4824511c623fc0af890b11de0d2446e8029004e00742df881706620cbc06c8247025e04b42ea837711f609042d2847f121e11b425e84c10aaa224645d8044902f162c0af890b048a238c4778bc511ee0d2446e8029004e00742df8331065e107406c81b3025e04b42ea837711f6090425f8001018e38ec2c383210bee11b440e8855040512fe46e88d7003a03bc41d883f1c2e2c3c40b88910aaa380c2348463008a200c25f821f0a66125a707c8ef178a057c03681d7121623dc1a488d7001a002c00e800919a60f041e583cd0fc21f9c49687e90e422e5c00d88cf1c1e0c746b488ff1c5a3a243bd877f054e3aca744c5bf11ba235c00e841105e6373c71e866119ab14cc3484cd38b16057c485824511de2f1447b834911ba007419888ff063a0c7c20c841702260a7c05881b31c2e20ec077411382be242c5e288f711de0d2420c81b3082e162c12288e30052009c06c8113025e04b42ea837711f623fc1208e3b01de20ec18e832f10a60a7c0ee8c8b040531661a48330972f1d7c7c64623978a23dc477806f001a002c00483c1078623241c98cd30fcd057e5e288f711de188c49183cf0692335412288e300120034005815f1f12250246fc2e5080d188e12288e300120034005815f1282174c31787eb0fba1f845cb82e518b2237c09080f90c4619fa46fc5d311be00a4013812f0b46071c57d4c5991de09144718009001a002c0af89410ba62f1447b83490052009c66a8132972f2f1447b88ef00da0034005800907820f0c3f087df119218cc31a8629172d2c7e1468b1e90930d24014802718b23dac097445f87960854197415f91fe23bc2c58651048a238c5e288f7069200340058009125a057c2eb88fb1092248c74d8e2d1faa117c1e58d4d083a06fc425884d102a3a227eac349079a3f4e075833088bf23fc006800b001224b42d6858b048a238c0af85d71092248c74d88fb11ba235c22f8add090a163c29584bd08da243a22fcbc511ee23bc1a488ff001a002c004892d0b5a162c12288e302be175c42489231d3638b447d88dd11ae00747448811102a2064242858f0b2614ac07484bd08d2117c40e8803075207cc18e4e2d875638b2744c5ad11ba007474483a9161e11a42c3831b0d12243a74dc8fb001a1abc35f86cf1226246c3a586a3095a18cc3f787dc9d1316b418f831d018e237446b801d1d36200c0f781f3008a3a2274dc8dd003a117c2408583097a13042828fd3008922be46b801d065a0774457424785d20834013802b0d5e091c13588e690930914471815f0bae23ec47f800d0016002449685ad11de19445e288f70692237446b83cf06623e6c0758fcf1092106420b81bf1a9a3a6a424c8ef0b5a2f1447b83491f9e0f3c7cd833101d6237446b801d0752212456e8b0f08d2161c18d8c81121d3f3e30d8fc9890a163a424cbc511ee0ea447783490b5a0f3c7cd833101d603a4197824511ba235c00e8d4d0866086c20e87d3037e1634424884b160e2c3c48784630d923f22744cb0f1f3a3a227bbc1ad025d30a61a483c31851334e16f809b0eb60a4a62cc8ef0b162f1447b8349001a002c00480d90212067c19881a507862cbe1ca88c882bf243c5e2824511c6162c6698377001a002c004892d165e23fc4778bc511ee0d2446e88d7003a057c18e832118760ea41d580c70d1211bc2338821103a21ac403868718b211b447d4c5991de2f1447b834900de009c006800b001200ac62c801b0dfe3ddc2a78f9f04fa078c106821f12261b64352826b05b20c4a7bbc02d004e0034005800909b2138423f86d9119e087c68e4b2f801a002c0048e0f0d92246c62c88d482bf23fc2d681f703fe0904328824511ba235c00e815f1236316447d846d165e30842c3850d019e031c40e8815100e01146334c59805a009c36d8f7682bf23bc5e288f7069216b40fb81ff11ba235c006800b003a002462c88cf16c23f3c3428f9108de119c67583cd19ce2b744038b0f018e38ec074815f01693f3e0ff88dd003a3f3a62cc5ad03ee07fc46e801d18b23f3e34187090b06161c0678f19901a22a42fd4c59978a23dc47783490b5a237446b802d004e0034005801d001230843428f9111aa119c36c84e109ba153c23f87790b26163c29b80e918b1334e0148027001204cc09b8199021122be78c8802848b2f1447b88ef069200340058009125a091448588af11fe03342e38cd307820f3c2078923022e1fac0718b951281334e48788ef11fe)) (q (ReplayFast.packedGroup 6 0x2400d8f63175e2bfa272cfe11fb6242c78988e3068e044c27281131fbe03ec7b389030c1e184c7af4fdf867e044a7eec3b511e6044c3d8892319ba0fbc19f860f1ecd3f6e1a3800d001600247ee891b1fca233c7ef8fdb12713fa607d85d30b413db60898029004e0f0419d8f6d08353f961a38113004e00ac7f288f706d2239c36b823104d93f961a38fe911ce1b5c7b44fdd868e044c006800b00123f744898fe51a72232c7f4c36311d53f963b78f771fc93f9e08983410d5a036423f84ab0b26240a7f2c347022601bc013802b11ee0da44738fe3846234e47cf82669fbb3f747f0c8f71fbf0d7c4754fdd868e003400580091fb72f144688f1386ca23aa5e2c113004e3b9c78985d717893f662eb8f129faf17a47e3c54b0de53ec63ad863d0fcd3e7e16b83129f2b1f9c3c587e09eef044c272c3ef07c613927b7c37101f62eb27b5c0fb0ba62e6a792c3f90fcd3a6e1ff840101353a26170823c9c1f06ec7834d9385c608f266fc20d068931a647b800d001600244658113041a337c1e08c6899bf044c19e834501f60df2634c3f911e60e7c6348c3a965f1fc45974bc591f600a401389030bba176424481d119be164a597c3ef0fbd2bfe1f7892291df169c006800b0012240c6c985bb1f8e238a45dc85d04451aae16686aa915f077418e484995fe088a355c2c5082d044e08988ea8d3306ec64e82478cc614ac2af42458eee107a0afcf470d11044e08988ef178a23dc1238923079e2cba089c113115e2f1447b88ef048e248c1e7815f048a238c1a4806d0052009c19880d9025a06b442481d68227169c089890302be242c12389230c262f1447b88ef079e0d2445d83770fa60cbc390858f0d5611fc34786991226098c35348bb848e248c5e288f711de0f3c1a48bde915f2f1447b88ef048e248c1e7834917be22ec0cd824511c6009c01481a5025e169c0968095178a23dc0af8113120623bc1238923079e242c309834900de22bc18782630fa60cbc2c787210d1e11fc3538912915f22ec0cd824511c6009c01481a5025e22bc09648bb978a057c0898247048a238c0368029004e00240eb8109080e04bc09682d705c222be34c86ab8226057c2ec46998b4e044c481815f1216091c4918613178a23dc47783cf0692009c006800b001200ac1bb826b0db2233c3e9832f0d1e163a22fc55b0efd091e004800d001624f4004800d0016091c5e288f702be242c49688ef0226240c2d9834908be2cbc35588dd11ae00747168699066616442c98e9b1d0622ec74480c70b0622bc2348f2506391a66089890300120034005824711922f1447b815f121624b447785b30692117c59783c10d563f5412288e311ba235c0368029004e007406c832d025e1a640d681d7032e34a432e839515ba0e747078e16965f23bc0af824511c62f1447b834900da00a4013833101b22cbc09746ab91de09144718bc511ee0d2401480270796353478d841d01b23dda22fc8ef0226240c0af890b001a002c004892d178a23dc1a4824511c623fc355824106ee3dac22f8bc511ee23bc1a481131206057c48585b3183a38b47ea8009001a002c12388c911ba235c00e8add1c7a385c58782111f3a0cbc19986990cb53dae2d98029004e18446948f6f19291aae089815f0bb223bc481890b001a002c004892d0b662f1447b8349048e23244738f6b07960cbc10682211f2a244c355860f19f93dae4738bc511ee23bc1a481131206057c485800d0016002449685b311fe38b42ec8fd5048e2324037802700563dac198832f01d208347c48f9f03ba087c18e8913073a1b6413586ab0c1e33f446c83131b1b0fec1c946ab8db2163c23f8d8d0d560ff45cb4f9f8b66237446b801d1c7a18442c78f3b1f1b122c62b82249f130ea418e8f7f853e105a7b5c11302be176425a8bc511ee23bc481890b001a002c004892d0b6623fc7ea82471192237446b801d07823a6c074832d0d32163c23f8d8d119e3cec248880f1ed61f7c3908d690d66243a7b5c00d0016002449687c9001a002c00487e900361ae43498723105536360168027001a002c03880090db2136c4628d8d0c7e18f45cb809b1e8308bc3554d8d8fce33f43af85768d330f04037800d00160024307858d118a1a6448987e7172e1d843aa815505260e6a34ccd8d0d313a6e5e288f711de0d24089890302be242c2d98e2d1faa237446b801d066616442c98e830c22210c673814316b6334c7448583089a2cfc24a4e8991ba007432a8e170752383e628831c917716cc46e801d063e22ec2c24cd3818e02d2597c1ad03ae066c424c197165d12fe1d581b90831091e006800b001224f41238bc500de01b41bf83bf11ee0e7c47783c30226240c122884911c5091e5e288f711de0d241cf831d0226240c1e1832f03ba08347ea8e2d02be242c2d488dd11ae009c006800b003a0024015892d0bb2105c174829f1a9a090c71e88e70c2209ac2c786d90922233a089cbc511ee23bc08988f307860e7c61481ad19a5044e006800b0012091c7d88bc511ee23bc1a4824511c6057c12380f911fe003400580091c1e169c4858e2d0baa23ec0c1858b0052009c74483c10352066c198832f025a0ddc12088c50bda17d471d8113075212fa744c247012a2f1447b88ef00de002c1cd839505260e7474d83cf1246190c74487e09d37) (ReplayFast.packedGroup 6 0x92a038c91f121e003400580091196234c0fe86b700da23dc2728f7311fe3a047ef850b1ca501be650890e80db102c006800b001200ac089892d11a60dc4468890f0d660dbc46581fd09ca3dcc038894100da01bc491446382060d12036c11300da18e466e406d921e07f4740850b121e07f4740811311ba235c036801d001233747ac8dcb0e4225243488e9111e623fc2268ed880e3243c006800b001200ac089892d11a613941b788cb1ee607f435983710b1601c449188c50226118c31f8cdc88c7044c1f7800d001600244658107068a08345cb869304961f7c3b987f1123501c6487800d001600240158113125a102c469837111a20dbc46581fd1ee601be272800d001600243d8831d05523efc49e402b80e223ec4918f51001a002c0048071121e23ec4918463022601bc1f18bad12920ed41c9833d033e0b6c106802b1abe110c21f87f70622006c1188baf119d23ee08983ef19ba23ec0d3833e80570024038802b02262f142e88107175a3d425e2c0710ff20034004800b11a2234c01584e502262f14615833f01b223fc0668ef91fa130ae3fc811307d6026c2b28ef90ced2f160898fe1022600b40138009067e0cf4083859b0c5a136404d866b05aa111a231c02b00e2044c7a288fb1fb2118a47dc11307de33743f6833d0fbe0b8c7ed4463921601c408989231fca0cfc06c80fb1fe500ae03881130052009c006800b001223ec49688ff08c6240c015890b0bb230ac471813301b23d9c6a88f60805723fc48788fb08da00340058009125a00ac2c185f500e2044c01480271b5a2f140e88913025a3d9c30788c51fba044c7a2806d00123ba47b1c1590bd93ba608983e31a723ba43fd86e29d3732ec4654dad91fe243c47d846d001a002c004858711a203344754d9385221bd2231c8fb11fe003400580090226118c19f80fb11a230ae475890f15ff11b461744639eee01c2015c91f11f601c44878113004e0034005800900561b2423188e704da08b41188f69041a233c00d8baf1a3a2bfc49184890d260cfc4a087210206026c32087e688c7118c47d4bdd8a9e0ba43d34463801a002c0048463127919ce230868888c7243c364890f001a002c0048c2b11a501c603888fb1b2623aa038c8f7001a002c004892d08c636b47b188cb02263dd44918fc1120601c423f859317ba0364489833f09423a6a038c00d0016002400d82f5121e1b0c016802700e2136c26e854f0f023cc437e86ff0e42249c7f58e9b0aee19cc3ef4feb822601bc00580990a7a14e43f386f707f20a427e0c00d0016002400d82f5005a009c0388fc109b613742a785d10baa3cc4485857711a21c841b3853d1a413f064878113001a002c004847f093e128c74d88cf067a083468e4f7591ee00340058009125a118c6d6801b1ec6232c4878feb08fe3f0467d8f7512813fae016802709b6153c79887210e561a8c4894fc1801a002c0048dad0036243c089847f19f6164c48980d909420cfc7b68ff69b5b3f0447988f70016002400688d3073e243c47f84e50226364c46a8feb1fee0cfc19e8963063e239c066822d1b5a238a7fbc8f311ee002c004800d11a60e7c231892d121e1394013802b078232c447382711fe30ba420b4e9b9d36044a7f5c463001a002c004892d005a009c2b384db08fe127c250890317ba233a7e0c463005a009c006800b0012234c7f589411b2623547e0890b1fe23db42b3849f09b53fc647f88f709ca044c7f8833e9edb044c1fb83f50135364e231800d0016002449688ff11ee243c089802700561b242368fdf11ce09b41188271119e0ba45a88587019a0c6c4718f6d1b253fae0058009001a00ac4698463125a243c47f8113004e3fac47d86c91fbe239c1368231119e12245ee4feb801a002c004892d08c6044c7f5847f0b262f7406c8913067e0d0411c84a107ee026a7f5c00d00160024496858b11fe044c0168029004e136c26e85710ace176c7f5890b025a036407b8f671aa2026c30789230ea60fd43f34bdd921e044c2c98d1d01b22f727fac20d04d93fce6a889029fe3044c006800b0012036407d8e0f11a13f8e0dd81169b5b03dc04d446391d61394006800b00121abc48788ff11ee235c00e8dad12363f8c47386db0dae23ec467846d0d0a2d4415381f70b0e031c06680cf1fe2141c2868463098a2c1c40880449fe3237446b801d161e30d44098fe7960e011424184c09fc71abc487800d001600240fe8fdf11aa1b544678e8108de394e233890f03fa237446b801d064230740668e529fbf30ac4874dad89ca003400580090d5e243c47b81130ede36b446586df03fa0bd477a89630496249c464820d067a0fdc1fa809b0eae3f9a6d6c76f09ca00340058009125a1abc47f81131fc6233c36e8ff11fbe0cf44878113001208341168693175e1c8449187e70c1e069c7b3809b0c8236b27f8c00d0012002c3b78fe3119e243c47b811300de00a4013802b07823e7c133820d06762ebc49183f911e60e7c606841911c606b46c74fe3822601bc013802b1fc53fbe1768eb29fdb1fa43f04feb822601b409181d703360cfa272c00d00160024272893c9fcb248c0898fe187c63d426c9c113067e036407d8ce512051396272891e972f002c5cb8d929fb7152c04d4f5f89ee3c4e3a386f295ff009c015826d041a243c089800d0016))) (q (q (ReplayFast.packedGroup 6 0x1bca7edc7f9130602b405480a7021e1fd433c89a70c1e1cac5d78cfb0fa611fc2448cd7079e261c22e84df0d1207743468925015a02a404e810f0fea19e44d386df0c1e1cac5d78cfb04821f4c473849107a2021c43082229fb30c343d24fd1877a2bca7e0c33301d2038c197818f0d2612242198f3b103207c44088e4c9f7f170c6454e8986823a2419f4fb3851e1be27c2c80f11852c7637682bb163a3522605c6ff181505fe291817f00f13e0e0b6815a9eef1b5c7bac22f0d493db61f987e09ed31fb43b08f6787e21f7a7b0c97b0022003c00989349eb31fdc18687ac9eaf0094011868a9ea316a478e4f4b92de0044009800f11a13d161a4832e9e4f15642fb88e29e3b06e42fc865c9e2b1c8c5014ef9965a29fa6b0c39d078202ac0538d6087170f0405580a700d2019c37e86ff0f8e268c1ce897718320e2c1df8d61863a10841f781ed03fa25ec4b98d61065d0e2e1c6838b0bda1f6c37a49238fd6248a654cd8512ed304e6548c129dd30bcc5884e8b889a163a720c5a7068e090425a8ccd12de17541b9898f1c8225ea4c9c0ab014e264c745899f0d663474106826b0d2207b44a287210d0e1bf437a8c0e9d170d1c2d38c0f0eaa2e8c3528bab131e08344bd832f07823cdc3f3499388fe264c4cf8c0f0eaa1a8a4c9c0a7015a11fc26d845d01561acc34481ed04d608343498721132500260048f269ceb002478a4e478012391a713c0091c4d37460048dd0812300240484db1801236c26e1c0091b85023e004808e8077002401d40938012024a01ec009007936f60048dbc807f002401f49678012259a5fec00917f935260048d4884af002412b4bff80122ffa5ccc00917312de60048b78964300245904079801201e258cc00916312bce0048af29637002458d4e419faa169c492809d11b61abc36c86db133e269c5b08c0f0dca39d42478e409ceb2d847ea8925013a236c34885931a3a1cbc196821f1f1239924c9c5a7068e266c12084b51316303c37287c9124a027446d89930fd61fb44cb8983199a25bc2ea8373131e25ec5b0848f1faa39066758e0587960f0c681c0871045333604e88db190f03340dd8bc5023a395c40980489327022c044808d0fba1f7c1e08993131e305e31c8b229327169c1a3898b124a027446d858b16c2264c24785db06e633ac4bd4b0183e62c3a4c9c6650b5a022c044808d0bae25bc60b85f512462c8a48fc47f1326248c4cb85f90b5a306449280ad014e027446d8b010b0e261c22e844d09b2136c357891f0b5a30644c989230b16176c2c389970bee17e43e4809d0112019c46d80af06420c7c152839d104201944448c0f08e61b94650897310460dfc1cf8159130617b41ba8ccc9603340c2c34923815a02a4643491f863e0e743e386fd1336246e2bf8686922f3d2c2c249138db21aa2487c36b1d15242e0b8815892070ab414848eb801223aa47dc17903a923de1a7831c91df14ac78e48eb8e421cac4b388ce91cf18741e987d291c7184c32d457f88de119c58044e5801200f401f86af0d66233c19ac7430d4d026e5b0848f09ce114a015c02d005601bc04d41138b2614cc2c8402b8d0e253c015409b9c0a2b7412582a3161d01be10b8e410d2501b607085910316045a016c1fb005707c4581402986de0f8c69c4027978a30d200ec365019a161c2378c0d06423e640ff8f18801b07dc190400b86de0d0a004c8eb003a00ac48f83470b4e044c0148027001a002c004835f06c60d9449c88e711c639d4477402b803a169c089802d0052009c006800b001223ec49685c30b8e16fc2d688d511c6242c4a080fb025e00ac48984a30b4619ac26c402b921e00340058009125a007447d85c711c6044c2d385ad12823d5c1b988cb03fa01bc2bf8e80803b240c491891700120034005890f022600ac00e88e311a60dcc46581fd06e223dc4968c3b119201b4489809b066a3db43ab86ad0d4a12842a08d590dc5026e004800d0016243c089802b003a238c4698373119607f41b888f7125a30ec464806d12263e0c48d86fd1ae2394c272809a9ca71d647c244e582260074471800d0012002c272802b06e223dc496890f06e6232c46981fd187623240aa8c890729246e7b9890e92070024006800b121e044c015801d11c6234c1b988cb03fa0dc447b892d18762324036891307f2240c48d8c698fd22e02481c009001a002c48781130056007447188d306e6232c0fe837111ee24b427286cb187623241fc806d12260bd477a824b124e083463487550d5a0d1448187e708fe036430785949b971d543ef4dad8fd21f7a00ec01d11d530ae3f587de803b0024006800b003a24f247fc7110e861bca46ec19f020d235e3c3867c80e31b5c5d5401d921e00ac2728113001a002c00480cd003a24e41b78ca111950076066890f09ca2f14066890f09ca3284036891309ca239c066890f11ba00b4013800d0016007400483211c5a07dc2c3846f08da119c58788d511ae204c36c89410092128c08e84dd03761744485406d801200340058113005601c4469806d11ee0dcc46888ff121e139412080cd178a38b42c28587121e237400e846f08da2c3c40688131152012408e81bb0bf5235e46e88d7003a30d45878b07102603747d94bc5875207fc1924b97895e169257bcaf709b123ee006800b001224f2479c2ef03f6) (ReplayFast.packedGroup 6 0x236c4bd83cf092e25cc1a88c3113561b2c33987d3204e269c30b8619042a0bd469a8e251032058c814c70b1869409635b8b16986340944cf872112f60074087849712e60d441e7840b0f92022c044808d135630c44d387fd05ea105c1ce87c70dfa3dcc7434c31892e25cc05680ab011602240468e871ee61bf43d38c311315409e1e78f4512ed40964bd849712e60d44811c3cf165940863928d34892f125c4d54d678156029c13881e504dd2df6138826f03ca082224bc97b092e269c5be872106aa359c4cf873513460224045808d12f62c8c1e787c90816101c38886f30dea13e480f87b1066225fc06c828f117e3a1c05e8b250729407e0448067203e00541478158a03f022c03488bf02ae0a4280ec459095d406e05680ab0e221e9a6b3c0ad01561b5c3d587b70f4d2df624b89a7135619ce4bd83cf01161f24044840b080e02343e987af0f62183c4d1897f1646043c38885e90bda13e40ab88bf051e1bd41c98e870e860e744cf86b311ee07b462381ea892f1dbc120897b079e00744cb840b0f92249404e89ab0ffa0d543618bbd092e17340dd8673083210741ce82ed19ce2d945be872b0ee63e041128bcd83ba1a1a5bec97b079e022c3e480890816101c04687d30f5e1ec430789a312fe2c8c08787c707261bbc2f4449793560d541e7898b135600744cb85bf092e263c3098cd70b1e1f4c2ec847f0e421cac61c899e892f25bc120858b092e261c2ea8bcd06622df43e94bcd8e421cac6b3899e8ce70f3c30c81b31799125e00e89970b7e2ef4361809d11b6156c23684c5097a01144088813111619cc24b872b0ef238947df870b0bf22c3a339c46d003a265c2df809d11b619cc6108583054e385a80cc0bb0bd9405e05480a700ce04dc09a80b701ad4056492809d11b63ba61768ee8a0231bf4379500989121afc3484e6f83d20e6a619c353186522ce1e684188c43203c4598620994b03341924c4581c218742c84b098a6e39ba088c52b0a6e1de200ec01d0fea26ac3f580a9188a02b4088860f0cf232944c785d312de262c3db8b09073a3e9c4bb4ca5931600740548c45015a26ac3f587f50222183c33c85a70112022c04689af134e186c30e87f9130619446528b09073a3a1c1af900902161f3c8085009803a26ac046808b01121fac6528b091d0e0e7480a4ca58f6e0072619c3cf1661248e27c85e88ccb012408e401d9356248c37e86650b4e1944492809d0116022446d808d181e262c4cd8e870e22269c3618c210d0a1a1c4c389170bae00744b74b0385ea107a491c9ab160631140458089011a248a581c9af188a1f1c1ce80ad015219f430786650156022c044808d133630cc6528625131e303c4c58e87192a036458187a90e421d0c3e9899f07821a4c106832d20112c0e33280ad0152311433e860f13362c0c23689870bae40564b78ce318192c0e4d385a71336325406c89250152029c04e88db0b06161c7d38169017e031c4b7812d0bae0d1c4c38ebb063a30840ff81f70e122c0a809c6ad0d46096c3714ca5811602240468b229613022c044808d164631144d7899b124a0274045808911b6023465287c70cce1fd43fc8c0f1316269c4c185ed0bd23a1c36184f906be1ec44bf8157117e076c14786f507261dac1e08407046e07ac0f68f891c5a1a1c34483210e12119c5845011924a027420b84191f360bb475b4111935e04444cd4ca5815a02a46528678a01f03344b7500d8da2323a682cbab12e532963128cd7131d04463fc8983134e1b0c68285a70cce04444bd8355079e33e43e9873106623e0406c8ca512de038c4c785d1130e262c2d2846d184211fc3b884bc994b169c492809d11b6174c2eb898f130e262c07580e91d76320456e81dd100504464d386c31a0a169c3fc8983124a02741938ca5131e04441e883d3201a042c2eb898713163f3c64a846d19ce161c41e8e7b01d940364c7898b192a03641e087cd0d860d1419f820d0d26267c118837c8223169c4d387d30e421cac2c78591133e11fc35186ad041a08c44b986e306d20bd42eb841d049e04444b74ca59a0a169c2e985d112de261c4c5846d194a161a682c10f015a02a40458089011a19e466b8ffb131d32ae1aa8cab06d63412122c2450cc1402e11080c2a0130d144bd50078546105a802c81d186a201c44a809aa0070d1412d833ea00308341354fff9ac21f7a60bcc170fb93ff60ab83989ff718945914ff982c23b6c2af4ff7913e157a7f9c5b718353f863078fe098171b146054fdf82ae17c2491c92316453f6e2d6859299af3f7c66b4cf987b61ccc3e94cd79fb6335c4c3899b1316036423689770152029c2c380bf019a33e27f5c137026a02dc0844fdb8116022404685911aa23f6c5918601132d3f961b18ca099af043c7ed859119ae3f9406c810f1fb602b405480a71fd625bc0978ff308ba33dc26c4ff3817e161c4c54feb933e1b544d386d912e61abc0878fdb1336249405680a7013a236c03580dd19ee136422e898b08f6160c2c3844b02d21a14344870900593f960878fdb015a029c67b84de9fb702b4054860f0c2619e44cb4cd7821e266c7ed89970c26266c7ed89970b66335a7edcfdb0cc9335e3e4858b01120234326808b011202342c78cd718123f862f48b229fbf16b44c54fdb8d663f6a799c4df1e6613827eec4b308b2)) (q (ReplayFast.packedGroup 6 0x263a443c6c319d91a663a58ad88493022c044808d13563a1c12486af0d661a644cf896f1846309c124869912de22fc4bd89ab0d86269c36489870d66267c36589730d5e02b405580a703da31e4135820d18ba038c4c78ba309461d0c60784de849326ac046808b01123a1c1248b2512e509263d8897f0482023404580891d0e26ac443896f06ca09244c180ab01520ed4612897b190632ac22287f7134e3154657898a9acf154c3988778995f023404580891d0e26ac443896f06ca0c840ff800d1f9600744cb85cd0492249404e88db1cae21bc65780c305ee154c398877e995f33e43998d4d0ef61dfc3298f789957023404580891d0e26ac1b28fcb021e00744cb82491306249405580a7013a236c1e08429065e1f1c10686fd131632d40f681ff03ee308413589870db61b644d3899f177a402a641c08d0116022474383b5184a25ec05580a9014e10fc1e0832f041a099c0f68c27996a262a612c0ab01520dbc1f1843e910f09244c180ab01521ec44bf83b5184e25cc1ba88871849309e046808b01123a1c4d58b258f6225fc1248983076a309c4c5809d11b607f47b9831d06421a2415480cf15eb142c7de48879356023404580891d0e0d3c1248983015602a4053888703da07f44b98267041a0cbc19983c101b210fc592812c95a703645bf4887815602a405388f706420e7405f843f195e04b234cc9ab0492260c03486af0d9625cc1ba8ad318f119ce44388748977137c22a847a892f06ec5e3424f820e3a22124c01d132e26ac1b3801d132e09244c786131356093c4cf86b30ce61cec39e872b134e1c8439a89a32036125c34c86610cba027446d858f18361a3c4c3855f0db6227c4c589730976385a34cc6b3003a265c492809d11b606e40d98819186a163c3478489130e1b6c4b984bb86d223ca24bc01d132e378c4c54249803a265c4d5824f133e1acc641896f037632ac34282490a12386a124c01d132e26ac127899f0d66320c4b7836b037632ac3438c510ce61cf439d872b124a027446d84970c321f440438819083a106443a8c3505f2059c1244497803a265c4d5824f133e1acc641896f06d606ec655868718a2125c339873b0e56027446d866109762c3c44f855f096a177a25dc24f133e00744cb89ab0d6632ac3428c8312de0dac339873d0e761cac492809d0d322bd40dd86611d7a12ea34cc01d0d32265a655c01d132e26ac127899f190625bc0dd836b0ce61cac39e873b0e6a249404e8d511b9e1c3465588b510321a6630c8f1d1315125e00e89971356093c4cf8c8312de06ec1b586730e561cf439d8735092e036408b86991aa2359c6e7c2a30552107a6b3c01d132e249404e870d195622d475e86191031354628685070cc532ae04e88db1c191a661b5801d132e06ec359809d11b61a1c3428c51131611b42c080cb08de3b6c34c44979356093c4cf8c83092e19cc39a89a30e56269c390840b0b4211fc68e820d0e22406c04686f3203a1b6c1be8340990719cc127899f0e6a1cac4d5849701f635446558c829aa3125c07d89ab049e267c35985d51ace261a641c0a9014e0274045808911b602340978135017e0dcc7438bc512e607f47b98e81064a31ae28583ab1c19093e4d5824f003a265c1b3c5bf1315093e127898f13560d9c24b86730e42320c655898b011602240468e8718d6168425189871c8a35448074cd785420be21b3c24f131e26ac24b86730e42320c2d38367130e335c4b780fb1acf262c6a8c46d0b0e11b424b80a9014e022c044808d017e04b41b98e871a0b32ec4b94cd79356093c4c78367003a042c2ef4367803a265c24b86730e42320c492809d11b6128c5d18e610baa1ab436c89a7131625bc10689730e621ccc1b582f506ce23cc12583d31d89093e00e89971356125c33987211906249404e88db0c2616cc66b89a70e66341412781bb06d6327433087750ee2107c20e816b07a6373c68ac2a50d0d093e4c3801d132e16cc30984970ce61c84641809d11b6262c78e8f270b1e11fc35186ad0db208344b9836905ea23cc1278b0f1026011a682c01d132e26ac2d984b50b1e11fc35186ad04621b8a66bc9ab19ae00742c586730e42341436a85d89a0b406c6074c838d5e1b2c6824673892e19cc45fc6af117e263c4d586cb0d661b0c66b8973133e269c68a8baa917f22fc4d54ad39ace082245fc6af0d961acc3648973133e2b4c4c34673892e00744cb87c9124a0274045808911b6023433983c107920f4c1e8897f1356320c2c586130b66164432680d90f5e2c8c087858f134617b42f4815709f222fc80f81db1a660e4c4cf839d1d0e3cec1af80b1063d320e00e8997092e19cc1e089ab0816022c044808d131e262c74385bf06be31ac1a2833f041a1a4c4cf823112e60df40fe8e49190531ae00e899701b203ec707896e98ab03344c54673935619cc4cf8497003a265c0458089011a1a443e9847f0c1e184c4c785a50b3a036407d85a712de262c74381bb06d63c1a339c497003a265c0458089011a043c3398973046226ac3d787d30f62268c307861312fe2c8c4c785ed0bd2055c27c898b1812407c45f8c5503d6261c0f68c808ce7125c1208672986316a46a84673821e022c0448069011a1ebc3e987b11346183c4bf8b230bda17a40ab84f9041622fc80f8c6a892f00744cb8925013a) (ReplayFast.packedGroup 6 0x9244d780bf011a022c0448e87008625bc00e89971316405c2df85d5023e263c1a08585041a08c44cf891f1a39199605f808d0116022474380ab014e019c19081ed04e2099c36c823f002a035a1c5c08d01160224743801d132e043c021896f0152029c6c7813701b2169c2ea898f02261644307861516460e2c80c8108871709244d78c19003a265c1b389a7021e30443ee87e113061c841e0838b1c4a1dec25f901488c326ac00e89970b920d9c4d3855b00860274045808911b602344c58e8708da1314610870b16a207f402288131c2e160a1b3c249135e02b4055808b011202341b3899f16ae1d2c36b87a912e61bf465e8e8686cf00744cb83671166261c3468249135e324408780ad0156029c0458089011a01ac6078e8712a611fc230849b0d2211ec39084e10f521b6c37e866492a702b405384df09b21b6c22e8d04916709244d78c911346043c021896f003a265c49280ad01560274045808911b60234607898b1d0e405c6108b5103fa30640ff81f70dfa25cc3e387a906ea0dcc1ce8721185a260c4bd8693090e1aac73281b3116522fe2f383949013106420f82c705f1030e3a287f107d21f7a021c10f1316030c4d38249135e010c4cf89ab19c61acc64880ad014e20244c388bf0d0a303c22e84e10db625cc6cd8976917f09244d78c9113461fa40458089011a1bf460a87c70db60e744b98e8703fa3292404c98b0186269c12489af0fd226ac671808b0112023461086fd0f8e0e746068e868ccb366c4b9455184461a52061c9ab049226bc061836b19d2260a061c08b011202344c585510e423a1c06186fd0cc9030e021899f0d6200744cb869318421de43bd8553058a030a332c01d132e010c4cf85cd019a1ac4390869108fe1a4c1068249135e043c04e88db0e16395c409885d1f4e0e743e387d70faa1fb44c181bb022e047406c86650b0a16941a2855b0eee194c4c7897b12a60122332c01d132e17340668043133e06ec08b800d0d621a44349877f058a3cc43308ccd044614cc2418c1e8aa325dc4c5801d132e173406685511c8a261a2a8c01d132e010c4cf85cd1316154412489af0d62042c05680a70116022404684b50cca366c3428ccd08ba260c26c87ed182e176a332c4b5131600744cb80430b9a09244d7810f0ede02b405386fd0dfe268c3798c0909b61b7c1208ccd13061fb47ff87c68aa3262c00e89970086267c2e68249135e043c358808b01120234035847f0d2a1a44167872d0e46268c2308551096a126c74380c30dfa1bd463a86f28187010c4cf801d132e1734066800d124a027446d8d9b0d0e07fc72b80c3102606c43324551811a261c80e90111841118623f808b011202344c784b30b1e11647f0404392ee010c4d5436186c23b3a021c249135e11843aa898b0086261c08583650aa21b6476789728aa3007405680a700d61a8c5d1849d0bb611ec27044618086261c12489af015a029c4d189ab08c225cc36c8b57134e1b0c37f8c22897712ec27044618086261c36581fd049226bc05680ab1dea1a1c4d386fd0e961b543d342758fda100a021c0431355037e72a86f4808700744cb8275134e156c06f8043049226bc230898319d21fb440487790e421f7c1e083ef0aa12026046808b011209244d7810f0fda3a1c67486fd0dfe1f1c4d18d611b95118612489af003a265c13a89a70ab6172c0458089011a06ec330860f08c21bf437f89a30eaa1bd43f383c1195225fc5708b2288c300744cb8275134e156c0dd85cb01be0dac330860f049226bc02187790e421f9c1e084610aa30cbc4bd4461803a265c13a89a70ab606ec2e580df0cc2183c12489af0ef21c843f383c107f232a44bf4275849226bc3f48249135e26ac3a580ad01561ea437e8c211315037e36489aa808709244d7820d1012261c02186af0d8a09d43524043849226bc45f897b15b200744cb8809130e172c10680ad0156309435686a508fe317436b89730422085402184c3098215442aa846101be046c0dd8c7913061bf43f887a881bf249404e88db01be036c56f4c79803a265c492809d11b606c40db8add129e2c3a63ac4fb0c72407c2f64c5d9012261c00e89970b96269c2ad820d184a1ab423f84bd08da262a62bcf850e81309612489af1012261c00e89970e421d2c3aa89a71346156c77748bf93563094046808b011209244d78e87117e3b3c4c54c5598ae088a612c973041a09244d78c251306309e1f78c04984b023404580891d0e09244d788bf1012261c00e89970b9608340dd8c25068a036462a8116984b00744cb83c107f236144bf48bf868e0db41b5897313060fbc69c4809841a22fc4bd801d132e09244d789ab0b9a202461280d9068a0f041fc83ef12fe32a44c14809849226bc34c89a7015a029c40448bf917e09244d7820d0d32269c071898f09461aa435689ab0d5e1b64390875512e6268c37f8c75110d22fe56c88be90131ab43aa89a3181e202462d4c2588fe128c2c9898e9847303c342845d09c12b661a68976917f09244d7820d0d32269c3468f1b06620f044c589ab117e1b0c56c898f09461aa435686d90e421d544b989a304862c9637f877a95b3077400e89970b82249404e88db192a044c30a8ce701862d940fd8224917f09244d78699134e00744cb85cd110e268c3aa87e70d5a183c23f84a31a5a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f72707ca070d5e1acc6718a009c171b6c3d64e078096136264dcc9b06890bfe17f87a89c070fcc1f88e869bcb0c2c2244dd5835219f25fec01d0f4a1e8c185856f17fa2de43e34dcf81fe023a6e0c5ed13f5358629c8e8c9a5b03c40474d1d834e06a419f4d0585560c3a67fc22d180933d631e89fa99db1ec44f84ce9981627d2671c1a90d4a1a8c670c547023d336e2f489fa999b07947c7820a963b00740ab814f02aa13dc27884f91d0e01e4469828b163a1bd41728dc705720e4a58ec01d09f213c40a7815700f22c740484cbd8c4e3a1a657c735204932ae28a84fc99530d246324ca5946207f44ea4c99834a100a648c5f30bd205cc0ac4c838176056263cc01d0fc22b7c3ee4c758d8a11b42de8cf498bb03344db4c53803a003c73a4c2d8fce0b7437d4c25940a3c545004c2381ea035c09b4c1f8a7214442bb4c1d8b521ac4244846d19e93066116833c982f03341ae8fe283b3075c0ec8175009604ca60ac01d051a3522609c3ff181930463208c0f8eb61f72606c75d0fbd2e861728766973f19045c6c49f0b392d662478cea8d6b122435a869095c3137426f851908f52b7e0d28afa95b3012c13849af809609ba4d5c2e3021d269e081859e821f007408749a3803a190c6ea8011001e3d8401e803b06891d963838f3c8ec71d8c04c8764933f37bc6f2499b8d8a312a016c023005915fe011857e932f1b0458b4993806e3cea4c7c0a11d39262e4888e0a930f0d6c60e49838d8e3b5a4bfc5bd1c05114635b894e800f1144003497b8a9637024bbc74f1eed23be05288ee92e700dc78f496f8eaa1ab249cc36f1f15249616d8e54923f150480e490383ce240a48dc0bb1e41237626e853b09c1236e00e8011001e004c4674665803a00440078013127116665ac83ae87b302ec46e43af803a003c009801112cd09260d38344823f00745d0410f8022389a00ec01d1335037e308858e81570f6419740a986920c72053c1b318a502760608320811b1aec7aa408b87f20cf2044c01702b101ae066834d063d01a625e86531835019e1e78f4480870a94150824a803b09244d7811f008625bc00e806b12f61edc80b8c0f00d203ec033898e80d3022c034833f06821f5c1fc80de80cf047c12489af13560074021896f202e303c4c587bb00d625ec087808b0112019c04680d901e63254591860f0bda17a40ac84f9203e3cb2035c977049226bc08f87ed130602741e1897f07821fa44d3806b12e60bd44d58355064e007448f804312de02a4053808903fa3bd412588f70642268c1068219073a02fc4cf812d026e1d543568cff0b32042204ec06b12e609244d7811f0fda260c4d58355003a010c4b780a9014e022c044808d1d0e07f41988ce1064101ae4bb8249135e047c3f68983013a083403589ab06aa0074021896f0152029c19980d9026a04b460780bf0dca19944c5409d80d625fc00e89ab0156029c0458089011a099c0f6809d07823a1c4a28b8d11ed027605380ab003a099c0f68249135e047c3f6898313560d54021896f01520cc406c812d017e0c844bb406b849226bc08f87ed130626ac1aa801d0156029c66d832f041a099c0f68c3b12ed007612489af023e1fb44c1804312de00744cb80a9014e022c044808d068e01ac4bf809d12f60f0c19880d9075e25cc743839f18520c7c0dc80bf025e262c4c98adf130d0ebe1208376813b010c4b7808b011202341b98e8712c625ca035c3471356247c12489af023e1fb44c187e9134e010c4b7801d132e249404e808b0112236c046806b12f60dcc1fc8e8712e607f417a8ef50496268c106834501b203ec4c785b31316325465085930c1e185406387e70eaa267c03782131e7501ae0358976815b3d341d7406b864e0dfc1a389ab123e09244d7811f0fda260c3f489a7015a029c1bb8241131638b456c8adf130e01ac36c899f15c2246c342866508ba1c8c5abcb9f09b12b8612489af023e1fb44c189ab123e38b43f489a7008625bc49280a9014e027446d86ff0e121c2c332881d186a02fc063812f01b20ccc797821f0e5a201c25dc48d0d2101ae05680a700d612ea56fc9ab003a265c2df811f049226bc3f489a7123e010c04e88db08da156c2628c211c0e011256cc249135e047c3f689831356247c1a38e2d003a265c2df832706ee09043f489a70086027446d8c0f0dca199448d87090e162c3c409804513262dd44c34993849226bc08f87ed130626ac00e89971c82264a4a9c28f0de9247e4d58249182626ba08fc9ab049226bc609811e88c303645b5436781f60d0208fc9ab01160224046810f08c2261c743811f12e607f44c58367123e25ec47b839d189e1f1a48fc04312de09244d7837118210d9e046808b01123a1c1b389a7049226bc60c81fd008625bc4c1891f05ea258c4bd824b12fe08341fc83450fc2036407d860f1931047e021896f023e0dd41b9897b1316247e12489af011a022c0448e8718320d9c4d38983021e0274034806711b638b448f87c7073a0efc47b831f06fe07fc48d86ff0e120e2a48fce2d00d201ac37e871f0dca246c18f839f0cc9246e00e89970b7e249404e88db018e247c48d8582923f160434246659c5a00744cb85bf0492027446d8bc50b0a17dc1c5c8211045047e12489af011a022c0448e871832043c1c5811f0cc922ce114833c823f) (q (ReplayFast.packedGroup 6 0xdac525504f8f6628b2826cc431d65412e1458010a09310943ed867ca08f1e7433d43b387660ec403c504587720edc03c504387c60cf2803c2a9200d3dfe1528f7ea0830d441088f80a07f0e4478f503d8e8e1d24007503b8de61be416f87471cfd3f467e889e30d822a8a7e8c6b30d96279200ec01d1fa105fe00e817e980300746004009803a0022723c01d1c8d374600e8dd09b8700746e14011803a0042007c01d001d004e00e80129a5700746954d49803a352212bc01d04ad2ffe00e8bfe973300745cc4b79803a2de2590c01d16412d3600e8b4c809b0074026404f803a013a57dc01d15f501e600e80789633007458c4af3803a2bca58dc01d163540e600e8393072a0a1c0a78078a06f0c74190868902ce142c40e50358d6607fc343903385520c72818c6d50e9a40be25086a6a05b0074087800f0026004401f86a6a0571d2c34c86a30942047a813c6b30d09325e1b98c9699cb16dc672501f8572082280ec3731bfd406e1ae8f169cfb00740098e7c9037007431e863f103540664c38b0ea02f1f7c4d58344a02b2af41e78a4c993318bc5ca87dd05ca100c64c819b0b46132c33f5011803a18bc5ca87dd07fa2bec2ce500f803a2bcc37a500b8b3a16942ea810491af007403c8b2109da17a22f7c01d07720edc1c68079164213c42f747858f0a235a73fc01d002639fa56fc01d06821aa456f86a49fff15147f1c5f316d617a47f0c173167104560d481149f23005c00a847b00ee08227c7c5b118353e2e1e787d29f0b184c6494f778df21bcc16f82909d8f0bcc7634f4d803a0044007801311913cee1e18f2186aa33aa78fc2dd05213c4e2a0845909f535b630185ec9a1f006427a8292827b007427880790c0605242f640c5961e200c062813d01692d7e36c8b5e99b704041a24c838ec21f9a5fcc67b0cfa17442ba4b39833e320a428c7af141107c60f88851027628244fd84f71e0d21460f8813b14122ce442885490de63c1a428cb39027628245fc89f919b6281442887210e4a1bcc501485193f604ec50483c10fa62144309860113f9336e59c81f1027628243d78f1314052fe64fd8b3903e2025c09d8a090c6e2fe42f983910df23c1a59cc9fb003a1f0409d8a090be21ec43d789f11406053c5794851827628241e087d30c1e336a0f8ca0703e227d44fb89ff1f7e2ce437e813b141217d442889fa9673281c0f889f513ee30844ff4851997a3a1c17282dd10a12c762e186c91a1d214637a8f0683e335b44fc8851163a27f44fd82e51d0e07c40d086010bd921466b689f9163a27f409d8a0913f6180459c87af14061bd416e8e8703e2214278ac7f50f452ce609d8a0916723c1e3d78a02967300743e1813b141235b44fc89fb163a27f43008af30f6227c459c8ed7829e0e6258ec13b14120f044fd86130fa61ec43d7872113e2280c7648b390dea1bec3e18b1d07312ce616e839116723a1a764c01d0f822c84707c2870de935b66b685d113fa3b242ea8e0f13653b2600e8a07027628241e088e912660b0417282e105ba397450087af14061bd437e89ff0d661a1c3888af3140a057439587d30ef61de430c829f1d65383e6b685d1140e3a1c0d481a50b4a2fdc23f84a3099a280470787210d221acc4ff4e0f940e383c4fe813b14120f043d78a0313fe33ec50287110f461e9c3fb82e91d9227ca6b6cd6d1d0e06a476b4d6d8276282417282e105ba397450087af14061bd409d8a0907821ebc50189ff0e2228143958cfb0fa611fc6b64ef58d66280276bc1a50b3d3a763168b8c9c4f1cd450149af8db626ba707c36b06b227cc1f689ee99eb0d644f74cbd835221460d085ec83e306a465e413b827633d409d81a91d0e0b743ed81f114061bec37a85170dfa3b6c4f78a071c062b1408f83c112ea23a449989f713fe383c42886ad14021a1423389fb0c7218a44fc8d8716b32d8467548518c1e11fc22c84fb0c7218a44fc8d870b1d07c609d81a91dad04ee50389f713fe07c450086b31c4e3b6c4f78e0313e62b145ac885114061f743f587e913fa281409d8c250dfe3a362a9877896b3389c76d89ef140e2b1474e8851940e07c450089ff0d66389c76d89ef13ee0f044ba88e912661c8417286911d0e11fc0d288510b4a27e45b08b589c4f07c44ff89f7140e149c5a58ef513e63a34713813b940a28044ba88e91266280c612813a9c4f3c1c3ee87b91c4d3a3678387dd0f7227bc1fc89f10f663a32783cef513e62d2c502852713fe07c45008a0713ee25d447489330e421d6c501813b13de0fe476248518b4e16b42ce89f882771bfc359899718b611bc23684670d0e1dec6b48691053e0bb4100885110ae222c40c8b071042124c075813b018a02d277ac7ed07d21f744f8875b1b831ecc50141f183e227cc3f683f307e21f743af8e8683e307c46e082e50eaa3a1c50183fd1d893b6e20083ff1d0d37060f88e9d14061f743dc8dc11daf3a1c1fd8ec58f6627c274ec7dd0f721edc37a82dd1d0e37060d08dc083e333f450283c10ebe1f743db87eb13fa07c45018d7113f507c650389f713fe1b0c293840b12ea23a4499888718161bfc4fa84a10d461ab436c820d1bbe274417a88f31a6a07c420e872903663992746ce27140539d610c821f0401155e2ab846b0979395661a8f911031390602585da9c4f2bc44fd4e1b8ea2) (ReplayFast.packedGroup 6 0x2260448c090bd2449c3ec912b2232439c22e879f21de456c20583e322961fe421781f10be2055c6c58db1002618dc86b8ac11d1e04c426885d89b6311e46d884d11b79456e2f491270fb244643fe862722b51e7e0448c090bd2449c3ec860f2256446487387f70f161e7c3fa840722c2112c00985f10c6e0e441c6814f1b16075c0f8916508ea1b6c03c8207057d45963b7913307821174357847d0bb213fc8b2916922cd45ae60d8a84a2d32b943d78a5f155a3e3c5405167958224845288abf150e2acc532835f225a34ba8b2c6af0dae1ab4028833b025e43fc8b28a75155227ac4e68ed31d9d45966ef87af13ce29c455291639d9e27228b0cc0908f213442f8815722bf36f46d85127a24e1f1a8aec00f0035456e009800f1cfa456649388cd18b6006a8abc219161544ae0448c09223244cc87383c108ba026417282e107ca0fec1fa85f10bd2055c1c6860f0122112c3e38d8b03e21ab4567915522521ff489590ef0dba199c33690d709a61ebc0978a81143a3d4c4e451558c1e44cc22e86af0ede1fd4326914701b224242d085a709a211f427f912d9e1e454489687d30f5e44045388a4b0d0a07fc8a9ce2d1c1945460198aab14ee2ae45508a510d121d9478e81f7186a2c1c0588586959f2b3c5108349149d2b3e5628acea28f451c3d783311439451e1988a22811302248a3913ea29f083c8a6ca35146228e462d8a36a29710a421087c6a2931fdc8a184230f8d451e604911915de45162f8896b8026003c4b5847aa2871fdc3d44089981217c42f48089227d45060b88b38a27f2b2489ec7b122771ebc51a4ac994761ecc55c4089812a0fc43ec87c71a4a05c4044847a817302e4564513994be170c538513788f211f400b896aa26b133c28c847ca267131c22a8478a2630bd4523512f851207aa885c3fb07fa0042873d10b21ce006422e847b181211e403b84c70bd206a483e80111b8a06a400883fb0512047c3078fb307821abc0f581ed04161b6c894912d8d1244043e9512b8c4a17c43fe838d0f8d44a68928abea24f0e342f8512595562ae462d8abca2471ebc5525121947228a47d389b6a23f0b9416e86f4a217006423d8c0900ea442a88ec7fb0f51434e8698a76a237441c55f510ba21644660d481a10bd5442e00a910aa22f10041ff8010959305bc0ac45b19592298c54285b1153d445650089f9140602344fa5113826604d40ba80d6a2232a645198a49140236144e3510f94e6281461789caa21b1344263859ca1cf439c04b8c09002a006423d8075221705642f8510983fa279a883c7af156d39de73b8ab6a2032a9439a8aa2a1cf439c00c845d0d5e11ec604847900ee1b5436d9100a1ff43fc50451019f6617c42f483910c1e18f4880820b03d544163448aaaa2030f0410681f121fe44048828c6f154944163e98735220732ec4f3510193ca32ec55150ff93da32ec55550f3a1e629f287eca990c2629fa87dcabd1506184c54e50f9955e122453050f78dfe3dca87aca850c262a7a878c9e9154e2aec7b98a04a1cf439c00c845d08f6302423c807509a2134c87850f38c262a5a878cfb3002a17a42f886370c4e0e3456090ef0f8e035c0f887fd085e10a420581371d1f30bc74750ef94da29c45398c5b14e943b677d89daa1d72a1453e8a8318b62a02747ce8f13922734874cc5b1389439e00c863d21cd16d687490eb137a16d453550eb8b5216bc4e150e994f6299c2e089bea1cf17a4274847aa1cb281c871ca051406316c4ff50e1877201e286fc347069e0d047b050dd967e0cba86dc07921b313c46e150d7833e02ec08450d58d661a4a869c5bf0b5a2a843128a86a1a30f541eb8adca19f085c39c8692a0ff004483f50cd8a32147c34050cb860243261f58446a18f0c3436b826e9f832c841dd86070c0225241f18155088211141b881d496bb086434985351f820ccc19784330926063c5ae50c588ea136c288845a96e315c45b850c38c82190c7b040ff81fe1692860c755174542fe36782f518e522460dc81bb112142f640980449c030da470050658946419285dcc0909b542e63218641021d42de079837ca16b068c1cd8115055e0a4a84ac239068a42542cd8dc4a1670ffc80b50b186761ab2857c15511b542b61b88342a1571d4c6d650a9845a0d12853c3ff0802004a852c22d0685428e1b9909ca05f1b6481750a18c663e8207ec40101fa0d12817c75f205d427e2cd8344a13b100484dc0f70685426627c86f2a12f12a401f509588c60d1466d9061211a00ea849c5c70b8626ea231c40108c542462558d2b07ea0fdc1d75081a0fa4202847cb5b1039423625486aca1170dbc5bf508987c60e52842c23106de1b5c842508796f21f1a842cadf1a6d420e16b87a8a10306a42a582e520ff003c0098928a0fb152c0d482e500210bbe7bf82ef04a141ee3ac875718a541e63a6874f18a541de42a881ca0eb190c08186a10b4941ce27c8f76a0e312a4255906f801e00fa836c17703a541ae009800f00222502189c26f04da0acc18950698eb61f9a833c2b30621419636c86a6a0c708e41ff833ca0c31d7c3b08c52a0bf01442ec8132827b18ac09e505d85aa0c4282dc37117591e563cf8795057d41662f685e9029e415e278807890ff0edc43f50558fd62e52829d05313720d544da505386d60d6450650519392))) (q (q (ReplayFast.packedGroup 6 0x48ae37991eb0ed540963959024a45343e45414cc9a3d63f5c66452279546279452489631401489618a82bea44729241e18a1aa44328fc88c8a4080d329dc2df8a8722321224034521f8c4a17a28ddc18f15b916e68dd85b90b76295290ec10f18a60d0a90dc0bb0075392e7258a3aa4330f3c5125217a1ea2afa90ac18100f13f5e27b8fd6a4270bf415f5211a0964662907c03b007a002a7e3c4f71f8d483651786131455482e504835f14a138de71b8a4ca283194c3bf45a38c4a17b48a085a2a3bb025c8ee863b0bd94826903862b23ba17b2903c4f70c4e17a28ccc6f5135646643b5469b8bda17c431e869aa40b2a0464989c8a40728bc900c7b315352c0e4f08a9d160629128ffc77f05461de28c5ca6b13fa30bc4e145afa3162a1453a85af1399462e8c58a670b7626f28f2c00f029a479280cd01915b921c60b88870a3fb096421f51fb84660d128fcca6f14ce29ac7c78a52a3ef01cc0a68091052147d66f78994a3e7110422283751abd47c689089f0a0ef41dc10051ef949a0f0c50f5145a28a28428e3c58702d2160a898d13113c5259e1d78dc512cd0c5e3698317012e3a7c34d84f108f5460e8c087b1230546f68a79173a2e61ec45438a231b12273a8b9d17314150c5e8de8316816f02dc01d51bd8da630248e385e8a28b0f0c51f43178da6451422e91bd062e18a489487b122990c5e36991bd228a022418b86dd0dbe1344269847b181201d42f880b9227e2ce40ac860f08ba18f431c912b23ae3e4456091ef0fda0c043ef82e304ce0dd48a690e3229f28845428a751ea62732871d14f21c547be56081d721ca04bc8a6914f23db1ecc55b514fa21e453c8dbd1b714d9453e61787b3139136c650c8a1d1442316c50f4317862e451422e84790db2453a18bc6d3237a4514044863d0c721a6c2f880b91b62117423d847912d601d403b84d109a61b647b4876116720c5c0eb8dc5025e0a5c1738239232a43948f68aa9156e27ac77d8abaa3db2b0488791ed14da30bc4e251ed98b629c48b189e6a3d71bcc16f86f8a3d30d3c1b289b4a3cf1ec451851e5a3b601e28f1d1df0e5647863d88a36a3bf1ec451951c78da611ec604807500ee471a8eec0950ed647028edc75d05021bd28ecc153011d475e873879f845a0cf41a283730f3d47563b0822f0d59474e3f385e90a8a1a6a8e8c6db08f14516369914508f6302403a85e90be23a7c379903d1b69473e51283cf141547363a28daca397412c37a51c9850a1be28e3c5f11b6a00547bb51c18292054c8e08078a38b067c0a9834503d2023a85bc345067a42dc01d40b98bd202e42f851c38fe21f7a8e0ce35011d45168a2913e8173068c05c51bf891e163a8decc090bd146ee4df85b7137546be3d88a38a34308e41a2518f953e27342e08a749d1f3a3c518514581121b4c7ca90ab181218fc31e9144a257003c0ac50e7821e314c1a2497b8786291a127c24f0e561c94556424f955e1cd455a408992f646bc04484570df2447c56d83910be606a487340898112147c23e84d1226a093c8d7845508ae25ec2fa845d0d5e463c30091a123761d8c89591b9237a0f9400986370a9946f659083b7080e0b742ce85e3073144ae1fa912b237146ee8d891b9958246ca8dbcc5b14e146ce87790eb231a446455b8b4396862aea8d0d1a11582160c87751a1a34216728b7c3fb0c7a004a3caca19069e27fa127d1af08ae25ec0448b21049e1e3e14386f8849f25ec0448b21076e181c300851f08fa1b6c36a84d309a244d48d7845508ae006422e918f049e0f948c880130a96081c2f983910f1d093e1db91b70d5e1e548d984070032005c1fb81d701ae45bc1be824e8f2b0b7416b82bf03da441434491228f1f1e5415f90830f1e153400951b787f60ff4009863d0ea215328c7c1a9231d46d648d85a2a36744ac20381a50352168a895c3f70b3a18dc008912aa36318e42ce51af8da602228d6d11f050e1bd437c84f70ed546ae0d28c52a3530a1c15f51a7a23224f28d2c5e10de6152c3b551a386ae2cb28c4c01709f24622301c60300f146860d48637023e004c17286aca327025c8c95115a22a28128cfc2e50fb94676560919b841e160c514519983d602428cbce2b1451462e2e385ad137d439e2a5801292f7439c044918b0bc245fc0d486d3003225ec009518ba31602228cacddf1b4a293a841c2e52105464e04c8408a31f025c0d0869b0be5439e044845d18121b4c00b90e70be61abc8c7913ea3230c2c8a1518f8352180459085f50c7218f400982dd05ae1f1415f81ed15821a248c6c58314d9462e60486d3002e462687385f2a23316b42c150e782e606840ac4089a1ce022460486f9072217c26bacd75001d439e04490e72231461e7a691858f6241fa8c1c31f13e1460618f8a08a233302488c917f230225ec2f45181981245128bfc2e50de5458659b91610bd145f600785431fbd45ee2db85ad14a539a67348a08a2f328e48bbc7b1157d3be65098ef913b945d63d88a2a979f29945438c1b156523865e788e0a2e728ac6c489b6a2e3290451e8a49011a29328b7c12f066e04da8b6c20f1475459e3d78a4aa2cb026420151618d36115c049515b994a27c2713ce271401452e511834f141144ae31b8013001e36f2747c9f1194a1a226d8c4c708aa12b23cfc0bb020d133e26785190ae5) (ReplayFast.packedGroup 6 0x48ac23e86d9226f17d4896c45d2339134e7bb80730e8611f406b84d109a61b6c097823d068a46f2881c2871641438e3698226a15318dc31d8012a08f152c3b44db58c4e18ac0094db1a2e2292a6d5c39305a61102626c9e71406458c538425d8766474403c4227844e115c12e85e892d7411c33c425d844e115422b801701121174307825d0be23a7c45f80b91b6a242c0b687c7226e13442698c4d227e18f431c86290fda1f544b58dab0d5a08e48b090e5229a0e7c5278a471496316c5264dab95821b7c8eb90d722c24394097914d21c60e7c5274c4d8fd244fa5a1ca530b9229aa4bdca11189a26f2263c97b1461097611384570be2053c00b80d7117e3a7c30784550032022422e825d0c7a18e431480132156131c3b08f6923aa1ab479f86e3040e0b6c16a823909a2134c23a916123a601e2263d0ab0dba1b7c23a8079076e0bec3e387d5221d097611384570be222fc74f84550032022422e84c700ee11d45a186dd21520e741da912d04b9234637f8725133509760a78f3f0c1e1b8c36e801701ae097431b8013045e1ab439088d12342407406c8dab246a44a2468d129220636c212ec6e30dba183c3268ac10bb248fc118825d11a144b604482270032115422b88bf098e01dc2f8847516861b7485483b508ba183c3718e9f0c4e1894009822f22521e7c3568db10e42440e3d790ef9f16292a854c3930526416e16d82df0d592d0e11384c700ee115c89a88bf1d3e115400c808921521b5c5a1905b0e9e1ab416a87bb0f51416e1da87bb22053f364fb81fd13b52d0e3e3878b1f9a1ab2263c22708ae17c40a788bf1d3e183c22a844b0032022422e86af00f211f414c83b7096a1f1c1c9827f0026149c2a586370c4e2b0489690ef23661ff48948b43098e1a3436c86ad047643ac8fa8be3192a03642c7905b092a462c70b888c96872adc5a18aa8898f1b7c35784c71b6243ac7829002a25b1b54854c76f044e115c45f8e9f0896022422e86af245213fc23a86e122a20e741da9169002645ac326911b225a42a480e80d91b5648d453b8a091f4e273a896c60f158e44b44d6892112d22ae453b8aab14122944550910521a63c743b281f7103a3c0c18f512d958e1ebc5018915149644e450e83cf225a451a8b5c60f0c4a446c89787af14ca2acc7f98a86a2d3183c31b8627158245a4558916b14c545a68b48a65156601a45505151844e48a423a84ff00ee115c45f85f102723a7c00c80890f8e0e4c149809922a2446a91ec7af157d45463fa864d0fee1b848a89003203a03646d5923514ee28245288aa1182e273a91ac7af22ab280c5388a4b1536305c4e451518fea1fdc307844b08ba1abc56391550f5e26b4490896914ee2aac5048a511542441486991511e3a1d940fb881d19a6201a8aac7f714062ae45258a1d079e4552914c22708ae22fc6e3c45d0d5e11f436d8dc6a427475437151d3873a0afa8e8c27f242546de51083cf149d45662e18a58a25f297c5568a812272306a887c27f246a0afa881c013061e3882874c27f0725388629e854b0f5122fe74f8fd723d6004a34ec6ff2451089e113831721d21a74710822724863f5c45f922b0de61f543e348bf81120c5c45f92429c43388418b822721d31a6c28990449c43089c3e3847b0a2636ba34dc5f1071e1be2113c22723a21a6c22e86af1b8f43fc3d78aa52206280a23cc1ed1b8d089e34e86df0d360c5c23c808908ba1abc874860f1c423a7c11387c7072635ec4a2912f0c6e189c56091290ffa30146d884c7849e43ac3e985910f5e0cb43498aac844f0c5c044869d08f21a6c8748e210be2053c00a86dd1d3e035c1da838f073a183c26384d309a21d8c36f845d221e075c8ac91610c6e1684008891b044e351c130912ea2c32b04468515984520cf413081eaa21f005406b860f0c4e189400891d7044e435c1738263222616bc0e988d0a1d348f4926469ba1d20c5c34d815508f20224887863d21560042887c08923a543a618b869b029e055423c80150d3a022422e86df0dba134426984c72362474c307863d0c5200441448393073a3eb40eb80d71582475c468d0d721ca04bc8a7910f236e3e9c87489c888f30c5c8b08e211fbe249c9248317011245847108fdf22b217c40a78093007200ec74f860f0c7218a44a087e90f8e405c1da8479127a035c49a8f5303ae13444685159a2c238847ef9158a49b17a42f68513029e01e2925ca1d079e292a924c7af1251491601d803d068e0d3c1a189348d3b0c5c044869d1ae2394c922828f0022491e0aa839aa48b0c5c35792450db211e2922c45d11a630247ef52438bd2144c23d469d8d3a1b5423c5241956e2a9450189e7143a07f447b523f8a8e152c356523d85060edc1c9515988ba456234ec3170112117423d8479181244cc03a807709a2134c36c8fdf1d3e17a406b820b0d3a456491d90ef0c4e152c3568c7d1af60e741da81d706ee04dc872923d156e3e9c4e4523d8f5e44a291dd12f046a004234ec63d22b244bc34e8966a2b345644965239850607aa91bca1f1d373bec4e948d391a63a6c466523584aa0b9a80ad015143d48ce52483cf1435234609788d0a4630a3c1cd4dc7802244bc6e382d50f5108ce0088233225d32be53f89dd150232bc509522f94de276c5388caf142144be8978010a45b292c50e83cf0831)) (q (ReplayFast.packedGroup 6 0x160c32d850324ee22da472c71101124a0430087f50ae249bc3e3862b0c4e2de48578749207a36d400888cc80df1c4404492810d5e436403789db13c216fc3d88de313aa274447289d716f240e47af8d4307ce3fe60078e7e91cb16fc4b8892f11ca1c44372876f1e3a0d7c81a882111721c3481386870afe02bc0638e3b063e17d41ce90391ebe350c65e8e7e80df4364388808925021b9425a876f0d5e1ec4037898911fa28a44fb8fcd18d60d8c51f8b7920720f041f18b2d142131ae7b98369063a261c6358e8080df3cac38886e50ede16fc5b68de3197201bc7fc85f5116e196c93bc73b24eb14a43484ff98ede49dc5b68ddf13e640d40fe8f031ee522de2fa8b210b0a197432d82991ff101be94192790b7e378c5b687b10dca0da40378f1d116e0f0493a52818e2213c42b686050a4949de3fb9086a4eb27c4870d03910fe438286cc7110d5e18043fa857124de1f1c93d862b0c4e2de485787210e9240f44d587d30d2636d40088e7f0782086485b8934a15f1ea437a82d3056a0c3a6a8c07521b132e68fa89890b7e265245bc7b10fa6499c39d926883f74984370860f24ea49bc0fd88b7041e28ca45bc71124e20a1c1db8f5f1a8642bc1cc41fb8c1e49bc0fd88b7041e275245bc71124e20a1c1db8ffd1ebe350c1cc81551cfd07ee357928324f2183c93786e50ede07ec4c48a6b0c2e186456e88b7041e27dc7e68a291ee63a04938850b05321c3245ac1bb0b9a35443318503204d07ee35792770d5e4a0c93c860f24de12d445a829903f63a042338cb90c26185c30c8ce716b6124c9404cb9841e49c451748b58d5e49e45b6860f24de1c4425a8cb9041e27f451788b524e21c847074f2b8f623caa943c87f164149ee389808924f54a162af866299734a0c93c8b6d0c26185c30c92651972339a941c2170e7a1a4a940c7cb0d2149fe2868684a4fb0a1c03c527b8e2613c42ff8524a4f300dc01a8694a4ef25d41b18eeaa4eb183c93086e124de49cc1078a30a4e71c449388287076e2c147fe88cd1ac63d7c5a1839903420042938cb2120b149be38886010fea15c43e391510cee05dc2eb85ed0bd2065c2788b7903a549b62788524a4d7050c6694cb996b6084a2a6c6af08ba32e42a65269961e02b47188adca4cf401c22852658c323992109c0050426124c34a52639c2e06e433145318a62113a5b8c7fb03a22dc2930c76f0d5e1ebc4d0895d122a2a945568a0313ce3dcc0fe86fd0d12142c538806f14961fdc78182991c2a2c8451a9153876a1f1a781c3630e1a22e441080cf064122d60fe83630d12119c7b98e91206a3c0a037c1fd06c61a247b9850b00de498439d88b507a6401c8a948b586c6206445a90350e1949860fe83630d12119c7b98e91130e3c0e81b8f030641497e06783ab064949762eb925b832e49660b681d2a4af15c42e88676a4ab0194745888908e1424e4f18b171431173e84989bd0b9e294a929ca270b8628a2928ccbd023d493e3d88a28a49b287c4e98e0114194926079803a9f8f3f1c266c5a5099a167a7e3c101020600ec90884f71f8e3242921c2f70efd48e64fa834f141d48d64fb834f142148a60a685eca3a70d8c1b689b2a1130ecc84451d18dde0e628dbd1b7157d46f622d8090a37345f459b4e7d9ec2236c73e91a31cfd469e31e8e1aa3430e542f18f94a33b1d443d4519b87360b9c0aa8010a317447c0d49136a2e313e422d86f30a9248aa8b5cfb3051e07ac27b86f505c61daa8b4c49b08b5458e2f685e9029e13b403c516188fe331a8acc155059645621d8c3b11af648e28acc0090729454633e84d50cf52ba65748092a26f003c73e51358022004c007906b0b6e2352896c60320b1443e1a28934a15b12bc2ce4d43a23e350a301c5ff0c052d0e88f8b42972f247c2d24b438e923052465c01318a62e5a23bc3e32159115e0f7821303c50c5e279801285ff2d0c2df9158844f24d4467892d2346232a044c54d05fe089c28f85f50112117435783171b223e54300847d221a46e222ac01302aa17ca18bc54d044e147c23e86d90c0211dc18b84550c0e0bfc22b85f31672005c0ac8b7b226d11de11386011642153417f851f0bea11743578477181211f43c784d10daa16748dc4dc7842238f2685c59d0ba6342a2a6c22705fe02245718c09044e147c23d82ff0be61804303801708fa134423b85f508ba1abc2a6859d02b22b0404b8dc7245646ca6e3c2270a3e0bfc2a6860108ee11f4268859d0bea11f436d912c8a9b3024113851f08f60bfc2f98b21226a11dc04483b70f1e05546e386df0ec6153400982fb221d371e60482270a3e2c843c78dc6899f1ebc2674db79b6e392a8a3ca6b0ab6294a269c4d31501440e73e8011234e41aa871c67108892d1e4ed821914210dee222844103a20dea269cab7223229c2267c6131501081e1d982871ac6081c18583b3057d0e5e1d9839685ff134c17f86390112089c2f18b21168e438a17fc2270c022b0417f84d30bea117435791b285ff134c17f8089044e178c59090e3099e2d1e854913f15b70edc5a344cf85fe089c3008b210bc6147c2fa808915b50bfe11386011642438c31e863f0fd2133c009875305fd2b6e560845d08fa1b6c165919a89a7438c00c8017044e1784307851f01122b6c5828fc723d636d485480130c7e069c0ce910309a6) (ReplayFast.packedGroup 6 0x84c2fc8c3524be1b6c532846d190207dc2c380c70bd22c1c27192a6a4bf282455589ed21fe07f47be4213957e16fc55c86af15563184504876512d224844d6876f042548b63fa8796a3f301bc55c8a5115562acc55f8969124226b43b786af0bea2c843008a7705322a842df8c611412482c109ce3b1916299436d89ed21fe07f486784672316497c61a8b0f0056222c583889f24c21854109518b8e6e1a44299928aa2731c4489c9293164242b42f28157239224a28a4ca0924163efc18e8a6503fa1b6c4f65139966e248c494828f1ac60e640d0814f04ae4a72856c2870731177630090450f8615bc04490830a4a179c1cd82df05a61ea21c6c38d0bb938a60d48e289b6b1f1c9468b988f2f18043e387971b6a2e62854ced7029e426616e83949b6b180494f478d8e223d7c3c687c70be23a7c34d91eb077a44aa3c6c71109e2421a386c71d07761f1a2eed27b0e2201e43e381710bd90e3638e87c7076e01cc2f68b39055e248c9378f5f0dea12bc3c687490b4a19f433b912b038e1772103c0131e5101be0378207223501be103806f071a448c36d86af0ede183c2d887af16da26845389139225e32046108625054e1c321c6c2072246081c1c6913e99831ebc556470d953625fc3868c8b117217e4410438d80de1b6c1038db50db61dbc35785b1071a1ebc6604f0f88da3c3a660cb6d13422a6c5388c8118420a9c66085f90bee38321c6c7f5251a2e642f687c702aa0e741da9045071a15bc33e8677035a074c0919003158e40f63d7922c9b6b17d4300912305fe1ebc52f8c8b14e133062d887af1f7e29c23cec813253516c63d78a5e840f081c2d891af0e2202246a88cc109e249b47ef879d0f1a449c84c4cc18e22411481c8f5f231516c60378207235e49cc93842078b6201bc1038cc123ce1c440448d511b6a01d403b926d0f1a436a6a8cb210bc21e3a660c6db215a330452e91df12222674372876f0d5e4ac454c8a6f12fe4ab2660c6e50db609043b78cc10f6223c44be9253144e4abc5144cc18d5e42b4388808925620bfc93c91f51aa247e431d929d198245243a4903d215224f2660c07509e233047ef893ca2931bcc27c893d22fa0a348228ffc9aa34ac479586af16da1c44372876f1bc64ab46a887d307824a443c587c70d3613c48704d518e421cec39e8d510e221dbc87086f3035213dc27c929d0ae6452495452ad9f7e30845a885f925594aa60d489f52552235451e90351c5a45f458783f510de2b7450782f918854a46870887f25214ac638887f524f644d682287c6a15b1c442fa8b210bc21e3c95842078b6201bc85686af0db61b943b785b905fe2db48fa87b11e56081c5138a2908da3084640897f2269081e36d8206a5631ec4944ca271f7e28a22d8c7110c1e16c495890f50c021fd493d89230f8e2de494491aea56316c4307871100de1b6c95889230bda17a4278891f25661e2c8e0929d125a02ec2d252b38bd213c42f689230e221f1c5bc81710b4a4a2459c52b18c1e2c848d7927386121c4494983b7254916c603785b10c1e42b693991e692d70e7c1af84168b63183c36d86af215a16c435786db215a183c4b585b921f925ae357860f0dca1b6c3b78b6d0b7225ac95587cb1e562f44533846d190230846f19135a38e4ab24b5ca550c2629622dcc7110db618043fa927b0f8e3d7c10385ed02e201e41578b190f1a1d2433e8197225516c62d385b90b6218043fa927b12d619dc0e681c70f1a15a403c91350502403a856c60f215a1b943b78b6d040e1ec45138a2912fa4abe2368c811f7e30848e3850d255b0a9c70642078e224a4c93883b706120a1c14282071ffa24f2856c5a705fe1804903892321594aae052809f131a122426152a993ea0d7c91c8a3d11cb0f8c47252a78906114a296c5350a5a2c7293dc56f24f54a961438ffd050a24b2951c8af04454a8604984fca53f19f40b685eca53b3d7c94e8010a0e70064839529d8e92472a660c4f908b633046e14285840a0a1415f529b808a131294cc37503a2112294bc4f11f654a560fb8e64a52713e47af8b4308a94a4603a90daa51f1c846234207857e3ff40f6820519022352037c06f040e1c44883528d829e17b2103c06f040e441a945cf1d236f196c5878529113e498210cc6010fea15c433e87c70cee05dc2eb85ed02aa074a103c6e101124a0403782190fee2de43e38f5f16421ec4103421980de27ac5548a4f043228e459ec963140d0866370806f01124a045038b3d043243840d483f51ebe44da59ec06f0dc202249408a0704322cf4870421993d6293c5588a21236e08647a24207840e28e2944d271076e0a1c7fe892d1ac638d459e839902aa237a065c0cb022d42666e8909912592cf61fb83f5226e13dc3a38b3d0ded081e93b820698ff019458788a318fd4a0e39d84910d2131fe56e855f18fd49de1f283e7226d498656e855f0366197a8b4c4f922d143664f88f7313a942be023825091cb0ecc81c41fb8142028c20e406fa4c21b943b7806f133a24444f28aa314de07ec54c85bf1bc628040fe83631ee60c741548f0283f71c4430087f50f8e28041ce8cb080df07ec93086e1096a1dbc357871101124a04037890d133229b44728a970f6228c445b8db5a08a1c443e3878b20723d7c6d78d4324e632f48e584f922fa233245bc5bf0bea)))) (q (q (q (ReplayFast.packedGroup 6 0x307c278904523be313c7389037077e05dc0b8817b0012351c6c781a70baa193281bc2b9056a099a627c72b00960dcc7e087b10baa28945178a0b1456184c7c545a3816e1f0c03486dd0bae36d405b8c8d0dbe012c357808918c641148ef85a3077e07340bd8137025e0dcc06c87b1144a27c46278a0a8b471cac15a82b916da3bb45d78cfb041a11fc13385a306e61ec451289f11456282c941848f079e2d0468b4db5816e323403487c3199247846b6c4f1208902de6468069016e1ff43e386fd15e6057412a91e123be333e03486dd096a1b7c12086af0e561a1c01190271dda1dec3bc9279175e33ec14f82c50a062f34294844d186a2074587885b11162c1c40c885510de088c24980e704020bdc627c3cf1a2d09560a78ccf1dad02de64680690dba1b7c6da8255189e02dc37e8d6d23be3f9e03486dd0bae1b7c0258fc78e561abc3bc854f1f8135b60e680730bae012c82c86270c5635b27e0c6af0e5615345ab428b826a3fac62983f5207102de62781cd00ea175c02586af01121f1c8b89207241235b405b834706e6477c39586910f6211fc5128a0b09b20f3c7c586690662353c2c68a2a816f04d409b8c5301aa02dc14591989adb01d4854903918a62b5c2034c4f95e602248b89207199213c403c92091fce0afc14382810f623d3212ac0690dbe32346da86dd0bae012c35781ed128a09541308fc100e608246278d6c9d2b0d7c1cf831e9adb073409b816f00e61bd437c8d6d0a8a1dac09e862520fa3a547f54fc183da2bcc5828cc91fae403c27887210ed601e46a1911f0532081419e8091158e02bc5b98eed0f6224ec51989f11452282c34390370d12119c6b488069b6b1abc5578a4d140a15346da8fc100ea3f1c37e8687204e07fc8f081cd00e6057448c89a50ca2053c82c81810c4a02fc5418a730b5a11bc78c85849f8f45c47eb87b1241228dc8b58d4322b93f065798cc90f6213c451b8079050e3f9c15f4db5940a1abc0f6894504be30ec3438a370dfa3ff4582801b1dae0a1494b8078991b01a436e86df0d5e2c8430082991b6a3f041db82b523c23f1c1a3837316e6478c6464fc780963f1c13350ff94920d7c5004fc7a3c239c48ef4fc19b6a01a43008b210e320a6430386dd0dbe012c3578ed923c23f047f38285057e3f1c133834706e62dcc646ceed0f6224ec5198a2f144a28a45058693079e35a47c5822119193f1e0348ed916421c6404491710c021b7436f86af041a00f416d823f234a3f1c079900307821a4c87e87d29fcf1c6446c82fb201e1be42a2876a9f831cac8ef4ed996421c6430291ad21c136d6034860116421c6414c86070dbe1abc4a2825504c20ae480786f90e4215142f2876b07320b0488f833d158e2dcc8f087b11dda24ec5198a2f144a282c51483cf1ad23e2c646cbbd24c9318e2b5926c979f1ebc55a4b5d986a2c3c40c889f0e5e15743bc4213842619e24bfc0871d6621d492148d7953216cc53f478b8c4a353a2eec8ab0bf516e63e7833088f32514133445786be26ca10cc6770427132c2ce406f8f6226da034c6af00de2afc55580690c1e084c36d8219061a1fdc53b90d3179e189431b863b20fe09dc51d8aa114ca24844d6876f18421bf422b84ff18c215cc55c87492285115e3d992ac84ef0ed41f291f3072908660378a5104261b6c532824100d2183c5558ab3157e25a449089ad0d5e29dc869846d04322a846408c211e3a25fc1538c35103a205450481f70b0e031c0668fe68433434c307862518362a1a109c06f15562acc55f8969124226b43b786af0dc227b425a82130fee29dc13b8a08842701bc55f80690dc208648b6806f14a22afc03486e104322a844f683690d5e29dc5558ab30a9a24844d6876f141243fc0fe8f730a16084c37284571e060f049334213957e27b4357836924be084a22bd28121c1086625a89ed0c1e2aac55986af0fea1894313862b0ae22824543907f06c6434c22b8d9b14a21bf4182911d210629dc4d58c9b0431115e313862b20fe28243fa86011b36258c37e8a3b0bba1f1a034c06f15562afc03487f714ee16e455085bf08ae1b6c532846d0f1611e43c6913e8f2f1fdc3e3844903962e6223cca77154216fc2fa84788f1729dc3fb83b5191a36d222bc06f157e01a453b8a090fee2aac5598969124226b43b786af0dc227b425a827783fa0d8c6cd86890dfa11bc23382190f1628ec6fe8ed91e0609dc22b478b876a0f8c3e3839316420aac7e04219955627b40fe8ab30d12119c4b48921135a08622dcc0690fee18043cb838d076a44fa23cc58314ed08665118b5d18c501a60378aab00d208641ce8abf141232c44f686af0db6299449089ad0ede29dc89f86e50b722a848a485f725590866034806f1566411438d83b9076e235c5908b3712524a5c0448abf241629445558a7724c22a841dc83b711ae2c8459b8929208a1c6c3fa856f043200242928a6502aa13a423c8c8080d301bc5288aab157e2acc357922d154244e493785ed0bd229dc905916d24c21b6c38889231ebe13c4532891f0f8e11b4034878b0b4a1bd48e08b39209647da937c06f15562afc2fa9148a3f330d45878819113e06cc942514994ee28ec5288a09073e452289cd22d00de2a845288abf156644e48fc920b24c328243578aab15722afc3b28969124226b453b8c610b7e) (ReplayFast.packedGroup 6 0x1bf438b8af302ba29d43d88a39029e42245108685116f1a1c2bf80e91861188e03486df0dba02dc02580890c4613543d88a39076a22dc9368763207213dc93b48b7876a2c8418391712549188e54290f50c462b042c7847f09b2307c8d787639fbe3ecc8b8892c8c472a1487a8a9f0bea2b042c7847f09b2153c471458980d21b7c36e8009016e0dd402585d50c4601a436f86dd001202dc0b78ab1011216242ea88b7157516268b4860516422de418392a5235d05be03486df0dba00242c48a01198202dc54c8aaf06ea102c08586af0ec6169c26a84d10baa29bc87e8a7f0b22233c06c88d70dfa1c5c579815d0396363c05f816f0b0e25644ce87b10d0e28cc2bf908901d2286a46bd26d16f23f5c8ef90391a860f9c46d4763816e2a641ba804b0ec643f453f88d70a9a164406c858f026a11fc0d68af6919f24442fa8b2114de0a645c64763816e0dd402587630c471c5c5798607039604dc09a816f0c451d8e05b8a9906ea012c04491690ec6233c05cc3b516f20ef427885f101722ce409948cf99923f5c27891dd11b6350c8ef476386ea17d43028b2114de2de418385bf050a233c07a8b15026516263b185890e5601a436f86dd001202dc1ba804b0d5e24c45b68eed175e33ec667820d18da1bfc54d8a810c2630c4941848f0fa603645a083c100162872498c0b700961754498872b081609043578cbf0b7e3f1c3858b6d1dda2ebc67d8fc108fe153c2ce877f0c1e0b1417b865b1c2e21ba498ca9b0dfe3f1a3b1c58900d21b7c36e8009016e0dd402586af0ec6169c26a84d10baa2ebc1068c6d0dfa24c45bc860524d924c63578ccf175e08345b68931128131b63958c6d0d0d250693691711fae1f1c3578baf041a33ec93c872b1dda2db41ba840b04823cac4a0807902ba072c6bf8d93128a412c133818302920ba42f6877f0ef6183c2a9870b0fa60b344bf4d9383d61bd412f876b05ca10fa6bfc20904ce0c04216876b21c2364a4a0c72b06ea102c0858299060e0a1413389450dea25043b58491171a184c61882c11c2e46ec3e9493186ea102c08585f516420a6438c8307050a099c4a28b05128224c4667c0c9249d24c65c68930928325047fe9174971b184c6188fa30cba05844cf493192623ff45abc7b1145d1d8e2c480690dbe1b7402587630dfa3f1a311cb850aee17c42f68c090c451d8e3b1858900d21b7c36e8009016e22de02580891992307c70984d88ec7162403486df0dba002405b8375009618145908719060e2ebc7e0820d183e15dc133853f128a1bda2c4c0690dbe1b740048bcf0b122de400e860509e2022433ac5250ac3158491545899232269405b86af0b1219d42d385d521f62a0c2c88691091e12443d880d9146e1a4c1068b4108ee287a33ac589016e2a741ba804b0d5e19d438b8af3039604dc09a816f01b229cc2a68691186211fc54184d9170a15da33ac6af011219d46648c1f16ad19d63028b21060e1a4c348820d08fe099c26c8945183e15dc29f86f68b1302dc54e8a0512c224644d284b50d5e1c8439d873d0b12169c26a84d10baa29cc87d8a83116e378c61887b1146e19d437e8af30d0e409c0ae81ff0afe2c3c0738adc8ceb49b48b886f51fae251481c8d4322d60f9c8ae45898e7a1cec39080b7153a28141ba804b0b1219d457981cb026a03645398c311506325c3e68d17143d19d6357808922e2332437a8fd7183e13c44a284d908fe3f7434a91dd041a412c133801b0602003a2c4c961134a12d42fa8b2114e61c6471a85bf0112162406c8c31150645a407a801a8b1304cc09a80bf035a162432e866308de18646bf40b786ea012c30087f903a2175c5d891511dbe189c3158feb2196314a004c009220e002466080b70f8601a433a87fd016e1b7c36e80090096093c5e790d5041a1ec45c687af049e012c54d8a71146a1d8c2ea8a810c2630c43e980d90782400c9254763a08a33ec23f8089049e1d8c3578fc10a9e307c2b0877f224e3f7c2f885e908b60ba41c7919b22bd2e363028db5208a1bfc51a46758012330403486dd0bae02dc36f8009179e012c7f386ff1f821ec42b59045146902de0048cc10012459c03486df0d5e1b740048bcf016e1ff433a86fd049e012c3bd82e90d0e07b45d7820d04ce0dcc1a38ccf00be3c1c5c683ab02ca40f26dac5f516420a647838db5171b3f1c86a8afd0b4e175401a8023171919d65e787c70bea181459082990cea26744ac8a49153228045568a6f06be1bfc2df8e3b18b62bf4716857e8ceb2f3c0258f070cea36d649f898111ea28fc5228a4b0b7e221c48b85828ceb093c35790d5006a2db433a85a70baa2e363d78a9b14e22a0430988e311ce3c743e983d11d6519d67e38fc10dfe153c2bb853d153629c45c685bf11c62a0205bc009016e330437e806900123f9c5e740b78c0200243e38cc100d21b7c36e8009179e175c300804b19f63f0423f86750cd217b42ce8d8b026e04bc1b990d6801301a436e8009016e46bc58d8c8d8112411430284f1252e49b47ef84cb08b624b205bc069001202dc3fe85a315e6181c627c255235d168e03487c71db246ba05bc601016e2bcc38c91af029e4164313862b226e0efe1468398816f180403486dd0112318c8b89207241244dc6a191ae801302dc3e180690b4636d405b8c8d0dba1b7c0258fd71992)) (q (ReplayFast.packedGroup 6 0x1b4006821315721bfc3918cc7161617743bd816b058a3c5c4c942138ca21abc2d186fd15e605742ee406180122aac5598069157a2afc36e86df0482018455c87230dfe29443288969135a12d43578a7714122bf462d90d50ef207dc23784670ef6331c17685290aba227442d888b1032088c7ea849280c300245288aab156601a455e8abf12d224844d686dd0d5e1b9403086fd15e60574504920b15fa07fc8138a770ec611bc0638065063e0e7c415406194a229dc504920b00c2273c10980cd14760e7c8c04061957a29445598a09241629dc3288aab12d224844d686af0216018451d839f187638bc81a9181018e1d8c2bf8709161e019442588ab0bf644645438f6b144630a46548255830e06fa004c0092246002403486df0dba2aa412a8a9715462a9c39582410d5e19a44e289ff05161a6c43b86fd0e2e2bcc38c8d6723ce057437e877b08160d944aa8999121a053c82c90890c1e28647e58cf912fe0a8414f88f690ef01a436f80090dba095454b866905161a6c04491e70ac345c42b08cc88d3727144ff85f51c2229b2334c00900d22a8c553872b0cd21c6438b869b0fa61ec41e090e114611a6e307927123cd19a603486df0dba00245538aa904aa2a5c145866905162a8c553872b0d361f4c3d883c114620ed46bf90388d37183c49185e90ac2479a334c40b021624342fa8605164229b45bc82990e320c1c14285bf01122e3453e9169119a188c8f3428b8ffa1ec4518816f1db21f1c6b6869a84ab448c12a828a8b471fe4300808918c6421a145c7b1146205bc109c6010112318c10990450cd245c47eb84b284ab2a9c55186010e56012c2eb80b7148e1ec451880610e2e2bcc38c8b1b039a416430786250c4e18ac7c5828b06e62862030c6010112318c8228669207245c47eb92091a86101c7b584b2804f18042e880608013009c8838027001246bc0b7caf30c0e0952004c0090112009c03486df02de168c8d747638d0e15fc34245a38ec613e42d1478b9afe2de22d1c7630ac313c42b04009801201a401386dd0ffa168c64691ae80b3040426685e3017900260138a070012016438c878b150a2bcc0ae86fd0c0219444e689a9123a1abc53a8877149e0ef462748778d0a11bc43b48b7a506206243bc35d019a327c5e28f188f17189493891ae80b3180401380690dba022463191711fae482489b911f21c246ba013c0591982016400480270f162bcc3d88255146517762e3821995fa1a140ff85dc80b31abc03486df0dba12d400480270dfa2d747838bcf049e090445b805915ee17e465f40618c4a086202ccb1500be014c02c80610d0e409c3bd877924f233ec5d781f7058a14a42ae844d113a228c42d888b103221dc111849305ee0d541e68cea96bb1abc03486df0dba12d401386fd04822bcc0ae8b5d180a22de3958b1516da1a1c8138eed0ef61de475f927919f62ebc0fb81ff058a154c0328821089a2224449886108e2124c45b8222980b01a400480270f162bcc8f082559636095258ac72b16da1a1c8138eed0ef233ec0ff850316291776237857f00ca177471d4b5d8d5e2814735897511d22d744fe86870ef638945d7829f179a41da5aec8e912ea12d4357865113ee1a1c813877b0ef233ec237829f162b14a476e478b8bea2c8438c8af6804f002403486dd0d5e009c6028cc10f163c1c5e78b5d08161ebc1278eed16da272454d8a7106ca389458a85f90f623e9c81a8fbc96bb1ff45ae8c45873a1f1a3c5cf070f160e745aec06f1f4e32fa3c5c7c70ff212d45e786510f5e292c4e489a112ba2454538905119f6171c066847f178a1e2c5409283185e31142378cb51c5a1a0c5ae4c05804e00242fa8af795ee3c1a58acca300dd2bde0378ca3197d25062e685c714d501be3d789c8804f022400480690dba009c500894100de477c8229039223e32f47eb88da8427022458a82129283271c2fa8ca314dd009e04480690dba05bc03786af00d21b7436f8009011205bc57b802716f21f1c8b885af0ff22db42b091e10e5633ec5d78ccf1dda3cac67687b1136e28ac46780cd0c2630c4036800d0fa6037416689928ac33f5c5bc903907ce31b2013c02700df13c42b0926c804f009c3fe87c7073a2502013c5af004e0e748228ced0f624482013d27916da45c47eb9209096619a403791e10e5633ec5d78eed041a33b41b2802722e61ec48c38a2b223e326a013c7b10a6628945158a291e9a239c64f8c2f0b1a033416088190a1206d40134669a2e248247eb87c72072350c8d68011237249c401c86670cd2136257bc16f001201a436e86df15ee30146bfc4f1199130160448b1522d21abc8ee8fd718da47843d8872b19da23c449d897d136e28bc51488cf1e9a171c06690d50582447c1068c050b0a161c65a9035141617e43418fcb1ace38fa636cb790f8e40e46a18429023e46b400891b9007235fa58ac7f918c617443e390451dc92bde03486dd02de002410987fd0f8e0e7466484f11283411467687b1136e28a446780cd2305084e044916918c618942e892090bda49641094931983e15dc29f86f291af033c2c248cf93e20d944db4623850e3ff20b7c6010bea00240348ed900de1ec46768a2f1c2228a2004c16f0012441a2c4c2db03d208fa004c16f00d2281c4d489650dbe1b7400480b7153e1abc2c48a850c46) (ReplayFast.packedGroup 6 0x2a945568a9b14e2297c540912f091211b458e865309a51a6e31c897f0d35114638384508f1724a452d4783802e13f21c6c0c300120a841c686290c021e0a1c6c0090542030c2b0878b096a1b6c4cf860f0c721abc3b78b151bbe32e451888f1127628cc51a8a25145e28ac514838d13aa27c47478f1d18c22d8438390cf194216048fc4b15962a1ecc5524b158f66280c52589e715ef07f461d499f80120a845a5878b12fe030c3c18b2105321b6c35785610fba3e5439087530782267c3d98a031496279c4b18aa4933f377c478893b146625f451a8a25145e28ac7a68a2913aa27c47cd818316c2433c7488e3c92ff02e426691a71f2a1d4c8d5478b80120a842b080c30d361e2c30788bf917e44ba494caa3183629f2465c917187522fe3d98a331456306c51348778e421d4c46d8011001e004c8358bd111a91e2e00482a101861e0c2fa878a905729bc5338bd114a51e0e8d387dd1f2a1e0c3a987c71a4a17a465e831709f91e2e3c587b3154a29c47df8a5e8f174a24518469b8c7202e48d38f950ea6154446546698ea617761ff87de8ac3169c56091b10c7231e42cf45518c7206940d085f3099a2e5a061c711018513560e7867c88730dd422343a587f63744048438da1b228c2113d1f702b1030e11380c30db600243a282a1071a469c3ee87df0c7e4a741d287c70dea0abc78f43a59642181418485730f510e3600486290c020e321c2c7450fb90e0e27c88be85431fa4004422781861b6c00491cd0fd21d141fd83fd044e4a7417f80dc844f1d1431487dc8187002437082a101861d143f8806d253a0e0c8398b2f234e1f7c1e083f1044d0e0e3a287f100da4a747868567165e1f7c1e083f10026089a061c0c300110a86004874505420e0c59091cd0dea32f494e8f1e87070a84370808900121fa49408b2122690a86004874500e638d415087e9234e1f743ef863f070617843e382af16310e0e8bf8e87002619940078f4d2076258c46642a180121d147074227801e089a06ec3fd01721f748d3860f22de003c83588db1836235205cc6390fb901b61f9863f0fc501a61fe910b0026003c49e405981ea00ea013c7d9207e17ca004c06900122acc36f82410d5e009c550806d0816016453b8abd15721c8c55586ff157e25a449089ad0b7e221c04d91290ef62c2c233829f05ee0774436886f160e214c70b8e3b04010166036840b0012009c5508aab156601a455e8abf12d224844d686dd096a1b7c12086af0dca282402c86fd15e6057453b868703ee07fc813876308de119c587806510ba21bc446882b01360bdc3bd87810e5a3acc09f8cd301ce0394249855081371cbc34982c50ef501660448009141201b40138aa100d22aac55f8969124226b436e84b50dbe09043578a770b7e01644e780cd06ca026c2b08a3b23020e9c1d28cb51cae07b440991711fae332402484f1023215343b180af01ba24a454391dd2421026e50489cf14ee17d46514059811201b40138009157e01a436e86df00b2158404d878b0f8d026e02c809b22963f5c68c907f223e33fa04dca09147601641ba804b15421abc53b85bf01122aac5598969124226b4717809b0d0e409c3b181ed08ce02dc057918107020e1466980d922e23f5c88989292422175468c8a8716b2288a04dcaa10d5e29dc5048a3b155601641ba804b0b7e022455e87090a9a02fc05c809b16f210e493684d5026d026e54380bf06ea012c55e8ab319923f5c278809b00f2072c096818121ae03dc629911f23ad026e53b8a09018e02fc5508aab206a26b44908e2f186a22542df86e512d20c1c1428383054216040fb809b160d02e61ba804b22d2175405c81370266072c21e80f5167224a42f8828520ad153619082138d06161a02cc3750d5e022455e8ab30c0a2c845bc8299060e0a141098a3b00b2112422081c5223e45c483f8409125213dc079895b251e0d0202ccaa10d5e29dc2df8a090bea38ec085808908162aac4b48921135a0e0c8a585830b0a119c05f80cf00b22a1c5b085a31bc61d8c5878c350c2a15345838add0b77087434945a3933e16422a6c72f0ee23b0c56e4059a2d20164494438394122a8453b85bf1c762aac4b48921135a38bc3b187091ef230d405f82a10d06160a150ca0906ea012c53b8aab12d22484882831d08ce0e0c58381e3041a087c1338a23128a2c1449480f31d96363a109c2870c462c14494406d8012009c5508aab156601a455e8abf0dba1b7c3578a510ffa01b455c86ff0e4628249058c5b15fa43543bc845d03da07dc0ff820d0a9e154c3bd8cc705d20bb423f821314ed0a2e42d88191faa088a109c969124226b425a82410b7e399464389cf0096099c26c83730baa288c7ea8a8680db29445558ab3157a25a44d686af1412482c2a6806d0dfa2bcc0b78afd204e057451d839f230229dc05bc0c70afd01b65048aa1155624844d684b5048201b44e785cd190e29da036c04b14ee2af45598a090dca2a845558969124226b42df806d0f8e0e7466484e3183e13c48228a3b230238bc61d80c7206a15fc3b181f70e1230d444a8b070136114c543847f0baa1362036ca0912d226b42fa8ed91c7628ec7178c3b00c315fc2c1402780122aac5598069157a2afc4b48921135a1b7436f86af0ca2018405b87f9139e009c5048a8706ca16ec53b80cd193e))) (q (q (ReplayFast.packedGroup 6 0x32f409d83c10fda00ac36f824104061b743578327164a0c5c14a8ac110d20b0e3d98aa5156a2ab44d0895d122a2a6c5388a4b15020b0c1af8c3b1f122d841768e33252921a651888f1146628dc4be8a2f145228d413d86ff0eca221c5858e17013607dc45d42958276133407d886901b2040419d8b3900762e7c03985a7052a07ac0f691551b2630ec5268887148d364e5188887146d318e525835514390a765188a33146e28d437f8c5b110e1c8c631829d0dd5341e53f87231505318e0128a31127628cc51b897d145e28a451a8a0b14561bfc23387231ad2026c5858b611cca2d0430a859090db160418f40dd8f6637045258a1d078603723dacdc1236621b43da83c30f662872436d1b3158e370443687b5804a1ed2436c39f10d9315604b91648f6b2934523893f130228fc3da8a4a90db10640fd8c3b063e05843d9886c987f133461f85d51a0e0412592c3ff0fcd21b6552895d016e29c23ebc025146224ec51b897d145228d44f887b5922e221a279c097002e13cc0ac85f28ac327fc6128b2514090b0e501896b149509ee51888f1127628cc51b8a2f145228d44f887230b7e1bfc443809b0b0607dc86a8e3b08ce3152101c02b04061b7a102ce870cca30ec7a642038056002436e82030fd618048a88fa10eb61d745ae85ec840700ac36e80090d5e089c390875b0eba080c3f68cdd0ac231ac3f083c107e604ec4d5800f0022004c62988db1e523d348358f6121be22c4466893d005e220486a8d690442345c81a8e2f01d62d8471e42038012089c3ae875b00561b7412086e50d5e080c2f689230bd204e427886ed0de21f5c56387b510d22b0413d8cbd040a1eec3f042058292054c03c8205011d09ee74382c304f521a62668c6318a51ed63e487b48faf21a44d5800f18a6242c1a287d70f8d21a665e819f2005080e004875d0eb600ac36e86af0bea2c843dc87c10f8a0a642b08c6b0fc20f0409d918910da2b1c6c98b7310d2080a6c9c721146223c449d8a33146e25f45178a291e9a282c2df818321aa087c11086911cca154c299865a90db1f842008edb222e003c3328d931e9921a64b5839f18760ba40f682bf04e61bc47608388844f00243ee87e70f721edc75785ed12462bc465e86f509e247948e5822690ab142493f42c38cca0f0c7b0427b96e603745238a49127e26045068a3f148a29043328203206a0cc45b082c11c2e09ea06ec39f12d6037416183888407291c524893f130228347078a3e81bb2dcc0fd8e071efe080c4ff8a01126627f44fb89f913de378c5b08f9b01ba0cc213dc0eb15b9080e7bf81fb12d60e7c20c831f071205840ef827b10d621a4432882110aa21b410182f90e121a14237846514de251c5338a1116c23cea707ca4124422d841c04e0783f630ec4ff8a01126627dc4fc89ef0d122d842338f209b6b0bb471e4d939876440c46688b1005e220448b893c9aff29341cf8a048f6b28c44788a3312fa28bc51489f1144a1ed42df835f1bc640d4716880c9adb2ad44f38f31149533ae04b80950ecd333e42581be99371fcc7b64c8d8a923ffa63dc0bb1a0e17cc28a85ec98f3127c8d84c6d89ee256a062c0c515b931ae3f0855185ca15442668afb1ffe314a0cdc19b034a04d2062c0c50e161a1c14f877a98c717b40cf84cc8703119c48b834f063a0e046754c4f8ece1f9a61fc4cd23622ce424d8c7a840b08140f58259050930161d38eb2972f0c1c21f419983320cfa5c6c5a71c0e16ba5aec19702da44aa310c1910c412d662748078968f14542f94929968e0cbc50843579df227741ab8a1281870da461d8e151c6638bc0f78e3c8057002401589290186206c58ac3fb2155030e3f487e107f60ff40614929805600244948f952156206a494c02b001228e4494881b23da267e388911e925300241c2869ba3da28e21c2c7e90709095e12b8f5e88a310041ff80c3a34e44da015c009018600ac2288aa50fe21ecc34d8a3088a3002401584510c521fc4916860116f23e847ca856f20911146004802b0fe2114434dc3e9076a468461f87de88a3002401587f10ac21a6c06191a708a224a431f887707e242aa494c7e51f2a0fcc43bc7b31e99134e3d98a2a88a31dbc4d0891514e22a6c2698a3514061b6c6f189e71ee607f470a8f02871b1d4c7b342a1933a4aac4c240dd81d62c42015c00905421a6c1c680c30ede1abc494860f0c7a18fc31485611972037425a86db10ee00ac55189e3148e2a5c53e89ff219e16445b084510bea329c8be889f8022004c466445194da3c744aa890d231a197432d81870a064062015c76f0c52158430788771bbe18fc31e802b0bea329c8be8e870022004c73f81fd127a3df4469402b997211445f5802b12b228045378a491532236c3b28c6105824a2c2c7402b9bbe2fac65c9279133e31842c88fa322322d8473d846715ca197432d8161030e157c015889f13a21d94587499f947e29ac4fb8fcd13b6197432d87651d0206e4281925488a329fc5338a7b1202252c52089dd18c23c748678451231647e243bccb9154a2ab450189151496279c0fe8c6a81bb1abc00482a1125218a42b0863f0c7a1a6c1c68877194e1f7c00880dc92530e3415089290db600247ca83c107f60fe41fe91a7001e39f24bfd1c71e3124a600482a10d360e343578f9507fa469c43b87dc89a7) (ReplayFast.packedGroup 6 0x3c4a86ec33101d603a486e4e559eae3952643c35d190d44e60fd92688b4716a42d14c7f9bde31fa895c6c517a1245e01289169933174464c4277860209da86fc10f21bd33364a28ccca24f16a4114409b8d62026a685c4a91a1536ae1f28daaa24306848e24891803e224284ac761212944163678c72a16b025485a49a38c82268a793c5a91e4d440e303928c8aaf1b142ab4c178b82305a7f1c6391fc52ff63fd8bfca0571b54815510186be12fa3c6c7f70f190e963ae83a4a1fb18d464d4e578d1a395a87ac14f23ed436638e9190a19f462449150cb86de432a723c2391c8d36de1bf8db68e1b1fdc38645318c523e82280c5010a61343e04c8d0e889f140422750818fb642027c1c1971f0505fe15e817e91971ecc55b87b111962afa83ecb0f186a2b742dd8b069c631ecc3d88ab7070a2afa56cc37515b135d661a8e3d160e18548df44739d7e11ca5b1c77f0cae10725aec29f054e314432b878096570f1c718492d98760d7c71986b9073e0c7c06780c7129626344809073097729f435c90350ec607dc3848e3d186a1cb425d8b0689e7033c2fc8fa281e72d8c560806114ea2a7c5038a4f22ee3f044e691ed01e641f4114c0cf0bf21612079ca07068e3b4c56789eb009608a427980f3067e0d0420083ff023e35d43ad8b2a89e724b449184f90c0e2c842f980dd15e6035c27991db16ba363a114c8b304520ffc18950898c2a06cc32e45bb8e5e16ea83ec6e5016f2aec1cf8a75150a2ac44d48965123a2b0c55480b7018e0c7a839c72f0d561a4a05bc39f063e0c740ff81f7016e41cc3848762a0e730d444a8b07091e40f282bc72d15b940f6229858f0c22139a802cabb135225945618aa90dfe1d8a7ffcf891c7937060638de3206a07dc05b900496c72b043b78dc1070a2d8c5198a39145228bc5158a2513e228ec309835f1862163c78e84911c5624ec4be88f10dca28c472ccfff206a00040738e3c9c570f4439e87d296c737041c2876f158245dc715903d16c6396281ec7b114a12d8e73686e5073e0d7c5b1831f1c5e031c3d88ab312d226b47ff8aaa9b832b046e088f112fa28cc51c8a29127628bc5158a25146a27c41af87af147640f45058e2d1faa4146518904d8d66378c81a8b61186a2064824c739207f0884349503d8fd22d2c3ee8fed0ea610047a64dc1a03248046e090378f66292a6e0cdc123da2b041cf835f063e38b4063903720771ecc540503796c61dbc77087b3155a26847ff8aa488a31fa42288feca0331ecc5384fff8d66378c7fad0351c1a1d8a7f3caa315322abc5568fcb14b937ce0718c308b6b16d454189cb21f637ca7eeca45149628f47e5c6ff13353f1e3d68d770ae53f061cf8efe9f2b47ac48186f89ecf31543f34f6393720f0c4da4f2988fe153c26b4f1f83da3fd21a9c3c306a53c5e51f89bd228a2844533835386a62cc2781c40120d50a56007801319220a5403a85151ec53be66c5812c9dcb29f44fc89dd1df62a0276cc9ff0dfe280a765c9ff13a234d44f94ec394e22a046188a9a9d8341346894e8f801e2332740c46d14c139fe170823e9cfb1cac5e84e6594e627a45538a1f13962d4c5024e57849e1c8c55c4e3580224572713c46d14c917fe27885ff0bd1384e88f8404913f003c44f4e0fa44e28ca703c7b1144d31ae7138a08987f440455548cb91963ed25d0c5ad14e52b8e3ee8ae30fc12e7e5a5913680db33ac036434b8696281a571cc8d174103762f48fe10be5018606e80610d35089e3d98a3880c3018411380dd0012232e3ad875d226e15461f98fae80c30374030869a899b248c8ec85ec80c30374527822700121d743ad9137140e1334558802b15761b7c5428a39149e281c1cf875d0eb644dc0c18721135224743578061124617b465e8153033e24b40ed900314422b3c1e187d70aa2264c348455185da105a030ca851472293c503839f155226a44b285f50c0229d4560855114422b3c1e187d700c115463ae875b226e100457144cd844e00ac36e80dd147200242a884cd01f2415408189cd153e288445dc3c31b0921a606780b6844f037451c822723d9216642c82008faf03a419840618b0a02a4067806084070fc41f9913681bb00ac0048203027603723dac7b315691e7e5018c3b14950e063d989e6853b28bc51489f1144a305c4db42958a8a13f213dca811662272209dcfa10c021fac13d40dd80561b7410180090d5e0a5406e87ed18d62b0409d827b8bd215145d087e082771fb466e85f523661f5c3f08ba10276149c3d98025154a2ab44d0895d14e22a041c08a1c81bb00ac101829519d61b7c12086dd0d5e09ec3cf85ed0bd204e4271854511762b0456380dd05391e7e13d802b04060a5467586dd00121abc2fa86050c0e1e7c56091b30f6a1f5a3cfcc8d187d09ee0158203052a33ac36f82410dba002413d85ed0bd215145d087670f3e17a42f683270d5e133407d80d9167201d427e849b2362169c8aa87b310d227c213dc327052a00ac36f82410dba080c00486af0bea2e7c56091b304f61ecc0128aa5134225745018a711196292a5cfc7b918d50b0e54e8a73149a281460b89ca852b00ac36e820300121abc3ee87e70fda1ee41e0813b197a17b42f484e3052a315445d8ac105860a7245dc4cd167202ec03a900b093613f214ac0090fba1ee42f485ed0fce)) (q (ReplayFast.packedGroup 6 0x2daa243c55b23fe117c86a8e250d220b1461a848710314bee53d86b5152d40265518a5b201229f297cca8114be1ad455252f78d661afc52d52f5854224444ac8a5d155a29fc54c8aaf1546156c37f8cc31d4a3bbc3c0866110aa1c9c8dec1b31dd10a2631e863f05120fec84c8157072a0e4c2f391bd05254bce184827105761e9a144c0110512442c1c952f194c62a1455b8abb011a2ac2977c3f3075d484e9099272a5db1b3c52d52d1812e4b42975c6c51551094e183843f04a60afa7a7c0970342100465585f3003211647a752e9802e116434f85f105ce05640398296a5cf1d847ba52e593d63bec50352e394c62a1454f8cb315754b8631e863f075d2b9e5738012a5bf29345228c7314794b764fe8a0518e627d2665c1c519954b6e5548a5b152e42fc4f152d985ea31cc5318f7313e94b5e5548a5b19862a5a96ac0dd09fa32ac03a8b38a58b18f431f92c4a5a706ec4e252d18fce068465585f308b21a8a7b3c75f1ecd0c4e118831287b30f641a252cf8c7a18fc00952cd801e004c01c52cb801e004c00d52c98c7a2e92963c7591ee94b162569272a58713e464852c1945628a45058f53136d49969328a3ea57f1d6437d52bd865e287a165c15507fa0b2a95dc019002212b43b08dc4a57327640fe89f4846b0044885876104694ade3b08091093a1a8a95ac3fb1905147e3af84a70d450b2e04a82ca88fb147c23e52b385560a4a958c58f14254abe94f8bc0a55b151c2a586a2a557369453852a98b1e2a0a84bc64d212e49ca165c2cb07354a9e16c82d50d494a9653b8abd15722aac6058a64a53f0b6c16f86a4a52f27fc94aca7d143220cc4e2436186c22812949cee515050d865398aa713960d844f45247a48e29ca948c46d14aa327c4dd497b92f6299a947c15519554a3614387150de92d1e0ab8b47166d4a2e2458b06a51313dc3ab8b1299b31814590904505060e625a3cb4719b14a16939811f15f61a92940c03d007e1aa26d2ca9b1b4a2ad2573c4a715cd49fe009801124a949ee04c8097062e17a2923c72514e1369652f8c75154908d6352823503d2491c8164c4d94963694626527793fa278477d8a969337285c507899b143149ce35489ab0d4549be2a285410d4549a635285490d51458e46f9163080d499e27685248d7b1af46475265948228347a989b8989b3134552526385760822930d0e900f1458e16b87aa84ff2cdc144827f22c6024222ac095012e11528d2c30507d6469292fc91512ba26845885259921a25544cc8b10a4ab00fc01d85a4a4870d3465a5237860608b41375099a1320e62916c7ad0f460b641875227941a26e44eb8a4716a627ca910c20d03da09aa90cd21914a617044dd52198b7a172c4de51bb8b3a167c48f91baa423137c26e85190aed37d61988df5243148265178a6b148a270c7e089fca3c7478c3d891cf0fa5480654b8a9d14b2302c54d51f7947e31644fb4cab8be632ac2f651f38dfe454469a89d8a3cb24444ce8a991492271c5008c878b82321a60cc3f51831477e4f792371439477650e8a191436285c50f9151141d3f765268fdd148d476e76c8a04a3b3286450e86ff143d47165598aab15422af45329151157147064f78a0d142e305c4da51bfa3321ebc92551bb923617ca105c2b9041546b61fa83129fbf1efc82284f11fbd46ae01d803d06814696223844102ee07528d0c7af1555192632486f2a337448c5555199849e1f4a22fc6bb08bd464674584949a37043c6298d1b1ec1009e01386fa85970b2c149518d87960bb420e51898ab646228c5c84702854626774877e9023123c34841f9902230d402381f904a1461e31f83fd0fc1460e2fc81b70cb946063bf82ed22fa186430b8add24c63ba28bed17d0cc145fe0d98660a2fb1f4c208877e97d306ec5f45177879e0d2486e4b1f85da1dea1d2c3a502ae2c7a747c3fb22160ff40098e8ea2e70fec1fe866488ab13e422a43a58eba0a341d284f90df50e461c886f685171ac4348869308e21244145888280d30fec03444718d622f443488e25091e11c2763c5a90d62163c2488f271c56239c40c8ec7186945c67c48c34a2df21a418e4c0d816e281a101c27104da0b5411f40f396822c2a05bc0f3147202dc3149176816f28e407980b722ee18f440d82030fda1ecc6068ab6a2d73f547a2858f043e264a1adc373214902de53a8a9f150a28e452780f322ee45ac3078f5110362b043d980b7068e0d6c56789eb07fe30628b5c81b0f662adc8b4c99f21553bfe5238eff1389459651a915f1e9932de3d58cb70f49457e1f88c0c9abb003c0098d5ca2a31c8c7e5512b801e004c00888d49c633d2c60989c89abb004449e48cb9c761d8a079c0f3119628e2079caa901e6180451c8a4f073e2a1453a8ab11c622aec1138ab7235e2afc29887eb0e421d743ad912b226e298c3be8eff13991df62eb81c70cf514de29b852b0ef92ee62eb85711ab903ce51c88cb01e515b62b68bb891af378c79e8b0f1c2e235a79ec70b1e7903ce5588a85147203cc5318489153e29d48a88abb22af31d455451519c6228e248bc5ad122d408637f90209a23170c68850df98a6437a666cccd0411125e2e5849691230284448509587fe425285ac1a92169452635e91569caf1dbc72b4ba78eaa02e46e58ba70fba190c08f86ad075e0b7437d911f0a2e) (ReplayFast.packedGroup 6 0x32e49008db10f164bd48978b6d1eaa163c64a8f1d18c22d8487c848f0dfe1c8c5858c8f0ef62f345a082f3109138e655b8abb1552302c53a4dfd8f66289244dc55b090a31cc8de866082131ecc51740c38c722b040618109156e2a7c5038a4f181a2b0c1bf8a750c1e18e45428f51058214bc2c74883891e12441a48f2f043e3f54441899308e638e2297cabb15521bfc558872313522474802876518c200040328821113621ac13c852e821318e40618109096a183c56d4dfb89223d447ea80e913262b740f181f31b8b385c5878dc19f3a196a6ddcaad1b331ecc5194c7fa03228a2612c82d1046021c844818f0bee45c256dcac105822b0c45f82fb12170a2465c890b14e224544ae8a9b1502292c5528aad146a1e7c279835f073e370418f490b997207e4485897b8f6628c2485c6ff110e316c77d87651eae242c4a58a2b148221a474a490b83ee3b8464a8917240608a43d98e170afe28cc42e80e904462c2a45fccb905820fec2b08a7312c2246454e8a83156a29345028aa7155e4aa42798de30b222d841af8765236e31fc06c8c35046a272c40c89e906b63f5450f456199721a744fb8a03126623a44fe8c251db227cc50089ff13f215843498e2510221a4478e8491192a0bcc7748bcd186a039c583469d86fe32e43e4869d14e2245454d8a81154a13cc366cf3d1bc60e2a34eccb903f212dc4868a7d1546163c64a8b0b0922123c06c8b41041a0d1450c44b78dfe316c3b28c611eae119c24b8a7f14f6341c5208cc71dde3c742a98c351116124a24bc88703ee1bfc7ab8c610eca316c1bf8ee10b1e32544348ae509e615fc61a80e710ca225471f82790e4e14ba0fcc94714d6299c51f8a6d14de1bfc6cd888718b61c8c0fb828a818707e434d81f9021218e406182fb956a1ecc51b40c38c1e2b0465c87610d3a1b3406182899d8a280a061c2c1018624544ae8a8114962a9451a879f09e6163c1af839f03ee07fc6f18c35161e38cc18f8add018e4a2a061c2c11eea377c144890d12aa29f45188a4713c63d447198dfd01863acc3938f308513221c3d98ca483f304240fc8ab71576281c5548efb0ec23dd44f541f987f6042431f863d03f21abc25b41f98ec2042425a863915820b043078cb903f229cc4b08919153a2ad45268a05154e4aa46f1822906be1d9423f91b7046a0b9c4f441f98c1e18e45608cb90ec2042417d869d0d9a07e45408a4b14062a942c7847f0512279c173c6d91e810a261af823583fa32842c0868883f3183c31c869d0bf20fec3b0863f0c7a07e411a92b7015e2f0416d86a708fe0a242c790ea8513163c24b41f98c1e18e434e85f90bee1d8425a86d90512377c8758c5b17d616442c7895513fe278c898858701b211fc79a81f9017e031c173815701790b9e6e288d30d5a112c1068b0703de092a144c3fb0ec21f7c22e83fb0f760b9c6c684cb05111b3653d82a10db208bc6cc858e8d3b1d8453889f714da3bec7ba89da85f70fec084863f0c7a0bec25bc235255e4ada24bc94b13f229f41b0c57f110d0bee084876107f61f7c31c8ac12366117430786d90542196c2a782e795b61edc98f42a1a4ee2a6a084c6391582183c1508109117e3032084c6390c1e04242fa92e304ca1abc97386cc84cb2b048d992011972196c6fd815905f60b9c13242fb94c212dc95442e78dfe4b5a132c2b1198609944fa42b194c20a5e6108aa684cb4b5c6618df10d0e245c52a4159a28e29ca084c2a1021209943ec863d0c7218fc90984ad08b2005c2f88159121634c43e341098c724b9c028863f0ec20a842ec8ac10c1e1a9496286a3041a08e400b847f02120ddc8898361189a0ac424b42658c7a18e431f92bb0ec20a842ec8dbb1582183c371822f052e0224356847f095a4ba422c926705f6098c13285f100f2418c0b6869d1fd60ac695592950dfe4aa214bc6e3045e1d8430786fd1a623cfc34e82e705620a5a34ec6e30d5e1764174826304ca418c7f5914f158e4b7c94a92c125ba1a141cf8f17063e160494842a1858218e430783fb12f61c843b082df06fe2b041c9839d208a4bc45618fe709fe48041508db1222a4be434990090d220d7c7aa88af16da1d9478e8c3510ca225413c869d0a5f1bac297868492f70fec3ef8adb12f642a256dcb210bc62b6a854d31d0c7236ec1fd8ac10c1e179c3db90a925e22b0c292845d21d636c4897878b25ea3d5462d85ab14c125ee98d83fb0fbe4a7c3dd8392892f25ec5318a9f149e125c4e6497ba32a25ec93292db18164ae4443531b87f61f7c6dd931b01124c7e85485250bce4c763dd90989eab299c5398a531eaa29ba900d20114d542a682290a8a6370fec3db87dea633025404c92851b214c5e2d98660a62b046c4b648fb91f61112989d3090be54c461fe87e6a61f012c1354b558e962d528fdc3ff23f54c361b9804b246d3bae4ba8eeb12e13cce0258f32a6171b2c4f45295a52a27fa1bcc37904d147a65678ac7140d33d68f48cf513654c262a084591955360e1ba8d829b1b0fec874427f84fe3632983cf210e4620420d8c1b11d6514be297844ea60b00447a693038f66249a980c5090a06196a7bac6d91ee94bfe24e845aa52b28642639294a4c3281436189fe809b1b7c02684daa15342a49304e758e462c2c3bd829f1ce9054e0a985f2a5fb248c2f684af033e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44ac0f9c6d909b507be0878011001e00fc6ae8b550e9644ac816889f08da1abc36b88d2805b18fc31e863920d63d846ae860f0b520d5464a80eb1e3a4b3c0078011021e00fc4b78927116200bc0168721113e1b0c37f8c611dde1dec2a982f31ca900b67b08c9501d240b4357889f110e302c6308c5b22563a2c36c802d1ff1030e01987fe805700ac06181798fda457a070ca670abe28a2061c02b22d20b6c56180c300560e9431c82db181a2b04160860f19720e1c19383ff02f212ec5228a41127e23d452489f30b1e3254248847f01b247ec7aa8df901c22b743ff8993194632d40f98e1681c3325406c84f30b1e12442d588f5127e0b040c380e11d3226e41ad89d71c2a2c3c6ba881303de393a25dc02b070e183c1d28639181a32e41608b01006e2c0c53f890114f612ec5414b0388fe00dc1ff832719720e941608b89192a03648fd8b03184a12446fc8f55193a28146bf8e331f4e1ffa7aac347214a377a64ecf1d064e0b0464e8e331ea9327656e87ff193a06ec2fb8e171dd20e8420f4f5581b206cc1e380e10cc210744d987770eea0d6c7654df9815e39ec048858708ba257a612cc9501b200dc19382c1155e43fc500839f1f8238cc18f89c71cf60d6c3ff89e50aa614d47984b03992a036401b832719720b0454c89fd09220d7c1cf9209063e3e9c1ad8e7b1606061c3ff4b0199724aa42c78a7f1202252c53d84bb93f23c741af839f187638cc18f80c7097505e6015863915820b6c061860f074a303465c86e505821f2451788f1127628945198a2b02f227c42c88f1d09220d7c61243878c1e00ac1d28639181a32e437282c10f922cf46fc80371eaa291452088f5141a292464a8c9301d203ac248848f13262d0456e8a0d11ea2b1c4f990dd09e60e1c4c781e31d322c027aacdf90f92183c31c82c100561b941d28c0d19722cf47aa891915062abc50f91ef0922123c1aa90dc9eab1f243078639058200ac37283a5181a32e459e8f5514fe29ec496c92d13f13d5601b87c90c1e18e4160802b0dca0e946068cb9167a2e247a08f551ebb12442478f3b192a2b1c4f7839f1f4e0c7c7198e7b0ffd3d563078f1d192a2e241608a1b06aa0f0c19780e901d62804755c037073e3e2475588af1f1a38f27a0c0371532285c248848f1e7537e63e4860f0c720b0401586e5074a303465c8b3d2552163c9588a7f1202252c53d8a4106aa0f0c1978f1d043e27e41e183551c663e2471e872d0d212cf649d8a331456282c2c78591092203ac68140c380560e9431c82db181a2b045358a6f0c1e0b0431c8a67074a28a451f80c3131223f44fb835f073e30ec18f8e331cf6264c0fb8a6c8abf28fc4c488fd142245141aa832f0662087c07480eb1326163a16dc2db22d200aa16dc2db0c722aec01583a51472293c560855f155237e459e89ea9bf300ac11c875d0d5a11fc53a8df9153d157e31c83a51472183c2af4df9a58e1b646d4caa918ea298a2afca851442163c1e1847f12de47541068df913d50b6e2af802b0c722b043ae83a50c1e0b6c5268a37255211fc4b78e97041a47bc50f835525790b6e015863915821d741d2860f05b60ffc170896f08fe163c0bc92b114f63d0452042db805618e4560875d074a372c16d8a7b148228ac7a08a13047236a43564f418c720d541e1832f041a25bc6d4c6a508fe29f463a8a550f071b643c142db80561d74307858f08fe25bc16d8af78f6e1bd2400c9d522b63d722afc02b074a28a4400847f0abd200651f875d12de3a5c1068a11228a19ce1aa832e8abf18e4560863901873cdc533402b805618e406186730abe3032339c6390ce62a04015855f09a519ce01583f10ce61d4c8e146738056157c17d802b0186183c1608639158211c45618c9501b219cc65c858f1dc22e2457b8a9b155a2a9450e8b611bc607d42fc88010b092bde01580c301b219cc2af8ac30c722b0407946738fda0fc431f863d202d03ce3d98a33091e03ca2afc7ed07e20ed41c982df0fbd11c6205838194d629c45398a6f159605d63918a6d0dfe221c62d877b161611c414f82430ce60bda061cf690057030c31c8175005636a457b8c0d0abe299c5158a4114fe1d4c3f485dd13f2284c1cf83c31f4e468c4df8381009630ec7a283032441157e0ba863915ee30340618ac10ea60b0430787e918fe17742af89151342292c5568a351406287464a83c301d245aa2afc60f018618e4560817515ee30343f48c7f1b5212d43b7863f0c7a32e46cc81091bfa163c2478491192a03647708b890582157c4f88f3b216627ba2afcf1d0f6628c43598c610eca019458788a315ba157c8bf4e95a5ee29743648aa29b53030c0ba802b0ea618f43f48cb705ae42aa58ac7b314512bde58a80c282eb030c31f8175205642aa3c1ca8513f22bdc4ee41799582163c515417581863a5458a817507fe42aa0bacec51e820ddc0ba87b3189905d602886390bb218fc31e8feb03ae05b40ba807502f2417c2f887831b513d0651c8a311e5f289c8ad8c809d8b29d451f8a2914da27dc57b89da9d2b1b5c9734db1981628c242cd1511e3a331c7778e250dfe119c2a9877b09260bcc84741f5891e03ac074907d13261c2c0fa868681e728cc5058b6101e521265358a71147e29cc5378a6d0dfe221c62d8723161611c4647877b179a222417988588f17) (q (ReplayFast.packedGroup 6 0x1f544d28aaf146e287c1aa84b905360e1c2c747d58f920b042c58ac105b603840838c0d158600ac046875d164a1b943ea429b8c220f0c79d80030535215e233903c87432e241d08adc8c433b845c48a99132a28bc7a0858f1fb62d8431047d597121d0442b88890faa02844ba8979185225f23eac6110c2a102c5638ee11712021c56e882311a627fc3ea89ee91a72b747178c3b11ae2d7450c8e3d043e12e2444cee10816162c8fa858f1eba2cf242bc40b158e3b845c48995145e2a5c4fe8a171e8238bc1e1869104321dcc4b5474188162b1c4ce8a991466286c50083c309723f5471787d705363aac2c7408d820e0bec16d858b01c2041c606840b1b76023454d8aa5183a1d023eac3c30fa91d062c58ac115862d847708b89058222fc56d408d81c2162c16d8107181a102c6dd81090b162b0456187231dda02345b08ee117120b0456d861515ba1ecc51888d713e1041e07082db0b162b0416083a5020e2a7c55b8a070a5f2aec4d48965123a2b0c554852f0c2a184442b452f86fe163c56182290a5d11ce30a880f15ba222423991190ca647fc70b44719d464622083c0e107f60e94205858b05b62b04160809501322b0c5c48ee10e821c844d582df178211c429b8b610d2211fc45f8ae51092022c1a2839b020e475c09381250dbe484487c91f3201122fe4d08a9b156a2a94501861510af235c56e484988162b1c5c48ee10a6e1a4c5e8869116c22b9430a8849134a287c553863d1409212630a840b158e3b845c48eed010e2b7442b88491432235c4f748499dda16347708b89229235a43c5888313fd1e2e44388d716ba080229bc99d155a2a8c63085368e830fec34ec02b0fcd18f6279904c8a6f2ab454c8aa314021854308876509e62c42238c58b05821e2c25a88be81c30b6c1608a7514d629bc0708a3f07e205e48558a71159605d453940e1805603841c0c75316910bbe4088f3a81c329d416d8acb05de28a40158061081629ac070861113120b044a3861519ce205453788fd0b162b0404c8a6d05161d745928a111e2e45141aa895706a63cec49480450896319c2598a53009630b4178cc1f21750bbe16082db00560e941fd82f1051509fe13f8d8d16410a2e5378a7114e61c8c53a8acb081629ac4a3898914da212444386ff1df607dc145902681c329d416d82c101c228fc1f88179215611c2070c2ef05b629bc53a858b15820b04015840b01c22c943ae8c7e85df29d416d82c100560e941fd82f107020b6c01583fb05e20e94160840b05dd0e1e24784911f890bbe53a858b15820bba178c7530fd21f8a177ca6f14da1acc2c5878b14e6212425a869c85b7162c56082c1012a026401587c90d1a320c95a876119fa3da417082dd05b618fc1778a47148a260449f88f5144a293c52686c31bc60e1c23f84ad0b1e1854308808715ba23043d9874114964c6437a900f0db21bf40ae89d70ef60bc4587438792de40da177c58b0ec200ac64182e1012a4ad431f82db05ba1f7467e8ac1070e14dc1778a391576234c31e91ec91a7184430a82c112ca26a456e80990b161d8455483ff14420f0404a809125763dd44f5835112ca24743eacde307410bbe308861507fe0f047b482c105de02bc14d8a1f141624dc476897914322b746f18ac707433e6c40d429b8c2218541aa8b891dc23e6c0fd881f15ba206442381410faa0cbc14d8353106e30d214dc3a1082e0a6c1c44837903e20dc03185f70b0a397c06881dd1875206e0fd8ee9161e0e8420b47d5946e28c43618de3161e2d74385868685df02642c5876105c20ffc1e0868d0582025404886ad250a076c95d847f0d5e12d47ba8fdb006624241778a0b12f228649268add1bc63e641d08b0e85df00cc1aa80e901c63e6c0fd808715ba339c4308815008e0cbc11282ef1c2e397a31fc01709761ab229bc58b00562b0464182e10ec233dc35643878b1600ac64183ff05ba0b841e087610fba33f495a8ac1153e285c54e8355066203ac1c3847f0b1e14dc0848a9b0c7b1bd431cd00f0f7a48a229bc02b256a320c1708387132a254416e87610d1a0b0404a80990f924a1435784bb095a04247ba8a9b13c21bd417a86fd0a6e315c3bd44bb88b232421c3c7610d590b6e2c5802b19060ffc16e82e107823da467e8761256a1a3456082c10f9229d44c4894714d628a45398a3f14220d5453686c305b60e1c30a861119ce021c1978b6511822f341128d350f661d021c3c58f08fe25bc80c42db8dfa1bfc6a2402d85ea42ba015c02b0c7a18fc01688db10360044967800f11622204017820718a6043c31c906b1aba183c16d83271a363d34743835b0cca0fbc1a2435b8b523d441af839f16563e9c18f8c950b1e031c24887ff01da0f1441d8f891b890b6e31e863f1aba18e483585a900224b3c00788b1110200bc3078f6105b63a1c1a78229192a03a4075889f0d66378c8268ff485b718f431f8d5d0c7241ac2d48011259e003c4588881005e183c64a858f113e3a1c11481ef81d2124424780eb167e1ae42d48de303ea1cbc349402d805618f431f8207005a18fc31e8c5325c21f543ed9016805b4b3c31f863d001e0044087803f12de249c43b863f0c7a4b3c0078011021e00fc4b78927103600e40f7801b005a19943f683e9113e3a1c3ef86c30dfe1c843bc8f7318b63f2c2a78ff908ba) (ReplayFast.packedGroup 6 0x28744f38a031f363f541d489830866497a18acac719fa0c544438c5b03da11742308b3702ae17d42c280bf017a03641988a13126e245c4f7446189422ba435681e90fba1edc3dc87bb057e17a476b8b5886c30ff4885800f00263a1c7fc8efb124d0c5e04686d90b3109fe53a8d5d14e228fc5398a1114da221c4fb8fcd1e8a083481740518c7e0ff40158cfd011a0144390875f04cb003c13f405184ca18fc1fe83c1005633f4560808d17823f740288a9d15762a9c5308a05158e11b43648c812366161c0fe81ff063617dc20c865911221312028c26515d625440158cfd04ca1f54046863f07820ff47ee8ac124023bb46f88051113e29f4552890d14b627fc293910101e611c2028c02b19fa2544560808d0c7e0f041fe8bc1240237c456380510dc6099418b80af166e0d842fa91b2862f0ff40158cfd011a11f413f426584ca18fc1fe83c1005633f40468bc1062e01460158cfd00a20dde71c8a6280a32544046802b19fa18fc1e083fd178240b43da81d70bb22b049008df108c201441bb8feb0a3d1ed60a7860724de17aa28fc951189a489c94b86ff18164b644ec446192a22b1c1fe902d0a3e0f0467e8c2508c2024c2f685f3261202bc2fa86a7236608341b08a19148e3d144ff4461845649a2132c02b19fa18fc1fe83c1011a2f04132831795762ad437382b084cb02340158cfd0c7e0f041fe86af17821b8c5608c250bda17cc66c85f51642181418b91b3053213f4950802508c21ed429380af158e09946f8836114fa26645528a4714b63e6c30a872908d22c421b0c46d14be28f44c289f51f360d82612c3fd02ae11f4612913688fb1f7423e809304561ab42a08c2d8f7217a223ed27b08fa2b9a612c3fd2216004c747912b1882249a5e0ca7511fa26244a38a6b14ce35745388a3f14e628445368a5313ee149c37f8c5b220244142358fd51dd12d765a68abb26162a9a5a6cda71e1227aa575ca9f156e298c566cfcb155118fe31f802b0fce1d7c5a38cfd011a45640f949ab9db23b2a0f9c75f0e4244dc3328b4d0026004444f92cd124e006c37f8c5b1a6a1b0c3bc845d1ff2153c0f9463f80561f9c3af872119fa00ac5a3808d04fe05542f685f516420a6431f899b92a22aec55386c914c125464a892eb14c518fe56091b30c7e29cc7408aa68c7f2b048d98461004a060c31c8fdd0f6a09943ea863f035a195c0d587791f26036468b91da8fab47644cd47b594c611b4554463f958a37c4331918d0ab63acc52a84f313e918e653891471dde29b2230ca6b15d62a5a13fc20700260044895889f124e3f2c00d408d80561f54230827f147200ac0468a8514ea025404c8a4f0c7e2c941ff875d1356336c648863908b22dac07d89cd1f82281a31fc46100560234542863f0eba2b346b2463f88c209fc0158381011a2a1454f8ab71576025404c8aa90c7e2ac4561915114c61ed496a916116d51ed600b87b48c7f2adc53a863f167b302c531463f812a0264641876109460b845b5863f25a92c0e51485bf145d18e604c92d523f60242230c02b04fe0e04230875d0fba18e404a809915ef1edc8e546398c722bda580cc09183e0bc472084d68c731d743f387dd05ba18e488f4af7812a4b0c0484acd8fba0b7457b48d3947a31d452344bb93ea31d44ff449b945228bc5188c75144d118613f80990056234c5668ae30fda126c23084bb155e2c943908ac30d2211fc5b580d901f60b0a25dc099005609fc469846109362b3457187ed09762ab435c8aad164a1c84348847f16d6036407d915489770264015827f11a61184592872109362b3457187ed1b321ae4348847f16d6036407d87b30539118613f82fb04fe234c0158acd15c61fb404a809908c22a6c51a8a4b18c628741e1833101b22dac2cf84bb095e17544e48d851405118613f88d3159a2b0c23044bb802e12ea230c02b15c61fb423087b3012a02645198909198e11fc5b58c7b20152b6e5178a1707862912230ca6f145228fc8a28acb14220d54230449b8b4e0bfc8d8859f09364b52230ccc7066211fc2304acd91a609fc04a80990056320c3b082e10c7e4b545b5847f09460bec63f893f2555254636192ec927f1ecc4844929947a302c52349099b62289a469c27f011a222681d8a2a84ff0fec01587e10f7609fa25bc6b90b7e1bfc6058eef0ec612dc3298e3a8f6b126c80543a59fb61a3c19942db98c21d942798b0e82f32e247cc8c3505523452079c6151f6d03861aa8acc811b0e940158381011a03845268a3702f21ed2070c58b15820b6c07083a5181a00ac1c08ac31dc2023416080f30eba05e45928a49144a29145238b61141a26045c489f3158e235c56e90d11fa503ce01580f30faa292a079c58b181a3b845c482c1005604246cc8b610e462f4c6638b0b1dda20441008473148e164466e80f28fab0fc47d743a580560b6c1c0808d01c20b041d287d5149e29342c58ac1158607ba3eac3fb1f5d07be5c48ee1020e2d84572853713422a945258a03117e337427985910b1e07bc50e45379dc22e243918bd3161620447768201148e11cc2c88cdd0f2a286419690dc84033bb444386ff18c207743bd8243053e0bdc402886f09e6214c10041079dc22e244ce8aad1546280429b8496811b038416d858b020e303456082c100561f245618b891dc202343ae8b250c42))) (q (q (ReplayFast.packedGroup 6 0x11c63b78ac288c313cc4ac891104ca0b1c55142dba11217d457740e180a2023401580e1181a0b6c55d832d8fd2461c5cf42db80a203845108ab7140e2ac416d86b115510b6e5428a7515822a7c1148c0d06fe03cc3b789a9123a2aa48028f3d18c203a4063880d231602d213dc767262244da070c051158200ac070827b14e224544ae89a115362a045258a1d156a318c5568a0309e6037c16d8a35097232a455282211cb10b6e5388a0309e62ab44d089150f920dfc1968de3206a0e2a13dc0e1011a00ac13d8a8309a61fa48c38b4b20d509ee070805115820b6c238827b021236645638b8908c203cc3d9897d13e237f4716905085b70384046802b05b6287c3f4918716963d8216dcac70056023402880e105162b0413d8ae508c20b6c3598ac3065b3fb45a58e8e85b7037c0798b8920920cb44c08add13e60b6c523432d81be03cc5c4832d0d2620442428fed078207ec86e448586fe269456e8b41167e210c50283a589e649aa196c7211692269450280df01e62e2427983a50dd2121410f832d1ffd12165c486950b1a37ea145caaf0fd2461c5a588da84f700ac5398b151fda2d2c03440e180a22b040708a71122a25744d08a9b1502292c50e8c63155a1ae407980df051628d41e182ef06a60cbc79d84331f3609ec001883681bf124406f428b86fe2ab45258a9b0f920a2c239c22107960cba145c0f31342257468140e180a22b0407084d3051611cc35c8d9888e70bac0848d99062a11c63d98a0a862b1c8c7768b6110222c2c5e98b8901e608845a08add192a214c23986ff110e235c73a428b8ede23f44c4894714d629bc5148a3f14222b2c39182ef010a18442af40e180a203845098a7f0d722c2c11089f914821dbc6838a7f14f6299c1aa894b131a38b425b8a7c84cb0bcc381877a83df214c3c541079dda2e243bd87791f3a3ba2070cac10ede01440158ac30516041c52481ef01c22832083cac708c22b945f5808d00560c5429382650782041c7768471154628644ff8bd3198e204458583cb1682220a238c76f0dfe302c3bd82ed10921582083c2d10e46041a132c1fb04ca2a8c9838a1884cb07ec7cd837f110e31841328f7f0102185424b9138862b1dbc3b393111ec2227c46d8e8701e61d9439184f3058d0a2e3b78ac314de28fc508828b01c31c8c81f4051811a00ac02887ed0fc22e941f483f3046901460158cfd00a2038417d42a18802445c853915c81c3038402882a1062a2ada1b0ceb30efd0c565548a071472293c53a808d12c627ac5278231062a44dc8518fc113990c5618a8b3c8543014418b80e1011a00ac150836b06be0d842008a0313ee377c74389ff062a33a21b0c3470fce1d7c90e8ddf08e226ca150c0e100a200ac560808d054208d40c184010fce1c841b090190f662a9450189631f82279c4e484718462428a230c0370066164c4a543a181da044a1b0ca29145e23c449d897d146a28c436186ff18c23bbc3bd85531dd208a44f842a180a200ac67e868d0a4e1d7c3f383c10542406456081fb0a4e480c3d9891512ba2a94501879f1f3607dc7198f891b6a25aa18ac231205d0a8656081fb145228bc478893b145628d4518914d1b26378c7cd82651816119c7bf80650c2a224c24a858e8513206458380e902250386028802b19fa0bec028869b00a200ac67e80e084f70f0c2198b09074109964438f7f0d861bfc7ab8c6103f63e6c1638b0f0e522c2456e40e180563d9c0468ac716e631fc150872101c208d40c1828904ca28d4525839f24821b6413d42659bfa38b41328f89062909ee13d83179bfa292a13dcac716e638b41328f89062a28d450e827b0f3e25ac197804b03da0ba4800431582120c54361897a862b0bac4bd82c78dfe3bbc7f7877a84cb2b6c16386c305d6099451a83c314390bae01b80331fb6252a163c4c71431099637f8eef0eca1dec1638eb2846b003c009930481c331fc11a87d504ca060c07083c3121228d2150c08d00561f9c1e08403030603847a786d925a103865608c7f12a2480411a80e104ff27d4872846d13fd08d64948a4a81c32b1c6f881fb127e2a0451a8da5154a297c4b584851bc60bb41d040518056023402883271e4a0fe43af91591a35014631f83fd005633f4046805101c21d7c00781f281c302340158cfd0c7e0f041fe805104fe12d41bf8ac1062e0a844d2896112322a7455d8a4d156a287c55389e90a3e0384365852718c23e6c17586cb18c21d947a28235042a47e2150c02b19fa18fc1fe8051062e11841e0929305422aa44aa8a19152e243452389e313fe44044c38f311e8a3f5423842a18c7e0ff4028831705424b9455b42a188c200ac67e863f07fa014418b91df011a0f0413f9293169a2b045638be305420d8477689ab01e63b8418a84f32482292c4f38d6d065e0ea4238c2151d6511860158cfd0c7e0ff4028831708c211c2175c2eb0e0e1ed67bf868685d744e405682eb082d147e1fe910b259511c655a86e721e1118631f83fd00a20c5c1e08b4d08c22a7c55b8a4f15521ca437f89eb05ea28841a88965123a281c6fb83a907563b02230c02b19fa18fc1fe8051062e2d34560808d078209fc5638eeb0542118444f8a7d12aa2864552890d148e278c4ff85271f363f5439489871b8e0cba230cb4d158e3bac1e083610a4e0c5454092411496) (ReplayFast.packedGroup 6 0xe1454180fd14fe28ac5338faf125a29020a9c6c318ea11b434791c7090d03f65158d910eaa0fcc8678a4106aa12e410686ad0d4a1e0c256408b80a2009c04581530e4200ac04680c519ba0e145608ac305360bac5c480fd07820a842008eed1e9a081c46d8665113e3b6c06f8de306be38cc2798ee912d503f6028802b070a023404580c515860a6c013815300c21f8417d817909660c5c07e8a3105de13c437886ed19ba291c3f083850f721eec4ff85ed073e30ec0cf81491dfe07b419f807906e6489207ec72119ba0e1456086b50d26083407e8345011e036407b85db053a037460f86f1181207ac26b81ed147a30ec4fa4317811a439a17dc02b011a031446d87e119ba0bec5198a491c1e28044598fc106e6271a17dc7b909990bbe2f9814922422bcc37c429b958201440158385011a022c0628ac3004e054c390806119ba29ac6ae8a6f147e1004349882b041a1a4423f829b068a0cf406c80f7068e176c4de8be915c10a6e3f081798f72248a0a9c02b011a031403083850fce433c1509117080212cc00788db1922081c0078d5d259a23341788c1d225503166c8875508020eba045c05105f61d54390802b070a009c560808d15860bbc5c4808b1f5e0f041f990cf1c063d840078011040e236c1a78d17065e22c406f88111681022e028802b070a0bec3aa8ac3011a2b0401382ef05d6018439086e50f92022c5068a171436282c7b08a1901be1ad43498a0f0d2211fc06283c5058a0c5a062c02b158201440628a171432378c0c18a1f12f22e241758add19ce20645b2817902a60da414d415393a6088c58081db02a6023a14dc2f51a6a107c38581b9161d03164918cef12bd022e5c4808b01e60d6c14d8981149a292452380df1ad2204434982211682378c062429b9712022c1ad80f306aa0f0c0fd829b072235344b58a0087231d04557435b81e625f45198a2501be20447028f2085df1d5439088fd1312251c5148a111aba29bc348849105de154451f408b81162a6218bc96b13dd0bee34e802b1f6a0234013840305b71f74165c7b919790b1e32b877e85370d5406f8b891c0a0cbc17782210d1e0a6c2c7408b948a2b6c31083550115009e028808d0056009c100c289226e0ff47b29310804f0144046802b04020a24013906b07fa0b1a144c75b05121f72163cfb10fce3d948354201864e0fe47d8887f21c2346c59084f102aa17aa013c051058e1d6c390820100560e14046802706fe1b9456087c915860bac16583fd05f6236a165c02b011a009c1bf86e50f921f8416d82cb05f7081c7b0800f0026004406f80f311621a4c1108d0285b7236c165c45502aa48c404792711fbe188a163c02b262201441008ac1011a2e24175812506fe1b943e487e70fba0f0416382890cca3a3c1038f612216003c0098de301be22c44118f211132123c42b42c7a622009c46d828989ee2bbc93887bd050e1bda100c08d005608043ad80691eca3572100c02b011a4c443f387dd1aba13dc57785f30f7a0e42013cd910eaa0ff43ee83af09ee4a24636802683f32b640f2823e83df284c1a789f882eb287c1a78a048213207461a8807051203a478d40e18802429c00791aa81170884197406d8596055400c8caa80a30234015808b0fda049402882fb0fba1f841f98b4b05290146015808b024a22240468ac100a200ac0458cdd0fda1dbc0368ac3024a3034070852700c2102c6dd810914e22a6c50e8aa5183a03cc52f87e10782468c4f38cdd143a04944d089150fda30043ee8b010e4220443498b3f015e3242084d2790ede1c8c585810902ea2e2418a91d91432026c1004175942241240ba41258fda3ea2070d06b1ec2236c6ae82070022003c0099279062a249a045c08b01c20144606802b08a2281c53a8ac115762ac455b8a85153e2aa4238852e81170384046802b03de04940458a831fda2d2c7814125956a3fb45a58401222e429c00789268117014407081ef058e022c0158b4b03de0bea045c1ef01c200ac02882c7169607e45608f250e42152429f8ac307f22f443498a61041a022c1a280d905860dcc09281270dbe137a163c02b011a0a2c1638fed080221da163c2a1189d0a2e79283f91fda1d9a132ca731fda2d2c2008d5c83f302340158aad051636620f7c1ef111207bc18b8ac100a203840f78dbb064e00ac04681f90a4e480c16d8265146a26845608b890d720bac501835f073e0d6c3b79073117d09963d989f124062e2417587b309e61ae4391826514621bfc163809b0c2a242a16dc1ef18fd07e63b787670fce100488b90a71e9a003c98141ef81c201440158f2507f21c840f789f914ce29ec5208a7f0d721a4c106808b068a036460b89bf06e63b920f7c08d01c201443b7802b1e4a1d9c2938ac108c22b940f78a3f14961ae429b8471148d07be560805101c200ac7928ae508c21c8435c8eed06fe1f240f78a71140613cc48a86b90d9a2a920f7cac100a2038404683f90ede00ac7928ae508c21c8435c8eed0ece149c2a2837f161608340458345068e03645f581f905b632541d286b924f22c2c7768ed913fe1af404d8bcd03de2b721d2c6b924f209944088eed09e6041c380907d186a21041d241f993ee07e453684718dfe026a230c76f011a00ac79287670a8a1c845378a99155a292450082db08e21182242c2ad0525)) (q (ReplayFast.packedGroup 6 0x1c546ce87a481eb0adc15e844480c301a404680270c5214c4300838501ea1f8411a8105001e07a40308665192217fc376908680c3102c37280270c5214c430080f50eaa1f841e0823500c204147a68d5d00223a1c20192cd073e0d7c7d38e31040a380420b81ed1ff20ba41b98270820b0414013423582de17bc3e342278aca36520f4c0131c6902e67ce80b90ef104ee3ae8b248173142c286911880d3023405c80690276469c55d413b817202343b792c9004e18a409d40b980d202e489b808d03d108064db806b13e107ce1fc87e083d7004c0078011124d04960888d270ef101a604680b9004e18a429886010fc207a457d806916d6487c2a28c5280d307a405c80270c5201a4092813b1ee208d2092c06903d2009c31487e1078214c43908601017204948dc81eb11b641ac009801122e6346c44f88b1110200bc35986910922123c79041eb804e18a43008b4f0a6101a60f480270a6202e431492c900d20a520f4c0270c521f84082c601197901a6013862919fa4b243f086010a6202e48c38069024a147c8dc910b0026227c0f989271882235207fce2d043103f617a82151d6e107207ac0270c5214c417287e0818b467c5ca40b9804e18a429883810ec204ea046c7eb004d01461a7903509e6378c06f80f3162100ee0e284388057116425640278076014453a8a9f004e00ac05c83851576023427b8fe308fe127c6d4408d8172014401d8a9f004e0234015913701ea03142008d650e42040c5b5847f15620e145618bd508c503d689b8a39144203d45b580f9034a27347d78a4f1176281a07ac47f01ea2ac41c28ac3190a44dc16d8d6481eb0b2c89b40b980762adc11380518076009c046802b00a20fe43f08f25040203fc7929137051641d4231405180762a7c013808d00560cb41008ab715522aec07a8b6b0b3a03f489b80511562454453185d50171014689b92c900a2246c74940fd81b204945278a7501f2273460b8a0681eb2aec1008ab701ea2ac413d9151093e298a07ac4ab09524a3c89b403b8076009c0158b4b011a03d43ad84f718222e145788fb105123ed47f181390bea2c843de83c11e8611fc24f84ab05321bdc17f8ac304e607a407e82a103d6041425d8a04820b0e7c1c440fd94d6099451f8a6d02b2294c76286630986155c120889081eb00ec013802b169603d407e8cdd020a2b8c616854116d6167406c80fb0b4e0a743d99154820b00ac07e803b07f2041479240fd81ea00ec013802b1696025c04680fd191a2b8c13a8d6481fb03d401d8097004e00ac07e827f093e2dac05cd00b12362cdc2f987b90a8a02e213fc5df237503f601d802701fa175463c40fd805600ec0138b4b01ea477407e82c307820bbc5b580d91a2e09fa177c02b0a92150461687dc858700ec013802b1aca04163f080ff8a8a30b207ecac314e229bc53987230c7103d601d80271e4612ac3af8b6b2162009c015803b09562dac96487ed012e02347b38051020a1ee459b406da3ee2842028c4ab0b3a2dac3af8b4b012e03d42ea847d0dc61a8a026c941137a16fc4e1403b8056009c046808b00da014401d90cf05de06945b584af074a11fc20083f3070a2b0c026872106b50136013802b011a022c16d803b804e3594390802b00da3ebc1778385011a022c561803b02062dac23f82fb062e12d41d2833f068a0df410682410d2e4794551403b85de01b401583851586009c6b287e106ae1c847d7808d00a2022c0c1845101fe3f8c5bd859d09f2307c60480d901f2067c01d85a70bbe414c2f6804d16421efc14c828516e64824161829d05d21dfc1c880fd06b6470401b833118ca0ccc1108f63180a27ca07ed14501f91146177806d00560e1456180271aca1c847d7808d00a2022c23f831706b60e9607c8f9686b70d6c3488391a44644421adc69114650c5e177831700d90d5e3768eac862f009c01587e1011a022c3dc92fc85f71a4453742ef80560234013806d01160b2e6c882cb174d0a8652288d3149907ae54b8fbf14b107a624d8a3680db00ac013808d011601b40d281a126262daa036c08d004e35940158fed0ece1c8403681e925aa2dac23f84a303d61ecc95541eb945e28d451b8a311f96289a0f4c08d004e35940158fed0ece1f8404584a916f6067c749408b801e49fa028d2710e320a1c1db8ffd160a01446b1925480db009c046802b168e01b493f405187fa442c0099254804f00ac028802701162a7c60687550fba07a427b8c6d03d61bec55d89250d5a11fc2508a6322ae29d20f4c051004e00ac0458c0d153e2b0404681e9018a364489b81a107821d5451c8a750be6138c5548a071442293c5428acf224e1f5c1cf831d063e26a44b2891d1bc6258c4f5829b03fe07dc43485f5186a1334583822b17c2114a14dd16f0b0507ae27b8b0d18da36bc49286a483d336443aa92ee82f31cbc81f415383d208ea045c05101161d6c01584f71d5e1f7207eca6b147e27dc6c289bc8117022c533805100560e14541808d01fa031453f86b919ba41ac20087e70e42290453d8693041a0d1406c80f7137e305c4fc40fd804e022c5158a13011a41ac0c18a6700a200ac1c28a8314f6252c4c68901158229f407e806114fe05e41e083f31e86433c1ab8a4109660d5425c815314aa2c042f94179811629f40158051004e29ec046906b1426) (ReplayFast.packedGroup 6 0x345c34887d10b29176e2ed816f8d2e44ac3e4858b0c420044009800f007e043c35483af0d5e1b5c3908769003623343d888c9076a24f423685830bea1fe43e386fd0ef2153c0b787c10c9e2ed234bc0110026003c01f8039021e1a5c489869c8d2f0c343fd85710db6136c34b87ac8d3b1f240098011001e1dac3d781eb0f62231446487f91d920ed40b787c68d370c3436d8d528d2f148423d43358dae0cd2326c0130022003c01c810f04de09ac1a3837503da3a1c65a8f4a8c8f1ec4464463f87de0d0a31cd07f0c53009c591462387823d12310c011001e004c2d38dbd226e0044007801320d616b449e45db85962c8a2b0c073050e403a2afd25520d513960098011001e2334013907f0cca3d841e7860f226e24f43e988eb004e41fc30783550f5e07ac7c085bf1bc60f3c3e984331e3a0044009800f1162220401781e909ca3a1c7c48c35161e383442d886f0d0a1a1c5e68f73044a0be4434873b188638fa2a8c3b508761f1a2a0c3cf06621f4c06c860f1a821a4229fc48919f514de2e88b928a63251446c82668a5f166c0d392728a3f16749569273034e168226bcbbb1cc203e483c44d3804e28545218a91151e1d1459744c99322009c4d644c78c26288c0138a14896f29440138a42896740c462944ad87320e4c0d088de8937392c6db91ce892f368c53c44878ade48b223ecdb7065d11c69538bfa88c730c45154461845a309a22aca37146233ec5194451a02a29345028c59143d10e63d78a8e8723290c1e78a14870b1c24814438184622d7a1b0c44d09250d6e343877b179a0a7c121907686af38241a0833f0c6218b408f432d88b20c5693784fc8577069c1774291901e224c2c8858f0ffe000c24a403d80960dd416182910b4e17542eb803c8523137c0cd849d20dd00f618a804b06ea0b0c078810f038a00f41838ad90572112201ec20915b2108c0258375058603c408783e7052206940e2812d017e06840d483f3062a094c15d803d02fa127435182f109b61c842f5845d1bb20f043e983178b0e29da15dc07901ae005c15d86a109b6148436987c681e309bc1368307041100f608780f100790c560258375058610b4217826f15b2043c0d283e707e604b4481820900e6035c7c884db0d420aee807913e84a7012c1ba82c3061a431c56c810f038a0c5403982bb055a0ae412984490336069409680d71f220c5c35084c925e50c5e26d87911b7d0c56025830d06ea431c56c822b041103c61ba80d501e10bee3f683f3088507e61ba804b03f209ba177c647004e193216dc1cb1a8d0b2e0138008858708bc180826e856f026404a830104de047c21f40f181e207146c7409d86ca0272150c59f01f2022a14ac57f0b0d0a2e112885d10c2200c04386110916163a144c027145908660798a86811b06240c3833080d3009c88d8069004e08640468265004e466c561840b0c1e0a2412787af14e224544ae89a11536287455685bf132e05e48cc83dd1406389479e8229100a0d82144cac3004e2acc4b48a2315722a848e28a7721a6395c4cb86ff096a1a4418a88871dde154c04d91290ef6119c14f82f71a7a124a10cc02704ca01a431586270c4a194430782190ff21ebc5388a1d150207ac2d6913d240a0ed41f281d107260b4c2224219804e24844b489ad15722aac53b90d32296282489486ff0d86221c10c886904f73e6418f408d80d2009c1328027011a1b0c8cd408d8512009c13d86370c761ebc538808d03d60ed41f2829509460a2a14acda508fe0a2e82d83928513009c13d86370c76183c55c8aab154229dc869907f110e07b489480610946282463082c10dfe26b4490840b0eca3bec4f686d906020b9c56c8721139e1dec8c1880484f7102c3078ac1197209ec3d78a71153628745528a811d8633e47a980eb14063c9c48a84f305121c2c587925f109639ca144cd6724be09fe0ff8afc84f72b044b48a2315722aac5508a77150e44a4443859101d22824279857e80d301a4307802704f646fc55f427b80d2009c1328ac30c1e009c13d8625233646fc3078027156624844d68a2321a62a1c72b8691070e435213dc60f004e09ec8df8a2284f72b0c307802704f6162c8df860f004e2acc53b8921135a2ae45288aab154244948698e5710b109ee56091bf156629dc4b48ab915420c545434275948216b451f4069804e01a4132cbcf157901a6013919b00d21b0c88d4069804e466c013911b00d218ac31386250ca21a34307802704ca29c44ae89a1157228745258c63249643bc54081eb0e421cc439985ad16623e6c2c8858f01d611fc1978ce701fa2d944f3822505ce07746408a5e84cb1ebc0138a77124225a44d68a2314a2434c50483550dfe03fa034c069020b009c89f408da27a2ae2034c60f004e01a45388ab915362adc50e8a4b18c62a9492590ef140616fc39887331c5a3e246f1925f03662f246214069804e4684013923d0dfe183c0138c5b15fa01a40f6839d0f5e32e408a8a7712d229445508a0921a6018478e8f730afe27b405786d9255a48ec84b4069811a29c44ae89a1156e28746318aa5140601a447b408da34248f45638afd0f5e32e453b8969141201a6434831e80c329dc7138aaa804f01a403080270eb614c2030c061011a009c31480690fba1f843ae8105226d018603480270c5202346078060840b)))) (q (q (q (ReplayFast.packedGroup 6 0x1d3400945ef8ff22de422144a1894236fa2f3c5910b1e03b404184948bb72a1c0138a788b97009c548455f804e2a4a1bcd30f06f10c46155831089cb175c02585da84c71ec425b41d98096382407d8c97033a076201ad0c30c8619041314033806600d41998936875f0dd45c54335802618cc60742a98802004a11aca431da2277a103c099080d07ae23689ba83d31f4c3958a9082df28746058a1882572acc0138a8c81e306ec2e58662818b18bc062402f94b61bfc52f401b9b3e29b2009c639001f004c008800f0c8e003c009801100363a1c0178ff9119a07f489b86cb06c622c4440837f0111002600488db0022004c007803f0e86259a05cc321063a059c1548fbc81130c7434386890642059c1548af48037227c2af800f021e00440098c530012236c0789137005e3fe41b4840b0c4222c444086cb011244ac49e812b02de183c34b88c5040e14dc8358f9b0c3607a43a1801b191e3cc405c90071db907a60b786970d7a081a095c0110026003c00488db007e1c844b34089801e0044009893d226e00bc7fc86cb0abe102c00488db0c42004c008800f1162220423680890e421d0c0b7801b1f7e1a5c64787090e1625fa044c0890013004c008800f18a6043c131893516ce004c007801104c624d401782610c5241fc3468c530f5e07ac3d888c5119200248358e89011636f430787d30e421cac0f487111aa21bcc27885e706fa41141cc812b02520a1c90a4009a26e00bc7fc86c10c5241fc0098011001e24f400485ab0f962f42004c0110026003c2c5862920fe1ec446488c50f5e07ac8958009040e0bbc30987d30e42158493840098d1a18a40078011002641fc46280090f62232401782610f5e07ac30082350e221fd42b887c7076e48b211ac0110026003c314907f118a09843d781eb0d1a006c3b5823484c744dc0178ff904c219941b48629204641fa130c62920fe00bc7fc91370d823a1c1b182611ec22c5c3e68b2c84c3003c00880130c522314130826311921a3435088e484c3004c007801104c6232489b802f1ff21b04314907f18a6043c0f58c7104c1098e314918484c324d41f18344805f18e4008800f00260cd400d84e5040e00e401787af03d6231411ac0110026003c01f810f0d5a236c39586bc805f00440078013066a00bc49a84e5040e00e43e48c53021e1c843b4876b0f6205bc464860f250223141a28b7f0c0217bc1318261046a1edc8d49058866b00bc272820700721f2462980130022043c00787f50d3a0cd41d787210eda1ec40b7864d1192183c462860104690ebe2728207226e00e433287c9066a1ebc0f587111d0e0d7c347402f89ca081c89b80390cca1f241938355079e101c1d788db0f5e07ac01781e90e221934390868f96461fd430080090f8e1e941ce8ff08c9b004c008800f0c9900be33283cf226e0d540098011001e22c4017872b0d7205bc19881910d221a4c299858d0442202a1d7c03909ca081c19a868f075d1af60098011001e1ec40b788c90c1e1584896468f8f920c9c20380130022003c39087690c9b1ec40b788c90c1e231443f912c866b0044009800f007e043c19a855f8f5e07aa272c64d0f9a00e433291370d7a0d5419783270f5e07ac00780110026231434b8621007e043c47581e9066a236c34784e50b1e157a35ec7af03d6003c0088013118a19343e687c90072199434b87210c4200fc08789350d5a236c004872b03d21c448d5834706e63d2c0dd841d17ba198234ecb671269193601c869702df199462980130022043c00787d301e30f041e7910e81130ebc46d4039a26e004c008800f1d0e00e41a780f1126900e6314907f0026004400787b111920ed4009800f002205bc103862920fe18840788f6100721ec446488c5007e043c044869d03d6193419a86bd1f0a41aa35ec011001e004c00d80f11ec205bc103862920fe102c1208621116222040878b5f24aa4a04895860f0d5e2f1c2ad8cf9119a06dc8ff877f1c4a2012326c62920fe004c008800f00121af43e9860f24e20c1c32646bd8c520f0481c86a189e21c5c302878d19911936326893c8d3b18a43d7907e8d2f183c309808b20d50226314907f0022004c007803f021e1c8404481eb0e6a1c9446d81e90dae1a9a044c62920fe004c00780110f62232446287210026004400786a11d921e3201cce8701e23d840078011002600e4629810f1e9602241ba839d063a0c7c0f680bf04ce10d409640f18c5241fc0098011001e483c1f1864681130044009800f1e960dd474388c502de18a483f8039021e1a745f987b111920e4c1ca90f50d2e2c84149807915e603c416586d9011215e4936469d801e004400988c502de081c314907f0c420f0434e8619011a1f4c3d7865d03d617d43c686a191d6006a34ec6290782003c008801302de081c83f869d0fa6183c309855e8d3b18a483f87af0c420cbc7a58375001e004400988c5116200e4017810f0f9610cc35080870d3a23042c7868f11d61cfa350c62920fe004c008800f0072043c39d873111b6431c0f4469d88660cbc19882411bd2339c00080b116ca0c8411281ed0d1a00241364697860e0ab4133416f82de41ac7fd808a8bb715c436d84de82df18e489b8621002600440078039021e1a5c895816f11b61a7435f8489061a176c137836f06ea3a1c7b08f4b01c6) (ReplayFast.packedGroup 6 0x378c07081ff186a07dc3b7893b160e3d1c2c1914d0d0a316c56b85f50dfa26dc516882d06e63f5c1b38a3316fe34e407b911f1e990d9e3958baf102208341b38a2a81c328c451c86c313e228a4478897d12762bf4344838508ce219413e8b07001a038462e427d818e0c82070ca31145228e46408a2700960dcc57e870b0dfa221c51a86c30ede27c4478897d0112102c1898a330b7609f40f1820d067a0d04298911f01ee1bd4202875b01c10c4e02583730db24b1c18946b7945228c451c85bf13e2282c478897d12760d8c1448a3b04522c545928a2b1942184c06385e793060d8c0fe86c31ee63204344870b070a119c35b88391116179a592ca3103fa1b0c3b78b15136e2c345a88a26962b0d8c7674b0d81f6175472485a115eb11fc22a43358fd60cd460986350fc120068b2875b2141057e51c824122b628c457e89f1145209048ad8a3906c60c840638b4d15ea059c518898311e225f449d80b90e162004108815e95eb456c47b89f095e30a2451d49ab9b9631544d58d088f3f1a1c34281f70f3d2bbe50c86c3143d2bae2e886e886a3253472c40fd86a203f246bd27920f901462d6805086b7018c1ad46b18d62235a3b3c0270ecd11f6193847c95d31b0c7774ae38b922f1a06fc5a901bd17062e0918282f31ac479e41578d6205e20a5c7550de5023e0a5808e82a3054404741018202023a06ac0d5011d035e0ab808e815f02bc0474017802e035a0adc01702b5005600a815a95af171c617496780962b5a200c96713dd0cd6609840106692b6e3958b16938f11244e384428c074b1c188413d8c0604f20a6c14d011d2b2e2cf85a50ba212ba008c01120964afa563d099002519e60e885d70cf10c4600987570b3102ee1f18fab12920ed46d58441088621c418882ab00f22eb445980bb011e0a4c7c18717250e0e0a2e5c5cb21f50f6e1ed84330fa529ee445849493b30fbc45849c785ae419a1abc0fb06ad26ee04080830e7d26ae0d4928492ff2a6472d8aa092f706e4330496b8c421a9a4b3c9f3079e2822263ca17098e284a4b0c0f716fd257e6768a0891a3295453e8a7b15022344541495d89521a8a4a5ca4b0f5e2942428c851140525061fe80128ecf0fe40f987df0a9633ac3b3901705be3cb41cd83b90176056a49fc439152924f639991fe83d74864708858303d6271249ac30b055e38a2496c6411c3524a63ad875d0025249e54b8a9b0dfe2a72489cc0b14ad233650288cd13fd242e1158b5e80570b7474b802b257d236e7b882a911b5222661f90928cdf19bc44449098c122de2182c3052285038688b80e08c1b01dc039860d0e19240e1858fc691d7025c04a876c8cd33dc446d86690551239652183c9145902f605e808e91b742ac31a8fec8403282c1008a2891ab1f7c0d487dc91a7413c547452f8a9614ba466c9f5181627da464c7e107e6004a462c1d10ff61122460c095234922ee01389de91230c141f884469107220c4e88ddf1bba22444ef8027041e27541da8949029e055c460887f164222ea460c02713da22fe3d789e691772bcc6b18383248922c63f68cdd1a32227e3ff87de910727446ef83471bba0d943fc89b103a2220c448844708860ad482e833d11230fbc1f189ed0f622752441c9b103a2220c444c89f120d220e0e888831112004c2b488910cf9227e1dd8de49123189c4ef488f8f8e108c710488983a20fb42f786090ade347433e4883860a4322440c3190b0d18ce1f78cdd21fa1f7c31982d9002521de0e888598bae1a020f5c1eb137906c632e81b10cb5215e3fc87c690a72aac0138a8a90933044609888f0025210e4fc89fb0c26009c50448379412009c4fd482b83520bba40bc76f02b21de231ac6330c691ffe2a582ee8c6b18d400947d78a8e1f560d380128f7f1b5c31482310faa0d1435486a50c42067c0d387be8fab18a411886d70d521a949349285210206843dfd31315291ef61b9909a8e8f1d1c3a48012827b04f474f46b78d6e20747288f46813b171c066870b0b0e03341b2800d0d060274192816b1e8d1e9e358872d24ea1de2103c097040d1e7e4018465161d1e4636d83788f171bd42a286f88f071d5c69d44fb8dea1bec28b84fa8e9f06a4009474187ea205a363c2f50d8e092a38ac097013210121adc6b11e7a1c2c1ad471387320e4c0d084068c87190c00940f18ab603c2381c923166e023a380c28f073113563fd84d484c30fcc1f882608c47083431146f789521ba62ce862d0a5f1684297859c809b01348c745cfa55a49ca2e2c5cf139a29d42e28a628dbf069c7f546cd87ce0e4a360c7570d7b1d6400946a187ce004a12fc25f08911a7603c860d060e4a6234bc5a50b3e128c2ef466595161b0c54841458ff207246ea844281271c9455d409195162a3c4438a90811f023c0498091002500fe38887430dae00fc3d2830306121e8c37a86f30a2214e403c80131e221a8c4928f13208a0454881403f8dae1d0c38886f50de625dc78886a324de08ac009803f028a01dc33241458dae1c443a186f50de63c44351822b12ee49bc009803f041a18a45118abf0fee29441aa80790ac212e451d403f88b200fc03a8073028a3c4c49286071fbe2cea347c7430e261e9c28886f28ccb436c54a464d8e2615bc3d1464787660f9c222463983a2175c6c1462984621b5c78846218e9e)) (q (ReplayFast.packedGroup 6 0x534505834f055e28ec31cd0fd10010abe6ed92070cda28ac3128bf8829b03fc51c8719120e1fe44f88af3039e28c437e83351476376c903813d1ee63d3486589d481ff28e451280ff066a28ec6ed8a31145215f44f8835f029a328c5158f6b136d03fe5148a0b147207d45188711146e194437e8af302ba179c15787eb01fe0f04197820d0e323e7c57e915b13e21a140f6897d127615f46108917144e28ac64c8378855f28dc512868515fa282c4be893b1476126c1578df51efe28a40c8811108de395207fc6fd146228e42f38a0b03ea1c4451b8a250d0a2bf4579815d12fa24ec4f881ff01fe28ec6e58b95146628ac3d38fd51caa11bc51440ff946e23c44be893b0ca20abc514860f08f603fa2ddc6690e8a1c448e6911f11aa100a2bec5f511e225f432888a50c721a6c515846d0afa289c4f885bb136e47c44678cb502d60a9478c45bb8b76376c51d87eb0c5e0314608877d1e9916ee4f880270c4a16ec51d48a58bce215234dc5e711e225f432888a50b8632048e3869a914b18e451585f5144e27c435bcad7136e1adc3fc87eb144a28ec1a8847b0b751ade2e886b71476376c3128edf173617b40e68b388d6f174431790551f421df457d859c8c73179c478897d0ca216b431c91c70d121a6e34282a71e3118e62fa846d144e27c43368363069e0d7c46789d5141628942eb81d10ff218e433d86812196069c2b290de8cdb16b413d88f112fa19445168027227e28c42f38667029a3c640ff8f7d0d1105362d68027227e180451885e7147609ec4be893b1f4638ec2c1829b0afe0e7434386fd0f8e0d442ff814c8ccf21546f045e78d5e1b0c35986c9146e28cc51387f50e222f6a13dc0cf04f516ee3d88a310b7617442e98a27136e11b456b45bb8f9244fc6ed85ff0c0217b42dd8b3902da19ec3db814c8b772e6c6ed447b8816376c3e4913f0c02248c3d88a290b4e171c92985ad136e28ac7668f6b0bfe28cc1658a0b0936468c23d89d50096138426e857115e913363d88ddb13e228e451487f90fea289451b835f14621b0c1a8814d0b4e171c92985ad136e28ac7668f6b1466282c1c1c72b0a8105366ed86010f6228e44f887c9227e1fe4512835f14620d442f687f5146e38b413f86c3240e0e0c32888f112fa24ec07f87090a9a0e1478c80c7019a3efc2c18f47136e289c0ed85d7029a133490d859f00f23d34515828105821bd4390875911ce22dc51943518f621fe4512835f0fea28dc716827f0d861944478897d1276376c307866d0c4a199c1578a2b141616b464a80ff01b21c242a68f191cf603347df89b70bce289c4b389d4855f28bc6ed86010f9244fc20583cf0fa61c842dd87f50e221f1c1c1839d1a4a28a437a91f1055e01e409e817102f64a7405e805906a116ee1e787d30e42102c0fa8327146e478c5188f81041a057c3528a2913aa1b6451384631f7d07d61a789f081c7376c2d98027147628c407986c311e225f42c781f51a5214a4584865b1c4a47fc0b28b0f1096038a0fac327004e16cc5188a3b19f203cc34d84b50b1e11fc2c880e903ea44f436188f112fa24ec56e8ce716b61adc226848f0d1228cc6b885bb1e9a456c3ac82e68d6f1254401872b1ad11a6e51886c3004e28ec2d9897d1276289c6618ea51f9e118c42a8819114a17f20fac6fd004e28ec2d98a31227a33e436188f112fa24ec34d8af3021605740fa8a270ab6330c7e78ae30f02263c42a8ee883eb05742d98027147633e436188f112fa24ec25a8a291e02325479381f5024b2c2409241f58d86339c5ad868503ea464234dcc93136d16ee50585b319f223c449d81830b7617d459088e30cba28a414c8fa302c23aca2ddce9f1416162c328876f02be28a44ea8f0108fe1b6458040e38b223e2c07181bc88c728e451385c314621b1423691c70d0a28c4384870b144e25f44788f190b7a156c587881314621b1423684c516a227c40fe836795ae011201cc30d0ae21b6c34d87ad0e3a2e645ff84d5039e152c714844505ca00e21a8cf05145509fe385827e81c318ec7a64009945e282c5148a31147227c42df80e1001227548ad8de304520d8c365868711e225f48198e0d0dca0414827400995e228dc5178a3913e20d44467835f144a0c348428a2d059600241b3901d14550d465178a3706a20dbc3fb830d210a28b4165800914560d9c80e833f0882111c08183bd03a90d9e3fb83eb07da1ebc0098a350e2235da004ca29145a0dbc61887af01b228d449c833f0e220fb47af800886a328a4517824113e228c4478897d144a0d9c515835106e626dc7dc8c8686a328e451485bf1862036430989f1146208a44be893b16fe28cc3598b610f5e38ac1a84367947228bc3e48a290b7e27c4518836708da160c56b85f5136e28b41b980fb203a0d0438a925086cf28941208a2f11e225f45138c87136e0c4e1b985d503b103865178a0b0d6e038451786b713aa27c451c8a0b119e0d7c5128313147611841f787ed17ce268c4584313947227c41af8a25119e0d1c5148a310626036407d84628627422c1a08e71146503865148a31147227c42df82291bc627543b788f112fa24ec07081ff101a21e41b380c7063e15341d68c21145a102c6438a27004e26dc89f8a3b06262c345198a2b0e56184c763436792fa28a45188a390d8627c42df822911e2) (ReplayFast.packedGroup 6 0x4fe55f8abd0d861a1422e8afd00d2102c55089ad124225a450481fd03ee07fc4f6829f186a2074587854f0ab6154c445881514ca012453b846710d215fc2c286530cb22bb45438493027e2acc36c84a309b6012c4e7819586ca047209fc85b0136331c34a8819105a088c09f90d101ca0652576c58f0b22039c24a809b1c7d2bae2ea84d909c2128c1654727822a06aa1c5c5530e4e2ba2034c069157e2a84504916d241629dc51d8a51073e2afc7d389cf063e031c5558a5114762afc7198e2f187616fc120839f157a26b449089690d8609fc0fb857f2252160c2fa85f71c2e2a5461a885d160e1a1437e838b15e22acc576837315d52bc683988d30d22123471e4aed848229443468d3915d7288c23e86ab04490e2e65e8e1280d301a453b8abf15422af45048aab04fe16fc361837f135a24843338229071501a655f8aab14a22af450486ff0dca26b44b4835f18b62bf449f8069063e21a453b406986fe01a453b493b83fa1b441b1893b005b208440e887b102a00b41d6417b857205ec03c4ad98e921bd414090da8b53347c2d4845d0cb63ca42c744ad93aa12b2517c393095a1c4c17086a493ab0e4c1fb83f5002522ee04c80950c9d1c963ef8ce30fb9145e45d89ec865b2a443928a8e829b395c55941399b921acc01f8ab2816b02d484c85ed0be2150c00940b582aa2cea034c02700c211bc236845d0dfe1b943b7840b073a26b4490896914120ea41d58f7300d22bf461a89ed09c615fc432814d13aa2a843fe8c1f156616fc64386d91c76273c2fa804b0f8e136c28b832c80d3009c030846f08da1bfc372876f08160e744d6892112d20ea41d58f7313da2bf418d857f145e2a843fe85bf190e38ec4e785f50f8e34c42f485f11e7e01a409c8d8b06e602d406c8d8e945f009c4d689210ca2180490f8f191f462a1a0a6c6510dfe1b9401389ad12420eac61a8f1915fa219418d89d51f4616145598a870b4e05324eac6ff1cae43540f086ea93571b64603429f8ef21e0414f82c91009269e30984b693471b645d546bb8d762f424b3c489147924ee3858afc91ab18d445848d38e5e415a467c7df0fba0fec31a45dda14223542ee8012916f27040668a68916325043f041d986e60762452c631134d20ae34a82cf0d21190e2ea804b261a32b40e28e091ba6004a320c6410c8520063fd830d0fc715c4705479f8fde329c31a87dc8f3b0f9c57c46c58ace004a35bc62d0c62004a354c6d704621a9a250c74d09411a6e1fb896a8d171fc48ce466d8c7618dc00946398f4a35dc3b645ff86e614ba2f3c5a10b3a03e42e745418a3615ca297c0fb16fd14161f583ed0025133631a87e282b71b542b387a2802b056c0cf801482b7486c0cf815a88c70c2470540a78cb6197428380a686f330d41c281ff0d1507d636c82ca801300240fa8af0801300245138a39145227c451881ff190107d649d897d11e200245138a391452170c0fa89f114621b24236858315ae161c063831118421ebc2318e0c8623018c28685050f3e388c3ce42898ba60c420fac9f1146228a40048a2708da033c51c85c30b0d057e1b888c481c71d0c78882051249002600480e314661b5451b86d913aa057c26640e380121a341658a2c81c315c47ac80398f8600e2004c0e11456038c5198a3911e225f449d80c5145e00244f88a31145228b40fa8051004e28ec30983da81c3038c5198a3911e225f449d80c5145e00240fa80e1081628c435989f114522c0c81a8667011208a441081ed22b621ec1d691f1063e175456c8375009602fc063829b026e1d8c2fa843d086a3b8a070c0e314660a240628009064e126c5128a2f096a28c407085d5145226dc51c88f112fa27c48d18c8681c328e40718a33051228ec0628009144a28c435987af146a28b4193849b03ea1504390872b146e1c444f886f51ebe3d1468b91a3128a083406c89d506f2167c16980e086af07443fd83ae86230dc41ab42618e223c5201ac261006a1f82071c0e30a5e0c44578452f9746128c2978aec8623038c2f380091746128c35482e3041a28e42ea89b706b203fc6ed8333062203645bd45e789462baa0fac1f51471038e06280e28afb3e8c2c18e3b1e91038e1448a3b099a28ac51c8a2f0b66184c0718a370b1e11fc70f80fe81c728ec5178a391456184c07144cd818a002223dc5431055100e1068f80874b18648bf42af8d8a156c77491890f021ccc15743518d8a156c2de86131f9e163c8be866111361ccc0d982af90320e120a6c4a31add04f60e88371088d041636d8c48818b031407fc10511a5031651c8a3101fe17d4514813d144a053451d87eb13e20cd450583490b7628dc7df8a271c5a179c65189b7120e0a64478897d127619440af89d5018a28ac2d68fd50cce30d4587884b037e463440c8b6114661b644d540c58fd618bc82a80c5074a100a07fc14d14761fac09e8a2513e20cd4505834901fe25f449d87c7073a28c4514857d11ee0c7c434829b2232494c35b8a2a829b03fc6ed8a39029a28a426689f114620d442ff414d81fe376c3008a39027a28944be893b0f8e27c41ce8a3106be28a4336831f0afa28ac312847b053504f607f87f9029a28ec6ed8601240e1f1c5bc83bb09e204f48f58f4c829b1fe4372863881ff1b94388871915e61c5c48380ff0ff2073c4f88a291472))) (q (q (ReplayFast.packedGroup 6 0x8ac11786af023a1fd401c8981014a1e8c388871b104a028c0558725145d02ae02a805700f601f403f805324b2023c36189a50fea14844b886c9130a00e44c080e1041a04744bc817f097225f2051c11d12f205fc1ce90450145029602a805700f601f403f805324b2023c36189a50d6626743a586a4814710544be408f80aa015c03d807d00fe014c047925f0f5e1322047c17f01c2083408e8979011e25f405584c8811f05fc070820d023a25e4662805500ae01ec03e807f00a64964070820d011e262c86a8721023a374460a823e811f028c4d2879f01c2083408e897902fe023c4be80ab065e26b41e087f11701023e29089710dae0c343478e1f0e860384115822f251a0ecc03c80a5132a1a644c6895d20e2023c1f381c31b9e1c9a052c7fb039e1eac323868a8147015402b807b00fa01fc0299259014602943f787810e421bf437f89a111aa267444889ad03f626040bf811d12f2038410689ad015625f41da896d05a60e524b6c0e1041a04744bc817f19892246070852112e208bc106811d12f205fc66280e10fbe1f9c3f590b91122265246ac05500ae01ec03e807f00a649643f7872101c2047434685890de91a2e2b4801281c303844c28b0d0d15217e42f87d28d17266407089850d162622448c98d0d3316cc58040e18d322694070872113321fbe3618eec8d4b07ec4d640e18a4225c4070899d0db21a9234cc05500fe015c03e805300f614844b880e1133a1b64788925f0d321ebc4d640e181c21e7e4c084c903f704744bc83cf03f5190e3f7879f194e1d4446a41d9861a190a070c0a300fe01f403d805700a6029402a81d924b21acc07089a50efe1c8439589ad0fba0b243078cb881c3015402b807b00fa01fc029898903b214844b880a1014a1b6c07089950b7e198c2fa899109921e343d7925e83b31fdc3f689a503b226b201cc039100107ee0bf81fa8c870dd44d741d9814602940ec42d385a626420ecc72b0d721dfa0cac08f00f104760bf80a3014206544c081d9083a0f0408e852112e2027c050833d068a0dcc230411d823a190c4d2411d80f601f402a807f00a6015c29089710462262c10681d9023a1fd433489ad1312496435990d518de1c844d08b2f04c31b6c2b882608c8701ec03e805500fe014c02b852112e208c44c5820d03b2047435c8afb16162cd20eccaed0c8604747b58990823b06542908971132a04742d385cd0b9216cc4b6898503b2263208ec195130225d40bf852112e2028c04f80a11bde2be44c6841d0782407408e446181b24c520cac19508c22244576caf5131922462908971203a190e4b685c7131111861f183ef12fa1ec44d6419580aa015c03d807d00fe014c92c8461135a190c4ca819507c62bb20cac97502fe22440ca89a4912314844b8809f0142200c08ec11d12d9118632189950a4225c4230863519b9190e448817f013e0284052864301b2046c4b680fb131a2bc42644643912214844b8836f00fe01f403d805700a601545bf898b0d66190c5db89ac8c872bec32189a4912316fc4c4464381420294592896d1122190c3304b2592ea05fc04f80a10b9a047608e80cd13112c066f78af98c261322345c09f014a11b436484c482ff05fc5924195832a2bea0bfcb0115f205fc4ca80a1014a2244345931713192bee59b8eec8d1705fc4ca88910d1626940508afb1c121754571898495f714844b880fb127219b44c8468b82fe26544ba836512da0d3c4bc868b112301fc03e807b00ae014c05280550c1e33744d68613131a262407d8e090b4a175492c847f163a2612345cdef0c8714844b885c90c861b6c4c246438a4225c42d985c9131a190c4c2417f82fe2c02291c56f0ff622441f98635002619f4291868a82ff05fc57ccaf912d905fe57d852112e225d41af898103a205fc4d281951dda1c8459b89ad0fe60fbc86584cc966f1c842908971013e0294395899d04621ab45d5847f0db2130c4c241958d8626620bfc34712ea0d7c4c0852112e20c343fd83570a0a06540bf4b35935a0cd44d04b2f930a1b247874afb95f62c964c0835f12e92bee57d8985161b170c4c44afb95f62c064bc834f12e92bee57a898d0a4225c457c896d00963b9a57cc36512e92bd62d689888a4326a4290836312e92bc6309866095db1ec44be452192ea14844d44ae78bea1f1a290c05500fe015c03e805300f649640fe86cb1c850b4e1c9828d1ac640e406b815515ce004c2908d70840b1d0c38886f50de61e943d1820505a614e4288830f00262de403c87c702e62cd40714415814602841e1841495d7040c83d49698d5a41ec1a0413982721b0c55e4247848e1972462caa10b7e29da3c2c30700f105fe0e888c50ad235dc3d58d7902fe1e12401c30d0ff604f21f8c7f322be1fcc16490fd0eb6004a164c7df0fba0fc431a4195832a264214fc6d71fb104fe2df8e3b027e160a0dbc0d7073106be4f68363157d065636b82ca827f08a47a34049957e2af4361806915422bf4342813f035e153c2ad829f1412299422e8abf154226b4490896903fa07dc4f68a7708ce13cc4348e3b10062a1c54a8813009206544e7804b15d506560db8194835f2afc55e81af053f17e453b41af8d861de43c082c900be102c4d689690cc6196c0d78111010e21d417b8f73141104fe55e8abf0d861a1409f846f14ed) (ReplayFast.packedGroup 6 0x1324307817f0fba33f42dd8a15151a2a241e1808d08e6468c3088f89122e105a2ddca2d0fea102c2dd8ade899328b420582a90f622a2454a87f50b7603fa154ca2d134a13243d882a9152926962c589a495db037454649a5952628b41cf835f0ede30ec18f87b11c662a541548a15078612e46328f89082e361412186ab016221ce07782f910e620fa264ca930ca20e7c50a83c306aa102c4828a7915822cac61d831f0972105c0f68e7b041a077412186ab05d2277c145879109910aa63f482a90fbe1d1407f42a993f60aa41e08a930fd228b41af839f082e0ba44d2871115bf1ecc54747dd9fda2d2c15442bb87f236b41fc86511fda0fe43a887ff0576068c3ee4add87f2183c7f64ad995261b2c35989df0c522a3254ccecd14ad29660758331135f064c64a49ad8b0e471c068433b86762b7a4d4c28d0025269e2f08660913f227c5f349a59c422d2a23dc8b108f51f7685a8e6f068911ee388874508f61f72046c3cd011a10624cec773133a21a24d0c3731429267620b8189083d266637e8c21151526561268cce932705ac3b1499186ea36024c7d0d9120d1ed635990070f69263650180cd1391121e03b848693171bd468287a89313071c07b8134930b2334501492d902a095a098c1ad026122c6653892d0c8222c24c0d0950c8125f60a8839492f3058c4bac55d00ca228a4b9c657083d05c60b88014827f031c067813e80af0c3436b80570d4500ee1f9803a92e329341aa8a1e92db296497d8a98874f27045168365074d2096166818f104925962528d5685b70dd416d4959832e067c09a42b384da0acc13749559ba60aec177819d0269251e1b98d4692871cc4230494187ce1d1a23dc7df08f61bca49dc099012a0bba49bc41516ca088a097c1c71a5a04ba42bcb7910ad24d638d87c6926706a4670492f85a622e4387492b8dfe291a48bc08710ea0be219cc33901790aa61ff82a89207101477948ef8a761692417c09906de1414417488991122a8a46bcab714060d3c50e47058e0a02e23adcabf15564354559409381262ada15cc72f163d0ab67d090550eba1d6c4a041b7855a2c1415c89d5036e13dc8e448d58abe485a1a5cddd13d60d2c51048d39ad21a3c34848cb951a132660d8a56827f132411f4053880a08fa018c03100a604fa44dc0531bcd2246029893a805b014c01643118062014c188437980a60de2053c03100a6029a2bec053006215f2434c03100a6234a157c03100a60aba1a8c05300620d42412c03100a62f5a1adc05306b50276018805301390e160298384904300c402988ca836300c40d8408980a6022240fc0530062315a148c03100a60a4240ec03100a63d1a145c03100a60a2a14ac05300620a5205cc0530171206e0299076870f014c1c341098062014c08448198062206a07ec053006203f214dc05300620a6a407c0530062226a028c03100a60142083c031020d203602990dc8187014c06146b180a61ac2405c05311ad20160298804900f014c01891808fdf014c70647e58062014c763479f80a645da31ec03100a618f23cec03100a63ba23c6c053006221a23b1c0531e311c9e02980310ec51c960298c868e2b014c018880a8df7014c0188e54815b014c056457f8062014c2bf46bd80a600c448b46a5806223ba34cc05312e51a3e02989928d17014c70b46478062014c71e460380a600c471f45e78062263a2f0c0311d6515ce01880531bd1148601880531d0513be0188806899300c458344618062014c56e44158062014c673440580a600c440c43e18062014c40743598062014c40f40878062014c04342eb80a62032169c05310410196029806484af014c40e424d80a62c3a11fc053186908ee018805307c108be0298b40845729144d38a40842b152c32741538f52420c187404980922aaa00cc01920b6054a00cc6fb0a86192c27d8095003208ea102c6d90c0507ee3c186bc83871ebc50e417f9bb62a5208ed0610d5900de3f8892d006d03863d88008816f085411089e481572e8454140378fca004a019c6cf189500c64aa894712ca00dc49580e1125e02ac4ac82eb0062250c1c0893706b200ca01bc94701562564070892f023a03744a18955006325942e18031006e02da070c96501c21b2c4aa411d85d62592070c96501c20d8c49940e1849a24ca06ec6d9094617542f340b78d92398a055c96524f21acc4aa40a58daa11c2051ca110b5a284a015c715080a0b9401540a1a2f629542e18a66813f210c4fe408f851e0a1c0a8814709de01e203fc095012e2754389407b8fee1c44503807b013e01fc3e380a10de61be43a38a931642023c3ce8935016e03745fb40a195261fdc3888a0700f6027c03f87c71642181c12b8ad9011e1784185801317ea1e745fb80b680f71fdc388807b0e861bcc03f87c70a2a2a4c6b88b210c0215cc786409f8fee1c4403f87c715260b2c3028b210c02240a047c7f7059639e4590407b8e8601ea03fcb79152618143c6407d8db63f6203dc7f70daa1c447ec820480af32dc29d87aa80ab131c958401f80a6007c0188b1080a726a4051899500aa015c03d807d00fe014c92c808f0d662674364898502fe027c0508699131a128c4c485bf1bde183c2ce85a50baa1182051c05500ae01ec03e807f00a6496404786c9130a1b0c4d2857101c214844b886b3133a)) (q (ReplayFast.packedGroup 6 0x2a5409e87f3193624a47d480fe82bf1fe40e7815f152204f44fd83c513be376c1da87c71516241c77d8a8f10fe1e3c2a283e4878b2a4c4fd84210bea0f1453489c1116e171c2c244218ff2073c25c87c6839f108c0e7842088471bf43fc815f15222a4c09e8721084619f42a786650ef1108e305842195e610e20afc13d02be1e1c3c487fb0e362e645bc860b039e111433e83cd85ca06a42a5801282bf27ec1e68a571002277c2b887fb02be1f1c43b839d13823ad4534415f879a295c40089df0ae21fec2fa890714d20eec18587ad0d5e1b5454689fb152604f43908ca3162e27040af8a14879b27ec5498a8b0d920f344ef81fd16a229a2208cc890f8d0f362088a8b0ff627ec21887c7073a0f341ab88b7063d0f363fd8a8b08621f1c1da8857061a04f417283cd08460f0c210852303521022218c9fb152617d41e28a69138211b46884423827a0b940e4874700261d4449f43cd8ff619a41e644118ff627ec549834f06c60d9450a89df1382200c0e883c50a0a223c1e1c7fb110a215a164c1950de504f654583c3027a2a4416487fb084610c4208866b0f361112218c423027a2a443fd83c3152627ec4c787c70dfa2e640e78445061a3dcc4ef4423827a2a443fd8a9313f60e745bc856f0e361ea41868cb113bd0b263fd82c916f218242b7871b0cfa10d43d442c98ff60b242088b990f36365a208c56f0ff62ff442b87a121c50b263fd898f0f8e13545cc413d8ff204f4164893e86f7277c155cefb151504f63fc82c9152a376c54987f914d204f43b783c3076a30542b08395120e1f1c2158af30c1e1adc0e7887114f2111464a8da106de0dd424b4195851a0a1c047801309d6343c0ca413d8ff20b244fd8a9307862a5426489c1027a0aac1ce8fa714d10aae54987f90a9e1dbc2118445039e19c403c87c70e322a3c1968ae9151504f63b7854f0ff20aac3b7854f027a0dec1808b7908621042264c76f0a9e04f41bd87f9078607441ba844309730ed46ed437b8ff20f0c6ed83b505560dea09ec7f90a9e1dbc1e189fb027a277c2ee8a951bb60ed42118a8b05563bec2228a8f039e21fc03c413d827a1fe41e1836f08ca15ac02784b9099a104454a44b986de119403b8301045a333413344658ff22de42f78441039e1e12208ca930ff2153c3b783c30ac615ac28e85110026295c0e486cf0de6111c1968e18827b1fe41e1837103a204f42218633084d0f0e54989fb07860d3c50a83ef079b0f8c0bf43c58ff2182c483860907761a721e1c3cd078610442328a91078a4472232c411079a2a541e0876f084e37ac062843907c60f9450a8561120e10ac197860f041a07a491f8a8c88571fe43e3867d039e2bca213c3b502fd10461e68a95078610441f2817e8847182428e87c687cb0f9435044118ff22a4c2b485650a7214ec2b18a5716f21ebc5478a8b14d2256c379846d00f21bf481381cf151a404c22443cd8fe60b221e1c42d05922a541e1854f084610b415587a10f362ff2155c2e915262a4433287810efe1bf419687c70dea0aac48343c38856108c21382d7085a0f041e183cd05922a521e6c7af151e368418389070cfa0514307801303d2151c54686ad04b21a8a1e1c3c305ae18d4211842d131e1f1c1e2c711127d0f0e2158427085a19fc337867c874f29e450a8a931b1227021c4c56b10ed0e0e35b8ed4866b0f3423042a9979a0cba11ac6b9070506160ef877f0d2214a423040b3864e277c45b8373203a34e453c8a8d0e561a4c94180b282e30b7c1718741072605c41a241418a9608c43ac87d50689034e3f58335119e1d9c3f087610c6902ce0ee893681630dfc20580b311ca2a541e18a15078a0f1c1e08a9318760d7c1cf831f01621dbc48280ff066a2a240a080d3083e314417a89df151607dc0c2860f15c60aa411a8a56830b36440c28a8c85533af44d3423595122a4c56085cd062627020c2c9df142a2a4c48287e7027641a439080130d26083449b82230f7a1e9c42d83a7070905063328a9281a702cc2088a9306be0e7c18f816106fe102c4728a950786285407f833515121ecc1e283c7078230ec058814114ae08d41bf840b0166239454a83c3142a03fc19a8a89037627040d68a9306be0e7c18f80bf06e6251c1898d8f0b4e29e406c80d30b210506549890518e6156c153877f0e421f9c3078cc30a1a08fc17582d3080a22a445c85350bfa2c7438740b3952630ec1af839f063e02c47c48419082e0bb43d98a8b02c20e7c549890503ee1b0c1548f0b071206140598141108a211c42084ef05d60e14232868485532a4c361890510d6219416983850d0a11bc534424381ba2702058c37f02fe2a441bf80b10c1e0aa4544862f099229e2058ca91073e0dfc549835f0a421f7450a83c30992023461d831f097231947c484170d56090c058810d10e5148661487dd1429077e3bf877b054e141c12640d38b16183c516839f15260d7c5448ac11bb22cac30884c91522034c1e083c50a421f9c39081df083e195432b86651f25077e51683c515260d7c1cf8a8909922a44595858b15820bcc20881df09e629a20efca91120a1784331868b14d1034e549835f073e0c7c61d84bf1f12105c6c282ed010e21ac06980b307121ecc78540d386b2211c20288311526241406981410c8e077c1c444c9945a0e7c549835f0ede) (ReplayFast.packedGroup 6 0x16b47cd80b10ca2241413f823f0ec644647d18c9f0d7a11b405f88b7063a221c52b8891105a175c4ef8fa506e6251c0258133035a036420e8c950c3a1e72082ca9314d200b453c85ad0ede2a2c3328666812329a4549813d148600b453c835f0b5a02440458c5901d23e6c3b78a8b0cca1c24393409194d22a4c09e8a43005a29e41af808b1f12316407488331faa16b47cd876f001e1944482824d0ec6212c7d181bf083a10648c6879d06363e945848a950fd6199404888d31a122a32059c18f135d022e4fd813d148602cc3f58a9507a60f441e78a69152600b453c82d90b5a19444828a8b011609fc384815f049a1d8c41d8461193e38ec1d0408b93f604f405987eb152a290c1e983d107222a4c01682d907821dbc5458665011502ce16c83c1001e0434059810514d22a4c09e8a43005a29e41e085ad0ede1944482839107a20f4c4729045151619944fd84ff0116057c04680a505363e8a0afd1c7019e1a0c190408b952629a409e8a43005a29e42d68905024a1a1c202808a816729a4549813d148600b453c83c10b5a1dbc007890502be1f1c3f086fd152a0e441e883d315161994092840513f61a1c045c1fd0166022a0afc3c1001e057a082c3c1001e04140afc9070fc20f0409e8a9511ca21fc49f410594f22a4c09e8a43005a29a40829119081a0e741e085ad0ede003c32887c70dfa1f8454a83d107a62a2c332846d08de04944818780820b0f040078105021b1f8454a4105873a17d43e386fd027a290c2068a69152629e401685ad1f321dbc328890507a20f4c5458665024a1e042028f9d13f602941bc402d827a2a440168a1514d2003c5218651152624143fa8669152a0b6421c87af13f62a2c7168ad901fa29e476a89c1116e171c6518bc50cce1d8a07ece2d0b5a199c04680a51f461af414d868707521fba052c581178a1d8a046c5830d1207fc3b1408b8b5a3e8c5e285870a1238b411f404382061692016c9fb152604f45218355152229a43288905016228b43fa8a8b0c862a541e7804314ae170c4cc846d1f1200b45738582808704f452180b1145a190c54a83cf15161fd45498355064e29a400789050ae2010c62c8f8901b22e7453c84970bae19dc2fa89070f8215f4231904113bd010e2b887f514d2003c54985a70b5a171c678867714f227040e681c70f8a3a742cf808b002a4262016cc59073a411420c831f011a13fc08681611329003e10a81dd142a04f45218a9302be2a5407e80a514f200b4007860f151629a44fd8f0108fe010c1308a57119611b40828cbb13bd098607e813d02be2a543fa80a51176003c2b887af151e1c44130898a842b2a4c052821514f1077654980a514f2077410ac5ad14d107760af8a95027a290c1e78a9306aa029453c800f0c1e163c197847f10be08343568a8c81fb03f454a815f805a003c61540fd9522183c09e8a4301fa2a343958f8b142a0c9c54980fd151a029453c860f15221cac35d86b9027a290c3288a690b5a1a442c884910d2638ac47383e105b2228c0af80011cf624dc2c285871e6214242ae415f89220c9c48280c30d1e077465a89fa820b2a4c7808c9508fe036435186ad200608340338a1481fb04f4521815f15221a34549813d1486029453c800f0c1e194453485ad1e02325423f8105142a0e4467c8f8b166203ac7d28f9b082a0d647c08b65109e03f40df8225083a07743b98afd15150416356820d04622a2c4fd89df03fa1b1a052c13d148618bc54a86b7005a003c4fd80b1145a305421c402d801e183c09e8a43078206a4016809905c20b740528105152a193c10a8a151f1607a41968a8d211a13ea082c02d07f604f40b88a42814b00b41e08a93070e1f641ff8a15078a295c2b88105014a277c8d18a8c878b2a4c007802d070e1f643178a7915160fec51683ff142a04f4521835505ae0b041e0860f120a12d436485b718ca03ac07483c5080e277c36b88ca880f04f45218a2d12c627ea1e2cebb0f4a1bf415484ef1f9210521c3c02d152a267c21c421587ea376a016c1a90782003c09e86351646348c54a84070a86151c0168a910f5e3564547404395261b2c35989df0d522a32016c13d14862a4c1bf800f0c1e1dbc16c86650ede2a4c54a89050f5e07a45478a8d0d5a083411886f313be1bf45798d131c02057454580430d0a3dcc28180ac801f152c10a87210c1e003c54a862f0c6a1d4c3b0875d151a2a3c5488a930d7204f45218a79120a2a2c37f8bd31a6a295c4ef8141145a034c50a8c5b15d24354348845d0a9e11fc5c68386801f1c8400789df078a2a445458a930da204f452183690f9224146f589fb04fe3cc46478fe503fa141c53480cd019e2d44016831c878b277c09e8a4315261c843078905078a2a2c21c87430e921d1c4fd87d314d22a3435b81831fca0f44748869114f2031c34743c593be2a4c3658a8a801f003c6ed4171945a050605889fa801f04f4390860f001e0e443e9400f9526152c390843902e20504545800f151a43540d38cde85b304f40e7ca4302bf2a4c1af89fa827b04f40af83cd0ff2073a10ac2e50e9d073e0e7813d02be0b6410a81a3170605fa16cc3c5039e057c09e86b705b2109c22243c5839e04f40af854b0392004c16f8fab02fd073e0af813d0fb618d416f875d151e073c1c9904e839f0ed4827415f82be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150c52b86f30dfa00ca01dcf690c8100b6047817300162a34549800f0b1619143f6802d07822e043ef8dcb15221c843ff8a8f02e22a2c37f803b0cca1dea01dc9df00162a3404582e900760e9a0b8c00f011e162c32287ed00162a3401683c11b962a3c5c08a91055627ea016ca9313f6003c0058a8d011e162c322808b142a0d3c197820d005a0fcc91f82ee805b05c44fd800f00162a34047858b0c8a1fb45c08dcb005a2a420b8c00b151a003c047858b0c8a022c4fd8a151526345c24b87ed02e6277c1ba81710fbe372c3ff81c505f60ed407f417180162a34007858b0c8a022c50a8a9313f62a242d9834f065e083468b80eb1066102c48283f3079a0bbc2a3902f15161a9c4b78a570d5e1b5c5478a9118b61d947528ae32602226a047c00b151a2a4c4fd81a7152a05c40478363037e277a047ca9313f6002c5468171034e2a542058905011e2a446ed837f0052277c3688a8b038f07f4044408f94d22a4c0058a8d011e29e40d381731e0211fc49f817100162a340d3800f0c521d0c3888d59041e31f437a8a2d032a25220b8c08f14f2002c54681a7152a05cc54989fb142a0d3c3d88a2d038e05c453483c107ce3c0419786211d41071e5488173152627ec0058a8d033e0d3c0d38a9507b6023c53c800f151203cc205890514d23c9c7a984f303822a2c1a787b10d8607fc04441c18bc2226c330417180162a340d38a950f6228b41da8fab072a10e46b1819511fd023e0058a8d034e2a540b88a150f6228b4047893e82e32a4c4fd800b151a069c54a800f037e277c1078a2d1ede05c20dfc00b151a00a46ed417380162a3430781a702e624fa0d3c7ed1ed22e9446441738c1e002c54681a7152a05cc6ed41a78fda34220cfc00f15122a4c0cbc5bf14d1061611887830a0a34da0b9c00b151a003c5448dd70c1e27ec549808f142a00a47b789df02e322dc7f28a8a811f0ed40058a8d152627ec1a78015011e12ac2548034811f0d3c2d280d9066608343568d7303f500d66b18395072605441468b22802b0f041f28bdf0f05002e54989fb001e2a24482800b14d216fc047801507820fa41f183e5152a2854293834f2346277c3d78d17065e2a3c06c821f044200d430c82290c8e40d4545403587ca0f043e981e90e421fdc1868711228638844774015811e002c00a893f0fda1f7c7d4864105be3eb200aca69001e2a24549801515221ae404785bf00160dfc4fd840b120a00d454a872b02e207a43498229059a2a2c0bc8e2505a621ec1d68fa713823dbc50a83dd162e23dc402818482e32a545488a8b016f183c3958a69001e2a2454986b90b7e24140488cfb14ae11fc2ce85a50baa03644e088b706ca045c32a86571ef21de200ac08f001600dc54a87f7076a2a4c3d78a8f0e22358c3e38a8b072a0e4c0b986b3032a005437987210e8e1a4408a8b6e811f023c549800f001602dc0b88dd914f229a44fd890507820f8c1f28a150a4e0d3c780848f1019023e007800b016e05c41da808f072a0e4c49f8d630e8e06546ac408f80160ed41ca808f001e002c05b81710c1a1fdc1da8197028e11142218b9900f2154428a86f3127d023e549800f1512002c05b81711bb21fdc53c8a690b7e0ed434688eb0e22358c3e38395072617d4047815122322d142c741718fee0ed41f481711fd902de0078a91001602dc0cf8a951bb207a20cfc3b50fda0fa47d481718fbe1ffc0d18b26816f2a4c5348a79001e2a2406f86b90b7e002c1bf89fb08162414059823b15161a4c35882cd08c1002e5348a8b001611b40078a891526172435989fb120a2d440ff80b710261a2c2c140b78d662d440fe846d06ce1acc5a881f703fe308423685c9098a13042838483027e161a048c46d0b921acc2ad8c81204e07f40ff8583098a027434590bc80172a2c54986b313f6003c544890514d216fc0488a791bb62a543f680b70d622d840a08a1507de337444f87df0306069c39084610d26085c106800b13bd05060ab8050816f2a4c4fd8a2d1516003c5448a690122376c54a87ed14f2413c5478a570d1a102c4828a9109a61c443a2834f00a201f41ea80b7065d02468278a8f02fe00d63f680911822457c01a413da3fe0bda08ec72b03d216441e080d9188e0d0a01bc7f1006e0e3432040378fe23db401b410d88da29a2048c7ed1091022e04589810122290c1f787ed1b962e045478a9113f60434118837a821b003c3f683ef0492227a048c08b001e260449d810d01220d140d387d70239024611889df041a0434549809113f631a454886d105ea092c0fe8a8a821b0fe40b840918116260400783470122277c11881cf07de1fb431f81a7113d02460078a9306d20db452189d91381022e0458a2d19ba0504521408ba56a0fe40f98f250ebe004c0458345033e1eec5d4408b93f63c943a58a910462277c1fc8d91005b0aac547400f93f604f4521802d016228b4048808b14d2003c15687eb151e404454585d112250246086809115190436086808b001e3b32048c08b021a174454a8091005a003c39581c0821b27ec534813d14862a4c086816186be38b2086c90515261944534802d012227ec52b8a8b020b09fc2e1846d15ae161c67980c706221d8a048c08b005a003c54986b90d9e2a64546408b93f62a2c0828091142a04f45218a9306be29a4045802d14f2) (ReplayFast.packedGroup 6 0x5c405b8a6903ee0d7c6f180310bea1f1c1ce83b9163221b43908685100e194c32c8244816f002c00a800f152224fc54a89fb148602c45168b1b07260f0403f8205151a07a405b8dd882e327ec0fb8a930cca002c00a8a911486052c49f8a95016228b4147817102e61bf4377868514d211742bf80af08b64bfc23f8cfb151905ce00a893f0016290c549800f151227ec0588a2d051e1ff454a835f120a1f1c1ce9045071e29a418f84ff027e02fc45b844b017a036402c8c3114f105c6549800b148627ec0a5800f151224140d3415b9526002c00a800f0ffa2a4452189fb0296295c49f8a89016228b41af8905063a0c8457e839d0dfa1c243e385f514d222dc06680311122277c025815104e623644a281e3041a14c413583730db2285410f8a8c82a3350c37c86f50e2615144ea41299526002c52189fb0296003c54481291bc629a20a5c35f1f0d04a63b7810d14ae003c544800b14862a4c4fd835f002a2a5408887af120a1fbc11f82d300ca3dcc43a88a31156277c094815b1382052c0a883d30722103c20283131a5229e20adc1bb0e4a17f41234151801e2a240058a43152627ec1af8015152a0444482823f0ede295c0a58151014e0e942024151802a2a540078a890c2e1f4c584873b15da29e20a5c015127e2a54007800b1486052c50a862906262a346ec8e2a8297005454a89fb1526002c521835f001e0f6c2398aed1bb104a64ef86db0ede27ec549800b14860d7c0078a89063a20240f681bb1382012c094841705d20be41388d4d134104a60058a43001e2a240dd89c10366005449f8a9507220f443148ad906261014546928314f104461d584bf063e1f3c75e410d802a2a543d789fb1526003c5448905011629a2047c309057d022e36482291bc630842368c811f7e0a9c56b81fd0d161fbc409855b253500564fd800b14862a4c0078a89016228b44828a8b01162a443f4801514d222c454785bf14f2378c086808f14ae1b242368c8109021d942c381f7027d04360058a431526003c54489fb016228b40458a910fd222c453c8a690b7e00545478a8b06be24142c9858f0322183c56e8cfd142a18f4546408f8016290c549800f151227ec0588a2d01162a443f488b114f229a42df8015151e2a2c1af890508fe0aec50a8fd50c7a2a34634862316a9022e54589fb1526002c521835f001e2a24058890504fe1b0c0478c5b0dfe2bf40fb814b021a04a40a8823f033e0e2c08884050e4606cc546866101161dd46218a1482a327ec77d89df1526002c521800f1512316c3618e250ab2215423593010e4636e452b8ac104862a32094c9fb1526002c521835f1c5a29a2088c865112a09e422786ea821b002c5218a9313f62a2c361808f0dfe052c57e81f718b609fc0588111025204343908865112a09e428086ea82232a2c54986c30016290c4fd808f0dfe0444307814b15fa07dc77d8c5b04fe02c45168461010e219c44b886104f2140437587210e463c941128a151a423d120a5c729163d04365458a930d86002c52189fb06be09fc0078a89120a064c09484bf0e42389411f408f95162a4c36187c913f6002c521835f001e2a240588905105a231c0868a8d011e0e141d584bf03720c7c839841f133a05a43bb86910d32197a047c10d151a2414549800f1512002c52189fb06be2a2c3e480b1105a231c547827f0136023c2308183036624a409481971d32197411f816907560c7a094c9fb0016290c0588a2d0c1e06440c98f2518b22852086c9051526003c544800b148627ec1af8a8b0f9202c4416816713be208c44c88c7151e1b0c13f808b142a0434094815b14ae138c2e4814b02a21bf4280868482cf07f47b98fe5063a059c1c2415b811628543e4800b14862a4c0078a8913f602c4463882d151e2a2c361835f04fe2414086812914ae17240a8860f1b220f0425f823f070a2154235850e82a3196c4bd8855047d04a63aa89fb0016290c00780b1145a1b6410290c10d460ff453c8ac108fe3cdc6c8410d93f62a4c0058a4306be003c54489050aa6156c2ac8a57047e081425f818307961182053c24d1fed023e35c872d1d19011e32d858f0a52029a01dc6b306be00340fb8bcd206a3af4344850b0fdd00d607d8e090b4a12a48488dff068a34cc094833902a2391a019c49f002500b66458247008e104c12840198b7e3c7439340158fd211ea005c00b151a003c047802d14f200ec00a80991b6500560058a8d011e00b453c803b152627ec0078a8b002a2a443fb80190c96188401989df0d9607f47b986fd02b61a240868a5680670c3436b8d7880331fdc0058a8d011e00b453c803b152a006418684b91c5100660058a8d011e00b453c803b001e083c0df8a2c802b2a2c0058a8d011e00b453c803b152a27ec007876f002a277c6ed83b51df62a3c0bf864b0956152c2a1923f1b421bcc00c8af307c625240b687b7088900563b7800b151a023c0168a7900762a540b98a9313f600cc390832d030a28541a787b1145a0ed400a8d63039e025c0ce81710069073e0058a8d0ede003c5448a930c9641c410285cf247e295c80982591afa2b8a019c00b151a023c0168a7900762a543d78a8f006605fe0168a7900162a34047803b02fe06fe1da8114834f17d40188a6882e312a4356895d04b647f2019c00f15122a4c32582050a96)) (q (ReplayFast.packedGroup 6 0x29245238cfb1499034e52691e9001e27cc1b289b9068e377c0158a490d7211fc7f481fb147e098c51280d314a238dc349820d051e11742c383190d12291a147c5d7009613642b585650a6241144ea405d80ba0a6a02fc613051d016e02f805a8327254c0c94321866e0cea069c3f901a5002e2f8800a862317b400543098c0e002a17dc5e5001505260a4800a85c3178c005414f829e002a0aac15500150b76276800a85b3181400542d78c76002a165c62b00150b26313800a857f189400542bb8c02002a159c4f700150ac631b800a855b13a400542ab89f2002a14ec4f1001505b60b6863c85371424188428f8e561f9202dc05b06b509e614d831e83bf008c0ef403d8db200f213ac04d053909ce1588aba84c34024554425fa25e2ada09fc6b30d0d0086010813e80ff1b3403f42538db2094a012c0251039096e011881a844f175c113425987d633fa069c64301a500e63fc80388493174474e4195851e0652122cbf11239090e4b88aba8147028c510423b8fd6177209cc139157d08b65778a20807f005401f42179a9629d210ad261140d07be0f78a8483f709d452741f5960628e20f9d0ff156107a66318ab683cf48e453141e38f2a2aa20e7d23514e906f68a58abe833b482c55f41779b922afa0b6c94d1239047644189ea821f2f8c48e40f7a3d2377c4f98365137208b4025802b068e0cf416b810f04dd02d601590ff0d72331c525402b93e60d944dc800f1bbe47a41a380b5005628f205ac04b0bae262405a402b868e47a46ef89f306ca26e44b091e91bbe27cc00a920b22ce0d1c1b289b90a5e12d400a82310056289469c8c1916fe25a486f8d2b1dee129c589924880570dfc0158d38816b08c40258216801f377c8f48347023a0d7c1b28a451372003c52480b5025a28f42e4852f045612dc2978a4104621ebc5258b7f01b203dc83d8be10b2904b602586d9039d02d68f48ddf023a0d7c0078a4900e20674310400f823a0d7c00780b5148204741af8365137205dc6ef40b582da04741af8a45016a3e3c51e400f823a0d7c05a868d06ca26e46ef91e9068e247c0078547096206dc60c901d03f6067a007c12d023a0d7c6ef91e90fba482c00781b784c62892007c7af14961c447d9800b0e062c840db800e82db02d4346860f023a0d7c11591e906ca26e407d8ddf0b4a247c23f812d147a1afc3ee920b18ee292c0058711059617a4590860506121ee47e3412d823a0d7c52280b5147a172435f868d06ca26e46ef824123d229342ad816d01f604b430785a5147e11fc48f84c3008a205442681e30cc6062c11481bc83c717d40ebc5e9001504b68f4811d06be0d944dc80b5147a29340b680fb148a156c2e486bf0d1a377c1a38ae3198606b42fa81d708fe247c2618041192e04b42cb8d8b03bb17ac00541d7823a0d7c05a8a3d149a377c1b2816d137205de8f481f3033d05b652286bf148208ac6978bd11d4a2b8c397872d030e179a05ac68d016a043e165800a816b377c8f4811d06be0d944dc831303ba078c106811d06be07a4087811d1bbe47a42b3835f06ca26e41898a4100960d1c04b8a3f04562b0452282630b1e289423f84db08ba347c2c385f5017e002c09681d702da05dc05a410f83c6377c8f4822d021e083408e835f03ce07a625b8a4d0d721a3471b869283cf067408e41e3823a0d7c1b289b9068e47a46ef83410626077656080d904561644520411d9bbe47a41a389f306d626cc10a8ac113f2027c0f381dd03d227d402580152416085c87f81e3140a2b442c8811d0f6203640fa89f1235a0d0a10bc6d916fe073c91b84b283d308540f489f8842b377c8f489f306d626cc0f8901c83f706a42a3810e83e7377c8f4822d01f616940f6c66d001507a64fe85c90b16027c7c78a011bbe47a41a38ad30b21079e6ef91e9041a08c487f81e713ea1afc5d941e79bbe47a411890ff041a27cc1b589b303c62b4400a920b1cd61a4a0eed1e906be0dac4d980f7068e42741a1835f23d20fdc4af41ab8be6002a0cec01523d20d7c1b289b901ee02541a3920b00161ec451287af03ba292a0cdc6db261a012c0f38a4506262b045208955045606742a785670cc2004c0d680f7033625640d5419d80961b6c0ce84df012e11fc6688eb083cf1b6c986804b131215c45dc87f503d2004a0f1d1e91bbe1b6c986804b068e078c0f389890ae22ee43fa8e8703d315242a387a325e62ffc33b41e7868e47a46ef81e303ce482c02586db13fa0c4c6c3884313f225543d78a0313ee163c2d4800b08fe17d44918ae083cf1b6c986804b11b60c4c4aa87dc83c720dc78385d513f2175c04f85a723d2377c36d930d068e33b4005859101b207763888f5f00260fdc19f41cf846226ac1598f9f1a7106fe76a86b7045a067a0d3c5a50a762fdc257419f81f60dcc1a0418595762a7c558845f14c5016602c8184833b1b6c79941978db24a7a0c9c2c90de9061606a80bc82ff0f84461417386be0c7a0b8c9870bc100be0178a6082b74b4c523412983ce1212086c25f138d009e55f8015804e005206bcf39001502de06b800a816306cc1e98418811f1e741a4841f231a0ea4029400f876e0a1c047400b9526003c54481971516003c544800b14862a4c4fd835f002a2a54088893f016228b4482810d14ae052c0948a910ffa19940ad81fd13be) (ReplayFast.packedGroup 6 0x7963fc81e50e3e147408f4181802e0d3c8f48af3003a072c0c0830901aa27c20c0c0151cd903560a7870103020354155800a81f303e42ea8d8283cb0c1c15e9298831305ec0de41458566075a09bc3bd1321034e15982c903ad005e5108cf523d206240e8813702ea034c00b81e703c61b241a583470ff24a6417483070602241c3e386fd0f02153c0a2838b0cf905961e081648313005c0f389ef142e00540de81e314421ebc2e488ed011628420b2c55b0b921b2420587cf19862b8c0d68165031210fc17487810efe1c2c3848733038104de5108cf5068e034c8f4834b061a04dc3cb41dd853a075a09bc1e3144217d400b81e71f7e073a09ac1350dbe19ea069c015037a47a43d883b51415025e3d88a0a802f2884069817519ea005c50b8015037a0d2c0258097035a04dc06e85d514361ae439581e508ba1a4423f81dd09b107965088a2119ea0d2c09b80dd1436005c50b80d302ea078c35c89ef0b7e220434441dd99ea17542a781cf0b7e2f0c2ce4137944233d400b84c703de2b048f48097038a06b40698175142e00540de834b0816078c3d7866111ae154c0ee872b175e1ec40f28590812f2884069817519ea005c00a81bd23d2102c04b8a1b0d721cac0f18137158207bc26385910f622ebc94181e5904a1f4a09bc137144233d41a5804b23d20d1c2ea81d99846360a0c7c5d51b0603e402582b703f2004c18388dd093e01e428c84de812f288467a801706960374560809708fe015204bc015144233d400b834b01ba2b040698a17037a07bc36c804b068e073c04b818f186104de51080d319ea005c50b8015037a0d2c0258347039e16fc09b86d901ba07bc02a8097186211fc0c7c4db01b211747788d8e826f00545108cf5002e285c8f4834b039e16fc0698175037a078c116815d009627bc1b288ed08160d1c50d872b02f233ec5d783091c4a11fc09b81ef098e16443e9818f059a070209bc5d5026e362c0058c09183e13620d2c2b30de505f635c8f5a82f71ebc46b40d3a3d20d2c5108cf5068e1b6c0ec804b061a09c40f2901f24c6034a086c1d90db60c3417181f90e9a094a069c1d900960c3436d827103ca1dbc2058c3d17e6112403e8e7f038a188200bc34b144247a41a380d3021a005c2b58464821b33d40698017069647a41a385d703a20434183811f8ff2241c340410d8ff2111a00bc5d7068e0d2c02591e903a204dc5d881a51fd60e840bd84d9002e18b435b811f06021fe4866810c82f70d2c8f483470ad615940098301023e0436137826702f61fe408640178bae012c33c84d902fa005c36943a18696012c2eb834723d207445d881a51fd6127c2cd8013023e0c0413784cb0ff219fa069ccf5069647a40698b7109ca24cc0ec43918fee0c347ac871b17322de44c8429199ea0d2c328800f0816042c0ba81cf0b6604c40f387af11ae1cac5848733030e060c07981dd840a286a0c3c58f0b220a4420a834f01d220d45ad9191135904c679386130b661b3c2ad8ea515c62fbc7e78591030e226c49e85e6812f33d4328800f026207141a580970af2012c60f85770a3607740d1800a83bb33d42c5839121ae07721c8c347074d04c63288c1f02ea33d41a3858b07220e8429e83b10bb2079c2bd851b002a07740de8d8b0c2604c457143b1874214f42a78651183e0e441a58cf50b66012c1a38015037a184c47186610bea06b41d3cef903b90e8632885770a36162c1778c1f03ad0e462d9858b0ca203641c8834f098e16421c8c58b01b2210c2c8436386c604721c7c3e507290e3615d81d686fb28e43d88026867b02dc18842d59daa2294836867a82431fd42b8908305aa1f8c3d482e302410b563fa857121060c0c16a81218ae21fd41a2833d06fa048442c430f8026188474b42b5a13e3a5a04cc0990ad21d343d487a3056a1b5c187438b8592004a1c3c56909a90ab615681d686f70554165831086770cec009436d857e19ea1a6c34d13990d9e22c8ea8834306840ee431583560c4428a831486b70c2403c435783da0c421a1c30901290b86283850d11c504a61f18393208636ac2208d7b2565025616c807880ff0254094807e84bb1fdc1da83391f560e5418482d9128a0554170807904ba0ec41858013016e110422284a503aa04842d243418fee0c3413b8638867f25dc1fa823906fa0cf219dc1550729084e066835d042632d219cc7f722a50cde34b80d9182d0cce2ef859c865b040c34b43198fee0a7a14dcab70abe48f2131c1b90366014a11dca4d1256292a0cdca810dfe29f200dc01b14e504ee0b1838518e503de39b8b6881a733d41ab834a818708345c340b58ef6141c3bf402b93e6003c8f48365137200ac52082bf1da900ae00791e91bbe00ac4f98365137202d41a380c3147a175c0cd40c3801e47a456289f31da60d940158a49016a377c4dc80d3002a29442db86bf183633947e781910d2a20ac49b80010185034e23f8fe909ca259c52040b593e60d944dc802b149247a400780d3147a02d423f84891fd2290205ac9f306ca26e46ef91e9001e02d40df8a40816b27cc00791e906ca00ac52480d3147a03dc52686b9016a3fcc307813b1cfa294207bca4d0d7226e41c18a4117a21c84395823b14a1034e8f4802b001e034c07b829b04c6294214dca49149a1ae431a8c8504c6294479281b684c7))) (q (q (ReplayFast.packedGroup 6 0xa8450842ad870a09347bf8afc827b2bcc09e42a18ac209c416582c900260a34148c3f51a910a06140924f0e420a162b08283857e09c2140c72b14de1c84533924f0576158413882cb059230cc00989bd051a394c8078b1b039b073406a427185760e3414e82ab208a01e419e814f0e01099e8f080db04e20f041e9901507a221fc5308a730ca22a9c236826714e62a9c23682bf1daa29cc4e58ad71409099e53985c315063f3c88c91c706b222a42fd84ff208a099c03c427181b609c41af8a0484e3298453985c30dca2a9c2368fbf238e2a9c4cd8a611232320413988551efe1fba137ca59086605fe0bf873e82c3471c3b140db81b60dda08bc2bf0719036e06d8aa501b629c41328a5f0d9e292c48a8651022e280a06dc7af01b5045e0b0810481b7018489240c18182036c08b426d81ba279a135c1250d0a4c0437d426987560e12133c14f0729094e73389f28303197474c8180842b0a7404a800a840f00ac1b58456825b0dcc0964173929605cc42841f986be00aa0ecc079208a0a0c1c982bf040e13f40eb41cf8e8e370c80784f50502004a0dec97f12d906a63d78a8083471b742c4826a834334e45bf86d90641063e528836913d906263d88a24830b0f2c19a41818bfa05d617588a881f3071418687ad1f8e03e41d74011800647a4008807b02e905ee15586f2826b0f9c66540f98a3606a40d040758fee10948c984090f8e1504841403d838a03e2008c181069600440258003026a47a41a3807516f200f43e387ed037a05ec0e781d922f2035403c8b97050e1e2c1f2417ba3d204d403a8b79007a1f1c3f68188807b00540de91e9069601d41848079060e1f245bc8181026a0044049804b00060d1c0bd8285007a45e40f380778f16078a01ec04b0db20b0c0d28931002600f46654075830200441a5807523d204d436c81a30fda06f4025834702f601dc0c9829d030901d616c91e900060d2c0c081350022024c0258abb156201d430788d50baa075c60f8513053a138426c88d70d5e458203ac00305b247a40d187ed037a06041a58011009604d41a3818f03f201d423a851309a21ebc0ec8ab71fd6360c8bc8fb31a5907e63f687af156e0a7433a41d9a3d21fb4001834b068e10bc21e81e71f5645e203ac07500960764217843d03ce3eac8d741e78b1211e20ecc5d5009607620c7d1e903461fb40de800300ee01d41a58181026a0044049804b068e2df42168437087a063c5428ac10b1e1ebc8bc847f156e0e546b190c5016d068e16c91e9026a000c3e383b506f906167ca86f9124a09b20bac0150311024e3fc8175121221dc2b58b788023000c0c28093153e47a41a58181026a05d41da83bb16f22424001829b034a0a747bb800b03ae068c00841e3850e1e3c1f282fb072d024e0018185002a06f409a91e9039e00540de80031576298c46b80931599073e8d78193876a079c729875707ca0cea0c2c015037a000c5318abb026a47a455881850ff22a7c3d88a39076a073c0f18aa922a214fc55b8a851a8607b40eb831105661dac0c941e38b7a17d464581e283e317e42fb83ad05d621e20c2c003002a06f48f48185076a46ba0c2c015037a000c8d780031576298c8f4834b030204d40ba8a9f0f8e17d400a81bd15621cac1a38aa9039e1b748a885bd156e07c41f2878b0b12251413482e9030907c655d8a63153e156c414844283cf394c4a986f305660aac14e83e500260ecc4be41cb8e66250a0d2c757034904f609e86f282eb1fe494c87c7060e241a0b2c6f3251a04f614e8078821b1adc150409582aa1d1c0c94017821a01f2001c017069e07e40ba81cf069600545048181000604f44fe80950e4239ac12980dd0d46030e23f84ba812b025400b834f23d20d2c00a8a090f6227c41da8181068e094c0b280c3061203540bd40c3818601e20b2c3b505b207c41ca843f02aa0c0400981ed0559030e8f48017069e0d2c00a8a090f6227c41da834703e22e5a04ac1f9012a005c1a78214812b47a41a3834b030204d400b834f03f204f44fe81cf0b7e005450481750f6227c41da8095087a000c129816503c6030c5be81e700822dd20b2d1e9068e0d2c0c08135002e0d3c1da8095087a10bc0ba80c3119a21fc46b40c38096037413780c3140102563e381f1088611040e58307012904f600b834f002a282409a91e90f6227c41da822c800707e40e782530b1605d400b834f002a282409a91e90f6227c41da822d13fa099c7358017069e099c50085bf0d5e0d2c00a8a090302042c12091e9081605945de87d30c322e1c3488221082a021c41a8b5b10ea04f42498003089a26b209ec55b027a117a133c5bf0d5e0d2c00b834f11d2060408582410db2078c0f3846d1bc630842ad84c5238e1c2c496804482cb005c1a788e9069600545048181021647a41a38329170e280436c81e302ca079a129c017069e005450481f9039e04d48f489f90f6227c41da822d13fa027c618829106561f4a116c7f905761f1a0fcc34b002e0d3c8f4834703f207c45f941f9802e0d3c00a8a0923d20ed46764135826a060209bc30d17321fdc09b4181802e33d41a68a06826b00540c0401d83a21fe4579801d13221f0460183010d6e04d20f2c1d103c906068f48181037a1ebc3d88ab714722bcc00e81ef83960c2406a4181802e0d3c00a818110a1) (ReplayFast.packedGroup 6 0xeac067832303ee088c5d741638c1e0514009414d818a2ac4941891d018a2ac425a865111ce05e471680ad05da041e05a8174815b1184202824d070a11bc680408d87a20bb48398163016a02b2040c02b1576006c39580c5156100ae1bf801b0ca2020447a8a3f149a291c52081fb0d860314524802b13e605e4044827b0cce07dc3b1857c8103006c372814d011a066c040890d14fa27fc2d681f911ce03145618aa304f64a0c083809b125e0ea4153831c8137142c28685828103066c046814d0036025c25a86510d86089c48089f903f238b40628a7f0d22435404080850f4e14cc29483851f161f4c798877f10b610349514081a1aa1b0c348809b01020f4c3e9818d0322062c68b8cd3083a1c9c17a838510b6222c11180050925026e86a82351c56026c30f88ad070908d636181670e2a3e2a113c6c3012e12d432885ad17de239c0628667044e0d1c10381f30022377c3489283175e11fc180820d238e11741474227818a0aec3618bef0b5a025c25a8651044e2804941830102ba3e6c8e38af30782117443f80790ad60a7429242278b5a1b0c13f8e2d04ae0c043b1883d0c36044c6518e3b1f1603b20cdc08d029a006c04b84b50ca223f410b8a6d14ce27dc0fc827f11ce031453790d5250620443cf816707a20bb43bf80b512f1059e2028167126e2f3413488ae811b053400d80970e56066c04680c515450236398872b096a194436187cb0f9a031453f89111cd607cc2d68f9b04fe3c04333808d04ae119c7dd419b818a29ba0cbc9db1f9a1b1a0a6c01b0dca194448c8a73154e2a0c50281f9018a2b0c07e412f8d6e3b3200dc0ff012e12d4328812f0b16006c55f8ab914ee2af455586c30dfe28247b9912513da11bc0cd814d15661de434887a7032d006e04b812f0ba2089c128829b0476006c8ed81f9179e1ebc5528aad19f608d423f8a1d04263fa44e442138b8e084a128c097025e089c2e884b5179e441c0ed8241049e2b0c2c58cbf0f5e292c5528aad140607e457e90d503ee026c3428cfb0f4e08d423384930446218c44942278ba2128c0cd8b5d03b60a6c11d91db1bbe2f3c3d78aa513ce0bd40fe86c704a2083402086ad0e423cc42a78d6b09b1076e87881db149e2adc554902113d5076e3d78aa514063dcc4f3419b89461744766890b0db218c435b86f70b420b9c90d810105be237c1cd419786c215745ad88a0825f025c32880a502be04bc55c8abd0dfe2aaa0afc19b150504be3288097014a0a6c8ed81f9003608ec25a85ad021e2f3c89186c30dfe1c24097815f155a093c94188e7060104be14d810f0b5a0dfc04b84b50ca21b0c37f870b0e12057c1098763011a27242be8fa304f211742eb81db017e0e7444889e70db204b40258227145e065c26e87690b32127409740a5a2360a044908a5114ee2af45558a87141206748928afd08de1e347d18e2d01490a060d4894b179e12d489186c3056e32fc2d6877b0ef2239c1768f9d05010ade3618bef248e39a42d681f904fe199c13d86870d0a0a863b186bc8503049448140db913a0a0204bc2a1012e2afc06d87b114720a0e15b82bb022e0a0c15f8311028a0aac1db828702aa004c05b839305ca472a15bc71905050a8604b8a63150a2aa455d8abf054214fc55842a1812e036c062917884e300843b18584818b0aec0624105907210141e580ec812f025c328806114ee29942e191c715562af453286cf12420414504426786aa10cc52c881e818b0af4062426185a229dc4908a87238e02cc40f8405070a409a062c56104e204f416582c90772053c5634097812e28f45238651147e2934011c5c30d9e008a04bc0970792099c06d80090782031443f8282818b266c1e783d107920f4c1e080a1056e03141308a31145623c41838a2684c3028432882a104c223e452d8a5505760af452e8b6113ea07e471683218cce0c02130c2a1014221fc483832104c20af63ac8757057a0b8a190c65100450a8619082a1141d0c8605082a106410ca6202879d070a1dea190ca19142623b4183c46d1f9e471c175c405070a041a062ca5314da299c92786b5018a29bc13887590eae0af61658012856f02843908731080a031415e82a1146223c415b8a26857b028450c8a0f11da0ade23691c70579031615b8a28812f036c04b80c50f621f4c518860f057609c41908260818b036c133809705d6266c18387b10fa6031430782bb0643045c1888145053a0aac0ca814f016e411457984ad12a50c1e32880a10cce008c47c8a551f4a239c1808f9b06be27d2180c1070f3a1c2c0bac9750efd008e333846d1f7e308464091c70bf61c2c011817485d729b4175924f0fa6183c15d81170622051414e8195029e0554822839315e6447c00942eb94a6299c35a924f0fa629bc307827185760b8c2b0827085c71d643ab828580260554188409781b6025c390828503990a061c2855d0f3a1e0204bc0db04ce266c14080970e420a840e6c7b10189025e32881cd012e0b8c8f34097812e0bec8ba42e38142072c1718e06839b1c841758a7d1432158415d813d077230cc0e689c485d71c8417581830ac209c409e82c90772053c1df801285f718740758c9485d7028439987310ca2072c20282e311f2283c1aa8f9b0cce0ab2171c8a708da3efc33391c70bf50af61c28c2085030a049278721056f)) (q (ReplayFast.packedGroup 6 0x1a34029892702be026c68f88e3021e13cc309846d08ce058c11f8a7b1e01014e029894a80df00ac00187fd00d201bc3e3839d22462b04007894b00d221445ec868d00a6249c0af80b1186213cc09080710f5e2ad41c281731072031c07640718c262f64054806707b603a40fe81f7051501be015800300d21bf44a5912300a701a4428807103b6090402984b5014a04b4470872500dd014e4cd88d11eae014a038c06915823c1c008894b048a466c0d48053014a2f3c6f184f304fe1b0c3d78125143a03cc37d4053958248044cd85b1179e378c2798c750c26203a015c003197e01a2001c099157e073400181130056026451c809923d900ae04c8abf00060aec02980711cee2ac455487f501fa02dc06d812f14c61f1c2b781530d6a2a1415f802b20da19f204cc05300061fd404c871101a229dc0c885a70b5a062c5434191813203440018aab027228240ce8a7714a2248438886e50fea1dbc0cd8a3b1c5e052c0c8809b0fdd066e001811301310646343868510421e342fa8c45063d062e15d82bf05aa1f1a0c1c28702a10486066901b052a0c92068c00301a2026604c8a7700a6000c0c185a70b5a170c5438a65024203fa0c1c0ff01322aac0c18ab30d662ae453b8a0918c21d940018a09033a29dc528892100a6194407e80610b0638b43b1418381322aac528805300061efc4f68071031628ea038c00300e2014a090c8a50fea15c4124801307ea060c340812117321f0c6aa4183920e1f1487441618eca08fa04cc05300061fd415d8099057e0c4476a925b0cfa15bc07f80db85761fd405b9134813303fc15d80030132014c3fa80b70f8e411407e815301b6292c5238a49148228f439a86b317a1054e370848681fb0aec3fa80b70f8e41142b7812f03060b24090801281b715bc0a980db03f207cc4fc8c6b02c203f20a9c6db0fc6060c3d1830305921db207ecbd113e9026602980990005038e4f88a2715fe26da04cc0ff00e31fd415d812f0c4201c405b87c7076e411404c820b0ade121c119830f02a61a7c89990b705ba149205bc12f05762e643e1814f21320e2c18840538006014c55f80b701a3044c0e640b7a236014e0018053029a000c05b87110fea1d0c07e86f50012038c36b81cd155627b40c58a50816f02dc02980030fea0aec15f8117062206441b380d08323349449a40b78006014c05b814c82c33bd44ff414d8fea0aec15f81170622495c48f80d1831a16942e9891a816f014c00187f505760afc09783111a16053c05b81d90ade19dc33e85d303a5014e02980110ca2053424d81cd14a229dc5558a87144628247c48c59027216b433380d0829b000c02981138e221fd415d8215226903f63a187110fea394c94689070f8e41142b7864d0dae262a029c113000603f44908a5114ee2aac5438a23157216b41aa80ff029a2acc50486b316c23f5463090490eca09ec02940fd81fe252c0b080110006044c3b7865103223f448918b77245e32bc3d780fd10a1064600186db0ae21fd415d812f22c6060c1648013060615b43d59045177d060e33b867d24ba0c420b0c11300061b542b887f505761284238801305961df433e925b0621053636a85710fea12842388013025f0aec1bd411381421944089892114ee29945558061157228247df86c90eca31840b041139296004400180db8ede19443d7885116e6297c5388aa515021b2407e402ba03a0fd41c1400380062afc06d91ae8037073455f4003803600ac0018207037e377a001c0030035025e14181cc8037025c528801b00561ec41418a24812f025c00d802b020e17440898183025e2acc0a6869108fe063615f859c829b025c00d802b0306174439082bb057e045c18888a5028a38242cf82ab24b6040457b867a825f04bc0a687590d6d060e04b802b01b6044c51d8a2318ca036415f8b9c829b04bc5758536825f128c74b812e8227036c0e641078ba21abc56184a30dd1036e01582830035020620e8cd7083100ae015819d029a00ac55f8aab157a1b0c5438a770b5a294400d80970ca2020406d812502261c2c38480d102c63cc44f6810716c22aca0b1c5290a563c02083cabf14a204b44e782131411034651d8abf0b5a2944490849b14463e6c1a980e9049a095c425883504aa1d8c61480d11f45036e00d802b155605340408a3b157e2af43618a8714ee16b45288921012e12d432880db03060f1c7cd810713da0814559875b10221ed4504839f115e199c13841078d8634d417a810681b72afc36185ad124212d432881910641020655f8abd150e29dc2d68a510dca025c58481630ca228ec0c68ab3157e1b0c5438a770b5a248404083c71f361ed4504839f0cce1d8c13c40818ca20634559872f157e1b0c5438a770b5a2c2449086e5096a21a4202808104c211bc06d81919c5e28220c6c721134627b40c5c963141105d6237876282c72afc2d68a511242126c5118f9b04ce296421987b501590536015819d00562aac55e801b06fe1b945048abf0d862a1c53b85ad124209fc13d80cf8cce20b411f40819f360e1462f8818805707340158a850102033a083c70b020d033e5038a7515522aec527891d0036025c0628ac3156205341ae8ed3139a27ac941809700360d1c56785d7009626240b18ed311ce033a0b1c2bb0582058c71540cf82f20d2404380ad10c2) (ReplayFast.packedGroup 6 0x26403185bf0086000c03486c31c4a043c5b680b101971f4c8be8f1d07a60f442a9832881631b0c712800f0b7e1f3c30c86170162186430b860f19da00d44d982530d2e107406c80cb0f39043e36185bf014a043c7c587d322fa3c744f783d307a209fc2f0410f8d86389400787cf0187186430b860f0b7e030c058c2290161030e4f7833101b21a5c2d28bbb0185019e001806900aa026403185bf0086019c038890d14fa43cc47387d307820f444ff8c951ea203641a2823116ba278c0b8917c80e316fc00180690d86003c03886c31c4a03c42df810f0fa63c741e983d10651043e3618e2501e216fc30c884301ab04443e780b18f3a2d8a033c00300d2019c50c90f31f15019e2df800300d21b0c007806700e3185c2a9917c80cf389407880670fa63c741e983d105d5019e30c84c710860f3c06a40558132018c2df80430056000c3fe80690e420154058800f021e019c48689ff0f961ec4518811300e20bcc1d48417083e0f040ad8d49006a0a340f641138e661cc420287cd036634341d240678e661cc42df80670e161c243b883a503962db408040679eae019a087c7210162023c3d88a3101a3158409e83090772053c06b91d10f8d023e07887330e6216fc3e5808f0e160342047c0f100cf1f2c3e687330e6216fc3338afd1efe043a02ac043000601a439987310e42026403185bf00aa023c50c83cf06aa27fc0338f89097e083472e86ad1336296c23f855b097a130c1d28469003d023e00180690e661cc404c85bf0d86023c476800f13de09fc3e587cd0cce043e1318bca811f1ccc39883cf06aa023c38587090ee6107413180a5848a23a2047c355079e1b0c39987310e4216fc3468f57055202943e58f1d0cce19cc57e8685066208347bf80251cba098c072808f13e90156021800300d21ccc398809900c616fc02a8a1914fa0f3c1aa80f31e4e3e6c92c8f8913fd0156078800300d21ccc39880990b7e015438587090ee20e940e5810184c61a2c33140f1821e240202ac6c3000601a439880990b7e1a347ab80f1142601542638f271e3a0d444f7827f00e21a144458dec81e31b0c7ab87330e6216fc1e7835505521f2c78e8afd0d0a0cc47bf802500e20394202406380860264015800300d229b410b8063249e036c50880fd01e21bf472981a503da004c01a832c81e34034078881681fb23f45608a670c26239c3e9917d07a238942a9800f13ee118413f81110499036e47e83cf06aa3e2c5de861913ee389406ac4bf011e1e741634063842e29b402180990056000c034806301aa036c50840f18702276a06dc7330e621c8447e80f105fe294c0ac80db074a1c2c3848773055e098c4bd86630fa205ac20d40f1870239744ed820d06d2065a06dc7210ab6172485f83a513b6072c11885ff114e1ab44de847f037603c42ab8ae30bfa1f440b5890e81ab000c034802b0132018c39987310e4223f434683cf06aa035417f8a5302b20e94202813b0ee60aa405240d58946397461c820d032d02961aa87330e62156c2e490bf074a021c43082251f01018e39987310e4223f45608a670c261ec451480631422029452989a313ee3f3413f8afd01a31c243b880a984c61982052c7210ac2184c6598ae30bea06b40dd813d137a0ee406a40638e42184c3d88a290ac21ccc39888fd079e0d54079813d039610140ae82ad070a018c1354043813229cc2df8aa7123200ac372800300d202940548a0501b6010c0458a608087128c06887590eae07b4021801281b728142df8919202a11443e980d90116183c6ad8a60815301a453985bf12321b942e58a830fa60f0480a8a05192a3d4406c83451bc6052c11887ef1ee627a2052c09914e616fc553891900561b9439080a501520344530808b1409034672e8ba3094608e411b81ed0b4a4434081810112ca004a054c003013229cc2df8721154e2464015868d0dca01a480a82430152083416786ad1cba11fc5308b1d0a5a0a5c2aa817f200e186478e87ee8153287c001806900ce2812052c721013229cc2df891900561a34372800300d2172c54180a5016202a4170858f1e3a003c23f87ef0d5a0a9c151820d0462092c4f440b18d5e2eac5ae40a98e4229cc2df8aa712321a346f1858f16123c7423f86ad0d46083411889e90dc60da425a88f3049a22345998494814b287c1218f01013714d4137409980063cac03440719e3a08fc2fb8ea6805700ac001910700d1014e51f85bf148900ae4a58003001e000c0348053049e2b0c5bb8bcf00e2162c795802b0b7e1ebc5528aad170e016c3488e25140638b404886b1111a02641e983d10f9e17848be4099a3322ef430c879d06c2107432a858280e3000c0348053179e2b0c5bb8ac1005601bc3d78a81154a2ab43098f1d00bd01be3d78a9a80a703fc029837f000601a40078cbf00de249c8ed80710bea448c2df823b179e1bfc384891504262724088808b04f200bc448826c80e3000c02987fd00e201bc0348cbf001e249c8ed87c7073a448c11d8bd90b7e2f3c37f821313920c7404581fd04da00ba038c05300061bf4037c06903b632fc037804d01ba0bfa037d19b00d221448b3824100de1b0c7ab8f2b0f5e022c3928a5f01ba2722037c241153a24641398c2101ba1c944e540538056000c034806f0bea0c2416c80790532448c560806910a2)))) (q (q (q (ReplayFast.packedGroup 6 0x52c126823f14ee0424012848b062e1a24230810506361aac7a2401f803229dc0018aa10b7e2aac55c8a511242002c3b7801f15661acc63087b3001e2144114876500aa0b4c126802d10ea204c4f6803514ca1c944e7802b150e0c4c511904905f2310c202873719a900ae35985bf04520154420876518c2095c30a802b02861ce441590d51022163410e8cd309dd00ae30a80df07c2118413188a30d16091a00fc01915562ae40018aa114ee2944490800b0ede00ac3df8177031e27b400f8a09005b16fc6f182291fca07f40328257019a1a2418e88a3102a00b2015c01914ee000c55085bf1556378c528892100161dbc511835500562144114814b00ca095c451881500d21b2c7f281fd019a1a2418e802d8b0200b2034c921006a017e532872509ae273a01ac5bf0d9211b47df8ad70ca64a6a015c01914a2288c1aa8a7700062a842df8aab1bc6248454382190c22027c114814b047e093420281851a9a3d1420e821b0caa15f200fc707129d00668b39123000600ac00f8cbf00de16fc78e800b0ede00d43d78915155a1acc00c86671406022c0a58a5f0fde366c45f87250626272200cc0030056007c005876f197e01bc3d78aad1c561acc48a85bf1e3a2a0476180df1bc6280c0a587ef24be039c00c4035997e03fc57287af0b7e3c7448a8aa503d2492c50e8aad1bc61f4c3da83db0e76468c169805e803f252c891802b003e32fc034800b00061ec403887af146a00d416b81ed0c4208e41fa82b480e316fc01580031e3a002c3b780f10f5e2a0407f8ec30b1e03646f1847f1406022c0a58a5f0fde1b547b989e704621a6c61b406980d216fc005876f1e3a1ebc48a81e9249628743e987211406378c0a58f8101161fbc1068a5f1ee641944f340698d1a002c3b785bf0f5e2a040f4924b143a163c04d87d28057252c891800300161dbc00f802b001e32fc30987cb0f5e24545018aad0d66023a033c08700bf098c43a80808057448c015801f0c1e002c001800f197e16fc3d8805f014a1ebc501924b143a0cc404580d914be135c34b405f806a017c2ff8e491e5d017e34b80d904e900d601a8697067e040c31080131cc212ac199405598c20582015c4cf003f000c795400b80aa007c0018069235e002c01580030ffa018c033904500be0c2406b86ed0f8d019e38b829d00b60ac4915405fa08a00ac579806680b70b640ee4055803e002c5588aa914ea2aec0018a9f149e24740348a8511aa3d4402f400b803e00ac02d80030ffa01a403887d30f620f0451c80550eb21d5c0098155072a0e6c82286f105b2002a038c02b003e000c3fe80690c1e1ec402a8a3905c60c2416c8af3208a019e0c1807880b7000c03487fd0056007c39080558f62034451c4043a3a2035a00fc043000601a4561801f11ea28fc5228a4d148e38dc52485bf001e27cc5d7817900761ec43e98089059a08a435881f703fa217443782f704461dfc1ee85e0807705e45d785bf0c2e18643d88089045207dc0568031058a450200fc043158600ac372800300d2003c5bb8f2b00ce00ec00f85bf00aa2a8c4ff822900b61f4c8be8e2b07a601c42a984610bc21e740ef882680b716fc11486170c321f3c7c4805b05da0ae405a892e80b7118402d868b021d01c62fb85591f25016e92c879d23fe0ea44b94055800601a401586e50086003c7958ac300ce00ec00f85bf16ee3894038858b019638942df8b770c2e186406a86190c2e38942df87b116ee280486a8cfb00b60234056846107c20404449855b06c2471a00fc00f16ee29b453789f701fa036c712827f21aa33ec508820d08fe007c71587d307820f4c0b383450aa603ec026917c803f183c30b86190b4a2ca406c80fb137a06ec0da811b0f3a007c1e8841c80773cac5618b7714e62a9c5578a050b7e435402a858b011e3c7471587d30076199c1e7903505a61fbc43080999ee6088a047c5bf0d22185c333808b022240d412687ef111a0d84813405594e6172c5418e2b25060152033c00300d200ac021800f1e562b0c3908e8500ce1cac551808f0f62018c5194067800601a40218e6b1d0a1c84015800f1e562b0c5bb8aa7155e1cec39e80550f62018c51b40558b7e172c5418f8f1e3a378c81a80a70151010e04c802b0dca000c034804311ea28fc5268a470b7e1b0c02a8067001e27cc05887b10116022451e81fd0702275a058c6c311ea08ac52087d318621ec404483c101b207f461b89d680cf000c021802b00d21c840338043149a000c034872100aa026451f8a470d8616fc47a822b1482163c23f86ad0462275c00787b1038e27ca02ac0990006010c51f8a4d148e00ac0348a0d00aa1ec4512800f13e602c403187590eae004c0f6815505c606ac16c86ed0de241140a840b18d8638942df88f50456290467c8f5301e613cc04481ff038101560218a0d000600ac034872100aa019e3d88a2500c7158409e83090772053c188909903d901560218a4d000601a43998731013228fc52386c30b7e23d4346822b14821ec40798f5318623c9c202813101d2061c4f984f3011215fc1bc404380860264015800300d2018c02a80670162003c061895116ba0e045af84031431030e4ff87b11462030c08981ed051a1d641484113806a0cdc4e240c3921a16fc50c83cf1f16030c2fb810f9d7e160a058c06700aa) (ReplayFast.packedGroup 6 0x151c29d8ef70cfa256c483402d955629dc00086c3141224843fc86510576031400c8a3b005a38bc28b81fd130638543b1911900a61a1a012cabd155628240008ab90f663bec51d802913d9003e00087f90016003c1a380bb0399003e0079123018a479a007c00f004900b61b78231211634dc12c89690a0a1f5c0a24025804a1b0c5b6800b10a2000420587af0f62073404480292211002e15d8011001600b401a804714ee288c5438aab141204e449084b50ca2031451d8e2f0032081428b81fd13063854921876304ae15f410888151c99006600c800080a71bf43418410808f003c01ac02d002200043fc8651006a248453b8ab9150e2aac50486ff0d8644a457e8c610eca011613d82a0806b448c0e18011014a03fc361800108160dfc1da87c70dfa1ebc5388a8114060bec333808904f61a140fb81ff08ce0422016cabd004b1ebc0128ab4805700041da83e70f8e0e540a38af2804b03148f040198596016c188885702922bca005c6511336002c4908a77157a2a1c5558a0900c229942c185871e6a05a4063805d0d0a1c2c3b1400b8016003e06281cc80174a9413286510f5e29c4552802314bd000600a8000800b10cc40f4003822a0bba000c00100160014001800d22f1000e0008abf235e002c0028711003200140058711012a000c007911f171d003e822839480071c4404a9045215a001a000c00500160004006800303122942001c00b000a000400686e50ede000c012892114ee2a8455588c5147604e40078a09029638b41cf831f018e1c9c6f187ee804b002c002800101c200363888095001a006616c8214801b1d04822839507320fdc143801300f20acc18480d6800f016c1ad83108003000c00088c500a6001c3d881f4800f000c000800d118a0f3c003400d942216fc50b40078006000446280070b7e3caa003c003001600140078711012a000417f8ac11ef62314026876f11fa29ac5368a1114de27dc2398331165a40d401287d30e4205ec4a9805902c9000600286e500161dbc00180011242294453b8aa11556288c09c8355000e2acc006849b14761ed423e8957043e00ac00c839f0cce09e443687ef204d00666f18018805706e41d184188033096c3f7813e801b0d5409c89210dca0dfc5048229206a033a003c0050016000c01f802b22d9000600286e500161dbc001802d0002126c92781b7001e029479587b1141628c44f88a33000e0cbc1988b2d0d661ed46f1822908e6087c00687ef00621f4c81387270b021cec0728602800300b4001800f014a0014372800b0ede0dfc0008a3f148a291c4f98a490d6640d40448667045207dc3f78031204e07c44364001805a000c00780a5000a1b94005876f15ca00043e687cf24660f441e7840114222864114903500321acc86a824d0fde2f3442e80988003000c572800500161c4404a802d001e0294372876f006a00040228a1913de1acc6f187b504521fbc813882110da17d41ce8b4306222e3c1ca4045800a002c38880950dca1dbc0038b2d066211cc06c800d0fa61c840bd8953017a02fc2c285f5067a08548228b910729003630b861906b2021c41f8875010206ec32a8eb90b0900060528aa3143628046f18007065e0cc41148f89049a1fbc41d885d117a3dcc00680450fa60f6c4dd800104490116307861906223ae47e1403580062b94002800b0e220254016800f014a1dbc5368a1114de27dc0368b2d0f6a11cc25f80250302217c3e981b30376163c390873b0ae605ec4a980ae804b1acc30786170c261864012835909fe215445a883f208a03bc0d58701055602ba016c003001e002c002802b249e126c05286e50ede3cac3d88a0b146227c4003808b14563dec513402b800a002c38887430de60a740bd80951ca6254c0b29045072a2e3c184833c804b185c30c8066803f0e6418482d924f900662fb8dc0800f184c17d87d31e022c24219885f02fd000600080ee800b446c00c8a7700062a842df8aab15722944490800b0ede007c78e800f1412001455986b318c21d94169824d10ea001c01689ed001a273c0128a230626067c532820d18421b9c3ad402593da16fc3b7904905f2310c230873701ee1a446b48a6508fe123436d85d50096008470e84dc801b16fc0668e450e49001e53b89210b7e3c743598055107231843b2876f150e32542d580df14ca029c33081b30376098c016816d139e1ce44f68a2301da012c86a86db06e63c7c13e400580322824001800f14ee294455085bf003e3c7455589210016001400386c90d96017a003ca770b7e2aac6f189210296093440982d310ea1dbc01689ed0f7e288c00389cf008a037453280611f7e320472284c50636196440440078b7e06ec0608cb50afe2b5a002c68d00322824001800f14ee294455085bf003e3c745558ab91242002c5438de30f6632547808a3b08fe052c11f888b001a1abc0bb86c90d961efc532872514460864003800503ee125418e8d29081e34fc7a2400781d2052c11f8865049a11fc3d9868d0006003c00581090afa001c24585f508c204146a684331e8a105c10681e1073a25ac35386eb00fe1bf43c887930f8d003653b85bf1556378c78e8921150e052c11f888b1e023254346876f005a27b43df8a2304323d4c012800503ee00343448b510d0e160424a8085008d009654380e91242)) (q (ReplayFast.packedGroup 6 0xf743e9402d95e6064c000402b80020ed40f74007800e00aa011cca50111001e011837f000e3734000840b005a24645538ab513d2281487881fd0e0900b60038023005a286450e8e9b13dd00b60038023000200d489188510f5e279c5a989c88047001c038802f0016001c01686130046027c8798a6713ba2d4c4df40238016001c0168dcd11c20dfc000840b00de01044e289ff13c63ad40118cb48083001c5ae8dcd11c20dfc000840b00da01bc0058007005a3734470837f003a0102037c00713b60074742899714dd00be0038e65000e37345ae88e106fe00042058071005e01bc039806d138901ce7a989dd13f22d4c53e4071943228444f789b5162a274a037c00b000e2d740168dcd11c200041bf840b005e0074035804100db26cc0e389b080d72a8c3959092808301045a980699cd6265c50040418002102c4f289d1206a01ac0f88e10805f2384000840b14da27dc7e68088805b2a5c50b8a6b138627f45a989e0800f00b489e802d00160134000837f01923cac0178613179e06a4005804d002200b41bf800101923cac017860f000e02943d788510f962a9402086c300cf00042058aa500762ab2020c011009a1b64251869701b2246c0d582f100821ebc4e4898d023100be5e780a50022000420587af143a272450183db1f4e32d42e082a503e206c2016c00f0057002c00880a50002102c5ab87b1146228dc4f88a29136e080436180890047384415281f0801f002c001c001076a008c0158d43001e07b408a87ff0006158409e400f828a0a12003c00701fe00040058007130a029490085df08160324036806700d22614016800f0c1e00ba036d2010b6a16c4468816f0c263d4c098406780162614900806700d317d40f54067930a0294900800f005e183c188891b0d2d00be0178bcf0f5e330c552809d1391003e3d7800f154901762ce859f123e246c0d540078016013c00380e0805b075c188891f2369001e00083b5004600ac3e38193000e10a421683e503ce1e2a003c6dd00020ed46b1887f1f560824101843b0345000e00083b500e6053c06b80070566000a015c02300021edc57982770056035c15980128047000418482d915e601e41438076803b000400e830905b21f0403c81a503c5007600081930f6e00ac36080628017008c005800114ee171c2d689cf150e0a24011800b14ee16b454380010b8e273c2e18a6503a2169c3fc801d049204340168909120e1f0417e911f088900b600081d10ff20db200ec0230016169c53b85c7139e170c532801d13da28245558abd21ee2ae200ec00106ea012c049801d03c9008e016800b0002008c02e82890b8a0924032c05301c1017600580010ff216bc1b880bb01c1016600082590d6d01168e9811c805b0174016805f004500b602e8ac30016000402c802d014602ac02285ad14fe2b6c4ee405d8046025c000800b0b4e02842d781d101c2000402987570aca158408f40238016008c02c4035806a29b202cc00b014216bc89e8001076a07443fc82bb045a0e2443b871f0aca0f9407a405380021fe41f2887f1f56241c033402d8002169c05085af0096024c1ba801c8047169c00087f90576045c15f818d0cee14441b3400b80021fe40058023005a01945558a0900ba2acc034805900a501a602e802300be002a033c02b1351019601180970015017e00087f90576045c15f804306220a741558efd12362b2a022ca1114de3a1458b87b1008901760058025004500b6083899a804b000415d8117057e010c14e8ecd0aea2de4215402380021fe4012802315562ae40168a0880b306bc1b289cf03a2432c1c140258ca2008c4908a77157a2aac55c86c30dfe0044504912918c22bf43b2878d063e264c2c24023a24600945618bcf197e093c00586510f5e2ab4348847f00460afc6a78a5e804b0094891403594e227dc06490ec804b073465f800b00020ed415f822d0f5e3b3437e800f9842297a005c00100162b0c007802514ee2af45438aab1566282401a8053035e0d9412c8059139d014e00087f905760064021801304b2145c0fe8d9b00a61a2201aca091242288c008817904f6055c5b080ad01d602cc68b4025801e002c01280010ff200d40e640599a32015600980438576034a01ac001076a0f8c4a480bb1f56358c1b8836f051a08f41ec4025800200948f382bb076a08b4579814f00850096000802515862ddc205803514ce284c4fc8a7f02ae1ec4333872b02f228ac58b83b5045a1bf4579817d02ba201201ac001004a2b0c5bb8035008e000432887b10cce00241da822d0dfa2bcc342868702ba07fc1504047942229bc74287b1132e011651480c913b500d6561801116ee280473589ef175e2d84408822f0b721642012cac300222ddc328800114e62a9c5028aaf206a073413d83b5045a1bf434281751041003e0058ac300021fe4328800f14ee2a1c5558ab315722824012802d957a00043d98efb147627b41b780ba804b28245558abd15721bfc49080112252318457e81790089003e005800f179e448c00087f900021ec43d78aad146a2ebc1f18949017608341b883d8801f002c1328851224600440e18ac316ee32fc3d78aad150209ec0bc928302ae0bec056400b80021fe4005800f157a2a1c5048025005a0d1c0d783650462068469b89cf07da14140e886c112d2) (ReplayFast.packedGroup 6 0x9e00180e0804b002c013802501fd009e005800106de0c343fb80270e8e0fb40cc8446804f00ec3888001061a1fdc3d4807d1ac23562012c00106de0ed41f18bf280470004005807b220d002e0028027000a441c00280270f920014005804300c9005e01a8023006e00043fb802f026e00e400b8025157e29dc03082ff0002160c2fa833901fd009601c8cbf006a000401187f7005e04dc00b8033004a00e417f8f2b22463a545bb80370f5e21440458a5e806700e414d40178066005a01cc02f006a0094011804100020dd409b8037061a1fdc001803903da016c5bc8797132211245f98343038a01d40e7874701f6069c8a1402f806a009401180370002102c026802f0082011437e8b9902ba012455c8aa1157e24845048aab14ee273c5598365019a1acc4108765063e1ecc0f84049804600dc0128035005e01040228b990e3a00043fb834301c200040a7827706ad0116000830d0db61fdc2b68b7900fa18e43e388eb05ca23ea020c001061a1b6c3fb856d16f21c4403e8f590e8e2fd47148bf6805f00d42ef80250046010402280010fee0dbc01788c103da167c2ce891f03ae3f840d54045804a00d400080230fee01740f6827701fd010601a85df004a008c01c81ed0b3e167402e8103123e1d1c6ac40398e2200043a491eb1ac20c1201bc037000100d60208023000200e4012830d0fee01141b78059006a0aec08b8311123e169412c804716720e1c009404780020ed40944045804a05340114041804600940a6803b80021c4418687f706de096401a8747002615a48a1403583920fb422340258076008c36b8001061a1fdc01280dd094615b45bc80350c421eac17386c4806b2fd47148696804b000401186d700761fdc012813707220c646b080f90c4100960008023004a0c3436b80350bbe1b5c4bb851f03da12a434b891b062900ee01186d712ee2f9435b803b002500f600083b507ca111201dc00103920aec18883c302922e6201ac36f0bfe013c603402580021fdc3a18711053d008e0118031004a00040118031006a096415d801900a900d6011805f0063001414d4023802a001455f9107001f003c00ec0050045003e002800f13d62aa455f8abb14420074014d02515610076002801d22f1008e55f8031235d003e002800b957e000c8d74005802a0012003c3f100010016003800b157a2aac4628023000e002c002800f006245b2007c007157a2aac0058aa114ee23140008005001e0dc40858a091242102c0148a65006606845438ab300921bf401a85f51a32096400982b30c92051201ac6c301be05e46f184f31c76160c2d184670c2a202a014c6e51242022a011cab90dfe0122007c00b000e2a8450489cf14ee0d942e68abd155624840114005800e2af4555800b000a2ae437f88c5009100160038abd15561b0c504800b00222484000840b000a003c4f640058016001c5558029118a29dc08586e5157a1b0c5048a2300222a84490800108160dd40018a3b1c5e022c532804b006a2a1c10c81411bc62acc36c82c30076001437e870b070a069444d854d002634a405f81c5080a363c06c8f1a800b0494002877a807709041748d4d16fa0a644024035809628ec7178375157a2aac55089210baa03745598049206a055c384824d0a9a02fc6a38133006a06b406c85f51a2e19743528662806b012c1ba810b081604cc16d80d91672345c18883d70c1e0702014c00b000e2a844e785cd157a2aac5048011124229dc011c049019a02747bc400f841e071a003c00f179e003c00387b1006228da007c02322461ec43618023001e21441b18020801f008c0008007005203fc011800f000e002c0008f6f0f5e2ab47618baf01b2083423b4029805244ea011c02323ce00c400340238f62008a019c0fb008200f449c80328047002c003800f0d8600d4018800106e2102c47889f100760d8c011403b945207d4478832700761154519847f0e5602445d78a270d6221f4020920d14561f4c05982cd07bd01062ea8ad4807728a408585ff034228ac0988a26806b002c795400f800e003c3d88a31224600c60188000801f002c361800f006a01141078020806b002c007800701fe00be000836f076a0f8c4a48d5f1f5620bc5cb88b30525003e00580070002003c107802f00630f8c4a4887f1f560a340ca8155029e004c57980790de6152c02d402f808a456c8cb89b7196a27c2007c00b0d86001c000840b1e56003c5bb80030f6247c44db89f1145228cc708817903e1003e1b7804d005206843d880e31451001e0708007179e001c553800b12320dfc000840b002228140018b5d038e27a2003c00f2246003c00386c306fe0044010cb6d0002102c3d7885122120222003c00f000e00440e1800b06fe3cac00086c316da03242df83750216102c3d788510cce022c114808914be07dc0ff804b006217d40f8831f10da008402085bf001608a411f88950d860004273845308fe00d41278aad00ce00ba01ac6d918720b0c178904703ad003e01a800f16ba001c015802d00d500d6008800f0d860dfc000840b16da00d44e981c713dd00d60058007001e3cac361837f021600042058b6d005600b402385bf0cce00ec0448229006a07fc020c083010a185c0e0403b80d2274201ac5bf0d8600042058089045207f40ff89e50e5600ec017c157015a))) (q (q (ReplayFast.packedGroup 4 0x2aac4908a0913da05dc53b8ab903fa1ecc630801381721a1a004c0030016005400280010fee083c00483b5002600741f282b109562f94250859d0b4a177c091812708920c2c3cc83430671007600083b504ba0e540a78b98802700440018fd100422222006cf2b1541002e006800b000600540098016801b002c00a8003001a005e1078008802700043fb83b507c62524023814f02aa0dc45cc81d5067211141858342801700540028a071552000c4f58abb003a3bec55b40038016000c0118015003200bc56440038046005c2ed802500460004005830d0fee00544298abf12422a845118011141229dc0018ab9159209dc009802700662aca013c0510d664122001c015001629dc5048aa112422afc01f8003025628ec028822107aa0cba011c00b0046009c017c001076a02dc1164027804e03fa011c00b005e009c000830d0fee005c07f8277004629fc00980338e9a128402b401380020ed401e83e50932004a011c0010016008c0128027005e03fc06483b5061a330436b8ae50f5e184c50e8f011ea611fc4e486a3026a1882017c0270d1a005c3e4800b01fe00cc36d802f035100ce00083b5061a1fdc1a08b990f82035c0a78bed071d00be34687c9037a184c3d7825e804f002c013801980021c4415d822d0e1a00641de87470279) (ReplayFast.packedGroup 2 0xc00a8009002e1c4400083b5012a007c19c400980122b0400a800b0022000c000840b001a00745558921141227b40bb8a77157207f43d98de3002500760058003002a083c8918003003a1b2c45f401d8022000c0104009800a00540018009002e000403189410039002600a800b0022000c000840b0012)) (q (ReplayFast.packedGroup 1 0x400c8001005e03fa000c01500122aa453a8a9f000627ac0058a2100022afc006807b001e2aec54291791be62734015802d0051003688d8009800a) (ReplayFast.packedGroup 0 0x48003000a00040218053000e006a004c0310007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2173218 : (runProg 6 (evenMask 217) (s2173218,get4 s2173218 0) p2173218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h45 h58 h59 h61 h64 h122 h126 h188
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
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
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2173218 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3318,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,(R Z4057 u90 90),Z866,Z866⟩,Z1579,(R u126 Z2358 126)⟩,⟨⟨(R u7 Z295 7),Z3613,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1034,Z4127,Z1034,Z1034⟩,Z1748,Z2487⟩,⟨⟨Z516,Z3919,Z516,Z516⟩,Z1194,(R u6 Z1912 6),Z2756⟩,⟨⟨Z682,Z3989,Z682,Z682⟩,(R u61 Z1432 61),Z2135,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3378,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z916,(R Z4074 u124 124),Z916,Z916⟩,Z1614,(R Z2406 u45 45)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3691,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),Z4146,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1778,Z2639⟩,⟨⟨Z559,Z3937,Z559,Z559⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u70 Z1950 70),Z2806⟩,⟨⟨(R u71 Z726 71),Z4005,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1483,(R (R Z2220 u105 105) u123 123),Z2904⟩⟩,⟨⟨⟨Z141,Z3441,Z141,Z141⟩,⟨Z951,Z4092,Z951,Z951⟩,Z1635,Z2425⟩,⟨⟨Z424,Z3824,Z424,Z424⟩,Z1110,(R Z1823 u164 164),Z2656⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3954,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1997 71),Z2832⟩,⟨⟨Z763,(R Z4023 u45 45),Z763,Z763⟩,Z1534,Z2236,(R u126 (R u122 Z3201 122) 126)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3505,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z992,Z4109,Z992,Z992⟩,Z1696,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z481,Z3903,Z481,Z481⟩,(R u71 Z1153 71),Z1851,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R u6 Z644 6),Z3971,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1389,Z2038,Z2850⟩,⟨⟨(R u1 Z804 1),Z4040,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1558,Z2304,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z896 u90 90) u114 114),(R Z4062 u90 90),(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1586,(R u126 Z2369 126)⟩,⟨⟨(R u71 Z301 71),Z3641,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1041,(R Z4132 u45 45),Z1041,Z1041⟩,Z1754,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨Z526,Z3923,Z526,Z526⟩,Z1202,(R u6 Z1923 6),Z2765⟩,⟨⟨(R u7 Z694 7),(R Z3993 u106 106),(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1449 u25 25) u157 157),(R (R Z2143 u58 58) u170 170),Z2889⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3385,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z926,(R Z4079 u106 106),Z926,Z926⟩,Z1620,Z2411⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3746,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1077 6),(R (R Z4150 u114 114) u124 124),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1786,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z569,Z3942,Z569,Z569⟩,Z1327,(R u7 Z1965 7),Z2810⟩,⟨⟨(R u71 Z732 71),(R Z4009 u124 124),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1492,Z2224,Z2909⟩⟩,⟨⟨⟨Z164,Z3469,Z164,Z164⟩,⟨Z963,Z4096,Z963,Z963⟩,Z1639,Z2431⟩,⟨⟨Z433,Z3866,Z433,Z433⟩,(R u7 Z1120 7),Z1830,Z2661⟩,⟨⟨Z610,(R Z3958 u106 106),Z610,Z610⟩,Z1376,(R u71 Z2003 71),Z2836⟩,⟨⟨Z775,Z4027,Z775,Z775⟩,Z1538,Z2240,Z3211⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3521,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z999,(R (R Z4114 u45 45) u106 106),Z999,Z999⟩,Z1704,Z2469⟩,⟨⟨Z490,(R Z3907 u90 90),Z490,Z490⟩,Z1163,Z1880,(R u61 Z2715 61)⟩,⟨⟨(R u6 Z651 6),Z3977,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1393,Z2045,Z2856⟩,⟨⟨(R u65 Z830 65),Z4044,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1564,(R (R Z2323 u105 105) u125 125),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z900,(R Z4066 u106 106),Z900,Z900⟩,Z1595,Z2387⟩,⟨⟨(R u71 Z309 71),Z3647,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),(R Z4136 u45 45),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1763,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨Z532,Z3927,Z532,Z532⟩,Z1212,(R u70 Z1935 70),(R u126 Z2781 126)⟩,⟨⟨(R u7 Z704 7),(R Z3997 u45 45),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1468,(R (R (R Z2193 u41 41) u59 59) u171 171),Z2893⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3412,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z933,(R Z4083 u114 114),Z933,Z933⟩,Z1624,Z2415⟩,⟨⟨(R u1 Z370 1),Z3756,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),(R Z4155 u124 124),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1797,Z2648⟩,⟨⟨Z576,Z3946,Z576,Z576⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R u7 Z1973 7),Z2814⟩,⟨⟨Z746,Z4015,Z746,Z746⟩,Z1509,Z2228,(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨Z190,Z3488,Z190,Z190⟩,⟨(R Z977 u148 148),Z4101,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u1 Z1653 1),Z2435⟩,⟨⟨Z442,Z3871,Z442,Z442⟩,(R u7 Z1130 7),Z1839,Z2665⟩,⟨⟨Z618,Z3963,Z618,Z618⟩,Z1380,Z2016,Z2840⟩,⟨⟨Z784,(R Z4032 u90 90),Z784,Z784⟩,Z1543,Z2254,Z3231⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3547,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1003,(R Z4118 u106 106),Z1003,Z1003⟩,Z1715,Z2476⟩,⟨⟨Z501,Z3911,Z501,Z501⟩,Z1176,Z1886,Z2742⟩,⟨⟨(R u70 Z667 70),Z3981,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1407,Z2054,Z2862⟩,⟨⟨Z849,(R Z4049 u90 90),Z849,Z849⟩,Z1569,(R (R Z2327 u105 105) u125 125),Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3372,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,(R Z4070 u114 114),Z907,Z907⟩,(R (R Z1610 u64 64) u160 160),Z2392⟩,⟨⟨(R u71 Z313 71),Z3668,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z4141,Z1057,Z1057⟩,Z1773,(R (R (R Z2620 u49 49) u59 59) u179 179)⟩,⟨⟨(R Z551 u140 140),Z3931,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1283,(R u70 Z1944 70),(R u126 Z2788 126)⟩,⟨⟨(R u71 Z717 71),(R Z4001 u114 114),(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1479 u89 89) u125 125),Z2205,Z2898⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3422,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z942,(R Z4087 u124 124),Z942,Z942⟩,Z1629,Z2420⟩,⟨⟨(R u65 Z399 65),Z3816,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),Z4161,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1801,Z2652⟩,⟨⟨Z580,Z3950,Z580,Z580⟩,Z1356,(R u71 Z1988 71),Z2819⟩,⟨⟨Z755,Z4019,Z755,Z755⟩,(R u126 Z1517 126),Z2232,(R u126 (R u122 Z3196 122) 126)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3496,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z984,Z4105,Z984,Z984⟩,(R u65 Z1679 65),Z2450⟩,⟨⟨Z474,Z3898,Z474,Z474⟩,(R u71 Z1146 71),Z1847,Z2683⟩,⟨⟨(R Z627 u69 69),Z3967,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1385,Z2025,Z2845⟩,⟨⟨Z790,Z4036,Z790,Z790⟩,Z1547,(R (R Z2270 u106 106) u124 124),Z3247⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3602,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1025 u5 5),(R Z4123 u45 45),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1743 u106 106) u114 114),Z2483⟩,⟨⟨Z507,Z3915,Z507,Z507⟩,Z1186,Z1895,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z674 70),Z3985,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1424 u90 90) u124 124),Z2062,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z856,(R Z4053 u90 90),Z856,Z856⟩,Z1573,Z2342,(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3319,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,(R Z4058 u90 90),Z868,Z868⟩,Z1581,Z2359⟩,⟨⟨(R u7 Z296 7),Z3632,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1035,Z4128,Z1035,Z1035⟩,Z1749,Z2560⟩,⟨⟨Z519,Z3920,Z519,Z519⟩,Z1196,(R u6 Z1918 6),Z2757⟩,⟨⟨Z686,Z3990,Z686,Z686⟩,(R u61 Z1437 61),(R (R (R Z2138 u41 41) u58 58) u170 170),Z2886⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3380,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z919,Z4076,Z919,Z919⟩,Z1615,(R Z2408 u45 45)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3696,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1073 6),(R Z4147 u114 114),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1780,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z560,Z3938,Z560,Z560⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),(R u70 Z1951 70),Z2807⟩,⟨⟨(R u71 Z727 71),Z4006,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1484,(R Z2221 u123 123),Z2906⟩⟩,⟨⟨⟨Z161,Z3443,Z161,Z161⟩,⟨Z952,(R Z4093 u45 45),Z952,Z952⟩,Z1636,Z2427⟩,⟨⟨Z425,Z3825,Z425,Z425⟩,(R u7 Z1113 7),(R Z1824 u164 164),Z2658⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3955,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R Z1373 u123 123),(R u71 Z1999 71),Z2833⟩,⟨⟨Z768,Z4024,Z768,Z768⟩,Z1535,Z2237,(R u126 (R u122 Z3202 122) 126)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3506,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z995,(R Z4110 u124 124),Z995,Z995⟩,Z1698,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z484,Z3904,Z484,Z484⟩,(R u71 Z1155 71),Z1852,(R (R Z2699 u114 114) u124 124)⟩,⟨⟨(R u6 Z647 6),Z3972,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1390,Z2039,Z2853⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),(R Z4041 u114 114),(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1561,Z2306,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3324,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z897 u90 90) u114 114),Z4063,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1587,(R u126 Z2371 126)⟩,⟨⟨(R u71 Z302 71),Z3642,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1043,(R (R Z4133 u45 45) u114 114),Z1043,Z1043⟩,Z1757,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z527,Z3924,Z527,Z527⟩,Z1204,(R u6 Z1924 6),Z2766⟩,⟨⟨(R u7 Z695 7),(R Z3994 u106 106),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1456,Z2170,Z2890⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3386,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z928,Z4080,Z928,Z928⟩,Z1621,Z2412⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3749,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),(R Z4152 u114 114),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1789,(R Z2645 u123 123)⟩,⟨⟨Z572,Z3943,Z572,Z572⟩,Z1328,(R u7 Z1967 7),Z2811⟩,⟨⟨Z735,(R Z4010 u124 124),Z735,Z735⟩,Z1493,Z2225,Z2910⟩⟩,⟨⟨⟨Z187,Z3470,Z187,Z187⟩,⟨(R Z973 u148 148),Z4097,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1640,Z2432⟩,⟨⟨Z434,Z3867,Z434,Z434⟩,(R u7 Z1122 7),Z1831,Z2662⟩,⟨⟨Z612,Z3959,Z612,Z612⟩,Z1377,(R u71 Z2004 71),Z2837⟩,⟨⟨Z777,Z4028,Z777,Z777⟩,Z1539,Z2241,(R u61 Z3225 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3524,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1000,(R Z4115 u106 106),Z1000,Z1000⟩,Z1705,Z2470⟩,⟨⟨Z493,(R Z3908 u90 90),Z493,Z493⟩,Z1168,Z1881,(R (R Z2723 u49 49) u181 181)⟩,⟨⟨(R u6 Z653 6),Z3978,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1394,Z2048,Z2857⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4045 u124 124),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1565,(R Z2324 u105 105),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,Z4067,Z902,Z902⟩,Z1601,Z2388⟩,⟨⟨(R u71 Z310 71),Z3651,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),(R (R Z4137 u45 45) u124 124),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1768,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨Z534,Z3928,Z534,Z534⟩,Z1213,(R u70 Z1938 70),Z2782⟩,⟨⟨(R u7 Z706 7),(R Z3998 u45 45),(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1476 u89 89) u125 125),(R (R (R Z2194 u41 41) u59 59) u171 171),Z2894⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3413,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z4084,Z935,Z935⟩,Z1626,Z2416⟩,⟨⟨(R u1 Z373 1),Z3757,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z4157,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1798,Z2649⟩,⟨⟨Z577,(R Z3947 u90 90),Z577,Z577⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R u7 Z1976 7),Z2815⟩,⟨⟨Z749,(R Z4016 u90 90),Z749,Z749⟩,Z1510,Z2229,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3489,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z979,(R Z4102 u106 106),Z979,Z979⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2437⟩,⟨⟨Z443,Z3872,Z443,Z443⟩,(R u71 Z1139 71),Z1841,Z2666⟩,⟨⟨Z619,Z3964,Z619,Z619⟩,Z1381,Z2019,Z2841⟩,⟨⟨Z786,Z4033,Z786,Z786⟩,Z1544,Z2256,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3548,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,(R Z4119 u106 106),Z1004,Z1004⟩,Z1716,Z2478⟩,⟨⟨Z503,Z3912,Z503,Z503⟩,Z1178,Z1889,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z668 70),Z3982,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1409,Z2059,Z2863⟩,⟨⟨Z850,(R Z4050 u90 90),Z850,Z850⟩,Z1570,(R (R Z2328 u105 105) u125 125),Z3300⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3373,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z909,Z4071,Z909,Z909⟩,(R (R Z1611 u64 64) u160 160),Z2399⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3670,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1060 6),Z4142,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1774,Z2626⟩,⟨⟨(R Z552 u140 140),Z3932,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1286,(R u70 Z1946 70),(R u126 Z2793 126)⟩,⟨⟨(R u71 Z720 71),(R Z4002 u114 114),(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1480 u89 89) u125 125),Z2214,Z2901⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3424,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z945,Z4089,Z945,Z945⟩,Z1631,Z2421⟩,⟨⟨(R u65 Z405 65),Z3817,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1102 70),(R Z4162 u124 124),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1812,Z2653⟩,⟨⟨Z581,Z3951,Z581,Z581⟩,Z1365,(R u71 Z1991 71),Z2823⟩,⟨⟨Z758,Z4020,Z758,Z758⟩,(R u126 Z1522 126),Z2233,(R u126 (R u122 Z3197 122) 126)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3498,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z986,(R Z4106 u114 114),Z986,Z986⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z477,Z3900,Z477,Z477⟩,(R u71 Z1148 71),Z1848,Z2692⟩,⟨⟨(R Z628 u69 69),Z3968,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1386,Z2028,Z2846⟩,⟨⟨Z792,(R Z4037 u106 106),Z792,Z792⟩,Z1552,(R (R Z2272 u106 106) u124 124),Z3257⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3603,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1027 u5 5),Z4124,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1744 u106 106) u114 114),Z2484⟩,⟨⟨Z510,Z3916,Z510,Z510⟩,Z1190,(R Z1900 u69 69),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z676 70),Z3986,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1425 u90 90) u124 124),Z2063,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z858,(R (R Z4054 u45 45) u90 90),Z858,Z858⟩,Z1575,(R (R Z2353 u45 45) u62 62),Z3310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3320,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,(R Z4059 u90 90),Z872,Z872⟩,Z1584,(R u126 Z2363 126)⟩,⟨⟨(R u7 Z297 7),Z3635,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1037,(R Z4129 u124 124),Z1037,Z1037⟩,Z1751,(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨Z521,(R Z3921 u45 45),Z521,Z521⟩,Z1198,(R u6 Z1920 6),Z2759⟩,⟨⟨(R u7 Z688 7),Z3991,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u61 Z1438 61),(R (R (R Z2140 u41 41) u58 58) u170 170),Z2887⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3382,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z921,Z4077,Z921,Z921⟩,Z1616,Z2409⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3742,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1074 6),(R Z4148 u114 114),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1783,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z561,Z3940,Z561,Z561⟩,(R (R Z1295 u58 58) u154 154),Z1952,Z2808⟩,⟨⟨(R u71 Z729 71),Z4007,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,(R (R Z2222 u105 105) u123 123),Z2907⟩⟩,⟨⟨⟨Z162,Z3445,Z162,Z162⟩,⟨Z957,Z4094,Z957,Z957⟩,Z1637,Z2429⟩,⟨⟨Z428,Z3854,Z428,Z428⟩,(R u7 Z1116 7),(R Z1825 u164 164),Z2659⟩,⟨⟨Z607,Z3956,Z607,Z607⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z2000 71),Z2834⟩,⟨⟨Z771,(R Z4025 u114 114),Z771,Z771⟩,Z1536,Z2238,(R u126 (R u122 Z3203 122) 126)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3517,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z996,Z4112,Z996,Z996⟩,Z1699,Z2462⟩,⟨⟨Z486,Z3905,Z486,Z486⟩,(R u71 Z1156 71),(R (R Z1874 u5 5) u45 45),Z2700⟩,⟨⟨(R u6 Z648 6),(R Z3973 u124 124),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1391,Z2042,Z2854⟩,⟨⟨(R u65 Z821 65),Z4042,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1562,Z2311,(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z4064,Z898,Z898⟩,Z1589,(R Z2377 u106 106)⟩,⟨⟨(R u71 Z303 71),Z3644,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1045,(R Z4134 u45 45),Z1045,Z1045⟩,Z1758,Z2594⟩,⟨⟨Z528,(R Z3925 u114 114),Z528,Z528⟩,Z1207,(R u6 Z1925 6),(R Z2777 u62 62)⟩,⟨⟨(R u7 Z701 7),Z3995,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1457,Z2188,Z2891⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3388,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z929,(R Z4081 u45 45),Z929,Z929⟩,Z1622,Z2413⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3750,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z4153,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1794,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z574,Z3944,Z574,Z574⟩,Z1339,(R u7 Z1968 7),Z2812⟩,⟨⟨Z739,Z4013,Z739,Z739⟩,(R Z1505 u62 62),Z2226,Z2911⟩⟩,⟨⟨⟨Z188,Z3471,Z188,Z188⟩,⟨(R Z975 u148 148),Z4098,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u1 Z1644 1),Z2433⟩,⟨⟨Z437,Z3868,Z437,Z437⟩,(R u7 Z1127 7),Z1833,Z2663⟩,⟨⟨Z613,Z3960,Z613,Z613⟩,Z1378,Z2005,Z2838⟩,⟨⟨Z778,(R Z4029 u124 124),Z778,Z778⟩,Z1540,Z2242,(R u61 Z3226 61)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3545,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1001,(R (R Z4116 u106 106) u114 114),Z1001,Z1001⟩,Z1707,Z2471⟩,⟨⟨Z495,Z3909,Z495,Z495⟩,Z1172,Z1883,Z2729⟩,⟨⟨(R u70 Z661 70),Z3979,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,Z2049,Z2858⟩,⟨⟨Z845,Z4047,Z845,Z845⟩,Z1566,(R (R Z2325 u105 105) u125 125),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3353,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z903,(R Z4068 u45 45),Z903,Z903⟩,(R Z1608 u160 160),Z2389⟩,⟨⟨(R u71 Z311 71),Z3661,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1054 u69 69),(R Z4139 u45 45),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1769,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨Z538,Z3929,Z538,Z538⟩,Z1214,(R u70 Z1940 70),Z2783⟩,⟨⟨(R Z709 u143 143),Z3999,(R Z709 u143 143),(R Z709 u143 143)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2195 u59 59) u171 171),Z2896⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3415,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z937,Z4085,Z937,Z937⟩,Z1627,Z2418⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3810,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨(R u70 Z1097 70),Z4158,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1799,Z2650⟩,⟨⟨Z578,(R Z3948 u90 90),Z578,Z578⟩,Z1353,(R u7 Z1977 7),Z2817⟩,⟨⟨Z751,Z4017,Z751,Z751⟩,(R u126 Z1511 126),Z2230,(R (R u61 (R Z3129 u45 45) 61) u62 62)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3491,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z981,Z4103,Z981,Z981⟩,(R u65 Z1670 65),Z2439⟩,⟨⟨Z448,Z3896,Z448,Z448⟩,(R u71 Z1142 71),Z1842,Z2679⟩,⟨⟨Z622,(R Z3965 u114 114),Z622,Z622⟩,Z1382,Z2022,Z2843⟩,⟨⟨Z787,Z4034,Z787,Z787⟩,Z1545,Z2258,Z3245⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3550,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1005,(R (R Z4120 u106 106) u124 124),Z1005,Z1005⟩,Z1720,Z2481⟩,⟨⟨Z504,Z3913,Z504,Z504⟩,Z1181,Z1890,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z670 70),(R Z3983 u90 90),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1418,Z2060,Z2869⟩,⟨⟨Z852,(R Z4051 u90 90),Z852,Z852⟩,Z1571,Z2329,(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3375,Z35,Z35⟩,⟨Z911,Z4072,Z911,Z911⟩,(R (R Z1612 u64 64) u160 160),Z2401⟩,⟨⟨Z315,Z3689,Z315,Z315⟩,⟨(R u6 Z1063 6),Z4143,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1775,Z2627⟩,⟨⟨(R Z553 u140 140),(R Z3933 u124 124),(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u70 Z1947 70),(R u126 Z2794 126)⟩,⟨⟨(R u71 Z721 71),Z4003,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,(R (R Z2217 u105 105) u123 123),Z2902⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3425,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z947,Z4090,Z947,Z947⟩,Z1633,Z2422⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3820,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1103 70),Z4164,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1820 u164 164),Z2654⟩,⟨⟨Z586,Z3952,Z586,Z586⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z1993 71),Z2824⟩,⟨⟨Z760,(R Z4021 u106 106),Z760,Z760⟩,(R u126 Z1523 126),Z2234,(R u126 Z3198 126)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3500,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z987,Z4107,Z987,Z987⟩,Z1693,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z478,Z3901,Z478,Z478⟩,(R u71 Z1150 71),Z1849,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨Z633,Z3969,Z633,Z633⟩,Z1387,Z2033,Z2847⟩,⟨⟨(R u1 Z795 1),Z4038,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1553,(R (R Z2273 u106 106) u124 124),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3608,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1028 u5 5),(R Z4125 u114 114),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1745 u106 106) u114 114),Z2485⟩,⟨⟨Z512,(R Z3917 u106 106),Z512,Z512⟩,Z1191,(R Z1901 u69 69),Z2753⟩,⟨⟨(R u70 Z677 70),Z3987,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1427 u90 90) u124 124),Z2128,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z860,(R Z4055 u90 90),Z860,Z860⟩,Z1576,(R (R Z2354 u45 45) u62 62),(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3321,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z895 u90 90) u114 114),(R (R Z4060 u90 90) u124 124),(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1585,(R u126 Z2365 126)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3639,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1039,Z4131,Z1039,Z1039⟩,Z1752,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨Z522,(R Z3922 u45 45),Z522,Z522⟩,Z1200,(R u6 Z1921 6),Z2760⟩,⟨⟨(R u7 Z691 7),Z3992,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u61 Z1443 61),(R (R (R Z2141 u41 41) u58 58) u170 170),Z2888⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3384,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z925,Z4078,Z925,Z925⟩,Z1618,Z2410⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3743,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1076 6),(R Z4149 u114 114),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1784,(R Z2643 u113 113)⟩,⟨⟨Z563,Z3941,Z563,Z563⟩,Z1322,Z1958,Z2809⟩,⟨⟨(R u71 Z730 71),Z4008,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,Z2223,Z2908⟩⟩,⟨⟨⟨Z163,Z3446,Z163,Z163⟩,⟨Z958,(R Z4095 u114 114),Z958,Z958⟩,Z1638,Z2430⟩,⟨⟨Z431,Z3865,Z431,Z431⟩,(R u7 Z1118 7),Z1828,Z2660⟩,⟨⟨Z609,(R Z3957 u106 106),Z609,Z609⟩,Z1375,(R u71 Z2002 71),Z2835⟩,⟨⟨Z772,Z4026,Z772,Z772⟩,Z1537,Z2239,(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3519,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,(R Z4113 u106 106),Z998,Z998⟩,Z1701,Z2467⟩,⟨⟨Z487,Z3906,Z487,Z487⟩,Z1158,(R (R Z1876 u5 5) u45 45),(R u61 Z2702 61)⟩,⟨⟨(R u6 Z650 6),(R Z3974 u124 124),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1392,Z2043,Z2855⟩,⟨⟨(R u65 Z824 65),Z4043,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1563,Z2317,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,Z4065,Z899,Z899⟩,Z1590,Z2382⟩,⟨⟨(R u71 Z308 71),Z3645,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1048,(R Z4135 u45 45),Z1048,Z1048⟩,Z1760,Z2613⟩,⟨⟨Z530,(R Z3926 u114 114),Z530,Z530⟩,Z1210,(R Z1926 u166 166),(R Z2778 u62 62)⟩,⟨⟨(R u7 Z703 7),Z3996,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,(R (R (R Z2191 u41 41) u59 59) u171 171),Z2892⟩⟩,⟨⟨⟨Z88,Z3390,Z88,Z88⟩,⟨Z931,Z4082,Z931,Z931⟩,Z1623,Z2414⟩,⟨⟨Z368,Z3754,Z368,Z368⟩,⟨(R u70 Z1091 70),Z4154,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1795,Z2647⟩,⟨⟨Z575,Z3945,Z575,Z575⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u7 Z1971 7),Z2813⟩,⟨⟨Z743,Z4014,Z743,Z743⟩,(R Z1506 u62 62),Z2227,(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨Z189,Z3472,Z189,Z189⟩,⟨(R Z976 u148 148),(R Z4099 u124 124),(R Z976 u148 148),(R Z976 u148 148)⟩,(R u1 Z1647 1),Z2434⟩,⟨⟨Z440,Z3870,Z440,Z440⟩,(R u7 Z1129 7),Z1837,Z2664⟩,⟨⟨Z616,(R Z3962 u45 45),Z616,Z616⟩,Z1379,Z2011,Z2839⟩,⟨⟨Z781,Z4031,Z781,Z781⟩,Z1541,Z2243,(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3546,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1002,(R Z4117 u106 106),Z1002,Z1002⟩,Z1710,Z2474⟩,⟨⟨Z496,Z3910,Z496,Z496⟩,Z1174,Z1884,Z2736⟩,⟨⟨(R u70 Z664 70),Z3980,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1406,Z2051,Z2859⟩,⟨⟨Z847,(R Z4048 u90 90),Z847,Z847⟩,Z1567,(R Z2326 u125 125),Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3355,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z4069,Z905,Z905⟩,(R (R Z1609 u64 64) u160 160),Z2390⟩,⟨⟨(R u71 Z312 71),Z3663,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1055 u69 69),(R Z4140 u114 114),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1772,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z550 u140 140),Z3930,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1215,(R u70 Z1941 70),(R u126 Z2787 126)⟩,⟨⟨(R u71 Z714 71),Z4000,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),Z2201,Z2897⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3417,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z939,Z4086,Z939,Z939⟩,Z1628,Z2419⟩,⟨⟨(R u65 Z396 65),Z3811,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1099 70),(R Z4159 u124 124),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1800,Z2651⟩,⟨⟨Z579,Z3949,Z579,Z579⟩,Z1354,(R u7 Z1978 7),Z2818⟩,⟨⟨Z752,Z4018,Z752,Z752⟩,(R u126 Z1516 126),Z2231,(R u126 (R u122 Z3195 122) 126)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3495,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z982,(R Z4104 u45 45),Z982,Z982⟩,(R u65 Z1673 65),Z2444⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3897,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,(R u71 Z1144 71),Z1846,Z2680⟩,⟨⟨Z625,(R Z3966 u114 114),Z625,Z625⟩,Z1384,Z2023,Z2844⟩,⟨⟨Z789,Z4035,Z789,Z789⟩,Z1546,Z2267,Z3246⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3551,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1022,(R Z4122 u106 106),Z1022,Z1022⟩,(R Z1742 u114 114),Z2482⟩,⟨⟨Z506,Z3914,Z506,Z506⟩,Z1184,Z1892,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z673 70),(R Z3984 u90 90),(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1423 u90 90) u124 124),Z2061,Z2875⟩,⟨⟨Z854,(R (R Z4052 u90 90) u106 106),Z854,Z854⟩,Z1572,Z2340,(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3376,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z913,Z4073,Z913,Z913⟩,(R (R Z1613 u64 64) u160 160),(R Z2404 u45 45)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3690,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),(R Z4144 u124 124),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1777,Z2630⟩,⟨⟨Z557,(R Z3934 u124 124),Z557,Z557⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u70 Z1949 70),(R Z2802 u114 114)⟩,⟨⟨(R u71 Z723 71),Z4004,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1482,(R (R Z2219 u105 105) u123 123),Z2903⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3427,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z950,(R Z4091 u106 106),Z950,Z950⟩,Z1634,Z2424⟩,⟨⟨Z421,Z3823,Z421,Z421⟩,⟨Z1105,(R Z4166 u124 124),Z1105,Z1105⟩,(R Z1821 u164 164),Z2655⟩,⟨⟨Z592,Z3953,Z592,Z592⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1994 71),Z2829⟩,⟨⟨Z761,Z4022,Z761,Z761⟩,(R Z1528 u90 90),Z2235,(R u126 Z3200 126)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3501,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z990,Z4108,Z990,Z990⟩,Z1695,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z480,Z3902,Z480,Z480⟩,(R u71 Z1152 71),Z1850,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨(R u6 Z642 6),Z3970,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1388,Z2034,Z2849⟩,⟨⟨(R u1 Z798 1),(R Z4039 u45 45),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1555,(R (R Z2275 u106 106) u124 124),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3610,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1032,Z4126,Z1032,Z1032⟩,Z1746,Z2486⟩,⟨⟨Z513,(R Z3918 u106 106),Z513,Z513⟩,Z1193,Z1905,Z2754⟩,⟨⟨(R u70 Z679 70),Z3988,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1428,Z2132,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z863,(R (R Z4056 u90 90) u114 114),Z863,Z863⟩,Z1578,Z2357,Z3317⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2173218 ok2173218)
