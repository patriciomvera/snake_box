import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2465292 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 132507192074417) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 3359067) (lf 55528894341157) (lf 55528894341157)) (node (lf 11584834533905444192282) (lf 128657893703776) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 52232641470487)) (node (node (lf 1302663) (lf 70927023841401) (lf 1302663) (lf 1302663)) (node (lf 58827831894059) (lf 3441023) (lf 58827831894059) (lf 58827831894059)) (lf 69823216672799) (lf 140202833862863)) (node (node (lf 7896026205551489900678) (lf 3293449) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1450033) (lf 15033491552) (lf 1450033) (lf 1450033)) (lf 97322144410151951708749891) (lf 7584161893)) (node (node (lf 1302559) (lf 3326257) (lf 1302559) (lf 1302559)) (node (lf 11437233557518980268054) (lf 125355600674856) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7315497029) (lf 132507057873069))) (node (node (node (lf 73733) (lf 811059) (lf 73733) (lf 73733)) (node (lf 8412526037914533249156) (lf 3539301) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723570860061) (lf 139654083887216) (lf 68723570860061) (lf 68723570860061)) (lf 1558297154224275482)) (node (node (lf 1204243) (lf 70926621089889) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 11275378728) (lf 837765199746654370) (lf 837765199746654370)) (lf 140200551866551) (lf 17248821471)) (node (node (lf 101715631349909) (lf 3227925) (lf 101715631349909) (lf 101715631349909)) (node (lf 132503030849705) (lf 11275477032) (lf 132503030849705) (lf 132503030849705)) (lf 1630279) (lf 16712081641)) (node (node (lf 10671579287) (lf 3359035) (lf 10671579287) (lf 10671579287)) (node (lf 66524816023607) (lf 138550545711156) (lf 66524816023607) (lf 66524816023607)) (lf 5302214727) (lf 9298240007368015970476))) (node (node (node (lf 1630343) (lf 141303956185273) (lf 1630343) (lf 1630343)) (node (lf 783718705347707014) (lf 3309935) (lf 783718705347707014) (lf 783718705347707014)) (lf 103916399665309) (lf 16980336797)) (node (node (lf 29139004497941) (lf 141304224751809) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992683) (lf 15301910628) (lf 12684992683) (lf 12684992683)) (lf 96718788228421268288241712) (lf 57731139264549)) (node (node (lf 10404368998033204142098) (lf 3244321) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3691405331) (lf 15302008932) (lf 3691405331) (lf 3691405331)) (lf 15638077577) (lf 13355938164155175485482)) (node (node (lf 87046200935750735069642768) (lf 3440961) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 101717107974313) (lf 123157785346106) (lf 101717107974313) (lf 101717107974313)) (lf 8781650092566125297862) (lf 69826438324303))) (node (node (node (lf 1679505) (lf 69826438225983) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678565896) (lf 3449251) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9298023808193998979228) (lf 69825498701903)) (node (node (lf 30238650327059) (lf 3195139) (lf 30238650327059) (lf 30238650327059)) (node (lf 7449468971) (lf 10201653272) (lf 7449468971) (lf 7449468971)) (lf 7121298999747529801888) (lf 129757741613220)) (node (node (lf 1946378261) (lf 3408169) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608667668) (lf 117657945423896) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206509478091) (lf 59930565189677)) (node (node (lf 2886000675) (lf 3293515) (lf 2886000675) (lf 2886000675)) (node (lf 136902151184537) (lf 119861129461846) (lf 136902151184537) (lf 136902151184537)) (lf 6107619411) (lf 1144045712696787118)))) (node (node (node (node (lf 286739) (lf 141303419347121) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 3277151) (lf 95119098552483) (lf 95119098552483)) (node (lf 855787295844155546) (lf 139653010145376) (lf 855787295844155546) (lf 855787295844155546)) (lf 122609976533143)) (node (node (lf 1695903) (lf 70927023808625) (lf 1695903) (lf 1695903)) (node (lf 10994736881380318609451) (lf 3309953) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 96114251522628260181950494) (lf 122610245099679)) (node (node (lf 13745439023113) (lf 3260685) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737416605737) (lf 15704580202) (lf 35737416605737) (lf 35737416605737)) (lf 111063963566275) (lf 7584161833)) (node (node (lf 6375612447) (lf 3391797) (lf 6375612447) (lf 6375612447)) (node (lf 12819308727) (lf 138549740404776) (lf 12819308727) (lf 12819308727)) (lf 15906480331) (lf 139104127639757))) (node (node (node (lf 1122437) (lf 2040023) (lf 1122437) (lf 1122437)) (node (lf 2751782947) (lf 3457383) (lf 2751782947) (lf 2751782947)) (lf 68723839311917) (lf 14967070923)) (node (node (lf 5570207763) (lf 116061638510497148122693696) (lf 5570207763) (lf 5570207763)) (node (lf 3288703019) (lf 12214902838) (lf 3288703019) (lf 3288703019)) (lf 140200551833759) (lf 15101206689)) (node (node (lf 828750302635278484) (lf 3227927) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 132504104607917) (lf 12215001142) (lf 132504104607917) (lf 132504104607917)) (lf 13893165251) (lf 1117024664621449384)) (node (node (lf 14966579351) (lf 3178813) (lf 14966579351) (lf 14966579351)) (node (lf 35737953542185) (lf 117659958689846) (lf 35737953542185) (lf 35737953542185)) (lf 7449731143) (lf 7584211051))) (node (node (node (lf 11342651529) (lf 208915800236140) (lf 11342651529) (lf 11342651529)) (node (lf 1384489) (lf 3457393) (lf 1384489) (lf 1384489)) (lf 106115557138605) (lf 16980385997)) (node (node (lf 10268876947) (lf 141303956250849) (lf 10268876947) (lf 10268876947)) (node (lf 15906250925) (lf 16107217008) (lf 15906250925) (lf 15906250925)) (lf 106115691421873) (lf 13134568226422340206628)) (node (node (lf 120407060603027) (lf 3424547) (lf 120407060603027) (lf 120407060603027)) (node (lf 1482805) (lf 16107315312) (lf 1482805) (lf 1482805)) (lf 127557309087880) (lf 130857723322570)) (node (node (lf 106113677893785) (lf 3457347) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288719513) (lf 136351925076026) (lf 106115288719513) (lf 106115288719513)) (lf 62128917192781) (lf 110621361578709332567638062))) (node (node (node (lf 918828892453732484) (lf 14093889002892771967038) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160357) (lf 3187075) (lf 128105521160357) (lf 128105521160357)) (lf 69823350956091) (lf 52232909938719)) (node (node (lf 84023517438318590189256710) (lf 3293443) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91277957943850287122169894) (lf 12080701492) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 9445602264933327044768) (lf 7449944103)) (node (node (lf 4093878293) (lf 3162411) (lf 4093878293) (lf 4093878293)) (node (lf 103366241058964) (lf 128653061865496) (lf 103366241058964) (lf 103366241058964)) (lf 129206509461699) (lf 62129722662989)) (node (node (lf 87650737709102135901454371) (lf 3244369) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 9150449853405433594008) (lf 131955757547606) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 6107586579) (lf 70926084202545)))) (node (node (node (node (lf 1204359) (lf 141303419117745) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 3408225) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738222026805) (lf 138553766936676) (lf 35738222026805) (lf 35738222026805)) (lf 8120885273)) (node (node (lf 139273) (lf 70927023743041) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 1089543) (lf 129204361732267) (lf 129204361732267)) (lf 140200686117051) (lf 9371954918371161129118)) (node (node (lf 3825410071) (lf 3211535) (lf 3825410071) (lf 3825410071)) (node (lf 91880723694654925561987088) (lf 16644104312) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1614019) (lf 66527500738601)) (node (node (lf 4228112407) (lf 3522869) (lf 4228112407) (lf 4228112407)) (node (lf 855785096552431766) (lf 105565196386356) (lf 855785096552431766) (lf 855785096552431766)) (lf 1679557) (lf 132507057823917))) (node (node (node (lf 1105927) (lf 1761463) (lf 1105927) (lf 1105927)) (node (lf 3154436131) (lf 3391851) (lf 3154436131) (lf 3154436131)) (lf 95507501207548606221221916) (lf 1843419)) (node (node (lf 5570256915) (lf 141304359002305) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 12885991488) (lf 3288703013) (lf 3288703013)) (lf 9371810785588751483038) (lf 6778806339)) (node (node (lf 1269787) (lf 3195163) (lf 1269787) (lf 1269787)) (node (lf 8855301943827497320592) (lf 12886089792) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 963883583311200390) (lf 59930564976683)) (node (node (lf 35736342749209) (lf 3211583) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524279119913) (lf 128655075131446) (lf 66524279119913) (lf 66524279119913)) (lf 14966989007) (lf 8523751535))) (node (node (node (lf 630801) (lf 208915598770236) (lf 630801) (lf 630801)) (node (lf 31339370061861) (lf 3424627) (lf 31339370061861) (lf 31339370061861)) (lf 139101174472861) (lf 1135030266031079580)) (node (node (lf 10537345173) (lf 9482770506747171700960) (lf 10537345173) (lf 10537345173)) (node (lf 8707709976289488486564) (lf 16912523388) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 141300197744825) (lf 130307766132933)) (node (node (lf 120409073901723) (lf 3227941) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661834773) (lf 16912621692) (lf 33538661834773) (lf 33538661834773)) (lf 50032947060803) (lf 130857655943338)) (node (node (lf 7084274890716363292816) (lf 3227973) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115288703145) (lf 119859653066816) (lf 106115288703145) (lf 106115288703145)) (lf 15101206735) (lf 140203907735759))) (node (node (node (lf 647175) (lf 17249067199) (lf 647175) (lf 647175)) (node (lf 8560118009301034123428) (lf 3416479) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 69823350956079) (lf 69825364418591)) (node (node (lf 100615985504407) (lf 3449251) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040468655) (lf 12483354682) (lf 16040468655) (lf 16040468655)) (lf 5033730115) (lf 6644359207)) (node (node (lf 12684861595) (lf 3309867) (lf 12684861595) (lf 12684861595)) (node (lf 34638441930775) (lf 139648178307096) (lf 34638441930775) (lf 34638441930775)) (lf 1053955576194228418) (lf 68726792429645)) (node (node (lf 93469629776035) (lf 3277139) (lf 93469629776035) (lf 93469629776035)) (node (lf 34638710399027) (lf 123159932829786) (lf 34638710399027) (lf 34638710399027)) (lf 1761367) (lf 111225898279995991730552880)))) (node (node (node (node (lf 1597587) (lf 9445818464107209818288) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 3375461) (lf 125906229469349) (lf 125906229469349)) (node (lf 33539064504365) (lf 138554169589866) (lf 33539064504365) (lf 33539064504365)) (lf 52232909905995)) (node (node (lf 1187977) (lf 70926889590849) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 1187973) (lf 102816082649251) (lf 102816082649251)) (lf 140200686117039) (lf 6510338129)) (node (node (lf 88520954929301) (lf 3326223) (lf 88520954929301) (lf 88520954929301)) (node (lf 97318524526761) (lf 17046757502) (lf 97318524526761) (lf 97318524526761)) (lf 1679557) (lf 132506789388457)) (node (node (lf 10805829787) (lf 3473719) (lf 10805829787) (lf 10805829787)) (node (lf 31339772813337) (lf 125356405981236) (lf 31339772813337) (lf 31339772813337)) (lf 5436465227) (lf 139104127590573))) (node (node (node (lf 581639) (lf 1693423836756508728) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 3195245) (lf 96218610196643) (lf 96218610196643)) (lf 106115557187757) (lf 1794253)) (node (node (lf 10403111059) (lf 141304358904001) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 14630821978) (lf 7315234853) (lf 7315234853)) (lf 35738356260913) (lf 811043)) (node (node (lf 50029859659795) (lf 3490077) (lf 50029859659795) (lf 50029859659795)) (node (lf 3557187619) (lf 14630920282) (lf 3557187619) (lf 3557187619)) (lf 14027382921) (lf 13355938164705535475786)) (node (node (lf 53328528777241) (lf 3326271) (lf 53328528777241) (lf 53328528777241)) (node (lf 66524816023577) (lf 139650191573046) (lf 66524816023577) (lf 66524816023577)) (lf 16040714443) (lf 69826572574767))) (node (node (node (lf 630829) (lf 16980484285) (lf 630829) (lf 630829)) (node (lf 89464347826477860678582308) (lf 3252619) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9298023808194401697964) (lf 69825498701915)) (node (node (lf 1237015) (lf 9482770504547611443392) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 1187847) (lf 4228259887) (lf 4228259887)) (lf 141300197728441) (lf 129757943210180)) (node (node (lf 981886983952629915) (lf 3211559) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363464596172608782372) (lf 98966247473176) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829979607107) (lf 62129722712141)) (node (node (lf 2617548835) (lf 3227975) (lf 2617548835) (lf 2617548835)) (node (lf 136901614280873) (lf 131954281152576) (lf 136901614280873) (lf 136901614280873)) (lf 16174948557) (lf 1144046262788374734))) (node (node (node (lf 9961593105864873607174) (lf 17114587327) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 3539325) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 69823216705591) (lf 140202833862875)) (node (node (lf 118208171532435) (lf 3178761) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226791) (lf 14362402902) (lf 12819226791) (lf 12819226791)) (lf 5570617411) (lf 1612345847780524070)) (node (node (lf 1319069) (lf 3211569) (lf 1319069) (lf 1319069)) (node (lf 30239992635415) (lf 105564391079976) (lf 30239992635415) (lf 30239992635415)) (lf 5167996997) (lf 110016824868412175078228012)) (node (node (lf 55528894275619) (lf 3473751) (lf 55528894275619) (lf 55528894275619)) (node (lf 34638576115739) (lf 136354072559706) (lf 34638576115739) (lf 34638576115739)) (lf 6376054855) (lf 132507192107217))))) (node (node (node (node (node (lf 155655) (lf 141303419363537) (lf 155655) (lf 155655)) (node (lf 88253503491431971867082756) (lf 3391835) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911211163) (lf 131956428636256) (lf 105015911211163) (lf 105015911211163)) (lf 47834326425623)) (node (node (lf 1433735) (lf 70927023841393) (lf 1433735) (lf 1433735)) (node (lf 58827831861283) (lf 3473791) (lf 58827831861283) (lf 58827831861283)) (lf 96111964126363120197550110) (lf 140202833862815)) (node (node (lf 7896026205551422750854) (lf 3178765) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737416622121) (lf 15301640199) (lf 35737416622121) (lf 35737416622121)) (lf 13356277955) (lf 8121032805)) (node (node (lf 2214846491) (lf 3162419) (lf 2214846491) (lf 2214846491)) (node (lf 11437260579666835849238) (lf 128654135607336) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432139) (lf 139104127639781))) (node (node (node (lf 172037) (lf 679987) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 3359079) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738221977645) (lf 138555109113976) (lf 35738221977645) (lf 35738221977645)) (lf 1558297154224209946)) (node (node (lf 1543675923) (lf 70926621089857) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 12080021509) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 140200551866543) (lf 15101321377)) (node (node (lf 101715094446217) (lf 3277077) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607919) (lf 12080021521) (lf 132504104607919) (lf 132504104607919)) (lf 5839052867) (lf 136905372803241)) (node (node (lf 12819095707) (lf 3391803) (lf 12819095707) (lf 12819095707)) (node (lf 31339772715033) (lf 139650057355316) (lf 31339772715033) (lf 31339772715033)) (lf 6375989323) (lf 9298226494919463764140))) (node (node (node (lf 1122313) (lf 140754200363192) (lf 1122313) (lf 1122313)) (node (lf 819747502366670982) (lf 3375473) (lf 819747502366670982) (lf 819747502366670982)) (lf 139100906021045) (lf 1843405)) (node (node (lf 10182728842672787832836) (lf 141304224686305) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15906218155) (lf 15704342533) (lf 15906218155) (lf 15906218155)) (lf 96718788228421268288241696) (lf 59930162520101)) (node (node (lf 102815008792731) (lf 3277089) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959840803) (lf 15704342545) (lf 3959840803) (lf 3959840803)) (lf 127557309087940) (lf 131407546245323)) (node (node (lf 106113677910169) (lf 3473729) (lf 106113677910169) (lf 106113677910169)) (node (lf 101717107974297) (lf 125356808634426) (lf 101717107974297) (lf 101717107974297)) (lf 1712209) (lf 69826438324271))) (node (node (node (lf 1417373) (lf 1720445434923434078) (lf 1417373) (lf 1417373)) (node (lf 97318121824421) (lf 3473785) (lf 97318121824421) (lf 97318121824421)) (lf 1564735) (lf 69825498701855)) (node (node (lf 47832446984211) (lf 3219847) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228243495) (lf 11274616839) (lf 4228243495) (lf 4228243495)) (lf 9445602264933595545776) (lf 7449944163)) (node (node (lf 4093878299) (lf 3424553) (lf 4093878299) (lf 4093878299)) (node (lf 103366442524836) (lf 119856968712216) (lf 103366442524836) (lf 103366442524836)) (lf 129206375243971) (lf 68726792478797)) (node (node (lf 3422871587) (lf 3342667) (lf 3422871587) (lf 3422871587)) (node (lf 136901614182553) (lf 123159664394326) (lf 136901614182553) (lf 136901614182553)) (lf 5839151171) (lf 1974385)))) (node (node (node (node (lf 548883) (lf 132507057660081) (lf 548883) (lf 548883)) (node (lf 99517145063587) (lf 3318163) (lf 99517145063587) (lf 99517145063587)) (node (lf 103366643761306) (lf 128658162139236) (lf 103366643761306) (lf 103366643761306)) (lf 122060220711062)) (node (node (lf 1695919) (lf 70927023808609) (lf 1695919) (lf 1695919)) (node (lf 10994736881380184383522) (lf 3342721) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 106115691405495) (lf 140202699612367)) (node (node (lf 1677910037) (lf 3293453) (lf 1677910037) (lf 1677910037)) (node (lf 62125695672361) (lf 16107044871) (lf 62125695672361) (lf 62125695672361)) (lf 1613893) (lf 8121032745)) (node (node (lf 2080595991) (lf 3424565) (lf 2080595991) (lf 2080595991)) (node (lf 12416639143) (lf 139649252048936) (lf 12416639143) (lf 12416639143)) (lf 14027432133) (lf 139104127639725))) (node (node (node (lf 1220741) (lf 2039991) (lf 1220741) (lf 1220741)) (node (lf 30239724216359) (lf 3506535) (lf 30239724216359) (lf 30239724216359)) (lf 68723839311901) (lf 14967070875)) (node (node (lf 1812127763) (lf 141304359002361) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 12482723845) (lf 3020251173) (lf 3020251173)) (lf 7084410014100092207262) (lf 1153045214564843680)) (node (node (lf 828746454143238280) (lf 3277079) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 132504104607913) (lf 12482723857) (lf 132504104607913) (lf 132504104607913)) (lf 14430036163) (lf 1925227)) (node (node (lf 14966841503) (lf 3244349) (lf 14966841503) (lf 14966841503)) (node (lf 35737953542169) (lf 119858981978166) (lf 35737953542169) (lf 35737953542169)) (lf 7449862223) (lf 69826572574827))) (node (node (node (lf 6198790635083801870468) (lf 1711438235534458940) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 3482023) (lf 26940786663461) (lf 26940786663461)) (lf 106115557138589) (lf 16980385949)) (node (node (lf 99516339626131) (lf 141303956250817) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992677) (lf 16643981317) (lf 12684992677) (lf 12684992677)) (lf 141300197744829) (lf 13134550210374361710628)) (node (node (lf 120409073885339) (lf 3457315) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538930286643) (lf 16643981329) (lf 33538930286643) (lf 33538930286643)) (lf 127557309071496) (lf 130857723322538)) (node (node (lf 123705863938201) (lf 3490115) (lf 123705863938201) (lf 123705863938201)) (node (lf 136902151184567) (lf 138550948364346) (lf 136902151184567) (lf 136902151184567)) (lf 12396644407632502292496) (lf 140203907735787))) (node (node (node (lf 253969) (lf 1720444884026638398) (lf 253969) (lf 253969)) (node (lf 101716705222793) (lf 3219847) (lf 101716705222793) (lf 101716705222793)) (lf 35738356211759) (lf 69825364451407)) (node (node (lf 87421443301523) (lf 3326211) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702699) (lf 12214255623) (lf 11879702699) (lf 11879702699)) (lf 9445602263833815416992) (lf 7047012391)) (node (node (lf 10478020867438799962132) (lf 3195179) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 846777897163456660) (lf 131951596797976) (lf 846777897163456660) (lf 846777897163456660)) (lf 129207314800843) (lf 62129722662957)) (node (node (lf 11208532131) (lf 3342673) (lf 11208532131) (lf 11208532131)) (node (lf 9150418326558640242840) (lf 136353804124246) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 12470404365078690807826) (lf 62129454063665)))) (node (node (node (node (lf 1335431) (lf 9445818464107210014928) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 3440993) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738222026797) (lf 139653278580836) (lf 35738222026797) (lf 35738222026797)) (lf 8120967193)) (node (node (lf 270353) (lf 70927023611969) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 139269) (lf 102815948431523) (lf 102815948431523)) (lf 106115691372719) (lf 9371954918370892693662)) (node (node (lf 18143619751945) (lf 3244303) (lf 18143619751945) (lf 18143619751945)) (node (lf 91882494582086001678942224) (lf 16912449543) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15369543875) (lf 66528037642281)) (node (node (lf 6375596055) (lf 3359031) (lf 6375596055) (lf 6375596055)) (node (lf 1515577) (lf 117659824472116) (lf 1515577) (lf 1515577)) (lf 15906480325) (lf 139104396091597))) (node (node (node (lf 73735) (lf 139654621479094) (lf 73735) (lf 73735)) (node (lf 3691307043) (lf 3441003) (lf 3691307043) (lf 3691307043)) (lf 95509714830349899919622172) (lf 15101288653)) (node (node (lf 82814444134824463330082835) (lf 141304358969569) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094042157) (lf 14362001413) (lf 4094042157) (lf 4094042157)) (lf 9371810785588483047582) (lf 6778806307)) (node (node (lf 32437673631771) (lf 3244315) (lf 32437673631771) (lf 32437673631771)) (node (lf 8855301943827497287824) (lf 14362001425) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 15637995717) (lf 61030076801099)) (node (node (lf 53328528793625) (lf 3244351) (lf 53328528793625) (lf 53328528793625)) (node (lf 66524279119897) (lf 131953610063926) (lf 66524279119897) (lf 66524279119897)) (lf 16040730831) (lf 7584211023))) (node (node (node (lf 368645) (lf 1711438235534458940) (lf 368645) (lf 368645)) (node (lf 57727649128485) (lf 3473779) (lf 57727649128485) (lf 57727649128485)) (lf 139100905971885) (lf 1826911)) (node (node (lf 12147957909) (lf 9482770506747171700928) (lf 12147957909) (lf 12147957909)) (node (lf 1433647) (lf 17046683653) (lf 1433647) (lf 1433647)) (lf 106115691323553) (lf 130307766132901)) (node (node (lf 120409073868947) (lf 3309861) (lf 120409073868947) (lf 120409073868947)) (node (lf 29140480991253) (lf 17046683665) (lf 29140480991253) (lf 29140480991253)) (lf 58829040083011) (lf 1941613)) (node (node (lf 8264866511433774596240) (lf 3293509) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115288703129) (lf 123158187999296) (lf 106115288703129) (lf 106115288703129)) (lf 16174948559) (lf 140203907735727))) (node (node (node (lf 385055) (lf 141304358756543) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 3441021) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 69823350956063) (lf 105784551419033653416149022)) (node (node (lf 118208171548823) (lf 3482023) (lf 118208171548823) (lf 118208171548823)) (node (lf 11745452199) (lf 12885426183) (lf 11745452199) (lf 11745452199)) (lf 5570601027) (lf 7449665575)) (node (node (lf 1286299) (lf 3326251) (lf 1286299) (lf 1286299)) (node (lf 31339772698647) (lf 98967321215016) (lf 31339772698647) (lf 31339772698647)) (lf 1053962173398221003) (lf 68726792429613)) (node (node (lf 1351717) (lf 3359063) (lf 1351717) (lf 1351717)) (node (lf 34638710399019) (lf 125358956118106) (lf 34638710399019) (lf 34638710399019)) (lf 6376054867) (lf 111225898279994892218925104)))) (node (node (node (node (lf 1597603) (lf 9445818464106941382832) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 3391845) (lf 125906229502117) (lf 125906229502117)) (node (lf 33539064504349) (lf 139653681234026) (lf 33539064504349) (lf 33539064504349)) (lf 52232909905947)) (node (node (lf 1319057) (lf 70926889525345) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 10200743941) (lf 129204361715875) (lf 129204361715875)) (lf 140200686117023) (lf 6510338081)) (node (node (lf 84122774184073) (lf 3391763) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751783085) (lf 10200743953) (lf 106114751783085) (lf 106114751783085)) (lf 15369609413) (lf 16712016101)) (node (node (lf 10805829783) (lf 3506487) (lf 10805829783) (lf 10805829783)) (node (lf 66524279136309) (lf 128654940913716) (lf 66524279136309) (lf 66524279136309)) (lf 5436465223) (lf 9298240007368016167116))) (node (node (node (lf 1122439) (lf 17249018089) (lf 1122439) (lf 1122439)) (node (lf 100616656707747) (lf 3244397) (lf 100616656707747) (lf 100616656707747)) (lf 106115557187741) (lf 2072795)) (node (node (lf 84672462880915) (lf 141304358772929) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315365933) (lf 15033171973) (lf 7315365933) (lf 7315365933)) (lf 70922862583869) (lf 7181459523)) (node (node (lf 50031738740763) (lf 3522847) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187603) (lf 15033171985) (lf 3557187603) (lf 3557187603)) (lf 15638077637) (lf 13355938164705535475754)) (node (node (lf 53330676293661) (lf 3350935) (lf 53330676293661) (lf 53330676293661)) (node (lf 66524279021593) (lf 105565599039546) (lf 66524279021593) (lf 66524279021593)) (lf 14966972615) (lf 8523735147))) (node (node (node (lf 9887797121271134814212) (lf 140754468831420) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347790445215167578120) (lf 3375481) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9298023808194401697948) (lf 53332690034719)) (node (node (lf 30238247673875) (lf 9482761497348356702400) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449485359) (lf 1105937) (lf 7449485359) (lf 7449485359)) (lf 141300197728433) (lf 129757943210148)) (node (node (lf 981886983818403986) (lf 3227943) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363464596172608782356) (lf 100065759117336) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 12175256455500821782594) (lf 62129722712109)) (node (node (lf 2885984291) (lf 3342663) (lf 2885984291) (lf 2885984291)) (node (lf 136901614280857) (lf 136352327729216) (lf 136901614280857) (lf 136901614280857)) (lf 132506252353741) (lf 1144046262788374702))) (node (node (node (lf 1302673) (lf 140203773386943) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 3359103) (lf 1400875) (lf 1400875)) (lf 69823216705583) (lf 123710025162959)) (node (node (lf 118209782145171) (lf 3211529) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040452263) (lf 14630469639) (lf 16040452263) (lf 16040452263)) (lf 6644359235) (lf 1612349146718060582)) (node (node (lf 12684861589) (lf 3244337) (lf 12684861589) (lf 12684861589)) (node (lf 34638307581975) (lf 117659019165736) (lf 34638307581975) (lf 34638307581975)) (lf 7315497035) (lf 132507057873125)) (node (node (lf 29140078370853) (lf 3490135) (lf 29140078370853) (lf 29140078370853)) (node (lf 11584834534455804051498) (lf 138553095848026) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6376054807) (lf 132507192107185))))) (node (node (node (node (node (lf 286727) (lf 132507191877809) (lf 286727) (lf 286727)) (node (lf 88255274378863047984037892) (lf 3440987) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 104466222637226) (lf 136354475212896) (lf 104466222637226) (lf 104466222637226)) (lf 52232641372183)) (node (node (lf 1695879) (lf 70927023841377) (lf 1695879) (lf 1695879)) (node (lf 10994520702001000833058) (lf 3506559) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 96114251527134608856891422) (lf 122610245099727)) (node (node (lf 1253401) (lf 3195149) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 15301927012) (lf 62125695688745) (lf 62125695688745)) (lf 13624713411) (lf 7047258153)) (node (node (lf 2214846487) (lf 3195187) (lf 2214846487) (lf 2214846487)) (node (lf 11437260579116744491030) (lf 131952670539816) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 13758980293) (lf 130307900350669))) (node (node (node (lf 303109) (lf 203416228479026) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 3408231) (lf 1368103) (lf 1368103)) (node (lf 35738221977629) (lf 139654620758136) (lf 35738221977629) (lf 35738221977629)) (lf 1558295504352788506)) (node (node (lf 1812111379) (lf 70926620958785) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064430763) (lf 12080685108) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 140200551866527) (lf 141302345490641)) (node (node (lf 101715631349897) (lf 3293461) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751766697) (lf 12080783412) (lf 106114751766697) (lf 106114751766697)) (lf 5839118407) (lf 16175145129)) (node (node (lf 14966579355) (lf 3440955) (lf 14966579355) (lf 14966579355)) (node (lf 66524279136297) (lf 102266795671606) (lf 66524279136297) (lf 66524279136297)) (lf 7449731147) (lf 9298240007367613317292))) (node (node (node (lf 9739988966106397196292) (lf 2072701) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 819750800968704134) (lf 3408241) (lf 819750800968704134) (lf 819750800968704134)) (lf 139100906021037) (lf 2072801)) (node (node (lf 86321931657363) (lf 141304224686273) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686309) (lf 15704563818) (lf 11879686309) (lf 11879686309)) (lf 96718788228421268019740704) (lf 59930430971941)) (node (node (lf 120407194837147) (lf 3359011) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959840787) (lf 15704662122) (lf 3959840787) (lf 3959840787)) (lf 114362498449544) (lf 131407546245291)) (node (node (lf 123705863954585) (lf 3522881) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614297269) (lf 128655343566906) (lf 136901614297269) (lf 136901614297269)) (lf 62127843434573) (lf 8523735119))) (node (node (node (lf 1679517) (lf 1720445434923434046) (lf 1679517) (lf 1679517)) (node (lf 101716705222821) (lf 3506553) (lf 101716705222821) (lf 101716705222821)) (lf 35738356244535) (lf 52232909938767)) (node (node (lf 47832447049751) (lf 3227907) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449468967) (lf 11275395112) (lf 7449468967) (lf 7449468967)) (lf 9445602264933595545760) (lf 7047241767)) (node (node (lf 2214830101) (lf 3457321) (lf 2214830101) (lf 2214830101)) (node (lf 103366442524820) (lf 123155503644696) (lf 103366442524820) (lf 103366442524820)) (lf 129207314784459) (lf 68726792478765)) (node (node (lf 6644097059) (lf 3178833) (lf 6644097059) (lf 6644097059)) (node (lf 7084382990303170461848) (lf 125358687682646) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 5839151123) (lf 70926084202605)))) (node (node (node (node (lf 548899) (lf 141303419314353) (lf 548899) (lf 548899)) (node (lf 125905424130211) (lf 3342687) (lf 125905424130211) (lf 125905424130211)) (node (lf 104466155389082) (lf 131956697071716) (lf 104466155389082) (lf 104466155389082)) (lf 8120967255)) (node (node (lf 927837191354318982) (lf 70927023808577) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 96218878664867) (lf 57349) (lf 96218878664867) (lf 96218878664867)) (lf 106115691405487) (lf 140202699612319)) (node (node (lf 2214797335) (lf 3326221) (lf 2214797335) (lf 2214797335)) (node (lf 62126769446957) (lf 16107233392) (lf 62126769446957) (lf 62126769446957)) (lf 55530505150531) (lf 66528037642341)) (node (node (lf 4228112411) (lf 3473717) (lf 4228112411) (lf 4228112411)) (node (lf 105015642742935) (lf 100067638165556) (lf 105015642742935) (lf 105015642742935)) (lf 1712333) (lf 139104396091621))) (node (node (node (lf 1351813) (lf 2089175) (lf 1351813) (lf 1351813)) (node (lf 3154452519) (lf 3539303) (lf 3154452519) (lf 3154452519)) (lf 68723570810925) (lf 14698504347)) (node (node (lf 5570224147) (lf 141304359002353) (lf 5570224147) (lf 5570224147)) (node (lf 4094009387) (lf 12483338298) (lf 4094009387) (lf 4094009387)) (lf 9371810785588751548590) (lf 827491)) (node (node (lf 828750302635278472) (lf 3490073) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 7084346957107568115856) (lf 12483436602) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14430101703) (lf 61030211084363)) (node (node (lf 1318945) (lf 3277117) (lf 1318945) (lf 1318945)) (node (lf 66524816023605) (lf 123157516910646) (lf 66524816023605) (lf 66524816023605)) (lf 14027448523) (lf 62129856929871))) (node (node (node (lf 237585) (lf 208915800236092) (lf 237585) (lf 237585)) (node (lf 31338833174565) (lf 3359091) (lf 31338833174565) (lf 31338833174565)) (lf 139101174472885) (lf 2072781)) (node (node (lf 12147925139) (lf 141303956119745) (lf 12147925139) (lf 12147925139)) (node (lf 15906218149) (lf 16644087928) (lf 15906218149) (lf 15906218149)) (lf 106115691389105) (lf 13134568224772871192612)) (node (node (lf 102815008776339) (lf 3178789) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339638579237) (lf 16644186232) (lf 31339638579237) (lf 31339638579237)) (lf 1663051) (lf 1071986469458493610)) (node (node (lf 123708011454621) (lf 3178821) (lf 123708011454621) (lf 123708011454621)) (node (lf 101717107875993) (lf 139650460008506) (lf 101717107875993) (lf 101717107875993)) (lf 12396716465226540220432) (lf 132507192090831))) (node (node (node (lf 385041) (lf 17249067247) (lf 385041) (lf 385041)) (node (lf 128105521225897) (lf 3375485) (lf 128105521225897) (lf 128105521225897)) (lf 35738356211743) (lf 69825364451359)) (node (node (lf 100615582834835) (lf 3350935) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702695) (lf 12214919222) (lf 11879702695) (lf 11879702695)) (lf 1597507) (lf 7449894983)) (node (node (lf 10805813403) (lf 3244331) (lf 10805813403) (lf 10805813403)) (node (lf 1499191) (lf 136349643374616) (lf 1499191) (lf 1499191)) (lf 129207314768067) (lf 68727060930637)) (node (node (lf 11476967587) (lf 3162451) (lf 11476967587) (lf 11476967587)) (node (lf 9150449853405433495704) (lf 138552827412566) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1613973) (lf 111225898279995991999184976)))) (node (node (node (node (lf 1597575) (lf 9445818464107210014896) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 3490145) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738222026781) (lf 131957099724906) (lf 35738222026781) (lf 35738222026781)) (lf 189124053745688)) (node (node (lf 401425) (lf 70926889590897) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 1187845) (lf 129204227498147) (lf 129204227498147)) (lf 106115691372703) (lf 9371950412022486253726)) (node (node (lf 2214797333) (lf 3260687) (lf 2214797333) (lf 2214797333)) (node (lf 91882494649641645491191824) (lf 16912539772) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 13758931139) (lf 136905372803301)) (node (node (lf 6375858207) (lf 3408183) (lf 6375858207) (lf 6375858207)) (node (lf 35737953558581) (lf 119858847760436) (lf 35737953558581) (lf 35737953558581)) (lf 1941709) (lf 139104396091565))) (node (node (node (lf 188423) (lf 2039929) (lf 188423) (lf 188423)) (node (lf 3691372583) (lf 3457387) (lf 3691372583) (lf 3691372583)) (lf 95509714816837451367415836) (lf 16980386011)) (node (node (lf 10134659219) (lf 141304358969537) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 14362386518) (lf 7315267629) (lf 7315267629)) (lf 9371806279240076607646) (lf 876643)) (node (node (lf 50029859676187) (lf 3277083) (lf 50029859676187) (lf 50029859676187)) (node (lf 3691421747) (lf 14362484822) (lf 3691421747) (lf 3691421747)) (lf 13356277897) (lf 61030076801067)) (node (node (lf 53330676293663) (lf 3277119) (lf 53330676293663) (lf 53330676293663)) (node (lf 35737953443865) (lf 136351656640566) (lf 35737953443865) (lf 35737953443865)) (lf 13893198023) (lf 7584210991))) (node (node (node (lf 368669) (lf 17249050861) (lf 368669) (lf 368669)) (node (lf 57728185999397) (lf 3506547) (lf 57728185999397) (lf 57728185999397)) (lf 139100905971869) (lf 53332690034775)) (node (node (lf 12147990677) (lf 9482770506747171569856) (lf 12147990677) (lf 12147990677)) (node (lf 3288719403) (lf 17046741118) (lf 3288719403) (lf 3288719403)) (lf 141300197744817) (lf 128108474179749)) (node (node (lf 837756402579759250) (lf 3326245) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538930286629) (lf 17046839422) (lf 33538930286629) (lf 33538930286629)) (lf 58829979623499) (lf 62129722712165)) (node (node (lf 8265006124671624773776) (lf 3342661) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 136902151184565) (lf 125357211287616) (lf 136902151184565) (lf 136902151184565)) (lf 132506252353743) (lf 140203773485263))) (node (node (node (lf 647199) (lf 17114718431) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 3473789) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 34638576148527) (lf 123710025195735)) (node (node (lf 118209782161559) (lf 3547567) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226795) (lf 12886007872) (lf 12819226795) (lf 12819226795)) (lf 6644342851) (lf 1612349146718289990)) (node (node (lf 10805813397) (lf 3457327) (lf 10805813397) (lf 10805813397)) (node (lf 34638307680295) (lf 100066832859176) (lf 34638307680295) (lf 34638307680295)) (lf 1679437) (lf 110016382146554406048989228)) (node (node (lf 29139809902627) (lf 3408215) (lf 29139809902627) (lf 29139809902627)) (node (lf 34638710399003) (lf 128657491050586) (lf 34638710399003) (lf 34638710399003)) (lf 5839151175) (lf 132507192107241)))) (node (node (node (node (lf 873787397950718084) (lf 9445818463007429755056) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 3424613) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723570860085) (lf 136355548954736) (lf 68723570860085) (lf 68723570860085)) (lf 50033349713947)) (node (node (lf 1450129) (lf 70926889525313) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 10201636888) (lf 129205167055019) (lf 129205167055019)) (lf 105015911309487) (lf 53332689952801)) (node (node (lf 101715094462613) (lf 3178773) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849709) (lf 10201735192) (lf 132503030849709) (lf 132503030849709)) (lf 1876165) (lf 136904835899561)) (node (node (lf 12819112095) (lf 3522871) (lf 12819112095) (lf 12819112095)) (node (lf 35737953558569) (lf 131953475846196) (lf 35737953558569) (lf 35737953558569)) (lf 6376005711) (lf 9298240007368016167084))) (node (node (node (lf 1237127) (lf 17249018041) (lf 1237127) (lf 1237127)) (node (lf 100617059377319) (lf 3342701) (lf 100617059377319) (lf 100617059377319)) (lf 139101174472891) (lf 1794205)) (node (node (lf 1220629) (lf 141304224751857) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 15033475168) (lf 11879686315) (lf 11879686315)) (lf 35738356228129) (lf 7181459491)) (node (node (lf 50031738707987) (lf 3178785) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959873587) (lf 15033573472) (lf 3959873587) (lf 3959873587)) (lf 14027366537) (lf 13355938164705535279146)) (node (node (lf 53330676293657) (lf 3375425) (lf 53330676293657) (lf 53330676293657)) (node (lf 94300641436780481642561560) (lf 117660227125306) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 16040714439) (lf 7449960527))) (node (node (node (lf 1286289) (lf 2089087) (lf 1286289) (lf 1286289)) (node (lf 89464347826474012186542088) (lf 3408249) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9298023808194401632412) (lf 53332690001999)) (node (node (lf 30238650343447) (lf 3162371) (lf 30238650343447) (lf 30238650343447)) (node (lf 3154468903) (lf 1187975) (lf 3154468903) (lf 3154468903)) (lf 141300197728417) (lf 1062977070777794724)) (node (node (lf 1286173) (lf 3309863) (lf 1286173) (lf 1286173)) (node (lf 11363446580124630417428) (lf 102264782405656) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12175328513094859710530) (lf 68726792478821)) (node (node (lf 3422855203) (lf 3162443) (lf 3422855203) (lf 3422855203)) (node (lf 106115288604825) (lf 138551351017536) (lf 106115288604825) (lf 106115288604825)) (lf 16175079633) (lf 1080995317913600174))) (node (node (node (lf 1433745) (lf 1153061708313116862) (lf 1433745) (lf 1433745)) (node (lf 58827831877675) (lf 3383707) (lf 58827831877675) (lf 58827831877675)) (lf 69823216705567) (lf 140202833862871)) (node (node (lf 6715326495144419672198) (lf 3227913) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040583343) (lf 14630838362) (lf 16040583343) (lf 16040583343)) (lf 5570650179) (lf 1612349146315407398)) (node (node (lf 1286293) (lf 3260721) (lf 1286293) (lf 1286293)) (node (lf 11437260579666835947558) (lf 119858042454056) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436448837) (lf 139104396091627)) (node (node (lf 55528357437477) (lf 3178841) (lf 55528357437477) (lf 55528357437477)) (node (lf 11584834534455804051482) (lf 139652607492186) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 5839052823) (lf 141303419363561))))) (node (node (node (node (node (lf 548871) (lf 141303419347177) (lf 548871) (lf 548871)) (node (lf 88255274414894044026257412) (lf 3490139) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 104466222637210) (lf 138553498501216) (lf 104466222637210) (lf 104466222637210)) (lf 12617996332616565440534)) (node (node (lf 1433759) (lf 70927023841345) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 3539327) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 96114251527134608856825886) (lf 140202699612375)) (node (node (lf 18143619768341) (lf 3244301) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446959) (lf 15704342535) (lf 62126769446959) (lf 62126769446959)) (lf 13624729795) (lf 8121098345)) (node (node (lf 4228128799) (lf 3375413) (lf 4228128799) (lf 4228128799)) (node (lf 105015777091735) (lf 136350717116456) (lf 105015777091735) (lf 105015777091735)) (lf 1679563) (lf 130307900350637))) (node (node (node (lf 565253) (lf 2089209) (lf 565253) (lf 565253)) (node (lf 30239321546787) (lf 3424615) (lf 30239321546787) (lf 30239321546787)) (node (lf 68723839311925) (lf 139654889193596) (lf 68723839311925) (lf 68723839311925)) (lf 12765570287405265141786)) (node (node (lf 3422724115) (lf 70926084087873) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 12214255621) (lf 1417261) (lf 1417261)) (lf 140200551833775) (lf 123710025113761)) (node (node (lf 720660063086346376) (lf 3211543) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 132503030833321) (lf 12214255633) (lf 132503030833321) (lf 132503030833321)) (lf 12027664488512300269574) (lf 16712016041)) (node (node (lf 12819095703) (lf 3522875) (lf 12819095703) (lf 12819095703)) (node (lf 66524279136281) (lf 105565330604086) (lf 66524279136281) (lf 66524279136281)) (lf 6375989319) (lf 1957999))) (node (node (node (lf 9740061023700435124228) (lf 70926889492541) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 819750800901554310) (lf 3441009) (lf 819750800901554310) (lf 819750800901554310)) (lf 139100906021021) (lf 1843357)) (node (node (lf 99516071190675) (lf 141304224555201) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685025453) (lf 16107044869) (lf 12685025453) (lf 12685025453)) (lf 96718788228420168508112928) (lf 13134568226422340206660)) (node (node (lf 102814874558611) (lf 3391779) (lf 102814874558611) (lf 102814874558611)) (node (lf 92484965266054652776169490) (lf 16107044881) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 127556637982856) (lf 131407411765419)) (node (node (lf 123708011454623) (lf 3547567) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288719529) (lf 131953878499386) (lf 106115288719529) (lf 106115288719529)) (lf 62128917192783) (lf 8523735087))) (node (node (node (lf 1679533) (lf 1720445434923302974) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 3539321) (lf 128104984289445) (lf 128104984289445)) (lf 35738356244511) (lf 69825364451415)) (node (node (lf 84022336846697872777953286) (lf 3260675) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449600047) (lf 12080021511) (lf 7449600047) (lf 7449600047)) (lf 9445602264933595480224) (lf 7449944135)) (node (node (lf 4093911069) (lf 3522857) (lf 4093911069) (lf 4093911069)) (node (lf 101167217803412) (lf 125354526933016) (lf 101167217803412) (lf 101167217803412)) (lf 120410416439491) (lf 68727060930661)) (node (node (lf 6644129827) (lf 3211601) (lf 6644129827) (lf 6644129827)) (node (lf 9150449853405433594024) (lf 128657222615126) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 6107586627) (lf 62129856946225)))) (node (node (node (node (lf 9518817198302440767492) (lf 132506789224625) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 3375457) (lf 99517413499043) (lf 99517413499043)) (node (lf 1548349) (lf 136354743648356) (lf 1548349) (lf 1548349)) (lf 6510272537)) (node (node (lf 1187857) (lf 70927023743073) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 1105925) (lf 102816082665643) (lf 102816082665643)) (lf 106115691405471) (lf 8265145767599913156766)) (node (node (lf 1677910025) (lf 3162383) (lf 1677910025) (lf 1677910025)) (node (lf 62126769446953) (lf 16643981319) (lf 62126769446953) (lf 62126769446953)) (lf 1459208065340948484) (lf 62129454227497)) (node (node (lf 6375596059) (lf 3506485) (lf 6375596059) (lf 6375596059)) (node (lf 12819292327) (lf 102266661453876) (lf 12819292327) (lf 12819292327)) (lf 15906513101) (lf 132507057823949))) (node (node (node (lf 1613957) (lf 2089143) (lf 1613957) (lf 1613957)) (node (lf 3691323431) (lf 3359083) (lf 3691323431) (lf 3691323431)) (lf 68723570810909) (lf 122060489179290)) (node (node (lf 3422773267) (lf 141304359002337) (lf 3422773267) (lf 3422773267)) (node (lf 7315234859) (lf 12885426181) (lf 7315234859) (lf 7315234859)) (lf 9371810785588751548574) (lf 7181475939)) (node (node (lf 828750302635262088) (lf 3162395) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8855234388183685070992) (lf 12885426193) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 118211393151171) (lf 59930565173291)) (node (node (lf 35736342749213) (lf 3309885) (lf 35736342749213) (lf 35736342749213)) (node (lf 31339638497305) (lf 125356540198966) (lf 31339638497305) (lf 31339638497305)) (lf 14027448519) (lf 62129856929839))) (node (node (node (lf 368657) (lf 1711438235534458940) (lf 368657) (lf 368657)) (node (lf 31339370061863) (lf 3391859) (lf 31339370061863) (lf 31339370061863)) (lf 139101174472877) (lf 2072733)) (node (node (lf 99516339658901) (lf 141303419248833) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906349229) (lf 16912449541) (lf 15906349229) (lf 15906349229)) (lf 106115691389089) (lf 13134568226422339960868)) (node (node (lf 120407194820755) (lf 3195173) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538661834789) (lf 16912449553) (lf 33538661834789) (lf 33538661834789)) (lf 50033081294923) (lf 129758144315562)) (node (node (lf 123708011454617) (lf 3195205) (lf 123708011454617) (lf 123708011454617)) (node (lf 136901614297241) (lf 117660629778496) (lf 136901614297241) (lf 136901614297241)) (lf 14027448525) (lf 132507192090799))) (node (node (node (lf 647185) (lf 17249067231) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 3391869) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823350956087) (lf 69825364418639)) (node (node (lf 118207768879251) (lf 3416479) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819243183) (lf 12482723847) (lf 12819243183) (lf 12819243183)) (lf 4765294659) (lf 7449894951)) (node (node (lf 10537361557) (lf 3260715) (lf 10537361557) (lf 10537361557)) (node (lf 34638441930791) (lf 138548666662936) (lf 34638441930791) (lf 34638441930791)) (lf 981897982156300482) (lf 68727060930605)) (node (node (lf 11476983971) (lf 3227987) (lf 11476983971) (lf 11476983971)) (node (lf 1531963) (lf 139652339056726) (lf 1531963) (lf 1531963)) (lf 1605780) (lf 111225898279995991999184944)))) (node (node (node (node (lf 1335443) (lf 8892402629997261095088) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 3514795) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723839311931) (lf 136355146301546) (lf 68723839311931) (lf 68723839311931)) (lf 1794139)) (node (node (lf 663569) (lf 70926889590881) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 1089553) (lf 129205167038635) (lf 129205167038635)) (lf 140200686117047) (lf 1843297)) (node (node (lf 84626873552489231146975240) (lf 3293455) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 91882494649641645356941328) (lf 17046683655) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 15369543875) (lf 16175145189)) (node (node (lf 86441664369572614550798358) (lf 3424567) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 31339772813353) (lf 123157382692916) (lf 31339772813353) (lf 31339772813353)) (lf 1695823) (lf 139104127590605))) (node (node (node (lf 319495) (lf 8121032761) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 3178861) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557187765) (lf 15101288605)) (node (node (lf 10403094675) (lf 141304358904033) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 14630469637) (lf 4094009381) (lf 4094009381)) (lf 1581121) (lf 811075)) (node (node (lf 50031738724379) (lf 3440925) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959857203) (lf 14630469649) (lf 3959857203) (lf 3959857203)) (lf 15638077639) (lf 58830516477995)) (node (node (lf 35736342732825) (lf 3309887) (lf 35736342732825) (lf 35736342732825)) (node (lf 66524816023593) (lf 138550679928886) (lf 66524816023593) (lf 66524816023593)) (lf 14966972619) (lf 69826572574799))) (node (node (node (lf 630813) (lf 17249050813) (lf 630813) (lf 630813)) (node (lf 89462576903014139050622984) (lf 3539315) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 7084401006900703232156) (lf 53332690034767)) (node (node (lf 6641530511650192507012) (lf 9482770506746634698944) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719399) (lf 139271) (lf 3288719399) (lf 3288719399)) (lf 141300197744801) (lf 130307497435301)) (node (node (lf 981871590655615122) (lf 3162407) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538661720085) (lf 92369177608216) (lf 33538661720085) (lf 33538661720085)) (lf 58829979639883) (lf 68727060930667)) (node (node (lf 1335331) (lf 3211591) (lf 1335331) (lf 1335331)) (node (lf 101716973658265) (lf 128655746220096) (lf 101716973658265) (lf 101716973658265)) (lf 15101206733) (lf 140203773485231))) (node (node (node (lf 647215) (lf 17114718399) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 3506557) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 34638576148511) (lf 123710025195727)) (node (node (lf 100615985488019) (lf 3383707) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040452267) (lf 14362001415) (lf 16040452267) (lf 16040452267)) (lf 5033746499) (lf 1612349146718289958)) (node (node (lf 12684894365) (lf 3178801) (lf 12684894365) (lf 12684894365)) (node (lf 34638307680279) (lf 102265856147496) (lf 34638307680279) (lf 34638307680279)) (lf 5436448843) (lf 110016824881924623630434348)) (node (node (lf 55528088969251) (lf 3424599) (lf 55528088969251) (lf 55528088969251)) (node (lf 34638576115755) (lf 131956025983066) (lf 34638576115755) (lf 34638576115755)) (lf 5839151127) (lf 141303419363565)))) (node (node (node (node (lf 1089541) (lf 811091) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 3457381) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723570860077) (lf 138554572243056) (lf 68723570860077) (lf 68723570860077)) (lf 1558297154224275530)) (node (node (lf 1712273) (lf 70926889394241) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 11274616837) (lf 129205167022243) (lf 129205167022243)) (lf 105015911309471) (lf 12987084341976450596896)) (node (node (lf 101715631349911) (lf 3195157) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751783081) (lf 11274616849) (lf 106114751783081) (lf 106114751783081)) (lf 15369609413) (lf 15638241449)) (node (node (lf 14966595743) (lf 3211577) (lf 14966595743) (lf 14966595743)) (node (lf 35737953558553) (lf 136351522422836) (lf 35737953558553) (lf 35737953558553)) (lf 7449747535) (lf 8855504637150434525356))) (node (node (node (lf 1368199) (lf 16712016057) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 3285391) (lf 100617059360931) (lf 100617059360931)) (lf 103916399665325) (lf 16980336845)) (node (node (lf 29138736029715) (lf 141304224751841) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 15301640197) (lf 11611234469) (lf 11611234469)) (lf 96716463925156082222497824) (lf 1876069)) (node (node (lf 10404224882845128286226) (lf 3211553) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3691405347) (lf 15301640209) (lf 3691405347) (lf 3691405347)) (lf 15637979273) (lf 13355929156955920744490)) (node (node (lf 87045020344130017658339344) (lf 3408193) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288719541) (lf 119859250413626) (lf 106115288719541) (lf 106115288719541)) (lf 16040845519) (lf 7449960495))) (node (node (node (lf 1417361) (lf 70927023726655) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678582280) (lf 3424633) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9298010295745849426076) (lf 69825498701911)) (node (node (lf 47832447000599) (lf 3187075) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243499) (lf 10200743943) (lf 4228243499) (lf 4228243499)) (lf 141300197630113) (lf 127558718357668)) (node (node (lf 2214830107) (lf 3375401) (lf 2214830107) (lf 2214830107)) (node (lf 11363464594523139899412) (lf 105563317338136) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 120410416455883) (lf 59930565189709)) (node (node (lf 6644080675) (lf 3195211) (lf 6644080675) (lf 6644080675)) (node (lf 136902151184553) (lf 139650862661696) (lf 136902151184553) (lf 136902151184553)) (lf 8855446076609906966672) (lf 1144046262788145326))) (node (node (node (lf 1695889) (lf 2105473) (lf 1695889) (lf 1695889)) (node (lf 58827026554915) (lf 3408255) (lf 58827026554915) (lf 58827026554915)) (lf 69823216672815) (lf 123710025162911)) (node (node (lf 7895918115861830975622) (lf 3260681) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8781505959783715651750) (lf 15033171975) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6644392003) (lf 1908841)) (node (node (lf 1548445) (lf 3309873) (lf 1548445) (lf 1548445)) (node (lf 11437260579666835947542) (lf 123156577386536) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7315529805) (lf 132507057873101)) (node (node (lf 55528894308389) (lf 3227993) (lf 55528894308389) (lf 55528894308389)) (node (lf 11584825526706189451290) (lf 125359358771296) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 52232641470535) (lf 132507192074449))))))
set_option maxRecDepth 524288 in
private def p2465292 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xddc54d83db19832a5400f80d319820d946c4c2cb06cd361e2378d729b0b330c50c4d5f8d3613126aecd7d157d354e03c84831aa3245451f89b49a9b08646a5c7190db534fe3ca845310b534862ee8cd899f716746af4cf78bda0da2677c3d11a6d33461e88d00999f23d45334cb9886e0d8a506c3d10656138248cca0d11db01e44768918987710741fe4a1b9b06218a4c4c5e10caa18824b2c1530c5d0dee3e2886286ef3344559811101b234845658613105a2aec5698cb9155e34fc6778831154e0dec1bb8d5d19f623dc5118a7b12ca2b1c38387b1199d25960128023004233dc41c8a5d14c623bc4798989143625941ae8d7d04ba2a8c55f8a9f0e2e30ea67bc5dd152a007c37f870b0e062a7c55f832b0a3a33dc36f881d039a085c3c7c78f00d133ee0128023130e296c1ae8d5099df34fc4168ad30c262aec0888831154e33bc6ae8d111546352c01280211aa6219467d8839153e361c5334cef82220de46774d3f81b220b456986131576044443f88cf158e20c46a68aa706f6311438387b114b623dc5118a7b199f1bec43185210ca6182a65ccd2115962acc4168ad31b1234fc5678ccf105a2b4c4468613157604440868cb9111a20e452d88f714f621943d88ac70bba36126c4cab308de333a6c3c25d12cf23d44b34cb99a962a8c68884270dd232e46564d85911a20e452d8a5d14be23dc47788f114f6286c4e088651afa13143d387bb157e0c0456187170ef6205a4b1ca6112c5360e6748a189b0335c44264d7f94321b2a6bec027004a33826bdc78d1af3147436c4d778f1e20726bac48b080d35563c98d549ae720ac5534d719896262a6b7c7b11adb1ab437a4d6b8d5a1be26b4c4a1080d359e32f886699a3037c553861119a135966ab89609a2700940118d129ac7218c6748a0e9ac30be40464d5f8b3e218a4d4c9a90865345e538898899df345c11288291596184c55d822f153e33ec6778d5d9102356e3228ace99df33bc6accce910c933ee3d387b1158e1774392832b103533be4c38a5b19de311467d4cef804a008c41c835d0dfe1c0c5518cef157d355e5388a1a9aab1e540344d5394f62a0447b88f114b6265c1be83351aa320e46a58aa29a9f318c4af492d942e24b26a6c87f10522b2c3098abb118e233c5678ac7188a1ec452f8cd51959352e37f87030e162afc61d8a9e9a931eec37e4d47932629f44de4d4591e2297a6a1c977125f29a44974d4194be29844e04d3f8c26191455d4d3d90ce16ac432491180f20504488893194d624c269dcceb10cd34e63db88629a6f0cac2744d358886101a699c0250046109c1b089871312262c47b88ef11e229ec4df8a7310ca13043f3884a9a63175440c4d2f94c6323c37b4d2d8a3e01a2695c417109934a647989649a4f34845654d25887a101a691c79900d134864148ab29a3f24c453589269a3b213468dca5d1a3329c45374d17905a2b4a68acce9130d344e19b835c9a230094011833506ba0df4687cc63130d34362488c5a9a17286c37b8d0991de2892683c88b1a0b19644334d038bba1aaa66fccdf12c9340619584ea99ff0f441b14cfd91ea264267dc32b158d33e6227806899ef2a54547801f0bba233c40d86ab103a19ec33f878f0f22023403482fd02fe139a67aca5d14e226241ae4cf399122632678c7a90ef133be1e8821904e133b64328ceb94b633a653e8a7a99cf330c52d4ce58fe2338e52f8a61148d338635686ca99bf292c531495b94b2256a66ec8f71341336e38b8cd98a3a152a66bc78310b533565308a8099a7244c4ecca5913b133464158aca999f20c45534c97992e2622666c44d09d5332e49a896f947e25ba664c337083a0d62663c8811071331619a8397045e0d7437c8987198729f45114cc18bde0d940bf8cbf8b2201a265ec6ad0d9132ee224806899730cd453d8a8111ee23c44c389bd132e0d6c261810706fd32de16a8284996b277453489cc99671b7c36d85930f2201a2651c5bd194532c635787550e7532be0f98368995b22044324cab8d5e1d7439c4ca98d5e1d746508739194f29b4652ca7d145d328e17e808c9943109c443884a993f1abc3a04c9d8b120b0c0344c9b84b2288c53e895e9933286c64bca7114b9325607280e31919324e1be86f719232664647ca4b14513236119823518a331440074403880618ba645c1f30dc132264798a1e990f037c1bf4c85845e0df2641c5950e913206436885a98ff21e42034c7d91de26241ad4c7b8dc21b6438e821c98f318fc0344c778946103263ac74b0ea20b3c2c4806898e72444482c05b11c7238c4824c718f521bda637c8dd001d31b62b6874e98d7003c02d88dd14d2240a634ca6911b9319e1be8c6594b6318e53e899298c31c343644c5f93ba29a44f24c5d858610123c4c78b0f1201a262dc437080d316623c886498af1d9c62ac4271095314e29485670a11314603c88e114d62442627c91100f131364248c4b91e229ca624c5050e91311e1e6812c988b1c1c41c4c438e1a20e2620c51d187f034c2f74c3d8dfe1c1c3858b851877147410c86de98731c1c5ce4c31986230ba619c3ad174d30c66188c33043230de5d38c35876e2dd2619cc31074a0e8410c8b7898630e4c1b18c2f985a2e9c1d68b8c985b0e6c1d08b90985730ac6078701183930ae3818707181930a65f2860d17fd) (ReplayFast.packedGroup 6 0x26466c8d9e9cbf1bfc41c83a51b631c9459048f78c1a2cf239bc68f16a2394c26c8b350ca621fc72f8b4d1132225c44a8b31167a2d243188b390bc21cdc6d888f71c0a17847388e7a9b63027c04e8a6d1cfa2c946d88753103a20643e58b451cff1d7438b8b409cfb0f4c3088b1c9cf728045268621104a04c419a833d164a34345964e719ce21f2c35a8b449ce3027c04e881b13431c5c3568b408e6f194c04f809d013613a4275846310f6124424b840f10322cb45948753067a214453688f71342280452683fb0c3e209413d87370a9a1d445a24e5f904e394a347c4d900fe01ec31d86450d1d31a60078c691279394e26c807f00f61a4c318869489b320b45aa8e5316a213644408e2889b338a426c8831165220b47298b5116aa194c7318e5f169239d45a08e711cf323dc53d8e778f62218a72fc09f013a397c37f883914b6297447b88ef14f629bc43188490f4e1d4c40c4e5f813e027472f4e75988639ce3b38db69ce3027c04c8a5b198e1bfc66c4dcd8d5a3732737ccc314d939b642681ff1cd729e467e835889b313647144e698fda399e53d8a4394fa290a728cb2916aa01f403d8b310966364453d88f714da213420784171c1d1366416807f00f61a84348862b167a20c45948e5316a22d54329883511aa398c72884d109b239a46638613163a0f747338b209cd3296c47b8a7b10ce11e47074e67813e026437f87110a96399628e8b409ca3184c7288b1c9cc7026c04c839307360e9c5928b1d01a604ba730cd111099397e40e881b0ea61e9c72ec8491cb734444314e598dfe152a72bcdb71071395668c8a109ca701fc03d863b0c8a1a42728c09f01360264096812f0c12393e2f685449c9b1ea435a86f49c97139c5984e49866a0d62723c1310c4139163a9885a9bf314846fc4e43817a38ea720c0cd06d1384604d809907260e841dc8e11165138fe1f380d307d938f60de8b1c9c77142c2f74e3983fe32f26c9cd93132538de0ff86ca9c6b11bc6de4e33813e027440d8855102d38c612587ee9c5f1d4c3634cd38a4e334c03c4e2d8dfe1c6c3938b4116421ab4715c22f0ded38a64148b4c9a1308bc41286f71a12293a713c89108de3644712c37d1c472a044cbca61132d38865408e1f94c2289a70ec7830e91386e3be87e09c3303d41e4812c9c2f026c04c83930766384270aca01149a29ec30f882510c615343998e138f4e1d245a24e11963a03d40964e0f880e2cb2706c6ad04661bda705c6f91c1308bc5904e07813602641c983b9025a2c72702c82f1651380e0ff83609c0314842a24dff904e2d326fec09b013201ec56e80ff02060f0c0974dfb861e1fba6fcc7a70de937de687837e9beb1eac4314df39126365250dc6af0eaa1eac4478a1b0d9137c66c186c89bdf32643644ded8ae218ba682c4691a0937ae456885a9bd320a459a49c5950e130c47ac8f51389379e3dd86f49bcb197c4314de381be378619e837e9bbf2144625cc4b14393776231847909ce10f45964ddb8f761bda6ecc0d306d1375e2f188de9bab037c6e9c46506fd374644c8dcf8eba212a6e6c22f0df1372e4158b289b931abc3aa870d0d8d238653588e098e731cc03c4dc7866a0dfa6e2c7410e7615ec2ad43738f760dca6e1c1b508da13126dac09d01360eb41cd8db516613706060835a9b7f10442614dbd90622ca26ddc3ad066e10441ac4db99206016a6dbcc4d14bd31be231840491bf237c6374db5965236ce24b84e89b63027404d8daf166221244288881081e10745aa84e709222cb26d7c427113221324eec27d0506188430f8137027a15642aa8c6a88b729a44ee445988b6018c22c4dad918a36ac3268cf89b57216c3278d549b53213453688f714f631626bbc5db1aed33e62288cf89b4f1924691885b0c9633e26d2c5870add368e2ca80690c961e8a6d0c70117c9367e02f8061013e1e8c40e4d9d9b2e1e6463c4d9b9692223c5aa4d999b2e1e5463c4d9790b6113c63c4d8b8336069c2734c798c8231e2517c85114da186647b8a2f149a1ce430c88249b0f1f442e9881a9ae70f740e7812c9a6711341b24d0184260072667c1cf1a0133060698128943f145c00e49919322333c41c48f382f23552478c5ed0a95137e561875d157d0dde165806886e711bc4324371959623cc1b8839306e620ac553837715460e5c3938a9e86ef0ddc6608a9a86e70e4c421437190fe23cc1c98acb004a008c50f882b1052209c41d8aa715662b4c19a837306e20e5c1ca8a9f155e233446088cb15762b3c5638d670f6229ec54088f711e2261c513835f081e107455583771536036454785fd0df61bf438086b500922afc561812d0a3a135c26f86df080a09dc106829d048d349e4248d1199d229b250fc8f307260ddc54d8cc1154523ce5658d271b162a8c1bb8a9b004a008c688882b154e0cd41ae898d11e6287c42186ff1afa1c6c55f4d11879e0f841f18aa7155e2a7c4138ad3045e11bc6884d2790fe2b2c6c58aa31a4e35cc55d88cd117e23244598aaf159e2b1c5698d871a6535ce43f8d8b154635cc55788b511962b4c563865f004a008c4158aa7066a1ec41ae8d1510c5363647b8a7b1acd35ce6b9887f1b162a8c0128023066a0d744c388f714f636346cac65f1b21364e53e8a189b2311bc4334d8f94c227da4f9ca7d13e536364138ad29b17)) (q (ReplayFast.packedGroup 6 0x21040978e3c916736546e5411d80ba191459e8b3911562d5432c88c1166222f45a4887f00f604741c9809f013602642a285490bda1c9c0978b21076a2c7208ecb410a421c043d88d6f00c33884431405d80f62ce426c809f0136017403086510d5604745a688b31bd1047608e88b5166a23de7318dbc916b01ec5a0805d00c2194426c809f01361aac08e88b516922d4443f8b390ece21245398a6113ee0e4c04c85e10c222c74096812f01b217b40698545164a14841d686071662199c45d8b54916b233c4648b31169a0eb47088dfc823b136404f809b00ba018432886ab00f6047447b88b5169923de5a088c90e022d2245ac11d00f61c0c5a0411d89b2027c04d805d00c21944355887f16722d4403d8b41023a2cd44598b4d107239d452e8b4914e222dc5378b55109221343a9840f18f522ce2f0887f16a22d0402f8061119222cc5a487a516aa1d9c333884914da29f45008a7b0c3e218c6fa854d1c25047671484d900ba0184328807b16822d4404f809b0d5621fc59c8ad9011e2a5441c8e7514ba297c5a48a7114c2233c45b8a6f15022cc45aa8849109a1dcc3b8842b00b6240c5348e35121e219443385ab0cda1f1c03c407b89b2027c04d805d00c223dc5a886510d5621fc03d811d16aa22cc45d88b5169a2cc45968e071c2234066958d1b1071047647b805d00c219445a8807b09b2027c04d86ab10fe027403e8a9900fe21744148b4d1c0e34045928d9f198e297452f8a7114c229bc5408e51109221345988753081e233c5a487df0f6231fc4328b4508c61d24270856f0032141428385ef0c16047406b4d01969a13647038b51013e026c355887f01322a6456e88311652398c6638a5d14e229bc42487530a3a15142f786e10a5603346804d9f9cc6385c59447378f4e219203dc4d9013e026c02e806111ee1944355887f16a201ec5aa88b3117622d45a68b31165a381c6958a7314c2297c41c83ad1bf901ee59c84d9013e026c02e806111ee1944355873700f5234e38d8cd88e6f103c59a866710fe2d444268a6d14fa29ec4318cd90e2e1ec45a4407b966a136404f809b00ba018447b86510d5621fc5a88b3900f62cc44668b4d1c0e234c6638737164a33641d88d9e91a7297463d8a710ea639c203dcb351672199c42e85e109b2027c04d805d00c223dc32886ab10fe2d4425b807b150229fc5308a7114be280c31081311c3a20ac5a688d31cbe3362728c4271099387625b8e509c1f118c2348e0e80f712dc42e887f00fa01ec02f805d00fe018443388631b22118c23487a716522cb4202840702ae005c00c82a30ade1d243bd882b11a523de74888f716921c5c71948f78c8a23da70acceb107131ee33385e114ba297c52d8a7114c229f45018a811c2923de47b8b5518f62d347488b39167a336437f8e1c91ef31ec47b8b4c9c2b385431088670262118c1fc8e0e9c3b1ec4450809f013219644318a8114fe29845388a27140614742a285210dea207c35a861f168a153470e4e0995061fc46cdca4b149131ee7488c7b168a3a245a48b3909b2027c04d8099104e20ac4148b5516522cd43d586b50cce3a4c3558b3d1b3637d45408a61144e14742a586ff0e3a382437b4e9390aa20ec6bc4c7b80fa017c54c807f00c21e0c3a587490ade006c28282a10db231ec221883b10b53a4603e807f1d1a3a445a688270fbd37f66fe8b249d2301fc746807d0fbe23de32288f69d1f15bc3a74e8d8f1a3a2e38b8d789d131e3404f809d117a1c5440e4e8788d22192742c7551cfd3a0e4138b54999b027404d83d519993a06207885a9cff1abc3644c9586fe32541be4913922601e2729c78d1bd5367e38f8b20942b285c50a48b590e222d263fc757109130c600c81531bd922d64138b4d116a22dc47bcc7f167922d65a688b510fe2d24417886d080a101c13d8707186223dc5a287a90d6a367c31d8b509b3f1d5c4248ca7994e1cea47bc82d105e22d42038b4d10da10145a48707186218b459a8749169a367c45d88f69b3f215431888da986321fc03f807d00f6018402f805d02ae005c00c82a30ade1d243a9885516a219443d288bb1862395a45ac85700be01746cf8b2508c222e445a8b49169a215c5a8840f10fe20bc594839b1bfd367e42b8b51081e21fc21b8b311b3e22cc45b8b4d169220bc59483a11bff34746224d9f904e2cf45a68c7f905a23be3068b3489b3394c26c8dfe8d1f1d4c36d44d989b22cd463f8b310d1e1cde04d80990c222c7406983d3025d1a3e26c8b35164a23dc63f8b311ca61a3c5a887371b3e29744778a6f1b6a2cb4248809d01361a842738e7d881e21326dac41d1099367e26c8b351b3e2d2439b8e531cfa0e4c6da86a111ed31fe6cf8b490e6e31fc53788ef14ba39fc59283ad1cfb310c73e4e7f98fe29bc4778a5d0d1e2d4426c8d9f16921cdc6fe8e751cfb20e473dcb411c0f1bfc66c4dfd87420ee47038b29163a03b40698dfc98ff1a3c5a88d9f16921cdc729807f00f6018402e8d2b165a212442687530eae103c5a28e0510ea1d242b7801902ae31fa702c62910ea1d226cfce5310de394c6cf8e0499b3027c04c8cd89cbf1bfc41c83b71b61367e729868f0e6e2d4404f809d104e2d346cf881b1032397c3a98db69ce329bc4244d9f96a21f2c5a28d9f1cbe29744778a6f1cfe21226cfc09f013a) (ReplayFast.packedGroup 6 0xe646434a35949628d276fc049025d3b761ac898b94c2262a76dc2170db528c65388a309db305b427248f391e6216a76bc77f0f0201a276ac78910b53b4e14b8404921f243c03c4ed18ac21d22767c2c305453b363e5877f0aca1d22765c42f10993b2617382e506f93b1e2408ec58cc6219a761c0c1085e0d6a485c05b1416242a760c7530dc13afe3ab884a9cf739ec3f64ebd9a2231fa75dc4f90de93ae60e684e691c3238400749d39416274a471c31100b6238c4bc49d194b2274275bc2d905ae0df275ac29d08093ace2078404939f29ac4e74eb1887a216a757c72710853ab60f682229d573794754ce670fdd3a9e024812c9d4b34444254ea3857e1012750c2330d721bda6a8c7b30f6a01e46a884869d3f1eec4314e9d853e1012521c52114853a6e0cc816d03a53a660248d729d2f142c521c5c30a89288e5218a229d2b15a42844e93919e3a462ee881a9d13086465c4e838fde39ee4258e719a322912732c51b0db11e76206840502e231d23c7c7910f1d1e6e3cd80670f39398e03c890f12ed397e36486cf0d62143a725c6ad0f621bda513ca61144e1bda71ec70f1bf538de19e847907f938d662c88651c6711a45d344af80ca018c3cf44ad895e021c2564e2d890238a633888669c3b39a462c4e1b911220e270bca2714c22a044324e1396fe300c6048bc11c230c3c23484c09c1f127c6514e0b992e0d62703c64f0c9a01a26fec6490c9601a26f4c06500ce115a6eec7031072339c37c4dcb978a105c5eb4dbd805e1b7a6d8c89f1ca1367e1ce8d95867a11941be4a4f949e2092649c6b5192536161178c929ac300fc6b04cd586421f4c40d4ccd805600bc2f74c7b866e0cd45d24ad983fe2b6471c4c4d962202325a2c827165b20b45f5490f94d2243a56cccf306b1297e282857080bf1bd46c286c680bb017402f86311679017e04c8b4d0c1a017a073c07901ce245451f892a91670cdc1ac409980ba18ec04c8b4900be17c439088b294531d744244a1f8ea6212204cca1f0131234e18787f28133017c5a8805d0c622cf42f88a5f1136234c5a086ad0ece28a404c850b14df1b1c50ecc4d143928a6356805f0be2297c37a8a2514e229bc5144a5f8dfe22ca04cc09f01323802524c7010d8d28a65a8805d0c622cf4514889b10921d9c7324a29913628a444d88490ece1c6c5a04a2990921d4c3b38a48943f1ec4741499394c2287202fcb3500be38a247bc46f023b0cd4728839514f501fe35687051c6d01f63b38d6f00f739bc424405f966a01ec418882d16aa2d4408e8b491652017c03e807f11ee331a03fc881013e027404d8a5d14be29c45308a6f150221244268753081e20643d38cad08c611bc725407d9cc62ca202fcb291cc620b45aa8b51110204745a4899308c611bc23c8b31165a23dc41c8a5d14c629c45258a6f14522124426840f0ea60174594809d0136026403e805f15322b7420384050c5a054c03f8b410d5a1d745a28749053e1e9c3fe82470dee08bc5908a0d044609ca03fcb5500fa2a6456e807f15b21f843fe829f143e1b6256cc09f013a205c3a48719168a2c844d0c6b50f7638aa4c9c99301b22ca45a8882d16aa220408e8b4909b2027c04e88f7107229745318a5f14e2292c5308a6f14522a044248cad0ea61e9c40b860b0a421c944d08e0a93272ca44168b5516a2220408e8b49013e027473188f71072297452f8a5b14e2298453e8a6f1502264c4248cad07061d4c3d3822f1b62205a53dca73132e0dfa4cec9c71339292636c8b409207006405c8dec91ef1c0c73d411d90620472477c7a70e950476594807b16a2225438387e300fa01fc4168b550fbe1ec408e8e631071047644a805d14ba297c5388a6114de2a0463f8849109a32b462c8b450ea6103c2318b2d0e9218b4203407b8c76017602e8645167a04745a688ef00ba2ce43228b3d023a2d3403d8b4911ee20b45aa48f7914219643d888630c1a2a0459a8a6114be23dc622407b823a2d3402e8645167a01ec47748b3813e026456e807f0a92152c288853080f720b4459811d169a01ec5a0870300ba191459e8b3916aa240c4458659118a292459848b3823a2d3403d8b410e0601743228b3d167229ec3068b35106220b45948b551cc622ca54acceb10c529ee08e8b4d00f62d04381805d0c8a2cf459c887f10ae215445688c516aa2cc432c8a49166a31ec72f4a499c6a38444fbce1510cd22ce44586591072297c5308a8110ce36444fb8b30823b3a0c02e8645167a217408e807b11662d243908903813e027403e807f1c66386c40e48b3967219645a0888f1166240c59849f7813a026c6ee4903999a2c94415882916522cd419a88f18bc222d635687b1104a218c66a8a509167223c59c86591166103c4158b2908de36445408a7b14c229f451389bd116a210c3d88e2c916b0e4c26184c1037a0c3c58e83e3164122ce59c86591682216c3a988b308de372a459c88f013e026438087b11166219c2908a83149629243f7830f16421c9c2a4411d823a37a2459c7011ade3884433411d823a01743228b3d167222ac5aa865911822cc445e8b4910ae21fc04f809b013217844598a8114fe29ec5308a7114fa27dc50189bd0c4204c470788b50a42181c06c860f163a04b4093884111e122d643f809f013602642a285490bda1c9c590830f098a))) (q (q (ReplayFast.packedGroup 6 0x3d5e148874c9eab16c42dd85489ea7119420b84c09ea30a7c3ce4f4f907230a43888f4d96fe18345bd4f4b8b92171c6394f4981aa112c1b24f479e8e2dd41dd8b5a9e8f0e9c1d28b569e8b2ec43ae8bae9e87304c3888b8a9e83067c0e94f3f8f1e01a428f86e09e7b0bdc17d81f09e770a7c76b874a9e733b5c3a44f37811616dc3a88ad905413cd60d481009e6706f434f4ddb8d6a376a790ce331e413cc62348479174d38ce4338f1b1c653cbe7928f2d98361d746094f2b9e362ecc6fa8bb09e53306c6108f278f521ce2792cc1b1e3a304a791c6ad0eba1b1a790cbbb1b222e9278fca39140e3c7635786c69e073c0c60a875d181936f60168dbc9e3711e44334dcd98262e2c6e68bb89e3316fc3ef8f17810e1a4a78ac08501021a4a789c7fd100e1d22788c1a901fd3c3e28c85449e1b14442a24b199a8e2c62785c1a902053c263d48c009e0f1c3c3898c0e9e0b3c145ba839f16ad3c161da839d16b53c0e3ab876718153c065668b4d00d13bfe5ff861316cd3bee5d78af117193ab65b180df1755351e6a38be30c222d926d3c17d0bdd2bb626c863915d935be15e874a9a8f18343098b609a4b29343068a5495d3005c5744c579b6a21243b38b98963330145f5860f16d92c565cb8b930c1a2e7a588c41d0ece2bc46b8884a961b1ab41178b0993961be4582c60307012c063a48ad90f492bf63708a9983da2a6257cc71310712bd65ac83cf17192bc60ff8cc895db18a431e8ad900d12ba60668ae586ce0d94165821e95c30cdc1d48add83fe0d6256dc465073a130256cc74905861d42556c1bd076a131a54cc2bf04392a4619e8465073a08bc1be8d4709812a3e624851f0ade1d2253ec1fd197929c619a8efa80fb220c03e4a6b8e0a2b62534c8c71b4d298644e8c5694b322146f24a578e0235ba00ecac90039295655a8a5494a72ac45294a5195522942527cad1149d293655e8a4c94972b345254a3f95aa28fa51ccac51471285e5528a1694172a745054a079582281a501caa1140528065568a0093ff2ae44ff49fb891634924f8ca9913f526ee54b89f0807700a401d4031952200c200fc01f137502760168eac811b0bac04e404b8052012a010c0910041011e0488046804300cc01040478066011a00ac0150119004e009808c80230044046401d961a007252acaf90039294e57a801c94a32bb400e4a4f962a0072526cb010039292e588801c947f2c6400e4a399612007250bcae90039282e570801c940f2c1400e4a0395ca0072500caf1003927fe57e801c93f72b7400e49f195b60072041c08300390206040801c8083010400e403f807e007201dc03b003900c6018801c93772a3c00e4085810a007201ec03d0039016e4dd805a801f26ec00749b9937626e24c0c9bb130125ce4dd897292ab26ec4aa4079941601e2474ca0b11d1278650589e09203282c480492594162492484ca3f121123ae51f88ea91cf28fc473497d947e25f247fca3f11fd24ee52c893a91cb296447249ef94b227fa4a8ca5912a124a652c89289243296449048fd94b223f21a3ca6b068d27b65358a3893bf29ac4ef496b94d625aa4a7ca6b129d247e535891e928b29a44a2493794d224da4b4ca6912d1255e5348956929729844a5491794c2245a4e5ca71149d246e538891a816729c405949c994e2280a4d1ca711345252653e8948922b29f448a49c794fa28020cbc9c7032d269e4e389a69273285c49c416b942e05aa4c2ca17140d260e50b89fa8a03292c28042e994960ba20f4ca4b03d1209652b882492eb2954412494b94a220924a4ca4d1049251e52988248bd727c42f5494593da17aa49dc9ef0bd514064e485009273272c2804347930a0d1a49bc983068d0ba64ba82e883d3252c0f4491b928e07a248bc94903d124564a281e8832f24ec0cb416b927205aa486c93702d502ce48d80b280f3245c03c4909922a01e202dc90d00b5241e483805a91d7242402d400f91d6003a474c8e9001d239e473800e91cb23940074eab910a3aaa03ec70100f935463d88d5080bf1ab402f4c8d806e3232479c09b11e539d644a8e749b3323146cc4efd804a3bf26eec6ad1bb93be644683729a931ad46a44e4b87c63aba71cc7011c95383e0208e0e8b971c1471c40e9806a03a218ac09506290c4e04a8312862f025418b41bf812606fa0e0c0930381030e01180c2862302541884207804a081a101c025040508160128204846f00dc11b45278072149a287c0270a1d011604b85ca8043008402245cd812e1732023c021008d3ab615f8eac9d6323047584e8987aa32e204ec09d1df1177e1e88e888a63010429840d7813e177a015c02b01ad0cbe04e832e865b02741964333813a0cca0e8c09b03a1012e01d804a996f0aa465b41d38136074a651c041194503f601e80fc81ff00f407f4101807a0402122c03f0489040e01e81028663027419841d581360752121c03f0485091e01f8246848300fc1204223805a088a10fc02d043d08860168220843b00b410e4e9b81363a6a52fc58514bd3bf635686b70d722376007820511ba29a44a64efb90420cfc10186c89df30af41984ef7837a0eac2614ef58f6233b46224ef38ad61d3a778c8cb0e46210a777c71d10853bb673388649dd719ec3554ee98ad61d22773c8150b662072772c0490a913b8e2b585c09dc3) (ReplayFast.packedGroup 6 0x2c945cf8da517361c2c7d0c7bb10c62a046a28fd499b33e84666851d19b23ea27d0cfa1150235147e986ff1fab20e44188f5c9fa72e1c7e8cf9f1f9f20c45da4fcd84a613027e5c6df0db20b3410e4fc9861e13027d0c7171f413f1e7ca8bda9f8b10647e1c1fb06b13f06414810a9b4b36947034fbf8bd2179c09d8c509b4b1e6442d82cb05821b843a5874f0a2e16e46d24fbd9296187c3108f910d6e15dc2cc81370aba116c6dc4fbb804600941ae4fa190ce218c23487bb1f4135ee4158bb683cf269450289dd07f5042e0858f5b1af6079c5d08b89184e3ee64158f9f176d3ec647a8a869f3f3c6c23c8397045e3dc254ec9971eb1079e0f38ad516aa2a727ccc51d166b02f42f741e79eb6079c5b98b97172a2cd45c94f719c463d6259ac5e1166a2e442348d671502265c4158b8d045e0cf41ce837c966b2c945528f83173620ac5c6833d1f21079e7ad83ef066e079c5bf8bf117c6178459a8bd308d210441d4886715022a1c4c588f51166384c0f98f9e966b2cf455e8f831f2230020f3c3371eb6079c5bd8f9915022a1c4c589971c3e23d47d88b35156a3e0c5f38f71108620ac1c98ba91f0b11e46424f718dfe376c1178f7083cf183c0f38ab916722a7628e871b1f51079e19b85e1153a3e1423484111ace2a0453f8a871316252c4d188f507f60ff40f38137027a1c6c421839309820d6c16a82a90186248c4b786b5050d3ede18783a909813e1619b882b1f0a2a044cb8b791e622e9c7dac39719092a767c88a9d0e363ece1f088429f632f3c23483a908221304459824b06fa3dc27d7c35b07fa3bdc261815f014a060c7d6c141018624844994fab88f20dfa7c8c6b51f213e9e53f88629f431ec460a8bd916922b247c14f9f8f1a3da638a86da9af7042c7b48b151af63dd66128c090c1a2fba6bdcf5b1af62fac5bd83b11f322a046a288390dfe1c4c28e8f7517d13e6659a8ab510ce218c2348bcf1f063dde3dd8be69af73e847ad8fa71f322a046a28d7b1eee3e7a6bdcc05076220e457c8d7a9eef183454388f51eee268c68b833715962c3c7d584690752104477b835b07fa0fec45984c1026e04f40ed81fb0606030c48e896911be1aec1434fab97b61ad47ca4fa98dbe1b641668e069f333ddc4e48d1710ce11a47cc8fa915722ce45e88f830d6a2fd27d4c3b11a26219c234847b08fa218c40f860d15fe2cec55e8b3d17a63e0c60086bb0d7a1ccc3e08627122604f44724fa79f4e3e867d08b7e9f4f0cdc7bb89cb0bc22fc47cfc60d17f13dde52e8a7f10ce11a47cc83b110722be43068d7b8dfe35ec6014f758f1a1b62085cf5b021630445c08b9918262f945f983370bc230a46078f7715022a1c4c58997129623d47cf8bd508d20ea420888b30982092c1be8f749f3f2b045a08f831b1b1ad4605410b821636347b4cc0718463d3e3068bec9b1b3d6c6c68beb156a2fbc5bd8ab3166a2ccc57b8b9307621c447a781ff1a2a0cdc52e8a5b179e355c68b8ce91f060d64433886317ce106c20c847d08f61abc3e086c9189e1d7c4824d8d962a3d6c19b8f691b1a3e7c5fe8ab715f62cdc55c8b7d16722fe40ff8d1507621c447a78bd114ba296c7c18d571a2e33a45fa86c906b23e9643388630f821d7c3b0841b1f4711f423d8c729f3f0cdc2f0894914b63e7c6128f4f17153e7e7cf8fa18c1a2e1a7cfc3370bc2272c53f886708d2252452d8f4f1f332f6c5a68acd1f2a37d47cbcdad18393d3e1d88f4e9b1b3da47ad8d8d0c1a30926c6c6af1f2e2c845508b8717063e0c7af8b791e9e11a46c68a5a9f2f34547cb860d17b53e5e357860d1f2b2b345a68f83182d3da619b8f5b18122af459e8b7f17e2301468a85e107622f4c7a78f8314ba300435789ca82173d6c7b48ab517de2fb45bd8ab3166a2bdc5f08b931a2a07fc19b8bcf1f062f9c3578f951502262c4cb894b0bd2179c4158ba908f20e5c1be837f11660d74113841b11be247408580c29f2b3c6c7b8c82b17513da67b88bfd156e2bec55c8b7d16722e545fd8d1503fe0cdc5e88f8317ea1abc7b48a811316265c4a585e30bca20ac5d58479072e0df41bf88b306ba089c06f841b1f27030c47389229ee317847c98ba1184e0cdc4158f71176d3e4e2f08f930d5a20ac5d18b8d1f0a0cf47b64f938bc20cdc7c9860f1f2e3e545c54f97866e3e5c7cc8bdf15c23e764c38f9b8d5a25227cccb71096e1ab41f08f871056251c4218bb9191e1bfc390822f18e230827cbc3371f2b20ac7c28a810d5a252a7c2c86710c61eec7c24f93866e302455e8b3d16fe34545e98f8318021abc7c8c9cb14fe3a7a7c7c82b09593e3623c8f7a9f1704f46354a9d96d22c7454e8f829f1324844834f8795aa2d5460d8f8317bd3e1623c8f3117622aa45948f838c9e19347c0c78919f2216a4ffcb39002a004400989fe95230c3c5484f7f801e27527bec33713953d8e7b1813e9ef720ac5c64f799252244a7bbcf1b1eeb20ac5d74f7390562dd27b8c6ad1edf3c6c7b6c9cb14fd3dae4158bac9ed33c6c7b3c82b17553d9635689ca9ec31ac47b04d1588d22b8468a88669ec724c46274f618d6631427afcf5f076e0eb45b94f5f96f20ec45c84f5d9eba0e941d88b8c9ebb2dcc1cd8b7495c310445704f5b9eb63d745f8866717c53d7632c865f17c13d6e6048bef0caa2ff27acc33d06f9)) (q (ReplayFast.packedGroup 6 0x40f681e8f5ca0c3323c4a3505f88f23dca568c82b10522ea2085c10b15a218ec5d05057a0ae2e4282ec6af1735416e3d88b9ca0b32e6c3d58b9ca0af0e747bd50558cbe20a45c950538d661ac44704ad182162b44828c63b180d413e3dd8c00a09b300c3d58c009ee31ec41178f7110c93f366b38fcca09711e46bd504992c20962823c82917dd41165ef84651771410e4158bb8a083252450c86c8a07f20c45dc503d8cbe40ee4188b7aa073024404a8260a06f2ed481ac65f205540ce16d82e504b140c654b808f1b3a2cfa817c4f5139540b634d84c29ef30dfc7648f7901d140ae4188beaa05320a45f34ccb8282332c143502790522fa2812c82b1e41408e60687ab181540863578be6a03f20ac5d34ab590522ad280ec82917c9406e4158f30a03320a45e75017975e2aa46ce50158fde1fb41828f4aa02720ac57550118d76252a807c65f201b20a45bd500b852a1d2a804c411036a130a7e2c3951ee52b460858fc50c762b446134ffd833e139a7f8c015002200fa568cad11712308c32f83b11ff6296c63183371fe221847fe500786b605841fe4ffd9712308c1d88ffd200320c45f64ffd990a2eda7f8cbed1712308c1d88ff11ff53fe639d857b0e813fc652d8ce918b23ea2568cb8918463ff46088b8907623fec52d8ce910ce11ec23e886314ba345c59c8a65142a268c30b8ff9169e2c4c19b8ad11fe20d641ad81f520021eec801900586f6313a801c93112d60a1c1ff80a502814006433847b08fa218c5a78b1302c205943dd83ff0d3e0a1c67d896b189d3fc6433847b08fa103c20d8ff095a31e9c5a88ad10f76306454c87510e9615943c3863d00d13fc6431837b159e2d3c5898c4f120a15d47f88b5115a218f42f680690f7630647ffc7870dc13fc62ba8bdd0f4e2d44568863d00d21eec60c87870e960af4148829515b22d44316856b0ada3fc45274ffd98460ec47fd8a5d066e1c447d24ff987622d3c58984691f5e219443385ab0cc63fe47fdc70b10713fe652e8a671a2e268c47a8f869fef1da42e487ec9feb1abc3af873a9fc307fc35685cb0f8e3f827f9c1bf0d3d3fc60088d8b01753e1e19b846908223e1a4c8c1ff0e2226444594fef83fe1b3a7e2c10b0c76309c7e2865f1f9b20a45f64faf950e23d453f89a31502262c19b846908223eba7e2cfb917113eb617089109f0f0d6c1fe84c11dee130c052815f0606030c49089129f0302947d64e458c7e19047c04cd990622eb2634c7ab18b12d063d88c0296730ec4590c3371f892af63d88c58954b31a40df494581ea04a2085c10b19b225146038abd167a2dfc5ff8b9703fe0cdc4148c0507621c4441c8a5d1a2e2b845e98f8318021abc7e0494599b2042c7c3894516e62e645528b2517422e5432c8b2117363e0c5c88829173e1c444fb4b218cb22dcc4148b9f0e223f5438889f717222c945528a5b19d237d46d68b9c95833f644e58aa18bd223924fbc469076e27da4a2cf8719b2042c19b894515422c841d88b3918222d045608bf3181619647c18bd508d210444338a81150e262c6a288f506b23f3441c4b3987621c4441c8a5d1a2e2b84722865915722ce45fd8bf51f062f42722c1ff07620cdc388883914ba345c1ac8a5b19d2219c1fa8e451f8e2fea7f0c6cb189e16044824fc793923f0440f86209c8b07fc1d88d1706b2103c3888d1706ba02f46ab85ef0a1639143674fa583fe1ab47e04f978eee016c51e4b219fc23e5c7d28d1510523f1a550c9451f0e33640858b8917022c845508b7d170619647c18b7908d2219c5408d4510522e1c7af8fed8e0620e250dc28712de248a4a2cf8719b2042c4a28b8116fa286c4148703170d286e50d8feb90522e1a7f4c28312353e867ae8b75107233ac78d4a1b8cb23e824a2cf8719b2042c4a28bfb1822196450d87111f49286e5678b4f1626286c7d2c8291845286e0ff86af076220e452e8a5b1aae345c67486c91f4a22ca4a2c94514363e5e32c882917f1286e4a28a1b1052303c7838d151f2d3f9e18a8260943725147f081ff143634544148f97959a2d347cb8bda9fcb3d9c5fc4fe19052303a4a2c3370be20ec47f0865917e62adc59b86af03fe1c4441c8a5d1aae345c4e586c90d960d641ae80a90ebe1d84279841b128a36e27f0c70b07620cdc41c8a5d14b633a44338df508d23f843578fe383fe3f027f0cccd168230346d68bd49fbb20c45d74f8799b23e1c0854fdb90723f0452e4f879746309c7c3882918493f066ab8d170d96390c1ae4f87866e304c5c581ff1e860ec441c8a5d1aae345c570835d1f0e02f43578e3b9c761b2a66ccfc119b23f746048aff180e2aec59d8abd167a2dfc5f88c05172e36941d8866b0cda3f6c6004fd38db63f4c5e94fdd99b23f040858fdd0cb22ae45be8b39172a2fec5fc83b11b4a2fd438587bb1072296c6748c591fbf20c45d54fdd99b23f0456a8c2515a62c5c5a98b551716309c5fe8ba31b4a0ec432b865b18363f6e385883914ba07a45314fd98d763f5e2f389ca83d3323c19b86b5139617a42f38e810dee1efc48988e5050607d40f44e81845a08a46284cd99f8233646138ba3184a2e2c1d8870b1072297468b833716aa2b5428e85ef017a381c1ad87991d013f4e0f98dba952b2a5441c4cd99f82042c66c8ba117123e7c7d4c831176d336666c8b73154a) (q (ReplayFast.packedGroup 6 0x189a86bcf851e36435c5db88311e9d43d64188b26a1e706fc878c9091285435e7c28867021639dc86b50ef964e43a641890e8a1db15343a44ff39e963fca875c16f016e00aa874c60d1665435e30690d69f0b3e14872d0e51845439e19b84111dee0ff44d189bea1cb196431d8bf8a1c707fc6084f858cbe3e145c48bed076220c45db90e188f2437e385822f107231947ac4f858cb23e1486ec63b16f93e161d88f851ff5435e23490d69f0b0cdc52d8c630c763d6c4188f851755435e23c90d7118a2f3c4188f30a1b72e9c86cc831179d435e5d9883117d14356433886308d22f4c4628b40a1a725ac14350d190622cca866c7830dc1370619b841b1b81427e5318c8f0df541ee5ed88c50f623072128c27b0e95042e128810b17462e5c5b9909f20f62a0453f899721990abe20f884b055e0fea867c47d08f6313a866cd191a564334414860f172543365c88b59105620a41f08b8d1726210c19e8479045e0e142fb89cb0e36432e3568b98a0f709445d1907b213d43263b98a7c9f570cf47d550c588d2421a83dc82b171a41ec78d509f84a2042c5d1909f150229fc6a28d192189431e3098b58a18b2e7c5b988490ea64284861ccc7218342a47ae509f84a2042c84f8ba2a17708bc7ac509f973e2e5c84f8f1b21632e34854c8311629428637f87111af22e6284fcb730cbe2e4c4188b8d1eba0cf423c870b045e319c6634f6194e629b44e386210c3e04f41fc85a51ec2252a843c417037a130a592cb25002200540098a16a0f741545cb4251821609445c58fe5a1622e2c6da8a73131642a227fcb710c1e411a128c2510216421c83d825102160e5c1d884ff213e42cc7f244ffa0f60ec41cb909f20f60e5c1c98251066e042c27f8f671b6a29cc4158ad1108617844a5871b0d5a2eba27fd07b072e0ec40858251127611ec23e833717f22b2c5878b4b176a36d45398a6d138e33a4431883117d617844a5861f0c42169427f813d189e1ae4470507b84a2042c83d908796fe2df4859847916ea421c8418b7ea0f70944085907b214242ec6da8a6d19d242fe43390bd90523d6a85dcc0520e741cc6da50b98dfe35e283dc251021641ec859908b20e22fe48598db514da33a46b3882917c142de67e8a791b6942d60bc812ea167196484d50ab8aba278c02d8ad7001d09461288b8b215642c61cb83b1177220ac612418b831602ac0a050a9866e107485450af9322304c856c3370e6942ae1288b8b066e042c20e8db514e6262c854c35b15e2429e7cc8c12a1471ab438286ca84a3185c085825116fe428c48883970762427e84f8bac92232cec57f8337083a36d45398a6d13163374674835b07fa21944338d3d02c202943e3818f122142964988140a14711e45d690a10762427a850c479175a3fac84fc82b18093fae19b841d13222ffc7d6cdb514e6262c39acf9906b5094630b810b04a21cd47d68feb213542768418f5ca07b004c5014feb8cbe2dec81e8fea9f5b426c8038ae3163e0cdc20e86630cc236d45398a6d13163374674835b07fa0fec43280a51f591cd639a8397076224ec84dc8672133422453f5097814a030a848c013149524ee32f8ad1206d1cd630b8337083a401c8488db514e629b44c58cdd19d222cc590835b07fa0fec6b3886510ce07d405282e10cc605044998935124225bc06182870e6a252c49d8007212a42326fbc3711f7637dc553509590522cca849c83115ed401e19b841d200d424630b8337083a36d45398a6d1316337467488b316420d6c1fe83fb1ace219443381f5014a0b843318141126624d4490896f01860a1c39a894b1276001c84686131695401e7658a7314da262c66e9006a11f3b2c6b88ec2a11b19843318337083a36d45398a6d13163374674835b07fa0fec43280bf1f593e267c480c2a1172974844cd191b69094623c825116ea4214843c82b170d421623c8b752107183481d425188f2042c83d839304a220ac4218829175236d432f8a6d19d21c8443190358f622eca72fc72117650946085907b076211ec23c847d066e10745658acd169a2c3c5a58bb5206a36d45398a7514da29dc4c9898b1b3633746748a1510c618e431e825100d2015c1bd88ed13aa27ac83786bf03fe0d7c0b2869f0b9a3c1c3b38e5ea0df303c83b851d017a0d7c0f98fff182e1eac60e90058e2e1b7a128c3b108f22ed423d847d04a240d45a58b0f169a2b3456586390c7a01a4153900484a315d402c83b108f22ed41d7903510c6262c2348b4b161e2d34566847b08fa118c30b83370c7a01a41bd890904aa250c1af81bf03fe1a7c2bf825084ab242483789230012030a128c3b117b60e4c6079077017a0d7c12a825121061a7c3f981ad183a0ca4274508396962c3c5a68acd1596170c7a58c1d0f1e1c5c194881ca10307ec1af507ba0f641f420e833713160d6c05e84790bde20ac28e8efaa0ff11e483f500390562c9a2a9c47b08fa0cdc20e866110c2244c62788e5120a400c2a987630d761ce283fc65f15a141f65398db4a0f7107419b8db514e6262c1ad80bd15e241cc83b50798a3a1b7283bcc0f20eb14742f740f581ea04aa839ca731a8a41c63858cc6a0df242462789232006030c05480a512961cd41ff5005920a4012836c1f518d541ae4188aeaa0d3002400685eaa0cf0e5c7b550658e6a0a1a831c82915ed) (ReplayFast.packedGroup 6 0x9545c583b118421c4c41c8a5d0216215428e8d17066e17bc05e8c8b99160d724a0c0a301d107a612a8c25021623646108941032a2e2c1d88713107229745318d29184e2d4c58b8ad318123f1431d8f5b17fa20c432b8bb908ea244c47e802103d208bc60d825d03e607fc609851d21993f1612a8e131849250612a8b8b07621c4c41c8a5d1a2e0cdc4a08991214e0d6a7dbc2d904bd250612a8b8b07621c4c41c8a5d1a2e2ce45328a15139212dc6138b53162e2b4c604833708360fd47098f6b1826147431d8bfd0c4217842f485e70bde2fbc05e883106ba2ee40fa847508ee23944a08ff29ed707fc31d8fc717f9384e3098c08922343c40e0441988d2426a12ac419021609547098c0716fe3dac833909b1222185c85e4fa593160d6a7b5c255083211e47b54f818eda1fb2709cb7f16762bfc19b83ef118222f45e98c0308d210441d48e13138226fc4de898b134633a459088b307fa0fec4338d1f9a7a21940fa818f05c2163e62787ab21a5106620c858f04aa347c84c8d67201935ee68c89949a3f095420c905e8aa735c41ad44198b1e107412a83370832154c32c86630cbe406c68f8d7b200e36d45398a6d131633741ad8f8107f935ee1d4839721b5347e6da8337075e423c32c8a7911ea421c5978af32119154e80d909a883309542c7810b1af6197c33186591196107419b855320fe3e9420c83971b6a401c5398a6d1316265c66e835b06fe0ff405280e91a3e062a20cc65f0cc2198c32c841d066e3ebc7db8db514e629b44c58cdd19d20ff41fd88650f721eac03c890912e224d420c814100aa058414381f506bd106600480a508320a1a7dec30b0ede1fba7dbd09315d53ebe8688b2692df20c45d945538cc61964465841d066e0ebc8478fa50aa636d45398a6d131633741ad8cc916420ff41fd80bf03ea050449a896f19d221943dc87ab050d154e1d78337211e107423c8db514e629d4536898b146a33747dd835b19922c8405f81f52026197c32c90950aa53e9632f90269ee711e454e4d7b84aa042c2c790991af53d8604b8f4a9c4f0e5c54e4d7b90c6232c3d88f1b153b20ac5d9458f84aa163c807858f021609545c488c116f211a445e8b8515c62a7c4338a8114fe2a1c4c588f521aa2a745be8f73066e104423489a307fa04f409b83fb072a389c459835b05ba07841558d7a953b185c7e28fae8e67275c293458f84aa1ccc2c78bfb0cb23ee22c7c2550216230445e858f153a2a0453f8a87131623d47b08fa508d23ed62088fb69f4b23045e886591f4320ac7cf8ba69ec3268c19b8bf716162b1c5ec846908220ea426184c106b622cc1fe83fb164206ec18180a503ea35ee061891d12d2237c7ec8286953b095454e8469217d2a76085825511820fbc5e886592049249623488668b1f042c12a88bd1182041454e8a8711ea43545988bd900961ec454388f521aa29fc1d783370b1e1bfc38d8d7a8b1f2a1c47a90d517b22a0c6cd8a81132629fc1d783370b1e24943a98d791af73e945ea49258fda170c2a5850b0a3a24922c7cbd90e1e2f5428e854b0db2151c2c78aa58b5e035a54ec3af117a230480d833710ce219469e86590cc62bec59b8bd117ee104486a90e70f722704484898b126a37041ad80bf02811cce12a83370e6618ec7e68a81132e20ac7da8bb6924b3fbc5ea4419866e106484047338216095423c8d7b1182406a12aca9d170e24940858845154a0e5c5da8b4b161e2b2c60288d1066e40dc12a8bf9216636d423e847b14da20c44e38ce917d6218c2f089490c3e3d843998c0f182e3e1e28e87171e031dec36c4255924a426430b8a9d170e2494085884511aa2a941cb8c05075e40dc1c98b4b161e23443f1841d066e219c431847d08f636d45398a6d14ee262c66e8a150c7218f478082a720de07fc1af8f87121e09544f2805702ca173434f4f878652218c3d3886708c62d345668cfb0f821a7c60b81ad1dae13847c2c2c10e952a965c3841d066e36d4539898b06b62bc405e9076953b249454e8b7f07623faa54eca9d0762427254ec9252132249455290851ace21945bd908b198e20c46da8b7514e61ba454e4aa5a0e624960858f851502262c6a28925180e2dfc60283b110721bfc388871317fe300c3c688c51fa5286e3708a990e9d249649290e51f0a2a046a28fa1124a196487090dc924b3e1419b810b21ae24945c38c23159a2d345fc8fd11f3e2ed450d83a917b6231455282a71c0d286e7cf8bb516962c3c6118a8711ea29fc4d18a811c3e262c19b8b21154a23145ed8469082240247c383fd07f61304459835b00ee04dc09e81f504a6092c0618ddb14352a965a58b0f1596236425b8aa50bc240aa552ca85142a29fc4e48a81139641ec3108fbd0d721adc09e813b154a1a7a87ccc170d5e303a86ac4692107104477b49259f0a2a046a289251f4343545c449259f0a435c309810b21c22df4492870721063e82492ca8711ea29fc4d18a8113160cdc5c288c516f23d7c23484111b760ff41fd84c106b60ac409b813d05aa0c4c061892512fd43867c28a811a8a435286bcf851502351431d8b89184643561d88ffa9fa32e1c7e881051631414623c8c869f0b3e146038b7f180a0ec486a90511eb620c48708baca1ab4354085507b826e18827c2c10b1f0a219c431846921ae41ec61150f78aba))))) (q (q (q (ReplayFast.packedGroup 6 0xa1a2c7c58f08f22dd44188b7b0cce18c45be4d1f8e1a2e02554c1df0409163e6da8a6d19d239dc5c2402f805a042c0178aa90b1e2b425a4cd5914d92b468448a7f1c11163e2c784790c623d9c3338ad09553163c7b98e27168e2b1c585841d066e36d45398a6d131633746748cc906b62c841fd83fd10ca34f40fa80a5031e0b84489807911ca18c44b88bf7050e186c808458f9552163a48cc6b71295163e7b9909a805f00b40858b49005e24642c783971d0a2ed22c7cdf7005e24645a58b0f083a0cdc68f866b0cda36d45398a6d131633746748cc916420fec812886503ea163a742c83117d6199c68fc02f1232347a6fbc02f123211e45da8d1f0cce40aa68fc63117f124661d8891883d3073c0f44b49805a2aa40174ac994da271c30f4ab9934e29e2554d0991ced251609e8137018524668458af8805f00bc60e41e987922512017c3b1083a264460683371f5900b6085802d0c8a2e22016c1e9066e042c742802d0c8a2c4c5a78c1f17ba11a420883a91a3d00b60168c1f10562edc23c83971ee100b656488cd066e20ac016802f072e2334415802d106a2ae45548a811326246480e8ab58e1e0262554c337119a20ac41a802d005e2ae462c87ab1233233404d9029156a027a30cc9190ce500be04d8aa9175e00bc04f870f17621eac35787550132186450c4ab981360cdc338866f0cce00bc23c8df716922a044cb837f1eb200d430080e30456089c4a58ab90d5e1aec59f8c509693199c62c87ab15732ae431a8bf49573027c31a8ab8805f18d45d5402d919a20ac04d86bf005a0e5c5688667169100b6466882b01360cdc0168a811316265c7dd802f15a23e7e23c90ba805f265c35f86710cde199c818802f169211e41bf8f59006a1804071822b044e244c7b5894a805b00b432588cd1056026c7cf866720521eac62c8aa914d13e7e35f802f0f5631645a4d01717552b264668ac91692027c60a833710562ecc23c90af181a1abc4148be90f7641fc7b688649d0b07a47428f9f1f420ea48374f9f97b211a420883a910ce2a04543898b132e23d445984c104963d6454e4e8583d2042c8478f9f1f7102660ff8e84805b233404c802c9f3f233404d8dbd1056430c0ff870f219a027c73b86ad1502264c36487551f3e2ec2866cf9f1551430e7cf8bae9b7b233404d871b1b7a192c534508f983e409c4668ac91692027c60a833720fe3e420f4c1e9211e2e2204fc64b013d415e6e48d831be9347e68f9056a14332244a3508583fe0972840c097012a1fc2812c47b1a471ee443247978f2e348a562d03903fe2cfa26cc1cf07921392017c02d17ea2b146ce402da1421e0c016802f0dc1026e26c809a9c33073c70c41e9821607a484290250c8a308a812c10b07622be452d8ce9211e409204fd0811da9026e04d809f0d5540c68188b36a183243c85fc8f9004142f647d897921730084858c26104ba0b5c18a50af8c962b245a48a68a15b1ad44e541e98216421484781e91cf339e452d50a78ba21aaa850ccd708a229a2847c645021542363aa86c6a10b191460f5081889e37f283fc5e120ef18ec5fb507390622e9a837c46920ae3ec4433505f87620ea45ed4d1f938226fc4de898b134633a459088b307fa347c1fd505788223f2282ac63117ed40962098e098f622192209c479176e4004333825b8c622fea0f4cc23183e0ec457c410b821607a45d18b970826382412d905511962e44234902510cd40de1da90c4a04b232c5c88a7f20373464695425b9c1207a45d18b9720aa096a809ce31201b3e346dc8fd38eda21227c6c4211099096e20981e9173a38245d1825b16e538c620f84fb8ede212a12dcb2315ce2a8c7c6886715022a0c4c98963132e387c6cd87b10e123ef44158b8d067a3fac1178e310df61bdc7ac838509f60e8c4148b9301ca038c29288e911c2254c47d8c4f040e0084182825a9c6338e43b38e311979382620981e917462e5c7048fd30cbe2e4c5cf8b73201e403452d8c6310622e347ae90baa01f1c2c5b94fd39c12219c5408d451fa640368618b9e9fa72dcc3858b9e9e97107c4254e0988f242c2209c1e917462e5c0858ba11fa6230445e8b9d20aa104a20ace0910c9104e5b98b91172e415c2348867150e23d45b9830f098a06d42608413082a401c5418d9b1502258c5918ae715461ec438487f10b923d2c48288fb004208b412f5007876a3fce0de84c49fa707a47e98ba09fd71ae411486f69fcb430441c4fd383d22e7c86081e917462dcc0858b9f172e18ec42a8b952142196441c89f714b62e4467488c520b6218a7e8c613172d07a612a8b8b1fca07a272ace550d3d3f3648281b50606313a56dca150d3d07a612a810b184e07a45c588c117be22f4610830f08223f346098adb15c13f365c588c117be22f4610830f08222b6c5c588c117be0ea420890ac9f8f06f40614adb9a2e26fc56d90429f8b17242c087ec9ed71aec47241e984aa2e2c61283b1184e042c0f488c517be10444c88c130f1a3f1452e8d171ed53f1685c88389ed72e2c61283b117be104485741e984aa309c0f48f6b04aa30945c583b118421c4c41c8a5b18c60cdc31d8f5b106232145dc4f6b84aa30945c583b118421c4c41c8a5d1a2e309c58b8ad3066e3f147e38c1303fe26441ae841b0c762ff47b58fc1027a1ac43598f929f8f) (ReplayFast.packedGroup 6 0x2c5c569893910a229cc3078c091f9718c463ecbfd0bc2252a49cc9830d5a1dc44838db911ca178c29186071272168c83f890d93962652375cbef01be309c5ef842704921ab4285833507262d4c58b8ad306b226344c3898f1316322463189f3125a1b34365838119760dfc3a987670ee61dc4375823308c611942368c21179a243402381b7120a36e46278597022e02fc46f85e30a02168c30341178726045c0de8c090bba144440e853104d615220dbc0c1036e045a486c427069223ec482815d018206dc87e813112192cd635686bf17720cd45a98b17171608bc0ff8705214628645108cc318c6259c6e686f7070209742928ec901ca037c860409990562ee419a8349107e20f41c98099184e43ec1f183e117162f7c1178c7d084e0d644c689871a52323c631837d08c611945e68b3518261ab453587050ea61d9c12c86f718420c043d38814966b1b7c7e5821115321014206817108c102664158bb9066a20a45f7883f107a0e4c59a8b8b045e02645e690ff0ea644046098a6b0b96104450c8bdf18c60f841c080df16e144065aa8ad50f32381a87fcb8b18fa2ee4117833510b61b642078c1306b21c144c68d29191e0974878d0f11b99026641e8b5515aa026442d90e7888a381a04ccb35171620ac5dc833507262d5456a87530132103c2238a6b0f2e304a04ccb35107e0d2441e8b5515aa439c6098da71b56440476a8c210132306a59ac82b177220a45f7883d07260f7c1f18b3517bd439e36f8797153205cc2054c7d83e607fc87f4b35866a0d245aa8ad516e2037c59a8c7d179a440c4ca837f08c6439a881cb3506922d5456a8d1706b6103c42d91018bde381c87582c3081531f619a846508220dfc63e8994a1ff1b7c60950fb96e22cd44148bef10562ee406f833506920e4c61390fb130e318c1c0837f0bde369c117846321d62e2c1ef90fd17be11945e650fd880e10341608460a1f720ac5dc8335107e0e4c1ae835b03e6109c36f8bdf18260f7c0ff8b8aa1e314840218546a1cf17bc8758e0721cb101c160840c94f720ac5dc83350e021ab41c98b53162e29ec8708b8b07be2f7c44e842721ca1b1c2858b3506b6262c539889d18a943966448a7510a5438619a87010d5a172c535822f1432109c6618c630dee0e041be81911aa129ee4158bb914f62e8c1ea83d917be2e2c44e90dd882e2a4253dc82b17720cf44148bef072610745358b8b07be0f8c5ef8b7108ca298406f8a7aa1b71fb4671883881331ea438086af07b60f8c1e78ba317162ee404c8d0b845e342a86bc2dd03c20a12869c40708160bd476750cd84321b6a861c427075207fc83850af88de0cd453d8ca0a13338f4847cd571489422e35790a1013141fe1bf8cbb08da243a83ec767109141c64c9898b0d9241be4108358a0970f141e18b18a0631284202502b8af2143a814d0a10d8d407610c87870f0a0d8c1b3817b00d12cf659e80130022293280bc6b30672252a7dcc42d0ee6212a742c6b30672272a03ec07d11061d9c7428fa114893eb64e7850e9ee300e47b84e8591061ec47d688630b4e00e44328e85032a1c04356876721021fb448788ed13ca276c7dc8a6ea02329d44244fb98b4e13bc2be85270cbe01127d6c8830ece349a7d0cd1910913dce4148b4a9ee324146964e858f621c04441876705c60b6471c8a230fdd389e0d080fc9a5b169c66dc195189d32ee1bf82e3070131c605f833b06b52cc62f7817f1a592ac67a48cba8dbb1c7c26cc0490a8d116635a8c7087eb1c4441c409b8026005401e4029805a042c1f783f5108a136422c88cf083a11e423180290dba264404d8bb48dbb00a4016810b07de0fd442284d908b2233c20e847908c62ebc04dc09b1c4e2ac204dcfa1005300b408583ef07ea211426c8459119e11e42318b3100522ed47138b6c80530ec41fa84d9005a042c1f7884508b2233c04d8db514e6262c66481f30e2e336c28e80291d0a1b726fbc66b06f52cc61f783f5108a13646fb845895632db45b389918762264226cc3f5083a11a4016810b09b2417c5588b3117b626445ea87170a3a191c6da878f14e61b744c58a9783e6332226cc02d0216233c1fa841d08d211e42318f731f422a5c7b8899109b13e861fa907d075e262c6a28af120e2303a7b9c02d1ece042a26ccbb509b22db27b8c393076213940e78b6c9ecf1c5c2ee88cf0136336c0148f67103a0ca4323864300d137de085802d119e026c6fb4f67919e026c742c6470f1d0fd608583f50c8a412a704c66b10c52d363338be4959b0b1c0bf845e952f2f545d784d916cd0fd6234802d07ea2b345a68c231b5a2f6a209c0b500550fd608583f50c8a104a1fac469005a0fd4047ca97011e2d3c6d68b2e96a3297441c43f582160fd4234847908c600b408583ef1c1219145db8bdd119e2d445b78e27839e0f2427482c70c8e117a5a8c3b1132230445a88df7820a37da704c46908f2118c7048645176e2f745b788cf09b1382608283b1132219145a88c111bef012c66d4d5b8652206266dc5dd19b50fd61d88ad11ab60fd46a28ffa95a31914589458f839e13921fac3b11ff628141f983f508fa0cdc52d825b0b1e433c310881f0bd2179c47081f51d0224522c7ca8110c628141fa85a50c45096e322825a805b042c016802f170a163c5684c97992e0d6a6acc1db0556)) (q (ReplayFast.packedGroup 6 0x32ca034cccd00d131d66668c748f1333343c44f1f82fe05cc2044ecf872e438274bc66710c516162c2856e93e31d9c65e401f803e23044638a4b13e220c469249f1999a007c45888c1118e0204042863b0d22333401e804111e7182c4194859857e0a8201fc32504dd007e66688f3089a020c00f803f07a20cbc164885a807f007c2268ccd13e20d8c1628e06803f3334226801f13e23a5c76a88f310b61e5c2ca879f059a0d8a00fcccd089a27c474b8ed5147200fc23188f3003a00c44dd801f07260f541e883d3077e292c5018a0b14a2216c3a9879710b2281c51f849114023b3c450864514993b3e19e86af0e26310c52e8a6314b6355c4e58d9b18c61b2436384f31eb20dfc12581f70456037405687ef11ca1eb44894e97999a11344f8806302f213ac1ea83d31496282c6fe8613149900fe22684e309ce0f541e98a4b02f23334479844d0102020c04289f11daa074c42d8797140e00fc51f86a30fba21f2479c44d118a23cc3ca885a91e7333447983d113e22314226885b1aaa1e347674e0b82f2074a66dc17302ad23ce462844d11e60cac194885b0f1a087c1b148f3999a231422688f309d531be1cd83351c1620e2560c59d19b500fe00e888914721eac3a980311376007c35f86af0e1a1e6c74b8df510ca065401f8e1b21b629745318cfb1aae28c46cd86c90d8e1ce465887ef03b615f427882df11da01e4627891313c625c4470855b196e0d14560403f999a28e43d5888910ca118c01f803d07260e44528847908de2804529843d18dd3a5e666870d008200ec5408a831326366c3638e970fd9216666688590b2a462c51c875313e200c44dd801f0c9e1e5c6aa8069140e007416686af0e1a1eac44483630726386c86d8a5d14b6355c5188ce91e3e1b2465887391bea21946378cfb0afa076c16f84f1032a2804476891307ee278c881518b999a27c43c1878b0f1211548c58a4b1bfa05f4526836506d2184c10f83d71415463e0be918d86ca0da41ec821ea317333401f89f10f1211543be878b0f06020c01d918b066246341b1821f0e4e09da8c6c45507b23b3a8c5c4551e920f44767c21f02fa0da204fcccd013d31be66680831d9e31bc4325033845a40cc37b409f918e027a8c4c1f906720d728c3c3c7072142de85b8cc8a30b199c4fb40ff834203fa8c1c6671be94606211820106c145fe208833714d545f6215884ca2f719b44335179885e03041b051778cde0dea8bac07d0039203627284e1101a23428b9c7bb10c945c61808816a2df14846ee516d8cce219a8b5c5bf0e9106260c3818910cd45a651187f0a2cf0c3c2138e82a2cb34644df51638792073c27051618f521fba8aec2e322b9457e0f181d906b1457616b84c0a2b7110c1b4514581b245127e1c4231f8545662118359056213028abc60d149545562d386f4a2a726fc8a8cd191ca1453e17e84b298ef0a7463b514d884e11bc19a839515022a1c8a5c98b132e23d41ac837d0496452621388870981451e19a839508da03941bf506d83f641b28a2c1ad024d36fe1ca84651b7d450e3d58864a283066c081513f90ce34f430c513d909a103c896513b919644e63908842a26f154c42551358f82243a0c9c48106fe064c43351338ee22122898c0a5027d13ee21684faa25f120406e837ea25b1964433862108c604c4203512b886644a647589aca24f184c505512589e2156a891c99d070144864168d24886323ac4d68430a1171c3c845511f905a14c288ec8951072446e4a48a5a9a5f08bc1d28d2f15f1446621e8404a22f10dc20251158f521ad4684511385e20cba804c4672011444623e8ec4a21f13140b384c0a21b22c442d510b8402108c1ac510988fe3b244325107853a1d2a882c46f06f9440e560855aa203178430f50ff839e13a287dc71103fe37be6f78838a1cf06ac0d284088d631ac435988dea1431ec47414f25825e04ac0cd81d49cff1df43a44aa58a8e2a942a54cbf929229b25aac19f03a92cd63b9842910a52b561008e7e94f71e1c3c28068933708bc35b838101c623924c7c3db125b034c1b248f98e42152a280c5230a4a314208bc45308aa01a204cc85b08a6115465f4047905620a45f783930132011c5b883e3022d0dde42d86db02fe0dda08bc50b022d011e023809910562ee44148bef107a0e4c2808bdf01be0cd428e8c130d5a142c5aa8ad50c762ff42f086eb179a439c42d8dab0ea6381c610878b0e02428479246eb88ca24341bf450190522fbc41580990a160e4c1ef8117966a14746094047808e304c28e8098808f309c04c850b10562ee419a882917de20fc41e839316a62c5c59a83df07c62f7c5b8842701be1bac100850106b6261c631892d1842045c023804311f241fc2cb860f036e302449cc5dd0a91011e1c9882b10522fbc04c850b166a09240238116925b1d9c53d41b78a0614c208bc82b17720e4c4148bef0132142c59a83df17be0f8c5b880df066a109c1ad898718c60dfc2368cbb131629cc4c7892d107e20f45a98b1715a606dc49c87530ece1dc46108905022e165c6274939872620ac4148bef0132142c59a83df17be109c4284501840207e406f84270d5a0cd45a98b1715a6030405f893914ee266c515885119760dfc3b886c508da241c48288e5189e178c29186f50b4a16ac28089f90c0d24e606f86ad16a6) (ReplayFast.packedGroup 6 0x26a2968c05d0c86191c03452cf90d24b3671092069bdf1c346f742a18e9e1d2417b82a0a59701740098011002a2802964c8770e914b1e48f8926a58b0bd41505199a332308a961cbbb111a2f22960c05d0f1a39941bb52bf87be3bc44138b9d17461c9c42188c1174201f45cc92bd80ba147436c86df1b4e165416680689de30f7c77852bb8b6a141c2b752b9803615a41515269834249a295bc75717354ad614b874aa5671eec5cd525d8e4a4972958c04923a54abe1d38b8ca55b233c8e152ab8b8e1fb2954c8e912a54a9e0e786aaa54b406c52e51318c4a187c0c79130a5471c9440e52a18092151294fc49b09322c9294ec32909d54a6e02e8815065237f294cc1c50d5509ae02e826b00954a5e1f18edea52b29fc62c529388f20cf41c2529182162e3a947c8491a223642946c07d17394a2e02e86a7039a3b5c40c5289815e04fa943c27b0e754a167438d1123d54a0e4e58a7f10d5396e72d8a28a50316ec6b0527f8ce2219c0c88606a4fb3444492527b8f7647fa93cc33d24e549de5c7833d171949d62c385709ba70e546e95273997e2122938cbc303fe2dda77dcefb16e949be0d384aaa4db18bc0b98154a4d72f1c3b38bc2a4d302e40aa409b80ba004404d52678d5a499a524c6ad149142ee85d8b9ca4cf1bd43828701170949962d6858301ad41868308e4ca4c70bf43ee526180ba004c00a8011149d497e0248278a4bb012413b525b85f63fc602e8ff0961b1c145864ecf8ece3b3a014c349005144563849114805f0924017402d90ba00b2859c885216509561a48254990f0e7c6435245911e49124f8c70113e12b563b08ad48fb701740b780688fb31f6404587da8053092401452599136404a017c85d005d46963b391a4a30b22348c25167913a459a697c70b1a5d140601c8500a143220c850402d869200b212ac85d04a93a0601b8e80a15f0e5485750fb876243ea81bc893206d431644f90c4a10f227c84350f3812643ca82bc88920ad47c644e91f0a37f1abc8df517f875245fa7e1c3a91f85435644990d494fb1c1453e4f378b7e3cda6f3c6b51bcd432638290c89583025c5604d2d807234b292bc8871ca140ae278902a808f209c023485983da2162713c0b91c4d16be2a385af0a95495602e80130022005452940ff817203fa929c0c90175358602e8d609fe3004c7f85251867a0e02927c4791eb149362138e49872a3922925c46f045e4382924c0bf06b947de8d691f6a48f2a6420252458cbe37d2921c6610f6e46f2920c88510911bb63768a58a47f107489b523d913e315291dc66106f548e606983d706cd48de20e884aa46b11bc8705233856e0acc12c5123a24628b2918c8cb1f6548be68c8c54a45b33cc459522b83da087a894d129086948a614f874aa187109c861922794e6212a912ca63107137862328de0a4470f5c0698edea44320b490fc8271631487626184c705b20c4a90dc335070148664e4861e8d671acc0ec86c8a42f142c2a552158f8e32b41719206a4270f4c49649d393a625fa770c3351dc1484600c802aa41f3984432520d9a2e0d82905c2b50576131a904c2b30625481e35686f6a40b1d743578dcf0d92103c0f98362a4070edc1fa52018ed636e28ffc46f0d5a1c141178e170ded3bb63d58eed1c79289e1178a26a3fb224c69391f8a3f709e413b81eb044547e644986591b2147de3dc87f0a3eb0cd41ad51f387420e0a8f8c76f061a1fba8f7c7b908fe32b28f6c7c7195947ae20b884a8b3b16742d587ec990f11bc64351e9856a13028f3cc990d9547960a9840aa3c71d7436451e18c3e1cb443151df93ce1732537c76714dd477670f86f4a3b7459426151d9872e29aa8ebc9cb132a321a8eac5e11eda45b28e9c12f025a02d408151d183fe47328e7c46310cd4736365882106b9472e2a481b70a95472629885070e91471e1df8364a38b105c5d251c386562052228c4510f1147062218404a37f1d5439c51bd9112218a582c823160946ee5d28bcd13422f128dcc29f0e9d46c61b3836302f646c28dbc363236b10fc2208068a3670d9c1b186db0dbe05ec2c991b1859e01a28d7c29d080a0bf43a551ad85b2348a8d5c407081a05fc1608068a3530f641ed804aa34f261454251a5913a3a0a8d1c59502fe01a2550c5e7154146863258dfd1aaa467e222885a96532ca40098011002a29428cec32b103940b64268a7911ea40b28cdc8651a7a062416d8c4ea333465c5ee888d184d465e440889917bd465601380250d9d464e54d8b1b1215464602d8a3d0ee9462e361906ea207310c64c8dc8963b033406a815694172c7400980150022282a870c335072a0df285dc7a91735333685d8bbc8133333404c4ab1999a2ac208bcccd022d026e666809a8f2f33343cb4a7b999a29ea76acccd1da93e0e6668f82a03b333480e4377999a0dda598cccd166139166668e449b2f33346cb4ff1999a3fc279fcccd1e7d36966668da49e77333479d4f51999a3d42041cccd01053c566668f149e73333479c4aed999a2bb2040cccd010100f6666803c810b33340424041999a0102703cccd1c0d1e3e666878e9bfb33346fe479d999a1e7276bcccd1dad36ae6668daa9b4733346d14d55999a35526d6cccd1b5936766668d9c94d333345344cf9999a33e26cccccd1b3131e66668c78993b333464e4cb3999a))) (q (q (ReplayFast.packedGroup 6 0x500625484a700254f3e12a8bcb16ee2f0c9e78bc4a7ff4fec9fec10b17954fee08593f9979a4fde5e1807d178d4fd69f080d5041e01a29f9c16f02a94f769e18c2527ba309a9f8c20b03e14fbe613806118314fb660893ed183d30ee19b8c3aa7db372460c53eb83e220bc1224e838eae3a0a9f4c6b50ded4f9e6118c1f18322e245db93e58f524f8e35a8d2ea5cb4b945bf53e1a67a4f7e1df8362a7bb225c60453db9b1a4f663658f23173607fc5c153d79eba20e29eacc17181e3c8c61144cd89a2133440c53c3a7a64f0c61153d39102222c60353d1984a2e2c60d8c2718262e8c9e7c75d21f546668cb9198a79b45cc60c4d83982e303c61191731b063c8a9e5c7bb182d4f263dd8c0aa78f2fb49e2c60d180d4efe9df8c26a787221460253c1865a235440c438f83e20e3c41953bf981230945c58c131e5a2e8c44b90faa77b0f6480653bb87b20d8a9dccc1116262d3c5c48bb7174212e619a84b8a76b4ec49da93b7984e2fb432f8c06a76b4ecc03e939da73a2f929d9cb53162e2e2c6098ba31d9e2ee29d8cc2117d2197c60153af9842018460a53ad9b0649126c6c6ad1b194eae9d58c21110a300a9d5c883113630229d4cc21110e2f629d3cbeb0cbe30129d2cc15170a303460e8b9d0d5e43ea9d1c32505a14e866148c0ea73f360c363539d8cbe2ffa9cdcc1f184e308c60c905718214e665f58be517d237245f35397866a319a9cad2d3183e308c4508c06a7234e445cf5393983e2f7460c8c11075a440a9c8cb8d173a2e6c5cc8c2d22054e3e646837ca71b184c5055175a2ea281a9c5c0690aca3ce29c4c1a7034210329c3c1a10172040a9c2c06500ce117a9c1c8cf254d4e06381920726ff339c41c537d88ea11dc6274a698c9629a29bdc22d26f31efc37b53778cfe19ec9a8c01326a1418635a9060a6eb124c2745197a32e2f6c4438c24a67f01a499e933ea6e7164499e537196b618445d4536f987e034c2c88e07022e4db610a836a81e703cc04d4f8b826e3e2a7e4c8a3076e3f229b5c8ad0f25405652e8a631a32366c76584fb2029426655a875521314da65bf871318054d9e20e923726cb2ae41fe53639b7224bc09f536187920e429afc41d1d7d00ae2f78da700554d7618f826ea6b703c41c853598ada1d229abcf4109cd4d5644a8c20a6a70bbc40c53518022005451f534f97be228c610534d9036204c164832ca69725444834a55802a00440098a54a6932f3c4528be2a10f105c84389bf1a322132198c27704ea0b141985347858a0cba9a2c21b23621b829a1c52d0c154d061ee81cf0251358e6b1869ea26b1f0c89a533f819e0d9299ec44b089201a2996c0d100d11bbe443846f0dde4cb299dc88714e6394299cc99712961adc64a5337888a3b4a99ac3c123614cce9998b5f07422d6a999c3b9074e2e9a3c9cdab0f264cc642d932f8c9a045a996c8652657454453f42a585820a92994c44d06c6216c16685950f3d4c9e10686de80c31eec0308ddaa64b23047c150258c8e3b5a806c20b06c51e4e3c981169c63297452d8d1919d240949928e310f6e19ac8de4e3188fa38c4806532594b633a48128a5d1a3238c44338d3d0cda4036487900c85370a6c0095323835a488a88dc6b522354c8635a92f4a63f102c0d18156a63b10ec21c8068a637111c2228068a63315546395317915a36ac98ac4451c0d38fe1b18e3f06d1468646191a0a6271abc6e7875d194d4c464c38358a3d30aec8f4530f873a0cfc1139104a61b055c03481a3088a0a4c202530b87260d9c7ae53098f9a1f3c00853078e061c2c5c0445198221c445c4405d80ba11428d1c05d234546a602e91a8a35701748d551b180ba46c28dbc05d236d468602e91a0a36701748d9409f80ba027a04cc05d01312ac602e8ab0822f017408b479780ba1e5a53dc05d14f53b5602e8ed49f0701747c1501d80ba40721bbc05d06ed2cc602e8b309c8b01747224d9780ba365a79fc05d1e7d369602e8da49e77017479d4f5180ba3d4279cc05d1e71004e02e801280230174008401580ba0052703c05d1c0d1e3e02e878e9c1f01747074dfd80ba37f23cec05d0f393b5e02e8ed69b5701746d54da380ba368a6aac05d1aa936b602e8dac9b3b01746ce4a6980ba29a267cc05d19f1366602e8d9898f3017463c4c9d80ba3272659c05d1965012e02e804a99470174651406980ba01a263ac05d18e91e2602e8788a60b0aec2184cdb881610140d18cda98cf1c2c1178c6710714c0e3818201197a4c0615d8358a5ff1ab438186c6a5fb1df43a652fb80ba18f431c8068a5f305dc49652f791460eb462252f591460cdc1d6911ba2363112979c3c325e3034c97051e38d5e478a977c2cb044531c61d58c70a5db017408b885b25d70b341b4509180ba00548484c4d80ba1a2c3468c4ca5d319545a250cd80ba086486686df0b2646c2973cc2108de2f62972c22f17594b8e1d0889d1a0146d602e91b4a5c30174496836715624b7e165817f08b94b7616782cd06d54b6e8b291eaa5b3033c1e98364927f247c49f52d780ba1e243a5503d80ba005481e4e719ce21fb296ac17324d14b4e9698895112e300a969cc05113630724d4c89511322f6225cc397045e1c1435681ff0d9628645108cc318c6259c67e92070df20df41c0903304b20d641ae85a903220acc25c8169121e) (ReplayFast.packedGroup 6 0x514e6da9401973a31fc5cd539ba6aa51c26cec17d1b394a9e04494a6870f14741c34f8f977a037c5ae4f37899e13443554d9d82fe0da2624c8b11b3921ee1e183628997301460e88a717b512d645d92a6895312a4258c9a9183a22745ed44a997ba308c4518c1e871f0cf488a438d87860d9a1c3cf8f071e06ac314947f070e31242df8014870f3e3c1c7862928fe06ac97d8ef30c7617b431e86310c56524c2c8853f0a7612a42658693096a12c478a94410b7e1d3405d8859057a0e1c1c6947704de4ffa265c87b15d912a60d58ef30e4212a479b8692895306ac439887b0d16356c25484aa871f524c7c785330a7e14ec318863d0bda18ec97d851128020e3c26592fb28a64e6a265d4531056132aa29c089010e525c3ef900a8997234426582fd09623bcca5a80110ad61ca43178325078e49a40958e9b09d64fee160874e9de70a5477980128997502ca5c438fa5f618ec31887210e4a20cc9ee84cb0f9e1f341c784952596004ca29810a871f4f749fd819d292e517c14a838f041e042c5e08b5d0c262f22265d3dd1dc6402ca4b93fb0926356c26692cb09960d940855497834e525aa00cf8f0a224bec2f686310a76524c29994010936126441394bba9721f5400994b6a9733b8c80594b7802252d66928a4aa80320bca004ab995720feaa00d2fb10ee5002a59c41d082e2e42a00d00b2592502c31684ab24de5002a58c6ad14dd52a645c8d5aa92f068ca00c0bb0101437e5e58bb71846437c5c45127978634ac5ea44a98952129ca0081d500222cf4848945f224d524e4168f8f292606ac314947f106212d2a49cf8f0a6620c430581a72737502c25a4f8f8c62525c7c781ab2736524c414939b9f1e194ca4b863b0c62118c28586ff27ba52a4a0d939b109229cc536899319d2219ca1d54a99f1e06ac318853b0c76525c9ee86530bda1644231850b0dfe4fec9ea83930e4a52b4a5453fb896223549a9c2fd26a53e3ea4b863b0bda18c42c884630a161bfc9fd87210e4e5104a548f8f07aa52b699e8364a95752ac603889317b952ae443888517a552a60858bc517862f2c3ae948ca7f714cc31e9497295218ec31884630a161bfca2c853f292e14cc31e94a90dfe142c31d86311eea4f749fd85ed08c61c946c68d83279e52ac58a94ad293212d2a56c591267a471aa55c4b1034e0674a2bc12716314fee318808b0a76297c04385330c7a525ca5492fb0c7617b4231850b0a7e52ac3908727105620fc317815524d22ba4095944127f6301c5f68c270cbe515aa55c2fd010e1bfca5584ad1b1a52b2a57d213163152b637f94a11ab6133426b91d3163152ae17782fd08c6124c46a881928b152a6a5288310c16297c0d394a7811612d2a52c60b24d218baa4bc879292d5276626949b802a520e0099482a92f526497d863b0c62142c29d94972936209c41686ff293a527ca51cd8d29434e54a0d949518521b1c6448a7510924f1a846d41b2119527e45c87d11ab5527641784aaa937526452f8011291d526604481a314be18baa4bc82d0a7e17b431e86310116021c24c8a5f03aa18bc0aa80b9024e487aa4acc0f184629bc60e54938d26022c41584b4a88b0ca4a225491906212b2a47d48b0c5d52366c6884914e629b44c98ce928761b1c9e48864a11b355c68c88492119522e0b981a302a952268da8368a90f4ecc6105485874220e2a41c0111a4950f66078c25287a308aa40cbaf074e2d9aa3fc2fd0e9151f65288a4f147e28e400e8a03110651eea018e2122e54d7e5e48c17184630749af8b9ea8f33094a2a8838a8ef4cf47204ab195620d8aa3acc19176e26845c451bba3762ddaa04cbc9184a50245c35355a6aa309c6118889183d416682c8ba2a8e71ec45e354719796309c5c4802f174133365d48ccd16f551be6018c01175a500c5bf546da67a0da2a0ecf5f10714ea69d4941d113a2f7aa35cbbd005a2e4aa34cbc50eae2f1aa33cc1b0eae3082a32cbbd28c718445ae5461866e10441fe545f824e0e1c0974d139a262aaaa2ed17317ad509ea138a80a8b749c45c754599b1a51046c18f75281a2a044c9908d1e061b1c614545798322edc5d08bed16de1eec7708e2310d551565dc839b1745514e1df8ae4a06f40dc49254518f763062a27c3d706c9513611082d0a897004400e5403845e1162619cc33176a0e545ed4c33985a30ca9ead4032876219c5408d4510724f52a24c88b1805511e6108c0911423092a22c8c51031510e6098c1b184237246125355a6aa30944418c1ca8573094a158ba2a7e702dc9f95441a756309c60f888f180d42366088c19211a307aa1fcf03109550f603e8c1ca8773cbc613543997962e845ee8ae1171150de032806708b950d66138c1f11222f72a19c9930d8d50c65ea8427173150be10782d0a85b2a046a293d6a6ab22049aa542b9826306c6108bb928530e6c881542793261b2aa12cc092847184c5b850379f6240daa0dcf0328363042a10c29903e1507e25184a50025507644193a8a83730643aa8c1ea8334ccc41c54179702302c5d79173282b38844d0541396f6480c5e754119716480c5ef540f82164f5c5e4540d90ce21943d893b0a8170bf417a874aa81300bc5cf54079716309c6098bcd18362f7c610830f0f52105c8d25405919e20626c1cd831849500e50c8c8919d2298c43388391849)) (q (ReplayFast.packedGroup 6 0xca4984933d296e53743fe84e71b16138c0cf83bf11e55376984900b010251dca6bc2bf0e9552de2c8933d25f60ca43188d83070e52dc3fe84e709c60f4c70554b78b224bec2f6874b057e51b2984d30929534f74085530997922f0c5bb945b17962e3c5e683b1296d35be20e83fe85370a6c3a540f79e26360c28586ff0bda4bec31887250a764c240438d6f295218b43a394d70716020405d8ae501ee03ac1f654d7a332042c5e48bc316ee516c5e58bcd1ebe52de64c8cc68717083c0f8836707160912a54d3d50102053c31781a901754f5614a874e9adf23546b7530991aa46646b787cf26121f340098a3f149e294c5018a01149629349ea8417076e11a48164d6f9ade20620a2c145029e49dc034540f9ebe2a526f2cbdf179e37945e94c999932428a9ead1990f9e4c249a8903d259642444fb92549e27360c3e592fb0a7652a46c187cb0e4a18c4a67882f21be2bb46c185330a76535c1c3882d0f964bec80587250c6217b443e8f130e9618b414882bf05820da49ea8081017603ac58c53d5802240f49659091164a281ca598990a4ef402c0404c7b98f649da6c1c63b1b054f3e6618c6326172c1437c52e18c222dba8a0c61116e1360e3188d829e2338844354d83a282194ca5b83870a161bfc9ee87251b0653bc28c8f1129ba4c2ca0788391e2b034c1c992e09e234f74a1d4d839b1a194c285851929e2360c4188f1125e6539a6c1d3dd1e2a2f246c183bf02153c566c693dd279e4f52788d4f11062539c5748f151e220e440f585ed06cd4f561c993d51072296c674886325660efca6fc7bb29bd53c64188f74a9df4f74a779425184953bea6e930b1e8e20e2616cc2d18662e32985ca5d14b6355c67494ed2616219aa75c479176953a65e58479176d4c2ea74847929d54506a5b930b0e4a18c46c6853f0a161bfc9ee94ef0bda50eca6e94f129ce2c641e9812f15d2450409554f18dfe142ca1d85ed0a3214cc30580d929e20e4c7a392e11eb953c641c8a5d14c6296c6ab8c8f18c646eca3a8fab29d150ee6098c1b184e50ec6258a28a9df14644188f7529ce4cf41df85ed06c9539e9ee94e6a9db2f2c60c8bb70f763162a75d4eb178553a6a748bae855f0cf423c8e3718b23eac0c982af1a7a1084764803518e553ae7918bc4a9d32ec47a28f1ca9cf2c5408593cf17914c2e318930aa9cb2f0c2348bd4a61752dc39294e52332437c6c6850b0dfe17b4a2f8a7314da264c70f8d4519d250ec8dd930b279238d2a72cd8d0a321c94a5b91990a161bfc4188f751b064f3c58a92f31631538e5e5846917b953863dd8e869b0746645e48bdb08d2360aa6fcbc508d22f5aa6ecbc9176a11e46c154d383fe2e82a5bc63b0a7618c4417882d0e4a0e1ca5b88b929a653643e994db86462062a6cc68b0d1a5272a69c8b9105a1c9429f887d0a321f4c3e8880114be18f42f6862f270e534ca6a819909d2049c1f554d580220552a69d33d24263a6c27354b7a99e437c28586ff0bda52da86fcbcb18462e245db8bdd074a119486f54b7a99e3634a2f8a73132635149d0930b9e461b2c60b8b8303e64c2c1fa549588ca2f52a2fd127109a28a46e554598f621eec60a4ef387aa0d921c3cef3070e1c84a2c92fb104e5332a2ccef30e3616447798721070e142c37f86310bda18ec393945f104e5162a46cd8d14e629d44c98a350d8e302c7938c0ca8bf46d441f8364a8b351046c6941b07de118c8468a7f28b220c4a06948d184d5166a4693b8a857303c60b86af29294f3660f88a317b93bce2888ef2a7272ebc1cd8b98a7230a5c3a74ef38a3a18c4a5b863b0b223bcc39292fb0bda0e1c231850b0dfe14cc29f939127265334a2c5393a5f6122c31d863127ba118ca6994cd28363634a15908d291a29fc9e653918c7618c49ee92fb08c6517ca6a94cd2836360c9c8948d2725517e318863d093e20c4a2f4ef38a3a3bcaa4cc1ab29313bce7798728a04340845f254d5a36a522415f820f081605440a9808309654d4e5c1939717613bce28e863b0c6252dc9ee92fb0bda0e1c2c884630a161bfc2999353091a123c245843906523bcca6988329de70fbc9dc94d5052e3bcca2654d59b1a360c9e893d7282e29746ab93daa9a74bec21c948924260afc205862b1c4e182a9a9c53b0a7e14cca5b863b0bda18f4318838711aa4d4ca698833093e517e0ea945f1631534e41884b3034e06ac30554b78a3a52daa67d4cf180e308c4528bdca96f18c41c384910c7a12940ea84a125f618ec2f685910a1614fc41694b705960afca6a872904d2534aa6ac72529aa0d9420583ed270e049aa5bc82d291252daa6bc68b0faa3b8aa5bc4a50922128425186ff29aa528c14b8ef30e961f54a5b515794aa455c59e54d58e4a0f9ca69c12f1631534614b87cb0e95533ea678bdb113e3012a67c89711322f4aa66d40b052e1d2c3a7856b0fbd532ea638c22a8f7309460b8b87183a51ec5da54c997621d5c5d954c7982e2e1c60e8bdb173e1d5c3d49166a98b18a43a485bf0fbd530e52c8bbc957352cc55c8db4a9832f246da8b9ea97f3cdc1b154bd85820da2a5cc3a518cd523e00c856d291d529ea5394b9180622445e954b9911e224c5ec54a7981230844538bdea92f042c5e65493983a223c602547f911a22245ec54698c6e01a2a29d45328d22122a1ad3a92869) (q (ReplayFast.packedGroup 6 0x4f64a0e939d14ba355c9ed9594ab8f4bec14b95c6ab93144431892fb0b220e1c07b931d080e10140a982932969088698e82971d3a0884ae255c7a5f61d3c31690e4ab8b0ca498e82d09b2f51046cb94a6ab872e2c60d8bdf17722f34a018c911b3d4ebe5c28bb3045e4ebaae0d31d081156fe5148bd69b2f23046cb544991125122adec8a117b156e628895b8ab77396c5cd55b98c5616441c391ab01ed56de149840cab6b0b1c2025529a63a54a403455b38646139aad8d4ab184e302444f8bdea9bf0cac1e384e0a92b52545e1547fa9be218a9a7d34f184a30744488bdaa69f51fc9a755afab5e30945ed8893180956bead7888d11162f4aad7cc09114a2f7aa94c28f2a5156b65da846f17b556ae5ea8d91175d30de61b95a987420e945bc55a785d61012ad2c2bd0809568e1478404ab4316c42df8818ab3f2f5c6c88bb0ab3b0c7cacb559b9d3e2e0a87ec17b21f956663d88a949933292c50b8a07140650740ff8c98ab2f08e417f53d9a83a29746ab8d8d2ad64f64acad4d30d95564ea0b93b92ada5612ac8c51900d1563ea2c8862ab1b318c90d54db8fa622e4a6d558b982e308cab68c0ea84314eca105589976211bc5eb551d85265472ac3c51f00d1561660b8c0b17362e0c5d881ff18dd3aa66fa87ab1d51560e14981f0ab032d4c58b8c1317162e8c25c8bb8aaff30845c58bb92afb0cd488a4ca78eae329c75f54d3a9a62e227b5cf6b12254b9e9738bb2aaf728c439d5579884e3afaabbc29f081955d607b83870b2217b497d9573a36a3a8ca445417975e2f542379416aae310dc909556f97aa1d745eb556d9e46312c6e7556398462e245ee87bb2ac555ae6078b8117aa4f24ab154218026508479e82ed103155a660b8bd724062e0aab3d21518e555965bd8bcf17ce49ec5d45421a842004aab1c3b715294e2e3e5938aaac346e4042955f8e9238143ef40f78c7603daaa6d4e5282d03de07b87212a993c5e0458f16aab3020c042808122e9553607b87272a9a18c4aac93ff01ee17b4aaa92faaabb304460f8b8917ba2edcaadc7b123fd555641f955505960d9286ed0dd184d4ffea2093feaab31c6c07b55578f621beaaaac83f06cd554e7118384aaa32dcc7158b8caa9f2dcc5c88a91171943765e68c2117162f7c86e8bb8aa9b209c07b554b98961b1aaa4c82f176949f693e8d2aaa8f34ac6888e86aa8b1ec474355439b6a2e8c3d8952aaa832134a598bcd171e495c5dd4d9f845e367aa9fc1c307d554f642694b317822e3c6d88bbaa79b20bca8849a993524f326e5c84d1092372c3ab8bc71a562f62a9dc86d0e953f3e70f89a11f9d54e6492952510c553b6a3a8e2129d953865e094e117a5537ea6f8866a9871d5c3f74cffa67a33fa795cf2b29862f12a90cbcd1842548461354eb979253aca3d53e59842309460d8b8b27ca2ee2a9bcbc7005a2e72a9ac0b900794ade95b8b9caa670fac2745045a08a2f32a98c46f177554be9d38c24aa5b53ec43154c39bea2f1a353c6a709cd37966f28e871796530c5e0552b805a31645c6552986360b428b5c56b22d5549e5d183ad17bd54963d88bd8aa470f041b142af97820abc5d6552197be4b8c5dc42b58fe20ad43f6551f87fe0ff416f8286aa3b1c7c9f5551ba9e601a2a8cc7cb10f903de28e80f6aa2f3eec5514ed982e23b62a8acbbd17522f3c2328cccaa27225c930551197922e1c60e8bdb21ba2ed2a87c4e309ce0f7474d550d94be360c345887caa17265c4d25503a696080aa80c33d176903de31d80f6a9ef038c2804c97992e20e2a62d14117dd02d605a803c9e330fb45724ee9975e2ec45da9057176503de31880f69c0b1d2417b874e9b170e6c1d98b5a91e72f0c62c8bae81ef362c07b88f31c0a3ba404394c49dd303dc6c588f31c0a53dc78c8ee90d2553de07b8d8b11e63814a7b54fb8f622ecc78d8bc6a9ef1a148ba92fb0c520a443a754bb841209ba8bac01124c2004c8ba9350a613004c6924e059b1638144795277975e2e641cd835a91e703dc6c588f3297650f446885190a6614fc9ca83870a161bfc31e85ed25f649dca7b9395287a4f1c4688f7516324e8458a94fb14ba29fc41c940d07260e6c1d6812b1dbe4c24934819b064a18bc271856b0596026c137823d294b2eb43068ba8a4ef529430588310ad6540493b809b05221d2c17d9505010603bca819509980e541e3098b6eaa0b08240f85503aa063bfa93bc08701f21f7c93b55038136074c18c94fb14ba20e4a0c839309d1540610a836906ce51b420782c107ae50643a58a5d14b61e9c68c8ce9109a2f2c71a8c26a9ff049c09583dd03a953f604387dea97703dc6c588f30a7614cc9ca850b0dfe20b42f692fb296220bca7994bb29ee4f1c9ca94b116324e8458a94fb14ba20e41c98c3303863b7aa7dcd571a3253d4a7cc76725fd53de10a836707ae2c62a7acbc71b6a2e72a79c7d729df0a443a554b1981e308ca588c1ca9cf4e04608548d989648da6c5c0f72836142c37f8d8b26aa18f4318943b0a663634a2c94a1211a29fc4318653294a20c42a694ed291a2122a6ec21506c552de5d7807d17654c26a728bdd1e2701f45ec4d8b8a161bfc318882d2945360e2dc8a5e91e71ca407bc63b01ed115e22b82c125ad067e5dd846f174903de6c183870a161bfc78980f70b224bec31885330e4a) (ReplayFast.packedGroup 6 0x9ec42c8565081e100404180690262032c05d836501b20e4c7d54fbd94b633a45318c8f1b36297468c8c5910ca218c5ba8bb308f63ef47f5884917662c9c5538aeb0ea61db4afe86e10436084c1508a510aca0284034815d120e3dc447294ed8d6e1bd2669cbcb178e2ddc5d2947b0f6234bc41c882114c6296c6478ce918c6334aa3ed45929da54acaf0947d107157ee2ce85a7148e387c6f355e1a8b229745318a5b1a3228c46cd8ce92b1e578462c8bb115d62a9c5938bb329921ad475f859d2bf554ae5e38b77178a4f8c5d2546b84d21c5c9aa871f2736580c37f871f2a6e1ec45bb8b8f076220e452d8ce92a5620c4a358a590c622f02a95d53718f63d749eb8a6314b6323c6748c6319a600b482d952a99a72bbc5958b77174a1ec4697822f23de064c43186b707021bec30285a719a5581e0b9862eac0b0c443f856038c6252a2477c9a515020fec432827b11dd580620e833707f5266e35c899aabff0ec41dd8b589f6f08b47db55fb883e10841f98ff91f4556b62ba8068a8fb30fc7a3547b96ee0e945d246d18da203da1c4d31d1ae909a61348389285b18f453d4b49969232829a2c86710c61ec49734389ab5a09a4369942d268a16543d091b5236e0b0c1c48404a68b50b4ad6935504d21b4c36886ff0e3e51f49a294cd28f551f6afd8437058631748f28463091e1234122958328fa314c00a5345abf64d540339345087e0b0c1c9840508c64f9441c8ceb2bc35164432542dab5a09a437f95e10e3e50b42458c5d25f550b69aa93e5285a57ec62ec43918b95786ad682690e3e1bfcaf095fb8b2a1e82af0d5e1285a57de16182cf080957869aa8c25184e549cafd8838ab5b09a4ab0c79125f55336ad68c24a123129425084a300224242923c7d306460bfa848c463094612442528b29212240f4592926124aa0e9419a9246a98f1f4440c52479132319a78fc22f13420cd4648910484d318ec1344a53843631e250bc62d0815203610e82cb248d09a607b8717298e3c7c52982692bfa28fc50b880c94a7285c529516ba36a101a78fd1b9053e57dc2b2856b0e96084403487df0296502cabb4a53abfa2034525426981ee57c4a63871704d2285e8b586292abd09a6134871726aa1bfc41c94c701ee57f440686e1142e084497d4a17942e0ec438f8a0284d3531c38b935501ee296c67486e12bfa20341348a4f2ac2307c14f82110aca1ec4034886508c63c7a134c0f70e2e531c3708a5b19d2297468c95fd101a558413485650ad60a7c108874b00d21f7ca058f1e901b054ca65862f299a502c2b2856b00d25784008426981ee57f49aa8a17010a020cab0801d0fbe15943d8874b10ca0a5c54c846300d251a4134817f02f239444068a52abfb15b428487490b7a557aafbd1b9053e07c42b5874b05f61f7aa63c71726aa531c6138c252bee2e8c07b86e104324f9441886311ee957ee60d8c212bf22972afbcc1b184257dcafccd1918fd57de37f8a5d107257d61d8871f171557ce6938864a98f531c07b95f18dc257be10d92faabdb30043068be6abd714ac28454c7a98e03dc37095e9842e4beaaf3c62f0b0e46aaaf2cc191c9a307aa65c1532bad50b6a2c9355285a5794a6554c7abce1bfc38b92fb153251649aa82cb2bd2308ca6395e5080957a6a16840498a7314c04255e781ee1b82af2c463091651eaa16c4632b8e2194245942cabc3069caf055e380224242af0c17d0175441e3e79106a8d318cca3455df8ad61f343a4536189164d82ad9c48d2b655776216884cab9f005c0a980cd2b9e18e4aedc21b2911576610d86e0abaf439497d55d5921e25dc18a55d385964bea48ac1f5067208a448a55d18ace0052ae3d41d14b6351467495c6ab9f18bc2c391b52b9b101c20582f50545572e472896cab93356c03455c7a8ba21949599173267630629cbcb8918462f745db8ba1076e4e5aadcc2cb08c1565650b8a511496280cac9c3a5272d55d600a81510c5d55368a68df2a9475534609549f90fe216a03fcb87181e01fc5cf543b97b6109c5cf4f319e6241129eccb7b17ce2ea49dac22f27d142363ff86aa9b2f20e464cc4271a3914ee35484e6870f306c5cd925717ad03de64c8827070e144407b4387993256e42c8949f0a6620a431893d91b2e18ec97d85ed070e142c37f83ef2ae6571c3ec8d8d21ca50ec846853b0a221c9c0a9862d02a229fcaac85c12b1e0a4c8ba93b5080a08fc16382fea93f1c6c64c53d98e423266318863b0b220e1c28586ff19321474416949f0a2203dc9ec94a2a93f144464c8387105e1644416863125f617b431e80f7235614fc29d815302a24e1ca4f81d528ad527ea6d949f293642429ecd2fb27b24e42a82c6b50df13266318863b25f656e41c3850b0dfe326428e85330e5214ec28880f72b8e1f646c690e52942054c31681510c1655642e0809b052608e4a824c998a223262a10c75d17a9326664c95b90b225084418863b0c624f7497d83870a161bfc07b95750e4a0fbc8d581530c5a4f6c9c8829328761014207931d2b25508664c86310c764becadc8591070e1b5438c851701ee20c49ec862f02a605449ed829303e2571412288d5011650829edc041007a182a9ecc62d2355326628895c90c76147431893dd25f60e1c28586ff01ee55d439295c71b1a50ec872815319320a4c202840f2b16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec45624345819636341c38345181648ac5c186ff2ad220e41c983bb16d230fca3e892ca45729746ab9205187e2da431886131801481637f850b1c5e03da8c9c2bf245540ee8f48a7c9feb296c6318a63191e08bc37c838318cf148406c860a87ef168c8924345870e032c37f87bb18ce0d141fb8e5b0c762e221fbc63b17120fdc41c8393068e289453f8ddb1bce45cc1b785f920762dd21fbcebd14b90d163dd8d8d068a0edc1d283bb07ee36645d38b5f1fea218c0308a81049a264c2ad86ca9feb20c45e7865f0c622f4a1fbc3a5072636347fa83f7164e2d3c1a38a251bce20c42fc8b329feb0eec3dd886300c22a04126899323c61b2c5b7855b8a1630fa1fbc3a5076e1eec6c686170ab6289453f8de722e63fd450c8c89194a0fda2adc3a51a3228a45db88310c624eda1fbc5a70bf20fdc16f8c9f1ff213dc293855b13be275a1fbc5a70072065403c8913136e2764241952b0a4e251c27b83f70e813fd66ed8de7049a17e48f18bed086b20c4a3a43479aae346490243458f760d2430b883927022a5452e8a6314b6299c1178d571a52323c67488f51afa379c7fa88451b320d14027804d0126014404a8b27165e40e42638e8703e6103c21a8b2b06c626bc8d083c31676184c8c94345a2e606542d38a31045208bc11680370f7634b4489834512d62764743952b068e272a7fac83914b633a48b98a63191e379c52e8d571afa34643dd9381045208bc1168a9506923fd425b94f7068b06542d38a31045e08b401b8079122626dc4ec84832a560d144e54ff58c2e3fd475e8b4e9feb06542d38a311a3200dc696891312d62764a9589cb29ca0d1e1a38059050a3fd2a95c5a70bfe548627c8526a9ef2c9c5a783bf24090d161a283f71d0213dc64f54e587de0fc46e794e2868f277c4b5834698cf1eec1c380cb1b1a1bfc30b8b3f1702319c6cc8bd52ad60edc41c8a5d14c6296c5188c8f19d2379c9bd91730b4e118c69694e513be470413d87411ff213dc2ad4c6781962e043dd83871b1a1bfc6088c67076e0eec5ea8b6729d7484c61f947da67a164c07b4c67998e2a545318c8f18ce20c4318939ca8d7073c68153e5833205b40e85353866a272a1c3c63b070d0d1e1a3800b0ab61ce43a0876121ad40d686b8740870f032c37f8387096e40d45898b4f182230645c4945117420ec441c8a952702298c52d822d045e323c67493e51bcd40d61c384b701961bfc81a935310622f9c318860d180150de4ea850e9f5b331c52d8ce914c6323c54a86f5195a34b42778faca06b40d41b68d8d0f7650dc3ae8ebd144a29fc4188de710c617e45bd90fb172550de3dd8b3f16062e045cc83b1198e2a545318a5b191e33a46f3937b27cb45cc2d381950052354a9a9cb8317360ec46638a63191e29746ab8c0b1b1a43ec3b98ac3160e2d0cac28bb126a610bc71584811fc31f147f053a78bba4e0a99fc48b08094cd60ff91e2a06b4f5c5318c8f14ba36343dd8ebd18cf2e047158bae870f032c6c686ff0c2e571ca0e8a5d14c6355c5188c8f070e2d3c6088c1929c62f745c4956328a22e846ed8de729a60fbc2388ad521f6169c69686cb0ebe25ac4ef84ef21ae156c64f43878dfe507452e8d19070e1bfc0658c67283a29743dd940f106218c49ce8ebd9a3228a2708c4271ba1319ea0e8a63191e297468c95c7282e5624514947491df4cd4a1b95228f0b0edc1dc8b568da71eec5e240cb8c76032a33ace211c5509a65e38c591765052651a8a8281db197c86c40cb8e3e03b406582690e2e30949aa81490cea20c45f786d307864502369c6d10da657c233ad603179905265c58c2718421bfc60d95f90f5228949f48a4514ba530c1278af881db1c7c13480cb179a2ee419e86ff0e2e3094a908c2718422c5c5698b5326aa2e2c9f283a51072319c52e847708ea346407681490f66243c92c86311811052611783a5179a0cf437f883914b6318c1c08a63191e297468c8c6708ea11dc6108ad316a634bc75086fb0d6e14840a494f717dd052606c8c21179a2c5c5698b530292302492c88df01b62dc41e98784829319d430540ed98422f346138bb917160e9441c8a5d1a32296c674954281971c7c81a826911de2f246118717183a4d545c3802d173e4cfc54388f501960e4c1df8bdb082e3842065d33f150e23d481a88ef0e2e4d541348bc9005a2e7c5c38ebd183a1b4436995fd0dc2086c10982a11496159403480cb02920d9405d840f089603b45ed8b6d061e11a41da84c0a67f40d475e88ef0e2e4d541348bc9005a2e7c4188c1d0f621b44743886317b654bc1df86d30dc2086ca344ebd8e2e23bc611903526aa307460b88311d7a563c31893a6a06b1c7c81a501d87a2407281ac8ef176a1c5c60e87b10dfe09a45e4935518b22a044cb8479184653ac5c3802d2a2208bc5cf8f5907260e8c5b687858da21e1280ec219203a1b82477d46b11de1b44418863119a53ef6076803c99a730fc58c48efa8d609a438b93550da21bfc38f947d19a623bc41c83931e8e3ef45ba83b70f0a2e9a7dec6d10dfe20e41c995a90f0b3ef4369c6d30f0a46c27dec6e11f7a086c109856b05413ef6370955f0436159499f48efa8fa296c67488ef183e2af45db48ef94b633a47de94fb10c240d43d3942d067a296c6318a5d13463514afe86e10e961d24477821b0426) (ReplayFast.packedGroup 6 0x20c42018f17200e1a4c81bc1ab02a2575a803c8d50ad61f342e995a10e9a0af49e044038806532c52587cd0f9e3fd6af18d7d82a2579a525cf5126b2292a201c49f093a578c2b587cd08061d32574c639184603dc3298631021654bc5e48ae91062401c98e8d7d1d3a3fd2803cb9f28761f6a7fac3872996292a7f2c1890d3d3b8e0e386aa8fb72f6c5da8e4913164cea1a2c0ed1846032c07b8c0f170e30fc3188b6d180a0d145e48ee3206e2f6c3ed8b189fab1f1429286f48fb718e499e83870bde4bec06683290fb6292a771c6310ca654bc1c385ef25f603349ed8295041e402c0f887cf106209121a2c639236a57c4231834510ce2a1c47a8fd51dc62f6a7eac631180a30fc5b6900706022c641c385ef25f6033414b942f14950d1631c95f10c6258441a287a70f9a1f3c5ed91ff2bc6127c5da4ee3abbe35f21a2c6532a5e0e1c5748d7d2be2316c2b283449afb123424795e295d31f342e9852d1dc5285e24f849d2bc527de62785cd036a1a7a1a2d1b902a6292a110d0c918962cd2076c345055e18ec06586ff01da2e044fb8b99076220e452d8ce9068a18c40858bc3182218e45748a170f4e32b4231822125f52ba606586ff01da2e044fb8b99076220e452e8d191822495c5ea49f781da032c31880f7187e3bfa3edc295285d0e1e2b695ea81db18ec1a282af0dfe032c3f183450c7203b407b86310fb60e1c5bf89f702162ddc98e8aad150235149eb848b2bc12ab643384631fc927de61f861316ad0e1e37f80cb0fc60d1431c80ed01ee18c4556838710724f5c1d890a8870f042c3f186390fb612dc5318a5b1a5233a41c3886708c63f547f2945b171e4ff41d88a63191e550c356922b14ba355c6be8d291a3251f48648ae91d96041448589f7120d3f9e01082609fcb18e47d64fd597823eb698e95e0955b1bfc07b87db187e2ab47fa8838955b1ab437f8a5d14c6355c6478d7d2456542452d8ce910ce118cae3837b14ba355ca3e90c9155a5864574d60b2c292ab623195c716762f0478d8fa3175a05741df93e100d22ba415f820f18da29323edc7db17122dfc5bc861316ae30fca0e8b7313db351499d47db8d5a1f6c085941d1ebe503c52e8a6314b6299c3e287c71aae34646948c8f19d223d46be8387245627b45e98b9117ba07fc76591331f72242c483861313ef25fc47e80211fcd27b643384631a2e355c356872b08e6313c48f89ed13ee301c5e58ba129a643ec851960f0b020cecaf08777081e01541849181155a030a4fbcd191aae51f486495628fb730fc3ed920320762f4a3edc6ad14ba298c52d8d571a32323c6748d7d24560dec43384630fb657c4a3e90c913ee2cbcb048bba93ef27dcb0a8bc0953f30fca8340ed8c720d1407682af8f024bea076c0f7068a18c437f80ed16fe197c5bd82af1072584c7ea42af97122dfc15786630cc22c7c5718a9f14ba298c52d8d1928fa323c6749215189e01e448989b713b23eb45bb8f8d120a369c15380689f5b33a425b86ad07de285c3d3920710ca1bd4241952b06ea2522157cb1f15c62a7c5bc82af0c26507461f8b56855f29745318a5b1a3251f46478ce9166a4854ab440ed81ee18c437f80ed1502351441c83b12c263f92076c0f7068a18c437f82af240620e41c983a5076203b47d692912c2730fc7faccd31fc320c47a34fada63a285c3d387fd1002219423184e2855f03dc35680cb068a18c437f8a5d14c6355c68c8c8f1afa48acaa18fad096e584c15788610dea38acab590c928fa3f8459d8b270cbe43427f0c5a7032a01e44db960909050abe3568a63191e48ac52e8d571afa34a468c8865055e042c9fe8387171e2f048648ecb0cc63f82157ca63191e550c356922b14ba355c6be8a5b18c630fc97d82a71fea0abc59d96198c262c6a7facc3f0ca64edc5b783bb1fea55aa157cd3d13463464a3e884d2c322d941dd82aeac33198c62789051f1a58563098b5c855f2f042108905189e19c40c78be310620abab09d31d142e1e9cb098864942f4c7450b4fad8dfe298c64795430d5a48ac52e8d571afa346407b86311f5a2f745e98b2f219251f43308663189e24147658b91187e40ee3098b5e9f5b03dc31886ff1f5a40ec430846908de37944188ba4a0770edc53388f51a8a40ecb0b961502164ff499d8b8eac2b30fcb0a561781260254262561594c6323caa186ad245629746ab8d7d2a123464a3e8d2b2ad22f027d6c3b714ce23d45318d29068a032c37f8fad012602541c384c5236a584e23195e09f5b0edc37f8a63191e550c356922b14ba355c6be8d19068a18c4b09846310c211bcaf091b52ad64324a3e8fad2ad2428c0ff8b96ac270d1443287a7256a4beab08d1b5142f4bec14b8a170e9940f6008903cac1f1ab487d83b7240629746ab8d1706b23f0c85184250b023e5a2cdc59b0de958360fb8260ac17297452d8d571a3251f467490c91f1a0dec7d18866ac133e347d155f993ca173275ad31d1d69572676b95c8ab8f4cf4ae38c5aa5171f3c191848d2516139aaf8d1b52bc3101cae3c405029653daab5cfa9276d03b65e980ed174d55a63308663189e558e8be8904aa8708b43e392068fb7118ca7191b5080a3a742038297043e1f6c1b4503b94ce23d452e8d57207553de14b8068a9cb297468c917ca8fb3464899522b807200dc37c43879646)) (q (ReplayFast.packedGroup 6 0x4b24255926f0ada051431892fb201602049298d469a8705046a183129e2f1bfcb178725283a296c6318a5d1a323d7ca68807f116e22b4417882d21be54543068f16a9a3534497d5631ac6231e29c5c07f0f961244a6887492716159421d95e0ac63018c3e592d7058237aaa68d4d100fd56560089594ac5f0abc07b807f0c6258b64168cd2a48f1264923562b89361a3443e56299a562ef2077c0ef007958965e98d2b17814f166478d9b0f6a481c16b87ee947f0a5c9e28c6d147d58160c281c0aad74494ab4c9e112fd27164e29172aa1f499406b85b30e91431e8638b96a9e32e3c1d98b5ca78b0a5c8f242f385e607bc1234fa79efa3e9a7eec2cb058e09ba4fbc06325f501fe31d807e81eb184c5b440cb81ae151203fc0f50dfe032c03f93550c6227dc7ee93c529e251e29e2c0f5019601fc9aa8c13184239ce7398c26a45f2b6497d4fdd981250f49b9942293ef03d403f8c210196304c613876726aa50f45ef89f717464bdc9178a5c93ef03d43188c0900fe032ca1e9423019601fc39483d725b90e1e2318eb281eb01fc065943d0c620e1c614863101960e1c5ff80f500fe4d54a1e87290dfe27dc5cc8fdd2ad620e27eecc11181a1ec45818b3f157e12dc12486ff14ba298c52d8d191b3633a427d8ecb10c6490c33193c523de3f729e2c0791ec225fcb0249f78c62032c1c380f500fe50f49b98efe870f18c403f80cb287a0e1c4fb807d278a4efa96ec0d3187e4b7497d49f7980618345f44387819601fca1e935501ea18c4b1283870dfe01f45d089f710720e6c7d449f7819601fca1e935501ea18c4b1283870dfe55a4418807d16262d3c6038ba1176e1ab43d886610cc60e6c19a9381107208d452e8a631226323c4ec8a5712df54ac4e5438798062e7460f86ff13ee0e1c4b78838870f1ab460f8b0b158e2d1c52e8a5b1aae3464a3e8ce9240a3ee476588632b1e219c1bd8fa30f4e0e1c231950f178d27de5858ac7168e1984331883117660e6c41c8a5d14c6296c68c947d191e33a47dc89f6ac4f53740345625a6e6588c03e9508ac47300c3098b6aac2301f46015373987e4dcc909556b90624e4aab4c7b114b633a48de535d84724d72aa2c09d04dd25be1cd896eaa1f3d44a659558a3e30e6c6e349ed853e07c207ac07f26aa032ca1e87290dfe18c44f68c0d17aa1ec48f88a9507260ee41d083ad16ce2ebc5cc80d3009203d49d051f18f622ffc6088b03167e2afc9ce91f110724bdca428eff07262e64aa28baea3e329745318a5b1a32366c67491f1195a11c4ab48a9f8eda49024f6c9ed183e2f743d88a9f17424bdc52d8ce9237a2194237956a953f27b46038bdd0dfe2a7c41c94850c2618341c98bb72c222dba54fc9ed180e1ab452e8d57240a2a7a4f6c6ff00fa2f6460189ed00fa1bfca8788390c265214306839316d62eccb08d3bf2a8b034c02480f4aa1f01f43568a5d1aae184c9028c3f16d527b65ce83ad13da20e29eacc1f17ba55145e553d182ea05dc1b253bf97d201f45f64965aa1e101a03fc63b0e4a01fa3edc0a9018501fe03f87db179a259431893d09f9f184c61f8b708fb7032c03f8b8b0fb6304c3568c250dfe259431893dd27aa2e8c9df83b121f618e441c8753263a298c07b8c8f1f9e3dd434286892c454f56604957128452596065807f184e304c3568c2517be4664b12941114e629746ab92050c6230243098b71187e36bc5d147db92ca3664392807f0c621f6c5e6896527a301fca5492fb181230943098b71187e034c1e992dda5ba03da3edd6112c4e01fc4b280cb18261ab497d87db0e4a4f423edc4390f020a5c3ed93d4ac4f01fc4b28c252ae22dc43188e12a7ab4f5420549658c7601fc8cc8c272c4a29cc73e8964a7ab18b40a993d5147d2596b128a7300fe032c613919917be589c6958965179958968cc80cb00fe304cb128c24ac4f309c8cc8c13184a3cb44248a732c4b3514392941092cb0abc3ed96252076588c51f856b12c958960a892fb052e102ab11d03b26a228fc14e91e4ac431c945c34cf38d9633cc7244ffd83563ff2b0fc2f5080d587619b8948ac37329439c5613858231d2400c80106460ca4af180690abe170203fc63b00fe584631893dcac1f329450c4b3d802a2cf2b05ced70f9e3d5ab04d31d091a139ab01c411075a1302af3cbbd066e2e4aae3cbc1066e2e5aab3c6cb0b021ddaab1c8311e41541e5c7892517213f3e31e8fcea85f0f5c5b6540f83f2547a9e0cf4b2c114d6619583d1119e4cf4271407f8e4a01fa625cad518963ee2948d20705c62192076c78101d942a621f94dc9e971dcc7a5503babbe004c3e7829aa00f233c6684fcf8ada14246fc8f389e2f2f046da8b9695d30f740e784ea955b15b456c49f79d96559a3edc56d2bbe441caba43458f4e32b2076c43f064e0a5c10a82d080ff01fc076879518f103b60768b870196303c6118345055e01fa349c1870d3d100e4f389f680ff18ec0768b870196303c611807f068b0d1460b86ff0c6254bc5148fcf14e50d1660b87bb1cb501fe076834500fe580c5e4407f8806032c0768345170e303c5cf81ff15d218e461186ad16962b2c98e8aad150229fc4c98d1900fe4324765913300b6275428784f312960cd4af0848b1769100e06580ed068a2e1c6078b9f03fe2ba46118bdb287634543ed8bc90c62) (ReplayFast.packedGroup 6 0x1e9c0f786d100fe1bfc31c80d7105a535c2b885071a8e307c5c48c190d6a398e69792c89a8f398c5398d451cde20e46a383930bde151408d8390a9eb49ac0f780890b72535e36894a58c5e4fcc2f747fd80fe20b49e3807f03de1b4493587d50fae20b438f86790dfe20bc43688771cde297468c8a1f0dc24d1caf7953d0ffa21329f3d2fb2617085c7ff526b83de19e403f882f24d64c2c38f93e6a61707bc7a7c6d11e9d4ac638f81eea4d707bc03f8679105e1b4437f882d0e3e39bc52e8d190da23d3c7314f278d6a3c9a731ce6325f53d3e31e92fb14f6535c7ff4e6f99a64f5a731c8490ea61b8410d9452985b15ac56c41ef8c6207ba2c9ce6f240d07be7a7807f105a20bc33c962f00fe54fc43b8679105e20b4b0381ef0dfe1f5ca4d8e6310724ac46168d47072603dc2c981c309ca0b3c3d24e6380fe19e4417882d2c0e54fc3eb949b030221dc3d381ef0e5229745318d571a32529425b82490dfe2134207926b29ea315c731526b87a24c2c2714e639b362f0c5778bc716562f0493593c513e21fbc3f682b70622171c73154a58cf25292a9fc07f0cf220bc416960703de21f4a9f94a5185b1bfc41c941907264b74616553f8932126ca4d54a594ba346437f94a52a7d581e31c962f0faa581ab17c6ff0f36506c42480f714e6351495856078ad62c02acacb29290a4952ab4cc7505821172a9fcc0d17862f549718baea95b06740d3812ca24f449ca52c849109a49ac3b3841717b15286ab48310a8ef0f44105836a9eff0f44a564c838aca320a0f7c6310cf207bc3cd80f71b1a01fc37f94771796306460f87a916262b3ca0d882d17da20bc5db92b1067a29745318d571462272c64793ed0e7213cc2f28ea11efe40aaa3bc67903de1e6c07b941b00fe1bfc416882f1b6e4ac2985c26706c54ac641c8cd3162a4a861cd94a483df18c403f882d03de4f1a929c0eb24a5274e24c849b24c107be03f86790e5207bc4e9522f864a13824e9c82d10da4bec56c856d0a62274c28580f70ea648bc539899325fe30a2917ca1f01ed274e31c80d72542351a26ec0491c0107be33c922f0f3603dc394807f0dfe20b43188d8d105e236c25b941b0f36092497d94a1054e07bc5198a4714e6212460f8c11179630643d4873b0fde46fc140831113a640aa0f7c3250112264c6a288391852351c1c985ef197a012495880c903e609bc26e8c5303de0b42958d2b11a8d48be33c807f0faa15ac9178595160148be2b5807f0faa1d2233cc7170cf147763e9849910f93b3625294cb010133360cc816d29a91ff620787fd09ce54fc2714c9d87260d92582c5870c5d292e6668b7b074a2ea23fecb25083a4b2a33cc07f0cf258bc766807f0ffa313433c8807894656523fececd184619e4607807f0ffa22e42488c9c8ffb3b3403f8679105e308c607922f105a2d14a658c9d100e22dc3fe80f714963b345da8b05066a334c5cf4b059d9a305c6118679181e1ab437f8b05145214943de91dd14e52c163ae8bdb176a1ab45a58acb0dfe2c14a3b8a2924e611b45cf8a730bc617946468c33132e387c985522f9d9a01fc33c882f09461294af187d1105a48baa57c56b2c0e577a917cbeb00fe128c25295e3176a308c6078c95182e48bc19a8b9f28ef1ab43188a2914e6264c9028cd2a45f305c03f84a3094a578c2cb84631846303c37f8b04992b15ac9174b058eba2ed43568b4b161e2b2c31c8a2924e629cc53c85e31326262c4cb88f5192a2c148f1839303e646da582cbdb176a2d2c5658b9f287630cc08e90e109860d6c0518185191919e631d867890031df4b1846799d9a01fcb1b88b91846303c4008c9d0cf23b345e4807f2c6e303c61188b9105a2fac4008c9d189a20bc5da833d0d5a1bfca3b8c170eba58e44ca8a250e4a2e1c11791d90df22e7c582840f295d2c161178c171846303c356958b1b9e142c5398c3f12962db41d18b04ac733b3475e8c0ea8ef01fc3e98aec993b1ab4b1c48018e4a3b346118c0f2c6e01fc24d84992bc618f4aef8c170eba125c5da8bc90d5a1bfc5c3822f23b22e7c2af85210df23af4512455fabc6174c03f88b92bbe1f4462685c1100257442af88190f46327416693eb28ee02128ecc33d083a4762aefced72bbd58e643e963b0f96289475e8c16ac6f3b345e48c2317b6105c607807f2c6e373c53989972c7158f66cf8bb4ac771bfc43e87a7105e1bdc5da822f2c4158e64179639176958de7668bdb18462f2403f8c170f9620bc5da8465067a58dc4ca96399b3e5882b1bc4171a32268c8f583fb0ea60942766c07f105a3b3431893a09613296c6318a63191e29741d2822f067a2c22766c6310e4a01fc41686ff1d9a297441c8d4707264b7441793d69d9b01fc31d882d278e346451486311d9958d61d88af0abdb03942804ecd80fe20b476695ecac67004c00a8a06ac5f31e43ca84451bd557263b08a7cab2b18acaeb54d197ae109cac243798df20de44a444ab8112022c3e884ab10f937b6a6a80151bd93d3e603807f105a3d3a9c5cb8117aa367c5d752c9905e2eda937c3dd09d13b361578ecca077128c7a880829e2f52cc4254ecd9e2e4e2c78b962f00fe22e476687cb2c5640ec31e95c90e4a174c576962b105e21f42318499291e565278bd4d100fe3c5c3e58aec9e2f01fc78b8ecd0f9620b443e882f2816))) (q (q (ReplayFast.packedGroup 6 0x3084a2c8268ac97183c5ac516586b658744c350c59a5645948625649919a210ab23c2192a45375e2f28dd6a367084c8d956458de20e12b21c3db108559061f18842ac7f58c41cf8b58ac77381442c874e9f6723347d94dd5867a0e7c6ea50dda86a4372b1cc81d10361e043f056379192210ab19c6ad132a26644cb89cb191e2a042f185e51faa35ac7168c8cac630e541cc8b5eac5f0cf44868d9eac23301c5ff96111811581e4a5933a9f4b3e9499d55ef859601a2ae5c5cd2b7b01dc189558b8e0a478a93dcbff18122dfc5e98c0124f62eb2058c63b016155665c28bc7181a2e745ec8d0f256153f65cc875517354fc600c93f10c5d3ec67d890d4a75b4eb455a54f587aa4ca2a75c99319794ffe11792cea5ab118c7704e45872e0ebc5ad40b181621c6c96a8e4501621c9c318882727fd343e6878ae096230e5c58854b185f2091aa52cc1f0f62309aa51cc0d0f62304aa25c08929f9501e2ca87a4a79b1d9c8ec4e4581621c6c05887270162209c72240cb808202140654e4581624b549e686ff1c8a1e6c07b89f70c6230fca20863925f6501c1ea933d10760d8c16284e309d606740e948f391e6304aa03d40729465164aae807d04d146c6a2c87a91835391696a80b11c8a03dc28c87a5059a20fc8d84e45a5aa39140588631187e17bc025863925f6033441f944b06c646c4160950f2bfa1d3c2a2856b0a61512e166820f2bfa5562a0ac013289509a660a8b85176650541344101820202eaa15c2c5058e0da29f3c89d23d54f3641580b09ce339c44245367802258ca985c82717994b5639080b0a50b35c41b04f779c460e0a722c829016133fe4439284914f16d40f748019eee2fba31ad2b3174514ce9e48c12816301fc058853319fe18d440092d5183a30144538e4517b54b564008c291c8a255267fc0b119fe04ca935c2c50596139a4e9c4990936274c0098011002a225400e4cff8a6602c403f87cb295e18c4526c87f10fa533c8ee962b13a6004c0088015149a225caf145338c7614ca614c8a3114a300a4aad5bd17a514ce058807f0a662554416882f19fe1c5c31894cf194e3d3c8d28c29163218346038b7f18021d748ec94eb162946965f6889717c53d3e5db8897175933fe3928954994f2f2c44b8bc095632f1c44a8bca8abf305444a8c188a6701fc37f8bc9182e308c35a8955105a2fac3928b870e2e303c3ae882f176a0cf411791d9173e14cc3d387f51c5603dc5168c3f133a2ac2299c07f016221fc31894cf23ba18f4b1595e30abe14cc2da94a498930e5c5cf4955816204ce3189394816302c438f813283df4b54317413383de2e1c33c813312aa02c4368807f0dfe20b460b8bc9183a2fac4178bb5045e500c19e8a25145a34644ce935f187e2ac65b68a9181be0e8c1c04a53842e0b424aac0b10e3e07bc5c38679016201fc6248bdb02662f2460b8c1d0dfe20bc5da963d1922500a099c0b10da207bc5e48679183a01fc099878318921b845ed8a53173e10444aa8b87152255224aad30b18f104ce09981ef01621b4403f895515622f2461187d50fae578c24d8b8725f63ffc0f982cb058a086c5cf90b707260ebc27081c316d92ac605886d127cd25567a780b0826702c436893e703de308c33c93cd00fd02c60f786790dfe1ca40588ca7016201fc72281ef181e19e46118bc912aa01fc3ea87d72bc602c43d3872902662e7c33c8c1d0ece2124539899313e207cc31c8cfe82671bfc33c8c1d0ece2124539899313e201fc0c0833703f220b43b3884914e6387c53a86ad16962b2c5f59273278a1bd42f285008163185c37f81ef0cf230745e4872904922f6c099863b03de01fc3958bdb181e1ab433c8bc9183a1bfc611876723d6105c5398a6d2ad6264c66e89f101621b1a4aac1ef0cf21ca437f8ab112aa329e31d8c23096e303c60b8bc90492185c75e8a45183a305c3d48c0f0eaa1fbc3f68c23285631fc2be8a7314ea264c51a89f11e4e32c4158926a92ab07bc30b86ff0cf230745e4872904922ac45ed81338c76303c60b87550f521ab45a58b0f1596308c8f58417234a29cc53a958b194e55ac18689931b3628d414189f10fda3c9c2be84f10b3244944f1895500b623b4007820308ce04cc19d9366934b26941fe4ab18c762ac29b2c4990936578a641c33d082e47ac2329364956307bc6078679183a308c3b38bc90e521bfc42494b114e629b44c98cdd13e207cca7a95cb07a2320c55855cb9846303c60e899313e22f2439586ad00fe1bfc5ed84172ad602c64178b0f15962ed419e846507fa0fec4a581db1ab213cc05895caa9eb18c4a7a556b860e1ed48d254f59846303c33c8c1d0ece2124539899313e22e7c0fc8201066e29d46cd872b0d5a1ca41248b0f159601fc37f8617180a20bc9e2894b09e653d425b882d17d61794472800f12f62754188953f8a1e17243f954f5976a2e7c20e8a7911ea29b466e8bdb1866119426194612c0206ec0588ccaa9af1e6410886e0a7e316e42b852b197b22ecc6cf8b84a4d71664140956b0621498e5f28be9237e39be3d48be88acf022400c856702aa18ba665c4c109860b540c18cca9c8b22c47224d47a4aa1194594490384724fc20f7c63b03dd1ff610a952283df18c40f747dd8112021c3ee40b981722c1448141efa4d619e43fe94f50fba0bec04392632562) (ReplayFast.packedGroup 6 0x84436d5735a67a484ab99c0d306d55cc66269513aa262cf2a0fc32704f20b3440b429980260a64a0f840489972554265572fa63a101ab96cc11174243ec5c4572b829e49d2b94cc1f171237ec5ee54399a2e3464a2f943918213c5e78b8bbb17862ddc9868b8e9623303c6118b8717922ed45888b9eae4f2eb46ca8bd2ae4b0334b8e54d1a9a228a45cd54d194525342b91cc17181e1d746115277982250c493b5721884e325a934cefb174915c60f7857124ea0194934571f8376130ab8ed489087e0afc2054553866a109c2a9571bae22474ab8cc1b70b155c5e345868d0029451605e91448aa7154c62a5715932627c264ac7d519295c4e008801500755c460bc81d49cf71ea473d570f83f2375a6a3cd4725955c3606485eead0f0e5420b9237226e320c53981612d0d5c2e8d182cd19ed5c261ec90a8ae0f1d74535508fa11e1fb2b82c56d24d9159e31781730acd5c0e2c680d6ae03265c6e34e619cc2218ab7fd19308155bf65ee846f176d581eb03840cadf72e645f28baf1dc22d9ab7ccbef17462ee47708b709f673ecc46685491d5e012a71ecc21171638f460956f7852e1e043a55023a046304a582c153160930c6149840a960b2c1461856f58f561d5435796f38e72052443256f197320cd45d7504da09a3022b34d1dd2cd15bbe98e84e4addb2324b204f139e2650c2b75c5b50a8559be4668eaf1f6659bab74d6cd16dd5b5e8a796d709655b9e35a873aadcb1c246fd56e3a86a309c5ee8bb717422e24a5296ad066a5b861178e24adbf0cd47b656dd84f60bfab6dceb90f1d3a967528866ab6b0a743ce558997aa221ca0b54219e8a56242379420865b56d419656d9859a088ab52c2c32d4a102a023c047174523de44388f6adaf0bbc40d55b5857a56d2b04cbc3179a2f1c03e8bca86370c6cb0456d587c2073c8e956d3852e29ec3a756d1930e39222c4d6c70db21624034557f983655fc5d156cf910657cab66cb6b00fa2d9ab65d2e708de01f45ea56c98312130ab63c6df059a1b62b62d4b717715b0e19a83952d45532eb448151299655dc0405689810e0224b4456c198421d9c60953ff984e2e245db8c11294a53a49ff528d97462e849468b98a7df2e245db822f27dd2b0e5618b07168631cab5fcabf16062cfc63956bd8092497c13b809d03d64bbc20256bb86425ae611e8276ad6f08bc5bc56b5984e5acc7118f20ad672f2c5ee8b891b3e2edab0fd61f0815492e5d08bdd1712492c5db56b18eba2e6aacfce9f2b3d162e2a485470b16035ab57d2b1178d54c65dd8b77178647fc5d254fb86fe3eaca984e33a9f638cc0cf88689fe33fc41985275a4ea18bab4dd4592d362a0470f9266ad5b0e541ce8b72a9fb53f45ce4dc7872a371ab55cbaf17621d545d9569bad363a7cac456a98c8231e43cb8edaad4f39849a256a5859e1182712ce2510c95a8e2a9884cad430d1c53f569f86822392b4ecc0d18262e043849416ad37516443440eb818e03ac05d4ecd98ee004ca0f8eccad330f643938330ad2f20f41b14a238f52288a4f6c21313d95a56031821b1965288e3849403144637eab49d40316ad5a4637080f70db5581e87282a29ef711bc7bd54ed8a4653b227ac52309ea1bd2377c335072a1bbcb03568f866a252ab46c33508de0e549c7568b860e1fba81dc4a51d9931de81d815318ed3b360a89577010e1a3476696898ada55d281dc7d7053a40ec2b68750ad0f262c7c9568590ce218c23187a71ea1581e19a96069b9f34446e756838e36210ab40d3bf17c952dea5b8bb6acff0f6438e90ccacfb3c4c5ea4f6f867a3dbab3dc3d1219959e638f90cca36708648d99676ac9b4994b26567784f209d417682468c07180c37c56758e0238f45118e2a9d5f0f7c75756738e3659b2377c6ef220959063919640ace3210c41583e4acdf012c8e5566d808e210ab35c3e1227559a61d58b5a9f270e54724835b03f23e4ab33c325042e497ab32ca35128d3b962ee8ee4acc71dac1008cbcacc3227495254ff809253faa06c85d28193796a558de49ddb1d547764ab986922ae20adc01702b551f6440947caaf32274abc52c18e2e4b0296cc44b25b1597e3c59390ac7f221c59a54038e12500a9b7c3d726dd46c63f191b09b4b18ec6d24d3f918634fc6fe55d58c9233e29c7c37f01ca038c9c75015913640529e0c88527812c263858b089bcb21746f25087913e421a718c8951c614c3638890c2a05b225c816519b812a466a065c03b01952ae619b8ab882b74c340ad402990ba00a2538d19514e155ae380956aa78b1c049e25547812a575278fc3a91e3d08864438220a95f221caa3527d910e49f28bac01522e94bb603392eca51f221c94752158e064852017c349005d274e34594ae9353274c4d455438e0a550aae2c0672b8955ce0339572a6f71ad49bd529b919e4a6a91fc337247d374e19a8dd2ac17018cb05503b8fae40ea48ac6b9122951163ca94449adf0cdc6b74f3187de3cc28eec4b72c7d30a645c91dc92ab30a44aa43f78af20fda619c34918654dde33e9376a573022c95c51258af244922c2c5050b09468e16791a2a4bf0f7492f565d81260254263565b8f061b6ab2cc7b3189d595e23887c710d159563df823527d1594e32f8e9eaa7b32fca9e5651905e31eaae1d5c30e122e2ab27c21b0db559362da854884d3)) (q (ReplayFast.packedGroup 6 0x150c08d804902461484298801b0ada523c1208ad907221e9c58893d714c64e84647926696232c4460e512382663254766903b2851447e0998639011631dc06b80b1223e00644169090a23f04cc045808718ee447c01543e987d209c288fc0b10bde150c0649705223d424629885429d4f3a9c413868716313c566198c2f173d3a9e31c81330bde0324b8b8aed8fae2bb2126c71f264d08466c592af16b104ce41382110c7604ca108c631104e084460e8ea70a1614746078d8d290508464138ea70a3a08441268c2b0a3218ec285882d27da297441c8f1516313a9e1268e7b904e58b226ecc191e4e307a126c211104e0934285851d09ba305c60e8c0f0d5e1d5431d935f14e6264c61586c689bb093428e850b0422209c31d8d8d185620bc9f68a5d1072506c95093932a96514a126c211049a137497d80b12d8d236e10b827089bb084441386170c76506c26e8c17183a303c5cf8c2317924d7c20e8a75146a30ac3d48f271cf6166489144dd8422093405884dd24ca18b42a185b58b6a141c93a44dd849a18bc26e80b70bdd1376108824d03de18bc413863b24da522c3ee882d033220bc43e84dd11b60ccc01544ddae9a4e82199c3dd1d4d084612684dd0666573c28e92fb0c7210fc6738e6304220a64a144c5384261b82199c8270666305c6078c1d0eaa301430b93088667137412683330a22146497d85ed2e3a52240a9820f27b63492199c4dd187e18ec3cd92fb0c72339c1998c5302a65c92199c43f1cc60a4c1078013080a0b448db8491066609ac13685ae98a7137497d843f1cc6339c61f8c53271a2cf2731c4a32b45137641384dd0a3a4bec31d882f1cc6305c60e8c23176a31fc5398e1f28064e945c34e63849a137428e92fb0bde398c1088153019218bc93285b50a86151438f804a9cc7137428e85ef017a398c97d90910ea6532495b839b066a5b1ca8ec6e10dfe07cc67a8838a123093458284dd0a3a209c31d8e630c724bec95e8ce70dfe1c7c9eb909114ba3464429840f080a0a641479429802a032a108c08b0a3a314cb6382112a39398e31d92fb0a3a306460f86b50f524e947318b88a74b1c7cb6344dd904e185c26e8c17183a30146078755261318ec6118c2b0f523af452287ed0b8e448e3578c7f14de29d451a8cb51955339e252815121c91376413882f1d66209c126863b09ba1e6c07b8c2b1b1a17b4288850b283618e431e92a119ce448c044882d26120124a7f93872c9a18ba984d3a527ae29746ab8d190d8e31fc6055123849a2c148914ce78116021c6738b0514e6020cb9c8852a543306460f8c11174250a45db44dd904e1374759c82d163113762f780c91d6620bc413824d0c761374615941b25f6448c41692a118a64e8458a829326121244617883914ba346462a95bea61321f4202843911b54a862de85b32e91448e31c824d105a3d3431791ab24ea1294ae84f4d8c5a0544aba930889bb30ac4178c1f18321ea45d0941b09ba2edc2e1839b21b53ace417863d0c7218ec4138c2b0116035c97d828f09463634a0d879b09ba339c5398eb310a5339e4c98d4510724e4c6178f4d0d91137660f8ba1176e13741cd8ce718893d360f9952889bb3634a0d972d09ba579227acba118de2eda126c8270d0e13d428e8f4d182e30749508bc9049a30fc5b692fb17d620bcb638bb50e3e0cf406f8b87280608bc1d19122849b209c7a68c1725422f2460e84f5173e0cdc97d863b18464d7c20e8a731316387c28e85ef017a1ea4b51835f2d8e1bfc38f93e9049a2e1a950c82725423d3627a851d0d0e209c6699753104e18ec27a8687257a1bfc38f970f10722c541d88f4cae1f297468c9453183220bcb8757178d1a1a2cb8b801301955d4e346868b0d0e201ca4d570f97da2edc5c48bcb0d6a2c2287ecc1f173a10745e34f35a1fa101a27ac8271e6a305c60e8c0f0d5e13d428594838c76308c6158a6e89eb5d444138f35181e2e7c60b8c050d0e18ec6118a2914e629d453689931c3e366ca4184f51791520e41392a1900e313227ac41d181e30743aa86af17d62c3c5658c2b2ada1b243d48fc509ea143cb8789cc92e725cc4ea4cb5a05632d48924f358d1a1a2c34394832542209c31d862b0c721a1c4039753019a02ec4178f35187e4bc4285839307a60f5c9f68a5d10724e849b4860d28254fb6a0d93ecaea718ec950882728364becba9850b0a2217b4041820f06ce30ac1c9883914ba4fb66ab8d1910924fb2ba9d2a12ea3209c3438cd2ae9f5c5c98452a18c76506c3cd868b0c72035c34388272542142c07b8d8d1856472c58c93a100924e94537972ca5432c64417941b27422c54ba680490a8a152c29086ff2e9e4a8441c574f94ba298c68c8c8f10925792ba6d41b1eba4e9473a974b2e595c3e357970f2c395d2e60c86af18215d262a1854500921ca2ba3cb9d0e1a2e6278bcd191e2d520eb8b9482a97b019c97d4a4d93a629322b3d00b011615ac2b380850e9a033442c94bcae8b1f2cba1d6f725f55d0610d8ffeae7f22c47c143fd90460ff2b9ec74d057a205a6bec87f0c76209ca6793951852124443e87d11afa544ab9dc46d19195ce620782989feb209c45c8c29092221f43e88ff4a85f2ed4b1e8dd5285e2e1ab4ac327042a09e29f8d2fb2d2a517a8f2c153160a4fc431785ad102e0af416391e4ae6f) (q (ReplayFast.packedGroup 6 0x47441380eb0cf218ec0998089023e1364024823e85ff16d4317423f81d64bec413863b0532047c1938c7b017219e44168531003617bc12380bd04ee09cc11f839303e64f1ca2f8a7313160d7458a413381d637b4099970d24d90a6605c811d104e03ac33c856705fe22e424883e710fa1f4497d843919ce0a6400a97130082151a2b3c82701d619e4ab08d7885ff209c17f8eb287cf0f9c07542ff823a209c07586790c720f9c0aa82fe87cf2c140a981330c5d0bfe08e80eb104e19e405c882f0c7a18ec17f85d3105a152c0818b15274201241478c33017a08fc9e393071072346ca6842ff802a578c009927527b63d320aac151094a46aa099c5d32dd502e641380eb023a022c0438c290c7a04cc4178155003202e493a93f305233acc147c1d50acd0556099863d010e047441380eb0cf249b42c4882701d619e4043811d026649b431e81550b6a30a431d811f09b23aca08fc291023d04ce07592fb063a047461487d3104e19e431d84a3105e0a3c41682ff044a5b1c731840f163217bc05e823f185e04cc02493a1051b45bc2a3423f973e308cb918bdb176a30cc2a9411fae462c4208ec23f023a033441380eb0d161a3400887d30cf24bec18e8ea710de205208ec28d01d61a2c346823f00221f4c41386790c7a4bec31585ed063a047445c8499102a468c27384e30176047c7a0411d904e1a1c58c863d16aa03ac31d823f0d161a34008880725f60c7414685ed0a3a142c3e98687104e19e46c6882f07ce036443788791036205429e87530586474c17f8393044a32545cf8bc918462f6c5da84650239325663d93090e064e8229fc04904e50f9e28c8069063a1474093812929fe14fc29e8393102e36343a98b11260e5cb41f3883896232e7c5e48c0f17b645fc5c343e79e2e2972146c23f0d0e209c932423f8d1a1a2c3438827293a2c4428c851107ce1a1c07588270fa6020c2f6863d25f60c74107828d1d4e51b411f80f7102e2d54785853d28ad2c46ba883e689eb1e3c74543e78d1a1a2c3438827293a13d4288851d104e03ac31d86870fa6020c31e92fb0c5617b418e828d047e2c441f388b90932567433c8d8d102a1d4c6268b9f1792303c6118c77976a47645c34c4da60e4f5c6db972c87cf2d541f38b189623128cadb423f894e08fc17f43e79e1604a4093804907cd13d6346868b0d0e209c27a974f189913d607584f515db1c5c95e44f581d61f4c413863d25f60c7433c84f511721264562c8152346138c2738f41024217ba27ac0eb1b1a209c33c868725f618ec40384f515962c3c60b8b9f1792303c6118beb2e462f6c51483372a7a178c2f2917f14e62e1c4cb8ac5176a1e9458c4ac5866e3754b4344f5863a1f4c41784f516311e961e680492d75159ea7f83e7025113d66178c7b0bde02f427a82910092151c2908ddd044a09cc04e887905fd13d6608943105372e64b518c10852350e49838a5d283904ce983941d14ba345cac281331d7a534c27a4133ade249da07ccb23158a2c7a075c6310266209c07593952e7e132a075c133104e334c28e851905222bb414d80cd0c7631dc3d28b110ace053c07580bb01f22c622b3c0110faa159c97d4b1199a6147428c8291053604cc31d8b110f4b3b343d2429b904e334c148851102660a6c64a808125f60a54107882d27d648e458c4c9599a60a4414d88270266144464a95e30026448214dc1330a22146431d8c950a3a021c3eb808305365c2c3d24aed852204cc345868d25d6033400887d715d93b3616782cd1c812bb697d86291d4e3d5a148c82d105e209c6698aed0a16147431d81331d9a31dc95780b118560a443d387d52e32447c0248b18a23f4f5c52e8a631aae3464647911e85230a4431d8cd31d9a487c28c863d00d2146428e8133185a2c04008862d24a50a46413829116312c46a7992fa8523334c28e81330fae146431d882715da2c04417808b01ae142c7668c77255e02c461580170c7a03248e580690c5a012414894f30176090c9eb82c901b20bfc52d8b110932318c9c58bc298ef31dc8914b118a164abc6158b150d5a48148e5804916224f5c9728a5d0c1a355c5f494f917d9481607b92050ea632245318a7510720e6c5db9237174949a602491ca96232c447ae926910724e8438693278e222e12934cc7b14ba296c68b8c63070249a45db4aed82661a2c766868d15da0042984c83914ba296c6ab8c630d8e0e045d74ecd8266325476651579822428c5c44ecd904e3acc0998cd30a223b34040882f0c7640ec9758827105a455a957cc1d181e308c3b392aea2af02c428e8c2b0a32142c31e971900d2012458893d714ba298c6ab8d19191e455c3d3911fa23e1ab4aa886cb03fe516ca698c571709455e805875325fe2e645e18db518213b36416921f105a334c28c863d00d2209c28e863b25d630ac288850b02663b34058971900760124009882f162253cc9eb875314ba355c97f93a09d9b31dc7669156a5d7209c66981330a221a1ca5a868d0d162bb400952af983a2e7c5e48c0f184652345244ea7a3464baa669c82d1d4e209c66952a19ada3042753c82d104e3a9c932d70d1631448e64a903b00213a9e753802aa23f30345e18c5718213a9e753911f026618ec31c92fb104e17bc89180b1257a4a844169264a54302242b5926ca4cb30ac05880d72396) (ReplayFast.packedGroup 6 0x3d360458087063e09dc6b084e09e835a045f74f17841608ec13a4f0b87660cec92445b38b6616fc3554f078a3a369a766c3d51e913ace38d92bc99370e741178c9b1c5539ee45f885b0c93192408b4e0b87b2011a6f6c365236e035416680689b072e8cb7c8b71132e270477b4d7d9e423444aa04d47884e0c3c44e91530981347e213846f24ae4cec8a58a7899db321c673c9972675334e5df9237172933365e4923f173d0a8653d86e10436084c1508c958b0e01a263bc63b0c8a2efc32c8bc089bb32d426e4c4d88de33b4a42411b8236182a61ad449288d06160c3818506fd30ce142873e96ab1c1c54a4b1190722c1637f92bc958b0f5cb3c4ab9a55229c2556c6af0eaa4e7c6fa4a5f97962f1c44e8bba949b0e7c5b64a3985920b3c27349f78682237a4e9c015282924464b8828482bf060c0af8910914f1d8c3b2890690df005400880131471201e5bc83bb16bd1d6e0e1926e8d1b46945f5468b82a249d218ec7b506391a1e45c95188cf308bc12f462ba4be16d60f582468b132ecc1cd8b9c8ae30f048664567857e0a8a1f3c30d0eb61fba18ec235240d0a96a4a8bae85330a6460e932718190a667838d1f170d0a461898ff2847f2f045d6846517a507be3838c0282ef0e8461a4155861e3f9a0a7c7b5240d039e01a80e6828b138c274931d267a0b3c08ec17708bd040e2f2882307425cec9c740f7ae4e2f02075c82f176502e64178bac81630c04b6e403d98022ffc5cb8ab516fd00ae31880eb0c76209c01587cb007a02c407b8a4c807b03ac01587cb104e19e431e92fb1dae00f445c80b8807b4bec075802b0f9618f476b900b155a02c431d8103007a047404095690e962164720411d81d600ac3e588270cf24bec31e8ed7029e402c55680b12bc60044890403d820603ac01587cb104e19e497d863d1dae053c8058aad016218e481d9123007a5c4c02085ed0a8d040e97d80eb00561f2c31e8ed720162ab44138639020602040a2882d24a62c62081c02b01d602c4081863d1dae04720a7c5d30ad65cf208ec0eb0f9618ec41789d30e96351c59292cb24c209ec55c4103ae8a03aa058c0eb005618e431e80b081730ca440a40b19dae546a015c0eb0c76209c05c887f299e00ac0a78c29020605542888519023a4cf4317863d25f60ca405881ee82ab209cb16802a829f00ac075863b104e02e4a67887f10f203dc191814f0a324cf431e921326ad053e4fb8c3f1e82139c31c933c81ef1a34345863b104e5cc2015c0eb0c76209c05c94cf10fe00ac288851901ee30a4081811d0c5e18f497d8329052202c607580b11b0d047628c851d01d618ec058815481ef00ac28e850b104e03ac31d80b9299e21fc343868b0d1a047443a882f18f621e431e92fb1b1a0ca407b88150ea6468c16184e709c63d041c983dd05324c1c8d295131e9e0e2c97f814f248d03de015851d0172363497d811d01d618ec41394cf105e31ec343850b0dfe03dc39294d90ea60b0c14c8f5d248e46947a7838b25fe053e1129029279e2862015c2a5017203ac31d8827299e18e431e810318520c743e88ded09364bec194882f105a02c4b63814f0056006411f438b97fe225c608414fa99e21fc0e184e907ba053a18ec0b9020603ac31d8827299e30a405883e6820703ac31d88270206533a152c87501720474346868701d618ec41394cf25f60ca431e887f105e21e456294cf10fe1c5c392814f1c1654ca0a7c299299e21fc2f78121081e053a14ccb9f1792303c611972318ed053e63d91a51eba4e849e38b150c1a3004b838b7e82670d6c5b9412189ce0484271411d8c5618e431d8827299e12448d541039afa3fd205cc0eb0c76209c33c811d0172053c61488b902061474288851902664cf40aa862f0c7a4bec1948d8703df08fc666948b09cd053e41788271d66047405c863d25f618e408185110bda00f441380eb0c76147433c814f1b061f4c3e8862f03de333466092230726437c41693f114e6265c6a2951505320a6e983883885332f24a178bda829f02e497d81030bda209c0758679029e174c753942b102d053e08e80b90c7a4bec31c81030a2217b401e882701d619e493a8299010e053c0cc80812446083c1c582a506d10a6628885710bda18e497d863d03aa37b40938ea7063a14f440b403d904e46d441794892e3a339c1b28215041e054c0ea83ed007600f409341039cf602e608e882701d619e431d80b90a3a144428c8103185222e409981550c5e18f497d83291b0e0a46a6a8ccd047e526404084e909ce20b415282cb27d60f7458c428f932a486a0aac8b91b06297c2e98d8710260ca43d1413381d622e46148ff5092221f4a8687d10c5e20b40a8949a823f01240934103a44202e431e81030bda144428e811d104e03ac33c863b105e047c02481330112174c14788a70a9104ce93a8571051e066409341038172146441380eb023a19e4417863d25f617b40aa8291105e03ac31d882d270e040cb5291e48173047441380eb0cf218ec05c8299026622e441783e70fa218f497d8639065237b424d882d2d8e2c646c68c7b038617bc27484e7017a0e4c1ee840f0536159c9838c4d2b0a1d749e34567973e308cb91913687cf03ac45c962b0c7a4bec31c83291b0e37b211fd72b1bd904ce91092fb104e03ac33c96c7105e18e431e82990172))))) (q (q (q (ReplayFast.packedGroup 6 0x460088013002a00744148a551652280c505801f13a6010401d925501360f6c1f18b25207a05d459e865f11261c842a3850b0a3a281c68a954d002a004c00889bb006212e20bacb29003a026c5018a0b07b62c9419a83e3207a0e4c92a846f0022004c00a822f06fa265c99d8a50813749545948a031416005400980110076026c096812b13fe05d4527864503a9280e00f89d30022004c00a801d10522954020803b0c1e24e459e49ff802a004c008803b013604ac06980bd164a162e1ca83351f49007e3f1801f003a004c00a8011008200ec759883f104e162c3229174803f1f8c00e8015002600447598a071a4a280c3939255207a209c8ba88c1003e18ec7c1882b10522c944ff886f1652295419a85e12115280e00a8013002200747598a070fc612dc501903d1056209c59493511122556a692c01d1d66004c00a8011008200ec421858b104e22fc8ba4a03802a004c008803b0e4e3fc249cc7211271280606881cb024d032e2eb8f0e803b004c008801514020074af180cb112a228452786451679032eaf18a030026004400a8a01003a4ee406593db0ca620b4acc93508197578c501801300220054500801d2772010401d809b14aa34943088a0b23a22c9406588391f5a073c52e8a63207a04b40938d571a2e323c1e480bd01a22ca486683350a8a0d742eb81f303fe01a49b38fff280621ba8e8c0150026004406986450bde498428e8e75140d032e92a95e3002600540088d251406280400e93b91072297468c80cb140e191453092608197005400980110196394493050cd8a1614748e88a0694a319145274a0380260054008803b01360e4c5019255075a0ee48664a038726004c00a80110076026c5288a031f5a20c459483a70736433650590cd16493eb600a8013002200ec04d8a551a4a18446b98a0a94a30e4c0098015002200ec04d83bb074a282c528812d1062073c6924a019402578c00a8013002201fc7d68d2527b620b43484fad80260054008804100763eb49bbc5dd0a893eb69dc8013002a00442858585296a282c3088a5527b620c438b87250ca64ddc5948a07207a3d1c7d6822f10722a540308a5d0f4e21bc6ab87490ea64bfaa5ac50b2772004c00a80110076026c32285ed0e4a4984093812b207a073c1c992550e2e226450388391a3a297420784271aae2c94657ccaf21452806af18013002a0044020803b0a8e15242ee8d2527b61474418882d14014ee600980150022010401d86ff27725324af153b98dfe004c00a8011008200ec9dc801d0e0252d29dcc82900260054008804100761bfc9dc8a070e0a280c4158ef10a92177459e8a550b6a183c50553b98026005400880410dfe00ec9dc54c98e0652d69b393b98a3a151a065c6451d1a147432680caa56b018c14b92d6a4971e1c95a4fad911a495400a80130022222444089d31b5a293a35dc5e30d76272a500cb3d26a21a44af180150026004450387031652222c50088392b2a0e941cd83a714062c947bf8a0a9403578c00a801300222ca4445865314b633a474f8f1b10de28046c8886724aa118c28c8fac902320a4603836d1021438e290860a8b6b012472583e30b692046a4e8bed184e197c5ee88930d2e4f1c61194b5277202f487180490e4e392c1f188d70b6b5c6c04480872396204492e85b504f1438e5db8ba1066a2f741ca8c2708de2e2492589872dc61c841ae92bd21c5492e6138c6324954ee65f6869717ba309c449865f293a4f1c61194b529920f8c2f7869717ba309c449865f296a142c28e93b8a99317bc285851d2772012476f812b03365c6a9dccba104aa4ee2a5ac0d30bde52d41ed80d30a221464527898f06ce46d410596b4a96b0f6c069970d131e0d9c2c8817f2bdd52765f6860f16dd526e5d088951739525604e808d04dd4b6e96d8f529eab472c0448f5503a31aac0bc81d0a91f16f42a4548d8aae1ef439c53fb919a3aba68ecd1d107114168d1817f0b2214149fd8068a917468c370548387a242a2a2bc82f1755514e59b802b16a550e632f8655177200ac5d5542f8b221942913d071244d50a60318650a82b103c73053f3984e19645fd53f199d247e29f6ca81132e3eaa9f5c1732dfd47165d391c5176d411620584050346453a798c463080a067e8228f31033d4f3e5dd888717954e967a28bb69e5b3cb4613539f97e62fec3ae8bf4a71b3ab45f0538b975611bc5e8535f97da221c5e75357984e52944315343905a2fb2998d1b50a3230fa993c849109a15ec0b19304a6133644237970115014bae5e38a571785435686a8bac9c6b38d40cf8864a1ab2e345ad8ba721aa2e92965cb9717a62eb42378dc6a55f228c62152a9adee4b422a9c395113a154a900c769240149de3c58dfca4df2ee4117921aa4db086c0345265a88e525a929c1ff0e1e1d9c8384109866a28645108c6312ce33f490d825d02120d72924c4ef0a4d491e65e87ef0d660ac41259502a47f300c73b8c08a43f19ec9a15205917e479642d84451bf93e962138fa4a2df24b48a9d1a32661452e42b898ea26f599cac3422384ee09d419282229947125465151238ac61d22890c32b24b918ae1ee80490c5609da88fcbf300fa2fda866c0d3025540ee0e48ede9feb307422c8c169fe714a42a24f7f81a617bc2c88f7e80ff00ac03f4fe7863e5ae27abd22f00d1) (ReplayFast.packedGroup 6 0x30ee7568bd1215e2eaa3fbc39719a11d16470850d12090fa639283e88e871dec76b877d0ea61e9c3e787450f9a1fdc3fd87f90f9600440d1819d234655343a18c27182230ecaaa8ba1176e30440ce81ab08c613ac1c98cd1171236141ef8c229b0b118c6088d85143233a44328f3727a5361697f850b1b4d334619a85cb1b26321261dc6ad176e309c20584ad179633445c487051c56323c27583d5133227fc61147438f961df43bd87cf0f9a00448d1954d033a06ac0d187f90ff61fdc3a287a70ea6118c3a18c1317721ab461d83931c2a12b45e6833d23b233445c587051b0947665e684ad1772304c2318ba323b22e2c1ef92711e6e4f72938d54b246d38563e787450f9a00440d191a3081530ee27595548e871f2c3be87810ef61d0c3e787cd0022468caa681a30e8a55540ce81ab03461fec3fb87a70ea6118c24784eb072655d463d92711c2a29cc536898b132e33a466e886b195a5614356894b0c5e561c1ef8b9f18762fe2ac3cefb190a2dcc5be8c3b8c3630eaac2c393175e303c64283df170138563a98e152b0e2e6270ac3930f4e1d4c70a958507be561c5cf55858f4e1d4caca87052b0956563a98b732b0f107442855858d5a5614aa8841d14d556165128a2d1a2e26746428efaa4e30e4c5e18ba5171e38545e483df07c249c45bb8b5d0e0a172c11781089c2b22043818e14aaeb1fec3fb819d09d61e9c3a9846307aa57cc96893c2aab70cf44868f589c2b38546565555881612b2aa6c4630ea61e9c3fa87fb092a5554aba955b2a9a304aabac49f2ab62f32aa6c6ad08c61d4c3d387f50ff61254aaa955b17be20ac8cc8c2523d61c0c53989931c3e351465e86f7107250440f982252a99556e24a87a70ea6118c41591992be55556608882b0d5a2f746139199184621943818a811326387c6a28cbd0dee480c41c81f3044a2e24aa6c39304e1552e5398a6d1a8a33a443288f3184a1c0ca3c481190222edaa9ec74b0b721d3aa99d6df1b21546e4f88d652a3554a62c885eeaa370c3c3878258aa331c9ca8d8ba32a3220a4415966d117a2304a94953300925c6c044950caa671c9ca8d8ba310522fbca8c8b3caa53011ca8dc72707b2210c41488bf117a20ac75988570201546645f966ca48f1c04b31876b248d544e2058405034612caa86d7032395540e3d88e96a9f312bc42d54f3894a128c00854d9910a196472e54d5880e31740b980689e27109c789513990fe44e4a1a54d197be2ee45c58d9f179911761c6836515ca083c22e54c9a7a2074aa5ac29f081552be3e3847b10c92b2656488489faf1adc7eb53db89361264008424d8a3a09329dcc5110a854d9e6118c2517b652bc5e4535196d618445f4531f8db61b6410d9586a5db0b3410f52c5891e101217ad2c505ea4ac6247801084cf099c275527796e20e9c5dc526197660e9c5b552558f5630728f0c59523a30f447a4933d2c4d160e3bf88170b061d228c6c5870e9145d69f28406a2570c9c96850d3a63a123c27350cd971a2dcc7ae822f1bb942fe4638cf909c941f668c8c4f2266241281ecc231cc230927ffc70f17110fa629f83e89fe30af41974fad94b633a452e89c923c13e7e45b867d10f93e26024803a9e1f268464889fe9cd307e4004918906b205a47c44e4197be00ac5e84e33806a00dc90d8aea85cf218c17388669a6f0f7469b4d3592d62384692c13d2a3d345638f8d7899b74794592c64b0f2d29465dc8e971751290e1ea96489083590c069955525a120f63c183778db216441bb483b97661c045d743c596d6392c5c242698c963b52080c8270202381c033898f01ae09a41b194dd059a012c42d883b239509a6703806701ae46a441f91ca8203040470380cd131e020c1348081277a012c107836307aa529c31d85ed1eb60f1441e885a878b1d4c3c5969d10825a6c52183c49083570c61043c59c6651645408a832a62265c6cd92b10e021fb2134c10101aa263c28885291c0e09a41b194dd059a012c42d883b0a8d09a6288808307aa0f648d494a70a8e3c3437f88410b86216c76a875304d246c4ae18e691c6904064c7808306ca0da431d85ef2352381c327851125da083c42080812e3202240ac81008107110c04188bf118222ac45e8a51002e336c59280cd10520d948c683c52352210403385ef2e4a0534b8c8ced811612ca66dca510886390410d8e06967b3024594c60f16e12c965288017088634d405b9573231929563078b6894a3020c221863b19b6381c15f96968107294431d808294a3110c42d85951436005c0428ed500d2434c05b92ec810b018c8c740838886216c66d82c31c0d0206042808301020042527c443263e4702513cce9138e44b250dc44310b6335c3cb879902e6367410995cc9417226c83e4a078e224cd2501c35d06b205a415d912a93ff0e947cf45a786f61f142d386fa93a7208419c833b11ca3a0448987c70ded26ee411881f0e1638ac43094b88fd31ea4b7244b98f06286a0baca5b18c608bc1d28a63191e1c2c37b882107020df40c886b70df63fac69480df01c6140446f90bf1f6d026e93b91e48083225c514403b8bba1c942a4403186561c94749401f92c2289412c87e9240d007611788651c4a2a044108a26802b1c842da4013866a33b2008c01d105600740098011104e4d42009ca031416007c4e9966b0039)) (q (ReplayFast.packedGroup 6 0x136c8965085845e0e5c3829084a66322ac1f0887f2d063034356905510861bfc4158bb3020a0f141cb822f066a209c4148c2117d217844e58995144a4ca61be885f240d4a5eaa59328a1c317f46b5505591564dcc5ce48ab953a3acc8708bf706da4154725887f009222ac5ec8c0d0d5a4a5c5ce882917d2209c61092e723aa199c19e928f2d4e4fe43a98f03081e46bc9de82472d314a5e60686ad115643845fb90551c9621fc1248bd916162b1c2138335072a3944b618d8114e629e405e820103f2252c47a9297154206b496ec97b2439438682a8e4b11562114015863111ad415641390549cdb0e747364fcd8d5a08bc1ce884d14e629e44c98e1f11ea43247158d6b098613042d481bb1f994156759905499cf339c870505590564b9c4558845275230845c28bb3045e2f641ce8b47158e303438291ff0f8e409c5ce83db20aa4b745fb914b10525a028b7d331125941565638b4717b222ac5c2882b176630849738c0d108a4ea48ff87c70e0a08bc1ce884311ae20a45f4905522971ab48b691d515020cfc1a089971c3e0e0caf68d6aa04f0e7419a96869e3f188430f816109e231aa455d027183e22ac5ce914b07b645ba455c82b1d6630341a48bd9020a2ecc4558e4b078a55643829077182a3c7c5925077a62a3b563278ed491572ecc19a8eb3181a1ab443f88ab18424b9c8ea90768bf717ec433569b9cd2375ab43c1ff1db959f619a81ff12925b42b26c33503fe4102b18c49109c939b621383351cd936066c083589dbb4cec2138edcac4f20a4735c60f17d1360e4e689d512d2243c46f805b196e196c2f4907a9023034c7924801805620a440088112ba6360c3dd8a549b07574c015882916522002408c8291e523bc44158015005620a44008a5510563ca477891dd005618d4299863b102220a4ad882492362185c3dd87bf0f7a1d74a298b171b06589c5b88bb917be11b453c81bd066a109c03c88f51cd625fc26382010625413e8278c08aba70f64069944f2ba60d9a794c6310c76137401588291e825844b26941b1b1a185c4248a7314ea29b44c98e1f1b3628d4674963118423ca460944dd8c761372b34c60f2ba13c4eb658f131d495936015863128813ca67948a490b3632d2b18c65f2b1d1376a0d8d8d182218ec0158c272882185c26e8829276d137660f8701183239dc5568a8114fe2a0c70f8a311b36166c26e562d96ca0e645d6549da93a301a8eed1dd16b62e341d58ba6ac572e442378ba29b0756c45ef8ba3184e30242138d82a8732eb4a1c8ba8ac4f2f7c5d18f2d18a939ae62a84272cd239aa845cc1b17463084609908b1715467e7038799233d336e45f8cdaabdf2dcc88a8b9a85f30be4122401d97222dcc5d1905b08de0072af2c3351a3f0ea468f525387522984213925314e542ce23c90b2abc759f45ee55d1add22dc2850c76f08524282abecbad16fe3004abe8c02ab9f1f543eb8010ab87050c20655bf97fe30043aa8c02a3bb4774b188b90ab6f196474f55a7834e182a98cc5572631569619b8974ab471194aad54fb8efa1d2a7f4c2291fd104ce3908132a2b72ea42f08baaa0bb2fbc2f08bfc9ef72a844834e8f8112021c3f04c8797a211a45df4add96fe2dec5bc88931acd02ee05d8080826704cc45ec7951c0d14f682e8b9887cb126c2734377979a0cdc5d1413386ee22f442d840f02fe209c4158829026602642c8806919f24c6c16082cb058e31ec0cf881d102a3b9c3d3863b0c8a17b47ad8585190e210c3a78393008e14f43f0886b04e6021c54083e503aa262c4cb812715ba0364a7d41338c9a22f442d817f081e01a408b8cf926360b1c3228132969b2d345f94c8785da091c3f0801b1d1d04ce45e88150f4e20ac63d8827033e20a41bb863b1eb6210c2f78393008e02f44358a81150e262c4cb88f50266005486a835b16b22e446438b92826731ec56e8c8502652b765c68baf15ba2dd21bbc78d0e2a22f41bb42ed85f60bb440a4eed91223bb24f0c44322b6102c05b816f149d1c3e38787551bf6291c6a2920321322e7c7bd8eec87ef168c142897113c201e433683f6ab3b073c46784eaab2b16541668ed70f1e1e8aac3c82f1e8d4276191849909d13a0e741909d16fd56165c1875d1701535628b86e0a53b16548d194d49d072dcc1d98b571ebe3d741c981cf253a3a0c46788bb2b0e2e2c0168b77065e55d621c92d0865f1384ad295a7065d3a0e5ab81cf16e65614ac384e909ca0c04163832f222655d42079587170a00b45bb843d171256d438387b11d062e0aac3c49709162e2c0168b76ab0b2d5c0e7937525a20ca427584e92346125400885d52b421aaa94ecb7307662d5c7af81cf1eba0e4c43f882f171622044448b89170a37f4227929ca6eb0c8c9ba5575905e2e2aaaac6b91396078c37c4e1d8f563872aa6ccf70dc153e69c892b50b72161222ac45529f1552e460844d1d9a3b5273dc269234639ea85ac0cf21694f4e8d38620a6b7469c30f4b25904e3082324c649115e2c9266bc30f1935286e32c8df48543286c3c18cd7013205fc1504b25964a216a341c6810d0549c63bd8f68a3b3139427582ef065d3ab61ec83648d071a0c0084e3d879a4d6a70ac8c92cd9364e2c285b90e9536163e687cf0021166e38087b30b361fb2676c6bf0fc638f45c5859f0e1e234a668c08919d9) (ReplayFast.packedGroup 6 0x20ac9d256bd919e4cf427284e3039a0ca403456bb8d0621f2b5cd6b90342005ab5cd535034200626d9c8bb1b655ad60e383e4ad674e0cb53d4db0d055a9619392a2aceb1e4474556499b72480410086cea2ab0dec3e29154ac670e6c19a8192aa630e6ca3dc42f1a39516e336847310cd4f3e3568d571a32272c4f8834f10954c2e0e788cf1a6d4bae52f8bc907422eec1b68a5f17920e6c1d3947b171e3dfc5ae43cb87965922961c82f179906c60d884c49a7319bc69c51538e1232144108e2a9f1f1c6c6bc43a98f6222441d44a5f9d66209c52f4d09a2a63b5252fcbc3179a297c0998bcb105220ac5d28d09110a4f3c5e08ef116ee59ac7c78b8f252f1c845214f8f872e08bc7c791bba4363ece86089949a1320ac5d28829177a297c0998bcb179a34245e088c91f661c8c77896ed10862eec5ae83d900262e3a7d9cbc316ee20ac4148bbd14be46ec5408a5f1a122f044158829177a2f345e18fb3033e45b4b3a4fb391921c8442183930bba2e941178705177a2aac595966b1f66290c7c78521171e31ecb19921aa3772e9411787050d5a387c6b585f90bfa17d48dd894b22760f5463d4d0990562e944148bbd1786297c5e6865f252e2ddc382822f2586387c6b5860f0bea17f45ae8d0923754b0e5e68a5f105220ac94b8b77177a197c5d2813317961f8c5e18aef14e62a046f98f2122760e4c1ea8b8f18f6516c8608fb927514a5e3908697177a16d494b51bb974a08bc5e68bbb033e3c841ce8f7694bf4fe45e58a5f0c762efa52fd3f917962f345e387b117861c043228bc10cb2297c4478863118220ac7c18a811c3e3abc8dd4a5f979a4fe45e5864517822eec9618bc70f6220ac4149531177a297c94bc60f16b93bbe45f94f49a132f345e186ad07c259ac5e393f90e021ec45e588c1252e20ac7258ba518f634245bb4a5f94be209c9754a5fa616297c1f1885d1ddd4bae7598bbb179a4b0cb538bbf14be2f0409996a51502387c5e38bc325d638e429082251052297c1f180490e4e151cb8c808b0661297eb538bbf14be2f2c45f8e4a94bf2114b768a5f17962f1c5dd8827179a4fe43d8882b1c6a2e94414967f15022ef45c789970bc21bbab53c02b2ba65a9c31d863117962f345dd92c3178220ac4148bbd0cbe35f2777cbcb11ae3bbc9fc56a7805618ec7788bcb1d664fe2378c8210de20e028d9c71f23650ea61d4833508de5b82b52c65926615a662ee9682ad0f073c1e484e8ad071c9466a56138f96192c6fe961304d159de2d582db121d368e24b83c709c51e363be878d0f2a368a17ecffd09ce0bf400856758c622efa639d47d242a31ca837c76b084608048378c609c5311cc71456638f7257f623888649a374abc68d8a60a58712dc9e792c3112204cc5e35053a0a61b2436381f90e89491e53d931e9ed71ea4b734f1f8e7a1cfc3d787ad1ed5178e0118f1e80b3016492345b5acd616d2081c5e302054a5e0999296803f1c0400f410987460422af6c85d2689266e410899a8b371ab42cd4015adda0052aacc6ad2ce9431644290c4947f00ac51f5539805657f2a88c4b12a21351e1d48d46805320d4014548d91325c82828c33d20a13c3e3858f0ea27344e48cc4d058d6a523261ac8931a090c76380966282af1c0418e40cd906a30d2040c0cd0101051e0a38080829b053404040fb81f60202062c0c5010103260648080818f031c040415382a6020205bc0b7010102860508080803300640ab4017802e055a07ec01701f951ce622883927e71c2c5c253d59e0e29ea9dec82d2949311e0248c46a7632fdc5fd888317f94d5e9f99356a68f1c7495e533190c654e4a39532983ae2daa980d6fd184d43f6b158b8ca10f11948434f059e0a2d7c5bc83a3174d1b5e53d8d9d0dae369a455c4eb1156139282ad6b31c464f52527c17d1c0e18ec06682bf149d3dee4179354953b165427284e302f20b2403443c58be21a5c32a83c5276122ae177934689b7209ca1a43c580562fda111c0d30719075e54e88ab09b62fdc31e83e11d66303482a8b9d0d5a04145a38b0b158e0db419a8f7b1a32345c4e590c1170a0f14393882910fe23045f48c1f1d96178c2f28fb92602075c899890683af01245ce810516162b1c49088e50186075c1af82232cee52c487e82632d794c060f981f924be239419295ad120d430619a86ad072e1c147f14f7b9156136c5fb9055173a0cd40158eb3181a30840828995144a3dec43f83c5045e0e5c3829328a0ab0f8497d80d308920d927bdca7f06da22ac1f084db17ee3acc606802b184204145a38b0b06923dec5c283c527f6012439388291e52230460193b1281a2fa460f8a592a5a118c3d396852b6a091c1114f7b94fe28944ca8961045e0e5c38290852a86169c0c990c089b722ac1f084b7020a2c2c4158bb320aa0cd499888271842136c1e29683108620a41cb8c0d0dfe2fa435681ff0bc220944e5964d19fa4c049d444db89b63acc60644db9156230460f9055020a20ac5d99331104e308419a84b7168e2c2c56386ad09b62e141cb81ff1b0210b421793a91a32345c4e591331cd23dea9d4c705045e25844ca8a2514fe09640c995430b4e551a26dc6ad0d7e22ac4608c1f119a300c1f0882b1766415499888271842196419a83490e4e20a45f485e123aa272c4a58f6f08c629fc50293f92d7a))) (q (q (ReplayFast.packedGroup 6 0x296c674930f14ba3464b81923b1d8a45f4b654ec588e63b1281ac09d2ade22640e58a5b19d24c3c5318c8f14ba28c46c684df2e0645ac3818c0b167e4f243b291731d3e3a1c23992231b725b2c7b889690b4640d46a45223813a55bc44c94e5039545ae124809d2ade22640e58a5b19d2298c6478d8d22aa45ac04e956f1132072c52d8ce9261e299c47a84df2e063c0c3f1961729ca47a448296cb12f20624b87516b8396296c674809d2ade22645318c8f1b1a4554987970308e65b2c78bc42b1a39326644c8c98938b3d1414d44b3813a55bc781884507260e841d693a52d620bb60248f170bba3b942a58503018e3ef409541cba44620dc38193c9167e302c38593070dfe217441a809d108a072c46a8eff274220c43b2885d013a55bc44c84df2e063c0c3a98845274a508477c9713150e241447a897905da5bfc1809149098a4c8cb5842ed813a55bc78187e30ea60b4c19082ed062649748a483d72d61072e41b8703260e1bfc42e8f030ea617740e596dd0c225b444e2883109663a3c895881689670274ab78703181621149d28ef914fe346478185dd2dba1844b68885d11324ee42598011243e190c713916b28bd4ee626f8703167e5c0c6058765013a55bc9e4883728425c4c4828979108a4e9477c8a8711ea1c2c98386ff10ba226478187e30ea60b4c1908313102e13047a982f7081e4114b8249c583965b7430896d11062271297cc52b2771072e78185dd18160274ab788990092152c288851925f250c44e283cd03960344064806904760c9c92e49c5813a50c49e4956f1132508490741cb9e063b9402485dd10ba0274ab78edf035a072c4e280692842507c3d295978b7a1f8297cc3d72d2a4b42911c09d2ade3c0c4228cc707263d141dc83ad0e4a5b74b5892230092034c97c969525a23c92ac4c8312b3d0b9637c82e50de954d623996c8a61f1f1cafe522b878624b28edd1db1099027691596b1108a0274b91919d1e064c3cb358827105220acb6e8f2d1de25b449d295851e8a037c117921b132a265c8608a810a66218a915c845013a5c8cb7c8f02a33b21148ce8f2d1e060274b91930f096e1f8c91596e12b1220ac3ae8773274a3bc458395851e8a5c8492dc33503fe43049d4522b908a0274b91919d1e5a197cb7e519d908a02741bac8272e450276ba783750e0614cc781930706561bfcb8396d1108a3cb48ce930f24564e9477f97510c56497c7bf804907ba022c043809d2de209dc6b0925b2b2e08949778e2508f25c14204952b2a6a5b7e064812aaa5714ac28884d8a4575c1c41896d086eb5c1cb6888452e9e3cb48ce96e106ea331c30996dd26e65ac41cd974486eb5d3c4228f2d233a5b8498784b71b1a137cb818a5d14c6296c68c8c8f19d248ac91d96df18162cfc3b28e9f1bb645cc6f3866305c63dc44768f8d13b6354ca95837513955b7e8ce96e1108a5d3c796930f24763464b8396d109be184cb6e93732d623b2cb6f8ec72e895c1e8ce9706aea33bfc7bf9392ae9f4674b9ed6e12d4f20b430696d0a33b3c0c3a9919d0bba5a9cb9e519d908a5cf478188cf261e1d4c2ee919d2e9a3d1441c8a5d1a325bac61488cf298e004473e96b4ae9b233c19592a2ae7b3c0c467930f096e36343a988451e5a5cf4ac28f45260e20e452e8a6314b634646478ce9245645542ee92d11ab61e9c54a88650dee38acba6822d2e9201347c68d52ae9b20d43a981950cda21949cf87a700fe204aba4cd8d2456137cb8196cb2dbe4dec60552a38bba4a8ab9ecf030bba5cf2ba2c83127495cf6781832b119e1d4c951573bae721a0ab74c5dd2dcb356c968530f908a4c3cb9196e51e065bac422930f2e46220479696e510fe3c0c3a994c72e721a0c00881c70d56211498797232dd25b92b9cc5dd29b55cc634186aaae570044a63c5d5298d5c9e2fe86f8ae4b20b4b68530f908e36347818845261e20acac493a51de256147a288271e5a5c5cb90d6f92d615c5e382833503fe0d644c68987191e318c715885f19094c3e42296e1110a4c3ab89c42b1132483ab87c31309895c362478151080d5c1e30696e0ae0b2f143ae8bc2ae071dc43b18c0aa98f22e4a6357018d121a1400856ff902a3b9c3f056fd90525b42b7cc3d5227556261818f031de2012c465875310521c842ee89392cde16f4409519d8dfe467498348a790522d32181c8351056229c1f18302914f56144229723274a229c11783e107b65ac49878bd5108a4e94a108ce6a61f209c79648a7908a5c8c181cf03108a20ac4138f2d06062324b76966b10861bfcac4430390525b4478188270a662114796882b2dc2221452c8a81150e265c70f88f506063bc400a4303ada221149d28b3f157e2c0c6058f031e8a5614117913b1a922f54a1085250a46441498783830682238407288e5189e229c181910eadd70ca496856e98bba3c0ab70d6e117fd5b2eb658c0b0ee62b0ab65c7650eba5afa7a2cf452d955b961c588972dc31d7460056df8eba1dcc5a18c72ada32f9c3ae8be4ad975b44ac296cb2d615b465c48f4517425b2e1cb83b12d95124e249849500213d167a293732dbe2e24b688bdcadbf5614b6f96d117a95b7eac2875d17ae5b461db839d2d955ac6b588b989e8b5b44ac296dd07460eec7a2882b2e455b765b4875d16cd5b465c48b6f07760e8cb65d7232d87) (ReplayFast.packedGroup 6 0x136c5d1838f14da306c414882b1d662ee46098f29066a1abc82e8948957330845ef94351bf5136e1c78a75146a29cc70f899315a62c5c60d8c21164a20ac4148bb917de1ad4a018b8b2a3259fc613941b18263ca465596e713e21c045fe8c7d0ab20aac0ed834115710e3e60d8c21164a52cc7598c130d5e5534613908b105620a45dc87012a9e2e2c26d8e2b144a18c46ab905d23c60e3c0f98e8914bd553ea5993fb09b755346138c211d66306c26d8c130eaa2122845ceb32a9a52cc5d18c271842306cabc8bdf119a59b4318882b17720cd4414905d0e4e422aaa6c64529673acc60d94b3184e51045148c12a96752cca8c8b8aa96718ec414905d049220ac5dc8c1b18422e2cabf838f0106297aa55c5210c0d51c65f78a9117713ec67d88c349cd74ca47358c02a8bf2fc45bf8c0117fe2eb45cb85e10eaa1abcb264b25964a209c8d84b25a8b22c92a10c8bf01354f9e5d68c09209a31629dcc7ab237d4e7e2498011245e08f47ee4ebf912a3afa26dc4db09513826a2d890f226a382280fc6312652589c6014b3186ce086c59883649c83195432f8e4089b7211426d5019aa06388471c47b78f6e19ac54a4eada03e0db49cf8a811d5a40629cfc63b00562f7c9cf863129553ab6756863117a630fc9d2c60f16bd3ab64c9836d00562f7c28585ed0c6218ec5e98bdd2b62197c28e8bd5273e29fc68c884d081e3ab41b48b7903e6428a9cfd59f1e42219c23186392be14c8e70384531c0e086c1b48e070436193c3cb85ed0dc1488e8cf8e0710aa086caa650c796b6184c5d64fd19fa22e848a58b9f0c8a431a7e8cb7322962e7c3858b8d16b22e44b56889928322e7c9118a5b19d22e445cf88992646194c7e88d9117454c8e5cf8a63191e296c631939f01b21c2c117932306fa208487186f8a73f08bc1c19323905a58aa929c82d17253f4633e8fd0a44718445c9514b96e62e34117804b16b22e44b568eb317321c144138829174643f45c980df0c1e0e0c5cb8999191e35ac90385211272416a00ecb9116e621745ce88910e1200728a2c705045e550c8a54fcd984e2f7c6098c2124a62e2a796cc111106303200ecb91171a5ab400e4f03a6025b8a77bca5f21ba51c401694b32a9d399ea1a93451502265c1c0837f08de5ada25fc41119fa267447a835b1bc2451425f4e458f6a59626f1c5e123ad37063b393e6913b105c5398a79132e23d4b57889d09820c3c5ba8de316ad30ee7228b5907462e32619c22f2b4527166fd83759cce3a5a181c303013a2ebc5d88375138a3bc40258b750e0a209c5dc87bb0bba24e447c85210a16017a4e2c8cb138a1c147578b74938b27147788b74938b2eb4413913b17720f544428b8d1876355c99a4375975e2ec4181809d174e0dd44e28c33175a227c4138bb91f4230ee53f88292ca62ea2619cb7500962e9c61d8ba70d5e2bac593882717721eec1108cff186628946478d5714622a0c8f186c70e725b9c74f917303ee0b7c1fb4c339bce148449c49c5938a0e4c1ba8ba706062d6c5758aa7164e2ec45d787e3013a092439183d9171a30cc5d686311c2a20a45d58827110e1eec75e8a7f14a130ce21386af113e06f46258c5514e629d453c8993131641c451a88f50d8e31c40fc8ef7243a131c4bb897905b225a446f905309e2370461949c586ea2e9c5d78bb1013a30ec4e287232c6e2eb4413882917722ea4b298a7f1a320d1c62a8b8c938b27145ba4c3b910e209c5dc49c597622e9c4228721104e44e45dc8843218620a446487bb171a2ea45d696a114b10dd61ba86ff175e2ec44228827227220a45dc884311921eeca1c8e5a86eb0c0c5d7837507b22e345d3809d104e2ee44438ca114da33a44148ba92b3e199ca1c863118750c0e04e882b175e2ec44e2830295eb273481549c5acd620a400a83758e0a2dd2181c7212cd62e9c4138bb9110e0dd44648bad060620a400a8ba916ea430c5c6834709bf29fcb294303820a0f8c1ed830316e90dd6082964110862dd41ed87050607430c57a409d908a072cb9196c3108a072cb9183751e5a2714b6e8303013a55bc781836d09be5ac481395851052005226fc09d2ade21141ba8f2d08de0db40e59723110e2714b6e83030eba2d0c5838f030e42137cb8180d307b620a4421801506ca2324ac2840f2dc21c147e649c5908a072cb918829138945c687585ee938b21140e597231e0640d446489c4a06b21140e597231e06041404e8753105220444e2d6d10c1e5b82408c7210bba2074421826b84d63d521bac84506ea072e408884503963cb4308972490235b74422809d2ade226440889c514ba346481a8e512d6145ae8b584c6a06b034c42281cb1e5a3c0c81a96e1116e177404e956f113220444e28a63191e34a49838f452b0a36343a98d1d081e0da491581f3274a38ac11787a704b245ae1808818a06b21140e596a71e59204642281cb1e5a5cf4781884503963cb43a985dd116e5a9496844b387ae20420e5c09d2ade226441a8d8d1e0621140e58a5d14c6296c68c8c8f19d212cc37f807f0e4a45549cf958528b645f4ba444b39e0645acb7085dd0396299c47a8a5b19d2298c6478a5d013a55bc44c8d8d0ea6211425995851e8a4c1c91191552e9211cc0c48cad098a1e9c8b844b3a2d65b8404e956f206a0ee425996dca2d70274ab788990396)) (q (ReplayFast.packedGroup 6 0x302468483071912298ca08861326de2dc2183c6bf184a3024a21850b1f9d05ae0b58bcd17be2364a238c2518422e8ca93837706a6297468b8dbb060e3b546f4863b184a2f7c1a98a5d1a2e10441ad80bd0bde141470391a3058210521a9c839255e1bfc95e8c12860f306c0b5944717464994612952706ee2f345ef841118420c1c609870d2206390c64b430784921afc31d8bfd183610445698b1723621c1c97b932114ba298c2f485e71a2e366c64783e727d2457c46e416b82d6306c46c907682d73024a2388d9184a05ac8cf8c1282d71cac5ef8c210d7e05ac5d1844308aa216c2ca8069059a0b0c31d89e082d71abc3aa870d16a62b4c58b83ad1072440c6f78a5d14c629945338a311b3623d40b5870d075a20e452d86af07de2b4c58b8949060e17a431d8bfc860f0eb488186af0e1a20e452d894909e6298c6cd8a5d14621d546f781f9040223a4007897113aa143c7e285791b7905ae0fc82010d5e1d541f7833506760d4c1a7816b1c2a3f1428685790f5e23a4488873e82d71abc3aa83ef0376130c263816b08c60c1c098818d081a122413d89b71e3e1cec2d280789c2b1abc485890712e2239427891bf1b7b1cfc3d782849b271d9c98649af91d6241c49a88e509e244c20aac90b120e26bc47e8155086536265c581af179a2e8ca0483b1216d351e06485ee907f20fc5e64cf380361052676c2cb02f601a2650d5430f8e11c470b4b4d9e822d34333807d17f52cf65fb8659180514d663f8be68a37175c28d854a824f14d409348bf9b261d3a023c71b117e36f40234a43acb61e0cb1d86d90b0a146c289808b10b210520d7ceb3035d156e4148b3c835f156c5d181af17be290c0998721184e20ac56cc42718261ab45c5870503fe2ee49268cf3131a142c6948c8f21e24212521c1af17be304c5c587050ab62e8c610830f1082410a0d7c55b17462b641c781af264a309a0d7c55b17462b646108b8b182607fc0d793ab0ece27c46448a75246e290a56cc721119659b255ccad91415156e414855b171620ac5dc8ab918fa41741ed8bdf073a304c3568c3322de297a63ec3db25f6034c6c4892c967b2cf45f7455b9052156a58ec58d0a892b66b8a8a728ab72e2c2ad822f2085156e0d78c130d5a2ae4b35838f2a96309c610855b19862e2c38286f920861ab4613966b18421d9cb359441184e2fbc2fa957124f2297a2adc7671432156c5244ab997de06bc59e4a4390564eca44ec89d2b6123e60698b30913b04cca534841845e0e5c0ff90c1209120fe6da8ba28fbf430451246d78ea621421e5c6e10a2e02020dbc1c721a506be0db88c918423acc60988bf184e1d9c43f8a1d1d6606dc46488bf119a3f345d18b8b0d2e304c43f8c2718421d9c38286ad13e2432436381f3035e212c2079696835f2e2c6108bdf061e309c3b3870516a62b4c58b8a7514f2366c47a8ab90fe633b43da857d008a27944f3890f120a06bc21584c7073a410a0dbcb8b1d66304c35683cb174620ac5dc822f036e20a43378a5f067a21045b89471132a272c318905c8cdf3a2421b91931de6102c9628631163906de0db872118423acc60983cb17460e3c73d8c27171620ac5dc822f17be43741ce951b03e620fc32191b6879f068c00b43cb86920f3c0db8721071e027c4158bb918423acc6098b8b184e4f343ef41b7808e290c1e58ba3036e0fbc33786d70fbf309c1a48eb3290d19be0999421071d06de3378c27026622fc1c79673013e06da337c8450cde048c86e466f94be2ee45c583490cde59cc60993cd18421b5e3908e148cdf21fc466810a8a8f0e5cb00950b190910563a5874f0b7215ba1e7c123104e2e8c75981b7904e19147e640478c8a18c402340859e7a1f7a023c829105602140db85d10bae210c0918827079e0e3c86e8047236a46a48d787df23921d242c28546879f048c4139435105220ac4218393079e4ca49738bb3170a2fdc5f480df22da08bc7bb43cf8f62209c0919435105606dc2e183cf17a22df49c5830f0e1210521e7c123104e50d441481b70b860f3c5ee8b8917da0c3c38481d6879f048c414882b010a06dc2e885d710860e4c1e7801d07b646a40918827286a3acc3238f412d8a5b3403486671d2e178406f8a811cce264c6c7833d0c0e297c29085470a1616149c8809d14925a721e7c827024650d4414882b1d663d04b6295e31d2e45341bac07d1701075e1ba87f0810b048c04281d710860f3cb2187530726209c41a8829008e3acc32294351e064a34b628f412bc6328419a8f1308de42bc03e8a730cde00d41b88601167e4ce2283c405093e12740084085809606dc2e885d710860e4c0919671105620a436b85470a62141c759801b23461d4c413808500d20b0c7988645286a1e6c7a08ad9208a297c86e90552bc622748f546d7a346209c28888f90fb21b5c134970b280d23e632285d10bae3acc3cd94070c6215bc56c41b798fa048c0eb8843079e590c4138645286a3c0c75996c5251a3bdc1f793b32bc601f42378d471701049641491ca82473ca439088c91086177409285ef024623e2092c8c90e4220a479488430bba209c2888519036e24e4092863125a21aac7aa908b8116021c34a4f55a69a16cc2b796390fc21fec15e874e836f06dc04585bd26993ca62ee88c90e4231f602588291ea9136e19a8948871f) (q (ReplayFast.packedGroup 6 0x1d8c38e89cb0bc220b43464e159a32107436b4d4b8dae3b9a692c84505564224a6792d30e2a315c5ff8d17180a047468c841d0dae352a08ec87f083a21141a483ef03e622cc1d8839b07663a0c7a78b650656085c24b8da3023a34da62bc2ab21122114a6792d310fe1c5468c841d0692225c60788510ea6315c6928c171c171f2c3a58a990e32470a692c2ab005642243978897066e349262bc2ab005642243978897066e315c6928c169bd332cc5f54d25968a32ce2f090ac98af346420e82ab0056422442887530e2a225c6078845299e4b4c62b87cb0d0e1d242dbc5b70b0a1b82397cbf9112e2fc238ec9a31fb21cbc38e471580560aac68c841d0e2a2fe451b8bf0947f118c128c2512c011c5638a86bf1392346420e9089147e225c4288753013a1f2c3a4854d25d244045a24c5793461f2c3a4802b0556118c9b296010ad2158413d8414947f346420e8851108a0aac84494cf0e2a345c602963516fe21fc35f8753013a1f2c45fc72523851c767c583fe8e2b0aac68c841d108a4e5442642ab904e0aaa2adc2b92696156a155c71d0e2a0aac19b8c13105241747b248a78e46382c421471d85560e3a38ac2ab1a32107441381af0e3a59b443f884c85573acc51f8d17083a0cdc38a835b017a18c441582ab10ba268c68c88450bde5b1423c88512c021d4c04e827b117d1c5641582ab10ba346442283491d665b141cc93291106315a155ca3f1a4a345c46482ab114e2f5438a8843072633240f98cb2914f28fc69282ab066e1ab44e58829179e17843188bd0855728fc3ba89a31a2e107419b834910563bc4b358c3b199207cc31882ab15e232cc5f98fd716063bec71b8479114e5802659c7150c8e32ca453cd1710563bc4b358c3b06b602940b081f503e63eec68c906d11ca25b442887530ec6356416e82e106fa265c540886b1ed218c445342ab9a2e107419b8c3b06b633247dd8775134634645ba8b5715c62df471b8479017e3f5cb0082ab03b63e2c46f894d10a21dc41024c3b869230ec5ba839916ad28fe6928d17083a28fc6f48bd31d662ffc70a88b320ce2dfc391882b246258b270ac1ff1de22dfa6f4cd19083a22144264dbd87324fb478d4a3f90ba346420e8845288221323bac77516961b0c51f8b2f1a4b346492b4a3f8eea2d2c68b8d25147e33247788b1f03fe365e7598b3e9a4b1dd45a58b472112346e44186c2947f20ac593966b07322c6a3bacd17083a0cdc3ba80bd06b60eb4597908910fe220444b889516a62cec51f8b468eeb346420e86d700a20134036806f009e01ac3ba96bf1a32107419b8d1b166e28dc59d8d2507360eb41d98b27165e2c6c0f48b331b1317847b24d25883a346451b8b3b1a2e0144026806d00de013c03587752d7e58d458f8daf1cea2cbcba68b469a37346420e86171a351dd668c841d0eea346ea298aa99102213251bc89710991dd63ba85e1166634646da8881105a2d4a3bacd19083a214419b89cb0d7e2b5c0288a93009e268c68b8d19083a36d46d7887f1102225c44a8b2f16a62cec5a38a3f1992077c7eb90ad0eea28dc4b48d2511bd28fe1d8839b07662c7c5938b1b0656125cb4346c3904e2d4a2adc6c31551154e279902e871f00ac1c78c13035e20ac5dc8a3f184218ec97d8631184e1d9c2ad95d3174636244c98a490a1617bc05e85531a353626015838f182628fc61081af0ab6574c5d1863b184e1d9c3188c0925f620ac539923d1a372f7c192904717be06bc2f88c798e4e0124315808b2a19156e01586310ab528fe4158631147d2ca628892110bdd28fe01581af18121c8c4148bef0b6a2ca21c7c02b147e0e3c31d8c26947f00ac03f8d1b035d0e3e6cb802b147e31e41c792fb285a085cb484c79805630844228c79184a11549aa8c4528d2297410b8d19143e5a4251fc02b1842211463c81af1716309422a935515f251a452e8d1918fe287c60d96912e6e07cc10d82cb147e36226cbd67525f5346e38e807e98f300ac6cb942d18f23094ab0838e98f34bec0158c791746327441a807f2d52346cb634d97805631e45d18c9d2bd25a4264ec1af17160ec46124c79872600ac6f48dbd0436086463c81af00fe32746cb91a31cc936f66de836a9bd300ac6f48c252cfe06ba6f4c17d106a37a410d80690b2a164403f86d89bd30e4c1b18dbda3465a426cbcc9d236a468c99e92df2d21346e368883500560ec45c592fb0c7a18c410b8cb308a92c760fc86ca9223106ca8f483f9046188222acc21288e05ac22a8e73107d214e2178852907f30943868c090c263dd45b89373106251e222acc2702d6511c6128c211812304c22a875328ce34545c5883f1a8a311430983b116e24dcc5d1483f8ea635e403f851d0dc234546138a731eea369c32880670b0e20fc10988dc907f20fc474d1b90439237661f85ef1b4e012c04080690a562c723d0c335207d1156609851d184e511c6108455109229cc6a28da70ca216546128c09188a184c5b88c3f174657d436c44559826169431c84548b4b01fc6bc44558a3a50b43d0840d80fe5b1a1a9cce30fe505aea238c2102d6309c6128c090c262dc41a98c1308aa14642068e75072614168b792f0881b10345ef445597be30fc206cba32a4e346a1a9cbdf0a3a30fc5d19527060f1c1c6cb416b82d60c1c9918c12860f05ac46c9447184a) (ReplayFast.packedGroup 6 0x1d3a437c8a3255e3504b2e47d7a35a0c4239acc2728a24a8238ac11d07622d4236bcfeb045235ac2d485268d53071c3548d85280916ee1e9959c8b4b0f4465c438fa85a16920efc84d109210ac3b8890a83bb0c9403441af835e0e3c9a38c130d5a20a45f79519184e30843b381dd27f62f7c0ef882b17720cd4a1a8c551f9629ca0efc1af2a32309c0ee93fb17be1c9c5d183d9105620a442191392cfe2ee45f788c918261ab461087670e024b448548215179a48e40ef8b7118c637521c7c1dd035e232445341df943229b4364884b03e6103c9dd41dd835e07749a38c1283bb06bca8c81df18421c04356882918122b4c58b8c2728821d9c1c78bfd20ba3d6c55c8ac924e629bc278902b03ba20ac4e689f7177113fe1f180d3125a574c1afc5ef02fe50ba0efcc0909fe06bc3918829105616d208ecd17083a0cdc08e81df06be0aac6128b8b2c6a304c64e873486bf047415586d70b760d7a36bc11d0556346420e884527ba21322ddc11d03be153c610841d1a321b5cba6435fa32e42220efcd19055604740ef91971b6907a633f801083bf0474155884503be4d5484441df9a320aac42281df278636d20efc35f03d2077c2dd468f8ef65a420efc2ab083a34640ef81f303fe303c34788508b77346420e82ab03d221445c387532e990d7e68c841d15520aacb1082ab03be07fc38b8c0e83d3346420e8aa883bf04741558d17083a211419b834907de22cc1af8393017a077c844887f232e4f740f487d70b762db41cc83af176a2e1c19587190e2a3b9c3c892d08b771f5c08e82ab066e107468b88b306be02f40ef908903d221149ee919710fe0e4c0e7886f170e04a41cb8bb526ea03c400885d5270616ec28e87170a8521be422811d055642249ee9197039e1f5c19b841d1a2e22cc1af80bd03be21fc1c9832b0e3234dc4378a3f1ac2236c9684a3f839e2a3c69b47d7823a0aac19b841d1a2e22cc1af80bd03be42240f4884527ba465c43f839307de1f5c5da839707322e1c5b6832b039e13a49538a3f151f069c9a04a3f96da073c19584e91ac249745b647d7866e0aac08e841d1a2e22cc1af80bd03be42240f48c0f108a4f748cb887f072634646ab87d7170e0ebc5b681cf26ea04a407880110baa28fc37f91e310a2305c3a98d852dc928fe155811d1a2e0cdc20e835f017a211484493dd232e22cc0ef81e9181e1f5c5c383af16da21fc1c996eb10df1dd4ace47d7823a0aac19b841d1a2e22cc1af80bd03be422442293dd232e21fc1c98d1906920fbc19587d71a961c5619584930e2a5d323ebcd570dfe1ab471d41e9908a4f748cb887f07260d241d883b311023a0ca2a8b71065607a42af959d09261dd403f871920ba3d946094775a3463b9a35ec34907623a0c1cd8bad174e4c2c6c5455f8656233cb4340fb81f602ea0efc41d0556346408e884503bd153e08e82ab1a32107442287e303bf4d54426411d8556047468c841d152e2114254884c823b0aac075811d1346346420e8845066e0fbc0ef882d10de305c4178bb507322db42a793650faa28fa2a7c39311760d240e784e9159a13920efc82d01d60aac0158bf917d6178419b89cb0d5a303c68b841d0e6903ae08e88bb152e00ac3ba89c91346345c68c841d066e1af40758fbb19921f5c341855f105e20b45478bf717662fa47eb85e11396077c3568c0d0a9e1f5443e8a3f8dae28fa2a7cbf70bc22c2c0f988510ea60ae43708d350b0a1d3c13d83fb07fe4df47c586650a9e187a547c8952111157e20e8d19152e1af4422855e8faf107468c8a970d7a21143eb855f8abe21323ebc4990116345c20e83371a32047454b80eb06b622ec01587d7105a315c84480bd112a2fdc5f485e113961ab460681cf25a217bc51c8a8e98af2a5c844889526a103ae1cd80eb112a213235ec41d1a32214454b841d1a323afc5638b0b00562fdc19b87750ec61af44e585e10e3b20b45f446bd8d7a1d9438e4b21905a2f3a54bc1f521111ffe62b8b0e8e2b138c9c2814483eb38540fa42518d5a2f920fac02b05560cdc0fa8715105a094238ac7ff105a1c523ffc1f5066e42b238ac8990e2a07d401582ab1c1604743e887d30022071c45b86830056345c68c841d105e456c1cd8a970e561aac3ff86db1641382e6f485e1179d31465878acb18a137a65fc889917a1315e44c8af28e2b07d408e82ab066e20b462b973b116e21f438a93da9a4b1c5c36d4c57805621bc44c8bd119662f3a437c02b04a337a45fc41f5823a0aac20e833703ea21bc3e58c5717b620bc15589a3176a11941284c57916e1f2c41689a30e92153401589c911322f445e785e10e9609ec1fd846310fa194c30f486f982e22645eb41f59a3210740fa886f16430274428486f823a22dc4d187cb147e5ce4b5d41f5823a22dc1558d17083a0d240fa81f31166382c45b8c1710de0ecc0e78b6890df0d2460b83b107360ecc7418bb116d2125c69b41f5823a22dc0fa849b093200443418715a98e17542dbc4d30d5507d608e88b703ea30a4343887d0fa221bc36d88b7038e42320fad73b023b00ac15589a31a2e107442283370e2a422496994cf18ae30145ff811d1c2a07d460087cb0e921d2c13d83fb08c616dc34341f59a2e107419b82ab18ae30146928b7f076233240fa8b212112211455d8aff00561cbc3ba8d1910a2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cbc51d8b230e064bdc59f8d21168d19de0e783c70e3e012476f96670a3605f4034455f90622ccc2af8047163e43a43088b3b16361c7cb3392d08abf013c028806b00da01bc02696bf21d22cec33b855f168e21ec54b8a3f8c8a2d3a2afc047163e157c51f4677809e0144035806d00de0134b5f90e9167628ec59180f9008e2c7c231848b092e124c5958b530e061ab456b8b470baa19dc52e8cc7169e315c2df80308cef175408e8f7d169e315c33d86771666178459b4c57a706315c58d4ad791123bd254bc0f9012a025c3838c430ece0d4a549c3c12cf128ee51d8a3f963618448684a3b808e2c7c4188b330c1a21bc59d40f981f22cec51d8b2f074243ba51dc0f9167628ec591839b21dd28ee07c8a3f1675270e467832b14ba296c68c8ce910ca218c2318cef2d7a138c0e3840f1b0a212c8ce88db8e3235da43dc889193903e60238b1f01f22cbc1dc83ad16362c8c437d2390d1f085496840f9808e2c7c07c8b2707360e9c5918f7f163503e607c8b33008e2c7c3478b1b00923862347c047163e0ecc59186798c86474207cc393008e2c7c3088b1b1efe01240e78e99164604bc1cd80d1164e03c407c867925a24e7c2e88ff28cf302d411d82570c8601a212bc325297503e628c851100d202d4048c325047652ea023c047169602441d883a5076e0eec5918b27165e2c6c07c8b330c1a2cec547922a83eb36b45a741d7812a025c3d887f081f3011c5a58091074a43d2048c0910cf22c6a048c0950122011c5a5870b03ae07d407c8b4f198e298c694825f045e2c9c86881d7008e2d2c0fa80f9169e22043858cc714b633a412b88670cce197c4374257812a02440238b4b0e16075c0fa80f9169e331c5318d2904be095c379822f164e089453388f514b627cc44088db03e6118c430868f10622cbc59983c90722036430385e10c1a21ba12bc04716961c2c0eb81f501f22d3c4408a9504ae1834333886f967618c459b468facba0dcc207887b164519e60238b4b0c22095e0eb804716961c2c0fa80f9169e331c04a809114c634a412f822f1f5d07d60eb804716961c2c1248b4711121ec48408a471a8a51ca07cc0f9164607d469f8b3a83eb075c0238b4b0e16222c0fa8d29244907d60eb80471696222c07c8b230e160254048825f207208bc0f98b2703ea2cbc12b8a97088627044de8b2b1a8a33a423483f5186a45cc59f8b370d1e2d0a12bc0950122011c5a5870b04be08bc593903903e6095a0fac44d27bd03e60238b4b0e1609241a481f514c634a474680f8840f43a459d41f5808e2d2c1a481d700d601b4027806f009a01443858249107222344458b2f1676366404f91a1166e2b0c59583371e1e2c9c0fa8a6901f107d64b090ad0bc243420ebc0471696270c591886f165e0edc5a981d7168e07d45a7870b040e20e44528b3b105e46845938b2b0cf2353c6cf49c396a6075c5a381f526d62d3a437c1f5169e075c244cdad168d07d65a9804713862c6c0238b4b14762c8c1d8848911322cbc0eb8b4716a601ac036870b15ae2a4c43783c9164e08bc19a867912c2257c0fa8cc318c6486c1be8487105a26cc599899b2e4d28ee0238b4b091222645978b5313862c6c1e9886e93872d2c30889b9905a2cca437c04716962d4c0eb8b47091221fc44c8b2f112e2cec3bcc1cf213a1a0ca354489808e2d2c5a9870b040e1de441c420796a6011c5a5877914c634a45a9804716961c2c04a809104be08bc24441d783ae2d3c5a980471696081c3bcc3a50911081e0238b4b112a1c2c04a8091188a298c4178d2919bd075e3228b53008e2d2c3858b3b1142075c597820716460ec46228a631a5219e4244c82f164d081e0238a3f1695075e0238b4b16762284422870b012a02441db81d70912097c1038cb88913011c5a583b70fc609246948a6328e5081e591804716960edc59d88a1108a013c028870b012a024404b825f207208a40f98489040e254451d8779152e270c6cd87f119e2234a3bccb3b008e095c5a54489808e2d2c1db886f081e095e1b183c32c31075e0238b4b076e01ac036804f00a21c2c04a8093012e4bdc5318a6711b6366c69488f503fe1fc446986792cba13143d484110ef212244dc8a3c808f1b0c0238b3b04ae2d3c0998b47111e075c6cb4d378cb2563a0ebc257169e04cc5a387b10e1242045238e1f0d5a38ac801404784ae2d3c1248047212a209c5a98257169e18ec59b806b00da013c037804d00a25afc3568133168e1ec43848095012e075c2f08891165e20ac04f8b2715863bbc3aa964d1645095e12b8b47104e2d4c69ac07d1b2d337e12f8cb9845e2c9a4b1c7b103ad0dce213965c84af095c597837312c519e604a8091072e19e24b1cb2300d601b4027806f009a01444158b27072e08bcb35882916362ccc06f921b1d66265486096be86e7095cb7c8b2e84af095c1ce900284af2aa412b961710562c9c23786c284af2aa404a8091138226f44b18ce919721c1459f882716a60dcc41581f3164e08bc12b437380d601b4027806f009a01449388ac310560dcc5934cb992c60254048825f045e400a64ec82f16a5315e3098b518c8a2cea566c895114622845a78b2f14d22cea554c8870d852a5e207844d2cba2cba547c643267928fe30993731635236e46d883893ef0ec444083f491b7337c81c48a78b0e) (ReplayFast.packedGroup 6 0x2c0c6b58a2b191e260c53186070ca621bc3948ae30bba19149c18b1315e61ffc90140978c22310456f40958e3e2c2c37f8ae3076214743068aff0c8e1b8401c879714f62c4c583889526fe3932049c6ff03e6024c61f8ae681272b8c585803700660ec412e895f1a52318c5318e331c3620bc58b408f867e5a7a037c4a5080a101c0a1806b0f1232043a4406d8dfe1b64615406b853e0a5c0a681430ac601a2028c0870112141ca89404f918a3e0a026c9491afd011e0238b370c62023c035806d1665011e047806b166601b40268b4b104e2d4c0378047163e01445a38ef12c6e2cbc41583d9009d01460268051169501be0268b4b008e2c7c37f872300dd023e58d804d16961b0c0268b4b008e2c7c0478093012a2d1c77888c9165e20ac27f804f964e013c5914095811e2d3c0268d351695024e049804d1696011c58f83e31086590437f806f80de2d1a049d453009a2d2c0238b1f011e2d3c0498ef11a6a2d1a049c04d1696011c58f8b372ba62c8ca298b2f2006013e0478b4f084e013c049839508de476a047c08f0c762cda047c04d169604cc5a3805180a22d4c03787011b2d01be0358b33009e025404b896280db183c59d406b809a3dca027c04d1696013c5a78133168e01445a9888f16a1014602688271695013e0268b4b008e2c7c5548b2f1a363bc45a3404d809e0144035806d00de01341a996bf0e0603e40478b47112a2d3c4508b50811f03e40478b2f114a226459d8b4f23421222047c0f9011e2d4c44081f4811f075c0478b3a83af21fc0238b3f163d03e60eb822501f2013c028806b00da01bc026883914c6323c1c38ac31bb603e441c8a5d14b6318c1c3845914ce23d43728b2f1972118c0eb80f92cba103c10382f308091b965a9849118ad1166027805100d601b4037804d06a65afc56186af03ae08941038b2701f22cac19e924f13962d4ca2985e113710e1e07c883914b6318c0eb8225040e2c9c1c38b2b249e1b921c3c387165e013c028806b00da01bc02683532d7e03e40eb822527021e9c10382f308b22d1c41c8a5b18c62c9c0238b1f0fe6118ca58837d1e760cd421d8b23081605bca3b47f3809e0144035806d00de01341a996bf01f2075c11293810f4e081c7a895b5048d0e1e07c81d7044a081c179883914ce23d452d8c63164e3654b2e8cb9070e2caa22cc0f9009e0144035806d00de01341a996bf1072298c6cd8095012e1fcc3a987551686013c028806b00da01bc02683532d7e338c3d381d7040e34821a9c1d7040e03e46788b47159a0d4c3838459168631145318d9b21021e9c690c2f30e9511666788b470e0e2b340eb8225012a025c3d4916908b10d4e3a98cf1168e2b3407c8095012e1c1c1a98c4499e3011c58f8ce58e324af2047c8a5112e023a671c0f90e1a310c6719080993b1c343aa90da967f1c942ee8cd500625d341958a438fa200448d196b48b070cac67241d783ae12242c186e596a6514c595882d166617843728b2f0056081c593833d01f2011c58f8c9d1072297485689cb16861ab459f871f2cf6290c59180eb169d327637f8cf08dcb081c593833d01f21194b0b89c1132e35146ca88390dca252a2c1c1d7165612240238b1f040e2c9c23c8c9d168e1c9407c806f00da01ac028804d009e2a5cb5f8703197220e45978a5d14b60cac6d68ce9169e422462c917316461e9c5a1858323a112fe38c967a891321fc035806d009e01bc0268051040e2c9c595833d01f2011c58f809509122d4ca29882d16661784306861116762c6c0248a9710de5afc59186ad104a28fc5978465097d28fe02483dd039e3a648e981a725a20c943ad4489911a22044448b2f09122d3a51dc7a70061075e0eb8463008e2c7c037806d00d60144026804f14762cbc51f8b3b114a2a5c65c87032d7d28fe0238b1f00de01b40358051009a013c54b96bf0e0632e444c8a3e9973081c59380f9197128ee0eb8207106a011c58f848d091e12440088b53106628ec64e8b470656348459d867b0baa3cdc9c1864323a22a5c90f87252e9a03f4b6c82709a43011c58f832b0c262c6c672c3dd24b9075e07c8047163e025404981d718ae28ec64e8b471a42270454084c522e62cbc5a18dad169e32b43d380312e86339459d4d21808e2c7c62b8a3b193a2d1c39280f91a8a20e4678c703257a2cfa64ec0f9012a025c64e4cef9a8a386a672cd07166d337e21e929d10b532e6a428d412c2d32763d8870719ca31120ebc207164e315c2378b2f01f2011c58f806f00da01ac028804d009e2a5cb5f8c9d169e0dcc6d68b472892310c3868a631b36075a64ec04f00a201ac036806f009a011c58f8a972d7e081c5938c5708de2cbc64e8b3b0c262c6c1ee807d22422d1a64ec04f00a201ac036806f009a011c58f8a972d7e081c5938c5708de2cbc03e8b47253a5d3262bc207164e03e40238b1f00de01b40358051009a013c5a99453105a2ccc30686110bc22cec58d886f16460cd454b96bf0e061ab43228b4f223a272c5a38a5d261620e444c8b2e952f1c7c95e4a3b911622044448b3b169e46845a3487b880e051e0a380688b1f161c98d455f87ba163a1b9c8c7253a4792103c2070abe2cbc4468c9c840f081c2af8b2f14762c8c07c887b14ce23d41b98a3e90f703e441c86ff008e2c7c4188b330c222c6c02482070abe)) (q (ReplayFast.packedGroup 6 0x2ebc3568827035e1fcc5d68885105250e45d48bab22b6025c79c874902ba1d4c920927314da33a44e38d6705ce18841fc80af031a3d8a04bc003008e20ac3f98bad175620a48ad872917663acc18187cd0b2e2ebc41381af110a50e45d48aa70a9a15a42b0861f159227244c2877114fe29dc6b3884d08c64f042078a5f2dee025c43d47f39d661fcc41587291766409418147f390561ca45d988c910521fcc7c785dd0e36204418188130f9a59ba3f9c82b0e52397a3bcc78f263d1ca6422882b104e06bc3f18eb3296d1c6eb76966b02451c4e2df86948dfb2e4c5bd8bcf17da57945d446e597322ebcb788bd51702347c60846c383da229c679454182ee340227fd1b90b0e33ca244cbc917b62e1cb178bb488b354045e443878e4a150a1a9cc251792303c5da86ad1edd0d166158c1d181e2e1c6128bb50f6208bc23c92ce85d722e484e40ab808e000c4d1833d18b23c6c23c8fab2212064c2d58f7900f202b40558971139638dc20082ad20c907a645c802b07a610dc686849103d23b640e18019002e031c1b2426b85d63fc20f4c4372c61075e41a83f52741062e5bd871317d102561fd840102c6062a049c44d242500e645d8778806f150435540358ea615343a640338cf607a2003c4432455000e0018af710522c3c0018af708b200dc01a809315d6001c585826b012a28b41cd83a1074e26745738af315be4a4cab88aee800f024c575803315be0e9c1a28aff06a62c0c01c8ae30e161c5c0034039874e0d4c6728b02800f0d4c5818007006e00d401c81d71a921be45838821107a0e04589899d14ce331a1a9c03700721c0c6b581d7945a323c4ce8a6303ad00ce0498aeb00662bfc1a2839b07420e945738af31efe2b8a1a2c88b006e00e46ee8aed160500ce0498aeb000e00dc01a80390bba00cc37f870b0e062b8c581804906a60e1c1c18999132e323c5408d49160e1dec41e8813068a2c4a1c3c46308de4c2c579435395d60e4c1cd91b315cd00ce0038037006a00cc4cc8a6325262bbc0eb839307360e841d28ae715e62b8c21b8cce83af00d401b8cc724362c4c69f8ae68067001c01b8033007234a46478d491ad61bec5838b030f4e1dec40c881306021c6457183a504bd02564448094812f1f347a8400780062bdc01b8035000e2c3c0eb8ae706a613fc2448b03070e22ec58b826b012e28b44ce86c315c6177c577929320d51b0e1d2906a870f2bfc1a981d715ce001c1c38b0e89130d4c0eb8ae7000e2c3c24484ff06a6231c45d8b1300fa2c5a27fc35303ae2b9c0038b0f1616233c244caff070f184c9b98ade86a7001c5878af310fe000c57b8037006a00e41c38ddd16060d4c52d8c6301262bac8f9846f08b320b458b438795e62c3c1d0906a86a7001c587887f1621075e0038b0f00062bdc0eb839b20d509ae01b80390e0e555a0ebc00315ee075c52d8c63106238ca0ebc039006e001c587887f1bba2c445814097800e2c3c43f8095806e00e438387b1213e3112049c003212501c663a829f2ad1001e831800380062c5c4138097161e1c1c3818b0b1606001c3c8860d25a22bfa003c0970e062c0c0498d78800b41e410b8e068007025c04a8afb0bc200dc01a80390cce181c4fc8c8f1a922c1c0018b0f0e0e1c0c5858f871605000e01c8037012a2bec2f080350cce181c4fc8c8f1a92363c54089f5139234640388007000a000c54681d715fe03e458581331626221430f862104d6212442687730ee2058c855426b812a2bec2f080350072199c3038d8f150227e464781d715fe03e45858133162600dc6a489f51392346454682ba83af00e401b809515f6178401a86670c0e27e4647826b03ae1bf2135c097012617c43d387b1161623247598b030e0a2b8c2ee96ed1d5e210c135881a83af1ab41a94097812a2bec2f08037006a00e40eb8b0f012e181c4fc8c8f1ad60d4e7598b028577011c4428849109a187c31082bb0af6058c8c841d783ae0d4c57f8897114222945898b0b1b5a2bca1a9c1d706a62c5c4408ad086a72b440eb887f106a22543ff8b0b040e184456f4207839e51ac2ee86832d664b440fac4991471075e04a8afb0bc2024c01a80390c1a184457f8adf03ae28945158c8f1306298c3038667162e07d458186ad040e19145898d1910720e4c42589cb081e0d2c4968ae6840f2b443a98b030ece072c58587cb0bba22dc40941f581264af20ebc093006e00e46b592bd1605025604a8b0f0c62183457f40958c6200ac58b809315fe197c04a8d8f150203e458581d70c1e2b7a0ebc82b15d648c46f98af281f31ec407c409580562c5c57f865f006a00e430388230c1e2b7c4158aeb012a59ac31d8b0b1d662c4c03e8b02812b2c5c01b803515e622746c8846f2aa5024e0498b0f012a1c8458540978cce209c0d74095807200dc37f8097160635ac515898301262c3c01a8827162e01f4589863b012903e64478862812f024c38d8b0e812b2bec2f086670c0d024e37f85f1006e00d401c883500fe2bec2f0809715ce18343088aff15be024c5818d6b1456323c4c18a630c0e194c3338b17012a1774322872527062c4c3ff941c812b20d4585872925ee2bcc0e788bb07ba28fc96883251b65024e3088adf012e2b9c38b871f0a3a024c04a4097906a01fc57d85e10dfe00dc01a80390c1a184457f8adf012e) (ReplayFast.packedGroup 6 0x20ac18d8f05293a0e0c5f18be516c22dec86284dd23fd0e0e41482ab055e0fc441381af00ca3acc63e80970c760d9c18d949d07062d945b38b570cbe47fc93e84dd8f4e5d0c52f43f185ea3ab21c1c06501be20a441381af1d660aac1578c7d012e18ec1b3882b06363c14a4e846f0c1e2ffc5bf92e523fe0e0c3d389952e863464b124367ac2259a47a0431b9052025c157863b0556209c39383d91086235c31e92fb2bbe3b5cb8494dd042a55a41608367100631b42f69090855f18ec15782ab10523acc413831b2c22235c7a08e4b2cd10c6e4158829104e3acc15582af06361c9c2da949d23ba0fc45e993a5179d0fc60328827035e20a41f88be300262d921f8c42700ca209c0d7846f1d6620a41f88b61037a476a1f8c0470006109c23783351be6197c3078a8114fe3a9454d8b671316265c68c87710ee61bbc765969b1b710c6e3938b93172e4a342da964a855f0aac7598827035e20ac31d86e5055e557403e901e855f20a497d8097104e18ec0858a5f052e18f415581af10563b5cb7b8569220e31b43d38d85208a18a431682452712103cadc94cb2b06118c05d80c9241e5272155c097297a0aac31d8eb3104e0abc0858a5f263a5c34af0848d002215ac2318065035e18f497d95df185a4e4494687a70ea657cc60887f717110abe155863b105252f404b8eb300ca209c0d7882b1de24afc7a096110cbe4bec1928c792ba2037c6de8a5f263a5c34af08463091a3b840088997185a2a043d38868855752f48e88827035e18ec4148eb307aa44ec7a096110cbe31f4ae8809710560abc52f82ab27fe30447ff8c1e8557019441381af05562a044cb905107460c0e5c0807d17090abe1ea913b1d6610dc7448ef323264bec2f6840b059a083ca9c81528557209c0d7865f105220aca06952d14b2118c74487a723261e7204bc097055e5be415788291d660aac04e92fb00ca209c0d7882b06360f64b8494dd081e213c5368ce9060638d218dc09d1a4e567c9ce82f524f637ccab242af90523acc15580970e4218ec41381af10560abc2da966b013a212437e8a6d19d2567c32f927a855f025c39092fb00c6019c41382af0652232c778804b0216297c98e970d03a60c6c00885d3291e206a157c8291d660aac04e80970e4236340328827035e20ac4248a7314da264c674959f0ca64e7415785ef0a161b1c38282f508de219456e83039002413a17acbd31c822f3a157d2fb00c62ca4875862f24ea0bfc2f685ad0a850aae04b87210c7620a47598065104e06bc41593b7182251444318a7f02862e848608b890b6a52720a1cc7d2939025e75984dd104e06bc414863b1d6658447a0865f28362c9472e40659056025c5db863b104e06bc4158097176e04cc5d982af1056025c5db82ab1056025c5db813310522ea441381af1756199c0328a5f2a5a29fc4e4915b0d2e41ec75983f1171a20ac04b8bb7026620a4080d32f0201019617a8827035e20ac4148ba9012e2edc09981430c762eac0418b8d02ba01940318303175a456c75983f197662a9c5d7883b008e000c35687b12a062a0454189931c3e252c80b8d9b063a53b419d8ff718d50c0e09992052842336c3cf42f59056025c5db814302662ecc41381af111e192c5d641439056025c5db8827035e04cc5d98143055f223c155c6451759050e001882b012e2edc0418b8d07de04cc5d9882917522a9c41381af0c762eac8ad81430cce540c53f8a3105562ec47c8855906760ce447288e112da25641578eb1174e3acc5d88bb32a062a0c3d88baf2d56406438793c5046d0abe5d987b10ea61e5cb73883b196e3aa2155c82b012e2edc155965f0c9a01a2155c82b012e2edc0998bb3104e06bc414854d0c76050e5d48bab22b6199c9ad9502812f20ac4148ba9104e06bc3948bb30fe62eb4a1c88851d662ebc18186ad012e0aac5d5915b028615342c2861f140a27244c2894b14fe29dc6b38a59109a0fc43d38a5f2dee369c64a4143808e20ac3f98bad05562eac414915b012e3acc5d786ad0e522ecc1818827035e2214a1c8ba9154e0abc52f8569052e0a74008818102863ce403487a70aea29647308a8114fe252c68c89c9109218843b980af02c64d8a0a1c09710561ca45d98eb306060abc52f8569053a004414f82970fe62eb441381af110a050c3a1884d081e101c17a8ba7084e463c5c6474390561fcc5d682ab175620a48ad8827035e22145368ce9138e05fc89645698e9e1d4476b87432b863612157c82b0fe62eb4759872917660c0c41381af110a20a4a1c927d174e3bc408582af1d9a3b5c3a742af904e06bc08591931d9a0f5479c83630f4e5052155c82b1d661ca45d98303104e06bc3f98bad110a21144148ba9055e0aac3d38a5914fe34642b4874f25f6213414b91c514be232c757913b07aa042a2b4c82b0e522ecc759830305561d1c4148ba90f4e1fcc5d68827035e296453f8d19110a2114316884d081e102c52f91c5023a44ec1ea8b8c85570abc4158eb30e522ecc1818827035e1fcc5d68885105250e43a587490aca15b431e806920160afc160829714be0aac1b4810b1de235f2155ca5f035e2eb4442808101922e3408582ab1de226fc86a42af90563acc3948bb3055e0c0a04bc82b0e522ecc7598303012e18f4aef4097808e000c415872917663acc18187cd0b2e))) (q (q (ReplayFast.packedGroup 6 0x4c946c643d991820dd63268e0719f21e6442d4125940a29cc54086210c3e3c6c5014123a676265c37741098e860fc2013c6fd07e1004e75980270026048c94b810882471c8c1ec96368213048c0134013804e1c6c968802700263bc4194804b0e42177449c8e930b7a0492009c02725a20a9c083813300ca209c0d781090d5a432c6088bd500262d9a084c82b23ba4b440138827012e01940d7882902120f7c5c88b5f0cce178419a91d71296118c0cf8a051c8e4392084c133119204245ca8ba12296199c193928f0ea64a8a084c46f066a042406f938d16de221c8ea410988de23dc1ba41078266209c03281af10522f945f68b9316c20e640848bcf26be11bc1ed88f7084e041c8ed410980ca0e64356882902662fb441387e3035e12dc7788b7b045e07fc3828aeb02125c5c42385ca87bf009c04b8065105220ac5f98bd1172a59ac7788c3b271a2df411791ba87b72fb42c58b9286eb30445fd8ba10d5a178419a890d1b8d00de6088bfb17421ab42f0968e804f025c0328827035e20a441580371d661914a1a8f411616578c9a28a7f1a320dd41ef8027006e209c3229435035e20ac41480971d662c2c9a28a7f1a322a044cb95e31e82019496885ed07b657446ea8a5f0cde5c24aae43db8c860f6c282466f812e019441381af1056449c9479573013a33442c2939087bf009c01b88270c8a50d40d7882b1052025c7598b0b268a29fc68c8a81132e578c7a080650bde4b441ba80d32ba2375452f9709087e5574947809d052e46bca89437588de4a3419a925718222fec0a1c6ad23a9009e01b88270c8a50d40d7882b1052025c7598b0b268a2a0c6cd8a811c3e265c53f80652bc611bc7a0875325a20b341678375251a050c19a8ee11e26009c2a993291822166c4b14375835e578ca1a93bb251e55720a1d435035e4d1454089971326578c237928d1dc23c4c9948a49182100de759803707be191441381af02862e045c2807d1711050e01b83df0c8a0f54413928d072601944148f4107c2574406f814300ca0cd404b8827035e08bc1c08995132e43045408bf32a0630320a1c065066a209c0d78883045e050c1c04037904e191446681af10863acc01b866f160d00de4148827035e025c3228eb3161600dc6c68b25119a210c37f80651056563c5408e1f27f64fbc9d78e2b06e900de4668843161e00dc759866f8dfe191441381af1e5a209c3228097276220a47a085e1035e2c2c032822f04921ab4337885f0f624ca41d186f090bf3c44903466f80ca1914413822f049206bc42f8479240e297c512866f21824a32378c829104e3d0403291d72ab60cd458d8a5e806f2c3c46688430c8a025c0328827035e20a44158eb30c8600dc58086f1223e2fea378c54d1052209c0d780970c8a2c2c1248f41096e01942f086f1294a1ec4a5193290d5a2c5c1d18f6f0ee6297c5758b1b8cde4a32378c6451052209c7a085e1035e025c585935b10c500de11781af16163d0437f88cd0f4e512c43187131502265c70f92070dee1bec60886f12d9a073c01b96d48de3037c1d186f0962f15345644b13a63a138a587c645104e06bc9fd8b85171201f47598b8096173d043338b4d17ed2c1e7578883970a220c5c440978c62025a0a1c99521823cb204bc0970c76209c0d79441113a3bc4583966b02852c1e5c4888516fd050e41480970c76209ca20889d1de201940d7882b028622145f192e516ca037c1d18eb322762ffc1ea91bb172d050e414863b00ca2fb45b780df07460194414863b045e3acc0a18c1123762e820efd66b16c9023e7598bfe8007000c0474047808e077a581c04718a1156e023855a95ff011c8c849af8006011c4d74155808e055257dc0472c912bde0018047227d2bce023914495df000c0238e0895d7000c92d4ae78006011c7224ae38006011c6c14adf808e000c98c4ad1808e000c8294acd808e000cb3b4ac380064ea2560c003008e354a554c047000631ca2f1c003008e178a1fbc003008e0fda02cc04700b12a8602392008e8b011c0018744951b011c7344a2b8006011c83e41758006011c0ba49d3808e000c4e94a03808e4c9a4fcc0471405057e001804702bd040e023810293bb011c9c740e7808e039a4dcc0031bad266e0018f9291c7011c4714983808e3e5a4b1c0472d19257e0238003278110c602384309227000caa344038006011c2014619808e000c30c490f808e000c9be490b8006011c7c546b180061ac2484c003008e4052483c003008e44d2482c047000638c2476c047260923ae023912891cf000c55048e5808e404a470c0032335237e0018ac091af000c4cd48cb808e000c83f48a7808e34b244bc04724b11406023850090f7000c0238ece909f011c7b8483b8006011c8674811808e000c7d14803800643ca400c0031ec11ffe00180471ef1003e001800e8fef000c47347f3800623820f3c0470006079a3e6c003008e3efa3a3c00311c91d0e00188de8e53000c0238c4e8e1f000c02389128dfb011c001890e8dcb000c02388ec8c97000c023890880f3000c02380788c53011c47545b5808e242a02dc04700b515a6023890689bb011c48243f1808e36e21c1c0471d010d9e0018efc8637000c0238d50855f000c02389dc8557011c64640978c6220a415582af07e2209c0d780651d6631f404b863b06ce) (ReplayFast.packedGroup 6 0x209c0d7808f00ca2f746f98a81020e00da00ac133011e004c04b8065104e06bc00a8bf117a617840838123172d005604780830202077c0998013104e56c44148065035e20ac0838b91066a0d9c3f18eb3002a2f545bc81ff072e1c1442090c115860acc6c0410183be04cc00988270106023cad88065035e20a4415846f1be62a0453f8e1f1a32041c1478db102022a8c759801517322dccb568af2851f041c00988270106023cad880971ca22e52083c1df0106004c04b810683bf004c4148083293a077c0098827011e20a4041949d026656c404b8f5b00ca06bc5b18b5f16ca2a6c2f0846f1be629fc68c89c91d66188430f96cd16ce1534356963f145247f48ea927d109a29543a98771068210ac3a483f11b0a24bc0c0813e83bf04cc4138065012e004c047828f010656c44148f5b035e3acc0ef428f8c1e2fc20efc0df0bc2183c55d8bd317fe11bc6c8928f0d5a1d743b88773150229fc8ea8d8f1a32272419f83410c0e213430f85250a4610ac85541338026209c041808f2b62025c4148f5b00ca06bc5598be3179e2fb42378d9114fe2a145438d19142a23d40998b6103be0e7c0de8f330fc6131426185c306020acc2158eb30e422f9492080470ee21d4c4bf84dd102e279c3d385cd23fe56f2099c82901062fb44138097011e2f3c0098be31eb656c40d780651b2229fc68c8db11726041e4c780d306bd023e41380831052023c099966b011e041c0efc8290106209c099ceb31e81041e414808f020e5be45c94107811e20a45b0808317da209c0d7801317c622140328349073204cc68c95dd1d66041c7a04133904e06bc4148097011e004c5f1808317da22147ad8a7f10c61ec45f48ef1011e20a441381af012e020c5f6801317c622147ad8a7f10c61ec45f48be100ca42cc52f87a710ce118c74f8be70f3a0cd41a484b716f62a649388be503fe36042168ac2811f004c041808f180e04cc1a48827012e01940ef8b6f2cd651049ab8a81006f3acc01b41df8026020c3078c06811f209c0418013035e0a3c0479441110a077a047c133104e20a404b80131eb6019419a81af07aa17841478835011e0dc407280e307b20b9ca81837b0e1e23f49948ef100423acc032966b16ae2d9c84290c112c10f665408a7f129634644e48fd70d722124426861f0e8e10bc216857b0ad1023e0998827002601941ea8083011e0e5c1ec8b7f1de20f7a1ecc5e100ca0cd441381af2166297c1ec89cb12ea252c53f898514e644f21ecc5e1104e20a404b80131eb606bc1ec89f514fe1bb430343d98bc2209c04b882900263d6c03281af1a3227244268621081e04c489684071502118c4cb8d8f0de1023e09988271052025c0098f5b00ca0cd40d783d50bc20d2404790b314be0f6468c8d171392272c7658849109a5774a8b86210c3e15ec20783f1026244b42038a8108c61c6a1ecc99513ea29fc1c086070de62962047c133104e004c032833507aa1784041882b011e1afc356961113963bc44ca92e50701023e009808e851f04cc032839901be0f542f08335104e020c009882b0c1e3accb088bff1de21ab497289cb051d0f56041809717f6004c5f88827035e3acc5f9807d17ee59ac3078b62826704cc009808307aa0f64603860f07522dba1ecc8270106004cb7c83d90c1e0f7e759961087b3020c41383d5035e0ea475996cc875355c4069952925e10e568c9874a86631d1c387413380262e5c080966b2c95040641380831d664a32041c8271052025c0098f5b00ca06bc41581330202208419a833d14be020c5c98b9720b62e7444788631502387c3078b59066223041f092bf10861bfcaa8433180ca040419e8a5f01060cd44138829012e004c5cb8b93035e04cc5ce888f105600743938b950c1e2d6402483e31d665c6c5cc8087203208941984101872a04cc009882910563acc0804395905604cc1ec88271052025c0098f5b035e2274af68a8100ca0f7c4a583671d6609421b3c82b104e20a404b80131eb606bc44e95ed150201941ef894b06ce11bc3568eb317a90d9e41588271052025c0098f5b035e2274af68a8100ca0f7c4a58a8711ea265c4c58e6b0a0a2aec5cb8bd325961c6c77083950752038c48e915906ce39241ae8425018514164a588270026227441480971eb601940d788350cde14141b89309155d14164a589971316209c009889d1052025c7ad80650a0a1c6e6c789970d721adc3a180e30de35914303466f9d66432a282c505072e0e545bc86ad268e2f52282cee106fe038c28286ad190a2f549a38b788a0b24748ac83db01860d74642836687bf57b454388f5150a28545408997131629fc33783df0bc22f449c585f71b8d0f7e5598be317c22f3c5f48fd70bd211bc91a8dc7072a1ec411991590e861fdc49583db07e217246b18f33036a03a21edc4252e3d0f6609988271052025c0098f5b00ca06bc41588c107b60f6499283750a0a2c944358a8114fe264c4cb8e1f146239ac1ef8ab317c62f845f28da117ce223c7eb85e91d422ab493186ef8e862bd21efce6b164a207c1ef85e117ea1c043aa8f1d237e3f5465a466f972617845ca450591820dd4992813329e90f7eb7d8c0b07c2500c421872717010f661ed813307b24c9459243db9182019441381af08c611e466f8a5e87b3209c414809700263d6c0d7928307b2)) (q (ReplayFast.packedGroup 6 0x381a0aad20314c634a452e8d171aae0edc41a8b19020a02f40698b151b2607fc570906f06ba0d84410842502aa1da487d401b97c620d458c83cd00920a34392871f17d22f94450801b030252b40788e3d025a04ac112823b0386034c0648bcf162a13b41d693811bba1ecc3da80919052149a00dc2570bde095c146871f17ca2f8c3928be91142094437f8a9b00362f84124883515662c640698b1503e212dc0488bed0ece282c55c8e7514de29cc53a820103f20d344a58d9b278a239c2f385e912f61d0c18889cd2a7d024602483cd0c9a381c10480911a8d08265f48be1156613b400c82bd13f6579c1048be715ba355c51890ad149232f479385e903f21bba575c00f13a92b763d48a25148a39343f685210b863c320f8c0d3017a2f945f18be911422f840248ab3179e07541d692f7188e29745318d571a32345c4e48a311b36323c18e8a0b23122fb43268e0703e23ef427682bd14924f142cd852917ce08263c582088a531ea479396e71fee1fbc571902a857b2fa43a9875517ce0826a8785450a524aec702801083e30f3411d8209292a07c212bcbe3051a1c945f488a10e3e2f9454d801b106a2c6402483cd0a161464288806915b2034c0648b15047608241378257057a0b245e78cf3075a440c5f34ad9879a04ac79280911f790a3654d883516320a3411e4a9b906a2c640688179140508f602483cd0b9e004411e8a3900d2146418cc58d0a950a3641a8b1900920f34a5680f11c7a04b409592bd044a08ec0e180d317ca03245e79349162a14441d6828c803720d458c8049079a18f403f83190b9e006c0088a5581e2311a2e7c049079a173c03485af0a2228e411d8fbd2dbd28e613a82c504ed173e28c85cf0a950c6611e8277063252f4034401b906a01fc58c863d00920f3400d80111fce075200dc83516320f34024802b17de18f400d80f1038604ac5e784b30c7602f458a95e717da0eb47d24a03879a3b7a4e2cbf917a222344c7c82f17f90bb639282ec92c756d4b5d49398d5a07fc19a839706b229acb8b8d170ee62b0a0dbd4050baa176c0db8010925f019c194829719e65132442c8852265233647e870e91934b34432479f8f8e2192393c47f1a451c8e3bd87190e9216b440944af905a2f820e9c82d1162216c3a9973f03a61914248849708b22f2460b8c1d0f521ad40158bf91596023c5f585e1128e252c51a8a050e4d074e32288b1153a30140e98b9f07a61c8c5b641d391622a742ca81d3181e193c3cb41d3982e30743d486b50ea61afc38084af0f3e0b2451c882f176a23240e983dd170e342c2e548c98fba3ff443e48c1a88e0334a49489d8e1e256c11b488fa03a147c8e8488387463212421ccf927450a06140827d15bd20ae4ea902a90532764387482783564a02393c2af2dcd1a468738690800b1c7c783879700091c8e3078b448e43034c70388570dd91c6e3d889c48de708bc34546f180ce50a2376c3d726d91b8e1688e06878b0f145f4459981a6513a2bbcf330aee166426e84028da301e44bf83128d1747e471191048cdf004c611465581a60f0c59845718e3215c22bdd26d27c114e606a95d900d11416b1d86e08973019c968440d9162216c1f1c64d19f10f8628e8d1509710dbea838ba281071c1c041824f8d6a1ec4afd8863150229fc70f8a310dea168479340839a4e37d40418a352021020e383808307c20654387895b0f625b9c4248a7314ea387c6a28d9b1bb6331c3f7836f03c2093c11b43e18f625b3a041c6b50f620f845419143235a0b7c04194c287c31ec46cd8c8f0fde0b5c6ed43d58f62298c52d8d9b19d246b43f74133964a04ca17fc3e300210a3e1cd83350f8a1f1c5398a6d132e351467488390c2658cc37486e30c1a1c3c90d894b125202b4074410783f610b4637409784161692042cb670c222f9200dc02b010e05443188107010a006c147840d012e581c23181ab034e127ca4c92fb05fe18ec31c843f2b625c7420580d3057e004c1b1860b0726527404e83e1184a2ed45ed808f251d025e31d8097081a054404383d52e020bfc31c95a72355103604296890ada4bec14b9391059e439a1eac0850036054404383d507c7127cb0343d580560a3c31895b1020e021400d8151010e3c541ea960708c606aca4c82ff278e0f8604e83df03be395c53986ff1a8a075c7ba8b1909b22b721efca7f07b334640ef43d5ab6230940478c232e465334a1d8ea4851f021400d8151010e123c147960686e3305c5cd839b17610d9e9838e56851f123c0a8863925f60a5cae041df813a2122042c151206e18ec08392fb0056439424781df052e014416382cb2346103c31895b1093e069c23180870112025c46a874b0f4e0a3c0f8822500fe20cc04282f92c72182c29c827907260d7c90794e718450d7e612938118250a3e0ef815125f60a5c01590e5091e01448d1874b0f4e127c04b863b020e10fc16382cb081e18c4ad881a708c6021c05d80c900fe091ca2583e91fa24e5c9078ad917bd077e04490370d1504ce92a8c16820f054404b95d7020e17bc0a892fb034e1b44a4c8517285a5cdc05d4107a5f617b4206410188b22522047cc0517d654bc32a802b17f1020eabd8a4480cb3d745c38c49176900de458849119bd00564108a5b18c60e940ba88d71d921c3a009c083002a004c6038133012e) (q (ReplayFast.packedGroup 6 0x1fc41c8bff17e25ae43788a5d14c6296c35685e1191e318c4e5828d2b8e0b1c046840a851b0eb413782251c72486c35692f518122eb45e0931b1ad1095e392832704f1087606c8835007e2c541d6801b0c1a2c640f98217057e0b341658bff04124f1c31d96b9043a0d7420595c6843b18ec5f885e1130e345c4f98a5d255e300c3928deb09b23d6ca554209875a109c9428dae834320d401f8b15003618345e983ad1c0e01a49e394cf0b1a109c72c8d1c82f303440bc8ede807f006c3068835163200fc5bf804380920f5c7bf821c807f20d458c824904ae20d458c80d30bde006c306883516324dcc5e98249186e034c285851d0a3214445ff8711007e4f1c08b863b1c0e0da475382bf03e6010c3658c8914c620e443f87930995010e3578415180100fe5ff87111132075c68e8a5d081e355c657401b906a2c6400d8209007e2c549b980d30bde2f3c285851d0a3214445f2804317da09445bd9413034229740f98d19291258a2128c04907ae087685a84b283432f945d48bcf07421c440eb8a5d1aae0944365404397ca034c2f7850b022e18ec7038369289e3a9c0f982bf16f6504c3888a5d1aae1b2c20a9020807f04145d4820917c60cd41cd8043007e2dec5f281a117ca0944117828c82ab16d44bf403f807e055204ccbed17ca282c5f4403f97c62ea419a839b00862f941048357057a2fa46218a5d1aae1c342858049020a026412892ff0d960a343b381f3044a2fb4703821d07ba00fa1abc0bd01310af6392850b17c62ea419a839b00862f94104810504a21c0c41c8a5d1aae1b2c0f9809906ae0a34112853f064e381c68e8bec851b0e6c381883914b6318c5318c8f066a1be49c0837d24363b242d48191128224a4387420997c622841048be8843b2f3c5d4839b1886296c5338c6311ea0a3408f80d9270e371c6e9846304390a365e78063035a07540ce81991b7e08768728bbc81332ea45f183350736010c146851917ca1c0c04c8209043a01a4068864f02f22fb476f948d07ba2f3a04ccbe3066a0e6c0218be50e061ab414680490a32142c5598be92e32228404485971072325c52e8a5b1aae345c5188fc118c64c0c97f81f30ea61da43b38bed0c9e17b470394ff0132036457d84dd0c520dfc46589ad121e10ca146c5190a162f941cd8335156620d437f872500fe2fa41288be11142311464b8a5d1aae346468b8a311f824c0c97f8a0b231207cc3a9876917da381c04c856904e7239c4e54099884a106c5e78bbd0132210a0aacba9066a0e6c5f1804317ca17bc05e81a10092369c0aa854b0b5e163403480d704121c0c10ec32700920e6c19a8839192e297452d840f1a2e318c1ae81f324be09cc5e78225084e48d45f68bef0f2a37aa104c8350d1a36b49a441a197c620d45bd871103fe0d7468b8a5d10721a3445093491b5a2fa20aac5ef017a2f8c5d483350736010c5f281050dfe05543928b7b04a208bc0ff90c1108233144b08995144a3adc12e8c85243638ac01081910b5223320aac6ff0bde02f45f18ba9066a0e6c0218be5156620d45f488a11072325c52e8a631aae346468b89c91462366c647918906ba080403f8be102ae282c5f68e0702aa1d4c3c58a490b362f9c7ec8528831706640d0812c813309ec14b809917cd05562078be91066216c640887111622f3c2088bbd256a10145f3827b01331d547b540438a3a17bc6d380bd257a1c7c38b8b7b17d2228457c8a5d1a32345c04c8c8a803720d458c81050036095c58a804315da1f8c5bd8be502aa36b45e793492826297468b8ae1177a4c5c52d8ce914ba27245f281ff0e220ec45f18bef031641dc1288fc1104618ec42b912d17c1062e5f78a5d17ca07fc38883b117ce408487d8fc1104618ec5f08f5b1f5905565f281ff0e220ec45598bed234a20e452e8a631aae34646948daf04a243248518fc106720cec76587452179010e5f18be91142006c5bd821d179e0edc41a8b1904ae2c5457c8a5d1a2e3464021818b15660a342f78da702aa2f9404c82090c76381ca6b80c900321b840f98a99059636ec2058bbc851b2f8c5f488a100362dec10e8bcf076e20d458c8257162a2be452e8d171aae062c285851d27322f946c98ae11fde2fb45de87530c7653e47034257a09623e4069892d071a2b942f7817f041e564210ec835163208749b98b14843b08745f2804317d2006c5bd8be311420ec41fa8a5d1aae2ad45f38d1703fe095c28590a284af0d242f78da7017a0d741b095e7081e39d42458d751d3a2fb431d8019016d087641a8b190792010c5f18be91142006c5bd851d11f217bc6d38b15017a0ec457c8a5d1a32345c04c82090c76381ca6b80c900321b844fd81f32bce0d72104cd190a3a2fb463f8be7071e1bc437086c3043902663cb8a7b0a6a2fb2021cbe317d2228400d818b16f620d458c80f101320f240e18495025a33041c88043162a08941d88af914c634a412f825d060207cc0ff84e117ca1474a45409980362fa441a8b19179e026428e85ef1b4e034c58a92f714ba346468b82091b5e2fb2104c0d31c0e1e5ca6b86e103e636ec5de849f101902665e78835163203c45f18be91142006c0c58b7b15662f940aa8209162a412c8b78cc1125a17bc9e8845d2346215c04c4209a406297468b8d571b262ad45708bed17ce2ef424f81f1a66e) (ReplayFast.packedGroup 6 0x4da401f8b1507624f1c9ca871510722f0452e8a5b1a3233a40d08335175a02e468e8c7f1532103c6009031071e04b20d0c51d0bde02f441c8a5d1a2e0d740f980b99d82395a01ec01b0c1a0134601806f106a00fc58a83b1007a39d49e3403d803618340268c0300de092401f86bf106a2c541d881a1007a02e443f8f8312a902e600d860d106a00fc58a806f07621afc0eb8a5d017218ec6c48bf08173006c306804d180601bc124803f0d7e20d458a83b1034200f40ff93691576208441195c70d921b2c3b38769278e003c31d907709e22fc443f81d714ba272405c8f5b0c3d02e641a801b0c1a00fc58a83350171068635f8c0304924da441a8c8914c62be443f939512aa23047c1802b105e517a026c835007e2c5403783b10036183455d804d09da14440ea8e8b17fe07fc0d085ef017a072c43f821d144233f41b0840f1b5508760378835007e2c5400d860d03aa3a2c5ff81ff0e2201342768abb043a208400786c90b021b2a10ec01b0c1a20d401f8b1500de01340ea8e8b17fe14440d085ef017a18ec5f885e103fe0ec47ce835c801f208419c833b0d96003ca1b41cb83fe1c441d881d70412297441083390676355c87d86cb0e8616044e6850e834308fc0378835007e2c5400d860d163207547458bff03fe1c4402687e307622aec08293c7034208749ee802b0f961d242b1865083432ffc3f18abb020a20d460081cb034108fe02685111b4d075602685111b4e1d4c3f1806f106a00fc58a801b0c1a2aec58c81050f1e3b5c6aa8bff18024f1c0d0c6af21f60a3419a81d5175901363f1806f106a00fc58a801b0c1a2aec58c8105009a22f49e3823f03421e3c76b8bff051a30020d0c8bd0b2a468c3a983b100c603440b981a1178210744288a7313160d6457881f317fe147480241a1a0ea2ffc3d194b5034108fe41a804d117a00fc58a801b0c1a0cd45d68aed047d013641a803f162a01bc1d8801b0c1a2c640268821066a571c5d68e8b17fe1c440ff823f0c9a193c6d6931b02b6062c6a381d70a16479a11fc06f106a00fc58a801b0c1a2ffc0ff87110fc60ec455d8b19020a4f1c0ea821d9a3a395c0eb842f085a109c3b88a630b6a1374694897f11f642e20adc64d1c0e18ec98d815b186101363f1806f106a00fc58a801b0c1a2aec58c8105043a08fc600804d278e0a347458bfe851b1abc5038a191442252467e85e50519013631d8bf10bc217bc285851d17fe1c440ff86af009908fe03788350036183458c823f0c9a381c31d8dad04ae2f4c6a3851d17fe1c445f894f9082a2f0416091851bd6302211fc06f106a00fc58a801b0c1a2c649e3823f03422bb45ff41a181421f8c1d88abb020a0684146c1ff0e220ec41ae835902d210b421380c3123a248c358897d11fe18a4010877121623594364423f87623a2c5ff81ff03420d64578840f178252d474e91b902e618b41e741a1906a261c68b8a5d07ea4f7401586ad0341087641a803f162a01bc1d8801b0c1a2c6405e80d1019213d45ff871103fe08241ae898d130e3224631823f180208745d681d504af1934703863b052a33ca11fc06f0e2220d401f8b150036183499a86af278e18ec0d0421d86da07fc12492e50d5a33142fe838084130ec40ff8cf507e9075641793dc834325242f08bf0831721fc6d594ce825b3d6c91f40cd87ba40ea037c01b0c1a01bc5bf408da1c20e02037c835007e006c3068b1900de0e4c1ee83cd175a023403380cd000a18ec5ff8bf10bc204b443f84cb1b560c9c165931b07d22f0411f82250d5a556a096c01b0c1a20d458c806f07ba0f345d6808d019a18ec5f885e1000a2ffc01f8b15066a2f4c356894914b61c0ca4240cd803618345e98835007e2c549e386f1299e00ac6d78f7514da11bc47b8ce90bf5023641a803f162a006c3068b1900de0f345d6833507ba2f4c1c992fb1c0e2fc49e394cf0bc2109c6d78d1d1b0229cc37f894b0d824af45ff406f906a2c64024803f162a006c306817900de4bec703806917e24f1c28c858d0bc2152c37f871f0e4a2ffc60193950d5a39d43b3884924e629cc1a694ea80df01bc41a8b1902f200fc58a801b0c1a0c940468c0303de04b438f807f17fe2fc437886ad0bc2113c0668bad066a062c4a385250f66323c6b640cd889e006c3068bf10bc21ab46018325106a2c64024803f162a06847ba8f5b019a1ec480c8fa7044a2f04137848b1d4506864588da283171ab455d8335073620944a48947133a296c6478e1b1886302443f973f09c63c2423194ed13b904b6024950d0116173c315408d80361834037883516321c94b338bff0092095c16682bf03e6160c0f58225096e05e401f8b150d5a1c0c6d693c70de2023428585110bda1b2c56c812b14322eb4a5886bd01b25632046cbff009213642d785210a6235ac5128d57197a31b4b70406f906a2c640bc8049007e2c5400d860d17a60eb479280bd0bda0684046812d03aa06740c5806f04ae07cc10b82bf059a0b2c1048bff08124f1cae38bc11bd61044ad78703192d01be0448067106a300c4aa8aa501ae1bfc38f807f0a8a20e45ff8bf10de2148452e8a630d5a17846ee8c8f139608946b68a572b8e3f74784806f1811023641a8b19009205e479285ed0342019c05e803f162a006c3068bd3075a036410e82571806255455286ff0e3e))))) (q (q (q (ReplayFast.packedGroup 6 0x4564260825302ca0b540c180a51a8518065fb83ef00262fe41d6865d0ca6201c5f8867d0d062f840c288390dfe180419086d18e162df232ecbf707de19740d6869b17e222dc681469b8d36201a32ec82f00262fe41d6865d10722eac6df89bf023a2fec456870325822fca32eca6711ea36fca2b460180262fe43068bf10c2222dc5b185dd1b0e206c3e98683253200420c2cbbf14ba299c47a8a5b18c6345c208801317f20eb419b87e3101220a4417860117562fc423281850f1652e432e91590da2130241ac977062520a60098bf9075a2efc19b841114ba345c1ad8a6711ea296c67489a3096e2ff464386710982130ca30816511c202948524601977e297408e8bfb1186296c631801317f20eb4417961317562fd46f086b50c025872404cbbf14ba04745fd801317f20eb419b84111a2e0d6c6dd8a6711ea296c6318ce9156e201c4928bf117fa230cb09882f17ea2eac35d8d951bc236fc6ea81d901c60594b0287f71285201e403801317f222945df8411075a17c440488391052261c67489250f7d20a619b801317f20d6c05e90750fbd20260098bf9114a2efc20883ad066e1f8c52e8a5b14ce345c6748c6311ea36ec1ad892520122ff44178bab08ca36546f091590982420c125915d014603a4189897d1255201e0098bf90d2e006a3f3c6b90e8d1f7e3818bf28fab4dcc5b147bf905a2ff23cac01317f220e41d683b90f291ee6015801317f24b8ca2b4795972a21bc5b14649805619245fd801317f2225455b885d105a20bc5f08bab067a223c3ca83a52972311423b8793961205d43d980148e4718445b145ad892222ec2ef8437222e0a7413596bb2d6a1f54008454797e600ac60944cd890e192c4da426589ca099427343e98d5a35ac172889c83cf3e64b51405d9e4e34142ac8528806b062c02e83e910fe062c0f38c1726ca1f5402e8491092e11645da8bc90932118c0278c23006a1ab460787230ef62e1c3a5874904f621642d68547099a0d8c5cf40358056308c5fc818b26ca079c60b882d17d6178424b808f0faa01742488bc908b2118c264882512ea252c4d3898514e60fec30f885104f600d2264cbeb0316301420e8b9f0c1e484c5b641e780562fe40c584911792125c22c93650b2e118c56584c9105a2fac04785e10d6a36b46118793140a28cc0f3907b055e187c310841f108e1cec2aa813b07e21efc37e479380562fe42f08491092e11644a544c980ba062c1f4c1d3272901761f4805d0d6a305a02ec3e9031613249b2887f0faa01743569395181e1dec3c943e983161324207802b17f2124424b936510fe0fa460b882d0faa2fac2f0805d18464e543c9875310a2040453647938ba6206202eccf900ba3b421f4c82d00562fe45f585e10316125c047849108b22f242078bf908c62b2c163c94b03cd062e43f94cf099656bc0c582c1a62a2f2432788bd1c0e0b1c16082cb0f72305c35a882f0f26349478a8bb500562fe45cf8bdb181e1f7c5c383e9044a568c2f08b2c8fbf343cb1e47b98f964b5a3dac5e11689163e6f5858f1cfd1e9643f87928f0b1e14403479596fa00ac5c5478b846a11ac1be418594ce23d452d8c6308da0614261475b8fce2b9c0c3c4c1030e131a302ca5b19d211bc69e8d9114c6323c385930f0e6652e44dd870f10420d0449483790c0a03a23a2c3bb1ff51cce1db870b045e20e463291f28e030704263454f94ba153c4828b948de322dc19187fb2d751bbe19a8cba8d8701e44bf46c18bba536c34192d10d560ca40e3972a842f1c5c28e85dd25a2152c10b804a8d7b1e5c06885ee8d63173c3d280108d230efc2ed85d509265af2346d4451bf917ee1958ae88b1b296c6318ce914ba493c11380aa8a7f138440484e48a6b233c38c832b2db6470a09fc33b027d14c62378ce6861b516c6fb86fc85f30c34850424581460dfa121c243048a0be417d8f508a5f227c69544d98cb233a44e3886705ce48ec26bc621031a2b02268c1311ae912ce0a089310e511176a2d82e70e510f361e681c087af1ee41158e24879f33ec37e95f8879b192c4a143c5808a016c4f5438f8d5a1f7c715438d866a3ecc642435799d23a5a1a2c701144a29146b68ea10b361fcc399424183d6090215ec96b0e510a561e28c02851b29cc63f423f89361d6a10eca5d14b63f5c63189dc83af0f4cb9941d5868a2f220e5c7b1167904b67c1863b1c0e0a5c99b89e109a2293c699412983f20d6208dcf8310aa5cfc04f812d087a381c326863b04ae0a5c08d80c901de101426b84d10251046e288852b03aa17bca87869102361512096c1cb1f0621fcb9f809f264a04b431d8bc9178e2efc5e68bc10cb220c45d292eb2b3107562978e948397027c0e583dd009203343c481d482570324077812a83ab193412b950f03aa17bc095851101dd0756064852b1c9d072eb9f8f8310fe027c08540cd81a20332096c6ff025a1e0cb2d86d90a3e145c31d841503430afc703412da64a30aa05cc64d154901366098c1b2206308201fd05b1d2d00f6322801b906a2c6400d860d007e2c540378249076201349b48c03007a2ffc28e80b90bde03443cb864d0dc233b4a4f883914ba296c68b8ce90c762fc405e80d10f2e540c604851d1c0e1b8416581f315320d7419a95c720622eb205cc8350036183401e8bff0a3a0134601806f0492) (ReplayFast.packedGroup 6 0x103c203806b853a0a5c03580110ac24ae40a345ad9a32004c5fc88951091134e5fa875700262fe444a826905d6125c52e8d1914623afc669840f080a09ec7b5449787521f8c2d641dd918e33e485f84e3039a0772134c2eb04d2210447f426984d216ec2ee8bf684d3170424b8bfd08c6004c5fc826909a517060098bf9092e2ff423188cf09a72b5c5fb426980262fe424b8bfd04d22fec44084d3280a206c3a986ff1cad09a613485bb0d1a2fda2ddc4970b7516de23185b684d3125c5fe82690bae33e2134c269096736b45fb449b891a4ac2134c01317f222242e182690f5632745348bf284d3231c134449788c6125c248849b09321a0c5df80110c8a2eac0098bf905d62e545fd80eb132a29748f885d10b5a4e0c25945ad80262fe45fb88951889134e17784d30b5a126c2e880108b5b2ff40098bf909a617745fb84d588c62b5a134c26917e9134e26982ef09aa5cc42d68bf70b77118c5fe85b780262b5c5fc45ad85de118c1758b9500262fe42d686530d062ff42db848b177e1a345fd8881213516de2d682ef0d0606ac019869517c22ff4329832b16fa118c1758b9500262fe495385b717e616ec8d08bfa8b77220469d89f68b6f2ff40098bf923422fec440886719d61eb22d6c4d309aa1aaa175c5ad17ee233c0098bf911fe16ec4408bfd05d61f4c3e886830022071c35585db100a4cf4b5a42eb8b5a2fdc467801317f223fc2dd888117fa0bac24d84990d4e1a0c2db801317f223fc2dd888117fa126434185ad17ee126c3538845280a3cdc32391a32b2a0d8a175c5ad17ee233c0098bf911fe16ec4408bfd2d763e7c5f0872307a6073c17545bb8b5a2fdc46788ff0752004c5fc85c117fa20bc5d586d116fa1c2c117883914ba298c52d8d19191e318c44f86870cfa1a0c5f087d3064624a42dd87228d0f21f434387a727d22fd244fc46309223d645df46a7919e17542ed8011267a30a424c83230d4d1b462d68bf7119e170459f8bfc8b8316b45fb88cf11fe0ea40098bf90b822eac34886d1198e297452d8d1919d223ec195889f280a24a4495900708c607348b98ed717e923ee47f85c111f62eaa368c01317f21b442d68bf700262fe425f87de8b8316b45fb88ff0752004c5fc85c11502351466388f716fa4784ba648f780261c2c5fc45c18b5a2fdc467801317f217043d3886518b2118c5df843712562df438588f692570cac1e884e291ef17040098bf911fe16b45fb83a9198e227c47b8b7c913f0f4444f48f780262fe447f83a9198e298c64785ad17ee17043d388630ca6233c2ee8ee31b0a24aa2e0c5ad17ee17042ee801317f223fc1d488f70b5a2fdca0289318ea6395a495c9a117e924a6207933d1096176c3a99404911f1dc426e45c18b5a2fdc1958b7d06460ca40098bf911fe0ea447b8cc714c6323c46785dd111e00cc35581cd038e2684034801117ea158429685c0911f004c5fc9373111e2d8a47bc5ad17ee004c5fc88f706561b4247bc6ff0b5a3a4c5fb4649839a3b5a2e2c29725a116b647f85ad17fa01f45f985c517562a4c47b45c580262fe42d68bfd11fe0ea444a8c4514b633a403e8bf3157a17145df45ad91fe16b45fa801317f20ea43ab88950e0e395a2d6c92917e61f8c32485ad177d24a647f801317f20ea473a48ff8c8a2fea47dc8f70281066e1df849309c253240cd808704820e4247bc3bf1e920ea40098bf9151e24b48e383630096190c9fa857b00d202049768bf3058a144473a8bf70d2250149bb8ca32d79223e3088be0875321140098bf90726210444788cb17a223dc5be83bb07522d8a47bc841111e232c33c8bd091c3190cb9a48cb80262fe41db83b911872d8c4378b7c913f1e9c4e1488f80262fe44478b7d074a05045d5488f9082004c5f88bf90086061242cc6ad22aa2aa2420c01317f22e541d683b107360ecc5be8b6317562f4406688090d622fdc11e871f17e620a603e898e847b0334404823c8d631c94358480983862952403c6c906aa212a3d6c01317f22df43088b630f5a0e4c1d888f917291eb60098ffb17f11d16b3a801317f21a6e968801a8ce7038c2804601802618045fc465d8d660cfc1be4601874239d22e2c5df16fa1714ab88b628b8b004c5fc88950e8a297428e8d1925a25d0463f8bf4896720b49c642e180262fe4129c82d003506163098b6283071ab40afca9717e5029625b83ef014a321c232945717f905060098bf9022b20c400d40a58822004c5fc83ad02be299c47a84c3066e297468b835b02ca04547da84c122b236ec4d18ab707f651840ed8183014a0b546658141126624d44a886290c9608142e287ad1939057e08a801325ee2fe208ac411066e0fbc0098bf9075a12dc5fb860117fa321c1298e87124a34f40af84c30982062456682db123a192c504811514ba061468b89a30ce60d6ca3081bb037a425a08ac01317f218045fe83ef096e321c1298e8708220eb44928d3d02be130c41c870b0229057e2088337138226fc4c589a306b60feca3082e1031e02940b084b2822b004c5fc860117fa0fbc25b8c8704a634f44928e8717ee10441d681890d3604544df84c1159a0b6c49e897715ee0c4c30880550381045620883371a2e268c1ad83fb28c20454170815e84a7104419b83ad150229fc543898b1a8a268c47a8dbb06b620e41fd94610986)) (q (ReplayFast.packedGroup 6 0xbf224bc0eb0f722f4217ec0eb17a22fdc5d5864517f618045f9801317f20a8424b9661177e297468c88a325a231fc9258bf485d70bac5fd82ab002600f45fc42eb80262fe40758bd117ee228c1d48c4500262fe40758bd117ee228c3298e788557194c0758bd100262fe433e8bfd111a0bac5fd82fd17ee39e41d4801317f20aac66342fd85d62fec0098bf90cfa2ff40758bd1111a00cc150865305fa1bfc4188bab1b2229fc68c88f716fa2124190875309472054352881681630cf420b8d951ea60fec11280b085fb19f45fe80eb17a2004c5fc888d05d62fec1d4865305e20bbe418938a85d70bac0758bd100262fe433e8bfd111a0bbc5ca80a523422efa177cd3f05d73f7c33e8bfd01d62f442378bf70ca60aac1758a5b19d20bf2175c01317f203ac5e883a10cfa386c5fe408b8ca603ac5e8801317f2118c0d582eb01160bbc5fb887917fa1a54155883117560e8417e8cef15010bf60098bf917ee228c43342ef85d60bbc23182a101d62f440098bf905fa21cc25384a317562efc19e84ad17e61774b41881916fa1d4ca5c917f11322e5469f8bfa895b0bbc24ec5dd0e2e206a17ec2eb011606ac0758695292203ac32982eb0356022c34a82fd093a1bfc2ee86a12dad0bf60758bd100262fe45fe888d08c620c45d584ad07424684178c01317f22fec69d8cc685d7118c32980eb17a2004c5fc868300662ff444682eb17ee1d145f982f105fa2df41db8d3b07e90bf60758bd100262fe45fe888d0ca634ec3ca42f180261c0c5fc42eb81d62f440098bf90ca60bc438382ea85e303ac5e8801317f20eb44658b9485d7004c5fc8bfd111a34ec70d42a1854221d45fe42a185422df40758bd100262fe41db888d0f4e194c3858a94854303ac5e8801317f222343d3865305e22efc4318a7f1a320a846958bfa8543004c5fc80eb17a222341788bbf014a2e5442e86a105fa0a8417542fd8f4e004c5fc865301d62f4444682f1177e02945ca8bf30e06232c54a42f181d62f440098bf9111a1a843d3865305fa2eac9c58869150235142a786ff05e214ec5fd883d0fbd14ee32987a701d62f440098bf9111a21a45408d450a750bc635082fd01d64e2c2df82f08a9f004c5fc80eb17a22234a4242f190ba1f643f082f101d62f440098bf9111a1e9c8d092a317f61d4caf942fd81d62f440098bf9111a21743d3865305fa2fec1d48863152a2a046a2853b1d1e20c4389453b8752004c5fc8c450e062fdc5f987cf00661d1217ec6a1013621748d087d885d734fc3ec42ab97ee004c3838bf881d70bac5ca801317f214ec5fe80eb0736515a075c2fd00262fe45fb80eb112a23fa075c2fd17ee004c5fc87070a762ff407587a705d62e5425b8ab7188a29745318c8f0a9e2fcc35693811ada0c745fa882d105e573c5f08bab030253b42928335055616162f289ca863b311452e8d57063a298c6478d9b14621c1c55a875522061ce43f7859b278a52848924561813e1f722a7c0eb0a762ff40098bf905fa2fdc622882d17c22adc3d3882f175605d454b8b7c8a770bf45fb82eb0ac216b45fd83a90a761d9c3b7876d17e6153c2db858509724c741d482fd17ee004c5fc888901d61e9c1758b95096e2adc3838ad7188a2a5468e819514c6296c2178d9b191e33a426e83f112f217045d5847f11be1bf43f885a7045e1f5a2e0c2fd039e0f2433b832e882b53dc20a458585d60bf45fb83a90eae2fd42a785b701d60bacaba92d1052e4e4420485b90b0a45c22a7c3a917ee004c5fc8889156e2efc2a78c448b5b231c2b08dfd089e216a2b0c75311fe14ee17e8bf700262fe438383a900262fe44448e5685fb14ec3c68bfb01d614ec3fd88cf00262fe417e888117fa1f4c52142fd875203ac29d87f90ff61d4c467801317f2395c2b085b30d56468c17e45618a76004c5fc81cd0f1e1f7a29dd74d16fa23dc6d68bfb2e9a1774467801317f20bac5ca853b14ba346408e8bbf0d824b445fe832908722204424881d0e2e24bc04e453b9b5a2fec0098bf905d62e54ba68b7d0762233c66386c117f914d619588da828f3eac89780db055503ae0758bf70a76233c0a384d38bba1c5c40942698e164dec35a888122aa26848b98e9f032a2b020a3c26901d62fdc269853b0a6a2df447b801317f2051c5fd826901d62fdc46784d30a761e3c0e684e70de22ff444087530752395a29dcbf30b5a134c0758bf7028e2fec1d488cf04d2004c5fc82eb172a17740188b7d03fe14ec52e8a631aae346408e8d29266a2efc5fa85bb17fa22042e0856109ce0c0412c8a1f1d3a10141178bab1aea01ae03587488ac303ac5fb85dd119e07340e38ed70022356c03485611e71170646783232b661924a0245bb919e21f494596ba8a77134c0a38bfb01d62fdc467826905d62e540098bf913ee2ff47cf96bb17c20c8c308853b09cd16b60758bf700262fe438885ac89a703ac5fb85dd2346134a2d6c03116f914ee0e78b6289a7103c0758bf7028e2fec1d488cf04d2004c5fc881310321bfc19196bb17fa220468e414784d203ac5fb95d5119e1a340a38d5510163ae20a3c8cf2536203c29d40eb91fe03ac0a38bfc81d7134c134801317f20bac5ca88bb2d76125cada8a5d01d62efa0a3c4d300262fe444a826905d62adc24b8a5d0a9e34645df8f510b5a1d4c3a4874b109a) (ReplayFast.packedGroup 6 0x6745ca83a900161cbc6228a5b18c6298c6478a5d1a2e1c1c25b8bf1156e0cd4a01822f10f6041c1be838117ea2fcc0c880eb06363a8469786b72a6224243a9876d0ad21d1c05080a30a2e322a0e5c47f23d906c621b836906ca0f4410f419d80162fc40098bf90c261f520afc01317f20ea441c415b80162fc40098bf911161efa07cc64f02b503ae10580f908c6075c0098bf917fa057c14f80eb17f603f452e8a5b1a3233a465687a7143e1d2a07ec3a900262fe466386ff0e064af45f940eb8026002c07c815f053e41dc07e80eb03622fca07ec48b093e23646c294fa81d7004c0af80eb14b633a45318c8f20ee2ff407c846303ae002c41982e517ee219c46c8a570ca6123c096811b0a4203f430540eb83ae004c5fc817110622eac07581b1094d05c6005801300362fe20afcbfd01f2118c0eb800b00262fe45df815f17e61c0c0b88bfb033a2a046a282a0833b075c07c846317fa2efc0af8bf302e22fec0058bf11ace219c4328be1039636b4a48417180262fe4381800b17e22adc42283a905e220e4331866114ba298c52d8d19191e33a47c6819c81f3075c0058bf100262fe455b817117e61c0c07c8bfb075220e452e8a6314b634646478ce904162ff491d82ab172a0b845df8f4b22223e3455442e197fa002c0098bf91ea20a7cb4287a7222e3d6c1778cac8557004c5fc8703075220e452d8ce900162fc491d8a63191e297468c8ab71f7204747658bbf1552198cb4240f98016082c07c8f5b1062082c1708a5b19d22ff40eb8bab05ca2fdc55e82ab177d03e61708a5b19d2082c07c8bf705cb1df412b42e180262fe40b88bf30e06075c00582a1854220e207ccbfd001603e45f842ab9ea23a74abb944b088e005a150c0eb022a2eaa105c00b05c1075e0058bf100262fe4445872f114a2ff45fd973f17a105c6005801302e221fc3978da517f505c6005801317f2094c0af8bbf053e3a74abb817114f613fa0afcbfd02be2fec0d8d3d504ad057e0098bf90752057c52e8b1082bf0ea40098bf907de002c5f88ab71a3204745ca815f0426331c52d8ce918c6444491d94af0dfa225c5fb877b1a9a1b845be851f13fe2eac41893e117c2321c6b3419d9a323d2c554415f80262fe447b870316fa09345f940eb80262fe41d083a7074a0e6c5e88b6316fa2e54226820b03ad022e0a0800b81d62f440098bf900162eac1d0815f17ee19145fd8de901162ff49c5819d14ba296c68c8ce91df232b45fa87a725a234acb7b8bbe833b022c5fe864517f6004c5fc8cc70e0623dc5f98b7d1e0e1e3c0d892d08117022c3228bfb002603ac6f485dd17f222dc96886ab033a1f4c3e887cb002207145b19675206a2fcc12dc7031cad067604588b70d5606b400980eb1bd22f4443e8463033a476c0e88427172a034ca158ea71031057e0098bf901d62f445d583a11146311452d8c63042e2ff40af882d17c2096c5df80a51baa367c4618b9484b71e9c3d48bf501d62f4432292d117f6492c3008bf2830717143ce415f97fa004c5fc80eb17a2228c1d08c45156e057c0c18b7d02ea12ba0afc01317f21c1c0758bd111460e846228a63191e38ac5be80eb17a219145fd860102bd085e0098bf917a22eac1d0938b15ad002e005821717ee2fcc414825a842f004c5fc800b17ee1c1c0758bd11146085c3a992d10f321e1c16782c317f62fd40418bfd092e40c45df4217a5a214740758bd100262fe40d88b7d076e1b840758bd100262fe40f9821b172a191483a92f717f602f452e8427241906c638f8eda801703ac00985dd138a002c5f987170a3a152c0d888f716fa012496882170f2241e20d8c7170a3a3c045fa86b50bba150c290864517f60ea40098bf91072298c64786f51bce1e9c5fe88b7093a134c16492d0801719145fd83a900262fe407589c50e0634740758013138a19145fd8bf90e061ab415083a9107229746ab836d17a22adc2078417085610a42138bbf172a395c3a9877107e2016c4ea81b10d96143c005800d126e154a0d8d22b16c6004c5fc864517f603ac4e283a90e0620e453388f514b633a45318c8f14ba1ab45e88ab703e6548c1b48b7d009603541559377105e14845fe86f905ca45541258a2b08e606c2155c5110a321052150c01317f20ea441c8a5d1a321afc0ef408b85d6096c0758bd100262fe417e8bfd111a0aac845808b0542194c2a7853b14b633a44928e9f177e2fd42568249065a16b45f987170ef6128a2d6c01317f2194c175825b01d62f4417e8bfd111a0aac29d8a5b19d20dec5f08e2905ce297468c8ab72c7e45f4515453b8752004c5fc853b198d153e1d4884517a2004c5fc888d27160bc429dc7030e8a2fca256c4ad172a0bac5be801317f20aac5f083c105da1c8a256cb7d04b60ea40758bd100262fe417e8bfd084e057c44687031a390bf64178bab05fa2e5419a801317f203ac5e883a105d622dc34182ab17c2022c15085dd2d062df4117870b095a298c52d8c8f18c6365490d8bbf2b6a2fd435a8603129112b60098bf90d060bac45b85dd2d062df438580eb17a220bc5d583a11072226447f42fd80262fe40758bd1105e2eac1d082eb0d060aac04582a11a7e2fec6f482fd01621d14253c7df10710bf63418bbf0c864b448da8e628163299c47a8a5b18c629744d1846501610bae1758bfd105e))) (q (q (ReplayFast.packedGroup 6 0x2f5435689cb132a125c2dd8c37190a2de22e0c33d0bba0e842df8c110d5a30cc8eb8b890b762dba2dfc8991a0115062ee8bb7174e471444c8d1d0a8216dc2ddc72524d116e65f68bcf11320e8468045b780264ccc5da8a4d17b512ae3e585ad105e22dc34092a9095516b645b90250d81163e009802b04162fac2f0808f0c3d1636189874712f516160098e1f1a8a20e47fa45678026308c60b8c0f287655b22a9cd8d05362974518873b1706302c87d8b9a8a9f004c6118c172626303a2a1c33b021101ae035874a8a77004c43f96bb2729141e0c8831a89ff22dc4b144d39172124421d832b0b762592259c3b916e112be0098acb1792305c09e8137021112b600984a78b3238fa24fcc3f0b22166491c936f236a4b7a24bc01317b60b863088b5e829b004c5ef8bd9174e2f6caf18ad7266630bc56295a881a340fc0098c27092e30848d08dad2b5e2f7c5b881af15a60e847468c13093e2e8c19a84a314ba345c51882a1029a02f4068820906ba46241ad8d55171607cc20784250c76002c70382e1053e306c13d86af139617a447381090ad21d7c39f44a3802656bc7f681ae829b17bc2888c2716e203e42f7850b0c9e125c610849f1d1a0db48d083ef01de02ec0a694ff2b01127e0098e8d182646846d695af035e30fc22185990a1633dc7a1941103e629746ab8ce0893b110c911449796e2309c0d787e310622ee424e8ba3066a515424b8c13233e21fc83a80bd01a21e5c2f6951d0db1127600995710c8a05aa24bc013174606bc38686bf0fc62dc461383ef15a60cd4322863b1c0e05ac460800b054e12dc08d88391836013452e87550d5e3f642858def0bde07e405e8c97139617a447387431356273421980570a1d11ee19e86ea88c3242c311445d8cb249f2223c02b04150a0639d82810e710f364e08a81221e131469e945b079907b60f6856684cf099c45542bd857a0a1202ecea100b911160fc810888534b1c0744415a0ee215c703829708110ea6ae7914e874b05fc2304375ad0a563a196d1b51bd90c76768806885fb1acc02e42f1866e04ec4a589a485df06d423984c285d7297c5e441af835e3092084c5590aaa0422172ca5b1f36299c47a8a5b19d2297468b88e70bce17a44bd87f30fee248c1728bcd17be104490e835b037a06ec06142e58cb2341c43187c508ba20ec5dd42e1888a0a5c14f411faa560324077811f01760664b8842d7a35e1d3c3a595130b72141a150c3ad22150a7e19382d0851f25a422d8285224a1cf20a0c7af2d1503ae0ff90fb04120d640b48aa0814b13748ef408b8e0e1ecc955400b80162fc40098bf901162e540528bfb01d62f4415088a51b5e05045d5828f01162e540758bd1014a2fec213801317f20a840058bf1114a4e2c90742878a020cec2c242178b02260a0c2c0ad0ffd057e11b81e1001a3712052c01317f2002c5f88613003603ac5e888a50542022c5ca80a514b633a4762815f16fa18147ef415f80262fe40058bf101d62f4445282a114b633a4762930f24761bf44bb8a6711ea297468b808b172a0eb4124814117564e2c10b83351b2245641898d5e814b004c5fc80eb17a20eb40058bf1114a20e447b8b7d000a1f7a045c01317f2002c5f88185014a2efc150801317f2002c5f880eb17a22294082808b1756057c22192230b322fcc5be920314b633a47628604848b029c122415f80262fe40058bf101d62f4445282a101164e2c5fd8bab074204140528bbf187e16448da859916fa23dc0af82f10cc61812052c01317f203ac5e880a507420a7a052c28717f603ac5e8801317f2002c5f888a5014a2e5415086130c1a2d8c0218b7d264619345f98117240648ac2c68baa815734f419e80ab00121ffa143c0eb17a20a84234801317f2002c5f883a9082e40b493e4095850e02520f3c405052e381a0cec7cb0efa163a0b8c33b0e8d056e27284e1118a09aa075c0eb17f6056c6d6801317f206740058bf102e2046c0c241d78dee1bec35b852682b705c47ef801317f206745ca80eb17f6056c6d68bf7006e2fd435a8bfd0f62075c25b839b1a5e0b845be800517e5075e0058bf100262fe445084b282b7056c5fa81e717e61ab40098bf90e0606745ca8bbf066e03ac5fd800b17e25cfc6d681d717fa2fdc01787b102e20b5c7ed8ad7152a4e040fc847908f611f4330889c82b7004c5fc800b003606745ca801317f2079c5f980eb17f612dc0ad82d709660b8635687a906390b5e0ce8b9500262fe41cd8fde83cf03ac5fd800b17e2004c5fc82ab17fa222c0f342ab91620dd20f3cbbf01d62fec0ce800b1c0e00142278799221a042a075c19d172a002c0098bf907521cbc0758bbf066e047420e8a5d02be1c0c0f38bf281fb0b8c56040eb841603ac5fb819d172a0a7c5fe801300161cbc5f882ab1d8e2a046a280fc855703f4009800b0e5e2fe45f88ab714ba298c52d8d19191e33a47658849109a48ec3a9842d1d162aa45f940eb81d61ec4150c20b17f903ae075824900262fe40ce8b950752002c3978c4514b6318c6748a63191e366c52e8d190e0e12dc5f882ab05b213ec16b82a110a50b662e48f8085af004c5fc870707522adc47182d705b21bdc656882117fa0df4a2b42ab80262fe4383800b0e5e1fbc150c7530ece34545f940eb87de2df4075829f81162eaa075c01317f2) (ReplayFast.packedGroup 6 0x235645d96b491a3468c54e48cb8e3e599a461c9a90e912306a84866e810b02140ce48ab8f0e593a44fcd552b29225ea4d845690f34f1c3374875ae8e115a0f7c1ef0c050e2e1c5819c90e753c41754853994e0baa420cab105d520f69c9819c906751540d74829aa4e06ba410d3690c051146228866e903b3d0c0d7480f9dfe0672405cc3908ad1b7674186048a27144c36e48058fee3d7c317882f2a4e2a5c32295e28c5f006c41887f680ff18bc005403b905e1fda015c7f7007620c4015403b8fee20c4340402b80561fdc01d882f0c6900ae5cd8b910ff62264015807f1016549a01dcb9317221fec7af87f700160ee45ac8899007620bc5d1403b97363a5c5408e1f00922014290803b10172e7495b8082900b20dc6f3407f97220ee45ac8f5f0fee0e4c418868100fe012477285dd239616f4a0f94688ff72e8433783ad17b90526a2c852f0b5a067474f814919611bde38386f68ff314bc30287090f95004e00993ca806b004c01a418b8026062a160c01305810dc600983708fef004c78a40658026019214cc01305310d7e009835e811f004c04741d38026074a080c01302011f860098f1883ab004c0ea416b802605aa22ac01308a9116600984588fbf004c581435380260d4a3eec013269d01b6009806c8fb3004c87c47d580263dea3e9c01326cd1f3e009903c8f97004c7fa47bf802633323dcc01324c9132e00984ca8f5b004cb91479d8026285a3ccc0132c7901fe009807e8f2f004ca664795802650ea254c01309511e4600995ae8f1b004ca3c477f80264e823a4c01326a91d16009943c8e7f004c9ee473d8026437a397c01329511c8e0098ee88e27004c46047118026530237cc0132a211bc60098e3e8963004c25846eb8026533a36cc01327351b4600994088d4b004c7ba46a180264f0a34ac01327291a3600991988d0f004c82f468180262c5233ec013163119260098f9487db004c1f6460580262e1a301c013180918060098aca8b83004c5ed45b9802623622d6c013182d0fae00983ea8a83004c5da452f8026307227fc01311a1134e00988d4895b004c5f5445780262e7a1bcc01316d9082e0098832833b004c607418f802630aa0bfc50b25fd05be76282e70df902c630f8625031e4a22046c013105a05fc046816f096e533c7c3819d0162006c6118c0f170e2e7c73695488163004c124819d0056082c7c3808d02fe05bc25b94cf0fc602c46028c23181e50ec4268a7911ea20bc22b419d9f0e02340bf816f105a0de43e5819d072b004c0218b18833b004c25b94cf0036308c58c8395081e213453689c703390e569158395095913261198ea11bba16a43e44457802612dca1d884d14e6262c5cf86ad15962ed478a83351c92252c0fc820108ae239c0dd92dc89574c1ca0e44a79af614ba1bcc02b04163e1c046817f02de1d4c1bc882d105e004c25b94cf0036004c6118c0f17d6116435684898bc249ca1bcc82d06f2023400d437980263e1c60784890d5a0de2244c02b0f6a082a22bc013176a179c2f48823159612dca1d8b9f1e2a39b4926899b03f208040de88e725b90de6416882f002605fc6118f870ea602340b784b7299e49cc4248a731326303c3bf8bb5066a2e7c8da801317d630143078b6d06f21c142cc8b8686f3004c25b8cbd03e6129a0b7c0131f0e05fc04687cb0056082c0588bdb1846303c417882d176a2fac2f086ad06f21d4c76b845702de134c5cf8b870e0a593222bc01308b22f24080927314da214420784c886f30de40098f870162303c5ed86ad0056082c4168beb0bc2023404787cb105e2ed40b78b9f0e920cd42a68975130a187a1bcc0131f0e02c460786ad0056082c4168beb0bc21f2c417808d08b225d44c2819da1da163a0bfc7cb0efa37ac0bf918d19f105fe1bc819d0f9605fc22b43798efa22b43e5885b231a045a190c54d0c4505be3e596f709223d447c38d0d036201ac0b78ed68163094c046c0131f0e1f2c015820b105e22dc41685ad06f213fcb5d80b117b62eec5ea8ba7179e0cf435687030bc2272c4ca8a250bba5a0c61b8b79045e0232058c7cb1f0e20bc45b882d09560de427f96bb0056082c19080b117962fb45db8c110bc20e843568c330bba5a0c5c440b186422264058432180261f2c7c3882f116e20b42d6837909fe5aec015820b17d6303c2f086ad2d321222058c0130f963e1c41785ad06f213fc39580b1175e1c0c1908a5d1072506478a886f186d0c8641787cb06f213fc80d8ba4816322dcb5d82d310ba1f8c1d0832114ba298c0588d571a32323c5558bc30d5a1c0c2ee968316ee08bc71590c91bba16a43e4804714810c861d0829b290a0c8437f8e90895722dcb094379802616b4416882f1f0e00ac10584ab29e617741bc8bb508b22fac5ed8bc9181e178435689cb091226546ea85bb16d90de63e58f87105e22dc2d684ab29e6584c2ee83790dfe1c0c409881b18222f0c5d78bd50ea60c0444c83a125b50de63e58f87105e22dc2d68463095653ccb0985dd105a00ac105854115562f2c5de8ba517762f0c44c85e10d5a5214a728a5d14c6296c68c89cb191e0cfc1a08849166a1d4c3b883f110261d0c392852316ee0de43994541905e22dc2d69613105a15042dc8ba88a833e1c41788b70b5a118c25594f32c2620b4015820b0bc217742a0833d0b82)) (q (ReplayFast.packedGroup 6 0x58c41f8eb6832f150c4a5413f80e61d0413f88e70c4604fc4a54135826e1afc3d680e10c06081c0d7818b0b5a1abc09a82eb0b5a155c32c886314fe272451886230e8204c413d864d2636102a09ac1370c06081c0d78659031617042d687610ebe1d543008e9f14fe2a1c4e481b51ac602942e689e513d21bf44f781350c42178430a840108e6065c06e85408803180420081b5837606d401344018cb23a7c53f89c90c02358c05285cd13ca1bf409a86210bc209f641884ac826f081c00981ae81c3180c10381af0b8209f410381af0b8211a41f786030cb216b43b0875f0d5e18044d189c9026e100439883fd0c4203849414401840e06bc30186590c0216b43af8761026e28c44e486af06e504de4e48659026d0ff6411861d08010dce3a0861f0506179c23041378f821f0c3968623027604dc01343439392268c83d813707f909f653f8c34840f1afc04d87ad115a36b40ecc2c11b5503861758343095d026e2d6852f0eaa0672029c5ad0eae14ba01dc45700562e5c30692528057014c0468b9d00562e6422b8207172200ec9578a5d219620bc04d8c7b13960dcc223409b81c222bc04d805281c300ec01584571732014c0468b9d1cea2e82029c45700562e643818207172200ec0298ba1113202ce04e8e5680a7081c5c8845700a622943228b9680a7111c1038b91005600ec02988ad0fc62e6c22b8b990e062a8c41c8a5d14c6296c53389a3191e318c47a80b310464c5c6d5882f171e103c5c684f508ca367c6ca823307f61304473827d12f60c4a059c45700562e64381803b107229745cd8447215a081c5c8805301c202cc5c740e187de5942059c82d2342006a029cb9b08ae2e6438190cb15462e7485d94fd255e228c9c08def14ba298c52d81d91aae28c46cd93c518c6014c8df8cb11a0a37ec1018559129a255c4b486fd0e8608dc142813b08ce17a41a0824501c202ca27ac6b522ba4de2132c64709e900ae1328e8d00561f463a98e8a80570994046820708ae00ac4d7870b0fa126be22b820717222e8444c8e5684cb099422b820717222e74451882f0fee2e34622925308ae2a8c0ba87d1952e2dca01dc2070075099685d87a727aa1d2c28e821d952e2bf2103c207105a1a0202fce4d00be289470f8d57139228c452386c90e7232c46828ff70fde156481581db00b1081e4178265040e23645b9420788ae087413286db0e16081a36dc21126160192132c80b04c9087622b821d0422081c40586ff253e22ec22b87d10baa206c195900e843b1264341821c84cb0994103845700ca22ec4d4832525a1099610384570ac21a0c108821da53e174425a4207840e20b410e4207971a22ec22b8aa311b22dcc1038a5d14c6296c6478c6304ca31ec248882d172605d43d385dd2d764a74a6d4265888e02345cd8b73190a118c1328cb3172509960468b9b1f3e1e9c9da421d888e2e4c5c68aa3173a1b6c132846309224a7c63d859704391b6e22b86db1071081e22b8839117626bc5ce882d172618441038b5883eb07d434149af905a1b6e2238b930bc22e3445d87e308ae225c04f861116b228fc01b8c7b2bdd158603288bb09320c7c4d443738bc2494a132ca63191e29743f18265105a29a41b98b9310ea432c4d79551013e42ea132d2530fc6225c5d08a631b36297468c88bb0ac226bc43e87a7101626d4ae78e7d038e1f8c44b8ba11176139446a8265060209b43f787530ece1b6c5cc49b58fc6225c5d08a5d1a3250022b0cb8d1176115c5518b730ac221f43d381748ac32dcc0328b8d0d06296c6318a63191e115c5519403045e05d45cd87a70f6656d45c7925116120056072801486e7111c4168b930bc222ec43e85612b9e0dcc5cd8c7b215926be3418457063e26bc1ee89aa935f1a0c24c88bb08ae13a40e789ab8c222d624d4c39321fe08421cec349076621cc08e8b6e82ef05dc2a0839d0c09269e19b9164934b1fbc2bf87f0900b1fdc86c862f1ebe2e441d98b5f100a0e4c2f8872500923e242ee91cb0b7a507c968499b94ae3884a81498f94da48da4c6d5030c611f5e4438a2a80b30b5402c43178fae0c5a029c05500a51b5e38286d6872f0e5cb8b4001867200024bec68d268902c641180b08e371c2438d432f89160cba328c73f27f901ae914806a81071d5c041461780c65b4a2b9c6170ca1005e30b80168033185c00c456f8c2e15ca0acc6170add054e30b81588017054c00546398c72002a31ec63d00151906320800a8c5b18b4005414b8296002a0a8c151001518ee31d800a8c7f18fc00546898d12002a31bc637001518ce319800a8c6318c4005456b8ad6002a342c685001515b62b6800a8acb159400549398fc6063a448c023135d01661548ae280a7014c02c438f8e0a0e3a3f2c07d12711b5e00686d680030004546475b8fca1d6a1ebc47f07ad1c6e448871a92cb4654568432f87920cba4afc4a92e512556442895e92a312c48934937904251ba1cfc39f210d19ce07286728de70e7437949338e264f9a497d0cd08ad24ae4468c4c91435cb4337489b949612b2449c4b11b95207640e8dcc85df224c177408b9142022a16cc89b05b1020e44a80829087019c4214051a58a0142494c8931d892426446930e85db0f0c17648ff9122598a47dc71f226d23de033971c91b7527c34a455b804a156a46cc8b9167d) (q (ReplayFast.packedGroup 6 0x1fdc1c98e07054e48bc231883d0a8204bc2c480c510661ec4383821100662eb44458aa70fee046c1b896ab0c76450c32c885f150229fc5419057132627245188d9b278a0bf2079c1a70a82084403280490fee0e4c38f88fb1e9a06a419985af01e506a62a082110066006a0d3c5410422019406687f6825f1fdc032854104220e4c01987250b060124195827903d604ba0bdc5830e4a0cac17d862a825f01242a0801b2a5604aa062c5410422094c019c065009215043fb8393039e1b6c019812f034e175c0ee80c5177222ec4d484e5064a05ec98e845e818b217406285410db601943fb8393034e00cc2eb81dd0092073c0978d7303525b1438f851304ea083405a41a980ca01241c987f7039e150401985d7025e14dc51c932c818b019402487f71ae615040198393039e1b6c0d385d703ba091c02480870472474cb6281a901dd00ce10886db034e019402487f71ae6073c1c98267106603140198087063e08e48e984e901de231ca5b81a98a56144a019c0491ae6073c12681a90066474a126c1cf0d56231c123c247049a5b12133c2110fee158434184b4818b01240e7812f04ce0c946fe94b70e3e146c2a482750a9601a410685030189099e13b84e90e3e231ca5b41a78726019402487f7039e04bc6b981a70c121cb403287f70726175c2e8801127b60c7c4198d6104ee09bc38f8ced296e231c133472d8092393a304c06500920e4c3fb81cf1ae6069c8e9852b0a5a182407780111ac24f6c18f935d106609dc1068537296e231c35546db842201943fb86db274e3e2441385828e131c2438386048d130d241d886dc8c6f12b41d98b608c670cd4964461d895219bc60f87fb16a916f620282ea8a8704c420545358cce221c73044f5916e21f224ec6330c6e01a2227c5490b7a472a1fec8cf0a690bde19182f710310e6600c80b686e70e641bc42df81a64b4432195da834b0b2c9684001834a0002078c00101e2069632287ac81e3000413280530c8a19ba000c5ad0ea600040ce80f1035e1ad40d280530a5e19bc3d482ab0b8220bc2a0851d0a5e3454370806d0c0a07cc66b421986ca0da410c83ec858322b41608e52847720b40d740f181e208ea15ec22f152108c635a8ddb1d423f54118815e840f0b7c15e415b8916537a078c207000206742d6815b0c0603c48cf887f118a18ec32c958f1502387c7c885e1095a001429785ad0c0a500c12ac8310a8103c61758207000206742d6815b0c0618ec32c8e07089e0a9c99184570c021d4c35a87bb1b5a14bc46d87591bea29fc4d189c914620dcc4e587310aae03c41fe841b1021081e00082070cde067442e875304aa0bac24e919e84ab19bc0c5819d2646115c0028254893b3a2c2dc44678aea119c7fc43cb8a3a314c6d3932311ba019c2b9415b879620bc0ad818b000206743a98e8b00a616e4337919f1a2a4c8c36843cb800206743a9854108b20cd422b849d0795119e13d931b08090ffe19a82ff905e15020d0c82f035d056e0ad8001033a1d4c17f863b0c720ffcab8845703420cd42a043ff85d61164979833708ad0bfe0ad8001033a0bfc1758459066e0f2447c845685ff056c000819d0ea655c422b83350a820bfc4fd83cb8cde3a2c02942ff82b655c422b83350a8220c404784ad104600040ce85ad026218844e48a7f05fe467c155887f035e460c6d6852e85ff04c4301882f05fd056e000819d0c061d4c1bc815b0a82116419a8457086e4c8c33780530796119c1ff813e88cf1d4c000819d02b611642a0833508ae4c8c3378053079636742b98753000206740ad84590a820cd422b93230cde014c1e5843706f2180c033859118a657341ffc13107fe100630784ac879718e431e80690436571414983cb29110ffe301882d05ff06bc39f8013032d09fe418867c82b7056c11dc66f040f014c0d2c0010fa206720d0c48b0c7218f498e838900d2101415f81a082b700040ce875302b60bac19b932308ad056e301843d091627ec42d8405026205cc74d887f116223140d78133032e069431f8f5702b5069621e89fb091610141df83c71532381c0d0c29329aa002a0cbc8230cb24f4c43141798c7e01a2063c019002e031a09fc40b2c3e07b209bc8310f2d003639489df0d5e327c6e2800d09ee379c6a48705113904d634486850021026e1d7837880031afc04d87ad1b5a0002078c9c9146203c430e837281e327244d183ff0e62188a070c1a502a5000635f87ad000218ea003c4570a821fdc8fa40018316170435f87ad0b5a081c0d7809b0ec21d7c3aa86030c0219640708137026a01dc2388869150229fc5428a87132e272450a88f5027e09fc1698011035e19642e0847110d229fc4e48a8711ea28c4540898b05d616b435783790002119c2218dd91c0e0afc028400186f20b4c00882eb0b8216b4300879d000e03c422b800107261a1c41883910c0a12b411d85e11c8e0bfa09fc603035e19640c585c108e221a453f89c9150e23d45428a1514622a044cb898b05d61abc300808908020de40d0800708ae00041c986870c0a05e4358400193161abc00083db0c5215a449a88e7032e04fa0d0c379035e334423384431bb206848e044678a8219642e0860108ae1fdca99800107b611864738568880301dc0c585c10c06180413fc105037a3ccc33e80a5106215042db84c3098a) (ReplayFast.packedGroup 6 0x19643028a8114fe265c4e483210f320baa190c29711ee4114098832125f908ee9b58797035e016432286030fc64c8c2a085c10c02045c1bc81bd0c76381c8fc8659054e2a0453f8a87132e23d426281bb08b20d4c3458fd71d6e1bcc2f482330b1906ee3be82571a12215c70380ed0de2293c3f040598c8a01640d7936b0a5e03c42d69323033a15042e081170c06381c22981bb020a034c206860505320c3c6ec85ef03e6142c3678a211aae259c47a8a4504c2370c46981410042171c46641bb8c060de4200823b00b319141b281332646067429785ad0a821704237914314fe28c46588a8711ea2a1450a89c91502265c4c98eed0c0a5bd407887d90c02045c30181bb0c76381c32c805906f2034c37640598ab2155c2aa81bd1e6613143f58f1d0cba016428741bb8c0611bc300840f0886130c17782eb03760a0431d43659a7e180c31d85410b8247e454089931c0e114c99187d901e206741b28c3f0a161b340f98dd886cb15042e086030c7647e454388f514fe28c470388bd08de4c8c0ce811706f206f4262830108a616b407880132dce47fc13d8605042a1b8a165cd8525f9045e32682cb08be0e4c08b922b06ca0d8c06a8069042a1e12165c5c108be127430283b506f2088c91582cb1c0d127622f8e0708a61ff222fc5b726de05da20ac7a50995103622986ec82ef05dc61b85c087f35bacb4343e3932635144a586c9069a20e21cdc65915290dce19a835c86e3091406143338cb61ca218fcd8d0c02180c0ce85ad01e21ea402f431990460fe431042fb8c061c4cadb81ae85e7341c31d409181e216b40d780131d3e1ad49f48de722aa1ce4b73866305ba13dc04841a78e4a09c20bdd00d010104660358c5a80df11fc3e3823511910176119891a806701943fb8119065601bc22b805d034e00cc392817b0b0622fc315925f05e608e4a58887f11722314419866f15da4bbc3a580130b7a077608e9294823301bc17d81af034e01943fb8a97023222ec4168a3e823301bc17d81af0232077217ec6670c610bee037811910ba019454b8744823304640d3806500921fdc1c98e07064a0bf43fb806500ba381c08c883d108607cc356806f0fee069c02e86450c061034419863b0cb21c4c08c883d0a5e00cc22b833505f612b42f091d512960c647b78463140a0bac723841485f714bc08d893901e237c473b41c9aa7a0bea08cc7f70c9a01940d38393119601a40e48118863300cc0378457066a0dc43ec8f6d1be90bf6179954485f70a5c9c8849b0c5a5702167c8e712321d1a15ad22f25a10a0e393886311be219213cc32508720a5c529424d8ad6185c24e424798ce1bea0f5ce551d95032608d801a80df00cc1cd803b174603240f5806f20b507ae0f580c90f4e0194019839b00762e8c02e87f7255a416a0f5c0650e4a0324019839b0076416c5d140c9906e0322097c1511b0a01aa064c06500660e6c01d812f01922a5c94640c98db601be03287f70656069c124806f0e4a160c066952b24be18ac0f5808701de0324a7f412f8fee36b403281a704921fdc097806f118e28fa097c1a700ca00cc1cd803b174616244448aa30fee001408d883d21960dc4a7e86450c762e5cadb824707de093202ec7f700ca069c02e8393025e0cac1064277891212b2106c0490e4a47ec1668278834f00cc108837308ad017602e81a7041a04bc3cd87f72346074a0d3c7f700ba5cfc10687f700ca04bc02e81a703bb180c0198457066a14bc41e866f141629b4223882d095a17847cd41a79176069c0ee809f280d0176032820d025e1fdc02e81dd013e1d120eec2770f350176419820d0a5e1804097883d0ea600cc38986030e8a0a0c0ee8371026618ec32c8aad1bea3aa45408a7f1506052470f89c91462366c9e282a900b90ac619a89cb1292251c8148a4514fe286451a87ef1bea31643648ad50e764ee48d6828f83f20fda0eec7f700ca04bc10681dd0e890a0e097820d127214ba13acd571a32201a106c12f00660e6c01d928d025e00cc1cd887500ca00ec2c487f7041a0dc482c853d04ea2e5c13bc8c7034e37f213ac033073600ec5d18889154604bc41e8753048e0fbc126826f9bea099e32c863a849b22245408a7f1506264c4e48a311b36372463093b919621fbc3f68ff709e20ac481582d503b6171c4e68059051d091e4448aa318f62e3c23c8c691c3a5bd45408a7f1506171c2e48993129627245188d9b1b9213f465887ef196a40ac1418058841b01943fb81dd819a1e220d4c78f039210ec29f41a7864a0b3c574412f952e019208cc17d1dbd03ce331866110c21fc415a91ad0d860c5a06bc7a725ad03160c48802806700cc09780c500ca1fdc06b8a971079035e35f83e32d8900ce0ee850b023215041088065035200cc5d6812f0b121fdc07981c9018a20cc3d881a7107a1ab4b62870711160124553811b0c9a0dc4b55863b01ae380402f41dd825e03142a08211035200cc5d685890fee03cc0e488330f62069cb62883d0e0e222c0ee41198a82084403281a901e60124296820d0a8a16c430581190bdd083609780c50a8208440d48033175a16243fb80f3039220cc3d881a72d8a20f4383888b0a16077608d83712d561c8c6e48699211d069e108806500921fdc465871f11f60c6403440f38a820844019801b025e031407996c500ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x85633585a10c3d03f60ca80fc83c7131490484c2824f269409340eb83c608da05dcc4314ba345c6ab86fd01d6227435980bb22bd06ee2ff81ba83b30ce444e418b906200ca0b8c6af18c105ae14b82d682870e846ca4127878a1fc2070c69715ed0166001870e803b37d48a187ab0b3a06540704007800e007432282530315007600386450f21001e02c8007003a170409382c10a3a050c29780f10b5a2a5c30287e9148e387ca0182fe824f007400380590c8a049c17580050215050e3c18da5043a54ea00ec4010039050628e86bc824f1914003919f1d1a16e200ec0071d1a007201ec33902e1007602c86450c5e001c0b585b91b4a467c54b9459003a00b4a9b870718ee2a5200ec1150039001e0a1814100b2001c01d85c1007a1914301819d088e00cc0ec818f0a5e2d142a082eb066e049c23286ad082218042f091d70202556c4e5847b05e226f44c38233144a19cc07183db06b635b4061891f15cd076645681d880e701cc3d7828082a70cdc473890b12da24442b44143905e001a0a0c401000d00f6003882d0079049e0ab8c910f1500f6003931700b200ec322803d0b8212b4093907710ae381c14b885503ce54f4a794127833a1ab40c784470bc214bc301860101e216b418f87a90a4a148c09390ad128e252c8148a25148a322451a93c5140a1f2c1f386b30a51049e2d6852f0f52426407886ad0c020cd419c833b0a821d0c3f984a1139a25640938a25148a1f2c0a08236824f355c5188f1d08ce143a07cc82f2de102ee2128aa0800f03e40038c1300b20ddc4148ba3179a2f7c32284a314ba345c0d78dbb03f20a840b587e3292e09246048ad305ca18ea003c0f90c8a016405d8603024e17c431d88310066001a093c0590176115c2e080f905d611a419b819d095a050c31d40bb81f20164322862f007a18ec05d812717aa08ecab1412780b2191407c863b01760854317815305222a0453f8a87131635144d188f51a2620e43098127066e11a42088dbb28c2580c1ad83fb03b604f416a8945123a25a43a18fd91ab10a4602c864501f200f431d80bb2ac508563178b9904760dba0a9c62f17fe2f0411d8924817718bc32c95c717a62ffc5e08b9701761c0c356883914ba268c4e5861b28c1049e3818bc2823f04c4abb40f981f206bc3228c09108a047c30980d0823f191435280f980b2191410a819d0c06049c326931b053e41dc31d85b90cb21df4703829701f20afc5408a7f150e265c47a8831054e1ab43f186030cb2115c2e0860100661e5c2a08335246a54cc3c590c102a608cc30286ff11ce047c4bd829106f10afe433846303cd0a7e0938645042a180c02c85c10fb218ec32c81f115022a1c4c5899711ea20c432c85ad01e2115c2e0860100661e5c2a083db066a48d4a9991590bd2004c11981092de507c66c88254824f191410a84ad011e049c31d85e103e229fc4e48257a0ee381c42b8621052e150a0f8c86708c607c2093c2150c8a023c256819d00b2115c2e085ad0fb2049c5408a7f139218ec2f0901712960cec12b847108e6187c2ac85570fbd095e02c8457024e2a042d684ad0c7617844a5833b0b82405c54388f514fe28c44c980f10c020fbc009873b0e7215643a3874312da273465b902b0d9a0d3c1a684c0824f19140478126842b00f410a82571502351430980590c8a18bc41c86ff05360a7c7f68b66853f03e408f42578c76085432c803d0c9a4c6c683846303ce562211dca811a8a3fb210ac645007a193498d821520ee16e47038297256a01446c2421597fe1c0c41882be83773a1414340a389ee187a003c6590b820bac234845708223c842a080071f622a0453f8a872612265c1a188f501460dc4804842882a73f8c7e0860503e60a7a093c01310c502ee05d8bd2800f1704003854127e2261a08bd0eb081500fe5d1803f172503de1d6880481df54f40ac40e1840e32c202cc0590c8a105205dcc0908d22f0202cd32f00b2100407b823b01a60da49158d0900b2191431d8e070c9e19342dc820f0bde0b2c288801b01de02ec07081530c16066409340f78c8a09fc9918e07042a1914910823b1a12215412b808109da4c8c31d864500b2045c2dc81bb101e1c0c0cf883914ba296c6ab8ce918c6357407b8d07284508ee02c823b08031914129423b80b2045c422823b020a034c91586450b323764991919303e618ec2f7850b0802006c98382bf0886304c06894d118ca128a221d3071b1a341ca1394168803118c8e0819e847708ec9918e07080220c410a440d8e06304a200c6450cf908ee20088310c8a4c8c200863b081a016408b8443284a08ec5408d451072114e381880e888717b431d864d01f2293c37880810e4a14ac97c85d30ade1422206d32300b2045c0b5818f28b20e6c15f423b847653846004401807a01621b2c8230c490b2e99b829711ee0144668801902b20b2a07bc19f18122d945d68bc101ee34f419e81468643129400c421586d2083c10a42bf98122f4c827892b175908561b482150fc108ee32c947e81af239c38740598c8a01647038453245619f441880598c8a08ec29780591a124c8c0ce85410b820c84703864f10ae1c843028299061e37640f982bf0d5a035c64d43218476016468492210b7108ee02c8d090a821704322936b0c0606bc11d80d30c76381c42b872123f2) (ReplayFast.packedGroup 6 0x49146618ca5012100de01b800680e7001c6d6801c80c31ad47f581090e71017e05c80612646017a030c82f003a09f400e81af00c216b407881330e26180c001852f248a29fc51886d105e601b613d96e680c3007438980030da2001c21e848b03cd017e417801d00be09f4003844d0be2484c33e405f803a06bc389819d0006181429784570da20bcc13d805f095a001409985ad156a583c658405f803a115c0d7819d0c06000c302852f00be4eb42d6405f803a0674389801d00061b440d786030a5e03a42f080070cbe27ec09887b1032e22d2001c0b9152e007400181a1003a027c2d680f1033a063c03684ad00e6191433385ad01e214bc3d8885d033a1ab40c786010c061c4c17d80610292017c556824f1d5229fc54181e105ba0aa429189c91462366c294407390ba0074256852f0c8a180c0478713248a2ab41278a7f196a01ca04fc63b00da00740038f8310fe067429780030d5a12b42f0950314fe27244e5806d095a1784003809f011e032422b844d0ffa381a064c33704ae0baa001c01d033a1ab40c7806d095a180429780070a82032407885ad0f52000c0d784470bc2034422b8033066a41844e58947205200dc2928523132a28d417589dd237e243c4e7902a81a30074003844d03a5000e00e852f019216b43d480f10a82063c0ce806d095a18041248007096e21743228603011e1c4c922806100de3aa40a48a8104660aa470f831129da25dc4bd89b900063e42064c01d000e0324b9f81ae819301b400e819d0a8212b429780071f06027c43f808f01923dfc22b833511e218ea064c06d000e027c33e406d80da02e66d68006812703d45cd408b838e1254274407394624ee2036c4290c8a20b454b8831003a067400287d9035e16b409980f10be21c4c22b852f0a82063c158863b01e216b412786030c020c7c32c85e90bce149c03089d704661fca002c01d000a1c4c368806d000e046c21e8e07052e045c83a406d9062007400281af003a15040ce860508ae14bc3d8838e800b1cac389801d035e180c22b852f0c02001c3248005033a20c40198541066a063c3d886ad0c7621547038659054e218c45a8a8114fe2a0c2f38e1f13463f046cd8ea103e63fdc4218153052e0baa026cbe71cde4f6200ec64504a600743228c092846024c0368105003a1914422804d0f72034400d404d952e05e400e8c2118261c345d186450e262ee4019878d14ba298c6cd80b9009a01b40828c131836355c3aa817103f2142c3868ad50d5e28c44e48d17066a302456988450d4a17bc06880bd0c762f341ad8fd9083601cc045852881730324036c01d16e200743228e12803b01b4991801c80db18ec3228115082a00cc1f0845f01720074322871302821474a2c806d0735117e322871310424f5c5318c8f126d0f8606480b8858341a444e40b982f2191405c962281df5a4c5b440b9803a4c8c31d80ef082a012c00e86450e260b045408d450a3a02e437f93d6858351641608d37175a2dfcabe881f1a5d03be00e87830a3a41d432683e10c76193c10e921101dd1056002801c88231c3c473861885e7001c245911885ab0364112936082f3191408a40e9800e122c4fd933701d103d61d98b6881d3052c0bc401d8c8a045400380f526e6007416a80e8803b03d4003937305e62ebc00e8bc308f200cc56b42f381ea0bcc049c093000d0bce00e80f5020a1914389803318f6310c52e8a5b19d2318c17982d504ce3caa179cbad1782006c0c9847918b217c4055401d81ea001cab8801d05e603a65d980f500662e7460a86450e2618ec6068c03031e196419a86af158e041441c8a9514ba296c3e08fd9139633a463185e10bd23b1c07481f91f81007600380f52ae20bcc00e80330c8a408c389863b17fe063c1cd401d81ea001cab882f3006619141f7863b0e26310c52e8d571462298c6cd8a5b19d234dc386871318024134adf8b9715aa32c40b881db00390326003864501910bce003812d05ab191407a801b0236001a07ac6452c4619144078645218e10447a386450e26310c52d8ce901ea0b5417984792c290b56674845e81eb1914b118645101e10447a386450e26310c52d8ce914c6366c52e8a311aae10541f7829908ce0b541338a5b19d237d407a42d5980256fc0b882d503ee0072233cc4314b633a452e8a3116fe2e0c6fa93b92206490c32c8cb4882b07243228713000e04b4208829927ae296c6748f470829117e5d68abd1781072600386410c7e1e240348297039110463228713101e10a4019845f2c46310c52d8ce90c76191438984110c8a1c4c70382a707de00cc0c794591fda34dc52e8a6318062eb460095bf1462366c6478e0d0039117e32284290066203c3898fed14b633a431d80330c8a1c4c20a8443aa5a19645d68bc116823162214c0070c9a4742208cf2b0cb2104220ac007087a19143898e07057e196499b84d5180510464998bc088032ecc5ce83351ec90f9eb32873a81d31fcc493872901d21bba1edc0f122c216b21e2c2330512246a1d6cfd70fce272a1ccc5dd0b750cce32b833286df20b45f24343802e0e6217fc54d24310bc662f85cc85cb464c16b42cb8cc2198c16542d58d5e1d840fe86c8859701e40da897f03c50b065cd8a1b172d0a7e1db8ffa85232f942998e968503005cabb423b8fba4b9c5d995931709)) (q (ReplayFast.packedGroup 6 0x6ac5f781c90f4e38ac81f41ab8c222dc42ee93a725a21e046ad87a71b0a38ac0d583f9177107860018881171607fc34687491aae345c4e4811d0b96432485188470ee218c41ac8e0310460ce419d88910bc645e432993a716e105260ea802f00520a6c52e8d1903c2052414d8a5d1aae2e2c0ff89f1184204740f38bcc83c3000c9838029005e075414d8a5d044e296c4f98c6319d2298c64781e11e82000c6ab8d191f724c1c6ae8ecb04972164b19822990625b120f0c6ad22aa355c6ae81e0844f0a6c52e93071aae357452d89f318c633a45318c8f044e08a468c8fb91b5e51ec42c822bac6641ca114c6ad22aa34646d781e1179d089e14d8a5d260e355c6ae8a5b19d2298c64786ad22aa089c6c281c8844f34647dc818103f73b2c554412f919e361440988150baa04ba0f0c63101731ab42f089cb067602e20eac003005e00a4983928d219607545c781e11726079c0fd420d998e296c6748881061a3c5c1f841fb97222e8c4408cc714c6323c52d8ce922aa48545b98a5d1aae43245518831171a3644a7286310cda1f5a0f3c8cf034107865d18881198e298c6478a5b19d2455490a8b7314ba355c8648aa303c22e4471494e51551078652d8ce914ba2a8c318916d0bc2272c0f08b8d125e38b41a0833f0a01078623188cf07f226aa0eac02917464c1c6638a5b16e6318c4ff8b8d106207520e4c8cf0391075600183ef00524c1c5d18cc714ba3464440928d172655046638a5b11022dcc63189ff171a33a44d588cf274e0fe432991ce83a71784318402f800600a49838d8d013a00bc053887f0e921a344408899112a306c5c58a0703fe28645108cc318c6259c67e9635179a074c5f7883120662ee49378335045e3214715819106b2096491987bd1225074e3088b71039e190c31892d1263a178419484eb2c9a0f245dc40a7813a363414d90fb14ba3af45c1402f813a4c1c5d18b9b16e64acc4408cc727022a542a98a5d14b608b41148d571a3228c467492ff14fa212c655886507e60fda014c0031742534c613802910fe1d243468889005e029c5e581a1a5a2190c3c083292dd21aa48698d84814f000c3958b89014e26544ff8bb7034240020e4d0252dd10686001861116de044e9d383f925a2124c3c083292b41029e0018acf1aae345c2e590a3167222cc2c0841b130500be0018c2700522234346874910fe534c5d09307005e029c0898a250869044e001802f014e30645c48acf1aae345c2e5875f00be27e2053c003179630646138b89260e2fb40898a25014e51d2089c00317962b3c6ab8d170b961d7c4fc8335176e029e24581a0805f000c60c8c2717124c1c7878bb7106200ba02ac97b062900be0018c19184e3c3c5db9451159e2fb40178a2514fe1cd430885f916de21ac23183f8805f0cdc3568d571a2e1aec7be85cb2b9222cc2f2875f083615a47f487468053000c3568c2729a62e245d08acf260e1a5c14d88a114ba298c52d8a671aae345c6948c8f19d223d485180c922aa00a402a8c1f005e52949338ad71c7234bc54a84ef032a274c05d8ac080ab000c3958b8929a6428c2c086ad22aa03245d086970fc6029c5ee805528b618c202ac6e5147a1ddc21183092416460402a811304c1029e0018ba11712534c85185810e561f8c0538bcb159e12dc4fc8335176e122c418800317da0cd45db88cf03430fe497040a780062b3c0d08b39130500a60018d57214616043568c2722aa032456794510e6a306454a88651c563facae48755032a00a45608287014e18620e0c5e12685027e001809e8343106c4c841978eda395a0bcd33b17a505c668c8dae82cb18c400d40c383f2081a02ac05503f60c247e18361098e0cec0e0893f0185052e0018e57182105266d78bde828318346044133854e4b42053c0031072296c674945b14ce23d452e89c91a2e355c5678133084a462c70183590d96029c0b0816510460ce41b284c30c4213c4238866b066104ce001945b159e260c1f889072bfa2bba097c323002104b63ec83ff1291046e216820120e1045e03b91ad024d04260fc87de81eb0d6c6b8885081d35d3419583dd0419035e2168201244d034619a825481931f1c94840b99d0a220468c8fb928fa27243338ecb07e22aa430f874309ee49fa04fca5d0c66272a039c14b1dae04ba02fc3351f5100760018541035e19bc81385c0800f58744c38af08007191400140058d52139a001c007000a027c6d6801d0c0606bc1338005013e001c0398dad003a1c4c096805f2646000c0ea4073800a4c8c002809f00e618ea04fc0071b5a0342039c0730b5a1f640ce80f10c06000c30281af0cb202e429782990e2637d47548a811be2387c12587f88123179c2f4833d009e0df41bf822b044e037406b404f88ee11d448789132c1a1fca01bc1f704b1001602f8003000e00cc039860508ae001445882ab1b5a00dc324819d0a5e074c17581ff156a103c916400580e6180c0018007035e0244064804f0f0618ec38980050cb212b42f0809f0da1032603981af0c06000c302805f0a8216b405c852f0e2609bc5408e1f2805024603981af0006001c048804f1f061c4c00286d1095a023c0e485e110aa027e0e48007087a0afc7038a7f05fe4e42048c07308ae000c302819d03fe06bc30180f10b5a1f6405c852f05321c4c55a8df11432) (ReplayFast.packedGroup 6 0x15b409a807e80af1c0c41c8a5b19d21ab45318c8f22aa0324631882303261b9451e864b135a248c52e8d571a2e4c0c3bb805708660d6c05cc6130fb5029e0018c271832514439a84f91b8900be0018703107229745318c8f14b633a406486ad22aa301cadb802f1d8e3ea204ac0030e0620e452e8d571a2e00a4411930314c6323c52d8ce901921ab48aa8c631346301c5e591110c9601e449a897110622edca74924f1f5645cc6838233012900be2f381028053000c381883914ba1ab402f401f800600a401d8703005e007c254883914ba34640538e751b5e2f62053c029007600bc00f882d00061c0c25488390d5a111c5f685e1013d007e014882d0382007c01488bb005e1c0c05c8a5d107222540539350838300a4416801f005e00a401d86ad0e06111c05c8a5d28e622545c28be903fe17844178bb3066a59344a48847262102e600f8029005e00ec223882f0172178473a8be88173100444a8767279d007e014802f003e20b400188bb17da18445b780a7905e28fa00fc003007600e460f84471712534c0e0801e8073000c319401f80061ab44e58a5d105e310c5db822f003d00be014803b0d5a1c0c046803901720274017882d011a1ab4381803b088e20bc0538a5d107222645e78ba70bc2125c2ee8725066a40a40249216814f1ab43818d571a3232f405389cb0bc22f3c7088be6814f0cd41a78ba71132212a017c08d013a111c053889916f220bc4168ba7005e2f3a05cc039005202e44168003116e2fb43088b6f0bba1c94024844f2256206a05cc003088e07040018b8917ba1ab4381803b013e50744178bb7071a12ecb3e4039805200ec05c88d9011a027441681d9144a26544b084b7011a1f8c381803916f62f9c0ff85cb26f620bc5108ba927b233f419a838d045e1ef41ac9233070209640c88912807300e424888b7253a1b0201cc611088e1784356870303c62ddc5ae964d00720f245d241e38d5a0cdc20e894b14e621420ecc6ad088e355c2e5882d105e2dec5ba85e126a502e601488d9000600a425b87e300761c0c42e86971712534c05c896114ba0a6c4548a89151624044c09343096e1f8c3088021026642c205cc003171222dc6ab85cb0ea61b02017c5e12c9900a6001802f00524a3473a8c2100061d240c7883914ba296c4f98c6319d2298c64786310006063c3a486ad22aa34647dc8d571aba02e4765824b277d00a6001802f00521a34381883914ba355c68c8d5d03b22e8c7288bde83b3076431841558e0620e452d8ce914c6323c0648a5d28fa1ab46ab8d1902fe299c47a8217031211cca72815503c5085e38181e19e2e21620ecc7031072296c6748a63191e1ab48aa80c914ba51f46ab8d1902fe27cc631820d172202e47658bcf04562aa20eac6470b9d054e2f38152836f50140db85db1d6905fe3b9884b056e1b2205dc703198e296c6748a63191e297444080bb0293108468e40bb9a3222047a587030d5a4554a3e8aa9102245ea014c0bb037600a205dc63102fe00bc05d88810e06306c5d1809d1b1a00a40ea8a25000617c460d8ba315a60274018974d01d206ac3d38b710a16146437a8f2f0f46286451082a7194a33f44188d0519562ee40a48555066a275c76184dc83ab1c0c5698d571462047465e8ad5179a07e40b48b71006220c43d38bb919560cd42aa81d482d3233c0b441d59a2e42b47618460835717740188df9070d05fe01780bb110200a45f7861101d22dc20b4d5750bf502ee017809d04b500be0018029005e1d2434681bb0175040e0018d171aae1ab43818acf0dca1c3c51e803d13964c0c47381f92ace32f205dc003005e1a343a48029020628946478d57150602ec5f6863102d20b4c018959702fd05a65188d570006306461394510d5a5d343a9816925fe341439c86e5105502ee00180ba8207000c60c8c2728a200bc34687490e0600a439a8521020618c40ea81ab1502264c0bfc5dd2e9a0e1c3a9817e83ab000cb2a8fa8835705a429081ab0bba5d341c387530a164bfcb078d04835717c438186ad0dca276c0a4d74d0292149c3a98a190ab2586a0b4c0030cda21ac2408fa882935d349248e2e8207000c5f680bb81d24b82017c0030d5a1c0c6138ba1159e00a412486971072298c52d8c8f19d203248aa802f02922f740818c1f294a2b5c71c8a95032a11bc0ec80ba8207000c5ee872b0e0620e452d8ce914c6323c52e8d171aae2e8456787e302d2040c5f6863100062f74356870322aa03245d08acf28b61c3c473805f80be272a081c6ad0e0620e452d8ce914c6323c8aa80c91c52040a0b4c0030d5a1c0c567833903f246241508359197a1b2c0b4821682071c0c41c8a5b18c6298c6478a5d0d5a0a1c6ee83e9066a040c4e5414980061a5c12487030d5a20e452d8ce9184e298c64780c9005e455452e8acf035617c40dd8c1f294a2b5c54a819502921c3a0ddd0252e9906ae00187030d5a20e452d8ce9184e298c64780c914ba2b3c5f681ab183e529452b8ad7152a06540dd41ab8e0620e452d8ce90c62000c5f68a3b1d2d00be0018c271072296c6748a63191e455452e8acf28a2306439a8a9510ca0654453870f13be00bc5f681498c3220c45db83351d4209ca017d1550e1e256c5188e9704620a1a014c003260e00a401781d5029221fc3a4868d11022e2c35681e1144a))) (q (q (ReplayFast.packedGroup 6 0x3044046809d17ca17844a58a73012a22e404286c1039e190c9d381f50f4502560018c1107162122044c82d00af000c00f80c517ca028402b8c111826220404a89f514ba29fc25580850bba3e2402485bb0a42022431886670bc256ac30386b101b22802062c003003e30440508bd5182622045cc809514ba29fc6638831175e11bc29886e910c90256001801f01422f5404a8b988143000c00f8c111826220405080fb018a0f7c14840fb8006015c00f8c111826220406285331816027407593072e9a0f6453f917308c620c496895f711e503ae4408e56818b015c06281bb260d03160018057119e007c6088c131732331c52e811d03422f0a05cc8cf036d028631880578006007c608805728622e6400d8bd5182602840018bd517fe30444408a7f10622ebcad5846f20590286001809582e2304202bc01b003e2ffc02b86ff260e203c02fc32b0129015e00184b7003e304460988810fc62e6455f8cc714ba296c5328d1919d22854765923b00ae0e6c32c88492bba56dc3e38aff0afe1a7c30980c480af000c00f8c13182222046638a5b19d248ec5cc8a5d023a2f0c63185f1096e1f8c55f80b90c7201cc053931d296a2ebcb78805f0396064c35b86b90e521fcc05081d900ad02e60018c111826220404e814a814f18e4039838880bf000c00f8c11198e297468c888117322ebcb78805f085a212c15c8c6e80bf000c6088cc714ba272c4408a5b19d248ec0e58c630326192c83486fd127a1ca44a7891f1a323b2c5328a1514c6323c6948d172d7e244c920857f00be081405c837280bf26ec117825f0d3e0e0408781be80530cd435685690b6a239c4b881f90789007e00f8253005100be2f780bd01e900a6001802f031e007c39f883914ba355c6ae8a5b19d2298c647928d2c22115435691550052578c494805f294a2a5443293b710624c0202fcd191f7207ea014c003003e00bc22a818f0e7e20e452d8ce914c6323c06486ad22aa29749469611096e017ca528a9510ca4a8433186e513b600a41f78ac1066a25ba014c003003e1cfc017818f1072298c6478a5b19d21154356915501925844946805f294a2a54331864b0cbe4edc1cd8c1f0dee21943289609049200a423c82c080bf000c22a818f0e7e20e452d8ce914c6323c52e8d571aba318c68c8fb91d962164b1981152d8900be001802f003e1cfc381883914ba355c68c8d5d00be309c5d18c091b622f7a02fc0030e7e1c0c41c8a5b19d2298c6478a5d1a32355c356805f17422e5c5c8817f1252078202fc0030e7e029c6038bdd00361c0c41c8a5b19d224a430985f10e0620e452d8ce914c6323c356915518c6297402f882301d611bc432818523e103ae0018fa880bf000c02f40a78036029c381947a814f1c0c41c8d4502f2000c381883914ba34643568d5702fe51f402d89e30ad2296c6318ce914c6323c42c9633023a45544e486631252219c74f8bd71776118c0c69685014e080c039840721ca0e92053c003023a2eec5d389cb09b200f403984ed1e6a03ea017c003003e1cfc01780a701d61a94381883914ba355c6ae8a5b18c61e840e0903f03c73b2411a835e83831ab4381883914ba272c6ab8d1902fe3b2c09585b5148226dc2b489d1023a07040f18f2e83831ab4381883914ba272c2f88bcd14b6318c5318c8f0fc61cac4188bb90382118c24d837d23e2165c11980ad0f923aec3a341c18e0612dc0e0848706fa08cc473822683831cac4ec86ad0fc601d43e495210de904ae3b88e5681d71c0c41c8a5d023a1ab46ab8d1902fe357452d8ce914c6323c4e48d17003e51f48aa921503823b2c42c85690b6a016c31483f10cc63b1c490895b13b225c44f188671d3e0a240c6801b0be203ac095820320d208dca908ddc8407179c2ae86228257208c104812b0fb503ae00f8703107229746ab8d5d0d5a34640bf811d28fa296c6748a63191e455490a81c11d9621643318ec710ce006c2f884630ad227644ad84b71396136410b824901d6377492492ff013a089c101421790ce118c1018217044f01cc31c972e842f027487d959a840720c463d41c18e0620e45318c8f14b633a452e86ad1aae34640bf8c63003651ec42c963319b104ae0ff891521463c2c2798742814f000c01787030d5a007c39f883914ba355c68c817f1aba299450a8a5b18c633a45318c8f139212dc3f18ba3172e51f48aa92150256208c34085f1014e3e345c78a2903be2134207816302ce04d40398d75171a064c394864b0382253c4e790690492080c36581e389e6143a0ecc56d0ca601fa0e0cb8d10462dcc497822f070213e405685ea826b19642f386230d3e0bc42ae412b8006007c5cb8ba30e061cfc41c8a5d1aae357452d8d19005e12dc34080a71f1a2e3c0ef884d081e289c03984072c3e126c09a81038ad601fa053c003172e2e8c38186ad0e7e20e452e8d571a3205fc52d8ce914c6323c42c911128fa1c0c2188d1c812b20c41ee85832a56012431582390255015e54a96850f4e02842b6875100fe0a7409a402f800612dc3f1801f0e7e2e846038c270e061ab441c8a5d14c6296c6ab8d171462323c6748c6322aa032400d85f10052208c981809507de00bc4188bb70326192c372807920d2278c4b88285014e1cac039805725fe13cc2f580a9015a325c8f8840f08c652d420480a1053a) (ReplayFast.packedGroup 6 0x15c256808f052206bc301819d08ae07d4356805b00ba030c2d696531d7a29fa061c3ef096e49045368ce910ce118c11385e124e602c619a84d880bb0fbc35684b701e201745368ce910ce118c11385e109b6136202ec1f50ee21dcc3ae80f107de1ab43008ecb07e225a40588541066a01bc14480c3150229fc4a589b903f20172061d23b1c5a1bf2058cecb012a1dc43b983ef0fc6029c058884c81331d741f787e3096e03ec113405b88ae07d417580990eba1eec0814057803e0a8400f819d01f21bfc14881af0c06115c0fa86ad0e0a181402f805701e216b4009810d29b20fbc02d8a7314ea29b44c98a3519d25b9c655923b1d3e45cc65a86630d9a0804061405b87de17c40fa86011f72221476585b500b613744b889db02b62a0453f8e1f14625b9c65590d71a92168427b852682b748ec74f91730cc620c4394847f0a81015e1bc86ad08ae07d4300872b00ae04341f780a1109253647d08a730f8a1f1c374899514fe262c4188541066a064c1c0870f0e52036c167896b03f2245c1ac82ad0511043622b81f505d60954052c11d132a0774374924e80af1cac38286050fc612dc0fa86010d8a015c17580a1014a29cc536898b19d245e407d40a58cb207d4300805705d61dc43b986ad0fc612dc765884d012a103c062899701f629fc5428a15014a01dc4188541066a00a44a540a58c021f8c32c81b3014a1ca434f81ad021a1bbc0ad8540836701d40d980a50d3d03ee04a86590ee21dcc91d82e7014a03ec3948a0f1fc903165098a8124760b9c06240578ee21dcc08e805714fe025491d911110221e7c39440f9803e03e40ce40038006187220ac0030ae50e76001839c8803000cb0443f3800623021f0c0030acd0f7e001854e878b000c29d414d80060532038c00300e10e960018454871f000c39a438d80063d121c5c00325bd0e1e00194a486ff000cae8436f80061f521b2c00327790d7e001930086b7000caf1435180061f4a1a7c0030f9d0cc600188968647000c7a0431f800621e20a2c00302890c56001974a8623000c8ab430d80064a82184c0032d010bfe001895e85f7000cb6242f380064a32178c0032c210b8e001885285bb000c42042c18006230a15fc00309510ae600188ee856f000c4be42b180064eda155c00328a10aa600187488543000c3a2429180061cfa147c00328e90a1e001941a84e7000c39e426f80061cba133c00329d109860018de484b7000c37542578006538a127c0030db1092e00186a08473000c34a42378006114211ac00325e108c6001868c8457000c56742298006306210bc00309fd082600184d283f7000c5db41f5800619ba0ecc00317b907060018ba0837f000c5b741b78006307a0c6c003180d061e0018c26830b000c5f64171800630420b0c0030f35052e0018b888237000c5e540f980061cfc0d7860308ae19bc35680f901e216b40098c4b020628a45398a7514da264c70f8a3519d23c8c3648cab2dce0324147886282071ab419b811d083a07745358a2514fe489c8aa8ddb019244440fc889c81f3000c0d786ad0fc617c425b873f0c06115c337872b01320fbc050865901f23e8442494d9142229fc5398a6d0f8a1f1c433899302361b2436381f902c2040c0a54161800619bc4248a6d138e15e42868ac90c4617a40c687de829718042b484dd11ce1ca476384d881f3000c30181af07de1cac35687e30be212dc39f866f0c021dc407c8a7314da29dc70f8ce9142a455406480fb0207040c37e89fd0cb20f3c34f81b90c29040e763825481f719646748867138e1dc43b9805b012a278c3948ec7031a080c26c40f9800619bc3b887730c060fbc0d787e30e7e1804765884d012a02c631489350ad2196435680b11422289453f91550192031643380a50d261ca2058c9d10d5a355c0588fd71396143c58e88e68163272468b8d5701620d441a7902b23990286113807309361a14081409980061ab422b866f0c020bac19b811d083a289453f91550192444438780790e5224844b880990142212c3df922714e629b46ac894b19ba35bc0b087da8143107419b8773012a3b2c53696a31b0233740b0940e8133000c337845705d610743008057012a212c3df922714e602fc100899312c902563b9888e80af107419b80c12d45007e001801f157e30445cc8057181a063c44a8c4514ba298c5338d191a2e323c47a84fb012a111c0cb8ecb0ad218a426e894301321a5c0508bd5286231543ad80c517ca1784a76803d223a0d641d6855b18e20c3c0c38700818b20b404a40a1812a20bc0018095088e007c6088b9900ae303444a8c4514ba02644168be50bc222ec55f8d1909f6063c0cb8ecb0ad2296c6318baf2de2447446b8b81147e021204cc003003e304402b8c0d112a02546228a5d1a322ffc416860d0131025600f8b9900ae000c606818f1826528c04a8bff182222546228a5b19d202844c68be48143000c606818f1826528c04a8bff15ae304444a8c4514b633a48de819514ba346427d8631032e3b2c3db96bf23de08a204ac00315ae304444a8c4514b633a48de819514ba346427d8a63191e366c55f923b0c1a3b2c16c96bf0ad20b8c044c9d903ad015e001801f1732304402b8447011a03e46c6809d01122f5444c8c5514e6252c2f0836e8113007c02b808d1b1a03e40448003088e)) (q (ReplayFast.packedGroup 6 0x1feb7b831c80b7007c0fa87950b82115c07d819c803b007c0fa819d08ae00143ca87e3006a20c411885c1035e07d430085410f2e007419a806f0a62162c0918edd046602a410086310bce239c3a1897b062645244df8d1910963b2c3b883f080530cdc08e8469137e29fc433914910ca3b74a9a8acd05b607fc1008834800f122c0e7864307925bba002c01f035e01fc25b8457033a07d400280f10b5a004c003860503fe4cd450c8a2119d2330c65289c719fa26849bd8d051992150441884ad0cce178426b886a800f007c0d78005002616b4078819d00520aa403f887f006a115c1958007095a199c2f0809905d6016c2a0848b078e55d42714099803e12b42f08667002616b4078819d0d5a115c30083372b4a0f9c4c282ae800f007c0d78005002616b40788029055200d422b800705d620c42a0833525a2191c19585dd2e9a1c9444f8c5d08c6126c649867b044a3cdc138405b866a1ab4820928307ce251c10081f90902081c51a8d04800f00d400f819d0d5a115c0fa811d083a28940d5850b1bbe3c72002c01f033a1ab40d78029055201fc0fa84b7006a115c02d8605013212b42f0800705d602bc2a0848b253a0012057c6ad0fca211cb26409990fe02640d082ea813318140ce86ad03ea10741cb825480b700a415481bb006900a600f81af00b612b4014801f033a07d42d68ebd14fe01fc0098e968053007c02d81af054200d400f84ad033a07d435680990c62199c2f0802910922b245398579286500a600f84ad006a067422b809901ce18c42f081f501ae1ab425b8601005218140ff85cb2c9a489c50c842f19d2330c4f989490ad245b48bb80c9007a2b04291927e8053007c2568035033a115c39588cf0132039c175863103ea035c3008169065602bc1bc8ed702ba073421d802909d60f1c2a040e783ea1ab419b923714e6074c4a54099803e067435687e30e5612b425b803508ae07d43a987730ee201fc33385e1013202bc30281ff01ce25d44e58ac31b0226142a0840f09a21882073c3350a82122c002c8cf25a20ca421c8004815f5d3401a40998d5a026203fc6310069016e00f81af00b6007c22b8035033a07d407880d70fb2115c30081f50b5a3af453f8a2501e218c400991731bb645546f380c91d3e19b4453870f12d620c42a0833508f23a8486b88e707cd016e00f81af00b600d400f84570c6206740fa88310d5a150419a806f109249cc5398a6d0bd2179c4c989971c3e33a4364819322aa042202dc035003e07d40ce87670a5e18c43b887730e561ab40f3809880530fc403783350d5a01fc0148995144a016a04cc45703ea18041758711066e42dc5398a6d03f2252c66e815280ff20944a389cb133a323c02dca7f225e455437e4035803e115c02b805b047202341ff87d901e200d430181f5088e20b425685e112ea04b44c28a6d13122144098840f083a101c171405b803e067422b805700b614bc0fa8603088e282c539899313e207e43b38a490d5a29b44e38601105a12b42c785e1131240ac278894b015e2baa02dc01f00ae02343ec808d01e207d422b844707fe1ed49394057803e0a8400f819d035e0a4402b820900b61f8c0fa87950b82180c22b86010e0a01fc5408a7f150e262c68c88f51f722214765884b00ba18a4362897912460d641b0921d06763f1a03fc6ad03ea1e542e0860308ae180491d892900fe023c2568d91124a219c173886301320bac23180130dce31545398a6d1b1e271c07c85e11312252c30380af0c1e039a07cc63900e646aa03fc5c10c0624a491d87050d5a1bfc0fa879508ae17c407c807f18aa29cc4c981030b5a004cadb917319524c4c2388cb50e521b344b5820103f20a12081c4570c0617042f880f905d6181408186590c7201cc31e8ed700d2439419384630e6e2052081c1f10b8101fe2f880f905d607d430080f10d8a026432986590c7201cc03f863d0ad63604034833521ca1e742a0405b80ae082400f81f50f2a170414881af0c06115c0ce860100b6023c25686ad02062a0453f8a871c3e346447a8fd500ba0bbc39484710f8e457496741038d5a48ec4948d9105ce026438790c318aa489c53981f91c3e0fa42918501007a1794939405b803e180c14880570412016a07cc92903ea0cdc08e8e8708d224944ca89bf0b56420c7d2893b048a1ffa02dc01f03ea1e542e081af08ae067402d83ef01f203ee07885ad00260f8462a9227189632a49898a7314da07e470f8ce901920fdc74f40f983ea1e542e0845726561f8c2e081af03ea48ec49480f9218631549138a7314f2080470f88f501921bf44bb8313026e452207cc7e30b8206bc0fa86010ee61dc404c86530cb218e4039807f0c7a15ac92b806914e629e48728e1f11ea118c3ce80c9003a0b2a04cc7710ee61d4c494923b2cae218c0b781b50e521e9c1f8805d03d629e42e188f522d5015e00f8057054101767dc88851d96137202bc05d003e015c22b808f052206bc0ce81f5013202c62d680131cb5026607d82eb0e0a181435686ff095a023c14881af0c0607d430080c30ee61dc43628099150229fc4c589971a323b2c314892301f2150419a89cb06ba17843ed92d5044d026625b886708c602641138ecb085e178453680b11b0103ee38286050dfe0a440d781f5014a150407cc23d0cf9017600f82a1003e) (q (ReplayFast.packedGroup 6 0xcdc7d391d512961f1441d8a73246e3b2c04a40c58c6200a2032c67108fa219a014c02900ca0fca061c82d030902262da856912a6030a032c029000208e425b80890422026c0328b971576300c0f78bad16fe4b945b28c45066a1c5408394b914ba298c52d947b1a32323c631838101ba036c18d8e2b1d421adc3a38fd30ad1019625b80890136094c3098064818708147858746817308cc750838101ba2b9a044c27f0053006c044802903f6026c41681c10d12052c000823928e6298c64781b7066a296c631822f0702036438483a5070e2a5437d865321c60ac2014c82f0136000404481b70e1207043448239074a0e1c01440898036026c08a84b7020a20b4032c065000208e413783a501122e5c55d8b41180607bc5d68b7f25ca2a54a398ad7020e298c23f947b191e1bec0cb884e8113019400080b920b6202c5ce860d152a4f5c56b8a630112296a05cc0b90c1a0194000870928e61ec456b8a6314b62a54044cd9b191e33a433086630f621a648fb80f30e1e2b041178088817301940008bb3170a51cc3858335045e52e45318a5b020e120423f8d29191e33a4010c5a70e1e244c47e802104bd02a65e38b850e161c52053c4dd11c60a0c3f8409b822a024a04ccad7036d024e019805d952e007a014ca9510620ac2003d5ff0136115a000c001006620bc0008033072601740498457000e0de41d783ab0c0a1704195802907fa1c64ba688cf0f1e05140e684930eea13aa014c05d0126001c08681af033a1ab422b800106f20eac2e088cf075e1814256860103ea00cc1c981bb2e9a00a42d68873066e107431888d10bc2199c23182c6800f024c22b8001000e1a1c0548604800f01744678093035e115c0fa80010066001c175811d14fe233c1fc93a70132118c329801310d5024e053810d0126039a053c001014e3d7c054c10d00ba00cc1cc872503a9029e02e826500ba04340498b9317460bf40498b99000201745d181c1110200cc04c86352b750266467811281270174086800107661a2407b809916e200041d9868901ee02640df88cf065600cc1c98881014e02a41fe809301720e7453f917308c60514ba640b989162c4a053c00107661a2407b8099037e22045b0803316ce1ab438180b905fa029a05cc3b3037e0e4c46786890656022c1ce8ebd04ea122c5b487531b0a02e2053ca7f1476218a04cc8cf06560004019930b0bf6073c24985d50b66468ca02405d821a19f40868129095a180c0d7845703ea0a44000805d014e1a1c2e080990c09029e02e8129052200040198393152e042c175848b03523a2a02ec10d0252067404784ad0c0606bc22b860103ea0a4405385c10f2a1064175805d0b5a373cb29405da6561ab400087e31252595c433837b0e521c3c23184bd01f201742f08a7314da29dc4a589c7142a00f430f869f0aa20f3a053c19d0d5a180c0d784570c0207d414880010066048c36e810b0e0a0bac053838d0b5a09d426f40a7896e1ab41b687e3014e030c2f084d90ee21dcc5368ecb00ba2134062834b129504a6086801a82471c9411e411f9a323e348888858821b062c000409f888e061411485e10d6a027a084c71720ea14740be854b0bb21052081c25722da061207ec11f101903ee0e388cf0c865bac86940f5838e233c2ee867f0d5503a693586e081cf26ac5c940d78c2206fa060c335057902a646787190656022c05440bf97760a7c5bb40a98ef604ba04cc0a90b5a03c404c965281531dec68a40a58c7a01a2000caed000100c614882b11d3e08a200ec63d0c7201a2002d1731d3e03f46ed4001803e07d40188795000a023400087d90b5a115c1ff8035116e111c0ce8601003a181405286ff0bba5a0c34186ab25a20a9c193881b1b0e1e9c00880a9038a0de2052c01f03ea00c43ca8005011a00043ec845707fe111c0ce805b905a12b42f090290a1600ba018c01f000a023400087d908ae00d40ce801d11b2181200ec3ff088e07fc38287b520810016002801f035e00d422b819d03ea180435687050c0a007443f823100625d3407487a70ea60de402d8541066a029417581bb0b5a18c496882a7015210bc05f84ad0cce17846f1894b090211fc5028adf0c3d02fe96882c323463174057c49b243e389c20540a990a203d45398a75017e03044c58a3506b2111465540a588ae0cd4ba6875300621e9c0fa811d083a11e453f886b0c6206ec51785ac80b700d4ba6875300621e9c195801f033a1ab422b81f5078e00a404582eb1b0a0cdc08e841d0b5a29fc31888d1145e118c435401d803e00140d78457033a07d400e8541066a016c2e087970a623b7437486c5169102666888c5480b7007c0fa8457035e001400e8541014a0bac01a819d0e0a1814ba681bb0b5a0f6453f917308c63174968401d806a007c002819d0e0a18140d7845703ea007417580290b821e5402d80f10b5a004c1ef8c55195229cc5368a79131633a447a81332a6a218c8b985a3040e0ce4094405b83ea1e5422b81af0c0a00744188631013212b2014c8cf2e9a0cac1e3848b0c86051200ec7e303ea047420e8a7f0052170446780312e9a0f1c3d3886508c62342002c01f0542007c0d78005046207d40ce84570b821e543f1802900b6007425680350c62026633385e105d607d4968884d069e1e0414b8a6d0f4e1d344e3854d0c3d) (ReplayFast.packedGroup 6 0xbca010c029009200ac00082f300422e8c82d8aa30e0e2e3c0538b93152e2dcc318803f0cce17845408a7f1c3e34644e494ed1fd62394310813d0e8501260108009006600a434483b3018a0124418882f17de178403b80b5182501de38386ad0ece0f8c539884b06960d54820404980121a2454b80210e0e002434483b3018a01dc053807d0f6200cc24580290d2e0004b668309157e3a5c33385e1150229fc5418d8f1a32366c74c804909f63b2c06c86070a4214940658127263a0c048b140a78316002203bc00907661a24019802900ee029c41780b58cee2dc2053c021001200cc03b8831018a000405385e1105e2f341bb8c130d5a1d9c4a4898e814f20bc1914077818a00243448021006600a403b8831016a29fca8180a6816b02d4344407790ba0ec4019836d0002062c03b40b58cee0e72053c6770c6d01de3d8870727f20c8c08e8a2514fe46f4a5780651a7217e437d86f503ca2272004c02100521a5c25b800100122a8c015880b1746331c82d808315ae29745318a5b152a34644e48d9b191e33a40ca80c5007e065c3db8831171a072c75087290e1e239c4ef8075008a137471586b71a3a15740b18624808b331c52d8ce903961bf44f2897714c6065c6cd8317008a1fc203ac76f0fde0acc425401194b633a423183ef096e0db405a8ac107aa1d4c126955f002215940a883888013029c06d83ef003e1afc01080290d2e12dc3838c4514ba298c52d8d191a2e27246478ce918c613ec06281971d960374073802307e215a4072845b00ee1784a76803d075a446c4e58075152e002446b8a5117621244044d5750b8a1012004c009004615a401e8629124616d44a984dd13622dd4102808901c6042c1b94077988a297468c84fb0e0e065c7658d17004613744d88569096e1a5c1f780dd14b6318c5318c8f1b362fbc5d483351d423f5c473911b020e2f9cae781810172454c243807701f102e619a8629124616d44a984dd1362249c10280b906e62504085c3711976121a011c023004a0dcc55340e5818a00a406d80a7096e1a5c01083ef01ba1e9c3d481070bc2039c6228a5d1a323b2c383819709f6296c63184dd0ad22b9c02e80e511761244b5d95b517622e0c19a88d7139503965dc8b8b01ca49ba083cbef17ce22ec248896281cf12dc34b83ef01ba311452e8d191d961c1c0cb84fb14b627cc5318c8f1b3627241b6848b105e2fbc56985e109ba0fc42b489b112d2116c02e8b8b01ce53b47f5803d0e8e446c1458075090a041c3328729060a08b417441078bc22b4c38380f90a4a184437d860705aa2dc207cc729060a049a03ac5e100ea19a409c90f681cf1e9c0c191b081bb311452e8d191d961c1c0cb84fb14b633a45318d9b0f622b5ca8187b710c6065455984dd13621ca48f780dc814f00a406d882d018a20c42f883ef00421a5c25b8707188a065c52e8a6314b634646478c6309f63b2c05380e7171649bc5698bb9045e137419a837d1362275c0c88487063601dc0eb40e7988a297468c8ecb09f6296c6748d170e0e065c3d887b710c619b4073833503963eec01340e7988a296c6748a631b362a9c26e89b101b9029e6228a5d1a323b2c27d8a5b18c6298c6478d170e0e065c416801f0d7e09240538ad317720cd47eb80b916e255d407340b9866a137438380b90111039e12486bf020a039c416846315a62ee42da8629066a254c491837d06e208cc1028372814f09246228a5d1a323b2c52d8ce90e0e065c1f784b701061ec456b87b710c619b40538bb115820f543a9827925a1029e6228a5d1a3213ec52d8ce914c6366c68b80a681cf073c1ee82b4814f0cd47dd80a681b70084014800101b62a8c015880b17462e3c66389050c61036e0108029096e036c02e8c4514ba296c68b811d18c6344c5bb8bbd01ce31ec5d280f3845e52e40ba85072435039e34b84b706da20bc3838c4514ba298c52d8d191a2e04746cd8ce909f6344c5de8bcd1a721ec456b8a950ce22b048d6947b024d036e010802900ba311452e8a6314b6346468b811d1b3633a463184fb1a262ddc38380db1d96065c26e80e718f62e9411794b9105a486c5e681911bee0f5c39440e78e0e065c26e89b10d2e12dc1b692c301bb1c1c3d88ad7152a19b408b848281b7311452e811d0e0e2ddc52d8ce914c6323c2f88697088e2f343d88ad7152a06544188c7b174a08bc1eb85a70c31029e38387b123de029a05ac3ef05a656d456087368153073c2239575065e082a010c001173a00a425b80b50d1251cc5c280a9003e298c52d83ef191e33a4010935120ea18c4321864725a24844209882d243e30840ac82690c2e3052010c001173a02d4344947314b6318c5318c8f01520fbc5c2870b14ba2b1c25b80211842111c4178bb3105a0cd411794b917d23f5c90d81750bfa038c2fb81911d9255543a389b3090d00860828001173a02d4344947314b6318c6748a63191e34a40548b850e1600a425b80db176608bc08381cb2c66008206dc1cf019b55d419740b580ba00cc4178001005201740198b9d07662dac33b818b17d203340e78a0310123a640248c0d0d5a20dc5638c21018a178406d93f7091602d44e5834d0696037205ac5e10cce03644fa8a7f0c0e0dd429080b5019600641c440dd8002355c68c947d287e003c27682811f79036e2f086670d5a))))) (q (q (q (ReplayFast.packedGroup 6 0xe1c001883105fa0612016c001000a00b4179802f152e3d7a017c001005a00144058021057e20e452d8ce9106200fc318402d805e00b400280f700020afc64c9472805b000400282bf005e00b441880f700421a5c5ec80dd0c6100be00280f700b900860008005057e0e9401081f50f2a14bc3d8802f00671e5c907402f80020e940108831000214bc3d881f5000a1e5415f808f1cc1008600083a5000a18bc08a802100470014000835f0131008604d8001074a00143178115000e0afc11d8c4514ba296c6a28d191a2e33a427d8023056e05e47658663004247bc47f8ba6800f001400090fd15ae2e72002c02f006620bc002802f006a001c02b8604806b00d40028001035e0aa402d802f006619dc368883100c1016e002802f0066000401ec82f054100d60178033105e001400082a10002001429781af0f62180c01a808f000a07d422b81af095a296453f811d05d6346428e802f00fa00ca01ac18b005f001401e8447000214bc22b802f105a12b42f0882f0a820cd401a85ad222a024a01ac05b007a1244044803480b700f42238005005e20b425685e108ae07d4175841d00b616b435a8f99134d016e00282eb000a00f401a882f0a8207d422b811d132a0cdc017882d095a4b4402d83790182024e54b860480b71e1c41785411176073c02d8605190a118c05a405b91760c9411f8ae92b9e3e1201ac03d088e00140fa80010472115c01a84ad0bc2016c02985ad07fe1ad4939405b805e016c01e8447152e14746d3841514f6019c2c388e90dc1016e017803d088e00140fa8603000208e429784570c020bac3888337023a42dc5398a6d148a07cc4e38035095a023c2c785e1131241ec2a6894b027604f435b86b50d72147416787f30b5a141436f8ae70ea61bfc38f87ef05b218141858568806b20b401e402f800a00f422380010a5e115c0fa8035033a063c356876700b620bc4168541095a0cd42f089cb2082251c8148a25040228d401785ad0f961ea41f38f2721ae25cc815402f80020014297803d08ae016c175882f0a821ab4223882d095a178419a89cb144a055c0fa87672052142c43d8605092222ec42e84b7005e0de46f19273014e1e9cae786f503021494266402f8abe103c017405b83ea1d9c3568447066e107402d406b85261022024c4391da500f600281af00020a8401e82a9009212b403580570c0a0184002837900d6000415481af0a5e115c31895030cce2a0453f89971a32024c06085408127001400082a10a3a06bc29787b100f9018600080050a5e1c2430284ad0f62115c30081f50152540c2f08667150229fc70f8d19139228c427d8ecb0126014c2d690ad06760182049c6470a3a29ec10e874f2a7a1b842a6849b01fa189a035c00105420aa454b86d080930004002852f00ae1c24302803d009255d40d787b10552115c0fa80d110624b442a0822f1c4a118c76985ad0b0a0a3202bc00500022a5c1504049800a00040d7852f0f620aa422b81f505d6077412a403d80ae00143018001055206bc29784570c0207d43d880490c0a1c24368806b095a023c52c8a8114fe2a0c4cb8e1f1a32366c7f594ed1d9613ec16c851d07e215a44dc803d1296235c2a0807d80020aa400281f5069e21242078753043a4cfa035c06b0002001415480490da218140d7852f0f62085c02b8457106215041f58335045e3894231800508ae07d40009075017a43acb51840f081209ac271406b8002001415480490da214bc30281af0f62015c10b860308ae03444188541045e0f5c712846309020004002852f0e12001422b80d1000214bc30081f520ea147405e96a3081e10bc2168121100209ac73884090ea6014c03586e1058a444a024ca9700ad00e623e917a805320e4a3d8a5d14b6346468b8ce918c613ec01187272c660022010d2430e522a7c26e40098f6e065c0134005800200a400481c1036e001443f82a90072111c01081850bc201f4344814b003e01240fd911504524f5428e821d0dc254f416080d7039e49ac9684015845e297452d81751396318c3d98015070101f6049804980920012010c00100420012015c82d001d0046418800f8c220612002c001001206dc0e0822b096e003c344814b188a296c631802b07de0014417882d007207ec0798184800b00ac1f78001001206dc0e0800f0d12311452d8c6319d2298c647801f02961c1c1158029096e0e1c0c38a9510ca194c0ca807d030a199c69c8175000a00440fd407d906207ec1178247243500ae0008009036e07040078689188a052c115811b049e0cdc41781fb297211dc41687930309003e54b800e80230044114400f801200040db80290382007c0c58185006620bc1c38187005605c4383822b001e289453f830d0bf2218a007c6ad1aae272c1a686c90ed218c40078523133500ae0b885f50be6295c71091bc8013000400482a9112a00ac0008077905a4d42015c00100122254154833110fe00a401580770d122e14417801f176601f408e82dd0922073c94e92d1016b147407440a7855256d41e2407d845e000419883350e16007c44a8be9055226545128c852436118c2fe95050df630543d38647078a29eca7792d080ef0024049804980020dba015c0010012008641682a880130024019802900020124010818b172618445ac81cf019a00a401580010cee) (ReplayFast.packedGroup 6 0x323c90a8a5d1aae34640bf8d5d14ce23d4002802f0176047c019806502922162019cbcf17c6105c234953501c100be00f82310e06331c52d8ce90d5a298c6478a5d1aae34640bf8d5d000a2ef45dd8e2903c1007e0008005003e06143089373037d007e000801f05222204002802e803f007c002820a803f0004002801f0066006c01a8679260d00d60008c1317ca006c33383bf1e922a543d393c929463b5c46786912dc900ce31880050035007e002801f17de0504000802f97de23848a0401f803e0014381883914ba355c6ae80bb02c9007e0028bbd003600044709462800f000434888cf077e022c3a9809d1b0a2062002c005000e4c1c00f811b030e05c40a586ad106207ec133833d13fe3c3c56b94b9133208a40db8231191e38ac014c7a70391007e0008007260e001400f82310552226444088950c6223845698bcd18262e2c5b886ad10622ee419e822f25a20a9c017881d1c5600a42d48a191442318c4a489670702043c048402f845e1ab45128a2d1396259c4ce8381021e097c12e81f711ce32147db8054805300045dc8c130d5a23840258b8b103a38ac29087a726ee07242858f2e803f001c983883914ba298c52d8d571a52323c6318d5d1062007ca688bb9179a304c5c5881d1cea12dc19e86ad045e432464281e3070238ac4e584770b5213e405689130e1e00dc3a3401f9062001c983883914ba355c6ae8a5b18c633a400285f1003e18c4014802e803f20c40039307107229746ab8d5d14b6318c67480050be218c4014840101ea007a017d30714ba355c6ae8a5b19d2298c6478b7717862eeca3e92152192083200fc4b714b633a45318c8f0c8e10045bb88cf04d22f1476b8d852dd1001e0008005000e061c00f86790461007e0b886ad0e06046c11586970be220e452e8a6314b6323c6748c63295e455441881fb067a3c6c9278193139608cc2084007800200140108831000e08c415483d10656007c95381a701ea3582010c68f0001007e000864326b1001e0008831000a0084003801f25a2019c8e8840d005e1c0c5d78d2b14e629b44cb8ce9249e1ba471a402f955e02ec5ea401f800a008441c8a5d1a3200bc6098e751842007c6958bde803f007c000402f907229746ab8d5d14b6318c6748831000a008400385f1005300e405d8df7175e23cc19e8479249e02ac7eb814680430004124840115562f345e187e3110205543818bbb003f20e41958a5d1a324b4472b81df08921d4c3549006800f18c4002c0030be20a44418801f000a0a6c9838a5d14c6296c5328d451aae34644e48c8f19d228546ae8029000e10045d28bcd16ee2f045e187e31bee51f44d090c91d8e28dc8fc86591552059c0b1802080534c1c148829b14ba355c6ae8a5b18c6298c6478d19005200bc5dc854717162074356833d02563e348648e2b190a13742d4890e805f4c1c148829b14ba355c6ae8a5b18c633a45318c8f005e2e044ff8bae805f0a4468c8f4b023e2dfc4ff8bac805300049838291053629746ab8d5d14b633a45318c8f174a2f345bb8bc117864324763923b15523474207842b1776484cb0a401f8522046c0c38171031a07ec13387031072297452d8ce918c621948888613015500161248291003e00142df80010086114a00fc831003e00a401680070dfe063c02f8452800f0a4441c8a5b19d2001c6098bff175e11e46834007852220e452e8d571aba296c6318a63191e3464003841f084202ec5dc83a518121ab419e87e3025601040f189cb0ad216d44738a41099100a6418829117aa2f7c5578ba70e060cf40a48028805b000431c91d0805320e452e8d191e96296c6318ce914c6323c08f885903262eb200fc003052210045dd8aab174a2f345e08bc30fc61ab43818839025629745318a5b14ca35146ab8d191392323c6748a1502fe45547638aa902ba34740ef8a29081e059c0b18ed7003e1964010c1350249007e00083d106c647442b2963a800f0a4468e400588022aac5e68bc30fc60552001c3490003007c000852f000600a40c74003800600ec003801f0a820cd4000852f000a17040fa87f7088e008425685e1005a06740178a731316265c4a5924d03e6451c19a878b0c0207d428e86df0dc21c7c3a9860522ce235c3d9870e805f007c00181f5000a170401d8001057e3942016c6ad197e298200fc02f000a001c3fb801f000600ec2238001005a08ac0db81fb25ee0cd40108185013e17849ea80151a2a052a016c033000600ec0178427000a001c0164033800a001c3fb801f000200cc3858a97170900ce001803b0002001c0178427000a1fdc15f8d1c805f000c41680030076001400082bf17b2001c3fb8c45174e0cd42238aaf003e2f3c2f08015152e2de2011c6ad197e3702010c82d0005001e41780038002001415f800303ea1e5429781af0f6200cc00181af000214bc3d88021106212b4011800714fd00a654b87088047000400282bf1d2e18c2003c0050b82115c0fa8001057e4542001c001000a0afc00187f7000e061c5d18c21060e2f7a003c02f000600143fb8023000e00a42138005005b1fdc000802c805f000c00287f7000e007c0008a97047500a600180050fee008c003802100020afc5ec8ba70e0e00a4318400380060014414800118422f7c5d18187084e00b615f8dfe800700840008005005a)) (q (ReplayFast.packedGroup 6 0x1124b5e93e1238e124c10785ed1fe6020206dc8e11e8d036600088e1003d03465c583bb16e1033600a801e81972d741d38ba4803f007c00d40c5975a0e9c5b2405d9efe000200fc001003e0014418805d26e63d1a02ec00500020cac148839326e61c9493b91d10c72176428c859525f2205c2f787a702f6103c6d4805d1cc10026a2d8008817f02fc00040bda3a2000205ad2130001029e96c800080fb4d443b3808480ab0a6472b40158cf20002002c005002a02f2027c5230a020e0c0a74015800201f4027800500ca0afc05a800110de09ca002c015009e0014258807d0a3a01546228a5d1a3200049689741112501560008015009e00145e380a717b1005602780050962063c41c8a5d1a322542002c04f00aa225400a8005015601da02ac015160a0004002807d002a03040278a97105e4dcc41c8a6314b6323c6318055018a20b4308804c818b03bc5ad40c18002147405fd74125a101565e38bb316d62e1419e82bd0e3900560008005009e005444a937300ed0056002804f00fa20bc0c7883900aa297405f84471aae357441680010c8639d48e88baf17ca2e0419e8014817f39d45e1405580024dcc0278077000900be11c8a9700aa00ba055cc410001013e02780ab017b02ec00240ab809e02f40a580bf01560764002808d04521ad408d8447017207ecb1785e1018502f60278005017a02ea05fc0bf0156096c0278005105e09ca05fc04f07e602f600080ab093d010e02180008157013c00280ab015a02ee01581be815b238400040ab809e02a61f98065a6e60002027c07d04ca0014046804f00ca22dc05486ff260e177466a86830e0600042ee88b7011a02745e18bd5113247ac20b8a7911ea1aac0d684c3054a0bb44188084815302ac002808d009e027405440ab81560014046804f00ca363422380b9015a0a6c44c8bbb17aa2de45d3822f067a20b45e785e11396265451290e124a102b652d8c6314ba3464002808d009e019405c80ab1b1a0274223882d2a2a17844e580bb067a02b45d340bb800234646ab809d17862eec5e28cbd1ba207cc20786f08173000405ac223034a48aa059cb5f0c222c82055c005011a027402780ab00c902b644c91ea81570264054ce57105a027e44c809b85c22f3a04cc86f0001019603293070e060004128880e80cb096c059404f800200140468d8d013a111c032930700fa2384417804b105a0214a329371067a013c044850b25fe40a450c85e118c6226a044c00125a2112445c86c1059a177404484990d0652fa044c00125a2112445c86c105920224273404f800223844179371067a4b4422482a711721b04164804b096e02343f1844708c6139c044850b25fe40a450c8a210bc217a42f38ca518c6259c5598b7b17ce2d84682804f045e043c92840898bba152c35187f509e901f6129800480cb001401fc8d904a5001601f8065030e095c04c8065030e00fc12b81d90462001403e8ce504e501f600081870ae2052c14f8a5b19d245cc7c3822880cb00fc118800500fa01941d28c210e0e015a032c00100fa019401f8231000a02240538aab178e1c1c56b819705f211c4106408997762abc5ec8905188901f6000803f0462001403e8bcd17be02245dc819f067a52e45c58ac516e20e7c04d408997be0224000409b84ca302203ec03f013e067c1188005015601f47c392a5198e026c5368d2a80fb02ac002807d19ca02a2055c03f013e067c118800517762e9c19e94b919ca2de204fc00100fa019401f8231000a15c404f80a908ba4a9414f826516fd02a6032803f04622aac5e280bf16ee298c6db870b191e1d943b1937b0419027e00080050ae201f4032803f04622f5c5bc87bb0e160e6c1328bd280fb3e1c002406580fa0194000807d007e027c0cf814d000a2b5c5e380a7987a16fa04fc001000a20c401f807d046230f46638a5b19d24cc431882950f62098204dcce918c638d48b9945d0dd21b4c0a18bb081232a4c000407d8c62000401f8231000a01f45e68c0901222ee40cf833d0c2652e45b88ac5171502460008bcd17be02262b88b8b0e1616fa03ec005160a00fc08a819f046200146638a5b19d245cc4328f870da616fc5eb403f807e061c03e808905520e1c0db870715ae2a541338667011720c40c24089800a0994000803f000a12fc0a5807d030e046c148818d0cb202240fd89ff1c463c6a044c03f10620c7a03ec631007e001403ac03707e500fe002803f00ea308438382a900ae0e9200ac5e1002901d601f8005006e3d9ca1240658c620e9201fc03f00360014105806180020efc7a486430af500e6000851f0a2e1b5401c405f8ef2000201fc03f0dfe4af4002405d8cb22eb202dc001077e018c22593d12c8e4762020c363000100fe6638881000a00fc0208057a5a2019c017c0010a3a00bc83a404194b633a444080411062110a02ac0010b2a0f2a020c001000a00dc25f804b021100fe0028881006500ee00083bf1e9218e42bd4039810251b201bc00107a623e201ac7b100e900ce000851d20ea18e4017c9310a71007e0008bc10c264dcc5ae4005800a007c118802f0236061c0b881d90e0620e452d8ce9124a040c31882b0805f00bc609801f0e062f342df8bde805f000400f8005005e2f545e185bf260e0214437877e805f007c1188703198e296c67486ad14c6) (q (ReplayFast.packedGroup 6 0x1e04e800501da1d4c01280f501c60cac04b80bd02f205ec28a8563224614241058e0f1aea001c028ce9b0215013e41c8a5d1aae357404e801d0062001404e8831107203b4124804f00a200945b892d11c25014653388f514b633a404e872b02aa2ebc23791f929ca47a45ff8aff0c8e56b2027c02516be184c9688bd2807f19b424088668063001407680f501c6025c05e817902f614542b195ea803b02741248025003a3034b60802d01b62b1c0aa8bd8803b0014076801c804b015405580510106009401882bf01ca20e46a28a5d1aae296c6748a6711ea00fc0a58059036e07645318d9b11a60bfc2cf80d9030a318c647817103f608ac1178cbd018a2c346b581f708da0d0402740d9804a01440ec8031036e0c3c07282bf020a17c406c882d023903160188051036e29f4524857d018904760fd81d9030e0d7c47f91f9079903660fd81d9088e061c1af88ff1b2213140c4869d0c310166028803f0296009401882bf0106039441c8a6711ea296c6318a63191e29740b881fb036e076411587690ed60314235846d0d5a08bc06c8e2b1ad606143d9852300b22c3206cc6ad06ca38aa062c02500a2076401881b7061e08ac15f800507de3f24887811c81070564012803100a205c409b81b7057e050404180c503e60c5406c8dee826f05640188287010700140668051004a00c415f80d3028e03dc041882f030e031406c810f107201c44188a5b0f4e0d5c0c24083800a051c31c811a80c72fbc0418be680ab00c40c7816f0e0e4fca004c83914b633a40044051800a018c02880630062009400280d301324b4432180f90272049c0a3919300aa0a1c09b812d03460ea43a54055804a00c415f8c3700a9031e31c863d024e03bc0344063803602ac0128031057e001406980a9106217bc03185910ea60a1c08d8127105a0b92018c031000a032c063801a8003314c000418b879600020c1c5390001046608c800082f705ec0004181843200020bfc903000105f61ca800082f306c40004175833600020b9c6a70001025e04b800082df2b140004169ae8200020b3c57b0001058e88b800082b7094400041598caa00020abc8dd0001054e25f800082a31694000414fa7be00020a6c1e9000105264558000828f48ac00041459a1a00020a1d2470001020604080008283088c000413da906000209dc32d000104e67538000826f23dc000413593da0002099c347000103b60768000825f42a4000412daae60002095d571000104a6a368000824f522400041258de20002091d3e10001048699e8000823f30fc0004003800623b208ec00311d5046e8da8000822f24b40004115a36e0002089cf490001043e5728000821b177c000410b941a0002084c3bf0001035606a800081a7034c000410798b60002081c003077903f61b4800081f310fc00040f78882000207ac437000103be10d800081cf084c00040e387a20002067c3c1000103361e180008197000445b80d325a23a9cab9942b29e621dc69840c7905a00c2031c025015230dc1b3405185be0002018c0ab004a08c40288171018a03640a583f514b633a45318c8f030e08dc002803101720d7c43287a725a25bdc14740318002001400580d3004a08c40288171018a03640a583f514b633a40c3818d0cb2341c1af8831078600c4b428ae480a3031401280cb018e018c0008c370462001414d8a5d1a324b44323864303be10fc14b84052a2601442058cd12c1600640ac40cb8172018e01280c50462031c08a8025186e001414d8a5d1a3200040698c3f0a32077c8da84152912018c0b994b5043d031e002800b8002034c2f7863d0c7214440349489041e002c47b40c5804a02a2021c0a10415009600095710009007e00083d3086e111c6868491222e464c135836b09c2033c0e180c6800b001400f802501de20bc2db403f8132010a012c005004a0194ac3801e804b2a5c0668005007e063c02e80e301964984a4086ad004a4dc43b38895003e111c00283a7067a12245b04025800219e400085f1000a03340718767112a1ab4065801f088e03145058ab914de29cc53a8a6d1a3200943098e1f1b364f144e38b5b0b36474419e8575129217a42f3850f068a27344e787a908b61bf4199813b040500fe01f801e819b20bc00fc00501ce007c0668c36803f000400280e701ea16dc549800501ce03d400f80db81b60d6c1dc837e81eb02a4073c00101ce00141c980ef1e8e3d2407a857b00ce4b4400280e701de3f8400d40f581ce001407780d1003e03ce07096cd07760c0a077c001000a0e4c61f85910469032e065800481cf000433c801f000a017407380e900021c7cb3d40e985f60e9c1bf40e780022a4c02e801f05e2184c1bf40e383f60e9c0df40e182960eec0df401f803e038407140e583b20e840fd40e3800a16dc0548c3681c3007c002811501c202e43c240e18002045400f800501c207641dc886f037d03860008115003e0014437857101c21c0c5b383b917a9038600f8115000200141c988310ae221bc118808500421c942ee92d106c60ae4193840f034e205c42682250f4e164a06dc4b317bd03660ec83b70295033600080050f0a48ac1c582228153127c000401f803e001403281bf0776052c00a80a9003f0004002801f019a036c00280cd01b2012c00f839301bb000434892d10c86) (ReplayFast.packedGroup 6 0x297453189c9191e01344c48936805720b4004401d8922051407a929d0232573c436819907c9004600488b9011a00142488163028a111c0018025001a05b40cc8e9b0f1e005c00c817305ee0a8c040812c801b03d427395b3065207b407e80d51e7d00260048187004a06fc00681d9077200740db801106be2b5a00ec00304ca002401f40118012009400881be801b00240c38003001a092c13282a8801b00240018005021a052c00681b7070e01d400e81fb00564f8c114402b800a043412180bf25a204d401c8148803b0024001806100e90036004802500063d9c1f94009800600241548265052100260048003004a00343c280910b6d0036004839300060094002810d02263d1c0b388310972006a004c0090416000c015801d00ae00ba004c831003a0094004800d228200744188009001a20e452d8ce928b23a5c0b2400d80c62fa2004c831004a531400e883100060034019883914b633a44848a631b36297468c802526a2006c01a86312a063c5c5598008806720e452d8ce9179e2f64a929503152a18c417a400d800a0434006403180ce03bc08a402b8066000a00ecaed00050036002801d01ea00940a78109091635d412080ff0721000e0018171001a00ac0188025017500c60db8025037e07641dc92af14b633a40c3838715ae46f41af8831030a0bf4158402b800601ac00181710d5a00340db800505520e1c018804f0296011469781fa801f07dc4738948801b000c007800d00560154035c0c30006009406b4055804a000c0df81d90772061c11882ab152a24ac333808b03f500ae0018025037e00ac00280f5001a000c0078171004a06fc0c3803100aa012c03e828f144a355c308818525a201ac194850b0a220c4497f81f30ea603f41688293010101f6012805500f3012c08480dc80ab013c0024031800600fa006c003001e0c541148171004a06fc00283ef088e061c1558031046207641dc892b10722a549c08a5d14c6296c6ab8a31191e33a4064838f22aa45cc0ca88a700f200344b589df12ba435cae4815e8063000c2238187006218c412540318006003c2238187055600140b88025005a052c0708045270208bc0fd400f8006023401281bf006208c40ec83b91072296c67480550296003c01281bf03b20ee4118818702e220c40fd835f1b2208bc399865318ce377202ac00501da4b4401fc02507e500c6001808d030e001401881e7049500c600180310296001402281fb045e0094070807d011a061c0b881bf04560fd452e8a6314b601bc4e48c8f19d237742d3803f0c221c3c4ec81e7031a196436b852711ce028a018c08d00620154105407d80b2001203bd6f7000e05e406a8ed6800f5bdc08c9229093605e406a807e800700940018077113202cc003800300ee001422380f5028a12440b1919301fa035403e823904d623541a1407d90fe0014416849102c6006c36082c325a101de0038003105e01dc0128f47105a01f40424083905e049203ec025105a39d49a840778006023404e8007004a20bc7a383668007001c001809d00ee0aa41b3802501e6034203bc003013a001c01280770f0a08c472b407780ee000c6c68025000e012c00280f500fa21fc440829117162dc43088bef106217749688bb9065201ac2858f2f1432330c71587a710320b342f680fc80d7191c96880fb01ea4ddc2f7852b0a5a020424d801700d501f6001809d000e01f400d8e57004a012c1c980dd1e8d01f6001809d000e009403e80d11cad01f6001809d000e00944188f4701d501de001809d000e009403e878500ed01f60028003013a001c01280451e8e01de31882911cad000e012800306fe01dc001800700fa00941bf80050c260bc4968883100ce03e414b83ed2a26101409d940a80fb0094001837f00ee000c0038005008a001407a802506fe184c17892d100920a5c0574073812a1ca2001c005000601cc0038231004a1e1400d83671a3a1d4c207816b25a101ce0018831000e00941188785000a0d9c68e8753081e46bca8991930249016631c80730236102c14b80a48007001400181e70521000e0038005008a082c00280a1000e00940228f47053629746ab8d5d096e0fbc1b38d1d0ea6079c40780590ee205740014059800a105403385870b2246e40ab404581ea4cfc8c9814e803b123414e8162800f009400e8059013e01f402c8007105e011203ec059000e01f41188045804a011203ec01d000a033c097869a80ef18441914059803a001409e869a80ab0014071815101ea00942458d7501fe461c13184e100423a6a00ec82d000a00741188291009f00840a8401d803a001c012883101d2395a00ec01d000e009441880458b6e395a00ec007004a00140a881f3006236344188e57290228743644007804a027400e8895008a001c0469350800f01144408231000e5b02022c881013a20b411880312d810076012801d0fc601f400e87670ede1f8c1248025106220b417d80e92d82528c56b846f09022f5401687b70736011200ec09d004a00740468076803b009400e8c0d2d824d44563802516d60924002883124c205545ec861302a20084601401d813a0014076801d0d36009401888310b6d007600e8839009e001c02a8a5d1aae35744e48d19013a0014076872b004a5314124815517ca178433382bb25a22ffa02ac0250135)))) (q (q (ReplayFast.packedGroup 6 0x17040038f87002d002e00181af0016001a007c003000e18c401b860305220de4001800d000e00ec0d7800f008616b407880130d6a57cc920846314ea058c00cca35250d003e001800702a618142a083a3045e06bc175845908f23894005cf870025001e0018019095a06bc0058667001e001c118819d004a000c00d8027095a06bc33385e104624b4407c82970816101409884630c42469c8b64027800600340ce81af0b82181425686030cfa009c01481170f4e103c29a4029800618140ce80d3004e045c08780f700e1009e0018011046217040d78393019a15043cb8df31c422bca00dc0ed25a205f2005c631001e0064005867c8033000c0ce81af000e1704118801b0c0a006400788310a8247fc3d392a90025006e001800d0032003c0038231035e20c43cb801b01da4b4200cc003001a004400c8379000e08c42e0819d035e1f8c30181bd004e18141108ca1076a00a432c88310a821e5c37991f923b6208c53f8a850856272450a85770c3d00a600180070b82009c302819d035e08c465087050c06003c02c8003001a06bc0788013005211ccaf94029800600340d7801301e216b40ce86ad03be00945398a750cc2264c51a87291e461ce44ef9124804f000c0068011000e170400c83790c0606f4118819d035e1f8c12480270cb220c42a085b70f2e47e48fe91db150a2a1c3b987710856285447a84dd1e6613144bc89e72b95009e0018007001e08c4418879700b2000c00681af003703c400995f28033003c00380190036000c30282310b8206740d780d310624b44321854101f204e409391ff23260b5c009401b8132006600780070032034c08f80a90b22046c20a93eb024d0066001800f000e08c42e0819d035e00640018605106201642a0801323fd006600380a8801f000c00680070b8206bc175800f095a006c00c400f800600340078605000e170411882eb10621e6480d89948037199c93e400f8006001c2e082eb002e003c3238ed70006177439292d1064e205c3d38350803318c4007c003000e1704007800d00060bac0d786030032023c93e4019800600343028831094e1e6200bc003001a06bc078801319fd003e00181af0c0602a413f8003001a0de42e082eb0b6e4312003c003000e003c02781af002e006c1054017800600340ce86050e0a03d446786ad03ce20c42d680f1002615044d08a251aae28c4ac5873b03e609ec02092d12b8a317424d84cf0baa3baa007c00305d6001c00b819d0d5a06bc0568379001e12b42f080190c0a006c2a0845908f20e8c8eb401b815a01e200cc015000d003e0018007015a0de4175819d0d5a06bc418854108b211e400a86050e0a220c4cc8c8f134238ac01485ac800f000c00b819d035e180c1488659004a003c00186030cb20674356801b0a820064302870500561e9c0138006805719d44314027801a19643a98ed70f023e8406a8a7f2d0a05e200cc0f5012e01dc6c2848f020e0664085400f80060bac0d780170c060a443f180270c0a003c2a0845900320de408f80a70b221052007c003001a181417581af0c061964148819d0d5a003c1bc8831028e12b420785e1109a29cc536894b19d2271c18c8d66801f000c0068011033a1c1417586590d5a003ca6c88631cc21dcc3b88a8114fe108470f89c90ad2550c7f586f511ce0854015400f80060bac32c87c50f8e00ac001800d00221f1c3e2819d0e0a196435688491f4229cc5368a7f1326271c8888867197a0c64007870e8057000c0068011033a1dcc3b8802b14fe2a1468c8a151f1a06cc039402b801a00443b887732222219c1e78955102229dc0dc8ada804f0034008800305d6067414880170c0606bc32c84b70492009c2a0845906a611e478d85e90bce2a0453f89971a323e844428f8d1e9602541f8899f0e8608cc7ac83850222040a013c83102f90096001800d016206ba00bc6310006005c148819d035e006c2a0802d0c0a1c1402c85ad1342387c0068a7303bd006e09580f5091635d40288044802f000c00b84590a820bac1488603035e00b4302801900ca0de200cc003001a00440ce870500de08bc23c83a3110638944ca89970f8a355c68c8a81219222147c69111004d005e0018291035e00b4001819d0c0a1c1408481130c06005c41884ad003216b476b86390242048c0349193065254f40ba4019801a04cc26f4017816a18e4090401180061802006c00303e9001674d800c8007001458280028013035402f40058012000c983818f0dfe00940028017002222dc2ee864319aa046c34181d10d5612948ba4017802e000c01287030109005e0048003260e063c37f8005106200442ee92f925a2008403381270102001414980f902fe544a008c003004a114a004c003260e063c37f8005027a025c05e81790bb2020496892f90035000e0158011000a000c00b801d152e00140018009105e00941f68031088e060409280d501ce006409f8321016d00662238405080e0a8c05b8087003100ae0088009000600940028017003a20bc0c080d50972050c53d806901de0a5c01882d104da020a00ec4b90235005e12980088023000c002810d001212440b1801104d6051407a8447003a22ec46a84e702da005c00c8081025a4b4200ec02b004a000c002810d001212440b1801104d600744178f47028a04c422382391072) (ReplayFast.packedGroup 5 0x11646e0841708ca320c0118a7314ea29b4ab589931c3e366c66e8cbd0b360fec0ed87cc800320bc0038003000206bc00780090b822a5c318860500261c6c13e401380060014006851d017e014a000c007001a000c30181af0f62003c00485c101221814384830f00023aac13e4001800a000c00680ab0a3a1d4c029800102d2055c33e400f800a000c01e400b800a000c41682a0801300240078013001600340028007000616b40298447152e181438487b5002d004e0068003000a003c2d680530012111c0c78013095a17840058017002a181200bc007000615043d486b5222a38ac22c8a250922058c518806c802b000c004800f0b5a1ad4009800b002a000c25686030036183c02e8378801f003c00980c1002d004e4168008801f000c005800f00120674356882d095a006c00185410c0a08bc00184470bc21504321864700ca01a41bc83a301be004c24880488037001c0068003000a12b40ce8767088e180c11c860f04ee0de400f8458801f00244168003095a01741bc860f002a180a005c82f001300140018007001a06bc15082a90016150400485ad152e181438489a11c3e0a32004c0050006002406082a080170014001800900c20a82004c005000e003400181af0f620a84301800929b21d4c68a80ab031619f2004c003001215040028003001a0a8428e82a9152e18e483a86050306369c117875314f601ec3fc4009800a000c10b82a100b618e40b34007800a000c29740058006001c2238009095a178400285c1011a16b435a801b06f2003c2a085b701be11ec175800b000e22dc00285dd0c864b4408d8e630d06074435584a527ca439200dc003001a001c2238009095a178400580050b8202342d686b501e202e4065810105d629b420b88508017002c0048017815619f2005c00d0022000c003808d01e2111c2d68603000a096c4248a75146a341453b8a1514da271c5398e1f033a170435a87e3001e150400484ad011e163c13b860f0aaa156419f834106f21fcc0ad84030c0a1c149bd40058016099400180070012002c0a98605117202342d6882f0a82005c22c814d028a12440028162802f111c00184ad0bc242b44ca80ab057a0de2009c0030a820bac22c890d24a1002e003800b117202b4009804b0d8202242ca92d1059a17b40944013800e2364005c003000e00240ce808d0b5a1ad400586050e0a003c009814d0cf9004e00184470c0612b42f080f108b2252c8208a0503fa07dc4c484af0b1d003e4178006801705f4004c82d000f0034001800b0012001c0d7801301e2536413286028013003c00387170012031a009cf87000d003e00182eb001e)) (q (ReplayFast.packedGroup 3 0xa9c0078d571a32272c538804712a5003e0028003000e003400780f9033a1d9c00482bf002616b43d481610d5a063c52283db06022124168801914e9004e00280070006003c0ce86ad031e00042a080090b82002c009860502ee0c3c1178015002e07cc00e8124802f003400387670d92359412c4015800a000c006800700220a8422384ad0bc206743568767031e00042a08009057e180c0478ab9159207dc13b8a6f205613c41a08aea80270014001800b02fa003c150800901324b4414b80f91cc6102c202868327ca53cc43890a6801f0014001800d000e00441508447033a1d9c0c780010a8200242e082bf05d6) (q (ReplayFast.packedGroup 2 0x3c049800d000a000c00385ad00a600042a080090b820afc511400f800a003400180010012003c37c800b048604d4055851d06f205a40ab84ad0c1e4b44301400f952e002e002800700060034008819d0ece00242e080010a820afc00985ad0f525564302800b02fa0a8422384ad0bc21ab40c7802125a2) (ReplayFast.packedGroup 0 0x30016))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465292 : (runProg 6 (evenMask 217) (s2465292,get4 s2465292 0) p2465292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h44 h51 h58 h61 h100 h106 h110 h123
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465292 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2892,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z863,Z3733,Z863,Z863⟩,⟨(R Z1454 u61 61),Z4142,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2183⟩,⟨⟨(R u71 Z308 71),Z3265,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1019,Z3883,Z1019,Z1019⟩,Z1553,Z2416⟩,⟨⟨Z525,Z3357,Z525,Z525⟩,⟨Z1163,Z3964,Z1163,Z1163⟩,Z1661,(R u51 Z2648 51)⟩,⟨⟨Z686,Z3551,Z686,Z686⟩,⟨(R Z1346 u59 59),Z4041,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1924 6),Z2783⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z895,Z3783,Z895,Z895⟩,⟨Z1491,Z4164,Z1491,Z1491⟩,(R (R Z2299 u46 46) u61 61)⟩,⟨⟨Z368,Z3281,Z368,Z368⟩,⟨(R Z1051 u69 69),Z3906,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1573,(R u110 Z2464 110)⟩,⟨⟨Z565,Z3415,Z565,Z565⟩,⟨Z1196,Z3982,Z1196,Z1196⟩,Z1746,(R u100 Z2690 100)⟩,⟨⟨(R u71 Z723 71),Z3589,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1382,Z4061,Z1382,Z1382⟩,(R u7 Z1971 7),Z2803⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3096,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z947 u115 115),Z3824,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1513,(R u110 Z2365 110)⟩,⟨⟨Z433,Z3303,Z433,Z433⟩,⟨(R u70 Z1091 70),Z3926,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1609,Z2545⟩,⟨⟨(R Z602 u5 5),Z3471,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1232 57),Z4002,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u100 Z1844 100),(R Z2726 u61 61)⟩,⟨⟨Z761,Z3616,Z761,Z761⟩,⟨Z1403,Z4082,Z1403,Z1403⟩,Z2005,Z2820⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3231,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z977,Z3861,Z977,Z977⟩,Z1533,Z2390⟩,⟨⟨Z486,Z3319,Z486,Z486⟩,⟨(R u7 Z1126 7),Z3944,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1634,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3509,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1295 u58 58),Z4022,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1881,Z2760⟩,⟨⟨(R u1 Z804 1),Z3668,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1420,Z4123,Z1420,Z1420⟩,(R u57 Z2076 57),(R Z2858 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2900,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z872,Z3754,Z872,Z872⟩,⟨(R Z1478 u125 125),Z4146,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2214⟩,⟨⟨(R u71 Z312 71),Z3269,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1028 u5 5),Z3891,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1560,Z2421⟩,⟨⟨Z529,Z3376,Z529,Z529⟩,⟨Z1174,Z3970,Z1174,Z1174⟩,(R (R Z1687 u105 105) u113 113),(R u51 Z2654 51)⟩,⟨⟨(R u7 Z695 7),Z3564,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u123 Z1355 123),Z4046,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u70 Z1941 70),Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u123 (R u121 Z3028 121) 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u51 Z902 51),Z3789,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1496,(R u110 Z2304 110)⟩,⟨⟨(R u1 Z377 1),Z3288,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1060 6),Z3910,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1579,(R u110 Z2476 110)⟩,⟨⟨(R Z576 u108 108),Z3425,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1204,Z3986,Z1204,Z1204⟩,(R u100 Z1773 100),(R Z2695 u115 115)⟩,⟨⟨(R u71 Z730 71),Z3598,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1386,Z4067,Z1386,Z1386⟩,(R u7 Z1977 7),(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R (R Z3179 u46 46) u58 58) u61 61),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z951,Z3829,Z951,Z951⟩,Z1518,(R u110 Z2369 110)⟩,⟨⟨(R u106 Z451 106),Z3307,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u70 Z1099 70),Z3932,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1615,(R Z2563 u58 58)⟩,⟨⟨Z613,Z3481,Z613,Z613⟩,⟨Z1269,Z4008,Z1269,Z1269⟩,(R (R u100 Z1850 100) u108 108),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z777,Z3627,Z777,Z777⟩,⟨Z1407,Z4087,Z1407,Z1407⟩,Z2025,Z2830⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3236 u59 59),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z992,Z3866,Z992,Z992⟩,Z1538,Z2395⟩,⟨⟨Z496,Z3325,Z496,Z496⟩,⟨Z1132,Z3948,Z1132,Z1132⟩,Z1638,(R u51 Z2601 51)⟩,⟨⟨(R u6 Z650 6),Z3517,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4027,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1890,Z2765⟩,⟨⟨Z814,Z3691,Z814,Z814⟩,⟨Z1424,Z4128,Z1424,Z1424⟩,(R u57 Z2083 57),Z2868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2905,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,Z3759,Z878,Z878⟩,⟨Z1482,Z4151,Z1482,Z1482⟩,(R u44 Z2233 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3273,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z3897,Z1034,Z1034⟩,Z1564,Z2432⟩,⟨⟨(R u44 Z537 44),Z3384,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1184,Z3974,Z1184,Z1184⟩,(R u106 (R u100 Z1721 100) 106),Z2662⟩,⟨⟨(R u7 Z703 7),Z3570,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1369 u89 89),Z4050,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u110 (R u70 Z1949 70) 110),Z2792⟩⟩,⟨⟨⟨Z88,(R u123 (R u121 Z3041 121) 123),Z88,Z88⟩,⟨(R u51 Z911 51),Z3803,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1502,(R u110 (R u106 Z2356 106) 110)⟩,⟨⟨(R u1 Z386 1),Z3294,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),Z3914,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1584,(R u57 Z2496 57)⟩,⟨⟨Z580,Z3443,Z580,Z580⟩,⟨Z1213,Z3990,Z1213,Z1213⟩,(R Z1798 u115 115),Z2710⟩,⟨⟨Z745,Z3608,Z745,Z745⟩,⟨Z1390,Z4072,Z1390,Z1390⟩,(R u71 Z1993 71),(R u51 Z2811 51)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z962,Z3837,Z962,Z962⟩,Z1523,(R u110 Z2379 110)⟩,⟨⟨(R u106 Z460 106),Z3311,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨Z1105,Z3936,Z1105,Z1105⟩,Z1620,Z2579⟩,⟨⟨Z622,Z3491,Z622,Z622⟩,⟨Z1275,Z4012,Z1275,Z1275⟩,Z1857,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z786,Z3635,Z786,Z786⟩,⟨Z1412,Z4093,Z1412,Z1412⟩,(R u100 Z2042 100),Z2840⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u123 Z3244 123),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z999,Z3875,Z999,Z999⟩,Z1543,Z2401⟩,⟨⟨Z506,Z3333,Z506,Z506⟩,⟨(R u71 Z1146 71),Z3952,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u1 Z1647 1),(R u51 Z2610 51)⟩,⟨⟨(R u70 Z667 70),Z3524,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1328,Z4031,Z1328,Z1328⟩,(R Z1901 u69 69),Z2770⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3703,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1429,Z4132,Z1429,Z1429⟩,Z2170,Z2884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2909,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z886,Z3775,Z886,Z886⟩,⟨Z1486,Z4160,Z1486,Z1486⟩,Z2287⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3277,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z3902,Z1041,Z1041⟩,Z1569,(R u44 Z2440 44)⟩,⟨⟨Z554,Z3390,Z554,Z554⟩,⟨Z1190,Z3978,Z1190,Z1190⟩,(R u106 (R u100 Z1730 100) 106),Z2686⟩,⟨⟨(R u71 Z714 71),Z3577,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1378,Z4056,Z1378,Z1378⟩,(R u7 Z1962 7),Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3074 u58 58) u59 59),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,Z3811,Z925,Z925⟩,Z1509,(R u110 (R u106 Z2360 106) 110)⟩,⟨⟨(R u65 Z405 65),Z3299,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z3922,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1589,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z593,Z3456,Z593,Z593⟩,⟨(R u57 Z1225 57),Z3998,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1832 100),(R Z2721 u61 61)⟩,⟨⟨Z752,Z3612,Z752,Z752⟩,⟨Z1394,Z4076,Z1394,Z1394⟩,(R u71 Z2000 71),Z2815⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u110 Z3204 110),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z973,Z3854,Z973,Z973⟩,Z1529,Z2385⟩,⟨⟨Z474,Z3315,Z474,Z474⟩,⟨(R u7 Z1118 7),Z3940,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1626,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z630 u69 69),Z3500,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1291 u58 58),Z4016,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1869,Z2756⟩,⟨⟨(R u1 Z795 1),Z3645,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1416,Z4098,Z1416,Z1416⟩,(R u100 Z2049 100),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u123 Z3256 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,Z3879,Z1003,Z1003⟩,Z1547,Z2411⟩,⟨⟨Z513,Z3351,Z513,Z513⟩,⟨(R u71 Z1153 71),Z3960,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u1 Z1655 1),(R (R u51 Z2618 51) u59 59)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3546,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨Z1336,Z4035,Z1336,Z1336⟩,(R u6 Z1912 6),Z2778⟩,⟨⟨Z854,Z3721,Z854,Z854⟩,⟨Z1440,Z4137,Z1440,Z1440⟩,(R u44 Z2175 44),Z2888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2893,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z866,Z3735,Z866,Z866⟩,⟨Z1468,Z4143,Z1468,Z1468⟩,Z2185⟩,⟨⟨(R u71 Z309 71),Z3266,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1022,Z3884,Z1022,Z1022⟩,Z1555,Z2418⟩,⟨⟨Z526,Z3372,Z526,Z526⟩,⟨Z1168,Z3965,Z1168,Z1168⟩,(R u65 Z1670 65),(R u51 Z2649 51)⟩,⟨⟨(R u7 Z688 7),Z3553,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1347 u59 59),Z4043,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1935 70),Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z3784,Z896,Z896⟩,⟨Z1492,Z4165,Z1492,Z1492⟩,(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R u1 Z370 1),Z3282,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z3907,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1575,(R u110 Z2465 110)⟩,⟨⟨Z567,Z3417,Z567,Z567⟩,⟨Z1198,Z3983,Z1198,Z1198⟩,(R u51 Z1760 51),Z2691⟩,⟨⟨(R u71 Z726 71),Z3591,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1383,Z4062,Z1383,Z1383⟩,(R u7 Z1973 7),Z2804⟩⟩,⟨⟨⟨Z141,(R (R Z3104 u108 108) u122 122),Z141,Z141⟩,⟨(R Z948 u115 115),Z3826,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1514,(R u110 (R u106 Z2366 106) 110)⟩,⟨⟨(R Z443 u42 42),Z3304,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u70 Z1093 70),Z3929,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1610,Z2548⟩,⟨⟨Z609,Z3472,Z609,Z609⟩,⟨(R u57 Z1234 57),Z4005,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R (R u100 Z1846 100) u108 108),Z2729⟩,⟨⟨Z771,Z3617,Z771,Z771⟩,⟨Z1404,Z4083,Z1404,Z1404⟩,Z2011,Z2821⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3232 u59 59) u61 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z978,Z3862,Z978,Z978⟩,Z1534,Z2392⟩,⟨⟨Z490,Z3320,Z490,Z490⟩,⟨(R u7 Z1127 7),Z3945,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1635,(R u51 Z2595 51)⟩,⟨⟨(R u6 Z641 6),Z3510,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4023,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1884,Z2761⟩,⟨⟨(R u1 Z806 1),Z3670,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1421,Z4124,Z1421,Z1421⟩,(R u57 Z2078 57),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2901,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,Z3756,Z873,Z873⟩,⟨(R (R Z1479 u89 89) u125 125),Z4148,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R (R Z2218 u105 105) u108 108)⟩,⟨⟨(R u71 Z313 71),Z3270,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1029 u5 5),Z3892,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1561,Z2422⟩,⟨⟨(R u44 Z531 44),Z3378,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1176,Z3971,Z1176,Z1176⟩,Z1693,(R u51 Z2656 51)⟩,⟨⟨(R u7 Z697 7),Z3566,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u123 Z1357 123),Z4047,(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R u70 Z1944 70),Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u123 (R u121 Z3029 121) 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z903,Z3791,Z903,Z903⟩,Z1497,(R u110 Z2306 110)⟩,⟨⟨(R u1 Z379 1),Z3291,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z3911,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1581,(R Z2486 u108 108)⟩,⟨⟨(R Z577 u108 108),Z3427,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1207,Z3987,Z1207,Z1207⟩,(R u100 Z1774 100),Z2700⟩,⟨⟨(R u71 Z732 71),Z3601,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1387,Z4068,Z1387,Z1387⟩,(R u7 Z1978 7),Z2808⟩⟩,⟨⟨⟨Z188,(R (R Z3180 u58 58) u61 61),Z188,Z188⟩,⟨Z952,Z3830,Z952,Z952⟩,Z1519,(R u110 Z2371 110)⟩,⟨⟨Z453,Z3308,Z453,Z453⟩,⟨(R u70 Z1100 70),Z3933,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1617,(R Z2565 u58 58)⟩,⟨⟨Z616,Z3483,Z616,Z616⟩,⟨Z1270,Z4009,Z1270,Z1270⟩,(R (R u100 Z1851 100) u108 108),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z778,Z3629,Z778,Z778⟩,⟨Z1408,Z4088,Z1408,Z1408⟩,(R Z2033 u36 36),Z2834⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3237 u59 59) u61 61),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z994,Z3868,Z994,Z994⟩,Z1539,Z2396⟩,⟨⟨Z501,Z3327,Z501,Z501⟩,⟨(R u71 Z1139 71),Z3949,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1639,(R u51 Z2604 51)⟩,⟨⟨(R Z656 u46 46),Z3519,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨(R Z1321 u122 122),Z4028,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1892,Z2766⟩,⟨⟨(R u65 Z821 65),Z3696,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1425,Z4129,Z1425,Z1425⟩,(R Z2086 u42 42),Z2878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2906,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z880,Z3760,Z880,Z880⟩,⟨Z1483,Z4152,Z1483,Z1483⟩,(R u44 Z2242 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3274,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z3899,Z1035,Z1035⟩,Z1565,Z2433⟩,⟨⟨Z538,Z3385,Z538,Z538⟩,⟨Z1186,Z3975,Z1186,Z1186⟩,(R u100 Z1722 100),Z2665⟩,⟨⟨(R u7 Z704 7),Z3572,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1375,Z4053,Z1375,Z1375⟩,(R u70 Z1950 70),Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u123 (R Z3050 u115 115) 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u51 Z913 51),Z3805,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1505,(R u110 Z2357 110)⟩,⟨⟨Z391,Z3296,Z391,Z391⟩,⟨(R u6 Z1071 6),Z3919,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1585,(R u57 Z2497 57)⟩,⟨⟨Z583,Z3445,Z583,Z583⟩,⟨Z1214,Z3995,Z1214,Z1214⟩,(R u100 Z1828 100),Z2712⟩,⟨⟨Z746,Z3609,Z746,Z746⟩,⟨Z1391,Z4073,Z1391,Z1391⟩,(R u71 Z1994 71),(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3184 u46 46) u58 58),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z964,Z3839,Z964,Z964⟩,Z1525,Z2382⟩,⟨⟨(R u106 Z463 106),Z3312,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨Z1110,Z3937,Z1110,Z1110⟩,Z1621,Z2580⟩,⟨⟨Z625,Z3495,Z625,Z625⟩,⟨Z1277,Z4013,Z1277,Z1277⟩,Z1858,Z2753⟩,⟨⟨Z787,Z3639,Z787,Z787⟩,⟨Z1413,Z4094,Z1413,Z1413⟩,(R u100 Z2043 100),Z2841⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3247,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z3876,Z1000,Z1000⟩,Z1544,Z2404⟩,⟨⟨Z507,Z3335,Z507,Z507⟩,⟨(R u71 Z1148 71),Z3953,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u1 Z1649 1),(R u51 Z2613 51)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3525,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨Z1330,Z4032,Z1330,Z1330⟩,(R Z1902 u69 69),Z2771⟩,⟨⟨Z845,Z3716,Z845,Z845⟩,⟨Z1430,Z4133,Z1430,Z1430⟩,(R u44 Z2171 44),Z2885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2910,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z889,Z3776,Z889,Z889⟩,⟨Z1487,Z4161,Z1487,Z1487⟩,Z2289⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3278,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,Z3903,Z1043,Z1043⟩,Z1570,(R u44 Z2442 44)⟩,⟨⟨Z555,Z3403,Z555,Z555⟩,⟨Z1191,Z3979,Z1191,Z1191⟩,(R u100 Z1731 100),(R u100 Z2687 100)⟩,⟨⟨(R u71 Z717 71),Z3578,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1379,Z4058,Z1379,Z1379⟩,(R u7 Z1965 7),Z2800⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u123 Z3083 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,Z3813,Z926,Z926⟩,Z1510,(R u110 (R u106 Z2361 106) 110)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3300,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1077 6),Z3923,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1591,(R u57 Z2505 57)⟩,⟨⟨Z596,Z3467,Z596,Z596⟩,⟨(R u57 Z1226 57),Z3999,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1837 100),(R Z2722 u61 61)⟩,⟨⟨Z755,Z3613,Z755,Z755⟩,⟨Z1395,Z4077,Z1395,Z1395⟩,(R u71 Z2002 71),(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3206 u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z974,Z3858,Z974,Z974⟩,Z1530,Z2386⟩,⟨⟨Z477,Z3316,Z477,Z477⟩,⟨(R u7 Z1120 7),Z3941,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1628,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z631 u69 69),Z3501,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1292 u58 58),Z4017,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1874 u5 5),Z2757⟩,⟨⟨(R u1 Z798 1),Z3651,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1417,Z4099,Z1417,Z1417⟩,Z2051,(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3257,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z3880,Z1004,Z1004⟩,Z1549,Z2413⟩,⟨⟨Z516,Z3352,Z516,Z516⟩,⟨(R u71 Z1155 71),Z3961,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u1 Z1656 1),(R (R u51 Z2619 51) u59 59)⟩,⟨⟨(R u70 Z676 70),Z3547,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1339,Z4038,Z1339,Z1339⟩,(R u6 Z1915 6),Z2780⟩,⟨⟨Z856,Z3722,Z856,Z856⟩,⟨(R Z1450 u61 61),Z4138,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u44 Z2177 44),Z2889⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2895,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z868,Z3737,Z868,Z868⟩,⟨(R (R Z1476 u89 89) u125 125),Z4144,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2188⟩,⟨⟨(R u71 Z310 71),Z3267,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1025 u5 5),Z3885,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1557,Z2419⟩,⟨⟨Z527,Z3373,Z527,Z527⟩,⟨Z1170,Z3966,Z1170,Z1170⟩,(R u65 Z1673 65),(R u51 Z2651 51)⟩,⟨⟨(R u7 Z691 7),Z3555,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1348 u59 59),Z4044,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1938 70),Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3786,Z898,Z898⟩,⟨Z1493,Z4166,Z1493,Z1493⟩,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u1 Z373 1),Z3283,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1054 u69 69),Z3908,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1576,Z2469⟩,⟨⟨Z570,Z3418,Z570,Z570⟩,⟨Z1200,Z3984,Z1200,Z1200⟩,(R u51 Z1763 51),(R u100 Z2692 100)⟩,⟨⟨(R u71 Z727 71),Z3593,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1384,Z4063,Z1384,Z1384⟩,(R u7 Z1974 7),Z2805⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3158,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z949 u115 115),Z3827,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1516,(R u110 (R u106 Z2367 106) 110)⟩,⟨⟨Z448,Z3305,Z448,Z448⟩,⟨(R u70 Z1095 70),Z3930,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1612,Z2554⟩,⟨⟨Z610,Z3477,Z610,Z610⟩,⟨(R u57 Z1235 57),Z4006,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R u100 Z1847 100) u108 108),Z2730⟩,⟨⟨Z772,Z3619,Z772,Z772⟩,⟨Z1405,Z4085,Z1405,Z1405⟩,Z2014,(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3233 u59 59) u61 61),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z988,Z3863,Z988,Z988⟩,Z1535,Z2393⟩,⟨⟨Z493,Z3321,Z493,Z493⟩,⟨(R u7 Z1129 7),Z3946,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1636,(R u51 Z2598 51)⟩,⟨⟨(R u6 Z644 6),Z3512,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4024,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1886,Z2762⟩,⟨⟨(R u1 Z808 1),Z3689,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1422,Z4125,Z1422,Z1422⟩,(R u57 Z2080 57),Z2861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2903,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,Z3757,Z875,Z875⟩,⟨(R (R Z1480 u89 89) u125 125),Z4149,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u44 Z2229 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3271,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1031,Z3895,Z1031,Z1031⟩,Z1562,Z2424⟩,⟨⟨(R u44 Z534 44),Z3380,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1178,Z3972,Z1178,Z1178⟩,Z1699,Z2658⟩,⟨⟨(R u7 Z700 7),Z3568,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1365,Z4048,Z1365,Z1365⟩,(R u110 (R u70 Z1946 70) 110),Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u123 (R u121 Z3037 121) 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u51 Z905 51),Z3792,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1499,(R u110 Z2311 110)⟩,⟨⟨(R u1 Z383 1),Z3292,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1065 6),Z3912,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1582,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R Z578 u108 108),Z3437,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1210,Z3988,Z1210,Z1210⟩,(R u100 Z1777 100),Z2703⟩,⟨⟨Z739,Z3602,Z739,Z739⟩,⟨Z1388,Z4069,Z1388,Z1388⟩,(R u71 Z1988 71),Z2809⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3181 u46 46) u58 58) u61 61),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z953,Z3833,Z953,Z953⟩,Z1520,(R u110 (R u106 Z2372 106) 110)⟩,⟨⟨(R u106 Z457 106),Z3309,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨(R u70 Z1102 70),Z3934,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1618,(R Z2566 u58 58)⟩,⟨⟨Z618,Z3488,Z618,Z618⟩,⟨Z1271,Z4010,Z1271,Z1271⟩,Z1852,(R Z2750 u125 125)⟩,⟨⟨Z781,Z3632,Z781,Z781⟩,⟨Z1409,Z4089,Z1409,Z1409⟩,(R Z2034 u36 36),Z2835⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u123 Z3242 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z995,Z3873,Z995,Z995⟩,Z1540,Z2398⟩,⟨⟨Z503,Z3328,Z503,Z503⟩,⟨(R u71 Z1142 71),Z3950,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1640,(R u51 Z2606 51)⟩,⟨⟨(R u70 Z661 70),Z3521,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1322,Z4029,Z1322,Z1322⟩,Z1895,Z2767⟩,⟨⟨(R u65 Z824 65),Z3697,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1426,Z4130,Z1426,Z1426⟩,(R u110 (R u106 Z2161 106) 110),Z2880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2907,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z3762,Z882,Z882⟩,⟨Z1484,Z4158,Z1484,Z1484⟩,(R u44 (R (R Z2247 u36 36) u42 42) 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3275,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,Z3900,Z1037,Z1037⟩,Z1566,Z2434⟩,⟨⟨(R u44 Z540 44),Z3386,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1187,Z3976,Z1187,Z1187⟩,(R u106 Z1724 106),Z2684⟩,⟨⟨(R u7 Z706 7),Z3574,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1376,Z4054,Z1376,Z1376⟩,(R u110 (R u70 Z1951 70) 110),Z2794⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3052,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u51 Z916 51),Z3806,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1506,(R u110 Z2358 110)⟩,⟨⟨(R u65 Z396 65),Z3297,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z3920,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1586,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z584,Z3446,Z584,Z584⟩,⟨(R u57 Z1220 57),Z3996,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u100 Z1829 100),Z2713⟩,⟨⟨Z749,Z3610,Z749,Z749⟩,⟨Z1392,Z4074,Z1392,Z1392⟩,(R u71 Z1997 71),(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u110 Z3198 110),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z966,Z3840,Z966,Z966⟩,Z1526,Z2383⟩,⟨⟨(R u106 Z466 106),Z3313,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u7 Z1113 7),Z3938,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1622,Z2583⟩,⟨⟨(R Z627 u69 69),Z3496,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1280,Z4014,Z1280,Z1280⟩,Z1860,Z2754⟩,⟨⟨Z789,Z3641,Z789,Z789⟩,⟨Z1414,Z4095,Z1414,Z1414⟩,Z2045,Z2846⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u123 Z3254 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,Z3877,Z1001,Z1001⟩,Z1545,Z2409⟩,⟨⟨Z510,Z3339,Z510,Z510⟩,⟨(R u71 Z1150 71),Z3954,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u1 Z1650 1),(R (R u51 Z2615 51) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3540,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1333,Z4033,Z1333,Z1333⟩,Z1905,Z2776⟩,⟨⟨Z847,Z3718,Z847,Z847⟩,⟨Z1431,Z4135,Z1431,Z1431⟩,(R u44 Z2172 44),Z2886⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2911,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z3778,Z892,Z892⟩,⟨Z1488,Z4162,Z1488,Z1488⟩,Z2294⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3279,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,Z3904,Z1045,Z1045⟩,Z1571,Z2444⟩,⟨⟨Z556,Z3412,Z556,Z556⟩,⟨Z1193,Z3980,Z1193,Z1193⟩,(R u106 (R u100 Z1733 100) 106),Z2688⟩,⟨⟨(R u71 Z720 71),Z3579,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1380,Z4059,Z1380,Z1380⟩,(R u7 Z1967 7),Z2801⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u123 Z3085 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z929,Z3817,Z929,Z929⟩,Z1511,(R u110 (R u106 Z2362 106) 110)⟩,⟨⟨Z421,Z3301,Z421,Z421⟩,⟨(R u70 Z1086 70),Z3924,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1593,(R u57 Z2506 57)⟩,⟨⟨Z599,Z3469,Z599,Z599⟩,⟨(R u57 Z1229 57),Z4000,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1838 100),(R Z2724 u61 61)⟩,⟨⟨Z758,Z3614,Z758,Z758⟩,⟨Z1401,Z4080,Z1401,Z1401⟩,(R u71 Z2003 71),(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3211,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z975,Z3859,Z975,Z975⟩,Z1531,Z2387⟩,⟨⟨Z480,Z3317,Z480,Z480⟩,⟨(R u7 Z1122 7),Z3942,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1629,(R Z2590 u113 113)⟩,⟨⟨Z633,Z3505,Z633,Z633⟩,⟨(R Z1293 u58 58),Z4018,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1875 u5 5),Z2758⟩,⟨⟨(R u1 Z800 1),Z3661,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1418,Z4100,Z1418,Z1418⟩,(R u100 Z2054 100),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3261 u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1013,Z3881,Z1013,Z1013⟩,Z1550,Z2414⟩,⟨⟨Z521,Z3353,Z521,Z521⟩,⟨(R u71 Z1156 71),Z3962,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u1 Z1658 1),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3548,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨(R Z1344 u59 59),Z4039,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1918 6),Z2781⟩,⟨⟨Z858,Z3725,Z858,Z858⟩,⟨(R Z1451 u61 61),Z4139,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u44 Z2179 44),Z2890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2896,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z870,Z3739,Z870,Z870⟩,⟨(R (R Z1477 u89 89) u125 125),Z4145,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R Z2196 u59 59)⟩,⟨⟨(R u71 Z311 71),Z3268,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),Z3886,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1558,Z2420⟩,⟨⟨Z528,Z3375,Z528,Z528⟩,⟨Z1172,Z3969,Z1172,Z1172⟩,(R u65 Z1679 65),(R u51 Z2652 51)⟩,⟨⟨(R u7 Z694 7),Z3563,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1354,Z4045,Z1354,Z1354⟩,(R u110 (R u70 Z1940 70) 110),Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u123 (R u121 Z3026 121) 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z900,Z3787,Z900,Z900⟩,⟨Z1494,Z4167,Z1494,Z1494⟩,(R Z2302 u61 61)⟩,⟨⟨(R u1 Z376 1),Z3284,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z3909,Z1057,Z1057⟩,Z1578,Z2470⟩,⟨⟨(R Z575 u108 108),Z3424,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1202,Z3985,Z1202,Z1202⟩,(R Z1768 u36 36),(R u100 Z2693 100)⟩,⟨⟨(R u71 Z729 71),Z3596,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1385,Z4064,Z1385,Z1385⟩,(R u7 Z1976 7),Z2806⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3173,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z950 u115 115),Z3828,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1517,(R u110 (R u106 Z2368 106) 110)⟩,⟨⟨Z450,Z3306,Z450,Z450⟩,⟨(R u70 Z1097 70),Z3931,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1613,(R Z2562 u58 58)⟩,⟨⟨Z612,Z3479,Z612,Z612⟩,⟨Z1237,Z4007,Z1237,Z1237⟩,(R (R u100 Z1849 100) u108 108),Z2742⟩,⟨⟨Z775,Z3620,Z775,Z775⟩,⟨Z1406,Z4086,Z1406,Z1406⟩,Z2019,(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3234 u59 59) u61 61),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,Z3864,Z990,Z990⟩,Z1537,Z2394⟩,⟨⟨Z495,Z3323,Z495,Z495⟩,⟨(R u7 Z1130 7),Z3947,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1637,(R u51 Z2600 51)⟩,⟨⟨(R u6 Z647 6),Z3515,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4025,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1889,Z2764⟩,⟨⟨(R u1 Z811 1),Z3690,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1423,Z4127,Z1423,Z1423⟩,(R u57 Z2081 57),Z2863⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2904,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,Z3758,Z876,Z876⟩,⟨Z1481,Z4150,Z1481,Z1481⟩,(R u44 Z2230 44)⟩,⟨⟨Z315,Z3272,Z315,Z315⟩,⟨Z1032,Z3896,Z1032,Z1032⟩,Z1563,Z2430⟩,⟨⟨(R u44 Z536 44),Z3382,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨Z1181,Z3973,Z1181,Z1181⟩,(R (R Z1715 u36 36) u42 42),Z2660⟩,⟨⟨(R u7 Z701 7),Z3569,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u123 Z1366 123),Z4049,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u70 Z1947 70),Z2791⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u123 (R u121 Z3038 121) 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u51 Z907 51),Z3801,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1500,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z385 1),Z3293,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1067 6),Z3913,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1583,(R u57 Z2493 57)⟩,⟨⟨(R Z579 u108 108),Z3441,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1212,Z3989,Z1212,Z1212⟩,Z1783,Z2707⟩,⟨⟨Z742,Z3603,Z742,Z742⟩,⟨Z1389,Z4070,Z1389,Z1389⟩,(R u71 Z1991 71),Z2810⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3182 u46 46) u61 61),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z956,Z3835,Z956,Z956⟩,Z1522,(R u110 (R u106 Z2374 106) 110)⟩,⟨⟨Z459,Z3310,Z459,Z459⟩,⟨(R u70 Z1103 70),Z3935,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1619,(R Z2567 u58 58)⟩,⟨⟨Z619,Z3489,Z619,Z619⟩,⟨Z1274,Z4011,Z1274,Z1274⟩,Z1854,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z784,Z3633,Z784,Z784⟩,⟨Z1411,Z4092,Z1411,Z1411⟩,(R u100 Z2038 100),Z2836⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u123 Z3243 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z3874,Z998,Z998⟩,Z1541,Z2399⟩,⟨⟨Z504,Z3331,Z504,Z504⟩,⟨(R u71 Z1144 71),Z3951,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u1 Z1644 1),(R u51 Z2607 51)⟩,⟨⟨(R u70 Z664 70),Z3522,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1327,Z4030,Z1327,Z1327⟩,(R Z1900 u69 69),Z2768⟩,⟨⟨(R u65 Z830 65),Z3701,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1428,Z4131,Z1428,Z1428⟩,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z2881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2908,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z3763,Z884,Z884⟩,⟨Z1485,Z4159,Z1485,Z1485⟩,Z2276⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3276,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,Z3901,Z1039,Z1039⟩,Z1567,Z2435⟩,⟨⟨Z548,Z3388,Z548,Z548⟩,⟨Z1189,Z3977,Z1189,Z1189⟩,(R u106 Z1727 106),(R u100 Z2685 100)⟩,⟨⟨Z709,Z3575,Z709,Z709⟩,⟨Z1377,Z4055,Z1377,Z1377⟩,Z1958,Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u44 Z3072 44),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z919,Z3810,Z919,Z919⟩,Z1508,(R u110 Z2359 110)⟩,⟨⟨(R u65 Z399 65),Z3298,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z3921,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1587,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z590,Z3454,Z590,Z590⟩,⟨(R u57 Z1223 57),Z3997,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1831 100),Z2719⟩,⟨⟨Z751,Z3611,Z751,Z751⟩,⟨Z1393,Z4075,Z1393,Z1393⟩,(R u71 Z1999 71),Z2814⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u110 Z3200 110),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z972,Z3841,Z972,Z972⟩,Z1528,Z2384⟩,⟨⟨Z468,Z3314,Z468,Z468⟩,⟨(R u7 Z1116 7),Z3939,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1623,Z2586⟩,⟨⟨(R Z628 u69 69),Z3498,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1286,Z4015,Z1286,Z1286⟩,Z1866,Z2755⟩,⟨⟨Z792,Z3644,Z792,Z792⟩,⟨Z1415,Z4097,Z1415,Z1415⟩,(R u100 Z2048 100),Z2847⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u123 Z3255 123),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,Z3878,Z1002,Z1002⟩,Z1546,Z2410⟩,⟨⟨Z512,Z3341,Z512,Z512⟩,⟨(R u71 Z1152 71),Z3959,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u1 Z1653 1),(R (R u51 Z2616 51) u59 59)⟩,⟨⟨(R u70 Z673 70),Z3545,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1334,Z4034,Z1334,Z1334⟩,(R u6 Z1909 6),Z2777⟩,⟨⟨Z849,Z3719,Z849,Z849⟩,⟨Z1439,Z4136,Z1439,Z1439⟩,(R u44 Z2174 44),Z2887⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z2926 57),Z35,Z35⟩,⟨Z894,Z3780,Z894,Z894⟩,⟨Z1490,Z4163,Z1490,Z1490⟩,(R (R Z2297 u46 46) u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3280,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,Z3905,Z1048,Z1048⟩,Z1572,(R Z2459 u46 46)⟩,⟨⟨Z559,Z3413,Z559,Z559⟩,⟨Z1194,Z3981,Z1194,Z1194⟩,(R u106 Z1736 106),(R u100 Z2689 100)⟩,⟨⟨(R u71 Z721 71),Z3582,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1381,Z4060,Z1381,Z1381⟩,(R u7 Z1968 7),Z2802⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u123 Z3087 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z3823,Z935,Z935⟩,Z1512,(R u110 Z2363 110)⟩,⟨⟨Z424,Z3302,Z424,Z424⟩,⟨(R u70 Z1089 70),Z3925,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1608,Z2541⟩,⟨⟨(R Z601 u5 5),Z3470,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1231 57),Z4001,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u100 Z1841 100),(R Z2725 u61 61)⟩,⟨⟨Z760,Z3615,Z760,Z760⟩,⟨Z1402,Z4081,Z1402,Z1402⟩,(R u71 Z2004 71),(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3220,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z976,Z3860,Z976,Z976⟩,Z1532,Z2388⟩,⟨⟨Z484,Z3318,Z484,Z484⟩,⟨(R u7 Z1124 7),Z3943,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1633,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3508,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1294 u58 58),Z4019,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1880,Z2759⟩,⟨⟨(R u1 Z802 1),Z3663,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1419,Z4101,Z1419,Z1419⟩,Z2061,(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3264,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1017,Z3882,Z1017,Z1017⟩,Z1552,Z2415⟩,⟨⟨Z522,Z3355,Z522,Z522⟩,⟨Z1158,Z3963,Z1158,Z1158⟩,(R u1 Z1659 1),Z2647⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3550,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨(R Z1345 u59 59),Z4040,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1921 6),Z2782⟩,⟨⟨Z860,Z3727,Z860,Z860⟩,⟨(R Z1453 u61 61),Z4140,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2181,Z2891⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465292 ok2465292)
