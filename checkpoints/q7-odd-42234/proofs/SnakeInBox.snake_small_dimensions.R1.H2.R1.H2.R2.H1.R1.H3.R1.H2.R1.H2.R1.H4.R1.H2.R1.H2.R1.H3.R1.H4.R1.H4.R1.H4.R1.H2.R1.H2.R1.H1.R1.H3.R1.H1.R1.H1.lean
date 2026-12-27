import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2388822 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 8892402629997261095088) (lf 286739) (lf 286739)) (node (lf 30239321546787) (lf 138553901154406) (lf 30239321546787) (lf 30239321546787)) (lf 9371806279240076607646) (lf 119311441764505)) (node (node (lf 5570207763) (lf 3244303) (lf 5570207763) (lf 5570207763)) (lf 3288703013) (lf 8412634141899923931268) (lf 53332690051153)) (node (node (lf 84122774184073) (lf 1785991) (lf 84122774184073) (lf 84122774184073)) (lf 1482805) (lf 129206375243971) (lf 127558852591782)) (node (node (lf 14966579355) (lf 14631256122) (lf 14966579355) (lf 14966579355)) (lf 864792845361676440) (lf 132506252353741) (lf 132507057873069))) (node (node (node (lf 565253) (lf 1925307) (lf 565253) (lf 565253)) (lf 127005338427555) (lf 106115557171361) (lf 14698504347)) (node (node (lf 46732801187861) (lf 3309861) (lf 46732801187861) (lf 46732801187861)) (lf 8707709976289488486564) (lf 118210990497987) (lf 141302345441489)) (node (node (lf 7969822190145161560200) (lf 117657945423896) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1499191) (lf 14027432139) (lf 62129454227497)) (node (node (lf 106113677910173) (lf 17047224384) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860077) (lf 51132995510293) (lf 1957999))) (node (node (node (lf 79791760533807327459983364) (lf 17114718431) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 101716168335525) (lf 5033730115) (lf 123709890928845)) (node (node (lf 7822230220957885309060) (lf 3342661) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819226791) (lf 3837319128084159971396) (lf 7181459523)) (node (node (lf 6241394717) (lf 126455112319016) (lf 6241394717) (lf 6241394717)) (lf 1515577) (lf 6375989319) (lf 128108474212521)) (node (node (lf 2886000675) (lf 128657088397396) (lf 2886000675) (lf 2886000675)) (lf 139101174472877) (lf 423386749323591702) (lf 132507192058031))) (node (node (node (lf 1433735) (lf 3162371) (lf 1433735) (lf 1433735)) (lf 32438613270563) (lf 55531042054213) (lf 123710025195679)) (node (node (lf 118209782161559) (lf 3211631) (lf 118209782161559) (lf 118209782161559)) (lf 106114751766697) (lf 128106595131529) (lf 1062977070777794724)) (node (node (lf 2214846491) (lf 138550545711156) (lf 2214846491) (lf 2214846491)) (lf 4362543129) (lf 62127843434569) (lf 1071986469458493610)) (node (node (lf 88253503491431971867082756) (lf 16107913328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691405487) (lf 53332287348809) (lf 508967238281003056)))) (node (node (node (node (lf 1335429) (lf 811091) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 17047568490) (lf 56628540153895) (lf 56628540153895)) (lf 292768064398032928) (lf 123709622493385)) (node (node (lf 3025491222364862709779) (lf 3178773) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7315234853) (lf 1630279) (lf 436900846807679008)) (node (node (lf 119307280507017) (lf 13422362641) (lf 119307280507017) (lf 119307280507017)) (lf 270246767524986900) (lf 129207314800843) (lf 62129454243941)) (node (node (lf 8191210140627843104918) (lf 128655343566906) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205636650) (lf 8855446076609906966672) (lf 139104396091621))) (node (node (node (lf 1613957) (lf 68726792364093) (lf 1613957) (lf 1613957)) (lf 8486285992611741450374) (lf 141300197728417) (lf 53332555767837)) (node (node (lf 99516071190675) (lf 3260715) (lf 99516071190675) (lf 99516071190675)) (lf 4228259887) (lf 127008023060679) (lf 8302034753247350751392)) (node (node (lf 102815008792731) (lf 128653061865496) (lf 102815008792731) (lf 102815008792731)) (lf 252231819058266134) (lf 14832771277) (lf 7584161865)) (node (node (lf 106113677893785) (lf 123158724870216) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311901) (lf 414379549934518292) (lf 62129856897103))) (node (node (node (lf 7379454313395251101828) (lf 141304359002305) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104984289447) (lf 6644359235) (lf 139103322218653)) (node (node (lf 30238650343447) (lf 3178833) (lf 30238650343447) (lf 30238650343447)) (lf 1450033) (lf 114912455614661) (lf 59930162520101)) (node (node (lf 10805813403) (lf 17047027752) (lf 10805813403) (lf 10805813403)) (lf 35737953558553) (lf 14027448519) (lf 1049465172316979368)) (node (node (lf 11476967587) (lf 14631485526) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401697948) (lf 122610110881943) (lf 131407411994799))) (node (node (node (lf 1695919) (lf 3227907) (lf 1695919) (lf 1695919)) (lf 96218878664867) (lf 97926681115943859833552900) (lf 140202833862863)) (node (node (lf 118209782210711) (lf 3187075) (lf 118209782210711) (lf 118209782210711)) (lf 7084346957107568115856) (lf 7969930299079227113608) (lf 495453140528414790)) (node (node (lf 2080595991) (lf 109963377180726) (lf 2080595991) (lf 2080595991)) (lf 101717107974313) (lf 62128917192781) (lf 68726792478821)) (node (node (lf 95119098552483) (lf 126458870415456) (lf 95119098552483) (lf 95119098552483)) (lf 106115691372703) (lf 53332287332425) (lf 132507192107217)))) (node (node (node (node (lf 1597575) (lf 2089213) (lf 1597575) (lf 1597575)) (lf 88859811120685952352403462) (lf 106115691421857) (lf 1008925627905638600)) (node (node (lf 84672462880915) (lf 3162395) (lf 84672462880915) (lf 84672462880915)) (lf 12684992683) (lf 56630151028807) (lf 141302345490649)) (node (node (lf 119307817394325) (lf 2080785) (lf 119307817394325) (lf 119307817394325)) (lf 103916265447573) (lf 1679437) (lf 7584161895)) (node (node (lf 53330676293663) (lf 116561118134336) (lf 53330676293663) (lf 53330676293663)) (lf 1548349) (lf 5704933395) (lf 139104396091565))) (node (node (node (lf 581639) (lf 68726725247036) (lf 581639) (lf 581639)) (lf 26940786663433) (lf 7121298999747529801888) (lf 68725718556701)) (node (node (lf 117110136283283) (lf 3309873) (lf 117110136283283) (lf 117110136283283)) (lf 7449468967) (lf 127008023109831) (lf 9445746396616225063072)) (node (node (lf 102815008776339) (lf 100066832859176) (lf 102815008776339) (lf 102815008776339)) (lf 105015777091735) (lf 15906611405) (lf 132506789404901)) (node (node (lf 7084274890716363292816) (lf 131954818023496) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187765) (lf 120960776315076) (lf 13503521126143666798638))) (node (node (node (lf 1679517) (lf 141304224686305) (lf 1679517) (lf 1679517)) (lf 128105521225897) (lf 13624729795) (lf 9298154428528259072156)) (node (node (lf 47832447049751) (lf 3162451) (lf 47832447049751) (lf 47832447049751)) (lf 62126769446953) (lf 128107132035271) (lf 468429893160960036)) (node (node (lf 10805813397) (lf 109963242962996) (lf 10805813397) (lf 10805813397)) (lf 35737953542185) (lf 14966972619) (lf 61030211084331)) (node (node (lf 24741763391523) (lf 128657222615126) (lf 24741763391523) (lf 24741763391523)) (lf 35738356244535) (lf 122060287959190) (lf 9372026984762366017742))) (node (node (node (lf 401425) (lf 3178765) (lf 401425) (lf 401425)) (lf 1053937981860438178) (lf 117111747289283) (lf 140202699579599)) (node (node (lf 7896026205551489900678) (lf 1785861) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3959857203) (lf 8560262142083443753096) (lf 495452590436827174)) (node (node (lf 6375596055) (lf 123157516910646) (lf 6375596055) (lf 6375596055)) (lf 101717107875993) (lf 101553901350691461298487312) (lf 68727060930661)) (node (node (lf 125906229436579) (lf 17047486560) (lf 125906229436579) (lf 125906229436579)) (lf 105015911309471) (lf 48933972287513) (lf 141303419347153)))) (node (node (node (node (lf 873787397950718084) (lf 2089195) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059377319) (lf 141300197744825) (lf 1008925627771322520)) (node (node (lf 46732801122323) (lf 3277089) (lf 46732801122323) (lf 46732801122323)) (lf 15906250925) (lf 98530627489893313900199942) (lf 123709890961617)) (node (node (lf 7969714099905612644488) (lf 100065759117336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366442524820) (lf 7315529805) (lf 7047274537)) (node (node (lf 53330676293657) (lf 125357211287616) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311931) (lf 1744981) (lf 9298240007368016167084))) (node (node (node (lf 1630343) (lf 1153060608667254972) (lf 1630343) (lf 1630343)) (lf 3837174991453258285064) (lf 9445602264933327044768) (lf 123709890977949)) (node (node (lf 117110136348821) (lf 3277119) (lf 117110136348821) (lf 117110136348821)) (lf 16040468655) (lf 1646665) (lf 6778806307)) (node (node (lf 981886983952629915) (lf 117659019165736) (lf 981886983952629915) (lf 981886983952629915)) (lf 104465954168982) (lf 6376005711) (lf 132506789404841)) (node (node (lf 2617548835) (lf 14631469140) (lf 2617548835) (lf 2617548835)) (lf 103916399665309) (lf 120960574849172) (lf 132507192090831))) (node (node (node (lf 647199) (lf 1157564759124345056) (lf 647199) (lf 647199)) (lf 8560118005452542083208) (lf 55530236715075) (lf 53332690001951)) (node (node (lf 100615582834835) (lf 3162463) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783085) (lf 119311039013061) (lf 128108474179749)) (node (node (lf 14832345237) (lf 123157382692916) (lf 14832345237) (lf 14832345237)) (lf 3825639465) (lf 16040845519) (lf 486447590205374506)) (node (node (lf 29140078370853) (lf 15034171488) (lf 29140078370853) (lf 29140078370853)) (lf 34638576148527) (lf 1777753) (lf 9372022478413690945710))) (node (node (node (lf 1450129) (lf 3293453) (lf 1450129) (lf 1450129)) (lf 1417261) (lf 125907840344261) (lf 9371954918371161194654)) (node (node (lf 3246879172297385738248) (lf 2080773) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 3691405347) (lf 113813212455107) (lf 131407143297191)) (node (node (lf 12819112095) (lf 105565599039546) (lf 12819112095) (lf 12819112095)) (lf 106115288604825) (lf 132505178595529) (lf 68726792429613)) (node (node (lf 125906229502117) (lf 138553766936676) (lf 125906229502117) (lf 125906229502117)) (lf 7084410014100092207262) (lf 6510288921) (lf 141303419314353))))) (node (node (node (node (node (lf 548899) (lf 9445818464107209818288) (lf 548899) (lf 548899)) (node (lf 56627600613411) (lf 17047535718) (lf 56627600613411) (lf 56627600613411)) (lf 1581121) (lf 123709622509769)) (node (node (lf 1812127763) (lf 3260687) (lf 1812127763) (lf 1812127763)) (lf 4094042157) (lf 8412670170696942895236) (lf 53332555735073)) (node (node (lf 119307280507029) (lf 15435874311) (lf 119307280507029) (lf 119307280507029)) (lf 33538661834789) (lf 129207314784459) (lf 1071984270166769830)) (node (node (lf 12819095703) (lf 123157785346106) (lf 12819095703) (lf 12819095703)) (lf 1531963) (lf 132506252353737) (lf 139104127639781))) (node (node (node (lf 1122437) (lf 1794235) (lf 1122437) (lf 1122437)) (lf 127005875298467) (lf 141300197728441) (lf 999920078253801626)) (node (node (lf 83417800140907063963435012) (lf 3162407) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1433647) (lf 127007083520195) (lf 123709622460577)) (node (node (lf 1270031589472165906) (lf 14630977560) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 34638307581975) (lf 13758980293) (lf 7047258185)) (node (node (lf 106113677910169) (lf 116561655005256) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860061) (lf 414379549934633028) (lf 62129856929895))) (node (node (node (lf 110512261243017) (lf 17114718399) (lf 110512261243017) (lf 110512261243017)) (lf 92919941079177) (lf 5570601027) (lf 139103322218709)) (node (node (lf 1237015) (lf 3162439) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 3837319124235667931144) (lf 7181459491)) (node (node (lf 4093878293) (lf 128654135607336) (lf 4093878293) (lf 4093878293)) (lf 31339772813337) (lf 7449731143) (lf 132506789159081)) (node (node (lf 6644129827) (lf 131955623329876) (lf 6644129827) (lf 6644129827)) (lf 139100905971885) (lf 396364601467912214) (lf 140203907735759))) (node (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (lf 58827831861283) (lf 55531042086981) (lf 123710025162959)) (node (node (lf 100615985488019) (lf 3285391) (lf 100615985488019) (lf 100615985488019)) (lf 132503030833321) (lf 128107668971721) (lf 127558718357668)) (node (node (lf 2214846487) (lf 17047126068) (lf 2214846487) (lf 2214846487)) (lf 3825541145) (lf 62128917192783) (lf 1941613)) (node (node (lf 88255274378863047984037892) (lf 16913219708) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405471) (lf 6510288983) (lf 508967238012370992)))) (node (node (node (node (lf 1597573) (lf 811059) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 138554572243056) (lf 56628540137507) (lf 56628540137507)) (lf 292766964886405152) (lf 123709622493337)) (node (node (lf 10134659219) (lf 3227925) (lf 10134659219) (lf 10134659219)) (lf 7315365933) (lf 47833655337027) (lf 436899747296051232)) (node (node (lf 119309428007063) (lf 14227767313) (lf 119309428007063) (lf 119309428007063)) (lf 252230719546621972) (lf 981897982156300482) (lf 7047274597)) (node (node (lf 1318945) (lf 131953878499386) (lf 1318945) (lf 1318945)) (lf 279256166205636634) (lf 8855446076609772716176) (lf 132507057823949))) (node (node (node (lf 73735) (lf 8389492828) (lf 73735) (lf 73735)) (lf 8486322024707362447494) (lf 106115288670369) (lf 68725987057741)) (node (node (lf 117108257235091) (lf 3309867) (lf 117108257235091) (lf 117108257235091)) (lf 7449485359) (lf 118211393151171) (lf 9445746397716005191840)) (node (node (lf 120407194837147) (lf 138548666662936) (lf 120407194837147) (lf 120407194837147)) (lf 279253966913847318) (lf 15906513101) (lf 7584161833)) (node (node (lf 123705863938201) (lf 125357748158536) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810925) (lf 121510599237829) (lf 62129856897071))) (node (node (node (lf 630813) (lf 141304358904033) (lf 630813) (lf 630813)) (lf 101716168335497) (lf 3615931174303144902723) (lf 139103053717709)) (node (node (lf 47830836387863) (lf 3211601) (lf 47830836387863) (lf 47830836387863)) (lf 35737416622121) (lf 119310502125765) (lf 59930162274341)) (node (node (lf 10537361557) (lf 100067638165556) (lf 10537361557) (lf 10537361557)) (lf 4362543159) (lf 14966989007) (lf 1080992019110232232)) (node (node (lf 11476983971) (lf 123159664394326) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401632412) (lf 119311441649815) (lf 140203773485231))) (node (node (node (lf 927837191354318982) (lf 3350935) (lf 927837191354318982) (lf 927837191354318982)) (lf 129204227498147) (lf 112713432342723) (lf 140202833862815)) (node (node (lf 6715326495144419672198) (lf 3219847) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8855234388183685070992) (lf 8560226109437932765320) (lf 495453140528414758)) (node (node (lf 4228112411) (lf 116560447045686) (lf 4228112411) (lf 4228112411)) (lf 101717107974297) (lf 62128917192777) (lf 59930565189709)) (node (node (lf 99517145063587) (lf 128657893703776) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117047) (lf 6510288981) (lf 132507192107185)))) (node (node (node (node (lf 1335443) (lf 2072811) (lf 1335443) (lf 1335443)) (lf 96218610196643) (lf 141300197744829) (lf 1008925627905638552)) (node (node (lf 1220629) (lf 3244315) (lf 1220629) (lf 1220629)) (lf 15906218155) (lf 56630687899719) (lf 123710025179297)) (node (node (lf 119309428007061) (lf 2080913) (lf 119309428007061) (lf 119309428007061)) (lf 101716973625493) (lf 5167996997) (lf 62129454243913)) (node (node (lf 35736342732825) (lf 117660629778496) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026805) (lf 5839151171) (lf 139104127590605))) (node (node (node (lf 1122439) (lf 68726725247036) (lf 1122439) (lf 1122439)) (lf 31339370061861) (lf 9445602264933595545776) (lf 12839366271999003951132)) (node (node (lf 99516339658901) (lf 3211577) (lf 99516339658901) (lf 99516339658901)) (lf 7449600047) (lf 7896134315035445444742) (lf 6913040483)) (node (node (lf 120407194820755) (lf 102265856147496) (lf 120407194820755) (lf 120407194820755)) (lf 101717107859607) (lf 8707854109071898132676) (lf 128108608659657)) (node (node (lf 8264866511433774596240) (lf 138551887888456) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557187757) (lf 990910679573102740) (lf 13503516619794991923246))) (node (node (node (lf 1679533) (lf 141304224686273) (lf 1679533) (lf 1679533)) (lf 6789194545579406164104) (lf 111063963566275) (lf 9298167940976408625308)) (node (node (lf 84023517438318590189256710) (lf 3178845) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 91880723694654925561987088) (lf 114912455614601) (lf 486445941139210276)) (node (node (lf 12684894365) (lf 116560312827956) (lf 12684894365) (lf 12684894365)) (lf 35737953542169) (lf 16040714443) (lf 59930565173291)) (node (node (lf 29139809902627) (lf 131955757547606) (lf 29139809902627) (lf 29139809902627)) (lf 35738356244527) (lf 118761685827734) (lf 9372026984762366017710))) (node (node (node (lf 663569) (lf 3195149) (lf 663569) (lf 663569)) (lf 1053944579064430763) (lf 125907840311491) (lf 140202699579551)) (node (node (lf 7896026205551422750854) (lf 1785989) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3557187619) (lf 1663051) (lf 131407277777095)) (node (node (lf 6375858207) (lf 131953610063926) (lf 6375858207) (lf 6375858207)) (lf 106115288703145) (lf 114912858317001) (lf 68727060930637)) (node (node (lf 99517413531813) (lf 126459138850916) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866527) (lf 5973385241) (lf 141303419347121)))) (node (node (node (node (lf 73733) (lf 2089179) (lf 73733) (lf 73733)) (lf 127005338443943) (lf 106115691323553) (lf 14967087323)) (node (node (lf 29139004497941) (lf 3293473) (lf 29139004497941) (lf 29139004497941)) (lf 12684992677) (lf 98531217785703672605851654) (lf 141302345474265)) (node (node (lf 7969822190145161576596) (lf 102264782405656) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101167217803412) (lf 6241755205) (lf 57731273269289)) (node (node (lf 87045020344130017658339344) (lf 128655746220096) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 33539064504365) (lf 51132995625029) (lf 9298240007368015970476))) (node (node (node (lf 1122313) (lf 17249067231) (lf 1122313) (lf 1122313)) (lf 3837174995301750325256) (lf 9445602263833815416992) (lf 121510733455565)) (node (node (lf 6641530511650192507012) (lf 3350935) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11745452199) (lf 40136939708425) (lf 7181492323)) (node (node (lf 1286173) (lf 14631108648) (lf 1286173) (lf 1286173)) (lf 101167352037526) (lf 7449747535) (lf 128108608430249)) (node (node (lf 2885984291) (lf 123159530176596) (lf 2885984291) (lf 2885984291)) (lf 106115557138605) (lf 1761367) (lf 132507192090799))) (node (node (node (lf 647215) (lf 1157564759124345024) (lf 647215) (lf 647215)) (lf 8560118009301034123400) (lf 55531042021443) (lf 1576312652513787934)) (node (node (lf 118207768879251) (lf 3318163) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783081) (lf 128107132035269) (lf 130307497435301)) (node (node (lf 14832607389) (lf 126455917625396) (lf 14832607389) (lf 14832607389)) (lf 3825639449) (lf 8781650092566125297862) (lf 16040960235)) (node (node (lf 55528357437477) (lf 15302606948) (lf 55528357437477) (lf 55528357437477)) (lf 34638576148511) (lf 53332287348821) (lf 1974385))) (node (node (node (lf 1712273) (lf 3326221) (lf 1712273) (lf 1712273)) (lf 3288703019) (lf 125908377215173) (lf 9371954918371161129118)) (node (node (lf 3246879176145877778440) (lf 2080901) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 3691405331) (lf 120410416455883) (lf 130857454854342)) (node (node (lf 14966595743) (lf 109963645616186) (lf 14966595743) (lf 14966595743)) (lf 864792845495992488) (lf 132506252353743) (lf 110016382146554406048989228)) (node (node (lf 6641602578041397330052) (lf 17047519332) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9371810785588751548590) (lf 5973286937) (lf 132506789224625))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9445818464106941382832) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239724216359) (lf 131957099724906) (lf 30239724216359) (lf 30239724216359)) (lf 292768064666533936) (lf 123709622509721)) (node (node (lf 5570224147) (lf 3293455) (lf 5570224147) (lf 5570224147)) (lf 7315267629) (lf 8412670172895966150788) (lf 436900847076180048)) (node (node (lf 88520954929289) (lf 2080775) (lf 88520954929289) (lf 88520954929289)) (lf 33538661720085) (lf 120410416439491) (lf 130857387475110)) (node (node (lf 14966579351) (lf 125356808634426) (lf 14966579351) (lf 14966579351)) (lf 34638710399019) (lf 8265082710607389065360) (lf 130307900350669))) (node (node (node (lf 1220741) (lf 1144052859522465978) (lf 1220741) (lf 1220741)) (lf 127005875364007) (lf 106115557105825) (lf 1810525)) (node (node (lf 83418980732527781374738436) (lf 3162411) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719403) (lf 118211393167559) (lf 141302345441441)) (node (node (lf 1270046982769180699) (lf 123155503644696) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 279253966913945638) (lf 15906480331) (lf 7047258153)) (node (node (lf 123705863954585) (lf 117661166649416) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311925) (lf 414379549934632980) (lf 62129856929871))) (node (node (node (lf 6198790635083801870468) (lf 17114587327) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104447402149) (lf 6644342851) (lf 123709890928797)) (node (node (lf 30238247673875) (lf 3162443) (lf 30238247673875) (lf 30238247673875)) (lf 16040583343) (lf 3837319128084159971336) (lf 1876069)) (node (node (lf 6241361941) (lf 131952670539816) (lf 6241361941) (lf 6241361941)) (lf 3825655861) (lf 7449862223) (lf 1080992019110461640)) (node (node (lf 3615787041520735256611) (lf 138552693194836) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 139100905971869) (lf 423386749323493398) (lf 140203907735727))) (node (node (node (lf 1433759) (lf 3195139) (lf 1433759) (lf 1433759)) (lf 10994520702001000833058) (lf 97926090784102505085681668) (lf 140202833862871)) (node (node (lf 118208171532435) (lf 3342703) (lf 118208171532435) (lf 118208171532435)) (lf 132504104607917) (lf 128107132035209) (lf 129757741613220)) (node (node (lf 4228128799) (lf 102266795671606) (lf 4228128799) (lf 4228128799)) (lf 94298575369917379513745432) (lf 53331750395977) (lf 62129722712165)) (node (node (lf 88255274414894044026257412) (lf 2080986) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 140200686117051) (lf 5973401673) (lf 508966138500743216)))) (node (node (node (node (lf 1204359) (lf 679987) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 17047617648) (lf 56628540203047) (lf 56628540203047)) (lf 106115691421881) (lf 119311307448473)) (node (node (lf 10403094675) (lf 3277077) (lf 10403094675) (lf 10403094675)) (lf 11879686315) (lf 56629748359235) (lf 123710025212065)) (node (node (lf 88520954912905) (lf 1785873) (lf 88520954912905) (lf 88520954912905)) (lf 270245118056103956) (lf 1053955576194228418) (lf 57731273498697)) (node (node (lf 35736342749209) (lf 138550948364346) (lf 35736342749209) (lf 35736342749209)) (lf 270248416591036442) (lf 5839167571) (lf 132507057823917))) (node (node (node (lf 188423) (lf 8389492796) (lf 188423) (lf 188423)) (lf 8486322024707295297670) (lf 141300197695649) (lf 68725987057693)) (node (node (lf 99516339626131) (lf 3178801) (lf 99516339626131) (lf 99516339626131)) (lf 4228243499) (lf 127007486173379) (lf 9445746397716005126304)) (node (node (lf 102814874558611) (lf 17046896664) (lf 102814874558611) (lf 102814874558611)) (lf 279253416822489110) (lf 14832738501) (lf 62129453998121)) (node (node (lf 123708011454621) (lf 126457259802696) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810909) (lf 119311307415701) (lf 61030076833871))) (node (node (node (lf 9887797121271134814212) (lf 141304358904001) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 128105521160359) (lf 13356277955) (lf 139103053717661)) (node (node (lf 47832447000599) (lf 3244369) (lf 47832447000599) (lf 47832447000599)) (lf 62125695688745) (lf 128106595147973) (lf 486445941139456068)) (node (node (lf 12684861595) (lf 102266661453876) (lf 12684861595) (lf 12684861595)) (lf 3825655849) (lf 16040730831) (lf 1080992018976014504)) (node (node (lf 93469629776035) (lf 125358687682646) (lf 93469629776035) (lf 93469629776035)) (lf 9298010295745849426076) (lf 122609976533143) (lf 140203773452495))) (node (node (node (lf 139273) (lf 3178761) (lf 139273) (lf 139273)) (lf 129204361715875) (lf 117111478853827) (lf 122610245099727)) (node (node (lf 7895918115861830975622) (lf 14227767301) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8855301943827497287824) (lf 8560262138234951729288) (lf 468430992672604198)) (node (node (lf 6375596059) (lf 117659958689846) (lf 6375596059) (lf 6375596059)) (lf 106115288719529) (lf 101553310987325458780586000) (lf 68726792478797)) (node (node (lf 125905424130211) (lf 131956428636256) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117039) (lf 53332287332377) (lf 132507191877809)))) (node (node (node (node (lf 1597587) (lf 2072795) (lf 1597587) (lf 1597587)) (lf 100616656707747) (lf 106115691389105) (lf 977398781112287384)) (node (node (lf 29138736029715) (lf 3277083) (lf 29138736029715) (lf 29138736029715)) (lf 11879686309) (lf 56630687883331) (lf 123710025113761)) (node (node (lf 119309428072601) (lf 92369177608216) (lf 119309428072601) (lf 119309428072601)) (lf 103915996881045) (lf 5436448837) (lf 62129454243881)) (node (node (lf 53328528777241) (lf 14631305280) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026797) (lf 5839151123) (lf 139104127590573))) (node (node (node (lf 1237127) (lf 17249050861) (lf 1237127) (lf 1237127)) (lf 26940786647049) (lf 9445602264933595545760) (lf 123709890978005)) (node (node (lf 117108525703317) (lf 3277113) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 8486430125394151096454) (lf 7181475939)) (node (node (lf 837756402579759250) (lf 105564391079976) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642742935) (lf 1695823) (lf 128108608659625)) (node (node (lf 8265006124671624773776) (lf 17047289928) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557187741) (lf 120960776315028) (lf 132507192090855))) (node (node (node (lf 918828892453732484) (lf 141304224555201) (lf 918828892453732484) (lf 918828892453732484)) (lf 8560118009301034123428) (lf 1613893) (lf 1826911)) (node (node (lf 84023517546408279781031942) (lf 3195229) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 91882494582086001678942224) (lf 119310502125705) (lf 130307766132933)) (node (node (lf 14832378013) (lf 117659824472116) (lf 14832378013) (lf 14832378013)) (lf 4362543157) (lf 14966972615) (lf 495455339820105802)) (node (node (lf 55528088969251) (lf 138552827412566) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244511) (lf 999917878962077846) (lf 8855513644349823500462))) (node (node (node (lf 1187977) (lf 3244301) (lf 1187977) (lf 1187977)) (lf 1053944578930204834) (lf 125908377182403) (lf 9371954918371161194702)) (node (node (lf 1253401) (lf 15301640197) (lf 1253401) (lf 1253401)) (lf 3557187603) (lf 1486230763086635074) (lf 131407277777063)) (node (node (lf 10805829787) (lf 138550679928886) (lf 10805829787) (lf 10805829787)) (lf 106115288703129) (lf 132505178595533) (lf 68727060930605)) (node (node (lf 125905692598437) (lf 128658162139236) (lf 125905692598437) (lf 125905692598437)) (lf 140200551833775) (lf 6510288969) (lf 132507057660081)))) (node (node (node (node (lf 172037) (lf 2089147) (lf 172037) (lf 172037)) (lf 127005875314855) (lf 141300197744801) (lf 14832853195)) (node (node (lf 46731190542357) (lf 3178789) (lf 46731190542357) (lf 46731190542357)) (lf 15906218149) (lf 98531217821735768159698950) (lf 123709890961569)) (node (node (lf 7969822186296669536392) (lf 109961363914776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366241058964) (lf 7315497029) (lf 7584161893)) (node (node (lf 87046200935750735069642768) (lf 131954281152576) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064504349) (lf 51132995624981) (lf 9298226494919463764140))) (node (node (node (lf 40134926082057) (lf 17249067199) (lf 40134926082057) (lf 40134926082057)) (lf 3837174995301750308872) (lf 1597507) (lf 139103053766869)) (node (node (lf 7822122132367603810436) (lf 3178821) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226795) (lf 44535120453641) (lf 6913024067)) (node (node (lf 6241361947) (lf 123156577386536) (lf 6241361947) (lf 6241361947)) (lf 855785096552431766) (lf 5302214727) (lf 132506789388489)) (node (node (lf 3422855203) (lf 125358553464916) (lf 3422855203) (lf 3422855203)) (lf 106115557138589) (lf 47834326425623) (lf 140203907735783))) (node (node (node (lf 9961593105864873607174) (lf 1157564759124213952) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560118009301034107016) (lf 46734412161093) (lf 123710025195735)) (node (node (lf 100615985504407) (lf 3342701) (lf 100615985504407) (lf 100615985504407)) (lf 132503030849705) (lf 114912455598217) (lf 129757943210180)) (node (node (lf 8117414157133615939732) (lf 128654940913716) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953443865) (lf 1712209) (lf 131407546245323)) (node (node (lf 55528894308389) (lf 15436824678) (lf 55528894308389) (lf 55528894308389)) (lf 11732417495893935505438) (lf 48934106603593) (lf 62129856946257))) (node (node (node (lf 1543675923) (lf 3162383) (lf 1543675923) (lf 1543675923)) (lf 3020251173) (lf 125908377247941) (lf 9371954918370892693662)) (node (node (lf 3246879176145877762056) (lf 12214255623) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 3959840803) (lf 129206509478091) (lf 130857454854310)) (node (node (lf 10671579287) (lf 116560715481146) (lf 10671579287) (lf 10671579287)) (lf 833265998702641304) (lf 123709085556937) (lf 132507057873125)) (node (node (lf 8412490009117514285188) (lf 128658296356966) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9371810785588751548574) (lf 123709622509781) (lf 9445818464107210014928))))) (node (node (node (node (node (lf 1204357) (lf 9445818463007429755056) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 138554169589866) (lf 56628003282983) (lf 56628003282983)) (lf 292768064666533920) (lf 119311441666201)) (node (node (lf 5570256915) (lf 3326223) (lf 5570256915) (lf 5570256915)) (lf 4094009381) (lf 8412670172896167501956) (lf 436900847076180000)) (node (node (lf 119307817394327) (lf 2080903) (lf 119307817394327) (lf 119307817394327)) (lf 270246767524986916) (lf 129206509461699) (lf 1908841)) (node (node (lf 14966841503) (lf 126456320278586) (lf 14966841503) (lf 14966841503)) (lf 33539064487979) (lf 8855378520966094717072) (lf 130307900350637))) (node (node (node (lf 1351813) (lf 2072701) (lf 1351813) (lf 1351813)) (lf 6715398561535624495238) (lf 141300197728433) (lf 68725987057749)) (node (node (lf 86321931657363) (lf 3244331) (lf 86321931657363) (lf 86321931657363)) (lf 3288719399) (lf 127007486189767) (lf 9445746397716005191888)) (node (node (lf 87421711769747) (lf 125354526933016) (lf 87421711769747) (lf 87421711769747)) (lf 279253966913945622) (lf 14027432133) (lf 57731139051561)) (node (node (lf 123708011454623) (lf 14631370824) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311917) (lf 396363501956268052) (lf 62129856929839))) (node (node (node (lf 7379382255801213173892) (lf 1153061708313116862) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 101716705222823) (lf 5570617411) (lf 139103322218701)) (node (node (lf 47830433718291) (lf 3342667) (lf 47830433718291) (lf 47830433718291)) (lf 8781505959783715651750) (lf 3837319128084159954952) (lf 59930162520133)) (node (node (lf 6241624093) (lf 138549740404776) (lf 6241624093) (lf 6241624093)) (lf 35737953558569) (lf 14027448523) (lf 1080992019110461608)) (node (node (lf 11208532131) (lf 17047388244) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401697964) (lf 122610110881991) (lf 131407411994831))) (node (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (lf 10994736874783114616866) (lf 97926681079912863791333380) (lf 123710025162911)) (node (node (lf 118209782145171) (lf 3252619) (lf 118209782145171) (lf 118209782145171)) (lf 132504104607913) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 6375612447) (lf 105565330604086) (lf 6375612447) (lf 6375612447)) (lf 106115288719541) (lf 62127843418185) (lf 68727060930667)) (node (node (lf 88255274414894044227608580) (lf 125359358771296) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 106115691372719) (lf 5973401625) (lf 141303419363565)))) (node (node (node (node (lf 1335431) (lf 6577340466) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 17047715964) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691421873) (lf 123709622395033)) (node (node (lf 10403111059) (lf 3227927) (lf 10403111059) (lf 10403111059)) (lf 11611234469) (lf 47834058006599) (lf 123710025179345)) (node (node (lf 101715631349909) (lf 1786001) (lf 101715631349909) (lf 101715631349909)) (lf 270246767524872212) (lf 1053962173398221003) (lf 57731273498665)) (node (node (lf 53328528793625) (lf 17047175226) (lf 53328528793625) (lf 53328528793625)) (lf 855787295844155546) (lf 5704933443) (lf 139104396091597))) (node (node (node (lf 319495) (lf 8389361724) (lf 319495) (lf 319495)) (lf 1384489) (lf 141300197630113) (lf 68725718556749)) (node (node (lf 117108525670547) (lf 3211569) (lf 117108525670547) (lf 117108525670547)) (lf 4228243495) (lf 127008023044291) (lf 9445746397715736690848)) (node (node (lf 120407060603027) (lf 98967321215016) (lf 120407060603027) (lf 120407060603027)) (lf 105015777091751) (lf 15906480325) (lf 7047028777)) (node (node (lf 123708011454617) (lf 128656283091016) (lf 123708011454617) (lf 123708011454617)) (lf 95507501207548606221221916) (lf 121510330671253) (lf 61030076833839))) (node (node (node (lf 1417373) (lf 141304358772929) (lf 1417373) (lf 1417373)) (lf 128104984289445) (lf 13624713411) (lf 8265136760400524181660)) (node (node (lf 47832446984211) (lf 3342673) (lf 47832446984211) (lf 47832446984211)) (lf 62125695672361) (lf 119311039013063) (lf 486445941139456036)) (node (node (lf 14832345243) (lf 105565196386356) (lf 14832345243) (lf 14832345243)) (lf 3825655833) (lf 13893198023) (lf 1925227)) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 122060287959238) (lf 140203773452463))) (node (node (node (lf 270353) (lf 3211529) (lf 270353) (lf 270353)) (lf 837765199746654370) (lf 125907571876035) (lf 122610245099679)) (node (node (lf 7896026202252887867526) (lf 14362001413) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3691421747) (lf 8560262142083443769480) (lf 495453140528185382)) (node (node (lf 4228112407) (lf 14631223350) (lf 4228112407) (lf 4228112407)) (lf 106115288719513) (lf 101553901283135817486237712) (lf 68726792478765)) (node (node (lf 99517413499043) (lf 138553498501216) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117023) (lf 5973385289) (lf 141303419347177)))) (node (node (node (node (lf 1597603) (lf 2072763) (lf 1597603) (lf 1597603)) (lf 127004935774371) (lf 106115691389089) (lf 1008925627905540248)) (node (node (lf 46730922074131) (lf 3211553) (lf 46730922074131) (lf 46730922074131)) (lf 12685025453) (lf 56630687948871) (lf 141302345490593)) (node (node (lf 6789122479188201341064) (lf 98966247473176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366442524836) (lf 6241787981) (lf 7047274569)) (node (node (lf 53330676293661) (lf 123158187999296) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026781) (lf 12470386349580669698066) (lf 9298240007368016167116))) (node (node (node (lf 1368199) (lf 16980353213) (lf 1368199) (lf 1368199)) (lf 3837174995301750325284) (lf 9445602264933595480224) (lf 123709890977997)) (node (node (lf 117110136316053) (lf 3277117) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 8486466157489704943750) (lf 6778806339)) (node (node (lf 981871590655615122) (lf 109962437656616) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954168998) (lf 5436465223) (lf 132506789404873)) (node (node (lf 1335331) (lf 117661971955796) (lf 1335331) (lf 1335331)) (lf 103916399665325) (lf 118761551593620) (lf 140203907735787))) (node (node (node (lf 385055) (lf 141303419248833) (lf 385055) (lf 385055)) (lf 8560081976655523119240) (lf 46734143692867) (lf 53332690001999)) (node (node (lf 87421443301523) (lf 3277149) (lf 87421443301523) (lf 87421443301523)) (lf 91882494649641645491191824) (lf 128106595147913) (lf 130307766132901)) (node (node (lf 12684861589) (lf 14631206964) (lf 12684861589) (lf 12684861589)) (lf 31339638497305) (lf 16040714439) (lf 495455339820105770)) (node (node (lf 55528894275619) (lf 17047404630) (lf 55528894275619) (lf 55528894275619)) (lf 35738356211743) (lf 122060220711062) (lf 9372026984762365821102))) (node (node (node (lf 1319057) (lf 3260685) (lf 1319057) (lf 1319057)) (lf 1053944579064422562) (lf 117111747322053) (lf 8265145767599913156766)) (node (node (lf 3246879176145877778452) (lf 15435874309) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 3959873587) (lf 1486246156383649867) (lf 128108608413863)) (node (node (lf 10805829783) (lf 17047142454) (lf 10805829783) (lf 10805829783)) (lf 101716973658265) (lf 123709085573321) (lf 68726792429645)) (node (node (lf 125906229469349) (lf 131956697071716) (lf 125906229469349) (lf 125906229469349)) (lf 140200551833759) (lf 53332287234073) (lf 141303419314385)))) (node (node (node (node (lf 303109) (lf 1925339) (lf 303109) (lf 303109)) (lf 100617059360931) (lf 106115557171377) (lf 14967070875)) (node (node (lf 46732801155093) (lf 3227941) (lf 46732801155093) (lf 46732801155093)) (lf 15906349229) (lf 113812943986883) (lf 123709890896033)) (node (node (lf 7969822190145161576584) (lf 116558433779736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163456660) (lf 7315628109) (lf 62129454227529)) (node (node (lf 87046201075363972919820304) (lf 138551351017536) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570860085) (lf 46734814781461) (lf 9298240007367613317292))) (node (node (node (lf 79790579942186610048679940) (lf 141304358887615) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318121824421) (lf 4765294659) (lf 121510733455517)) (node (node (lf 7822230220957683957892) (lf 3227973) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452267) (lf 48933703852041) (lf 6913024035)) (node (node (lf 4093911069) (lf 125355600674856) (lf 4093911069) (lf 4093911069)) (lf 104465886920854) (lf 7449731147) (lf 132506789388457)) (node (node (lf 6644080675) (lf 126458065109076) (lf 6644080675) (lf 6644080675)) (lf 139101174472885) (lf 423386749323591750) (lf 132507192058063))) (node (node (node (lf 1302663) (lf 1157563658807279808) (lf 1302663) (lf 1302663)) (lf 1400875) (lf 55530505183301) (lf 123710025195727)) (node (node (lf 118208171548823) (lf 3162479) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607919) (lf 128107668906181) (lf 129757943210148)) (node (node (lf 1302559) (lf 131953475846196) (lf 1302559) (lf 1302559)) (lf 4362543145) (lf 53331750412361) (lf 15906726059)) (node (node (lf 55528894341157) (lf 15705260138) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405495) (lf 5973401685) (lf 508967238281003088))) (node (node (node (lf 1812111379) (lf 3211535) (lf 1812111379) (lf 1812111379)) (lf 7315234859) (lf 7822338331541218279556) (lf 1843297)) (node (node (lf 88520954929301) (lf 1785863) (lf 88520954929301) (lf 88520954929301)) (lf 3959840787) (lf 120410282221763) (lf 1071984270166769830)) (node (node (lf 12819095707) (lf 117660227125306) (lf 12819095707) (lf 12819095707)) (lf 864792845495894168) (lf 132505178579145) (lf 132507057873101)) (node (node (lf 1368103) (lf 131956831289446) (lf 1368103) (lf 1368103)) (lf 9371810785588751483038) (lf 119311441764553) (lf 9445818464107210014896))))))
set_option maxRecDepth 524288 in
private def p2388822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26c1d6830897c705141844be1901a0ca243cc04d11b621e25efc76710592f763ff852b10092f6e0d6843690cb21940024bd9888e203a433c2d3009a219c4574bd7809a119443a88bf91ce22fa5eac2a9054e0c925e7c1cf179d2f4e021811697a3082c35f86ea979f07fc1294bc5978a1ba25e6c4550aba13a25e5c39110592f263b8882c978f12ac2e745078a0e114a5e2c8090b852f0e42b858310092ace23c86dc8f331e3455947978f2e014c3cc48c391d2230a5e0c6cf0da61adc2324bbf843a0cda5dec223067d0ff6253870087f70ff403283fa8c9b124c2e2464b8c5a20bc09f86868c93193432580548c8f191c3248054977714dc2df4bb98846104c19b4bb7830e0ffa5dac56b0f461c4c3b387de8bb7176c5a44bb38e161bb25d8c31b062e055c05e4baf87d2037419c4bad9036208c4c74bab93ca2ea640e8980933726241cc899a948f291c01486e2974f14ac2c24ba585ee0f441924a9d806e2a725d1c2dd0f8a20125d0c2f105de25925cfc1830bad27f635986b513f921f6474887c973b113c28648df91d2237a5cdc2f1060d2e661778a36972f1da44154b9585a21f925c9c5ff14492e460fb8252971f11842604b8d802a12bc07585d697171acc3b88b0a97130de42184b87807a08e25c2cb19062d2e0e01e84c297030e944174b7f89262df62b584c096f71cf45574b7983ee1cd43714b5f96be1b925bbc73d100d0c8e19186ee9103220402e4b758926170a5b9c7310db92dc6361880e96df0fac4234b6d839e1b3a5b5c0b702412da63b1882a96cf1dc44154b658f461aec3744b638ad617d43424b6181620c725afc1f70e952d462fc8b5096bb07dc12e4b5b8ec61b325acc2090dd52d5e0708b5586de047a5a9c58d16292d460cc8686969f177c2c685c0969b03342e04b4b85a21f825a4c58d0b452d1e35a87650d9d2d163918a54968716342d24b4185ee2cfe2c6880e967b088c3824b3b84461c0259cc2f7064d2cde2b587de966b15ac3f24b3389261bb2598c36708752cbe31285b888bf117c3664b2d8b262182591c0cd16452cae17f880e96531da44164b2784121bb2560cac110592c962c7859114592c8e1e883268ed71ad43b584630d9923ae35a87650e3a1b32432c8eb10c921fe43f805c964312242e149139226206c4874b1f81360c2258ec35505e20e4c1834b1b843a0cfa438c87100992c661c8882e962f0e7c41748638e462c2a430c86310c12c5624985be9627027c2d24b1187d610e2587c09f06112c363b3882a9617118436648c591d223121e4c44f0a4612121e3c3c9009e0f1a556c58115592c261b68b07843a096a582c52b0a4e1b72581c7c104421bf2580c36d066d2b2e2588aca95ff14c402a86490f392bf6095862295f714b423f4af9895e2be437d85d70f821efc074806a95f3005c25786fb0e021f041134af78a5a121257ac7c110090d5e1ab8af3807a03f2578c177030610da577c379035e047a576c60f0d5d2bae1df831895d3129c37d4ae78c02174a572c6630d4d2b8e3068a1a95c31cdc37e4adf8952174a56ec1f706352b6e173843295b32a3c4764ad783d62b56109825895a7085419d4ad1843a0cea567c663159b12942ea4acb8f7e1bea564c7630db92a3e2ef8a8e958f11ec2db4a6983fe0cea47bc8f714d223d2518c55d0d59235651888d494531aec3888a28958b07dc39f877d0dbd2b0e1b98a9294f70dcc53d48d991d22362560c391062d2afe1d88316957b1c1c37d488786e60b9c218486b80ba21ac4434abb873e0e2a55cc56b0d112ade40685a6956b113425a4ab38f160152558c76310592abe23d86dc955b1e2c4034a998f1e2a62555c3eb14fd2aa635986e8954f1acc3764aa587be0ce2551c21d0df92a8625486fa953f087453b4a9d858201aa54dc65d0ba12a663c88054952f11dc2d84a9585ee0c92448c8e9112113e623a84f908a52a4e173843895230e941874a8f804200745444a8d8d761baa545c47d00a92a262c685a6950f0e644174a8588e216c2541c79500a92a0647c881b11e129fe1b3833894e317f45384a7d8cde175a53dc2e7087529e600f801d061529de1b4833a94eb11d42d84a738f121b7a538c6650ba129be23d86430b6129b61b983b114d529a63598a6894d707dc18b4a698042007c3684a6789221ba2532c8631122048a52dc4a914b5298e24b85bf0a8a1ba2530c4a90e01297e00f801b0479297635d880e94b717fc2e94a59909e180c33286ae9153225447188a894af0bc41cf830694ab11843684a538d661b3a528c0b10b69293e23e85ad063a0ef4526c3bb00a9292e46288e91179292637186df0a5e1e3402a4a478dc61b7c297847e9487155c5214a458f9e155c0354a43858a01aa520c7650d9928fe3d187de947b024c2d24a3b839e1b9251cc093061528de0668326946b08241924a3381321692518c8eb112d21fe43f8873809a219e4338872945f1e8c375486190c20012516c005009a2184474887094571bb44f44a2989261ba2513c3a51059289625485ce9447001402e886511d621fa510c87f00b9287e17b880e943b08743804a1b816e16da50cc1f70dc5285e50b89cb0bea269250bc5e30bca26a250aca1512ce0d544a54a15868a0d2c4a74a13942627cc38889f694271c2c38e89fe942328444db85e3137528462f585df1395) (q (ReplayFast.packedGroup 6 0x320e0a5808d004930c601e84c51862131a640c20915290e76178839c97c71ccc550439d873a2f8a58fc2f1073a2c7a1cdc39b12c531fe1d0882d04fe0e2263ec55f091e131263dc77900d531e61cc8c778332101a632c5e313ad318631389b888930554090439b92920d64630894913e23134224839a82d305a4041812287372c5c1cf82f10612024c1cd89c7187a27ec5f3891111f2189431585b50b7221d42ec847b110a0e2c4da8c6500fe05a40b080a5007a03ea224cc61129227c42248c4c98d305bc0b280fa97b305cc32b8a2088930e7c58b8be7105a1894315839f138e30f44fd82f11222241447c8b9b07360c240e9887510f2024c44288ab0b6a16e42ec845508f626d43978c77014a31a401e84c308922f6263bc07f01020e3440782ad18dd31d6319886911ad309e3158c2698e70b944034c718346045a637c75304cd31b623d86e098d711ec2d84c6997360e6c633c1d314593196178839b061221a403f8895024531866268c6113e1318e2a185be98c3189c58b4c5f8e6e2a8262ec1cb04dd2ff61c98bfc98b716344eb4c5993420f444bb4c5798aa088c2eb866d188d2b7e3038ade98ab088c2588c46888b11144074a338b2228ca629c4610da522a609188a904cd314623085a8989f064420340a185e20e740508308989b2794625c815141d31260bd8436988f00440068036988b00f411d4c438f0e1b92620c03d098d30fe39886de987b07745cd4c3b902627aa61cc4a90e6e30de3da86fa986b0d641cdc2f10735167e404859f0da130ce2c7859110c12c4e2b585f70d0917b62f68b12986310fc24e4c2f84c60712616c72f135530ae3008c2981c21742613c5650d09309637186dd053a07ea611cb0505d93086070833887370e6c0ec8306842308f411d81b90421227e168889e983f11d42294c1d8a920bb260dc6b5101d243e4878011001a003c0194c1980de21a444c4c1788c6168a60ac81113c5304e35989dc926b24d41af8355125d24d649a8359129d24c6498834d06b2252a498c92f068a24c2608c54b0aaa13ba2b4c3d1073210122b1c5690ac621fa607c4d909be2002606c0b9077a0c62605cc0b12620d8c48c4c0b869e0d3448a4c09927a17d449b4c0786c600f411e4c0582f606ca601c79900aa11f43724c01857e0b0c0e64bb384421c125d7c7370df52e9e2aa855108a52e7601c80350ba52e360c280f095f32be45c5ca090ed227ea593ca09141a280c57dc7a30ea92be65048ab513f52bde4fe87690d992ad635a86cc920f241c502876913ed293e2b5803d098929164fd8949140625dc3598b268cf3019433e46758cf2019c33a4a43830a03b203ac0750bea17ec4924075935217e448e402380ea008a483c7670ee227d2480c923019a25ba471c8e31396179c49248e791ce2602479c5b702b216c2474c0e70671239e416839f12ad238e2f185f91241236e05b811a91a325642f18954917700e401b8704914b203c37685bd8b7a0ca2451c31b06320a6c013489f83320d74205434785ee0f441a38a3480d7076c52940478bba2d4a00cc8fb003100ce479889e8047008c01940458046011201fc023008d006e036801a805701b401f401b8056006a01fc02b007d0046008806a801f003c035400d801a01aa00cc9070031227e480801880c3018400c405f80be006201cc039003100de01b801880c7018c00c4035806a0062026c8bb0099017646d805c9137236c44d487791c621da434c8e310d100164738004911f239c44f488b91ce223a442c8e71115165e4748596910723a4452487b91d2228a2cbc8d10b2d0176442805c90ef220c02e404d90f6013243ac875009921a643b804c800b21a4002432b869e0caa014c029149d19362f2864c9453004457c47138e262e2a2c5c011171915b63598bb287fb1e8c51442d78e660ff216ac36f175d034e01c8a44805b00b406942d380e20b5a0cdc07105a901be037819a833f01bc0cf419d80de0672052c01d0149083e03882d283cb007c0f241e1803e07820f3c01f03cd078e00f81e281ab00b406a402f805e083a108c02f042112660188498893b00c424e449b8062126a233c02108cd11960108464808301cc2b6401b8036010201fc01b007d15c603985708adf01cc2b740a3803a028a03dc07b174d162601c8ab48b0f00a457d44b780522bda25ac039096d12ce01c84b2890700e425a40498052120a019c0330091161603d858a85db01ec2c242eb80f6162205dc07b0b0d009601280ba817b009405e40bf804a02fa03cc07905d50ba603c82e8836301e4176407780ee06c2022c0330089011e0198046836701dc0d944878072290a075c03501d503b601a80ec81e300d407840ef806a03ba115c0370455089e01b822681e700d4079447f805211fa060c025018106d603b81b4845b00dc1164229806e08a2242c02909091206014848083fb00a42434027804e07f20fdc02703f52c862918b9c8e072eb45d543c980520f22195c5e7019a0cac19381ff101a2c843814bff8bce2d325fec19906a6101a5fdc043023d2fe62b984e897ef1ab435381af0c292fd62ac854b10092fce3ff854d100d2fc602184ee97df090c2754bed808604825f5c46f08a52fa63bf878100a921f643e805c978b124c5e24469898a131c21f846897cf18b41d6882e97cb0acc15883248137) (ReplayFast.packedGroup 6 0x2dc5f6419b880e102c154819a9be3004c0e38bb09bdf005c24242ef85de0ca25a3c71d168d2b863de8ae099d70e846754ded86ea361a6f5c6b30d9937a607380909bcf1acc3754de58ed21ad459486cf0722073c18b4de3838e009a6f0c85d1005377e228848294771d8c51d4ddd8282101a6edc60b16d5325e64b83089bb3004c09a4dd78ec62f2a43fc16f10fd37561d48dd38c6220ba6e8c3a7105a0a142054dcf8c5e11742d14cab874e32aa6e6c09f061d372e1b68bbe98c715146314dc99036243a6e3c1f1063937161cc882c9b8714e42a287de943b1cd450e4dc18636022c5d84ab786b62c3c04f8ab69b7f0a14202424d867e093419c418d831a101a6dec885014536ee3b486ce9b73189c5864db78caa2c526a6c5df1a992b2622a8ac9105536d6090811f011603ca6d9c763100136c61b1803d01f136be05b85b499fb13bc67e84f09b5b0d9c18c4dab85ce1ffa2dec80d0b7936a619d8d470671369e00a80bc9b470c6c18b81571b450ede1db83b900a9369618d83170dbe1b8c0ab852f1b470a7c02a4da1905620bc3b983a310e1367e162840100ce1f5a6cec53102b601526cdc623104605d40a481349b331efc331855a9b2f0bf44074d958b0618243534d938e72364610d86fc88bf1ddc22f4d8f89461c026c6c18501d5362e42982e7100d362631a8d069a6f17bc69b4d87816e0c626c2c58310ae1ac26c1c021003e1b4a6c0c6fd0df6128c11180389aff013446e877a99231b2467b4c81832e18a434349cf939e32044bf4a4d89be161a21fc43f1921001e0038a4c8787001c1e14cc5800e331266dc00719b52a0e0038a828f0f001c3c34cef800e33ba545c007151531560038c54988f001c6234c57800e315a601c00718050186003806080bf001c02f4035800e00d2031c00700c500de0038036973b001c5ce4039800e00e245dc0071175192600386488f33001c3cc4647800e191a5f4c00717d12ec60038bb095ff001c57f4a99800e2a62524c0071491015600380549afb203c4158be7088618ac3138bd698ef0d8463b4d7b829a04d26bcc277054135de3b88a52851f0a3c1374a2d877e105c5164d7582a210da6b9c811102e10025c8c155036528b60a8831889ef0dcc5c8444b94c6125427b844a8a83170c2a085c080d7294c0358a2c9ae3032c2e0816701ed35be0c586ac9adb076c516c1d5145935ae1b683df177d35a61b6833c9acf00f46208d3d098535963bc83a71059358e39c8aa29aab00f46aa4d6181d20cfa6afc1a708711fe621a84310ff221626aec3830e0529a60618a689ab715ec3fe4d59833203da6abc86d0055355624684c29aa7189c5a44d518722353e313882e9a9b16342e14bc987222f226a5c6bd0d7e00126a4c0e10c0a2a6a6a3c2c1045135161b781af0861350e0d386a8855f0da418d42a7855e0a9c2024d418e621b8a69fc2fb0b22203a69ec5370ae134ee34585390add34e65e5831c9a6f118443188090b4d34d624185d49a6718042db4d31911e078a633c627170107660ec8c6698a30e9458745f18be23142697c625105d34b61d58caa9a5703241934d2990a62b6a693c815006523ee317882a800f001c47d440d8636103418e4d25888213d245bc0d10b810ebe17b8328801721a445b83ae80130efc18e400780160024003881b0065348e15c80789a43145428b8b489a3f051c0a18b429a3b181c2e84d1b873e20b268cc21907ce0cf268bc82b101e1b1c2d14d158e4a07743674d1385ce0972688c6fb1a1f1c043e082269a1b1adc35c8860836b048408e81770369342e231845b1459342614e83169a0f17f42da47878f0e1e1402a4d0584121af419480cf0009340e028804f0f3934062498cff8e361bb21e2c495092e288a1e1c3c3078a015267ec44d096933ee0fb86de99f30b4439587e2996f20b441583a9074e145c65b4cf790160c1a67ac17b00ed33ce1b588e299e3144c2324cef83ee1e1c3c283170636055c02a4ced875633ae3bc882c99d31ae4179880e99cf0dd455f4ce582fa03aa671c327055e0ca2670c09505ea0c22545c5b50b6e056c5454a4d981a2932517c6bb145d337e36b86d90a65337623b8c9499b7003c008803499b31ed437e4c3d86b230f2572c57b15c9242623e8b7280db01cc03684c71211335e2c086b099ab06bc1b7812099a70b9421b4cd181160092667c5fb18813336172880284fb06ec13e826699971c7449f4cc9837e078a663c7710fbd323e2ef8c8e998b199c3318c469987115404985a69983024c30585b495071e4c5414cbf88c223aa65ec163033d32ee0d7860516ad32e632185b4803721b400d4a6f8c1229ba65bc041009a233a65ac605185132ce1648430944b180c5124c318dd220242df45f78bee30c2658ccad184e21c431587731055309e3168b13874620ba0c7c56b0bee2c4c61386890c5a063a657c64b184e21c2656c3a119571dd44164ca985560ac411d4ca7851220b2652c3a1105910261ae81990811328e3038c2899431afc10186ea993f1b044074c9d8b3a21d464dc80f0d820012245c48b1921326623d8c94992f024c2dc4c958bfe16c2649c2a9047531be40a89e48387070c6374c918b2616fa2b1c0730ac5323e2c685be831f063c43f4c8d8a9e1432645c77d0db93226441826694e71cc45394c8783020242642c21f066d))) (q (q (ReplayFast.packedGroup 6 0x10ec53d82df05ca3c7c35586af15da1604011805502b2048278fc6670cc63b52769c3750c0a06bc42b8e970776160466b86af1226199c3318ed505be10e476988029dab003c76a4cd790ae335a78ec7710d9d3c6e1f384389e330b9c39c825a9e2f11ac2758f158a42114a789c0551d2e3a62714c1eb1c513c462968e9695db160c5764f0f8e7e39aa786c6091df53c2e37d87050e6a089a784c6011b5d3c1e0f9831e9e0b211c408885e9a6702dc6994f038e6a1bf2780c2c1044d3bfe1e484ea9dfb03641c04efb8e66393a527c9471256282c52789ee9c9b089419f8e4d0b9a2eca77cc3350e093bde1cf8bde9deb0fd41fb80109ddb0dc47764ef39dd239341fa88431d7e1c12778c2db04a539e63e68e789ddf08745304eed87ee037419e4ee3895e00e2726cee9067e39347518ee300693bae2f985ef12393ba61fb8d609daf06644f84ed39da63b5a773c7350e013b96070892c9d9b12c41f483e71d993b8e25787049dc30db45684edf843a0db439c8e151b953b7615b88029db7192441c4ed98bf6024c6d84ed7830e15641628ed5801a004400c474d84462cec38285591da62ef40c28cdb1d9630040f8874c9da715640c382c5001d3b4617082729d9f0fa454e836707ce336c19d4ecd801e3afa765c7bf0f82336a764c8050ffa0a641744ec78aba2012762c88f10e93b0e3de884d108d3b061b48bbe9d7f12bc258800d00713af62eb84b11c213aee3b387e081ab089462a85d680fb01f406a45638f8635b21cbc3970ac53ae61de81b29a7b130c69e84c69c3b0da470e4eb59d6a056472880bc9d6b3ad405e8eb780aa11f42d84eb580a2054405d86a89d672ec405e804f004d2e1e1b18b869d631bf41128ae89d5f0a5403c4ead8a9212ca755c6170b693aa63058e510b693a9e0f8831a9d4b18945434ea38f9a1f3c66d4da383f2368c37246a58046047408b86a50c213a86501894912c62de44fd4e9f85ba200274ec379035e046a74dc2b500f12a961b78aa49d3302cc18c4acf8c1e380c0708c2105aa2b3c54e4e97877a0eec02a40b5816a015274ac3691b4533d63588cf50d4d3a4e14882729d230fd4747c225066d07b60f686e29d1b0b442044e8b83d60c5a744c3870ead39961e88e649d0f0e645ef4e8584da003a741c06918021c1437e873309651fde11182150e950ed63fb86aa87670ed41d980549d031ccc5744dbf851636fa73fc341063624c26cecd9d127e1c644f94d9d8e161c944a04913922636726d1c9131b4536964898da4800f244c00343c392260f0a662c91319892a0e4898a828f0f244c3c34cef922633ba545c913151531564898c5498af244c62b4c039226300a007c913001d0036489800c8023244c0084649922619223ccc9130f31191e489864697d3244c5f44a29922628a257fc91315fd2a664898a988053244c01440d39226034a524c913149101164898044807f244c01f44879226121a02ac91300a939f638581df14a60a2c1834e7b8e6e1efc73cc4a70dfd39de359870b0d9939d6489863f0c7601525bac5e516e9398e1b580b71cc539ce4088c6e9b771ad46dd4e71853a0c72737c5550ab22cf2736c9130c921e6a735c91303ee33ec371852f1b4539a667f880b0651399e4b8820913d139961a58c88876f244c1db4e639226361c18d80070536056c1e54e61853e0a7418f4e5f86ea0c6272ec627172d396e2e785d70c0e03aa70ac91306761c0470a86fc9cb3174472bc08b01d53956248855f0989394e16182269ca3244c320864500a917862f08b149c9f244c23d8c6b0dba1b8c4798531053a015267fc20919fd142e2a784510a15298639d8a609c9b039c19f4e4b802a03b25bec17d16f93666258857b1b3139260a880769c8f1cc437e4b8f8bde1c8c5c74e458e661bf2721c4a50b9d35de3a18d769c830d3c4a54e3f90ae36aa71ec2090416078271dc1af0d5d32261cc82f7150e37146568a9507160e2428f813d0ece21c415381c1191138e63a188069c6f0b9421d4e3581ca017a719c0d700bd38c60d386aa9c5f0a341744e2d92261a540d68be9100538ae10c8b009c53085c12c4aa9844a1bf2386c4930e1a2aa2713c94d05ee252a5bec08f02691c7e1a483d118f117a638f84610bd22df266dc913001a336a712cc6113b1388e29486529c43151c29082ea9c3f037c2e84e1d84320cda70dc3ef07e6267c1c9898c9c3312d470bc4ed09de149c2424e158306121a6c9c04304b935de021825a9adb0b0c5cc4c4781d217425ccc913188d2c3e630882a95ef0d6c58747d38e9e2bda1a1c34317311c263848d768fa31f4403487d2956f17cc55b4c51803e35b21e2c71916b100c601883c486a70d4c62849098f16242263ec5e118f9301e3978c0698f71c3c63d4d198f82364a5a1c5df168533c61b68d18997317f465c4441888233c20e1c27f0385317615d8c5c9bbf153c6ef428f83920a3a672c08f19c9384e276854909e12ba65748e1192260034008800f11752a764898a9c988f003c6234e0f88aa1b82706c47b0b71382e1b383eb066d176e31385da9987330c3724e09802607c45d84e07812616a2702c73f19f5380e070836b0675009600980249c032ec46e080131b5137fe05b8377063537f60fb8dfb86e60c5a6fcc461039e16a4049831e9bef085419b4df587a22ce26f9c3770c1a) (ReplayFast.packedGroup 6 0x3bdc4b1469192da273c49c45c99d2e0c720a6c815029a319c40d83ff00d202d415b82bd05820b141fd83cb0db21a4423a847b08fa01846f085b51ef2187c04883310b920364382867d007e1a3c129874a9bc302c405783c70542015267ac9b50bba275a5a9c9b513ae2d4c501469198ce206c1ff82c1058a01a467a86911f261c147c2469199ea206c0a680b518ce0ffc1fd83cb1bc2137c266846f0d22174a6f0c65d18ce0ffc03482b705820fec36c8de11f42038419d4fa1807e094c7ce4de18cba0fec1988de106e23e726f0c3810c321cd42c485d299eb206c0a68655016a319c1ff82b705820b1403483fb07961b646f08cf506d60cec06189c7169e275a67acc6707fe0b1416080691f261c1433e83fb0c3e1b6422a87071b120cc41b48f9f09be136c39e846f10b6018467a80ad01213e7e4e389b5129224b44eb8a031e5e3d5e2498b829bc30fec1e7865d1c063e3c42e88031b120da45278f569b13370419d4a4f938e263c4d089f10732353a0a6cc6710360ffc0348b21016a0adc15e82c1058a0fec1e586d9079e11543838623102a3dcc0a685b50b3211d423d847d0bb20184047812f067601541a0827905420e441e38a7706d6293c30b867f141e0e444168b1900da147c5408c750282101c4d04a4f8bb21c1c6c485d71bc2122479e8a4f13653cf64168e6f94121d9c5064c6780ce2c84737414d90360fec1e580b507fe01a416282c11642188c7b9814d002a023c097833b18ce3e4c38286d908aa3e1418e836b03d201dc23f84df09b61cf435489ca98cf1b642eb84cd08fe120c0f487310e6a0c741c08d491e7a0e6c4be898d12f2319c4c1414d87fe01a459086231ee60b0416286d900c204d4226814d0e0a0c747cf8f85938e263c50489d71406258c1788f849f3f0fec2eb80e107253e761cd898e87273e744c689c5133e24ac4b082f107262bda7cec9c7131e26844b1892d05e20d4a680c2091a013e6e22a8f7a9f2f3e5c311434392ea25844ea834312553e664bb834512c53e5e7b985b49f2b0d9c45144ab8ba2173c66d80e7095600e27c9c4cd1f251a4607380608d1f1a3c34888029f2711342594de19f1e37827c8c37706313e3e26d852705d93e361e382a09f17336c3ec8f4f06753e2640d8f509f0310647c04f73811a3dca7c3c2f71f0b163452e4f83811e33947b981209f03105c3584907920e20b27bfc81b1e9907f626d852703f93df60e78a409ea31c1c22a8f4c9e830adc1628e970826149c40143cb88aa1c1c40d8f5083d3014402983ca809313342268048816b02d47a0800f057a2a740f486d903993de62e384b29e83061c0bf8f790c4507a640f80b51642206c22a8f4103d11d96483876513f13d060e787071e811d96503876514153dee4fd8a0911d628327a0c9fb1e8228227bcc81f1641246e4be8af712353dde4a4896306b225245018a3512ed3dc642b88029eb33cbc4e34ed19b8a26820f4c1e91cdf061c0bf862283d3003c54e82bd039902d64118f5910363dc426f84e1099a11ec23b881f00ce01a420083ff00d2019c00985b51ee639bc7ba81e90cda197c05a8f5a83d316d47ba85cf016a3ddc3a340b5802608541b6833b1da207a405a80ec9eef1d0c7ad88571b293dd67b480b903de0152737cb3d1cde154c3114f73829604d27b8c067104601a440d840107fe3d647aa86d908fa3da47b78f730cbe207c7b8873f1eb53dce40f806700d210047b783ff00263dcc7b8c74b0fee3dc41b6833b007e040408485b49ee701a403383ff0e7e3d6c2bd88570d5a366c20d855310053dc63a587f706da3b460e68ed104a53dbe03480670026207c11181cd1cde09cc02781350c46153c2a98b3c9667275c5018b3313693db63838f4c95770bc455d4f59904601a4033801708aa3d547ac84fb0a9e14242a3855108fe137c39e881b07fe173c40a89cb083b1a9c20e86a893a7270c2c689d29ed7282c503894712ea28047afc7a30d760f12733ce6712793d664118f5500ce01a440d840108aa3d647af866d0cbe207c40a89ca9ed33a5c7b3c367062d3d964bf858d12f93d7600b847f0fee3d727afcf5f00ce005c009881f0c461f4409a805108fe133426d855a9ec7005c0098623026a014423f8f6189be13342e74f5f8db201a400b881f0e66088c23f8f5d839a014c1394f599046206c7aa86d9002e1cf439f847f0a4e019c0098051026a014c011806907fe2054200881f0c4609cc336865f0ab207343088f4f066a3d6418b8f5b87362eb27accf330822047c7044f57941627bc4a3899f1d1a24aa7a2cf4513793d5622a87071ea7206c40f8f51902a3d327a7c419082a200a7a6caf9141d3d2650789c71e9227c2520c6d113f527f65058a07148227e24fac9fd13ea1aec4f94f4b9e96275a4e5ca0f13963d2e4f885db138d3d2631385a298cb31944f84f479416281c5a389f89e8b189c4f34f43862e0c741bb80bc9e831ad436849cb939626dc4e98db913a13cfe50589d5136628041fe8a069e7b25644b0895f12ba36e44a94f3b8c4e265a79cca0b140e23ac4fc4f378a4e11fa79ac81b141d3cce028805307993cc642b8e3a9bcf1c2c6f34f2f8bd6177c4f8865d13ad3cb61ec83db14413cae0fb8f2986e60c7a793c7a30d761c443744f25840e3c8e3d786ea9e43207c4f24ed390ae06bc30283751da6)) (q (ReplayFast.packedGroup 6 0x25f44e1896b132238446444d7582ae35d248dc91b1299078676281e09c233e1c4b54bb38b4e05142d148bb9c222ecc45d4f8b811600d27c3c3d1132127a631389e89eef0dcc18d4919868a0d6c48c4f65842607327a7c7711ced257e4c58b1712bd3bf6099805e8ea31d943a84e7f83e60c5a731c24d06d20cdc1228215006e022c15747518ea227f43668f449c4f154c5904d7983de0734148831c98ef2cf445d442186360c740f4842308421ac2526c66114992ff60d38d8497630e7c1c64ba1867e0cdc77e803496ab3dcc18e4b499742389a10fc339066e00d410f8cda9243336c19c491d9242179448e4a4d89be136c35349cf8bfa2a6a4e5c2df100526664cc882f172e266a4cfc98d13de267c4b08bfd1255001e4118006857b0af415b82a092d325a42fa89708d33271c4eb8f811691194e5048a0d161a283a003c81f000d186e63389d68b5716ac52645dd962e283a1e3c34d146902d631c8054800f001c30d80b48663197405f8652800f3d5405a8007002a11342378475078e205440d86d90a5a115419883ff903620544b643318c4a02fc329833107fe0fea198c40d18ee35242eb83311761103618e831706d602f21e3c007016a005440a881b1eaa11d4237844d0db214b41e784550e7e1cc42708639078e0fec4e783ff881a3a5c05e8375062d0f1e270863900aa005c6a380150c4a272c2ee869d0d321a6c1e38edd1a92175c0c1833107fe0b9421d839115ef20bc4c689c512c224ac1788af68bbb005c2e783c7878e2d544178391129e0b941f38d78878f25f44bd83c70bba25fa4e5c9cb1a92175c1988d889397272c05e836b062e31de58c8b55938a26cc4ea85dd1691272e18e861d9632283a270c6531f3a02fe0ac8e7e800f3d5405a80bf10361384003441980ce3d3a003c63d0b5e1b6400383fb081a25b2003c63d0b5e1b64296896d000e1062270c81b016a02fc2d78f550c6a1b6439f8f9d09c210341fd44e18c6a3e7429680070c6a16bc2968f5b083318f431a8625079e398c18e839118ed104e74b8f2a817f3d5436c80b50b0e293427084cd09b61ccc3a0873d1036205405f43c792fa3d942d140bf8a5a0f3c05f83fb078e05643298413139e105e74b83168827105c20c86ae878f3dac31283cf08aa173c20940bf8a5a18740ac865300aa0f1c7b480bf0182022c0d78b54878f216c35781791c920ffc16082bd056e0a841e380a9039a018230ec5cf0fa214b422a89cb0c7201547bb83e707d218727c0c5f30bbe248230ec61d0ab63b527bbc85b0d5e05e403b83ff1ef20af415b8f8c9cff056c18e4e3b909e38ea209ce7f105e0e4418e8f770d22177c2094f7986d60c6a7bbc9310d222d24209c413073e25f24a7c39f0732253a4ccc985150e26627abce9706313ce63b2882b1e713b761628edc9e9f01a42004f4193de178c4ea47518eca1d4263bc82f13de267c63b892a937b2d244de4d01938a2754633c58d0bbe168a5b0c76510551d4641589fc816b207c05a414d876e0c7205ac823016904267a58a0e816b20541e586d9029a042423e80b508ea206c633875116c21004030895312d92e7650489b5141a280c1fe89d696c31b6423e895d800e25b23a8c3cb021211f423a881b029a319c36c80b5079e1cfc3988751080201844e789539d2e2d823a8c81b07961cfc084847d029a319c36c83e70ea2001c4c78ed50cbe0e6a003c367000e0c5a3a8c81b07961cc4084847b029a319c36c83cf0e0e3e4c77b8750929726d44a48a0313ae3d5c4964751931e282450789b512c6280c4eb82f1073e20b435d84930dd21d441c445899412283c4da8a0d14062ed44f84413929a252c4ae89531f0e256a084c81b08260f2c1e781090b1225b2544c65d1f39162639f8731139d042605a83cb029a206c209810918ce100403482c1058a1b642c48a891a02137c26d8479173a3a5c33e8f81062d340615b82c10db21d2c1b984f7062e00fc74b847300c202a42064b9d8db2137c266846f173a174c045840c9513206c6338413080201a4162814d07961b6422a87070e7a1cfc7a0831706ea3d3c7c7865d1f3d24e635d8d008b131cc43998705089a3de425985cd153610765078a09138e2834085cdb913e10426633840100d22c8415b82c10db20f3c3118f73081a3e94544841d0db224e43a085890bae173c672810b0212094a49cc74b099a24e2544c73f139f263c4bb82f71eed24e62eb85cf19ca18147ad4413829a206c63383cb0db2115449c89cf08262a244b64f3f8fae3842544c45507961b640a6881b127202d463389cf08260f9c39e873f0e6208a463383e71eb6197c0088f371f15104e7678367062e197c2ac854b06360e4420784131422024c4018f3d138a2a244ea49cf87ce19b476a4939829a0f9c40d8c6707961b6477b89cf1f4a3e9c20ec41d0e8224e479f441d88aa1d2c4e584df09b610727d3c73d0e7e3d6c42b8bf70a4e15ec008847e9f4b1cc44b64fa38bca177c4d14cf599ea271a4e7c3cb0db2319c0a680b51dee0f9c40d89cf1f2625b27d0c523089e11fa7c9c3cb0db2319c0a680b51dee0f9c40d873d0e7e3e4c7ad857b10ae1ab420d81ad082e3dc46d4855316fa188a7c9ccdb0b12175a77bcf6906ce148c18d8f730c45273e63386d90e623afc2eb8335066203846c4896d941e24e64c78a09141a) (ReplayFast.packedGroup 6 0x280c4a489b513e2268478486bb0bea0e641af892d105a066401e876d0ede309c72a8f2501f621fc63c41b188fe06c432e866d09063e74028827306d60d9c30c81e90ba6039c206427398423802118ca0f138e27c479786270b52188441741b188fe01447d08f630c462df42eb833f090601a411440c190363d5405587310e7e1cf440f86d908aa1c1c060847d04e606c450b898f141e280c4a489b513ae27c435289a109260e641af882f0982130c3418231081509ce38384550e7a1cc439f86d908fa09cc4c78a0f129226d44eb8963073e0bc41ac85e5061233044a542738cfe16647b482728b5b24742fd85e7134910863058dae84e7244447c898f1412283c5018949136a275c4d085e509260e641af86a5105a1db43b7882f098631d411881158282102a060c81b1eaa02ac39e8455022a030209aca0713a227ac6a989c0822b3d54055873d08fe149c40d8731103e1b6422a8f85022a024c4e38cf509be169a08acf790c2a1082055c06d103e206c7aa8007015616b408a813512da187c23e86d911761bcc22a8707141a25244da89f11e1217d42b582728de719742fe8f971642153c2e74135822a16b436c8fa109b604d420e865d0c463dcc7bb896c826b04d420e45899f42188c7b98b7d0ba20c6c1ba8618826b1d2c23f805300a23e8432e86231ee62df409a85d700261bdc3798ebf04ea0b1c4b6831b083e0c7208ac5ad0e9a04542c448bb9d2e37ea2c4c4db0b5a1c1c45d847d08aa162245dc5ad09b61c1c33f847d08aa166448888f9131e283c4a489b513ae39bc4b685e5105a3a5c32983a1074637b463a892d0ff3145c620474d8b5a1b6422a8a0f138e33d473784df12da20b42d386218722024c18e461f9222350a2d6c7330e8216165068a09140625247af8976815701b440f881b1eaa001c05585850b5a1d2c731896c8b5b1b6400385ad01ce00d47b78b211e7e300445d85cd0b963e5c7b145ad949a315c19f45858db21d0423c8f610cba136c0d8cf691f3902ae40d881f1eaa1fe405581158e6a2e72055c7f9103601b440f8f550db2001c08a847d12ba3d5400386d91036207c03687f9022a11f43a580ab0b0a06c42d68f6f00c63e2c06c8eaa8b5b2c8433e8f3f0c460894741808f006906c65de8a4d03623cfc13b8063067e378437b86f50122188430f855a8157206c7aa80070db2207c03687f9022a11f43a58afd0156197c7b780631f16023c3118e270a9e1c14199831b12d902ae42d81150e963cfc05d8225015616b430580ed00261d345d04afd9eaa001c36c881b103e01b43fc811508fa1d2c5de8a4d03623cfc13b8063067237842da860b07021d3618e8391085b3cf450741158e96136c08a896d06ce29fc77b831b0cfa15543a68f8a822b11fc29380511f421d2c08a8b7d0c46197c79f8225066e0d9c4b6411580a6293408a8a7f1e7e01e4799865f1a8a0ce430a842d0d5104565268f3f0cbe1a9c3568339022a1852526c225067d1fe640d881f1eaa1b6423c84db1ed225b2036c81f10363d54383806716420424036873d0e621cfc2418a7d0ff2273e501894912ee0824352498798b2263a3fcc73100ce2c840848007067e07fc39e87070d4b282450186bb1665030650b80c0845726344c1862712f9030626f8f4880db207c0338b210212206c7aa8007018211ec0368735090604ce53e8b9c82130614115406d903e019c59080071eaa206c060847b08fa1b643a5806d021219bc3118afd026605f402a805f0bae273c37b8859149a0a440e6410988f611f436c84550e0e04242c4ca17131e28344f88949136a0e6c2b58e971bda09ce620892c8213019c23d847d0176261c014896c80db3d54003881b103e030423d874b00ce2c8423e80bb00ca1f5c36c84550e0e216c0d8810904e601b4337862315fa04cc0be805500be175c2e886f70b5a35e47ad44db931e283c4d08e6f1b8909ce033827309661bdc6b0427380ca2cf463b82770266038c6f080908183019c59080c10e6a1d042c4806709061984311817d0bae2e72115c17d0c4503060338b2100ca1b6422a80c108fe014c2938273045610743a58661130e042431185d9026605f402f81cd0dee175c30a84db09bf316c4e344db938e25b42d3837501261a92115c85b083a042633087f90c45030606080671642019436c845509be136c399847904563dac084898710b22dfc526866f1e9529363118afd026605d402a805f086e0a340e640c180ca1b6406087411eba017c071824c8183019436c8a4d1f0e11fc7ae805100be0b5409980e3012229fc0604f878db2137c26d8479130e3da44e38a0f073626244c18db9131529360338b2100ca1b640848f5d00be04cc31186610839042642d845509be133452681090cde173a724c695086d1fe60ba86ac84a31fe4128843680db285c0364d69806a00dc6b447f792c60d544d040ab8b6a1ac4724810f015603fc19e87f7006d3e061b4831680db01b46a1ca0f11f2263c50689a11cca25da5bfc39108f61d0423c8e97138e0e6c5078d4f1305261e3308d4292f70e244adc16b024525664bd898316fe261a4a8c95112b22dfc4ad4a0b9f0226dc2f3891e84cf0e341c582ad04cd26ce50589ef140227545bf89b29c230e944bc4c898f6e211a124c249086104d609a8051029211fc485c4df09b61aa2476c90b11da)))) (q (q (ReplayFast.packedGroup 6 0xd8c01e8da90316030c07d4019929225444b18a030d760e64543882d0c4a1d8c3b786e5039e07e40f885a1138e216c2d889790b72015400c8313016e13fc6d48c1f0b960d1a2d0c399129220b4543851f1406241447c89110bde3754313804d10ea233c2d080c31b520dac496803d170e34f410184570b362cac00245a193e217bc34d89d71a9224b401e8db10b4234f24a8c35912a126ce061833a93530d9c3018acf0cba2a6c2e78e0901ce268e2508038933b3bac48f85fb13451fee42b83670b021fec2bd8e971d9e10ca4cdcecf0671264e0298da292ff160402a41e99d2a07a47c04979816216e24b4c6310c5e21c24afc1f719de1b924aec0d900692566059831e92ab1af437449519a3628ec52b43238bca124c1918bc4929f3cc4496485b8172216a02ec86b119e01724a6c39f05e20e222b8c6bf1a09130e1038c9284e717941b1803d019617140b380fa80bb130c26285150ae100b65018a090d7626d44a4890511f2244413989770b760bdc1a68209146a0f6c1ec83d114ba2a3467f83290f5a12340428f2d00ba220443288b11116098c0e281d1005a0b4c622494b8c6a108249cc51100a9247636a8006921720b450748bb8f8a0b7c16348ad8f86200a43fc7c3108d216e73a85b88ff31284229474d8d5a138c35546a586ea3c4a34dc58d16e902d631b80b48ca71814798461b8c6a16c22c5c5b10b7202dc30b458990fa22b416944e18a361fe223fc87f0bd61a92227c1af076909de6df882c82671ddc415406d8b9e18142c54007902a1c1c22a88bb102a04cc40d881f000e01b2118c2d5124101b63128652800f206c40f844f104601b436c82310266001c39f84550c4a11fc2c480170a5a138431c805504ee0e4430d427785ca215c21b82a10d3e09dc15f8ccc88ff14b400a844d0b9e11fc31284e10c0a1a6c1c88e9715ed138629684e08d3718e434e869b19a6015223fca0f0c4a11fc58c80bf063a177405e461b905e34022c4cd010c362a1c2c4444f9036113a31ec6bb0dd9187e01c80350ba9113e099863d08aa1c1c22785ab903e3d32227c4750c3d107674b843687ff30241a68968879715643eb439392e2189c4b542498b5627aa099c61f000e08c43a6881b102a207c22a8f6d0266206c40a881f08ea1072099c015089e366c485881f0796113c40a881b002e207c4118623002a366c22686d908ea11cc099824900ce019408480bb0fae29f435686a91e16216c16a861484931b6448e83fe8267205440d86231b360924084813284931d2c6bd891d173a175c2e7860501d60e4c1b6824916011d3630f8231102a206c40f800708aa1c1c3a689390e7a3d3249cc8151036207c22a87071e9a113c40d8017103e208c311844d002a1b64398873f1f3a24740328109045229f449c491d9af62d523a6c74d1ea90ed61da86a88e9b187c2278231102a206c4118623002a366c22680070db211d448e80070c3e005400b844f0462207c41186d908de11d4398873f1036188c3a68065021208a449cc33f04e51d366bd8f730e9924762eb85cf021218146bd8f73063a0e4c42b84370ff61ab2118c8151046187c40d881f04623d4440f881b08ea1074239847508de1b6440f881b08aa197426d89c709be33d44b685a70126172245dc81f1efd21fe4d185f51375094628f882c8463187c40d88230462207c7c4423188aa1b6423784750e621cfc12882311f39094632a865d04a11d464bb8b4d12591d3618e8f848d4b17bc4d446838a961564401425199ea094233cc7c5109a272a2b2c5550ab21c1209ac1350ac9188642b8bf68c3f208c036461d876237b22eec31d02260c5a2d5c627138104d650887510d6a04d22b2ca1113f227347a289bc868f0424076433180d219e2128cb53138d08ee4c78a03129226841a38976815727a4500406d902a206c7aa823b00da1ccc2c386350b5e1cd429686d906621cc43128a0f103e02aa11dc81b00da14b47aa86d904761cf439f85870b5e189431a8251066317247ce42518aca283a11dc81b00da16ac29686251eaa1b6400384550e0e0cc42c3874b0c7e16bc73a863510b208ec2ee82e10c3a09442198379036630140338af11a69177631082af0c3d08ee50b8683082626cc417895f047625fc2ee89548d07285c4d9856596320c7423f43318b5614b431286d908aa133423d87410aca0cc454485ce8c4311fc507433186623d8230dc97d18ce25fa2c4c99118ce264a2b2c61b138d11fe417894f129a2e044bc423b92a20e7c4ac41b1929e38444a640c181ba336a055c82f1056266c3b3898b150e2672036c81510363d54383881f00da02ac39e87310e7e03040d8845504e61bcc48888f9120a263c5078a03129226d44bb89f107363c241a685f504120bdc4968a35007a2e1c1ed83d91caa08ec2638a21184e0a042b2887284e728245018949136a25dc49c89d6836303047aa80ab0e7e1cc439e806d103e206c36c81b108aa3e8423f805104e6263c501894912ee3e74118834d05ee16244c38a3484e719743118b7d0bae12245048a03129226d44bb86bb19fd06c67aa80ab0e7a030440d87310e7e207c38389ce8183206c7aa80ab0e621cfc39e806d103e1b6400380c103621bcc7ce87071036207c7aa80ab0e7a1cc439f80c1000e1b6403681b10de611f47b4891111f224144c78a09141e) (q (ReplayFast.packedGroup 6 0x1acc1b983070b1634cc2dc866d0cde00fc05c8c05103e2e2c367882d039e0e441298a9d110d09964fd8a030d66283c4da89f10bea195448288f91222113c4b1826513ae2ccc2f0864d091616540ff80c319da32bc430820b12ee0db41ef833c84cb0e0c4da89fb141e1acc4f885f508be195447c89110cda19bc76a82a310422e2c5048f4d19da1b3c22c8caf03ae220c4628264870f17d43138461168a20bc2d481cf0722024c1828f2912c5011e0358743136a283c0168655003227ec501865d13ae011c4e38823131e2bf431a865f0cc23b5416e8743136a280c32e89d70926179432a86b30e0e30c42798b150b8a1e8440680c3070e33c44b18f99073e1a64184892d0126182c74e438793ae10842d8892d007e1a3c066876312ee0da42d5406b941e00b400c89fb14061acc3838749129212e4411898f0ade01ac2258599070d112e4f8898f138e189c365882e80d727ec50186b30e0e197432f86610b063b54344806b09e61612035c9d71406241447c8911138e3d6426f86b3101e31ec2318e7705fe112c22d8831074601aa2b7c823131e283c00c874909722524016865513f6280c35988f912221f6c38389a1073230f4417882d12c61de427987d313e21d342b78ae312591f4e32e858513ae263c501890511f224444e38f5909be112a344c2df0ec62e2c3dd8f708adf17e45a881990c5618b42b786888e9b195435988f91222271c7ac84630c4e3204342856f90e6232c2b7853b137900b640a802c8d3b214c41c843b03522a62016c019141e208c4c7802d12c62bdc68d402d803227ec383802d141e2c94227c3731bca2c02183c3731cea0eec73f402d805a0c1c2cc8823131e283c00c89fb14061acc3838749129212e41c3cc7b103e27c45078c2711f224445c58a091e9a20b4415862b10ea22fc22084650eb2110c1c3880e876b18346d7402d860e208c4c78a0f164a00644fd88570c6a00b43a489b5076a258c34c844f12591a66178839f0c6a280c359890511f22444383835b101e13cc22f8e7d19c22c7c52b830910e2075c04988610b66164c2fe89d6876b0b9c42b802d141e27ec383894b06e600fc40f8b8b076a16ae50186b30d9e2f3c59943079046263c5078b25003227ec50186b3138e0c1c4f885eb0c4e2c5c4178a4112c50c1e00c8b25141e208c4c783070d32271c2d589fa8d33215c4e389fb14061acc48288f912221c1c3a489490e9a160c0d786a7129e24b430189d709be203c2318c7b05fa112c34c8b4308b60274598887088971acc40782fd05fe118c3188871118a2c4c43087d308950c1e4e38823131e283c00c89fb0d3a258c1cf82f1060e25242d5c743136a118438385aa8d3b18944e38823131e283c592801913f6280c359869d13e217ac4178a4187221b2c3a18373164d1b2e4f889c70e0e309c4fd8a030d66118c47c8911074221c4461882b0bd624143a4894909721b2c520845b1662080c17e8ca1154e345c2a1858d09312cc66198b2b10c11a764e3801913f61c1c34e8743136a11847a9469d964a02d417286371d2e215c31289c71046263c00c89fb14061acc38387490b062cc40d781a70d3a011427984e9091229143748367043e1e844eb8f711686024c7304b318d5e2cc4301897709be287a5a5c489154d2c9e4da8df91689253e2ec85f3129d2c9640a8afc9627116c2cd880f05fe0bf44304b01903e282257eca0f13420064411898f1b8a2bde40f8b8a95db000417e81bb07120e341ea812284cb09943ab87590f5a13d23c8c18718911bce16f87bb1c59113e305844e876b18d42fe85d1076a05dc31a85fd0de616c2183c1dd06b20c1a1e0c791078220e254dc3b307c210da544c013017929f61b981f304a523a61b68df711d235a2526c7790d9e28ee143882c9437150c29d8b8e93f318c458949cf85ce0dcc42b8e970865186e2ec861b139d27a643788cb005634f24e8c85714f5273e2ec8a1b00e927361bc81af0875272e42b81a714f5270621f8464937b14dc37449a98afe14ca365c1d50d9616a42d181431649087e1b384a509423b3c474821e92a3147c36647fb87523774417474b875a374a099c62b02651616304861a89e71c1c22a8b5b000d138e3188d1f105d118e23187770d9910b61b38336868f215c169c1af15d905260ba814900ed042e2c186030d4d00b631a8d948033207c4118815141e282400c8a0d12da00b40fb8bdf09b60e446fd402d903e28245018019141a1e8c40a882312da283c73786bb0e06247438389490b0a1d2c5a589a106ce264c0168e7518d630342718055085a0e44593831709e6337a016c7a3169626844e3802d1352042a016c7a30d76137c4078e8917bd006639e89b50e7e25243ed881f141220545078703123a1c1c016895112c600644d0836713260b4c73a885b0b6216e460185d9012602dc0f8892d1b52030c6d842d38e0e24743818815141e1cfc4a4895112c6207c39e87db005a28244da801913420d9c50186bb11f224444e38f25068e27c43138c27105620bc3b1876f0eda0e4437288790632073c0f888b1012636a41698b43180e3b944eb43478e7a26d44e385ef0e0e24743818815141e1cfc4a4895112c6207c3ed802d141200644d083671326280c3fd80b5068e275c26f85a19b6e18821a3c857138e17bc1b389491da619744968e090d5a) (ReplayFast.packedGroup 6 0xb5406c821919b6127c7884eff845a01a40328efe9e3b122478e4f1f9412276c365cb470d953c7606189d71a9a271c6f684251be53c4601a80f304b307ac10a82589dff12d400a80f29def38945b04ef183061002776ca0f0e122832775c0d703462f4a772c4a31e2d10265df821d1c290b2e16583d3081102561ad82f5012a0c2a769c7330db93aae6a2880085733acc36e806905723aac3fe4eb38dba2fcc4038eab89b2308a428c8511b293a761b98e6a9d2b137c32c89d69ce305940b183269c833c244964d1d8e6a368a4ccc9c7133227ea625c81b189533ee39a8cfa8ed71d9c3b58e4115692eee3b6876f10e92c4e6e18bbb0fbd23ee3b988fa80e701cc5ca48a98fbe22a403945e1834617824becb1312f92f063c68800889f1cc437d4387889e0e1a4c6c0df1a39262e4c58985131a08ac5b34969995a25a45e0432d85ee2f444aa8a411ce2218410683d9019e0cb2744c84d19113a0e59681c7045939fe43a8871000a39c40678ce292cb2a1c4b246cb93ea1b2a069ca1d043a39f477680d29cfb08747814dbf81ba36fa738c87d10c2033c2a04e6d85ee306a6fdc7290e5624da665cccb1bf627da665c72b1995364e6c989f70e4626c2731c0151cc539a671e83249b271c746c94e638942396a45bc2f71a2d196632c88b69cc3388477f4e4d886610e41d98e97053e054c1e646cb8d96262a720c45b0e4231446dd4db19b6226b439189f284bf0b2412f4d798e7635e26dbcdb7135a1ca44ff410f886e043c2194e2d8af22002715c21d1cf1389e39b80189c23089457042dd86e2010c16e4dfb8e4a25126fcc9131ce107b63a081ec922f246472089169bc31ccc6774bfb86f22fea525c1f10dc911062208a4b0a25377625184529ba718942c5495b92b60e326dfc36b067136de388871713610b8e17181f304b936c638587171355369605b831e9b470ddc7354da18aa62c8436e8c4f1a01364e39489aa9713068c5c44d918e461c9449b4d7d84363c0a6bdc4a309cd35e610d86fe9ad31f246c844b3896634926b0c55308a234926aaceb31145354e581800e9a9315542ac86fa9a8b0ae415a86fc997f271c5068a0913f632fc4da42bf85760afc37e4d43895a114a69ecd25153a121c37e4d358e021bec16187d69a4b1c046b686fa8aa7154c2a786fa9a3f1bf42ab87009a0b280c4da8713941a1c4c4fd425f84be0b1a5edcbdb0f31340667786dd0a4a0152677c6e3053a1b72670c09f0619315e16f83e718ad334e01c80350bad330638489fa85bb0b7465bc21904b5324e40387fd05720ba2640c0e919b50926417882d04921da47a24c7785ba096a62dc4ef09da149c1754ad381c22b4a62bc4390866054c0d94c558f162aca627c051009e1e6a624c04f03f229224aac49512a9126e2a0849a987b10ec15b84349593189c56485da983f097412c82b5045930264078b1914012fde6e28f3b10552fc6402807b80f61ffa5ecc52b05d52f3e30781a50d552f16307858317e10d46438887510c2223c04c8309061a0d440f14169912a05a2225c01f089516fe40485be978332b46d043238e2e0c8a126ce1d04992e061fa8b80977b17ec6d84bb18e5e2e1a039c073196d1a2638c86888b13360c5e0424d86ee0932038c0710b1101b6257806c974305f47c14b818f9e393238dc2091cd11bce38d8d548d2f1a5c3794b7f8d763c92567c36b159d2dd638e8f1c94fb0b8453e4b6d85e22ec25adc66519692d562988e6c96a7089462a43c190a60f02347c84d0d1d2d461f38e2a969b0d9c5754b338cca3c7a289c5131a49244e14f8912965b0de46c94b2787aa313a592c7a914411ebe3d7820d15192c8e03f8266962726dc4c8891f029625aa57ec80717e60bb257dca3d03ee097412c82db04592bde0fb8f80948316545964a3d83e2369250fc52d0db9281e0e7831e869307c4523414b85ee0d2459140bd811a052c05e4a01901a28f418c49bf8a6214a440349bd8f4628224ddc5470a4202ea4ccc461136925ce0e3803692a307e4372494f83ee0aba454c49716c905862028407054a058445449218a36254245dc1f31f0122962ab855308a6018a3eac06700ca1f5235fc093168516fe35e86bf10ca00c45ec85be90b70dcc4af47d38d762bea126c92101ba09323a6c1790306047a3a4c3731ead1b2e4e98a1f12e51a6617084308d1f1f141f688468033206c00c4689869a082417b88a484930924503464d933208ac7a282490ed237144c88e5d132d192e0d686ac8bc30de421c45ab873e30f22c2c04f10b515be1f688ba89e7036c01a4019902a0062245cf9b0b6106760b1819c889f17e42f989ba870f247c2f58924805b1d8c5b640198e0e006401689fb141a283c3a38afd070e258c3b88306889720b41818d7c870f28344fd8a0f0ee2280c35983731e3a073c56043079a361c0a132ce7f00a9084e69983b51e2237b2055c2131de101ae4ff89f3140226fc0558b66808f05440a98318805b20540168655003227ec50186b3120a23e44888707141e01ac3a189b5008e27c42fa84f315fa0e1c4e38265131e192c1838963073e0bc46768b29101e32bc44888830896275c599864d091616540b4886103822ec2225c9630cda19bc76a82a308960d047cc835b07ce3084496444b85e20e7c52b830903ae09f4040826712b62532183c2e713f6))) (q (q (ReplayFast.packedGroup 6 0x426034854b045a13a453e846b00a90126084804901ae037c06d801509a203841bc804303fa093416d82c104a629f40f58055006a11ac28087f8849b208420041fd87da336c252854c8093042400a84d101e6040c06b87410426037c06d80190e861c1c1bc804313ea1e5c20b8035049a07ac22a81fd00920f240558cdb0bb619c471d8f43072212da2edc9f50fa2156c3318f391c4a27f22a6c6710b9d105e00a84d101ae0384109810301e600643a08043002e128420b84e908d63a5c02a81f314fa0af411644d186f202cc0d48bec882f07f422985210a8e143a084c0d701be036c00a83790086042412684a109d23c5420b44b795ae27f220bc01506f2105c5f681a91e0d105e1bc80b301fe023a126c03503d602ac66d84a509d215cc20b410981ae037c07080db02060de4021810901fe06a41268cdb1e0e11ac01a81eb01550936034824d002e11ac11684b594fa0152126c03503d60c6a084c0d7042603cc3a0804908aa040c07080df01b600643a1801506f2010c5f680930166023c2358f8b036e07ac0558cdb0212271c126885913e210d42f583b10b4e262c404858f13c623fc48688f113c22cc4658424d8cc62c22084c6711cb5035e08180f3003200541bc804301ae037406c84b50212024c05980ff09a212dc2ed854d08aa09344e389d70bbe307a2edc5770afa336c1f3808e8a9b010c1bc801501e6035c06c84b5021202cc07f84d1096e030c27484891c32093671d83eb0cd20932268c3bf15f610347c581f3049e0154218846b1d9e127c5fc44b78212024c25a810301e600646f9410981ae12d408180f300321d0c3a0801501860de40218bed169a062c0d78108896b005425a40d7802a035c25ac0b70b6e0ed4296874881af040c07980190e861d0400a80c306f2010c06b8db5031606bc07f8aeb021326e450889ed13b6278408489d50ee22c3a084cd4d0912278c71285db179a1a2a06bc0f30e821d0c081801501860de4021806701ae068c0c28bed012602cc25b8489099a134425a84510212153471d8e19938e35344eb454d8a9a2844312801913de16922a6c019137104260c1808f030a1aa408485331c32153440c87969c330efc218824f1e8512de0c1808f012612dc7c5846b1e2a13a26f9ca1119a512de0c1808f030a1d043a1801715f62c2450884b709d23884294810919a726e4660c9ef196f3cbc2d244b795f6005c1e484b70212041c0f58f42983f169c4f7c58d139127b64f689ef13ce38945b34b098afa13a425b86a895f707ac56ac3bf1e85153642c8435020f0e4479e40f3820600541bc804301e6019c06f80dd03462bec6f98107002e3862083c0f3002a0de40d18bed1f16010c08180b3020e13b4228806701be33f406e8c1f03e60154294810903060c542be8887039e37cc57d854d102220fe40c86999dee278a2a6ccc1085f205c09ac8131e3d03ce081801506f2010c0798bed1e3a3cec09a8cdb094a304424f85571e22004c06c8aeb183e08b40e7825b05ce10bc20d8847198104d600a8f1d02060de402182db165a096c0f582191dfe036c25085cd19a503ce081801506f2010c05b80a9016603fc09a8f8b020e13b424f84a119b603cc16d8cb6826b005c0f58a3d15aa003c78884a51c2d041e7c5846b1d2e01541708f28820700541bc80430e763d240818cdb094e3c7427780a90a9a2a8c55080f282071cec1bc80431c52005406b81830346017c5f684a3016613bc2768527011f3a5c34c8054802b0de402181350e7638a400a80671e7e3d1474b401580860de409a873b1e9220fc08181070c0e18343078cdb094e023c74b80151d460c7a00ace970e763d2466d84a708262c24079801515d6121421d84eb0af22162047c1350e76010c0478e789e93086c16d825a9e8b035c772805e9e7f040c09a873b06f2010c7148107063e3c9466d80d70306017c21884a31d4708fc3804e79894e363e2b984ea811f040c09a8413107e1cec1bc80431c52041c306860f08d614bc29680351dd603640478aeb06320f2439d83910762363c12d821b080210e442c8ecb181d363e16d8f3d19b6352431144139b1e104a41fc60d0206183c1bc881b107e3cfc18f4d8f88f22de241fc1350e760de40218e290c1a183c0e781f7107e0e441df8e7905b608fc6c74e7990361cec12d821b1cf20fbc0c28ec310322b5c7a34e799d462ba241fc1350e760de40218e29020e3c946c7823f087610c441f83ef15d1363e73c8cdb01ae363c02f413586f2040c18c8135103618343078f3f87220efc79ec9e315af3894417413586f2040c306860f026a0c7c1c883bf15ad3cee4a7874115f52b5e4e389f11a9e283a09ac379020604d40e781f715d6330209ac10706f2010c17387431aee2cb40e38f291d2e07ac0fb81cf026a00d479d846b15ae330279dc1031e670de45754ad780861d0c2bf8ad709d504d60fb81cf0c0e1834081860f06f2010c06c8aeb19821d0c2bf8ad7026933065078a0d1982280a09ac1eb03ee13ac22a852f15d604d4173880104b60b0c11641359426275c4e3813518ce207c797ce2513c53ca6792825b08620cd41164f2580d2019416d825b153a10c278ec37900862fb427784ed0352149c783ce971e0e015256bc37900863c7406d84a50942037c01a8ad719b53c761bc80431e3a096c59681c71dfe) (ReplayFast.packedGroup 6 0x262e3a08aae92cb0fdc3e8490d8a5e16c2469cc1118b5130e31783238eda20aa018c03d00b9006e104834d0e321bac4058329064a05bc35e86ef19420c8c06680cf0062218400d84c29093234c28f88710c660a246e647f98b061d0c27747d19b923b523bdc2e70e862f0a365c58309d11a762c98c9e8d17061452880ec8cfb149c29686ac815702ac4e3407b877235143e0807a8cef17340c28d248c3f352469281850ba5027604e85a48bbb3abc21845db93c63cbc5b345739ca61c022a6cadf18be037c76544f7901a0d6c18444df8e4a36ea26cc90d10362442268c9770923206c4b7448d882e206c20944879146022c6aa4393872625d2235c44d1a2110be26f881b07c1105e5c58a0e8827276c4f1876913bd103648089c887c327bc4dc42f388de128c5bc82f28793316454a43b99a8a2bd2179cd0f089d0bbe03482e885b7259c4b2897484b70ee41c740e581ca321c2e8424f8cca1a9a122c20909221ea437741fd92ee280c10482ee821f07e402a4103891a124451140f393e217e47208c6481b733a41798b710ef501262a9850c806f061406b40339546287400ac3e9090d0046251846f09d5003e02a8a83156500361bc8043002a043c008873b1e9238a40248055001a0b9c78c8b2d001e2e640d18117015200dc2518972801f15fc73c87bf0a5e2002006c00f0c1a036c087804900aa0054008804306f21cec7a4860f006602a4775800d08262f4c0fe84a71cf239840e7852f01e6096c08183910762317412787610489093e08183910086004439d83791e9200cc0548eeb001a07f40e7841301b61f1c122c9071e8d040e1bc803301520c62079c425063100ce087804900aa00441bc80430e7638a47a480f308d6018c01940f3821e012402a801106f2010c39d8e291e9239e4079803380be00cc40d8ed481e7043c02480550086004439d8ee481b7043c024805500220de4021873b1c52003c06d83c91e6602a469384a308d613aa024c0110e7603ca008c10f001e181c30680150086012406d80110e820de457583bf06f2044408182db19e210c416083e107da094c0e7840c820702a408883bf06f2040c1228317082e073c127843107c610364098a090d9627ea122c111077e0de42ee824f1ae610c2081c40d048a29da008c04901b60efc087800f0c0e183400a83790086040c17082db00aa3ccc054811115f6349c2358011143217740e7823f082e10bc1f4833c885f2054217441790920fbc21a410380920de4575810f165a07cc02a81eb06f2010c12d8049077e003c054811112e63c94081801087930efc30784d9099e388418c84530152349a06dc3bf021e003c306860f06f20b9c3a1881515321a746c585290c9d0126007860d0c1e0de402180db01263cec20b83c905ce01246bb43c987923cd44f143c980860de406d80931e76003c307860d0792206c4e389f10c4e20ac4fd877114190f26021837901b6024c79d800f0c1e18341e444b7903a279220bc01913c60f2671289e513b62e5c126c81913bd00462358011093e363a024c049063108b6712882a8093036c04981fd047e073c00a837917a6068c0878f0700863cec007860d0c0e183c208842914fe012403482c301ae2f74423806b1dda27ea0fec01506f22f4c18f84251659040e11f8103045904d63a08da2821f00541bc80b303522f4a084c7411cd5036e00786070c1a183c2ec80da82070fa45c440db99a6206c4e389d713e216342d280ab8c4e283a024c37900863a0c12d40398a5e13aa01bc37900860b8c02a837900860b9c2bf8d7709d611ac01b400f802a0de4021811d15de13445fd8093016e02a40d180490156036c00781030072043c6f980190211043e01c80db002a2fec0d1804306f2047405b873b1a3a3d240088e16821333f42768c5b0a4e0b8c02a4039802a2fec0218379023a02a457784d1016e012405580db0346003c08180390946114408480931be5042600c8d9b1c4633f2081c5d50942187a06dc0ab002a2b3408180ab00860de400a811d01522fec26880db0032042417080550ae613ec278852d1b350426081801500860de408e80190152134412d8b2d038e00dc0f9849f1e2e0152081c4d100861cec25384ef0ae60154079c1f305c22cb206dc049002a010c1bc811d016e024c5778df28157012400a8bfb0316010c1bc811d016e024c5778655015630443a087430e7600644f28671142227b466086871c4a2712055c01517f6068c0218379023a02a457780d7001e268c021801517f6068c57780da801f07ac055800e81b7174c06bc677103619f2024c04306f2005408e80a9016e134457d8d27077e2fec0d18049093e004416d881501ae35dc1608d2881af00540218379023a02a405b84d115f6349c5fd81a3093e004467882db0942128c06b83ed153a0f8427b82531026073c78f40d7802a2fec0218379023a02a405b84d115f6349c0d1849f002233c416d84a109460efc40b810f1092035c0e781f70269035e0218379002a047405480b709a22b52024c04306f2005408e80a9016e134457d8d27077e2bbc024805503e63d0a024c46b09da13a43a18e2108a5005600a80d70426036c07080df09a2012457d80350942396c00a810301e6006406b821309a2012406d8afb006a128440883bf01be0384021810919b619ec16d88551399)) (q (ReplayFast.packedGroup 6 0x393a617cd23086d307e2378ddc9803213c1cb4bfb834e1ab25fbc1f100bd0396254860301c92ae60fc84790d4902ee05d8e3490a300d4093809088130db4204422b904e08aa326c5991981190e413864c85e7005c17943c986420f22235c01708d504c62fa8ab88163190c428405f8162017a096c12d00bd049e093805e81d704c402f40e781ce017a053c0a700bd02a6054805e811b023402f4013802603aa076c01301d903be00980ee95d3129430385d4926b0dcc49a499190122d620e6c1f103990ade21d82b7086908ae1158dc517ee2642452c0ab13e117b631385ec847f35a411f412f825e017a3eaca3d015a0c6238dc46f1af510960d7860f0d5108fe3e887c715d1022e38d8e9707760cdc5558425056a3a6c3e48ec11bee08fc423867d10321f546b688a501160c6a38dc33708660ad418b823f1d5d15c6404882b0b361b3215bc2b71d5d006e1a6801b0e3633fc0688809101615c46318be511012c5e1328cfa954b283440d89e0948702dc7bc40bb895e02ea06acecd07d21c045e6833501a924d61de8430925f061c69e41b5816e06d248ac4af0df51fb619c83371486004c114464f840630ba1e0c053009e193c1e040918122017a071c3ef086d00d607180348d2b0b0c15a87fe85733acc15c86de8d1b06bc42b843a8d17019462b46798e7a315214ec531053a2fa43cc879c8cd30fac19b86690f92211c76187c31ada08a40d381c708723da470087ed0c821ab2334c3eb15560b7c3478837190a10cc33286950d26054c34686790d161e645e98dc0826f0b7c1f68438816b24ec05a881b026d109e40084270ff904de1cd8823126502d64978935068224c41ad80b5109e252206cc4310cd2013c146838f10460b5455280d9026d02d648a81af016a2fec21c843517f60a5e14b86699d360cda05ac915035e19a43238915035e19a4312892f128e02d421a83df162e24ca05ac9150cd202d45fdc3eb129102d648a81af08720a5c05a893a8cd306bc41b82d50fa215ec3568669129120de16f8f1a8c8f20dc71b8646872f06bc30786b0872b0f4c1ea8395072d15ce2b986fa92b30ddc4ac4bf992ae206c4b14449816611221a4c01706910ae615c8b89852a0ba2538c2e9100125ce059836b063102b6056805e92a72c14649490189923cda3e4c6690f9101e621a843b056e01e23e4c66b0fa11eee2aa81850fa11bd610e87391c2a2efa36ac3690811192e00b801312e61bd436f461b8f721eec3e8455780262cec6c085570fad16be48085c2815f02bc02f4047808e06ca1e5c8570c950b1e40f850b0ec10a4e1f783ed0fa107b623d81ec852311b4273426b8fa2088474287c9058d053625780e58b9e198c05dc5d30cee173a003ca0b0bb2001c48487311892015477d864500e9001e50585d917121ccc39a80750b5a191405d805303f2001c40f8821188611d40a680b112a6039418d837f027237a20a6c05f04d62fea05dce511d6d001e1498a0b17121ccc2d680750e6a014c0fc86e5000e11d405d8cb90b92053418d831d104a0dfc1488a710666073477940bb80a6282c03a85d9016216bc02f8bfb039609a41e584b101761f442a8c6670ba205dc35443cb8b9e1c1433283ca852717645058b890e6616b436a86d717f216c430d80b116aa14c41498bfb00be3b8c22985cf0aa2143a5fdc1cd04461bdc2e98d8d0b9d2e2650585d91df601d42d6864517161e1c5fc80b11712199453885cf1dc612c40f88eb50dc6014c2d780bb0d521a9c0bb884f00ed2fe62da8df916a92e2e36f86dd03f211f402a4645817219142da4b898bb2282c77d80751712017c0f88a3d0dc611f45c586fb0dfa12c4111821704421f4405d837f0cce17240d385af0d512e2e60083cb0fae155c2e74b89802e11d45c44a0b870e282c5c585d90b9e199449685f3138d187e30f85ce97db1ccc5e64bd3853a009a5e6cd491a492e7e39a8e6a9717282c254899c9397272c4ed48f59b0623d23cfc051009e0ef40598f2b0f3d2e2677186fb114a34d25a6c6fd1a3e1f5a5a3c92d069e25da596c5d70ba212a430c49cb8e3a27824bcc187173d099673982648ebf276c4ef8b4713c10996031852f0a6225e45bc837304ca085c0f581cd0e921d7c3cb47498e720b9c12a426584ca0e44031852f16f214941b9805f1bba1d2405b8315007e272c39c8d1293971d8c3cb881912150cae7678ec084cb018c2978b7906e60c6418b80b103d6017c13287390f2e018640c8f2080bf017c030426580c614bc5bc83731b0e14946ee85310b620c64058831703d6114c771803f1e9212b43e882650c2e069c3cb881908121d6c37e823f08620f3c49689770656275a132c9cb0c2d018e1b98c0d1d2e0992030c06300c21f42587c82b141d1d261b983190e92244c29785b88297052c4c74b0993323d2a3bfc7b500a61dfc400852110422c243b043b387660f8c21b4b0998ba336257dc21d0e7233623e0c7c10f7e1f4257ac6ad0d56160c30a4aef998a175a56fc4a7175d2b5e28b8b9495ab35e43e84acd86d63082559c60918d52a8e17b87df0fc215845ea8f2d1a562882549c7bd18bd29f64258665108d1fe630780430ff129de0e3822694a31cdc3de83b91d91288e73a83b493fb26844f6c81b13290fde1fa83f71c561f424eac6730ce21f424d1c375077e10d21bcc3791525) (ReplayFast.packedGroup 6 0x17640fe89a688971b1468d88191a5510fe1448ec5087d11166a4892e8887015c091443f8d9233221d6c47b0c1216da11ac443088907f652e81fd000a110c37941fd90ea2eec270883083bf0b7c42b81af0d1a10e44898edc83bb014c0278650832b380c6a38c2082db28343128b0d160104961ac8948818f25dc1a68948812b030c0fe40899ce601be5068a0f02221dc47108a0d18de044450787710e3a100c4f8891111f2241404489b50ad626f40638963075a01bc5ba8d1508be363a037c71d0ee22cd415586b30d6a2d9c696862b10e221a443388df1a1a22640ee87b3012a01646e1806f0261031e5078a0d02221dc4637871d011226d44de89f1166a279406384c10b760aac506856b0bea283c3b889e50e3a1b14201891111f22dd4366845f0502115422c8d33125a04944c78c271962219c4618363046a1ea426286e70a861272092c1cf0bea244448283b1157e0c741a0837306ce024c4a48977046a2ef407e80c5032a3142063ca0f141a04443b8871d0112031c36684551c46162a063c11109822792044ca0f141a04443b889f118de27942cc871d122223e448284b903be0c04225875513ae10fc404880b0d721acc35b8b67105a1894316862b076a24b423286d30b12115445e88c10b722244686804d0126031c1d080890b8205b40924465850e07844388c511186031c24d85c2887f275c25c87710b321c74201891111f224145ba86cd08aa2b8c4968b67105a1894316862b050e16e443888750a7a024c45f836303aa1194520843f1ae2370c340887d059a1f923aaca0f0ee21c742ff84c10d9a115471185b089831ad4580444b93e217e463282131259077e08889f1141e28343b889630972166438e891111f213040ef8f2108950eb61d6862d106514f631588751b1e22fc34089c089831b3c369882b105a1adc316862b07562f5a225ca0f141a1dc438e86c5122228247bd8dbb0d6a112a183c5ff1a6632542db88f3008a017c02a84a11b99044e75384f28223283c70b8b0f13f613044f28111136a386436e881f0f36279440f852514120c1c4fd84c1114a189408889b5192a275c4f28a0f13e218ac506891111f22eb40898a030e221aec658875512aa2d94462853d09e9044e4fd8e190dc6208c2dc86e71bba044c1178bf71f390c1e45289fb098218944f28111136a38642dc8a0d0f422abc371881f0fda1e6c2928ddd10461bf44b681c700bd044e1838ea0822327ec45284c10c4a27942d885d90b72283c4f8862b0c5a189c42c8c6f0806283448888f90e5215ac59a89bd05562474029882d07220a0c4338875045e22fc234803d125a044c0888078923b28343948a0f0c4a16c459a856b0b7218ac3168627103e0b242ec8a0d0e5227ec507891111f21e6c65c882d12920e441418875117e11a401e892d0226044421d479b8dba33bc3cd44c1941a27c422a8b0f13ca229448e847b136a1ca42fa856b137a130424487a1103e1bec3f64e21914a2c3a637cc6f1c42283c4d08dc50e05388e3128b669c4331bc70b8a0e9c331ccc00c4e179e4239ba6fcc6b91b2d030674780c10671050e09f814301f937ce14d815700a937a623c84f0876f02dc6c385b708ee0eda6e6c52909d1368e1748053058d360605b8a8a945b06641ae80fa83971c040e58572937b283459b89f0836705e451681b28e5b0fdc76042cf8e5a0b3c3ba8b348fdb26f450140378fda0ce403480368f53206c5078a13131e36043b887a9105a346c4bb839112c6280c40d87091342073c7b347a990362d9c656877111ea20b468d83a314060bdc38487a90d662414488892110e621d4796888f1cd133de6878e8f0fa1329e1d58ca719ed0a5e1f5836f035e321c14b84349b370efc15b831691b70dd446d4a8b863607e454583189b1f1f7c3f282810556219a591c0a500022c8a6c6c2bf1c5e2002534cbbd14d22ec26c5c4750dc92c965698c5a8f571eac5924d8380aa394435385270b6136063b88dc49af7069c3e84d77955233120dac3770369356e316882e978b010c12c85830c1e2f14278844d023b02a44ae811c852312841484c478cce311a158c6ed05621ba2614c193028a2bca5abc36b1b0d0b76303804305ba2d5c0d18c2918221f42691c85705ce348a6aace511b29348e2c18e38962315ec456456386e60b9c1f58b511622331419b81a70ac519ae3358d229a9b050407e4d358f7e2b7a695c827091922b642688ac9a3f215c3e08d5b1a3d349e0758efd1049348e1f78ec29a3f1f043e882df0ffd2dc617c8b709a3b07ac3a449eb86e227aa568c5d30b9e037c5e649eb81c22b423b4c9e70ed227aa689c4770b6d34463078d849a1f0f9c1f487d099fb3b3c5664cdb90ae3a5c21a8433035a334e1728054998b1f244234cc18e6e15e43fe46958f7a1cc461f884d1c8e1a5453b4b11909e2c42436c5fd0962173a071c1a701c512062968480898f385419b41d788c21c8c2f788090da2218c0ee81df03ae30cc43688710a3e14642d484c7013e00aa65cc73500310de60d7885706f103b60c180ec83f7071c0fd4c9f812e169a643c1af06de10e2642c74317452c4e6318b1298b7380c65a821919892b0e173884d07d62aac62d8ac302ee3ae262dc3eb06da10ca4acca49077a256262cc7231569315e3918dba80671cd40198dca98ab1e1c5c54c438bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x252440d893a8a1706bc68844e18f221aba260c66310d9127634787d089371ca459b444d83ee2562225c2d508871f047584297909e070c14b443f8ce221fa1b8c37115a50eb63338bce873f1d04727439d86e629ac39f81f7077a29221c6c8ff103624121acc73707710d467d189a50bde26da1a2c7431b550c365f8854910090bc6371844d148d0ab63178c1684ff1c4451f427d8c82335a133c7430b062e8c3e4877b1a460b9c3e187d1034e038c48986ac82130da408441378b02215c09b83ef0f921f443568531115907ce05b8dff03e63aa2118c6471b09074e1df8f6683870d9c33482310f9206bc41b416b9a5620aa09dc77d191604963da881f0ec2148c2858c36824720b4529857107460e846fc81e081b732841018aa70a86126205acd3b0d0d02860d3869f0c363dc204cc3750d1902564f885eb138d021e07c816301f901fe02a8e51152d015e35d8a0880030e7c178830101a6036c03f81cf141a00044a48125073616ac18489fb0126015c043813b163e02843cc892d138e06bc30583ad004630fc08c8cd50129021e18080d300020e6c33f839f05e20494184807f1292074c61a85ab120a007c06d84d91a3620bc28f88691afe235c31980990039015e18080d300020e6c33f839f05e20494184807f1292074c61a85ab120a007c06d84d91342346c417851f028a21a46bf88d7010e18cc36083508003048c117807f003e13641cf82f11a3620bc144851f10d210fc44a880f016a015c00081bb12b504f673b8a028247034c06d8a0d073e0bc4180882f184e04f41ce89f107160d6c3fb8f99079e126c49640b580fe25340dd8056810f01fc00f8d1b073e20bc28f828909b221c406982f10602203c1cd8c330895015e03f8d1b05120e7c417851f09b2007c43c88ab10ea223c434889505e2078c5948267010e048c02b816b04f9007600e862f1939029608b811b0c1e008a03fc2f1073e0c3400e80db09b2346c417851f028a070c3628443014a21a46bf8895101e1d4c1c4838d02d601fc09140a585e20e7c4178d1b18fe02946708627079e1dbc1568b9b01a60c041ac8b1d016a09fc1a28929103e248a1a2c3cf068a126c4d043458c4e27c213fc30106b202d41a2849c814b0bc41cf830d1a3609fc1c6807f18fe05ac4178145014a2e6a24ec97112ce0de448c449b85ce215c643444385e20e7c186882f028a346c5cd84d90b3a0204221827f18fe0e340b580a58246224c44280a4888702042ce81450a3e0074434888d0149070e178839f061a20bc0a2801d1736070c2ce8081088602961ad80a488870e7c4178d1b0a3e034c26c888d10d233b44fd41c3873e2e6c1ad82f11a3634ac3a7839f061a034c4fd839f105e051468d851f003a13641788ced19d221a443c8895111a22ac59181c304cd0ab60698a0d01b7110c2cc839f01a620bc68d851f1a5a136418082ad003e036c117835907360e74225c67f18e9036e1568d1b0ee20e7c4178d2d17be036a221c0d30896271a06dc443027a2db406d81bb1a62229a221c01f1a361dc41cf882f0a3e34b45ef84d905e221a443c843f112a2284455880f03c6036c043844288970ab400f8d1b0ee20e7c417851f1a5a2f7c26c82f10e9625a443c88911106228406d81c306120d640f18001088706ec4bd41c38e960e7c4178d1b05e2167404c880f024605ac0e142ad873e034c4178d1b0a3e34b45ef84d905e20c045cd830d06820d641ad801d028a02d4434887910ea225444688ab1646167404c880f03860f3c4828f99177e352c50141c3929a2aec22181c284fb09f44a640db873e0bc41c58b6d055a09f2069c0d31036036c1cf8bdf13c1036e015881b09b20e7c17887db1a3620bc3b1851f0896034c3a7876f1a56127453c8309073a2eec02688dd0936036c47f82f11372167404c8c9a81b71dbc28f80db0b3a26e224dc02b1a361d8c22580d30e9e34ac24d849d90960c041a08359016a0b9c39f8b110ffe1f143e883ef1abd126e68d85990ede0e7c417851f0cfe13641788a79073a31d2234c1370f91112e4f6844b073e20bc68d851f0056212c3ed84d905e20d5458e880f14f20c241ce8ca7192206fc43a8d7f0e9e297436087531a560e241c683cf07a201fc002890311fa1ef43988d768897206c4ca839f105e346c28f802b0cfe13641788355163a29e4184839d0512167463a436f8af634f2118c36f07d61a3c42387c3046107f639f82e706da0972015c44b103613641cf882705e2346c41787630a3e189479789db005623c44ec8be701a61d9c5dd876f13c22214447887103fa295c18481cf187e277452e80930b32325c040845508f616d405289a70bb203d430b85bb0b2e000c37981e283fb206c1808359068a0d541ad80b512de2654491873f05ce0fac6d58bf30bc21f1448740d390360932015c82710360e7c4178f2f0b32112c4ed8d1b0a3e1d8c26c830111e227645f381fd06820d641a2835506b602d44b789951246034c1f5884d184227744f089c90e221dd42f1887310ea21bc45f898b0056269c2b5846883fb206c1cf844b03fa21344f0846597be09320fec9d917ce23c41cf882f1a36147c26c8a57051221c44488875110a21e445082f10612024c0e788ff104e3cbc4ed85990c4a1d8c4ca885f15da1f6c61f81e31afe277438c8a5d0102325c2da80a508f6) (q (ReplayFast.packedGroup 6 0x289400c84a90072004c1b985d71cae2bac03787c118bd012e39d823e8027289400c8b93165a006401c8013095215cc5128737011100e600c84a90bae25e402584a919ca05dc39b806b17261c0401c8373110e085c6e08e971c6a090c772403989521cdc3808aa1187233940328b93008a15cc5148a771be201e474b841f084615fc01c880680f3019c18e8a8900a202fc2868623104a214c57887eb107101ae1d8888703960e3a025ca2501110066025803b035e181c035865d0032173a035c03b00960dd403581af0c0e15246c2406b809600ec0358e9700f2213c4f24079846206bc3038213001a0dd42d583ac80d700ec02581af0afa29644f2403b8096084c03c80b5020e0dd418b80ff00a6012c303800d06ea00ec013847905161284229852109d2081418c403b839e012c1098079016a3cbc29e800d06ea07c40e481c7021a01ac01d8489027e27542b78819020100ee4f289d507da15bc01d406b8c0e12a42e985650e0a037c420867a8077181c6ce8747020a234c218803b059201ac11e8945128e1c2449f410d83e2012c1098079016a3cbc303800d021a173c4c684a9094a20643e8868f020104360258607001a173c24484a9027d04065b08f6a81ff03fc02586070ba6043402580b5022605b430380df0cf630440808e5e821b03fc086804a81ff012c05a811302da01e4303800d06ea122425484a1094a0af40ee81a900aa174407f84f303de0c7a0eec37503b90af61ba867b0b9a068c0c3811b086a10c40598cd310b105b61ba816d13aa0fb415e81a900aa0b6416941058c0e174c08288d2857b27541f686710c0e084c0068375086a10c442682d905d60154059811b063e173427382bd147a11bc1e042bd9bde009a0b6c60704260dd42e7898d1cc6174425284f30fa228f4347848505d613c408083188227012c303800d06ea044c0d481a300aa0af421485cf02da129424e4429835201541ba89d505b20fb4169c83b086505b60b684a9099a264c3a342bd816a2792089c0790096181c1ba81130942129426b83c1023e048406f80b30fa2015416c81ef086210ec15e83ed0fde2162089c0b50096181c2e7837513ca27541f6883b086902d60898e270169044e1ba81131d2e012c03c881b042602d4214881f18920b4a214ce9900a90b4e20b8e208033206c0258607001a0dd400c41dd85a60f02089c1dd022602d200cc4890952128409f83c1003228f21e0c0a909e6046a089c04b0a9a15fc713881b0096181c00683750782046c21484e709121284089813e8853206c006837508aa11e440f8d9d13ea3df418d43c18afe389c40d86070cf204fc24484ef040b04042e941dd80f2206c025800d06ea02d471381dd091212a4250820501520b4e51e813e840b0dd47ab81a3009612943e882df1c4e0dd42bf831910360e4421488070ec6242a0eece270c0e07742bf84ef020a174a0eec3751d2e0c6430380ff0ba505b630385d501fe0c62086c6070b9d02d603c881b00dd01e640a83bf0096181c1098375102201e442983c106321a943c7857f107214b405a89a31dba35cc0c38e1e816b181c0d1810d01fe13a42e884a50cf501e605a83bf0096181c006837515d60c5c08680ff02da01a42528ae914ee30442a5855909d21b6403c416d816a0dd457580ff0346012c40886070cf6174205ac00d009620441df860706ea205c18c8317016a05b40328e1f1d5e061c218416d8c0e19ec73185cf0152122425481f1027f367452240b580d210642ee40798e0a1d1a025c16d102214f4268816d068e206c006837501ea0c0425c80791e5e077440e8f3d05a60f3c1f683ef0fa226041c684d90a6a1f6c50883e109720bdc54a832703fe39ec73386910cb2033c102887d119211a4025813f016911a626c838d10fa222405185a513710816102820d12810b4e40d8f3d072221347978a11086a10cc0c581a305be1f443e188470caa1a1c4ec428b81520c620eec81b13c22ea426c8f2f14220f8417b8f3d13c620ac65683a30ee60a2c4dc8a8f03b90a2e26c88ef136e077602688c108d101e640d8347001a0dd40d7860f109e0b4c03c83911d2e15f46008625105e278a03cc81b00f20adc2e0843503ba0af43e486aa82db27940b68a23077637b20b6c9e502da0a2c26844698b46345c11a851d08cd0a2e07a84b9102a13644eb89c713e223e4508840300de22945078c670fb620bc58784e31d2a0a2c28e88731832232c05a43478c1a02dc6f68d131d2d05b64f2860f035e178440a83471296134429e846909ba1f442bb816d0d5113760af8823131e13641c682f711f2283c4e3881f13ae10bc5068e6f1412177c47d8b3f195a20ac416869d0d86051c73f416d82da283a234c60f035e178440a84d106ea01946da81af0c1e11a441183471296283c40f842f02da263c50484251cda139426e879b13f5178662584d109b20e341ba865f0cc21f442f08655129600344a489c7103e275c5068e6f1412323c5a7872b105a20ac24480cf028e3d7c3b58a0317da27ea2f0c60f035e160c0ef8d848463183c118453d8a7a0d3426844698afa18dc35442d3909e06bc23482d28b8310ec14c80788b57077403c43ad835e0dd435583ad072e198c2be87d11d2e30f22cbc84f0cca1aaa2a4c5831e62077c5994231835e00341ba88550462366a29ec00d0a47) (ReplayFast.packedGroup 6 0x20844c0409b94621f7a043c9b9013e0d6c2f780870b4a169c22b86310bda373c478819d0136202c0df835306120eac07680ff112e223c0f18357197a2ef204dc9b90c6217b41ad88f1101e06f418182f503ba108c416408791e226e404f819d13b60d6c404880d0b1e164427b809b06160eac04389e102de11740dd81d90e7e24ea0ddc1cf11e2115422e86e101fe01343b1877d000a231c4ef81bb0eae1d6429f8512810f26e404f835b101a0c2c0e784f70756026c2c8858f101223c40ce89db0bde1ca447d816f03b203b407f84550b3624ec002882b03721d8c370873513ba1bb437584bb010e12720b7c35b1372027c2f7882711e2169c2d48809101a163c2c884f70c4a3cbc317863106a60c2c1c88829075626540ec80ff127600140dc81bb02de278439489b90c5e18c4478804d118e13342b084f50eb2174a0fec81913c905be04f835b0616073c478819d13b612e407a803f10ae07f4173873f12de2ab412b832502de0f3c2bd84370d92069c6b6419d8bde11840ce85a683af15ec2c08857139e3a5c53d8179035a2a7425a419d8be218c40eb416f85ce027c00089810bde215c0b7819d13b6118469b85a7105213da0cec2e710ae1cfc4038799035a0f2c1d98a9b17ea1f420b7c35b013e17bc47885f10b5228cc2d289db08ba115c404880d09ee1cfc04d830b0756201c40280ff0ec61df43d0800513be06ec3ab414d829a044c15185bb0a3e1dbc4788631020a226446c876713c220a463088271e5e18944f2865b10961f245a78165080e0aa420541658316067407a8af4829b26e431888f109b904ee301814c822b04ec3da8d8c80b30d7c1688059080a01ce1cc8baa80b30d7c168872b00e6016475d85d280e70ea408a405985660f3c395835f0e8e0b4452f8c610e4e01640b7816502e60f5c20589e512de20a41d383a5172a01cc072887b042200f425e84bf124617144ab8acd139108461af82d10e5608443d1824c8e8f1dcc56b472785661c9c0898cab01c91c9e3d285d3849a27922cbc605035e165a2b1c363188903660d7836b07620f7c21a885701b1053625487371676053407385d28387158c0e141f58e7a11ec30485830dce13c40fa80448dcf18247288c6a8db70d9c2c0857b1a1e336a364c8570e7e0b9c5ed8daa8d8307d463643238c560c8a351c48713351a86230872715691a7e5c089d48d333d243e8469188aa381a343ca6b16f211e474b4041808201344674229838e08a22f1c78b143d056602a8e9702b20c6203ec03d05961a4403e430d85ce1ce418686fa87872e3c3ee8862836b0dd46d2415b936a280c496894912ee08245d8403b8d0e178c01d881113e100ee34385e3007623447a08001130620744f8403b8d0e178c4718a11142e176401d893d00860ddc00681b5076900ee50888e3142e08bc0ad8a1111c6285c1da88e3142202dc2ec85b70c4a1a1c2f188e3142e00ec4cb8a11016e115423d847713ce1c9434c8f4107860c740e786d10d6a30ea34cc82b150e1da441089828893010c1bb81b5889206d2348c88b02d9129e253857909dd05f60ba817d023d056e2ec8daf19e6360405b8d871ef2228c2db815b03de11dc02a46879392206c4eb44c3898620844ef468193c619ee40889e48ce31d0c5e24669875a0392323c06900ca035a09cc175027104660d28e330231181e398813a8bcb1a8435182b68bc3216c23e8062804b00942dc45dd828a35321aecc5f1726296c39b87bf0ced01f60cc835d145a01f407e45d582ee10c22e8c5551cb117060738da88b7f017c2da45ab816e0ddc56e42ef99262bf417782ec8acb1ef47234559816e0dac3008a8a8a9b1cfc2a5c3691cd5043e0878f6887eb0fd44b24549922616e229ec0b912a2015229ac52f0db63da209ec13d13f51486143837b828e084a125c11b0232092c1bd44f393f6379c50144e992ba36a2272c84d16dd13763b7876d01c9065e1f781b11c3506460cb819114ca039226cc9dd162a269a188c3150622097226bc46114aa1b3414481e0871b044c072412389b2048a00ec38d09b20072268c4d91afd075e1c684d903ad133626c8d8e893b0e3426c87aa872b0e341ca41d989b20e340ec4103871a1364081446989b20e345514429871a1364685442389b22122018c38d09b200c20f0c4d903c10cb61c684d90659107e1c684d91cfd107626c896887830e3426c876a875b0e34520433789b2219a175c38d1661002e26c800a85a713641c685be80e30e34038405d89b20e3402e42bd89b20e3479642b589b2399211fc38d09b2314211ec4d9195d08c626c8cb0831f0e3426c818e84570e34619421389b231d2102c38d10c900161c6800483bb0e3443041cb871a1364510416d871a1364440411389b20e3443e410d871a13644354107871a136443b410589b221a2080c4d910f1013626c804c81ff136443a40ed89b221ca072c4d910e102fe115882a816b3644616893e80f31cdc072406b867603b419b401b89b20e342f28493003500e67288d068027004c254881b0cca19cc4088bed152620fc00989d509521f3c38282b507da19cc332801914b617fc72b85b50b6e2e4423b883b0839004e00988191526004c5c984a9003200e43998be31d3a1f3c39987010ae629dc32586e308f217245448811189d00e6009881b144a2e4c40886988027))) (q (q (ReplayFast.packedGroup 6 0x18c6138cad0a220404458820f13b6152c39a85e113ba2ed44ef420f8ad61dc46638b350556083a168c25b068216ac6c38bc913b50ace12d8289134e0d042a689db0e4637944ef8afb13ba1acc159899506c2248c05b8d871bfe0e440e786d108aa0afe69785b885670acc201825b0a9a276c14489a713b21c8c1a08de513be2bec4ee86b308be0c84117830111e203d430e8d8706ca26041c888b5184e20b43bc810485670ad412d428984b60acc4918361069e26544b7828913c20ad656189e48513096c159892306c226541a7896f00c6144408489db13b212e42cc88f10fb60a244c089cb0ee22d9c3168cad105a03fc1c888bf1f02073c2c442b3801a183422483b48513096c1a08271124618341db427184b60d041b0834f132a25bc5368abf07be2efc4ed81cf0e12277212dc95700022eaa125cb331969091e586882f13c20e44120c2e70d1907ee064811283db2ca412641c991e20ad438141bd8ee21c744788b0d0d6a2484407857106f506ee5678018836317ac2fc89b91bda248a043c08713c9065e00089e2810f000460a4073932a248c2cc81cf00e6021c1d28a27134e2adc3b1873d1c1d01ce4ca81510b76248c6ea80730d8a19fc3ed81cf11e220bc4168763051230fc07280ed020213444ee88c31196228435d81e703ca1c6400181bd03723284376880f0f5a166c6b3849882af212c4f2415386820d7c1a5893b164a25ba0a8c62f150e130c4c0412d934e006449140598ee21c742b881cf0b3223c42f78dcf105a118469b886307220a1c2d18bb301260c1435c86b712ae078411f831f00b2025c4ca8375124504a63b88dc5175504461cc881b08c9041e4ed881b13f503be068832702e62d3a057c3dd020e22e2053c8431afa3a041f983ef02f2060c0bf87330df6128c7818217001e2a8421784451036029c50c81351202132c0488007102220f4049897d0d5e32da053cd7d1d020fcc1f7817903061ccc37d84a31e06085c0078aa1085e111440d80af0086285440880ef08f22404265824b0e9a024c05382470ca201543548bc11e5e28442d288ed138903be78187330df635f4740818307de204450a817f094603bc04986e3039e2fe41f98197061d03be10b8090815f20441f783f310360f3c1a18b490362246c012c00112ad003e0888733155e009400787870f061d8c07780ae82231ccc557800f0efa11ec6ee875d02a102be0f680af05ea3832077c819001f1ccc23d80251bc22abc0778b551c1a07b409680af001e04a43628f0d103a0442096c73308f6009407786e309460b5c1218ee6825300943998aaf08f637840778b551c1a07b4094812d0e6611141e78e4f0c1a11ec0128b79155e37840778b551c1a320c78687631a02003c3118825108635f474083ef11ce267a0a8c0250e6611ec37184a305ae090c37f412d804a1ccc557847b1bc203bc5aa8e0d03da04b4094c051189e02bc40a81291bb904b63998e4f0c1a11ec0128b79155e37840778b551c1a320c0498f0d18861b8c0e787631a02003c66883cd16362d24096881b11ce258448b830a825b209442c8623131e312c1988c051b8a2d344fe8241086903be3998aaf004a1e640778e4f08f62de43c4890903da18346218de103f634640a7812d02a2128c057812710a238340488b490c7e030c5c68183104a1ef472384911d8607fc50a832882a30094399847b0dc62abc2278ee70fd22fba096c82302523774057812d0122060c1c7414f8f823a02094c5530a1d03be0ab89131c1900963998e4f0c1a3c34621847b0dc62abc012879902a2053c0f881c9038e03bc1be8ae11cf63e7441182b31aa619d4094838f02a606220a7c151004a1ccc6218f0d1c9e183423d8c25155e1e6405c85b912260c641bf81bb029e16143be87891bc207ec1798091104a03c41f1825a82a31ccc55780250f3211ec168827102a21ef47088c25089e2b7c3e880b909462142138c733155e00943be87990f1211ec6f082d102a2309405c85850b7220940a781fb04b60cbc1f887c11c8d07ee15f827082a31ccc55780250f32393c306847b0dc607c41118b030702391c73d87d11a1e06843f387eb1aea152421b40258e66393c306804508f637843718aaf05ae00943c98783150619242dc80b9015e37cc0a8881103f60b442ab8381106a35141f3843683f71ccc5578025150611ec6f086490b7202e449886e3039e2fe440b8b49147100963998e4f0c1a011416b8f0d08f637843718aaf004a07c40fd881918aa1d6c42c80b90b72244c0aa814f0632024437e83331e023a6c21b837e85af3c3423d8733155e00446ee854717b107ee399847b0dc607c46f08aaf16aa313c2dc8d011bba017a012c7331c9e183423d8de10dc62abc0fd8c2505ae2d54627802485af1ccc557875b0df90ace16b87331a7a05e472282c50e02128c23d86e3155e1d8c3ad88430fae1e2448487e70fd60acc17a85b91be610ec4fe8a0f144e2fe217ac625161d0ace51e805f05650b4639984c708f6378439986e3155e087411181fb1c9e183402282b30172017c77280548567152418c42a9866a3852073c733095203a4073846f1ac2114a12bc7b510010846173877f00c5078e173843314f636ac0bc87c083b3318c3d381ca83771ef47238f01044e191c761419d91e226e431780ec82df0f5c7388406813f) (ReplayFast.packedGroup 6 0x3da428880f500d606dc3b188f103fe088c4ee86e513b61de42b686b301ca03fc24a83ad16560012047c08f1b5a0e4474b882f08ee2cba047c2a9062a03d400a8367181a017c236808f021e07e433c83070196343c01c8eaf1d360194725833c8197127c27c408f88da073c00a80f51276276c01384df052a277c01c849f0a0d00e61b38d0f0862011c0bb899a802b0d9c606893b0072361c6d683171246011404981cf011e3dd4087805500be2f4c4ed8295019603e44d3846d0b6218945b389e10db63dc4365801519b503e61b38a6881971c941b3804b0bb218244d3803d170e07fc4d980f8811f073c491867f0806012c4788511011e176430480cb134e00f460380f9028603f41418163033e041444c408f8c82073c491836714d22a5c4d3403986ce24ec1c883bb1d2e0ec472885111302023c49180390126032c2d88477134e17ec28880cb0cfe166402588f1007a03f40c5827d13c232b441781410425032e33f85990806012c2ec85fd0c1227244d3803d01fa03e4065882f028218cc46a819e8073248c2888e510cfe16641b3804b11e20c6c01c81cf1392179c2da8609134e00f4603882d105e0a142ee8212811f0eec7288e97035e02dc3058b6b0b6611dc011404b8682096c0d8804b137201644ca808f12760d8c1a6892312de06bc05b860b1b02290c5b58dad0536378c0118e971ca22ee42be8396811f096c09b81b1009626e402c899500c6023c3208129068207ac560408f811e278412d81b1009626e402c89950cfe0d04478860b0c12248c4d3834f0e5225bc0318511026e20ac416839106f60a1c18b83a103ee26044ed8a531ad6277209bc08f13c2096c0d8804b137201644ca87710ece276c2f089de811f096c0d8804b137201644ca808f13c9042603186410db6215c66b86a7021210446fb8129950a16fa084c06305ce10cc687890d0d0503660d7860b04fa3a5c6f6405986be0d8402c408f9096070c4b7834f069a016649181f31275012e0d8825b0682012c4b7834b069e0d344ca8923127606bc02c89e106f20b9c4e88e97026e279202cc04b12de0d3c491825b0696265400c89a70e52023c02c89da811f1f6c025896f069626540d8834f124606bc12d8019069a24ec06c85990682209c0fb810913ba2de439a8cfb05e21e7c3c3852f0df63a5c02a808f05c2367c42789cc82130364025896f069e248c12d834b132a00644d388fb130232b4394834d127606c41a088f113ca20644ef82470f5e1d9c3d18631066e1f82025c5990362096c1a081090246012c4ed812901ea0d8c49d81f71b8207f655589e483d3008c65d41299246096c0d881090246012c4ed8403064203644c08301068223c4094822f05660d941ce862f0c6222cc4f08cad01d904a608481b102a6096a091c5df0bde17cc4e489a70376248a025c10901b226040d8825b02520d8c02589e110ae070c4f2404b92761b1418088f10fb61c743b88b670c5e18c465681230ae227746fc8ec103c20fa43af8c530096269a094c1090362096c491812902a70a5c4f2412992460424201832101b226042cc81b104b60c041a0822f164a00341b289c907c2269c459846118ce2ecc675819c8213209c06c89810b3206c412d8301068223c44ca835f06c20e6449d892302a627241f085df0212276c09489e10ce2269c230872318ce2ecc594862f13be37e457d8c1309ad04260fb894f03d2330a06cc5990362096c1a080d903fa276c0fb8a6d06362654049834b06c225bc4918b25021227241f08351134e39ac39f87350b4e27844ee845507fa257c4ef41fd84b606c406c838306020d0447881fd12460d841a7899512de0ec41ef8d6b13ba083c4f0885715b5083e359870b08c61dc45b38709105a18c4143800a83fb096c0d880d903fa25bc1a58289132a269c0d783b10e4627444f080598ee2016462941fd81ea096c0d880d9045e166433f834111e22c944e483e10bbe07f44ca812913c219c44d384610e46319c5d9862f1aca03b44f441fd84b606c406c800d035e0ec46b589a713a227742308f4f13c1036649d836306be0d34491899501b225ba0d8c4b70362276c12d81fd12760d8c1af834d12de0ad44dc8341104e3cbc4ec85eb0e4a35441078461134e20ac363845b0eee34ac3bc85db13c2248c4788981184e039417581b71bf20f8461c8194856b265449180b714863e54154c1c704e3382c4f241b183fa24ec1af899506c6248c4ec825b03620e4474b8d4f137202dc23e82be8363096c0fe893b069a25bc1af899506c6248c4ec8341104e06c418c831712e62d5c04981f1021e26e414584730c9a06540708cfd159a3b345d385d683fb276412d882703fa26e479785eb04e2276c0fb82a912de0d2c4ca882f10560e443b18f2b0d221b92159c1f717090aa612d827113b607f44138f2f03ee2c647c0427184b60d0413887070e461c2c4d389dd051225bc76082a9153d0a261a5834f132a0034491427193b207f44dc88271e5e39744ef8271150e027a138c1fd104e3cbc4ca882b0ee227844ec81fd137217ac4138f2f04b60d044178391041e11844d3800d12460d3c15a896e841f168c2d48093140e167a0fec25b041e25bc1a789230b5609c40fe8d2a84e302dc41683911f21083e14489a704b608bc4ec88f10566278439482d112460d8413889951302)) (q (ReplayFast.packedGroup 6 0xd5402c405d8226355c02e4145832605140ab41c38c160dac6c041578bf62bca058c2770ff60944109409f8386277433f809f13c21c4405889db0d66055c33d81c913c5055e4f0881303e902c604f89e1137202c40ab879503eb278c08889e482af1b9c4dc40b18dce11ec0038995016224ec1af86e50c12001c4ca81cf03f2255c5378ac713c6024c54840b18e821b0204fc1c313ba26e43048583013e276c39e847b09e202c409b893b18d6010c72881f50f1a31b2058c73d08f6322c4ef86bb0b0618242738489032e1ba43d089e5109606f401682991aa9027e0cb89b90162278c04f882f0c4a055c6ca409f8cfe001c0cb89b90162278c0e189dd0e161acc0e489950732027a0e4c6c511e2277c0b58dbb1652248429041c39372065c0038995001e070c12380b10e6e278c0e48afb0826289c36a89568393083c123411182222ea20e1c007132a25bc0e4873703850726126896f13c2001c0e48994849b26e40cb858313ca212c3de87fd1aaa0a64402420f800e27940fec583109629420e1c1c913c1065e4f28007132a07f44b7834b0f92070c0cb881113c61c0c1e8820e83fb091c42587c903fa27240e181970caa001c4ca8811103a20644f189810732021c4ab8e1d127609344dc83e10bbe323c41684890ec634ac227802d09b109360038995010e255c1cc804b13be091c0fe89c9032e19fc4788599105e18942108dc512461d8c28f876f1a56179c01682131852269a123c24713c1044600381111329091e4f28007132a204440c870313c63a1c4ef41c983921a0202cc05912ad083e17b8399174a15a41c481ff04bd07f633289e4838721144f241bd8b061cf440241978f42001c4ca867f11e2279433287c913921f143e787cb13c227744ef87111022278c3b383fd115103de4f0872b0e521c4449d89a714c22772069c957011739cc0cb8702805b160c39e87fc800f279433d89e3000e255c0698ba8800f001c4f088570d02012c4f281c312de00b449d808b13ba1c64104809b033e195433287c913921f1416f80f70132248c2068be117fd067e4238e890f422a344ef409b879e0f9454a8980811700b400389e110ae27940e1868110321ef4335816301160b7c3e48cc5082a103c20d83170d5a29dc3128e4702d5022e00389e113ca19ac0b1881913be1ef442b86810cfe026c40287370e62269c4ed86b50115058e42b857b0b021f4474b868f07da0b7c724402d93ca001c4f0885705ce00b44ee87bd0cd61ce45ee880506de273a016c00713c2215c4f28267134e0b9c340867f0e2e0e744ed86b301161edc01680f70af60a4c07e408b93b6117c47889df1a5605ac594808b1b7500b6340800713c2215c4f28267134e1c5c1ce89db0d660dcc17387b71ee203dc016831682870fa466d41378e5e1c6439289a713ba003c4ed40fd85ce0dcc21940f787223a5c41685810ec63dc2071c77701d9026e383800713c2215c4028bdd17863a5c4d380990e5e00fc0eb893a8117218c2904007800e279200ec7db02c6272a003c703011625bc340881913be1d9c3ed813713b6012c18084030cfe0bdc07b86bb0d862774415882d195a0e440a380fd06e60dd449d8007003a026c0e781e5063a2284049889b01c60506738819e803b001c491814707221a04025867f11e2062c0d680e301260c740fc80550a220dec04b801c81ef022c4b782f70d0220644ef87670fb604dc4ed804b080619fc478814302822774415880f105a32b41c880fd06e60dd449d80070136062c0d680e30126167418e837b03f224e2071c0f71245026e3ed813713b6022c340804b02c620644ef8767105a0e4407e837506e620ac312884f037a0c7407187a11082026a071c923109e038c20a820f05b23312071c92312de213c07184371cae0f3c1f688451d7a28dc4e441bd9246213c340804b03f207c40de820f01c607f421b420f92760b2474d8c071c8a269a0fec96f079e0fb419387d11e1612c420641bd908630ba07ec84f0d02012c18b80fd03ee06bc15b40fd800e248c18b831903ee024c49d82b7031603de07e80f7007a103400989a681171a0440c89df0ece1f6c427836707d6022c5e5843282871a0440c89df0ece073c0a183671581050e340813713b623c4201881913be25bc0a089dd02c60bdc3b3880f105a20ac656814282c71cac394893b134e054e1b9868682870e4409b89db039e1a040a185170a3618bc4dc800f036a2c5c4d38923000e310449d41438c4a051c4b782f7026e1a0402583010cfe23c41bd80e501da04042cd89ef045622842cb80130372079c49189a7064a333c2b082bc82831d9c388827f0f4620ac1e28517105a32b43f087af028e0cda09bc6810602100c33f824d0e3a23c45ef88eb0d6a36ec5cb8147050e248410980e5037a002c22d82fd05d5048e1ce893a811f005404783e1019703840fe408f81962c6400a89b9011e032c2d280931b59032e00a882702a63cba047c5eb0246276200ac3670806303400a808f12460ad46f68d810ab2043c1c8860d08fa374c417408f809624ec04789a70e5e00f406581cf047207fc13840f98bf2050c6ad40cb86ce0c6c0498bbd018607f2047c01506ce023c18b831b1ed20e4423b882d105e1d8c3128c950196017c372876313b634ac3b8850113522782065c9c913b20d9c55f8981184e) (ReplayFast.packedGroup 6 0x24ec1a28373190a14ac7264047810e171c00483ed00d2011c24480150e9e269c046856f109a032c040881d13ba120c31e8017041209d449d83bb01f9032e42689e3000e1f3c723830d016a00ac0b584550c4a16c4797408d93c6002400389d90b8e173432a82a3008e23c44f080f702622d8c3b38bdf09362cd40c58f2f0f4a0a0c46d818f1245021e00482a3008e12242dd8403000e276447888110d1e278c4f080f70ece20ac3128f2f0c5a18ac5b28f0913ba248c2548703134e08c4656856b09362cd446183370f4a17da004c4890012129425489dd013e1aec5b286e913c227943d089d5109a0a4c4234009891200244ee809f010e2d944f04087802a12244d3800913ba1aec67f893b073a00244ee86bb134e122400a8cff13ca24ec408837300e500264d380470962243c004808d12760dcc0f580870e9203da046c1b7000e27642fa8047091200543a788f1069a1cbc0438375124600f45c184c508aa15ac28a89e10cf6278c07c808d13b6104c0b584df1e5e076c02c80e4811b07c46a040878e9e021c4ed80730d6a0efc18b81cf03de2d143af86cf1372214c3b18eda810f07c40e68317157e3a4a004c4af134e1d3c71a80871276008c0048375015231c2004c489095e1cbc00389d90bea002471a8923007a13142b589e1011a02440c0817f01d63b0c412408d800e38d402f8b2d0ce62792004c72f1c6a001c4ec85f5077e02341ba8923007a2e0c262856b13c2214c065800914e6017c4ed84611371032e0e78313180e0244164817f02ea10da046c3bf1c6a001c575831700be02a40e78b2d1246301c0c3817b1965021e1b98b9f011901ce4f189db0e463792023c489002a011c25884af0df212a437b89a700e62e64043893b06e6085c735808d93b61c8c35a808d1bca278a046c3bf15d60c5c02f81cf168a26e2043c9a703fe0054190822f044e008c3978015069a057c00389d90bea100c04689230ac600f404382c9098a0aac1668bd5054a15744f0880b1b661d5a046c00713b20dd40d180df147a047c4ed8601137217a472e86a1171e27844f187630aba214c3fe4073800e27644d381ff08060a8c10d82bb04420b0449d8023069a01cc4c082f7152a0ca41ed80c3010e248c1ba80a9022e02440d48138810f1cbc2fa8bb10ac600f414084c50abe15ac038407387620e3c0468319063a0dd40e78bb11245011e0ff848913ba027c31e401592de01cc0ff80870912005402389dd010218f2023c367096212bc11182251d7e00d44cd4015810e1224039896f13c2005410e8f2713b9005600389e1010e01cc3a7896f008e278c3b380150459011e00381d3077e073c0e3875f03f23a6c0238ecd1a8d021e4b78087016300944f2404786ce2b3453f843101d2011a043c9dd12de01cc0ff8087145e27841b3800701962a344f287a1109a139434589d4810f021c04fc9dd01021c444f040878e0e01cc4b78b3b043a0074112893b13c21cbc39289a713b6053c073897914fd02064ee870b0e32048c4ed407384e225ba02cc13711e21ad455a8d1508aa11644ab81dd1a660bec491880f018a02045de402b93b6277c6958ab4804b1c0c0128845000e20444f180250d3e00ac4ab80730c8e3b0402c40739022278c012869f139219541f58a7f1b96030c00a8b4f13710096408800713c60094112821d103a26044ec802b12ae01641f5801510323b0c4dc89df1b72278202cc00713c626545438dc51e5e1d8c40c89df08261d9c00789e10f7a242461f8731089e07e460e8a70804b20744c0802513c21ef440884e51c8e278c4ca89db073207b2012c81d130201644ca88111c1600944f14059800e01640d88c1480b320744c0800708061f6c02c8f05010e206403940879dea12b43824073903a260400389d9010e255c20187db11e2016478283cf00e6248c701836b139200ec19d80c312ba06dc59e84890b860eb4408823113c501ce00389d9010e255c3ed81991d1a101c49d83911cfa3e040e7875e80b3001c4ec808712ae23c43d087cd0f9e0fd43e88ec11b7e24ec4918cf91d1a0e5444f40078d02279408880590b32065c003899513c21a0402589e51096207440c898113be0e6403989c913de177c416876f1baa2a1c0ce88af013e066c20383cf07aa211c0a687bd13ba1aec38c8a62813f27843408007132a01640398dd50b32279440e8981150e212c40c89df00960e644e485df105a1dbc0ce88970c4a27bc0cb867f02ca15045a78167029901ce00389950d022784058896f13ca20744c083991096012c0cb8a870c4a01cc1e783f5080e15ec6b7407393c2001c058896f0d0201644ca89e510962d6c491809f134e20744c083990be620b43b1814513b601cc043895714fa10fc70287c5127637245d881ff1dd105164f280070d021b144ca881d103226046958dc48163001c4ca834b00b223c44f2881113c637546ae815113020e641e882f71bea31fc1c5816f01ca020c532409f8b0627944258007132a180c6ae824f1d4a260202cc0d3048e27945d489b900b22794408815713b6278c425809f134e065c00389950cfe23c41cc8a871b8a02c43b1851f079e0f44423896f0f6e38140e189df1276248c3b781450425055e4f189b900b227944258197000e265433f88f10d8a12dc4c08399150e37140588413079e322202cc007132a)))) (q (q (q (ReplayFast.packedGroup 6 0x13ec00341578a06001a06dc017095e15ca001c00301b505461c982da822b1df408a407b80d201ea0a7c72107810536413824882130dcc08441458e6e112a09cc29f1a1101fe304807e826f1cbc2b141318e5e333a096c36b0329048e1b5867082231d0c16e40af8e2a0912010c0210851007e00f81e0814f02bc053410d8e6e129a080c73b0e5903e639d840881ef17fc14840eb86ce266a073c7bf1981034e1b4825881970dc462d40b18e661c6a057c73b07ed027e1b98f0680231ccc008409b95320a72047c623000d02360e08160811720043fe82df10b9021e2d884551ced020e0f58f64810333c41f38a7f073501ce02f85bf090216da02cc20b17a215b42a187b0809715f427540378a4e303c176402b8f62043447240259036001a00ec5311219005619d8df11b5100266de80fe800f001c4ec8009132a23c44f2808b12ae00ac4ed8e7313c6012c01b802513ba1c0c5438c271b8a3cbc3158763002a02dc05c801d12462e2c061819918f220643838dd1079e0f4c1ea89df01ca0cfc08986bb03fe1eb43754015800e39cc4ec89e30012265404589570056276c4f28037004a27743818a871e5e189400a862b184e012c478894f0b7224ec23d8475026e269c02c892306d63a9c2744059833231e4165803d1ba20f5472a838c806f1c0c4b78e7313c6012c00389d9001226544788399105a00dc28f8a86808f17fc563403785ee0f446fa83890716101c202827b01060642015ce7313c61b144f2802b105a2064209402b8012265473989e307321c0a00ec009132a001c4ec8093016e248c2fc8d58801300240694015800e27642fa803b1932269a004c5d31ce6005404f80b1000e00244f18015013e00744f087071392276404680cb0056003c56489b88057005404f801d13c2001c4f1874f0e0e276c0b5872516523cbc49d839106e609940f1884d13c900560038009007627243a7830108062764478801513b639cc4f1804b02d62ca46dd805906463cbc3168391039e06d40058f67081a25bc17b869d065206e401540158d0200544b789e51c1607fc01289dd07d60d9c0048007151a28bc3d089e1073a13940478036802b1a043628007001200ec4e4830113b223c40258323002a08bc536898105ee309c009869d020222840f3802b0d862dc413183e1038a082c58b89dc8057309c00980e505ee0eb40394015800e276402583230642002401d89c911e224ec00a89a7003210340158b71096e260417b869d00e500ae40683e10652003c10489dc802b24ec02580150056011c04082f70e0502060038009007627644e4865900960c8c190840311e21a7403989810102248c2d7840d146e123c67180ae81030ec4413800706ea187418c89b91e5e1afa039c659184e004c20f4047800e27641918009139223c440683e10b2616541d68205008e18744c08c2700260392023c00700960c8401d89c913b2248c2068a37007a338c63e8c69039500ae190800905f2080436181c50652203c1318072802b24ec003804b0642002401d89c90602073c023802b040206fc194880f002a01ce20683e10c3a2602015c0590d8a23c401581e5075a227202cc76f1475011e19082f713020ec4673831d1246103476c402b839e001c4ec804b064623c434e8a5d13ba00ac3b18767187e2782015c659105620b43168287083d00560038009139227644f282f70d3a24ec025832111e21a2440789dd07c2165400a8391036a248c2068a37007a0ca463e8201040a0af200ac82d17be1d8c34a89e080271dbc6524009800e276447880150642002402c80870102004c4d38e7313c6012c4f28703109a0bdc01589dd0d761ebc52e8047073a24ec5ac8cff041228d43d6809b033e0ca41ed8655010a044c081823d04c207440e24047802a002402c8081002639cc4f1874f13ca1c0c01589dd0d76001c4ec8c27134e23c44ed841302d601cc5948dbb08be3cbc1b983a1008d00ae00389d9184e0bdc426804b134e1d3c3de844f061a1c144ed802b127607fc35a8dbb08be11647368329010a08fa009c081002a0c8402c874f000e00640098373073a039c4f183bf10a634a40d98a7a81cf209c00380e6802702043a78007002639cc4f180e7805605ac22a8625192a3cba009c68101020054190801912460d3c04380590e7a24ec00389d9104e004c4ee86bb16b208244f287a1013621344238c430caa2754797868505be3b1a009c32100262792040c05900120202065c707134e00fc39787231276276c1b982e716b902363838019134e1cbc391893b089a276a043c00713b217d42fc812c8103020404387bd13c9021e55e808080b3278402c801d013d01664f080591ce6001c4ec8009002a23c44f1804b0ece20ac4f286251e5e27547848bdf0b9e175c49185ff0186269c40e849b166a26043d287a705060bdc118818f064e05cc0894059800e27644f0801506420c0420188f11ce6278c02c804b0ece07fc41589e50c5a18ac5ef8a2f13ba004c10d89a712760b3c24d80ed00161e9415e8a9480b3001c4ec89e1001200543a789e30ece20ac3138bdf0722279402c89dd04fe3d7c5b287d3176a14dc49d844106e629ac01540598f9e1c12004c00913c9011e49d80e503aa0162004ce7300120fb42448015008e12a44ee809f0d762d9431e86e913c208243d082df109a) (ReplayFast.packedGroup 6 0xe62689fb0602038c6ce88f700ee16ec50189c713e2263c04a894905e631ec3598463184e0414001888d1bf2203c2d285a305fe027405140e380ee293c1548b5100ee23dc50189c7011227c44c789fb05e61f6c1738c271cba20ac0b5876301c6238409f8001036a07142e785d70c3203a43a1861b1c5a1f4209fc6b309120c2c37482b1136a286c3d840b782ca156a03bc0771899021e42b80010bfa191462380871a1e0f9c3318ae50956360c32081ef1ed1021e00086db06ce17f4322842d19b6014c00e8d8304022cca03bc0771b3a02dc2fe88f703ca280c11d8977131e27ec4a4813f010e100c17b86b3041231ec51a820d06522d6440783db0a86111c042807102da08dc00241e5816e041e2fe81670b6a041c2d8407780ee3132043cb670ee2021a03bc001016e17f4322816702ea10840f28a131b62160c19786a900c6154403b41e58bfa059c2d8845500c22be2083c175188e097c7b9808f00c22c840af81e4816f0c9462680b71b3a23dc4c78a0312ee27c40838949027e1acc17b8133184e31ec5ac8a3501da0af62a182bc816f02dc4c7800107320c942018987150e18947848258816f02dc4d042a9855227ea05bc001016e36c4031832f8322337205bc00106e60cca04fc001016e3c240c78191013d0c966268325065e0ce44d0433d800208a45214339800236741b38332865f0cbc19acdb100020da4199c06113f60004198cde514110cbe186832793420c964c7832385563712180c30100010c760bd82cd8aee109212dc0ef04b504c63b985671056146c098419983960b340cc431b95b223ba187c609073d03261058bd10652032424e430d861617fc2e78b5103890c2e25084a51a1e23a2053c7bd109607f42c180a706b23312103c4a117d5055639887c11d622aa422786150fa212b42aa8ead0d4e1abc3fe81550f3100c6018803d040e32a43774309834e215c2c186670c061aba10dc21b18ed0ad642b873d0b061df415a81eb034e05fc17282130d59042e42b817502160c240b987988613215c0ba810b03d60b9410943078e321c5c49b430590ae07b46878438856b1df415a425b96e2096a181c013064603b217dc62516d1022e739808a85f339cc69342f59ce61232179ce73114902ae73980aa82a339cc0a842ed9ce6105a170ce731e8d0b767398da085b739cc62742d99ce61d9216bce7309b50b467398d02859f39cc42e42cb9ce625d2164ce7312550b0e739879c857f39cc3cb40e38ef2038a106cbe5041a13ca15bc5bd0ad9021e3128086856b215c30d87fd0ffe15ec15a429f8c121cdc2c182b7057e394414f8299100a1f040d384e0800300947398a0f12c600046ae898e85831ce43b18d2b0f6a38fa15fc8570e6e0adc2c18c731ca10aee2c187371b190ade39b86090a162ff402287c1021a2f0c15ac2df0fa10ace2c187370ff901be739802500dd0aae0308d2a82230e1c0888a1084970384678824a85531c2c50142a78c06160c08586b10d2e2cca152c84b0f7a206439b860f0b060d6440287fd0f920a6457f86a6854705f4416429d82ea28920acc5e302b1076e0ed858716e508de0ea823685370e1c00c847e852f069c1f4843885272bc43c88b2c85230db44f5803f160d04861ba81a901660482144c475000d08a60ca82291c05030668780c0850f332c4fb8ab514090a161b48b9e813b02740e142838f6a391a015c545005509fe054831a836b09fc0ca81c4800716442c780e5047e230c1158a550005044e0da811284ff380c07081ff1696175a02ec17100b909f60bd87d884f7271c4eb89771412280c35d82779682263a13ac34b12ed09c60ba8cb480833484020425f82ea173a0ccc19904bd055e0ab853284cf12a46bc8b331449098e359870d09260f0a130c17f0fa1097e02087e284b71a7420f4259925a3b5c203414b934225dc496814b13ad095649683611341094e30b806b025109464d0835f129101ae10a806a849f062c02f424d80ce1742124c733095215ca050c16f04263a5c1728781014210ea0d1c25304aa1d0c01f41899d16017a081cbd102061bba0bec6cd0da61ae4143801e81bf037c0d1874d02fa06040c4424782ce2aca122c7ed141908f600288cc84633a3c6408338845b07dc1b48d88844b1f046b18aa90fa215ec5c488008443365c175421382de05cc02a420f834e1f02102c15f0fa1080616f82c3100507d63988d1e83db15ec0bd86ac83d7160c5bb41e79d2e1604329412b8256023a0f2c4511919078e590808e83c319e46248f1283bb0dac51e812c83b71cc423586dc83a715cc69280e901d5074623c846f1d2e1f5408741c7838e1702045c7c101163afa0e6ca891b8d07262bf8de8838f19e42398da7031629d42c5890908a6172c6d441c5830205843e8409d8c5202720e1c097004106fe4258cc4837337ec4a2872f136106de77c85d6836b1aec1538f2283671aec3d68a6683631d04370419f857a0f1a0cec737098d066e11184c683331f8428c87e2832f180c5998e430fa1065670182c1159904be0d581730d51000e3878002822b1cc408a4007825e001a0c9c505000d064631d8006831f18fc003412b8256001a0c5c4ff000d0606337800682ff1984003417b8cbe001a0bac65d000d05ce31c800682df18dc00341678c6a001a0b2c509000d0586336800682bf)) (q (ReplayFast.packedGroup 6 0x1aec023842f13ae177c59f882d05fa27e426e887b11b2088424a8c8f0b8605c432d805b18c6298c3788719005d011e50489a1073223e4138892d105a1d8c4fc8a8709ba011c4da80710e2e06cc089407187aa0632023c62504e205d439e86030b06173c35484a50292078c36e403180560014527402b80021f6c0028003005619fc1238167084202842d68a03136a24b44eb814b0e2e124c2a68949007a09cc26280310a7614e4618402b800200140018a03131e26844f8802b12ee261c17b871f078e24b42d58948805700044c789a1073227c447c854d12921c6454386250c5a03cc01589d7164e01845048b7f0606072c24b86570f5a30c2015c001131e1c64543862501e627c419083990b7615640308047125a096450489b507aa06cc03e4005800a313200ac00106ce30340f2810e800b263c47c8a03000600545068711195a00ac4bb82f700e2271c4fc88fb083a03b400289d70bbe03bc057c49d0659001600a898f14062834001802b00e2271c4fc88f9195a23ec07f80ed083a25dc17b871101121b1400289b501462524057819e8147283447c8a03080608bc0308e6f141209143f087af066d025e0008e971bf9001600088bf0e2223e425c81bb125a17cc064822b101e1af42338c9f000901c60008089048e059c21080a1003500ae00a8a0d131e280c6568711011223e4001802b138e27e447d80ff00e2025c25c801a812f000c00a802b138e02245018a0d0e22263c4fc88f9195a23ec07f807113ae177c217867f00c239bc12287df16260102038c001138e0d9c47c8a03014609c44da892d1c1200b44a48e010b8200f40e7843d047229a41018097000900b6000836704e238240ba80a303ee253c5a8822d1ed2370405e8aef02de377c047402b8112091c083801b80c22e7200ac001131e23e450180030d8a1f6c1ce8949002a25dc17b802d138e00ac03889d7085e006c52e89b5056a2822038c94904120bdc38c87db11f2100c08589b5004617bc51a83af07b20f6c0618077125a01c45d84077800206bc1ba8605023d01c609b80c5007a0a0403881030a8614ec262402b938e082417b871911f227c404a82f3078e20bc41583d907b60e8c1d0807709a2146428e86850b4600ac4c84077860618f415e8a8c805b00041ce87db03ba280c4a4897704120bdc47c89f1078e0f641ed83af005a275c01d80cf05a61a22016ca0312921c644f889770412100c03b8047125a26d403a815b026e00f41408e5500e100560008003073a25243ed898f14061b1404e80e5002a00b436d804b13ae10bc4da8cf5021e05bc2d040e58002271c1b388f9012a0bcc417882b07220e8c1d08dad062e280404981cf0b52169428e823510120394268864f05d502760e3809d0325079623e80530f0a01fc0f041b188f22ac400081f7036107860008b5f171500b6025802c83bb000442b816700c207243cc81b5149607c423e8c0300523a5c17282a104d207742bd87d102fe38c20eec857199a09f435341b5839206d43cc81dd011b000423e84750db202320eec00102ce1b942dc853d00be16040c58cde839300040b381ad077a02e40ae85b91b8e0a220dac0010f322e2a025c00110ae0d9c02881ad02e6336c0f68d0e805b00041ce81b5008a018439e86db10ae1e6408781eb005a05bc23c82df009614cc2a787d8838f000436d8367181a059c3cc810f08fa292c090c533049e16e208ec00106ce28f40908799021e1b74239811c81c71cf40da8613008a072400081b5008a1cf41b38e97021e1f5423784f11c26038c36e41b580020d9c39e81e0832700041b38c0d0f32043c23e819116f6162a0b6c307135a1cbc4a0413980022b3c12581e8802b00041ce817506ce09c436d80151c0238242e081f904260f2c0878b7d0316023a096c3170001005e0008051032a33f4114812d05aa07140af86e5002e37642c3808e826700041b3839d0e7a077451e80450b8211bc25082070cf21b7427581931d2e038e3fa8038814317f40ba810702ce29d42da85cf049a120a04ec001073a01dc1b38c0d0f32043c23e81910b72292c0e3408d80be172203bc00106ea18046c04047800211ec64c8047065e0bec29e4003989a000c193405986462682001cc4d13f60c0402c8003140623e44eb898f12ee1acc38582f7101e293415b820b075a227471e82ab14a501664fd8a030e1600041b38de500c22822026c1390425000e4fd8003189a01344c380771406271c4c789a112ee1acc385839905ee1fec69f8a4d16520e241c5808d152901364fd804d0cfe000c03b8a03138e23e44c789770d661c2c04e8d2b0ee21ddc5068d3f02ea0164099899d136a2664496803f168a02840b689488143000442b8d2b06e60b9c0eb80a117f6038a0b6c1d50de608f46b34133800205d442b81af06ea181405086aa80b300040ba8d2b10ae180c2c18309054e1abc071842b014101364fd800300ee280c4e3808913e223e44c789770d661c2c72e87db184e04cc17b8a4d009a0394106880f11ca01641154003989a27ec0018a0282cb284c6ce8db116a20c240cb4003800619fc03b870b11ee271c4c782ab013904fe00086db10ae0d9c14b80e2813b1acc38584630139038e3b18d2b0c36200a051c0010c06311c10f825e813b1c2c3598a4d105620b473b83a306f6116c07285710441) (ReplayFast.packedGroup 6 0x11c00780b500c234ac47a8403105a20ac0028391028e0e8403889fb1412275c4bb852315f236ec736851b03aa19a2038c00116ae01c2023c00100c234ac41683911bda011a03bc00108060184695800f02d620b43128391028e3c2402380b5000a01c44fd89b50a462824496897715f236ec35a82f708aa146c22c880f0b7208fc0498085177901c600080b506ce3d9c6d681cf012601c46dd89ab127e29a44934071935e24a45348942800b34ac47a816b105a051c4c489850d6a248400240478002003c01f806100060dcc39c82e704ba073c4fd89b518ae2822022c00104ca0cac5a880630f8e014c27e8761051e09bc521804680871ed439c82e71c7e1dfc4008c1d186d00be0008739042100864da894914d224b2008c00106ea18140d78ba100ed003e0128011005e009400080210ec6004425c8003001e018415f82db02a6010c00c8a0b105a0e444158a81028e011412480890cfe263c4eb89491412283421789c712ee0e843958b130c5e0bdc07680ef03b20662022c1cd0001010e00082bf02a61ccc16d876306ce14d40cd810f05ba307c41683911b5a0a2c7c580451cf203aa007c0210022000c0078061057d008600080a700c2010c0088003004201c439981531da61b7c23c846f03f207c402a80ad000e024412480f100ca29dc5a6407193f601c44eb8a09138e25dc35a827680e3000c14e805a80430004001836700e20004001801100c2029c05883671a5605ac4838147018602fc1d0802113f62524504842f138e053c17f8c1a804327dc4e189d3140a0a1c60d8df905fe0082061c73b00f902c614e8088814f0184001800f002202243048167091501c639981d11da5010e0018061008600043998ed315721b7a021c0010032000c1ba80c1002234ac4158625063a0222013c1611945004600080030e6e009c2c18071002220643de884b03fa029c1ac82670566201408082a50f9206fc14c8d5507f205e457f8af48023037400080270b0601c400880430006031430780cf0ec6030c3cc80b1035602cc0b9882d072205746e38006819f00045f480b303561df43b183fb000604bc0b9817f02f61ac43f9826b17a634e2062c0710006033c001802700e2010c062873701ca030c073cc4900010396013860f000601c402180c50b061cdc061867900aa04bc0bf817b0f823aac3e840c58b061cdc3da8257186e0aec6a28da28087009c0018737018a018406e80010b06183c09a837700860b8c278852f058503160138003018a03760388003019f0044013829d0295031600085830e6e183c1bb80430ff238a408684a3018a02a408c40c58f823a7c3e84011800201c4013858300061cdc06280cf008a037408a8c490cf200442218d3500aa1434071c21302fe04aa06ec071064d033e000800300e2009c2c187370c1e0dac221819b00ca06946df80dd176e046c35480a90c4a128c0588c3702d50316000821d06d20672038c0010006009c03880190b06033c0a980450022038c3b1882b0c4a000439b8c490cf201540d6807910ae031406681ed0f821f4416f81bc81c7000439b8c490cf2015474b87d5035a347c61f81f10626049c109815c819f0004001802700e2006442b80c500c201e4695816b105a18941c880c9008a033439b87c11a3e2f0c16882df05ca01543e8852f1cf1033642b81a702fe2bd2064c0010ef6083c4e840c580020a7c1328d2280e3009c00180710002215c07c829f028a0d9c09d81550cf2050a038c85701f20a7c0388d2b105a0e44000873706ce066c0a28487062e03ac5e980e6817f00044c48933130a1c946f24027804a009a019c0010f7a0d9c55584e51d2206143dd8bcc804f000c01380c5006602fc3b180cd064d00ce06280270066000c39b84a90e0207fc0a883c9131d03160138003001e0c9a019c027059e000c01980c5017e1d8c0648643019b2dcc22a8f4a81931cdc3da8afb186e2aa43ff87fd05d215fc14682c6818b00cc01382cf00061cdc2548c390c8602fc50e87630572187a019c027059e000c0078033018734ac050ced1131d00ce00087370f6a2bec66c8c371552088c2518ec900be133c26485b6804f00040018737004e00cc14d80a1131e030c4eb89f11592271a061c9f113f625dc4e380ab085e22da050c001004e000c01980190e6e12a461c805b17c6054c56586790e0234942b98e970c961f9c3f5829280b70bcc0b5403380b6028401980e2814300040a2805b0c261cdc1b3819b00fa011408686a280fb1b54000407180021cdc1b3819b186e34d422184a3006b00d4075405b80021cdc1b3819b09523bbc0008acb03a5009e0008003001e009c00c835d1502263c49689d700b6033417b8a3719c627c44fd83db184e3c840b58d2b141218ac41686b500260e1407687570eb214fc0e5405b800625dc013c001001e1cdc01383911d2e20b42bf87631a561ed421340278002051439b83670336003c36a8f671a6a009c14a8038808f00041b4806a8007009400140319e1e0002005c1f3000100161808985149a002a001cc4d000a000c017c06105ad00ae00087070e321c442a58944800700040028003005600c450188f9131e26844e3802f12ee261c17b83c712922b1450486bb05ee0e643fd8a5d1b8a0e242c78a9509ba0704175402f93420e644e388f9140619fc19080611412))) (q (q (ReplayFast.packedGroup 6 0x25dc4eb89fb0926309c17b86b30dda203c526845f041619a2019cb470005005e00080070076000c1a0801714060ce40c9842f05e6271c03080571811005e4f88001073a0c8400380030682280c4fd898f13ae1acc3858c27149a00cc00b892d085e0bcc4e38f4b1bf2070c5a1403380020c0447c822f080603d40068365136a22cc22f80ec802f0004031819104a60004031819105ce1d0c23b85b90b62005c18a83110346135410a805f004f062c22940178002018c0c884770b7206240c58b5108a6127c0758d0f0baa1f42008cbe902ad003e0008b5707220aac41640078006004406380110006001c5a3400992e20d3c492400793e20004003839d002200646d880f5001e263c613830111ee280c4fd82f312ee26644e386b3149a34fc2d484630011003e000839d00060d040078db10665003e2ff800e802724b41b189488023000400880030682004c19c809d1c1204cc2e08619002e00a416f803907220bcc417401782c22f1a009c00100220cf40ca8e0301c233f41148027038a07fc0b685d7091201840098f690f16005a008c001073a004419a401393ea004c515402980023204075401180020c2c1ce8b51061a07142eb80e90fa215e4008805a802702ac0b540118f7202da003c0010006001c0088c0b00320ffa008c00105361764001800f00ea36bc699852d00c5003e00083410e86018c2bf847701ee32542db862516320622003c00f000e000c00980111259004e1b185f91279004619e8094801f000403a847f01c233f4615855515cd001e00085d90e860c2c08880630afe11dc2734003804a000c62640058102071402c4003804a00a400880a100020014007800700061cc41a4804701ce00443b18cfb16e63e840198035130e23e44c78a09138e26844bb801307321db417b8b39071627e40828168806b1cc40738213187e2dcc112817f01c6023c02a847305f100ce167895305dd00a60088c6e800f0184003801105ad001e0008003000a003c39880e7008e242402a80b9031e16e423a800703e2371c6eb8c3e800f001c0488049011e352433b818509650046012801080432b440fb82f0802300840198763000a003c416839100fa06e447c800f006600a401a802100ca1d8c4158625000a0184416839100fa008c045806f131e0e840a3867f080628244a489b5138e25dc20e88fb05ee04140768899028200f44968077035e05d43028010811717644ce8351035e05d4008c0110d5226ec047407d9bfa0002037c033141901b600087351d3901960008763006a00a40198003000a0d9c29a8993042620b41c88dad00de0c5c05e8e090dae018416d82dd1b4e023c7c5844514fd008647c8001006600a40078005000633ec0dc802100ca20ac416814700c2100c4c783a1141a0e4401180350cfe25244da8a09138e25dc31785ef083a0bdc08280ed1132050401e892d00da01de217825b13ad00f601e846901f632a43d281fa80db00040ba83750c0a037c096831900da07c405440658066385a010c001001e00140018cfb006a0d9c0308065105a20ac1c886251b5a0c5c04981cf004201be0008367062e07c40fc80c1016a1a9414586d902be350a032c0331cdd00a60008033004a003c0028003162e00a43b1882b105a00d40b38421150219fc2cc898f074201da014c001006a059c21080050006003c0198b17004a2a040e4867f0b322e2c014806500de292c415882d08fa015413c807786f62a944968949026226d2014c0010b7216d436c802880df00cc0128e1680cb00040b3805f011a362c53a853d06260c540c585e519bd00d603780338002000c002800f0e6202fc1a48035000201ec398884d0aca00cc03240358002001400780030e6202fc1a4807b0046011c01a882b105a18941c882f310ae01dc03e83510162185406681f50f3206b4355865513ae10bc3a8407d80f61cc40ba80db00fa031404780070f3101de03b80a6806b02fc001800f000a011c39887630dba11547d080c51e96000401a87310dba3e841a4807b1596074c06d81db1846022c17c8181011d00d6000873101ce0d9c0ac80010e621b747d08349019e035401a8dad017a023c6a480d7030a03aa01ac0010e621b7474b8b0508e6109c3df80350f81035600083671596035411840cf80020d9c03d80230e6204740608acb0c21031639886dd01ce215c0fa817f034e038c33e805480f700043988e9c80cb089c032807b02c60ee205fc003001e001400089091d2e1cc407380550172371c58b81b5031e16e418c85b508ea0dd4003861701222b2c2e581d2808f1cc4073860718ba0a0a002c02500c2011c16b804700c200140078cbe816b00041b380c105aa154c0bd808f1ee60c6202cc00106ce0cec53f85d707d22d4a002c599008e01840078d93120e100c00283a11a5623d441580590cfe0dec28d8f7a80e3018c00040598112011e4c78059008e01840078071016a0212058c00110ae0dd404c81af05be0b940f684350fa2060c0bf81170c4202cc4bf40a780020d9c36d862102fe05ec67b408593322be203ec85701b601242c085250d5a069c68f4077800205d442b83670db61ab40d387c100ee08c466d815f1b3101de76681b680e3000c39c807d0002000c39c8373008e0184695800f105a0e4402d88570482274407e803f034e106434c404780ee) (ReplayFast.packedGroup 6 0x212005c00f0cfe002400380050006263c00589d70272031a005c9c719962b642c685df189a280c4a489fb141a27e413187090d6631ec3b8823314c601043f24009800e000c00980030682001c0048023001e00040d78dda80130d1c0004007800600245a380010016001c117800d00da004400a8c4c80230044626401586020d440028d9313ae27ec21789c7136a266450684e30ee2373c1514011800200340058007001e18140088735004100460008301001a002c11780051b26263c4fd89c7133228343b8882d16ce0e8c317817c80170044004cc4d000200240028007050a030c6c980610109002600080071d820fa41958ee1050a003c002800306821304005804500d6392c16c8f8b06320abc1c881cf105a0b82003c003000e31345a38005000e005400c80091b6e006c1a8831b1406263c4bb89d7085e271c4da8a0d09c61a6c6e7841d195a03b406880ae80370014001800f000e005400c80091b6e0d0400d898f12ee271c5068e6f141220b458683a3074218bc051401b800218140fb81af012e1e1437285270a5a11cc354827f166609b4041401980020054003822f000a000c4c78b47138e00344da8c4d13f21c4c1808a1313fe27cc47d84610ee20a8a00ac0070023003c001800b168d001e6268001000e004457b8e97072206c4002801a800f001c008802d001d001e000801115ee3a5c1de800f000a0c3c00a80070bfa2e72008c00f045e00144c78011125a00644e385f3003a275c62683010b1a284c2718a0313f6283438486b3055a29346fc801e803b2d440148067032e313468289c6803300040028063001e19040018341181a014c03f8745002200fc06981290bfa006a008c001001a04e40f989d7138e280c4fd89b504c62832007c0050111002600087411d39001e23e801d03c100160018007000a0042003c007000a031c00140078002009c002800700060d0439c82e70012215c0078047003200fc0eb8805100e1f0401982650a62069c30a8cd6803301ec1608bcb0191003e000885705ce1ce400680d906f2090474b858117ba26fc3e081870c410026003807b00060d040078027000a0064626802f0012185c01880390c4e05ac4158763008500c60008071032204a2017c005004e001c03d8019189a000c1a0802f0c2200d4695803113f500d600082e70e72010c5f480b3035224d408d8d691de100be003807b189a00bc6958001179637b200cc001000e01ec013800500060d0400c80350c2600ec3da80368077000c0028009008e00e4313816a806f1ce401b803b094630da01dc00105ce1ce43bf8e97001e2ebc66c84d30486200418f80ad17d100de00082e70e721dfc74b807b1e32086c171810d18ba1f4402a81a114f600dc25182c7090a1fc4278403789da13bc3f88124806b0004007826500c600042bf847703220482013c0050006031c000800700060d0439c807b05ce00d4013885700f200fc0eb821b04ba20144038b330f6a1f04168809b17f5009e0018035000e0d040078739007600fc78c821b004e186401e87d1017600da01ec4b1038a173a01bc1c51659009e024800104ca0b9c03d873900c600f401b87d10df238d423880268093000413282e700f61ce403180370df207142eb4037800200f448a880100be01cc29480370b7100f63df8575100100ee0028035000e0d740008003187212a4023807b007a34d401d818302ee221c1c8814c807b00f4596404785960d3c164403d895205840c0803b8f822b5201ac001000e01ec006809f00c227ec1768031941226d44cc8c58801f000410b8d1c800b001c001800506821bd41284005800e000c1a080051dbe00d2002c0070006001476f8c4d0026051400780cf1611003e0008b5707223a5c416890900c20bd2002c0070006003c4c7801301c20012007c7391dde0b9c14840078006001c007801184ea2682007c00700060944003800304aa000401d8011045e003c3ed8003068203d409180311b62280c1a8867f13ae27ec4da842f138e124c34d86b3162a298c158805c807700040018007001e032c12a40118002000c003800f03e60952007c003000e0944626800f000e293a007c001000e000c2a6800f04a9001e62680110006031c008800700060d0401ac01300021b6c42b81af106e005c356816f04263a5c1728098802f05ec13040118022000c00b8b468067000474b89cf13a210641628d7a802f00040088033000e215c0018341003203641bc8241077a3a5c0b785810c4205fc2008edd17d209ea008c001073a001c173813f140627ec359870b006a271c0088b0b1369004600080030682001c691804d0002001c173839d027e012c36d801700060d0400840358002000c1a0803505ce215c14b81670212018c182869300060d043858e7714a611540e785b903463dcc10c8205011d00460008a0313f61c2c09e845500220cc200bc04b002d00d600082e7035e0904182816f1d2d00ce0018033018e00cc00380030272004a019c00700060d040198035168d00e64b5834f123d00d60008605035e0de41208035030e100474b858103be335a01ac00103ce0902019c001073a0b9c003885700060d04043813f052e05945a88197140627ec4cc8dea802f000474b88bb00a9001e0018017018e000400b8007073a00cc00c8db1136a23dc501898f13e2)) (q (ReplayFast.packedGroup 2 0x340b7817b02be023a006cf7316fa0292004c00b0012001c002800f0272280c47c898f1292275c4e38a0d0056107403088f914061fb45048ca112aa1aec17540018002043c02786a48017001c0018013000e000c06380030682001c005800f000a332c00480c100d231344fd8a0d16ce005c0308625059a) (ReplayFast.packedGroup 1 0x35740128001000a31ba000c003000e004c0038003018e3134005800100a2001c00183410012030416a800f035e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2388822 : (runProg 6 (evenMask 217) (s2388822,get4 s2388822 0) p2388822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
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
  intro h45 h58 h59 h60 h63 h64 h125 h188
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2388822 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2908,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z900,Z4156,Z900,Z900⟩,Z1586,Z2253⟩,⟨⟨(R u1 Z377 1),Z3385,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1069 6),Z1742,Z2437⟩,⟨⟨Z555,(R Z3962 u45 45),Z555,Z555⟩,Z1269,Z1884,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z727 71),(R Z4081 u45 45),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1427 u124 124),Z2051,Z2783⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u125 (R u121 Z3149 121) 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z937,Z1625,(R u125 Z2322 125)⟩,⟨⟨Z440,Z3495,Z440,Z440⟩,Z1105,Z1774,Z2478⟩,⟨⟨Z579,Z4022,Z579,Z579⟩,Z1322,(R u70 Z1935 70),Z2660⟩,⟨⟨Z768,(R Z4101 u63 63),Z768,Z768⟩,Z1490,Z2135,Z2806⟩⟩,⟨⟨⟨Z163,(R u125 Z3251 125),Z163,Z163⟩,Z979,(R u1 Z1647 1),Z2366⟩,⟨⟨Z473,Z3641,Z473,Z473⟩,(R u71 Z1153 71),(R Z1820 u164 164),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z648 6),Z4042,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1375,(R u7 Z1976 7),Z2689⟩,⟨⟨(R u1 Z804 1),Z4118,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1522,(R (R Z2193 u59 59) u171 171),Z2839⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3317,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1009,Z1707,Z2412⟩,⟨⟨Z510,Z3820,Z510,Z510⟩,Z1200,Z1841,(R Z2590 u113 113)⟩,⟨⟨(R u7 Z688 7),Z4061,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u60 Z1394 60),Z2017,(R Z2749 u113 113)⟩,⟨⟨Z866,(R Z4136 u45 45),Z866,Z866⟩,Z1562,Z2228,(R (R Z2881 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2926 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,(R Z4161 u63 63),Z907,Z907⟩,(R (R Z1612 u64 64) u160 160),Z2260⟩,⟨⟨(R Z391 u137 137),Z3412,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1076 6),Z1746,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z562,Z3991,Z562,Z562⟩,(R (R Z1292 u58 58) u154 154),Z1892,Z2648⟩,⟨⟨Z735,Z4085,Z735,Z735⟩,(R (R Z1450 u61 61) u157 157),Z2061,Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3178,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z947,Z1629,Z2342⟩,⟨⟨Z450,Z3522,Z450,Z450⟩,(R u7 Z1118 7),Z1780,Z2483⟩,⟨⟨Z609,Z4027,Z609,Z609⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1946 70),(R u60 Z2664 60)⟩,⟨⟨Z777,Z4105,Z777,Z777⟩,Z1497,(R (R Z2143 u58 58) u170 170),Z2812⟩⟩,⟨⟨⟨Z190,Z3294,Z190,Z190⟩,Z984,(R u1 Z1656 1),Z2371⟩,⟨⟨Z480,Z3689,Z480,Z480⟩,Z1163,Z1826,Z2548⟩,⟨⟨(R u70 Z661 70),(R Z4047 u63 63),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1381,(R u71 Z1991 71),(R Z2697 u124 124)⟩,⟨⟨(R u65 Z824 65),(R Z4123 u45 45),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1530,Z2203,Z2845⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3321,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1031,Z1718,Z2416⟩,⟨⟨Z519,Z3866,Z519,Z519⟩,Z1210,Z1847,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z697 7),Z4065,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1403,Z2025,Z2758⟩,⟨⟨Z872,Z4141,Z872,Z872⟩,Z1566,Z2234,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u125 (R u121 Z3132 121) 125),(R u65 Z27 65),(R u65 Z27 65)⟩,Z924,Z1616,(R Z2270 u124 124)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3441,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1091 70),Z1752,Z2467⟩,⟨⟨Z566,(R Z4013 u63 63),Z566,Z566⟩,Z1307,Z1905,(R u60 Z2652 60)⟩,⟨⟨Z749,Z4091,Z749,Z749⟩,Z1481,(R u57 Z2074 57),Z2794⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z957,Z1634,Z2348⟩,⟨⟨Z457,Z3550,Z457,Z457⟩,(R u7 Z1129 7),Z1789,Z2487⟩,⟨⟨Z618,Z4033,Z618,Z618⟩,Z1354,(R u70 Z1951 70),Z2674⟩,⟨⟨Z786,Z4109,Z786,Z786⟩,Z1508,(R (R Z2164 u105 105) u122 122),(R Z2830 u63 63)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3304,(R u70 Z278 70),(R u70 Z278 70)⟩,Z995,(R u65 Z1679 65),Z2380⟩,⟨⟨Z493,Z3697,Z493,Z493⟩,Z1181,Z1831,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u70 Z670 70),Z4051,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1386,(R u71 Z1999 71),Z2704⟩,⟨⟨Z846,Z4127,Z846,Z846⟩,Z1535,(R (R Z2219 u105 105) u123 123),Z2853⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3372,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1053 u69 69),Z1724,Z2425⟩,⟨⟨Z525,(R Z3921 u45 45),Z525,Z525⟩,(R u57 Z1223 57),Z1851,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z704 7),Z4069,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1409,Z2035,Z2764⟩,⟨⟨Z880,(R Z4146 u63 63),Z880,Z880⟩,Z1572,Z2238,Z2899⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 (R u121 Z3142 121) 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z929,Z1620,(R Z2275 u124 124)⟩,⟨⟨Z431,Z3472,Z431,Z431⟩,(R u70 Z1099 70),Z1768,Z2472⟩,⟨⟨Z575,Z4017,Z575,Z575⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1921 6),(R u60 Z2656 60)⟩,⟨⟨Z758,Z4095,Z758,Z758⟩,Z1485,Z2117,Z2801⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3210 u122 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z975 u148 148),Z1638,Z2359⟩,⟨⟨Z466,Z3610,Z466,Z466⟩,(R u71 Z1146 71),Z1799,(R u57 Z2497 57)⟩,⟨⟨(R Z630 u69 69),Z4038,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1967 7),Z2680⟩,⟨⟨(R u1 Z795 1),(R Z4114 u45 45),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1513,(R (R Z2168 u105 105) u122 122),Z2835⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3311 u124 124),(R u7 Z296 7),(R u7 Z296 7)⟩,Z1001,Z1696,Z2389⟩,⟨⟨Z503,Z3750,Z503,Z503⟩,Z1191,Z1836,Z2583⟩,⟨⟨(R u70 Z677 70),Z4055,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u60 Z1390 60),(R u71 Z2004 71),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z856,(R Z4132 u45 45),Z856,Z856⟩,Z1545,Z2223,Z2858⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3378,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1057,Z1731,Z2431⟩,⟨⟨(R Z551 u140 140),(R Z3937 u63 63),(R Z551 u140 140),(R Z551 u140 140)⟩,(R u57 Z1231 57),Z1879,Z2639⟩,⟨⟨(R u71 Z720 71),Z4077,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1418,Z2043,Z2771⟩,⟨⟨Z889,Z4151,Z889,Z889⟩,Z1581,(R u60 Z2242 60),Z2903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2909,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z902,(R Z4157 u63 63),Z902,Z902⟩,Z1587,Z2254⟩,⟨⟨(R u1 Z379 1),Z3386,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1071 6),Z1743,Z2450⟩,⟨⟨Z557,Z3967,Z557,Z557⟩,Z1274,Z1886,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z729 71),Z4082,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1428,Z2054,Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u125 (R u121 Z3150 121) 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z939,Z1626,(R Z2324 u105 105)⟩,⟨⟨Z442,Z3498,Z442,Z442⟩,Z1110,Z1775,Z2479⟩,⟨⟨(R (R Z602 u5 5) u45 45),(R Z4023 u45 45),(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1339,(R u70 Z1938 70),(R u60 Z2661 60)⟩,⟨⟨Z771,Z4102,Z771,Z771⟩,Z1491,(R (R Z2138 u58 58) u170 170),Z2807⟩⟩,⟨⟨⟨Z187,(R u125 Z3252 125),Z187,Z187⟩,Z980,(R u1 Z1649 1),Z2367⟩,⟨⟨Z474,Z3642,Z474,Z474⟩,(R u71 Z1155 71),(R Z1823 u164 164),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z650 6),Z4043,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1378,(R u7 Z1977 7),Z2692⟩,⟨⟨(R u1 Z811 1),Z4119,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1525,(R (R Z2194 u59 59) u171 171),Z2840⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3318,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1022,Z1710,Z2413⟩,⟨⟨Z512,Z3823,Z512,Z512⟩,Z1202,Z1842,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 Z691 7),(R Z4062 u63 63),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u60 Z1395 60),Z2019,Z2753⟩,⟨⟨Z868,(R Z4138 u45 45),Z868,Z868⟩,Z1563,(R u60 Z2229 60),(R (R Z2884 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2927 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z913,Z4163,Z913,Z913⟩,(R (R Z1613 u64 64) u160 160),Z2262⟩,⟨⟨(R u65 Z396 65),Z3415,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1077 6),Z1748,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z563,Z3993,Z563,Z563⟩,(R (R Z1293 u58 58) u154 154),(R Z1900 u69 69),(R u60 Z2649 60)⟩,⟨⟨Z739,Z4086,Z739,Z739⟩,(R (R Z1451 u61 61) u157 157),Z2063,Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z949,Z1630,Z2343⟩,⟨⟨Z451,Z3524,Z451,Z451⟩,(R u7 Z1120 7),Z1783,Z2484⟩,⟨⟨Z610,Z4030,Z610,Z610⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1947 70),(R u60 Z2665 60)⟩,⟨⟨Z778,Z4106,Z778,Z778⟩,Z1499,Z2154,Z2813⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3298,(R u6 Z262 6),(R u6 Z262 6)⟩,Z985,(R Z1661 u161 161),Z2372⟩,⟨⟨Z481,Z3690,Z481,Z481⟩,Z1168,Z1827,Z2560⟩,⟨⟨(R u70 Z664 70),Z4048,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u60 Z1382 60),(R u71 Z1993 71),(R Z2698 u124 124)⟩,⟨⟨(R u65 Z830 65),Z4124,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1531,Z2205,Z2847⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3328,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1037,Z1720,Z2418⟩,⟨⟨Z521,Z3868,Z521,Z521⟩,Z1212,Z1848,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z700 7),Z4066,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1404,Z2028,Z2759⟩,⟨⟨Z873,Z4142,Z873,Z873⟩,Z1567,(R u60 Z2235 60),Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u125 (R u121 Z3136 121) 125),(R u65 Z31 65),(R u65 Z31 65)⟩,Z925,Z1617,(R Z2272 u124 124)⟩,⟨⟨Z421,Z3445,Z421,Z421⟩,(R u70 Z1093 70),Z1754,Z2468⟩,⟨⟨Z569,(R Z4014 u63 63),Z569,Z569⟩,Z1309,(R u6 Z1912 6),Z2653⟩,⟨⟨Z751,Z4092,Z751,Z751⟩,Z1482,(R u57 Z2078 57),Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z962,Z1635,(R Z2351 u45 45)⟩,⟨⟨Z459,Z3582,Z459,Z459⟩,(R u7 Z1130 7),Z1794,(R u57 Z2490 57)⟩,⟨⟨Z619,Z4034,Z619,Z619⟩,Z1356,Z1952,Z2676⟩,⟨⟨Z787,Z4111,Z787,Z787⟩,Z1509,(R Z2165 u105 105),(R Z2832 u63 63)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3305,(R u70 Z279 70),(R u70 Z279 70)⟩,Z998,(R (R Z1687 u105 105) u113 113),Z2381⟩,⟨⟨Z496,Z3742,Z496,Z496⟩,Z1184,Z1832,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u70 Z673 70),Z4052,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1387,(R u71 Z2000 71),Z2707⟩,⟨⟨Z847,Z4128,Z847,Z847⟩,Z1536,(R (R Z2220 u105 105) u123 123),Z2854⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3373,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1054 u69 69),Z1725,Z2427⟩,⟨⟨Z526,(R Z3922 u45 45),Z526,Z526⟩,(R u57 Z1225 57),Z1852,Z2626⟩,⟨⟨(R u7 Z706 7),Z4073,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1412,Z2038,Z2767⟩,⟨⟨Z882,Z4147,Z882,Z882⟩,Z1576,(R u60 Z2239 60),Z2900⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 (R u121 Z3143 121) 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z931,Z1621,(R u125 Z2305 125)⟩,⟨⟨Z433,Z3473,Z433,Z433⟩,(R u70 Z1100 70),Z1769,Z2473⟩,⟨⟨Z576,Z4018,Z576,Z576⟩,(R (R Z1319 u89 89) u122 122),(R u6 Z1923 6),Z2657⟩,⟨⟨Z760,Z4097,Z760,Z760⟩,Z1486,Z2122,Z2803⟩⟩,⟨⟨⟨Z141,(R u125 Z3240 125),Z141,Z141⟩,(R Z976 u148 148),Z1639,Z2360⟩,⟨⟨Z468,Z3613,Z468,Z468⟩,(R u71 Z1148 71),Z1803,(R u57 Z2499 57)⟩,⟨⟨Z633,(R Z4039 u45 45),Z633,Z633⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1968 7),Z2683⟩,⟨⟨(R u1 Z798 1),Z4115,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1518,Z2170,Z2836⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3312 u124 124),(R u7 Z297 7),(R u7 Z297 7)⟩,Z1002,Z1701,(R (R Z2406 u45 45) u63 63)⟩,⟨⟨Z504,Z3756,Z504,Z504⟩,Z1194,Z1837,Z2586⟩,⟨⟨(R u70 Z679 70),Z4057,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u60 Z1391 60),Z2005,(R u125 Z2728 125)⟩,⟨⟨Z858,(R Z4133 u45 45),Z858,Z858⟩,Z1546,Z2224,Z2859⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3380,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1060 6),Z1733,Z2432⟩,⟨⟨(R Z552 u140 140),(R Z3938 u63 63),(R Z552 u140 140),(R Z552 u140 140)⟩,(R u57 Z1232 57),Z1880,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z721 71),Z4078,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1423 u124 124),Z2045,Z2776⟩,⟨⟨Z892,(R Z4152 u63 63),Z892,Z892⟩,Z1582,(R u60 Z2243 60),Z2904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2910,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z903,Z4158,Z903,Z903⟩,(R (R Z1609 u64 64) u160 160),Z2256⟩,⟨⟨(R u1 Z383 1),Z3388,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1073 6),Z1744,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z558,(R Z3977 u63 63),Z558,Z558⟩,Z1286,Z1889,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z730 71),Z4083,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1430,Z2059,Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u125 Z3155 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z942,Z1627,Z2329⟩,⟨⟨Z443,Z3517,Z443,Z443⟩,(R u7 Z1113 7),Z1777,Z2480⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z4024,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1941 70),(R u60 Z2662 60)⟩,⟨⟨Z772,Z4103,Z772,Z772⟩,Z1494,(R (R Z2140 u58 58) u170 170),Z2809⟩⟩,⟨⟨⟨Z188,(R u125 Z3253 125),Z188,Z188⟩,Z981,(R u1 Z1650 1),Z2368⟩,⟨⟨Z477,Z3661,Z477,Z477⟩,(R u71 Z1156 71),(R Z1824 u164 164),Z2541⟩,⟨⟨(R u6 Z651 6),Z4044,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u60 Z1379 60),(R u7 Z1978 7),(R Z2694 u124 124)⟩,⟨⟨(R Z814 u145 145),Z4121,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1526,(R (R Z2195 u59 59) u171 171),Z2841⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3319,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1025 u5 5),Z1715,Z2414⟩,⟨⟨Z513,Z3825,Z513,Z513⟩,Z1204,Z1844,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z694 7),Z4063,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1396,Z2022,Z2754⟩,⟨⟨Z870,(R (R Z4139 u45 45) u63 63),Z870,Z870⟩,Z1564,(R u60 Z2231 60),(R (R Z2885 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2928 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,(R Z4164 u63 63),Z916,Z916⟩,Z1614,Z2264⟩,⟨⟨(R u65 Z399 65),Z3417,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1086 70),Z1749,Z2465⟩,⟨⟨Z564,(R Z3997 u45 45),Z564,Z564⟩,(R (R Z1294 u58 58) u154 154),(R Z1901 u69 69),Z2650⟩,⟨⟨Z745,Z4088,Z745,Z745⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2067 57),Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z950,Z1632,Z2345⟩,⟨⟨Z453,Z3545,Z453,Z453⟩,(R u7 Z1124 7),Z1784,Z2485⟩,⟨⟨Z612,(R Z4031 u63 63),Z612,Z612⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1949 70),Z2666⟩,⟨⟨Z781,Z4107,Z781,Z781⟩,Z1500,Z2158,Z2818⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3299,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z986,(R u65 Z1670 65),Z2374⟩,⟨⟨Z484,Z3691,Z484,Z484⟩,Z1170,Z1828,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u70 Z667 70),Z4049,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u60 Z1384 60),(R u71 Z1994 71),(R Z2699 u124 124)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4125,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1532,Z2214,Z2849⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3351,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1043,Z1721,Z2419⟩,⟨⟨Z522,Z3917,Z522,Z522⟩,Z1214,Z1849,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z701 7),Z4067,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1406,Z2033,Z2761⟩,⟨⟨Z875,Z4143,Z875,Z875⟩,Z1569,Z2236,Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u125 (R u121 Z3137 121) 125),(R u65 Z32 65),(R u65 Z32 65)⟩,Z926,Z1618,(R Z2273 u124 124)⟩,⟨⟨Z424,Z3446,Z424,Z424⟩,(R u70 Z1095 70),Z1760,Z2470⟩,⟨⟨Z572,Z4015,Z572,Z572⟩,Z1312,(R u6 Z1918 6),Z2654⟩,⟨⟨Z752,(R Z4093 u45 45),Z752,Z752⟩,Z1483,(R u57 Z2080 57),Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u125 Z3186 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z963,Z1636,Z2356⟩,⟨⟨Z460,Z3585,Z460,Z460⟩,(R u71 Z1142 71),Z1795,(R u57 Z2493 57)⟩,⟨⟨(R Z627 u69 69),Z4035,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1365,Z1958,Z2677⟩,⟨⟨Z789,(R Z4112 u63 63),Z789,Z789⟩,Z1510,(R (R Z2166 u105 105) u122 122),Z2833⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3306,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z999,Z1693,Z2382⟩,⟨⟨Z500,Z3743,Z500,Z500⟩,Z1186,Z1834,Z2579⟩,⟨⟨(R u70 Z674 70),Z4053,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u60 Z1388 60),(R u71 Z2002 71),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z849,Z4130,Z849,Z849⟩,Z1537,(R Z2221 u123 123),Z2855⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3375,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1055 u69 69),Z1727,Z2429⟩,⟨⟨Z527,Z3925,Z527,Z527⟩,(R u57 Z1226 57),(R (R Z1874 u5 5) u45 45),Z2627⟩,⟨⟨(R u71 Z714 71),Z4075,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1413,Z2040,Z2768⟩,⟨⟨Z884,Z4148,Z884,Z884⟩,Z1578,(R u60 Z2240 60),Z2901⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u125 (R u121 Z3144 121) 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z933,Z1623,(R u125 Z2310 125)⟩,⟨⟨Z434,Z3488,Z434,Z434⟩,(R u70 Z1102 70),Z1772,Z2474⟩,⟨⟨Z577,Z4020,Z577,Z577⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1924 6),(R u60 Z2658 60)⟩,⟨⟨Z761,Z4098,Z761,Z761⟩,Z1487,Z2124,Z2804⟩⟩,⟨⟨⟨Z161,(R u125 Z3241 125),Z161,Z161⟩,(R Z977 u148 148),Z1640,Z2361⟩,⟨⟨Z469,Z3632,Z469,Z469⟩,(R u71 Z1150 71),Z1806,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z642 6),Z4040,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1373 u123 123),(R u7 Z1971 7),Z2685⟩,⟨⟨(R u1 Z800 1),Z4116,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1519,Z2185,Z2837⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3313 u124 124),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1003,Z1704,Z2409⟩,⟨⟨Z506,Z3817,Z506,Z506⟩,Z1196,Z1838,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z682,Z4058,Z682,Z682⟩,Z1392,Z2011,Z2729⟩,⟨⟨Z860,(R Z4134 u45 45),Z860,Z860⟩,(R Z1558 u63 63),Z2225,Z2862⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3382,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1063 6),Z1736,Z2433⟩,⟨⟨(R Z553 u140 140),Z3949,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u57 Z1234 57),Z1881,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z723 71),Z4079,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1425 u124 124),Z2048,Z2780⟩,⟨⟨Z894,Z4153,Z894,Z894⟩,Z1583,Z2250,Z2906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2911,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z4160,Z905,Z905⟩,(R (R Z1610 u64 64) u160 160),Z2258⟩,⟨⟨(R u1 Z386 1),Z3390,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1074 6),Z1745,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z560,(R Z3978 u63 63),Z560,Z560⟩,(R (R Z1291 u58 58) u154 154),Z1890,Z2647⟩,⟨⟨(R u71 Z732 71),Z4084,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1433,Z2060,Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3158,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z945,Z1628,Z2341⟩,⟨⟨Z448,Z3521,Z448,Z448⟩,(R u7 Z1116 7),Z1778,Z2482⟩,⟨⟨Z607,Z4025,Z607,Z607⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1944 70),Z2663⟩,⟨⟨Z775,(R Z4104 u45 45),Z775,Z775⟩,Z1496,(R (R Z2141 u58 58) u170 170),Z2810⟩⟩,⟨⟨⟨Z189,(R Z3262 u123 123),Z189,Z189⟩,Z982,(R u1 Z1655 1),Z2369⟩,⟨⟨Z478,Z3670,Z478,Z478⟩,Z1158,(R Z1825 u164 164),Z2547⟩,⟨⟨(R u6 Z653 6),Z4046,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1380,(R u71 Z1988 71),(R Z2695 u124 124)⟩,⟨⟨(R u65 Z821 65),(R Z4122 u63 63),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1529,Z2201,Z2844⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3320,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1027 u5 5),Z1716,Z2415⟩,⟨⟨Z516,Z3854,Z516,Z516⟩,Z1207,Z1846,Z2594⟩,⟨⟨(R u7 Z695 7),Z4064,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1402,Z2023,Z2755⟩,⟨⟨Z871,Z4140,Z871,Z871⟩,Z1565,(R u60 Z2233 60),Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,(R Z4167 u63 63),Z919,Z919⟩,Z1615,Z2267⟩,⟨⟨(R u65 Z405 65),Z3425,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1089 70),Z1751,Z2466⟩,⟨⟨Z565,(R Z3998 u45 45),Z565,Z565⟩,(R (R Z1295 u58 58) u154 154),(R Z1902 u69 69),Z2651⟩,⟨⟨Z746,(R Z4089 u63 63),Z746,Z746⟩,(R Z1475 u89 89),(R u57 Z2072 57),Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z951,Z1633,Z2346⟩,⟨⟨Z454,Z3546,Z454,Z454⟩,(R u7 Z1127 7),Z1786,Z2486⟩,⟨⟨Z613,Z4032,Z613,Z613⟩,Z1353,(R u70 Z1950 70),(R u60 Z2667 60)⟩,⟨⟨Z784,Z4108,Z784,Z784⟩,Z1502,Z2161,Z2819⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3300,(R u70 Z277 70),(R u70 Z277 70)⟩,Z990,(R u65 Z1673 65),Z2377⟩,⟨⟨Z490,Z3696,Z490,Z490⟩,Z1176,Z1830,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u70 Z668 70),Z4050,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u60 Z1385 60),(R u71 Z1997 71),Z2700⟩,⟨⟨Z845,Z4126,Z845,Z845⟩,Z1534,(R (R Z2217 u105 105) u123 123),Z2850⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3352,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1051 u69 69),Z1722,Z2421⟩,⟨⟨Z524,Z3919,Z524,Z524⟩,(R u57 Z1220 57),Z1850,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z703 7),(R Z4068 u45 45),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1407,Z2034,Z2762⟩,⟨⟨Z876,Z4145,Z876,Z876⟩,Z1570,(R u60 Z2237 60),Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u125 (R u121 Z3138 121) 125),(R u65 Z33 65),(R u65 Z33 65)⟩,Z928,Z1619,(R Z2274 u124 124)⟩,⟨⟨Z425,Z3470,Z425,Z425⟩,(R u70 Z1097 70),Z1763,Z2471⟩,⟨⟨Z574,Z4016,Z574,Z574⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1920 6),(R u60 Z2655 60)⟩,⟨⟨Z755,Z4094,Z755,Z755⟩,Z1484,(R Z2086 u45 45),Z2800⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u125 Z3194 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z973 u148 148),Z1637,Z2357⟩,⟨⟨Z463,Z3602,Z463,Z463⟩,(R u71 Z1144 71),Z1798,(R u57 Z2496 57)⟩,⟨⟨(R Z628 u69 69),Z4036,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1965 7),Z2679⟩,⟨⟨Z792,Z4113,Z792,Z792⟩,Z1512,(R (R Z2167 u105 105) u122 122),Z2834⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3310,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1000,Z1695,Z2387⟩,⟨⟨Z501,Z3746,Z501,Z501⟩,Z1187,Z1835,Z2580⟩,⟨⟨(R u70 Z676 70),(R Z4054 u45 45),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1389,(R u71 Z2003 71),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z854,(R Z4131 u63 63),Z854,Z854⟩,Z1540,(R (R Z2222 u105 105) u123 123),Z2856⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3376,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1056 u69 69),Z1730,Z2430⟩,⟨⟨(R Z550 u140 140),Z3927,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u57 Z1229 57),(R (R Z1876 u5 5) u45 45),Z2630⟩,⟨⟨(R u71 Z717 71),(R Z4076 u63 63),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1415,Z2042,Z2770⟩,⟨⟨Z886,Z4149,Z886,Z886⟩,Z1579,Z2241,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 (R u121 Z3148 121) 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z935,Z1624,(R u125 Z2318 125)⟩,⟨⟨Z437,Z3491,Z437,Z437⟩,(R u70 Z1103 70),Z1773,Z2476⟩,⟨⟨Z578,Z4021,Z578,Z578⟩,(R Z1321 u122 122),(R u6 Z1925 6),Z2659⟩,⟨⟨Z763,Z4100,Z763,Z763⟩,Z1488,Z2126,Z2805⟩⟩,⟨⟨⟨Z162,Z3246,Z162,Z162⟩,Z978,(R u1 Z1644 1),Z2362⟩,⟨⟨Z472,Z3635,Z472,Z472⟩,(R u71 Z1152 71),Z1817,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z647 6),Z4041,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1974 7),Z2686⟩,⟨⟨(R u1 Z802 1),Z4117,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1520,(R (R Z2191 u59 59) u171 171),Z2838⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3316 u124 124),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1004,Z1705,Z2410⟩,⟨⟨Z507,Z3818,Z507,Z507⟩,Z1198,Z1839,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z686,Z4059,Z686,Z686⟩,(R u60 Z1393 60),Z2016,(R u125 Z2735 125)⟩,⟨⟨Z863,(R Z4135 u45 45),Z863,Z863⟩,Z1561,(R u60 Z2226 60),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3384,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1067 6),Z1741,Z2435⟩,⟨⟨Z554,(R Z3961 u45 45),Z554,Z554⟩,(R u57 Z1235 57),Z1883,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z726 71),Z4080,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1426 u124 124),Z2049,Z2782⟩,⟨⟨Z898,Z4154,Z898,Z898⟩,Z1584,Z2251,Z2907⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2388822 ok2388822)
