import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 17114710238) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 136349643374616) (lf 56628540153895) (lf 56628540153895)) (lf 55530236715075) (lf 140202833862875)) (node (node (lf 1433745) (lf 3293453) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 123159664394326) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107668971721) (lf 57181517430822)) (node (node (lf 18143619768329) (lf 3342701) (lf 18143619768329) (lf 18143619768329)) (lf 34088619008038) (lf 101553310987325458780586000) (lf 15973834954)) (node (node (lf 6375858207) (lf 14362001415) (lf 6375858207) (lf 6375858207)) (lf 8389140541) (lf 136903762043081) (lf 62129856716849))) (node (node (node (lf 172037) (lf 70926889525313) (lf 172037) (lf 172037)) (node (lf 127005875364007) (lf 139649252048936) (lf 127005875364007) (lf 127005875364007)) (lf 1026932878649892996) (lf 9371954918371161194654)) (node (node (lf 1450129) (lf 3277083) (lf 1450129) (lf 1450129)) (node (lf 12685025453) (lf 125359358771296) (lf 12685025453) (lf 12685025453)) (lf 129207314784459) (lf 57731273498697)) (node (node (lf 7969822186296669536392) (lf 1187973) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023607) (lf 5973254165) (lf 8389533773)) (node (node (lf 87045020344130017658339344) (lf 16912449543) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356244527) (lf 121510733373595) (lf 1153054011328954544))) (node (node (node (lf 1122313) (lf 141304224751841) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 117660227125306) (lf 128104447402149) (lf 128104447402149)) (lf 127007083520195) (lf 141302345490653)) (node (node (lf 1946361877) (lf 3178801) (lf 1946361877) (lf 1946361877)) (node (lf 16040452263) (lf 138553901154406) (lf 16040452263) (lf 16040452263)) (lf 14027432139) (lf 62129453998121)) (node (node (lf 120407194820755) (lf 14630821978) (lf 120407194820755) (lf 120407194820755)) (lf 101717107875993) (lf 119311441649815) (lf 69826438324327)) (node (node (lf 1335331) (lf 14362001425) (lf 1335331) (lf 1335331)) (lf 1581121) (lf 6510321693) (lf 1024107))) (node (node (node (lf 1679505) (lf 3187075) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034107016) (lf 128655746220096) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 3837319128084159971396) (lf 9445746397716005191840)) (node (node (lf 84023517438318590189256710) (lf 3260743) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132504104607917) (lf 14027448519) (lf 136904835899561)) (node (node (lf 14832345243) (lf 17046741118) (lf 14832345243) (lf 14832345243)) (lf 279256166205571098) (lf 66526426882121) (lf 140203773485287)) (node (node (lf 6778363941) (lf 16912449553) (lf 6778363941) (lf 6778363941)) (lf 141300197630113) (lf 69825498701915) (lf 141304224522429)))) (node (node (node (node (lf 1204357) (lf 70927023841377) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 102265856147496) (lf 56628540203047) (lf 56628540203047)) (lf 55530505183301) (lf 123710025162911)) (node (node (lf 1695879) (lf 3244303) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 131955757547606) (lf 1417261) (lf 1417261)) (lf 8560262138234951729288) (lf 131407277777063)) (node (node (lf 3246879176145877778440) (lf 3162491) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 12349530278) (lf 132505178595529) (lf 130857655943338)) (node (node (lf 10671579287) (lf 15033171975) (lf 10671579287) (lf 10671579287)) (lf 106115557187741) (lf 123709622395033) (lf 141303419363561))) (node (node (node (lf 1220741) (lf 70926620958785) (lf 1220741) (lf 1220741)) (node (lf 8486322024707295297670) (lf 117659958689846) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 47834058006599) (lf 1843297)) (node (node (lf 1812111379) (lf 3277089) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 136354475212896) (lf 3288719403) (lf 3288719403)) (lf 129207314768067) (lf 62129454243881)) (node (node (lf 32437539397651) (lf 11275378728) (lf 32437539397651) (lf 32437539397651)) (lf 4362543129) (lf 5906137108) (lf 13429734147099646853164)) (node (node (lf 123705863954589) (lf 10200743953) (lf 123705863954589) (lf 123705863954589)) (lf 35738356211743) (lf 122060556427418) (lf 16913465572))) (node (node (node (lf 79791760605864921497911300) (lf 141304224555201) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521160359) (lf 126456320278586) (lf 128105521160359) (lf 128105521160359)) (lf 118211393151171) (lf 141302345490641)) (node (node (lf 86321931657363) (lf 3309885) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416605737) (lf 138554169589866) (lf 35737416605737) (lf 35737416605737)) (lf 14832771277) (lf 128108608659657)) (node (node (lf 981871590655615122) (lf 15301910628) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184553) (lf 122060287959190) (lf 69826438291503)) (node (node (lf 11208532131) (lf 15033171985) (lf 11208532131) (lf 11208532131)) (lf 35738221944865) (lf 139103322218715) (lf 1040475))) (node (node (node (lf 1417373) (lf 3252619) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 139650862661696) (lf 58827831861283) (lf 58827831861283)) (lf 3837319128084159954952) (lf 1876069)) (node (node (lf 100615985504407) (lf 3342667) (lf 100615985504407) (lf 100615985504407)) (lf 8855301943827497320592) (lf 14966972619) (lf 132506789159081)) (node (node (lf 12684861589) (lf 10200743943) (lf 12684861589) (lf 12684861589)) (lf 103366643761306) (lf 8120967257) (lf 140203773485231)) (node (node (lf 125905692565667) (lf 92369177608216) (lf 125905692565667) (lf 125905692565667)) (lf 1153027620096835744) (lf 53332690001951) (lf 70927023726687)))) (node (node (node (node (lf 1335431) (lf 70927023808577) (lf 1335431) (lf 1335431)) (node (lf 100616656707747) (lf 119858042454056) (lf 100616656707747) (lf 100616656707747)) (lf 112713432342723) (lf 140202699612375)) (node (node (lf 927837191354318982) (lf 3162391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 401453) (lf 123159932829786) (lf 401453) (lf 401453)) (lf 50033081278531) (lf 130857454854310)) (node (node (lf 101715094462601) (lf 3277179) (lf 101715094462601) (lf 101715094462601)) (lf 12282282134) (lf 132506252353741) (lf 7584178221)) (node (node (lf 1318945) (lf 15435874311) (lf 1318945) (lf 1318945)) (lf 139101174472877) (lf 1117015867454570648) (lf 141303419314385))) (node (node (node (lf 73735) (lf 141304359002337) (lf 73735) (lf 73735)) (node (lf 57727649128487) (lf 126456051843126) (lf 57727649128487) (lf 57727649128487)) (lf 56630151012419) (lf 53332555735073)) (node (node (lf 10403094675) (lf 3162407) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 128658162139236) (lf 4228243495) (lf 4228243495)) (lf 5436448843) (lf 66528037642341)) (node (node (lf 10404369013426501156891) (lf 12483338298) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8120639513) (lf 51682952798278) (lf 62129856929895)) (node (node (lf 106113677893785) (lf 12214255633) (lf 106113677893785) (lf 106113677893785)) (lf 34638576148527) (lf 1810525) (lf 17249018041))) (node (node (node (lf 7379454313395251101828) (lf 141303419248833) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222793) (lf 138550948364346) (lf 101716705222793) (lf 101716705222793)) (lf 7896134315035445444742) (lf 141302345474257)) (node (node (lf 30238247673875) (lf 3350935) (lf 30238247673875) (lf 30238247673875)) (node (lf 91882494582086001678942224) (lf 139654083887216) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5436465223) (lf 132506789404841)) (node (node (lf 4093911069) (lf 15704563818) (lf 4093911069) (lf 4093911069)) (lf 1116998273120780456) (lf 1777753) (lf 140203907735787)) (node (node (lf 1351717) (lf 15435874321) (lf 1351717) (lf 1351717)) (lf 4722659249834531618848) (lf 139103322218701) (lf 745531))) (node (node (node (lf 253969) (lf 3178761) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 125357748158536) (lf 129204361732267) (lf 129204361732267)) (lf 110514274869385) (lf 15638241445)) (node (node (lf 118208171532435) (lf 3277149) (lf 118208171532435) (lf 118208171532435)) (lf 4093943829) (lf 16040845519) (lf 8855486620552901755048)) (node (node (lf 1302559) (lf 12214255623) (lf 1302559) (lf 1302559)) (lf 4362575931) (lf 8120901657) (lf 9372026984762366017710)) (node (node (lf 1026915284114751620) (lf 109961363914776) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 4765294659) (lf 69825364451415) (lf 69826438225983)))) (node (node (node (node (lf 1597603) (lf 70926889590897) (lf 1597603) (lf 1597603)) (node (lf 127005875314855) (lf 128654135607336) (lf 127005875314855) (lf 127005875314855)) (lf 918844288368394372) (lf 140202699579599)) (node (node (lf 401425) (lf 3326231) (lf 401425) (lf 401425)) (node (lf 11879686315) (lf 131956025983066) (lf 11879686315) (lf 11879686315)) (lf 120410416455883) (lf 130857387475110)) (node (node (lf 101715631349897) (lf 1089543) (lf 101715631349897) (lf 101715631349897)) (lf 3825655833) (lf 8855446076609906966672) (lf 8389484589)) (node (node (lf 35736342732825) (lf 16107044871) (lf 35736342732825) (lf 35736342732825)) (lf 1135012671898730652) (lf 6376104027) (lf 1153054011731804336))) (node (node (node (lf 1122439) (lf 141304358969537) (lf 1122439) (lf 1122439)) (node (lf 3837174991453258285064) (lf 138550679928886) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 98531217785703672605851654) (lf 4722803383716721328160)) (node (node (lf 1677893651) (lf 3162411) (lf 1677893651) (lf 1677893651)) (node (lf 11879702695) (lf 139653278580836) (lf 11879702695) (lf 11879702695)) (lf 663629) (lf 66527500738601)) (node (node (lf 102814874558611) (lf 13422862408) (lf 102814874558611) (lf 102814874558611)) (lf 66524279021593) (lf 423386749323493398) (lf 62129856897103)) (node (node (lf 7084274890716363292816) (lf 12885426193) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216672799) (lf 8389369947) (lf 141303956185305))) (node (node (node (lf 630829) (lf 9482770506746634698944) (lf 630829) (lf 630829)) (node (lf 8560118009301034123428) (lf 119859653066816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1646665) (lf 141302345441441)) (node (node (lf 47832447000599) (lf 3342661) (lf 47832447000599) (lf 47832447000599)) (lf 132503030849705) (lf 6375989319) (lf 136905372803301)) (node (node (lf 6241624093) (lf 16644087928) (lf 6241624093) (lf 6241624093)) (lf 1531963) (lf 5973401625) (lf 132507192058063)) (node (node (lf 6778298403) (lf 16107044881) (lf 6778298403) (lf 6778298403)) (lf 106115557105825) (lf 1135030266232406172) (lf 1024061))) (node (node (node (lf 647199) (lf 3178765) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 136352864600136) (lf 102816082649251) (lf 102816082649251)) (lf 128107668906183) (lf 1892455)) (node (node (lf 7895918115861830975622) (lf 3342687) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4026826772) (lf 62128917192783) (lf 1925227)) (node (node (lf 6375612447) (lf 12885426183) (lf 6375612447) (lf 6375612447)) (lf 4094124061) (lf 66526426767385) (lf 9372022478413690945710)) (node (node (lf 30239321546787) (lf 125354526933016) (lf 30239321546787) (lf 30239321546787)) (lf 13624729795) (lf 105784551419033653416149022) (lf 17181958382))))) (node (node (node (node (node (lf 548883) (lf 2105473) (lf 548883) (lf 548883)) (node (lf 30239724199971) (lf 138548666662936) (lf 30239724199971) (lf 30239724199971)) (lf 5167947843) (lf 123710025195679)) (node (node (lf 1695889) (lf 3326221) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 125358687682646) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560262142083443769540) (lf 495453140528185382)) (node (node (lf 48930482233367) (lf 3285391) (lf 48930482233367) (lf 48930482233367)) (lf 34088619008022) (lf 101553901283135817486237712) (lf 15973834922)) (node (node (lf 10805829787) (lf 14362402902) (lf 10805829787) (lf 10805829787)) (lf 68723839311917) (lf 119311441666201) (lf 8657969233))) (node (node (node (lf 303109) (lf 70926889394241) (lf 303109) (lf 303109)) (node (lf 6715398561535624495238) (lf 102266795671606) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1630279) (lf 9371954918371161129118)) (node (node (lf 1712273) (lf 3178785) (lf 1712273) (lf 1712273)) (node (lf 12684992677) (lf 126458870415456) (lf 12684992677) (lf 12684992677)) (lf 120410416439491) (lf 57731273498665)) (node (node (lf 7969822190145161576584) (lf 10200743941) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279136297) (lf 6241689621) (lf 8389533741)) (node (node (lf 87046200935750735069642768) (lf 16912539772) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356244511) (lf 122610245001371) (lf 2072825))) (node (node (node (lf 40134926082057) (lf 141304224751809) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222823) (lf 119859250413626) (lf 101716705222823) (lf 101716705222823)) (lf 118211393167559) (lf 123710025212065)) (node (node (lf 1946361877) (lf 3211569) (lf 1946361877) (lf 1946361877)) (node (lf 1071953480082866342) (lf 139653412798566) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 13758980293) (lf 66527500509225)) (node (node (lf 120409073901723) (lf 15033171973) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297257) (lf 122609976533143) (lf 61030076833871)) (node (node (lf 2617548835) (lf 14362484822) (lf 2617548835) (lf 2617548835)) (lf 35738356260913) (lf 8389369933) (lf 1024091))) (node (node (node (lf 1286277) (lf 3195139) (lf 1286277) (lf 1286277)) (node (lf 1400875) (lf 131954281152576) (lf 1400875) (lf 1400875)) (lf 3246987285079943315464) (lf 9445746397716005126304)) (node (node (lf 87421443301523) (lf 3342663) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607913) (lf 14966989007) (lf 128108474212521)) (node (node (lf 10805813397) (lf 1187847) (lf 10805813397) (lf 10805813397)) (lf 103916399583387) (lf 48934106505241) (lf 131407411994831)) (node (node (lf 88255274378863047984037892) (lf 16912621692) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 869298094524989600) (lf 53332690034719) (lf 16980353213)))) (node (node (node (node (lf 1335429) (lf 70927023841345) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 105564391079976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6778593349) (lf 140202833862863)) (node (node (lf 1433759) (lf 3260687) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 136353804124246) (lf 3288703019) (lf 3288703019)) (lf 8560262142083443769480) (lf 128108608413863)) (node (node (lf 3246879176145877762056) (lf 3187075) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 12349530262) (lf 132506252353743) (lf 7584178277)) (node (node (lf 14966579355) (lf 15033491552) (lf 14966579355) (lf 14966579355)) (lf 139101174472891) (lf 136904298930329) (lf 132507192074449))) (node (node (node (lf 1351813) (lf 70926084087873) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 119858981978166) (lf 1384489) (lf 1384489)) (lf 56630151028807) (lf 53332690051153)) (node (node (lf 1812127763) (lf 3178789) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 138553498501216) (lf 3288719399) (lf 3288719399)) (lf 981897982156300482) (lf 66527500755017)) (node (node (lf 50029725442067) (lf 12214255621) (lf 50029725442067) (lf 50029725442067)) (lf 8120705081) (lf 50583441014804) (lf 13429788193594112835628)) (node (node (lf 106113677910169) (lf 10201735192) (lf 106113677910169) (lf 106113677910169)) (lf 69823350956087) (lf 999920078253801626) (lf 2039929))) (node (node (node (lf 110512261243017) (lf 141303956250849) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402121) (lf 128655343566906) (lf 128104447402121) (lf 128104447402121)) (lf 127007486173379) (lf 123710025113761)) (node (node (lf 85771907383428) (lf 3211583) (lf 85771907383428) (lf 85771907383428)) (node (lf 62126769446957) (lf 139653681234026) (lf 62126769446957) (lf 62126769446957)) (lf 14832738501) (lf 128108608659625)) (node (node (lf 1286173) (lf 15435874309) (lf 1286173) (lf 1286173)) (lf 136902151184537) (lf 118761685827734) (lf 110620845065368920025317422)) (node (node (lf 11476967587) (lf 15033573472) (lf 11476967587) (lf 11476967587)) (lf 4722659250934311747632) (lf 123709890977949) (lf 1040443))) (node (node (node (lf 1679517) (lf 3260675) (lf 1679517) (lf 1679517)) (node (lf 10994736874783114616866) (lf 117661166649416) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 114912455614661) (lf 6778560549)) (node (node (lf 118208171548823) (lf 3178833) (lf 118208171548823) (lf 118208171548823)) (lf 8855301943827497287824) (lf 16040714443) (lf 136904835670185)) (node (node (lf 14832345237) (lf 10201653272) (lf 14832345237) (lf 14832345237)) (lf 103366643761306) (lf 6510288921) (lf 140203773452495)) (node (node (lf 125905692598437) (lf 100065759117336) (lf 125905692598437) (lf 125905692598437)) (lf 1153027619828400288) (lf 69825498701903) (lf 8523735135)))) (node (node (node (node (lf 1597575) (lf 70927023743073) (lf 1597575) (lf 1597575)) (node (lf 127004935774371) (lf 123156577386536) (lf 127004935774371) (lf 127004935774371)) (lf 125907571876035) (lf 122610245099679)) (node (node (lf 1187857) (lf 3211543) (lf 1187857) (lf 1187857)) (node (lf 4094009381) (lf 125358956118106) (lf 4094009381) (lf 4094009381)) (lf 12175328513094859710530) (lf 1071984270166769830)) (node (node (lf 119307280507017) (lf 3309947) (lf 119307280507017) (lf 119307280507017)) (lf 1515577) (lf 132506252353737) (lf 8389484645)) (node (node (lf 35736342749209) (lf 15436144742) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472861) (lf 1117012018962432152) (lf 132506789224625))) (node (node (node (lf 188423) (lf 141304359002305) (lf 188423) (lf 188423)) (node (lf 2066251531580122365960) (lf 128655075131446) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 56630687883331) (lf 4722803383716721393744)) (node (node (lf 10403111059) (lf 3211559) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 131956697071716) (lf 7449468967) (lf 7449468967)) (lf 5167996997) (lf 62129454227529)) (node (node (lf 87421711769747) (lf 12885426181) (lf 87421711769747) (lf 87421711769747)) (lf 35737953443865) (lf 423386749323493398) (lf 69826572574827)) (node (node (lf 123705863938201) (lf 12215001142) (lf 123705863938201) (lf 123705863938201)) (lf 34638576148511) (lf 6510321755) (lf 16712016089))) (node (node (node (lf 237585) (lf 9482770506747171700960) (lf 237585) (lf 237585)) (node (lf 128105521225897) (lf 139650460008506) (lf 128105521225897) (lf 128105521225897)) (lf 8486430125394151096454) (lf 141302345474209)) (node (node (lf 47830433718291) (lf 3178821) (lf 47830433718291) (lf 47830433718291)) (node (lf 97318524526761) (lf 138555109113976) (lf 97318524526761) (lf 97318524526761)) (lf 6376005711) (lf 136904835915977)) (node (node (lf 6241394717) (lf 16107044869) (lf 6241394717) (lf 6241394717)) (lf 1116998273120780440) (lf 6510288983) (lf 132507192090831)) (node (node (lf 2751766563) (lf 15436226662) (lf 2751766563) (lf 2751766563)) (lf 106115557171377) (lf 139103322218653) (lf 13946306041454304903226))) (node (node (node (lf 385041) (lf 3211529) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 126457259802696) (lf 102815948431523) (lf 102815948431523)) (lf 119311039013063) (lf 128108474179749)) (node (node (lf 118209782145171) (lf 3342685) (lf 118209782145171) (lf 118209782145171)) (lf 4026990628) (lf 8781650092566125297862) (lf 9150634525732254580904)) (node (node (lf 2214846491) (lf 12214919222) (lf 2214846491) (lf 2214846491)) (lf 35738222026797) (lf 66526963769417) (lf 8855513644349823500462)) (node (node (lf 1026915284316102788) (lf 117657945423896) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 40686628405315) (lf 52232909938719) (lf 576530578674532414)))) (node (node (node (node (lf 873787397950718084) (lf 70926889590881) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059360931) (lf 131952670539816) (lf 100617059360931) (lf 100617059360931)) (lf 8412634141899923931268) (lf 140202699579551)) (node (node (lf 663569) (lf 3162395) (lf 663569) (lf 663569)) (node (lf 11611234469) (lf 136354072559706) (lf 11611234469) (lf 11611234469)) (lf 129206509478091) (lf 1908841)) (node (node (lf 6789122479188201341064) (lf 1106053) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8120639543) (lf 8855446076609906933904) (lf 8389533797)) (node (node (lf 53328528777241) (lf 16107233392) (lf 53328528777241) (lf 53328528777241)) (lf 1135011022429847708) (lf 423388948615217178) (lf 1085498367650955440))) (node (node (node (lf 1237127) (lf 141304358904033) (lf 1237127) (lf 1237127)) (node (lf 3837174995301750325256) (lf 139650191573046) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 98531217821735768159698950) (lf 4722803383716452892704)) (node (node (lf 1677893651) (lf 3195179) (lf 1677893651) (lf 1677893651)) (node (lf 16040468655) (lf 128658296356966) (lf 16040468655) (lf 16040468655)) (lf 6241755205) (lf 57731139051561)) (node (node (lf 120407060603027) (lf 14362001413) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719529) (lf 51682885550102) (lf 62129856897071)) (node (node (lf 8264866511433774596240) (lf 12886089792) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 96111964126363120197550110) (lf 6241869853) (lf 141303956185273))) (node (node (node (lf 9887797121271134814212) (lf 9482770504547611443392) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560081976655523119240) (lf 123158187999296) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 44535120453701) (lf 141302345375905)) (node (node (lf 47832446984211) (lf 3162439) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607919) (lf 7449731143) (lf 132506789388489)) (node (node (lf 10805813403) (lf 16912449541) (lf 10805813403) (lf 10805813403)) (lf 4228358203) (lf 53332287348809) (lf 132507192058031)) (node (node (lf 3020234789) (lf 16107315312) (lf 3020234789) (lf 3020234789)) (lf 141300197728433) (lf 1826911) (lf 8389369917))) (node (node (node (lf 647215) (lf 3195149) (lf 647215) (lf 647215)) (node (lf 129204361715875) (lf 138551887888456) (lf 129204361715875) (lf 129204361715875)) (lf 128107132035269) (lf 61029808136231)) (node (node (lf 7896026205551422750854) (lf 3178861) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 32989107224596) (lf 53331750395977) (lf 909419)) (node (node (lf 2080595991) (lf 12886007872) (lf 2080595991) (lf 2080595991)) (lf 8389107771) (lf 123709622509769) (lf 1974385)) (node (node (lf 56627600613411) (lf 126454038577176) (lf 56627600613411) (lf 56627600613411)) (lf 111063963566275) (lf 105785658228184424664121374) (lf 17181958366))))) (node (node (node (node (node (lf 548899) (lf 70927023841401) (lf 548899) (lf 548899)) (node (lf 56628003266595) (lf 139648178307096) (lf 56628003266595) (lf 56628003266595)) (lf 6778560579) (lf 123710025162959)) (node (node (lf 1302663) (lf 3162383) (lf 1302663) (lf 1302663)) (node (lf 1053944578930204834) (lf 126458199326806) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 7969930299079227113608) (lf 60480052314150)) (node (node (lf 3246879176145877778452) (lf 3342703) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 30790016876566) (lf 114912858317001) (lf 130857655943338)) (node (node (lf 10805829783) (lf 14630469639) (lf 10805829783) (lf 10805829783)) (lf 95509714830349899919622172) (lf 136903762043033) (lf 7583965233))) (node (node (node (lf 565253) (lf 70926621089889) (lf 565253) (lf 565253)) (node (lf 8486285992611741450374) (lf 105565330604086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 47833655337027) (lf 9371954918370892693662)) (node (node (lf 1204243) (lf 3211553) (lf 1204243) (lf 1204243)) (node (lf 846773498580123812) (lf 128657893703776) (lf 846773498580123812) (lf 846773498580123812)) (lf 129206509461699) (lf 66528037642343)) (node (node (lf 7969822190145161560200) (lf 10201636888) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136281) (lf 6174736452) (lf 8389435469)) (node (node (lf 88521357631641) (lf 17046683655) (lf 88521357631641) (lf 88521357631641)) (lf 69823350956091) (lf 122060556427466) (lf 2040037))) (node (node (node (lf 79790579942186610048679940) (lf 141304224686305) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121824393) (lf 123157785346106) (lf 97318121824393) (lf 97318121824393)) (lf 127007486189767) (lf 141302345490649)) (node (node (lf 204821) (lf 3309873) (lf 204821) (lf 204821)) (node (lf 1450033) (lf 131957099724906) (lf 1450033) (lf 1450033)) (lf 14832738507) (lf 132506789404901)) (node (node (lf 120409073868947) (lf 15033475168) (lf 120409073868947) (lf 120409073868947)) (lf 136901614297241) (lf 122060287959238) (lf 61030076833839)) (node (node (lf 2885984291) (lf 14630469649) (lf 2885984291) (lf 2885984291)) (lf 35738356260897) (lf 105181121531399715726917660) (lf 1024059))) (node (node (node (lf 1417349) (lf 3219847) (lf 1417349) (lf 1417349)) (node (lf 25841543503907) (lf 136352327729216) (lf 25841543503907) (lf 25841543503907)) (lf 3837319124235667931144) (lf 9445746397715736690848)) (node (node (lf 100615582834835) (lf 3162443) (lf 100615582834835) (lf 100615582834835)) (lf 7084346957107568115856) (lf 16040730831) (lf 136905372803273)) (node (node (lf 12684894365) (lf 1105937) (lf 12684894365) (lf 12684894365)) (lf 12617998506) (lf 66526426882073) (lf 131407411994799)) (node (node (lf 95119098552483) (lf 17046683665) (lf 95119098552483) (lf 95119098552483)) (lf 1153027620096901296) (lf 53332690001999) (lf 140754468700348)))) (node (node (node (node (lf 1597573) (lf 70927023808625) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 109962437656616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6778626117) (lf 140202833862815)) (node (node (lf 1695903) (lf 3293455) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 138552827412566) (lf 3020251173) (lf 3020251173)) (lf 8560262142083443753096) (lf 131407143297191)) (node (node (lf 101715631349911) (lf 3195259) (lf 101715631349911) (lf 101715631349911)) (lf 101167352037526) (lf 123709085556937) (lf 8389533803)) (node (node (lf 14966579351) (lf 15301640199) (lf 14966579351) (lf 14966579351)) (lf 139100906021037) (lf 136903761928345) (lf 141303419363537))) (node (node (node (lf 1613957) (lf 141304359002361) (lf 1613957) (lf 1613957)) (node (lf 26940786663461) (lf 123157516910646) (lf 26940786663461) (lf 26940786663461)) (lf 56630687899719) (lf 53332690051105)) (node (node (lf 14295127719955) (lf 3195173) (lf 14295127719955) (lf 14295127719955)) (node (lf 4228259887) (lf 139653010145376) (lf 4228259887) (lf 4228259887)) (lf 1053955576194228418) (lf 66527500754985)) (node (node (lf 10404224882845128286226) (lf 12214902838) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825541145) (lf 1761367) (lf 13429788190295175299116)) (node (node (lf 123705863954585) (lf 11274616849) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956079) (lf 120960977551514) (lf 17249018089))) (node (node (node (lf 6198790635083801870468) (lf 141303956250817) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 131953878499386) (lf 128104984289445) (lf 128104984289445)) (lf 127008023044291) (lf 141302345490593)) (node (node (lf 85772108734596) (lf 3277119) (lf 85772108734596) (lf 85772108734596)) (node (lf 62126769446953) (lf 136355548954736) (lf 62126769446953) (lf 62126769446953)) (lf 990906280989769924) (lf 136905372803303)) (node (node (lf 1946378261) (lf 15436128358) (lf 1946378261) (lf 1946378261)) (lf 136901614182553) (lf 999917878962077846) (lf 110621361574202983892762670)) (node (node (lf 11476983971) (lf 15301640209) (lf 11476983971) (lf 11476983971)) (lf 4722659250934311747616) (lf 139103053766861) (lf 876635))) (node (node (node (lf 1679533) (lf 3326211) (lf 1679533) (lf 1679533)) (node (lf 10994736881380318609451) (lf 119860189937736) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 119310502125765) (lf 57181383196708)) (node (node (lf 118209782161559) (lf 3211601) (lf 118209782161559) (lf 118209782161559)) (lf 8855301943827363070096) (lf 14966972615) (lf 9150666052579048063176)) (node (node (lf 14832607389) (lf 11274616839) (lf 14832607389) (lf 14832607389)) (lf 12550750362) (lf 8120901705) (lf 140203773452463)) (node (node (lf 774711505958748292) (lf 102264782405656) (lf 774711505958748292) (lf 774711505958748292)) (lf 9445602263833815416992) (lf 69825498701855) (lf 8523735103)))) (node (node (node (node (lf 1335443) (lf 70927023743041) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 125355600674856) (lf 100617059377319) (lf 100617059377319)) (lf 125907840311491) (lf 140202699612367)) (node (node (lf 139273) (lf 3227927) (lf 139273) (lf 139273)) (node (lf 368677) (lf 126458467762266) (lf 368677) (lf 368677)) (lf 12175328519692063703115) (lf 127558852591782)) (node (node (lf 119309428007063) (lf 3342715) (lf 119309428007063) (lf 119309428007063)) (lf 4362543159) (lf 8265082710607389065360) (lf 7181475917)) (node (node (lf 53328528793625) (lf 15704342535) (lf 53328528793625) (lf 53328528793625)) (lf 864795044787617948) (lf 1117015867454455960) (lf 141303419117745))) (node (node (node (lf 319495) (lf 141304358969585) (lf 319495) (lf 319495)) (node (lf 3837174995301750325284) (lf 131953610063926) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 56630687948871) (lf 3579091739248066953248)) (node (node (lf 84672462880915) (lf 3227943) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449600047) (lf 136354743648356) (lf 7449600047) (lf 7449600047)) (lf 5436448837) (lf 62129454227497)) (node (node (lf 102815008792731) (lf 12885991488) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023593) (lf 51682952798230) (lf 62129856929871)) (node (node (lf 123708011454621) (lf 12482723857) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705591) (lf 68725987057755) (lf 16712016057))) (node (node (node (lf 368657) (lf 9482770506747171700928) (lf 368657) (lf 368657)) (node (lf 128104984289417) (lf 109964048269376) (lf 128104984289417) (lf 128104984289417)) (lf 8486466157489772093574) (lf 141302345441489)) (node (node (lf 30238650343447) (lf 3195205) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751783085) (lf 139654620758136) (lf 106114751783085) (lf 106114751783085)) (lf 7449747535) (lf 136904835915945)) (node (node (lf 4093878293) (lf 16107217008) (lf 4093878293) (lf 4093878293)) (lf 1116994424628641944) (lf 5973401673) (lf 132507192090799)) (node (node (lf 55528088969251) (lf 15704342545) (lf 55528088969251) (lf 55528088969251)) (lf 106115557171361) (lf 1008927827197264028) (lf 2072701))) (node (node (node (lf 647185) (lf 3227913) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 128656283091016) (lf 129204227498147) (lf 129204227498147)) (lf 128107132035271) (lf 15369543845)) (node (node (lf 118209782210711) (lf 3162463) (lf 118209782210711) (lf 118209782210711)) (lf 4026990612) (lf 1712209) (lf 9150666052579047833768)) (node (node (lf 2214846487) (lf 12482723847) (lf 2214846487) (lf 2214846487)) (lf 68723839311931) (lf 53332287234073) (lf 9372026984762365821102)) (node (node (lf 1368103) (lf 119856968712216) (lf 1368103) (lf 1368103)) (lf 13356277955) (lf 69825364418639) (lf 141304358887647)))) (node (node (node (node (lf 1089541) (lf 70926889590849) (lf 1089541) (lf 1089541)) (node (lf 127005338427555) (lf 136350717116456) (lf 127005338427555) (lf 127005338427555)) (lf 1026930679425286276) (lf 9371954918371161194702)) (node (node (lf 1187977) (lf 3195163) (lf 1187977) (lf 1187977)) (node (lf 12684992683) (lf 138553095848026) (lf 12684992683) (lf 12684992683)) (lf 120410282221763) (lf 62129454243941)) (node (node (lf 7969714099905612644488) (lf 1187845) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558569) (lf 8855446076609772716176) (lf 7584129101)) (node (node (lf 53330676293661) (lf 16643981319) (lf 53330676293661) (lf 53330676293661)) (lf 1135012671898615964) (lf 122610379350219) (lf 1153054011731607728))) (node (node (node (lf 1368199) (lf 141304358904001) (lf 1368199) (lf 1368199)) (node (lf 3837174995301750308872) (lf 105565599039546) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 113812943986883) (lf 4722803382616941264928)) (node (node (lf 1946329107) (lf 3244331) (lf 1946329107) (lf 1946329107)) (node (lf 11745452199) (lf 131956831289446) (lf 11745452199) (lf 11745452199)) (lf 630853) (lf 66528037642313)) (node (node (lf 120409073885339) (lf 14362386518) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719513) (lf 122610110881991) (lf 69826572574799)) (node (node (lf 8265006124671624773776) (lf 13422362641) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 96114251527134608856825886) (lf 6510321741) (lf 1153058409375531192))) (node (node (node (lf 1286289) (lf 9482761497348356702400) (lf 1286289) (lf 1286289)) (node (lf 8560118005452542083208) (lf 125357211287616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 48933166964805) (lf 9445746397716005191888)) (node (node (lf 47832447049751) (lf 3211591) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766697) (lf 7449862223) (lf 132506789388457)) (node (node (lf 10537361557) (lf 16912523388) (lf 10537361557) (lf 10537361557)) (lf 4094124075) (lf 66526963769431) (lf 140203907735759)) (node (node (lf 55528357437477) (lf 16643981329) (lf 55528357437477) (lf 55528357437477)) (lf 141300197728417) (lf 53332690034775) (lf 17249050845))) (node (node (node (lf 9961593105864873607174) (lf 3244301) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 139651399532616) (lf 129205167055019) (lf 129205167055019)) (lf 128107668906181) (lf 60480119693382)) (node (node (lf 1253401) (lf 3195245) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 62128917192781) (lf 7449960491)) (node (node (lf 4228112407) (lf 13422362631) (lf 4228112407) (lf 4228112407)) (lf 4362575917) (lf 136904298930391) (lf 7584211025)) (node (node (lf 30239724216359) (lf 128653061865496) (lf 30239724216359) (lf 30239724216359)) (lf 1613893) (lf 123710025195735) (lf 140754603065566))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 70927023841393) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540137507) (lf 100066832859176) (lf 56628540137507) (lf 56628540137507)) (lf 5167980613) (lf 140202833862871)) (node (node (lf 1433735) (lf 3211535) (lf 1433735) (lf 1433735)) (node (lf 1053944579064422562) (lf 128657222615126) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8560226109437932765320) (lf 131407277777095)) (node (node (lf 3246879172297385738248) (lf 3252619) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 101717107859607) (lf 123709085573321) (lf 15772237994)) (node (node (lf 14966595743) (lf 14630838362) (lf 14966595743) (lf 14966595743)) (lf 106115557187757) (lf 136904298930377) (lf 4722875450107657584688))) (node (node (node (lf 1122437) (lf 70926621089857) (lf 1122437) (lf 1122437)) (node (lf 8486322024707362447494) (lf 109963377180726) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 56629748359235) (lf 9371950412022486253726)) (node (node (lf 1543675923) (lf 3244321) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 131956428636256) (lf 1433647) (lf 1433647)) (lf 129207314800843) (lf 62129454243913)) (node (node (lf 1269787) (lf 11274616837) (lf 1269787) (lf 1269787)) (lf 4362543145) (lf 6174736404) (lf 8389435437)) (node (node (lf 106113677910173) (lf 17046757502) (lf 106113677910173) (lf 106113677910173)) (lf 35738356211759) (lf 999920078253801626) (lf 2072805))) (node (node (node (lf 79791760533807327459983364) (lf 141304224686273) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104984289447) (lf 125356808634426) (lf 128104984289447) (lf 128104984289447)) (lf 127008023060679) (lf 123710025179297)) (node (node (lf 237589) (lf 3277117) (lf 237589) (lf 237589)) (node (lf 62126769446959) (lf 136355146301546) (lf 62126769446959) (lf 62126769446959)) (lf 14027432133) (lf 136904835916005)) (node (node (lf 837756402579759250) (lf 15301640197) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288604825) (lf 999917878962077846) (lf 69826438291535)) (node (node (lf 23092294615075) (lf 14630920282) (lf 23092294615075) (lf 23092294615075)) (lf 35738356162593) (lf 123709890977997) (lf 1040491))) (node (node (node (lf 1679493) (lf 3227907) (lf 1679493) (lf 1679493)) (node (lf 58826892337187) (lf 138551351017536) (lf 58826892337187) (lf 58826892337187)) (lf 3837319128084159971336) (lf 9445746396616225063072)) (node (node (lf 118207768879251) (lf 3195211) (lf 118207768879251) (lf 118207768879251)) (lf 8855234388183685070992) (lf 13893198023) (lf 136905372803241)) (node (node (lf 14832378013) (lf 1187975) (lf 14832378013) (lf 14832378013)) (lf 12617998490) (lf 6510288969) (lf 140203773485263)) (node (node (lf 125905424130211) (lf 17046839422) (lf 125905424130211) (lf 125905424130211)) (lf 1153027620096901280) (lf 69825498701911) (lf 2089087)))) (node (node (node (node (lf 1204359) (lf 70927023808609) (lf 1204359) (lf 1204359)) (node (lf 96218610196643) (lf 117659019165736) (lf 96218610196643) (lf 96218610196643)) (lf 97926681079912863791333380) (lf 122610245099727)) (node (node (lf 1695919) (lf 3326223) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 139652339056726) (lf 3288703013) (lf 3288703013)) (lf 1663051) (lf 130857454854342)) (node (node (lf 119307817394327) (lf 3219847) (lf 119307817394327) (lf 119307817394327)) (lf 101167352037526) (lf 132505178579145) (lf 7584178253)) (node (node (lf 999887088878043286) (lf 15301927012) (lf 999887088878043286) (lf 999887088878043286)) (lf 139100906021021) (lf 1117015867454570696) (lf 141303419363505))) (node (node (node (lf 1105927) (lf 141304359002353) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 125356540198966) (lf 26940786663433) (lf 26940786663433)) (lf 47834057990211) (lf 53332689952801)) (node (node (lf 10134659219) (lf 3227941) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 126459138850916) (lf 7449485359) (lf 7449485359)) (lf 1679437) (lf 57731273269289)) (node (node (lf 10404368998033204142098) (lf 12482723845) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639529) (lf 52232641372183) (lf 1957999)) (node (node (lf 123708011454623) (lf 11275477032) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956063) (lf 122060489179290) (lf 17249018073))) (node (node (node (lf 7379382255801213173892) (lf 141303956119745) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 136351925076026) (lf 128105521160357) (lf 128105521160357)) (lf 127008023109831) (lf 141302345474265)) (node (node (lf 1237015) (lf 3309887) (lf 1237015) (lf 1237015)) (node (lf 91880723694654925561987088) (lf 138554572243056) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1695823) (lf 132506789404873)) (node (node (lf 2214830101) (lf 15704342533) (lf 2214830101) (lf 2214830101)) (lf 864792845495894168) (lf 122060220711062) (lf 132507192090855)) (node (node (lf 93469629776035) (lf 15302008932) (lf 93469629776035) (lf 93469629776035)) (lf 4722659250934043246624) (lf 139103053766813) (lf 876603))) (node (node (node (lf 918828892453732484) (lf 3350935) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082665643) (lf 123158724870216) (lf 102816082665643) (lf 102816082665643)) (lf 128106595147973) (lf 15638241477)) (node (node (lf 100615985488019) (lf 3342673) (lf 100615985488019) (lf 100615985488019)) (lf 3825508373) (lf 16040714439) (lf 9150666052579048063144)) (node (node (lf 8117414157133615939732) (lf 11275395112) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 5973286937) (lf 9372026984762366017742)) (node (node (lf 1026913085091496068) (lf 105563317338136) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1597507) (lf 52232909938767) (lf 8523604031)))) (node (node (node (node (lf 1597587) (lf 70927023611969) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 126455112319016) (lf 127005338443943) (lf 127005338443943)) (lf 125907840344261) (lf 140202699612319)) (node (node (lf 270353) (lf 3277079) (lf 270353) (lf 270353)) (node (lf 499757) (lf 128657491050586) (lf 499757) (lf 499757)) (lf 113813212455107) (lf 1071984270166769830)) (node (node (lf 119309428007061) (lf 1105925) (lf 119309428007061) (lf 119309428007061)) (lf 3825655849) (lf 8855378520966094717072) (lf 7181475885)) (node (node (lf 53330676293663) (lf 15704580202) (lf 53330676293663) (lf 53330676293663)) (lf 1135012671898730668) (lf 1794139) (lf 1153054011731804368))) (node (node (node (lf 581639) (lf 141304358969569) (lf 581639) (lf 581639)) (node (lf 3837138962656239321096) (lf 136351656640566) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 98530627489893313900199942) (lf 4722803383716721393696)) (node (node (lf 1220629) (lf 3309863) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 138553766936676) (lf 11879702699) (lf 11879702699)) (lf 6241787981) (lf 66527500738633)) (node (node (lf 120407194837147) (lf 13422362629) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023577) (lf 48384350666774) (lf 69826572574823)) (node (node (lf 123708011454617) (lf 12483436602) (lf 123708011454617) (lf 123708011454617)) (lf 69823216672815) (lf 6241869901) (lf 16711884985))) (node (node (node (lf 630801) (lf 9482770506747171569856) (lf 630801) (lf 630801)) (node (lf 6789194545579406164104) (lf 117660629778496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8486466157489704943750) (lf 123709622460577)) (node (node (lf 47830836387863) (lf 3227973) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751783081) (lf 139654889193596) (lf 106114751783081) (lf 106114751783081)) (lf 5302214727) (lf 128108608430249)) (node (node (lf 6241361941) (lf 16643981317) (lf 6241361941) (lf 6241361941)) (lf 1116998273120665752) (lf 8120901719) (lf 140203907735783)) (node (node (lf 3020202019) (lf 15704662122) (lf 3020202019) (lf 3020202019)) (lf 141300197728441) (lf 1135028616763637916) (lf 1024093))) (node (node (node (lf 385055) (lf 3260681) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 131954818023496) (lf 129205167038635) (lf 129205167038635)) (lf 114912455614601) (lf 127558718357668)) (node (node (lf 6715326495144419672198) (lf 3318163) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3758391316) (lf 53331750412361) (lf 9150666052578913616040)) (node (node (lf 4228128799) (lf 12483354682) (lf 4228128799) (lf 4228128799)) (lf 4094124077) (lf 66526963769369) (lf 9372026984762097385646)) (node (node (lf 25841275035683) (lf 123155503644696) (lf 25841275035683) (lf 25841275035683)) (lf 13624713411) (lf 69825364418591) (lf 140754603065566)))) (node (node (node (node (lf 73733) (lf 70926889525345) (lf 73733) (lf 73733)) (node (lf 127005875298467) (lf 138549740404776) (lf 127005875298467) (lf 127005875298467)) (lf 1026932878448541828) (lf 8265145767599913156766)) (node (node (lf 1319057) (lf 3244315) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 139652607492186) (lf 11879686309) (lf 11879686309)) (lf 129206375243971) (lf 66527500755045)) (node (node (lf 7969822190145161576596) (lf 1089553) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558553) (lf 6241853509) (lf 7584129069)) (node (node (lf 53330676293657) (lf 16644104312) (lf 53330676293657) (lf 53330676293657)) (lf 35738356244535) (lf 122610379350171) (lf 9445818464106941382832))) (node (node (node (lf 1630343) (lf 141304358772929) (lf 1630343) (lf 1630343)) (node (lf 101716168335525) (lf 109963645616186) (lf 101716168335525) (lf 101716168335525)) (lf 118210990497987) (lf 123710025212121)) (node (node (lf 172051) (lf 3309867) (lf 172051) (lf 172051)) (node (lf 16040452267) (lf 136354877866086) (lf 16040452267) (lf 16040452267)) (lf 761933) (lf 66528037642281)) (node (node (lf 102815008776339) (lf 14630469637) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184567) (lf 122610110881943) (lf 69826572574767)) (node (node (lf 8265006124671624741008) (lf 13422960712) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 96114251522628260181950494) (lf 8389402717) (lf 1040509))) (node (node (node (lf 1417361) (lf 3162371) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123400) (lf 126456722931776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 48933703852103) (lf 8302034753247350751392)) (node (node (lf 84022336846697872777953286) (lf 3227975) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132503030833321) (lf 14027448523) (lf 136904835899593)) (node (node (lf 12684861595) (lf 17046683653) (lf 12684861595) (lf 12684861595)) (lf 4228341803) (lf 53332287348761) (lf 140203907735727)) (node (node (lf 6778331173) (lf 16644186232) (lf 6778331173) (lf 6778331173)) (lf 141300197695665) (lf 53332690034767) (lf 17249050813))) (node (node (node (lf 1302673) (lf 3260685) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 119861129461846) (lf 129205167022243) (lf 129205167022243)) (lf 128106595131529) (lf 60480119693350)) (node (node (lf 18143619768341) (lf 3309933) (lf 18143619768341) (lf 18143619768341)) (lf 34638307581975) (lf 62128917192777) (lf 131407411765419)) (node (node (lf 6375596055) (lf 13422878792) (lf 6375596055) (lf 6375596055)) (lf 4362575901) (lf 123709622509721) (lf 7584210993)) (node (node (lf 56628003282983) (lf 131951596797976) (lf 56628003282983) (lf 56628003282983)) (lf 4899512387) (lf 123710025195727) (lf 140754603065566))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e3e1c083cc96ef2e3c3d18b76979b17ac3f94bcb888e152a5e4c7370cf92f1e39b869d0cfd2f1610c869097871dac3fb4bc1888e1a3a5dfc1f506212ef62bd8548977717f42a44bb98a262ede37487a0976b15c44ab4bb38efa18f25d8c2bf06d92ebe223854c971f15442b58b8f1285226e485889a975b1dfc1e74bab8c2216a25d4c6070ff52276487889c974f0f3c3c2863a974b0c2c1eb836697470a043814ba185c60faa5cfc6a50cfd2e761c082fa9737183c25385ae97330e2c1b34b978b7e14aa5cac7570ff12e4e10c830c9723176c2a44b8f8c0e15225c6c6130a9d2e2e1a1830c971312a42d74b878eae1fda5c2c39100dd2e0e5be8946970313fc2344b7f8846153a5bec025004619b25bdc6110a9d2de6215867c96ef257c3df895a916b241c45a4b758d9e1d5c34b4b738046008417b4b71886a14c426e867c96df108c2984b6d8f4a251a5b5c4470d292da64448b67920e237a5b2c5ef086a14c25b1c4230cf92d8601280210a512d7e3ab879e96bb0dec1794b59862e0bda5a9c40b0cd92d3e3b684ef01212d2613f8708967f084c36a869495fb20d43fb486590ca2a943e38aad15fa1f0455587a70ff22a844178b48965b1a7458ec2010cfd2bf64328aa50f822aac3e38aad15fa262c4e587cd15222cfc15f83650716296c1c6875f154e1db455186170e5e25143d387a306da2a845548145163a2cb40f84afd95fa219455287cd15222d3c27585a4965b0dbc1b18b2c969f219455287c7155a1f0455587fb0fbe219455287cd1522272c4c5836506ce0afc0a18090969b09bc1b44afd90ca2a943e08aab0f9a2a442e689cb128a173c037838d13160d941b3826f02862bf25a5c42307fa0fea5a4c70b154d2cde3ae8b2b905e1fda594c0dd01b62bda593c70b15412bf657e809090cb2d4c5558b29155a2cac5938b37150221943d38aa0966f1bfc13e89cb13162cbc04884e910012cbe30d880096532c9c595827f131625143e48b29169921964e5898b165609f45938277128a2d4c5558b49071e01bc24d809102e21314257827f165e006c052838b14b60dbc29686ff139226244a18b4b1002200c41685db031a2b6c59b85350a620bd417980c7018a07640f0805b10f221ec430886510be221444888a5000e037c0d1842f079a0e9c03e4b4996a62aac5ac87e5169e20bc5a44b5b816e0bda5accb2b164e09dc4e58945098a01bc5abc16106cd2d5643c8b3296a72c9c595827f04ee272c4c589450f862a4425484a1003601bc5a9814502da0d9a5a9cb27165609f413f89cb131625143df87c3155a2a442548b3f00362d460a285a8969f2cac593827f131625144198aad0f922d3654884a9003605141b34b4b96562c9c37f827d16962aac3f28b290ff22ab25a5c9cb13161efc3e18aad15222cfc3fb4b4996562c9c37f827d1396262c1b38b490f46216c400818b09d202425a4caab10b21f0c40085a315212d1e06c8302968b102c2aa8524966b08041804b338e3e016a593cb2b04fa09dc4e5898b128a2ccc5938aad0f7e1f245558a91028604f4048806f0e02173427885a4964f2ccc4e5898b164e2aac3e18a9102862cd2593c70116562ccc13f82771396262c4a2872f164e1d443b08135027e062c0c48aa30f4e1e8c037801b15c219f421183fb0a9e1044540842d14dd2d0e3ee87f6968315442a28ada966b2c9c3804b3386ce2cac13e89cb13160d8c5998aad166a2aac3e18a910b5e2cfe30b861501212cd65998aad06de272c4c5838b14b62cec55387a30fbe1fec3808aa90bb61cbc5938761065605c430d818d15462cd459ec0bf05e92cee4178b398ea21fe259bc313062a0c2c5164b35950227244c489430d4a0cac56e85310cfe0bcc21a843303ea070c003831110c628b4432820915e52c3600381e116192cce595836304ee272c4a287bf0f922aac548838f00de17342d64b318b9a01ba595cb2b06d92cbe4e589450952127c54887c315560e3c1c6806e96531efc555838f16512cae4e5898b06ca057c59581430e062c9c5568b290e0d2cae1b28a910f862aac3e48aad0e0e272c4c5894506de057c1c5838d14b601bc24f849b165604fc0c5801b0e061cbc3a88761154e2a8c5968aa9105a1fea596c32b0d4a19fc17981f503a2073a595ca910f922ab44e5898b01221da43814b29939625143df87c915562a441c684a100dd2c9e3b4876701212c9602d81a310f6243c4524b23910e2c8602d8b1f90ca21ea58ec98b128a2c7400d8b1316312c764e5898b039e2c7455287030e0e13ac1608090963b07d41b786b10f822aac1c58a5b06560bcc0ef8a1304262a8c58dc7310cfd2c663858aa4962f218405f8b1590be001a589c4a90e0d2c460638b0f800e2c3602d885f121621e2585c885121623aa584c4a7160f18542d24b05888e1512581c40b14dd2c06403880d15561e8c5544aff89460fea57ec7c70f9a2ab4548861515f7200427585a515f31f743fd4af7840e082457ac00700fa218c487888695e7221c03e4af187ee1c02577c2150122027404f89ab15db0d040914aeb81da152a574c44715cf086434a4ae595ca2a042b98a6a95cb15742b08a6e95c70c6c1958a2495c32b7c55a8abf0d3a2b3256fcadf155e1a945594adf8d3e1ac455e4adb95b62b762b4855715012b6e545855315512b660a3800900dd) (q (ReplayFast.packedGroup 6 0x108c1f883fd018e001c243885f10ce218443488a311d6227c45e812f19420f040d086370c6a209425a84d10a0532864ef89b3063626ec1a8839f06e220a437486d706020f2c1b089db13a608243e782cb04d51906051809d0106259c030892108ae107c243463f938616c404f809d0c7e190465089df0aae149c65ac0b7023a32ce06289aa9963027c04e8313066e048c4d54caf8aae3092656c9c31942277c2ab86410b62309c2ab809f013a0474655c0b70a4d32a60cf86369943270c04e8641013e328409189ab0ab2329e2d88c24994319044e185b1013e02741898ca3135604741a6834b016e26bc65089ba994b077c17b4ca38ab23092650c7a30f4a278c4e7838103be0bea64fc2cd0475326e21184848c83176c3208c9b139532763d189de9937270c2a98c928c83033c4e185db0c8232544ef46418bb6190406789c3193626ac2ac85349937027c04e805d1242326c07283450196049264dc0cf013e027403f8967136603ec00a80af01660494189834d069626bc4dd808100be0c14181820107560e7c4e989e7136e1fe41b68761050532660678c97938632562ab85349927033c29a4c9181b214d2647c0a3014232363a8879c9917102c2924c898c02198a643c72f0cf9305e050809d0686305a642c423090d320e39787f69903065431d4c2f814202741898325185d31fe10f869898fb087c34a4c7b895a16ba63cc0a1013a1a6c35c8261135d31de25685ac98eb1d0433e4b8188162e02639c0a1013a0d0c1304c71885a1a02637c3b507d20e2c4db4c6d8e5e19fa635c21f039d1006200842508c931a61cf830298cf08043404c6586260c12060c19901820412631c0071166218e487886298c3028c04e86d7088e121a62fc19d16472c8c03e4c5d85260a3c1e84c5b832e0ea41e74c598142027c1958c5587d626ea627c0c105e9312e0628528988f0dc41e64c3592c6247404980d101aa2bda615c55113ae30ac3d187a713be273c61a89bb188e31344e98c4f13ce315462589ae98af07d433f4c558d3e028c050807f00ba077c38589db105e1e743f2872f0cfe07d410089b318a226dc1b387fb062202cc2cf814898a30cac1b882f29897313c4f3855118561e8c4ef8c3513761e9c4e78c47189a274c34f89d701460284628867d18aa20bc62587a098ab30ac3d389cf186730cc4eb4c53965226ca625c6e9105e26fc62587fa98a31cbc39887f9105e276a627c7c713ad31363d189df0f4e273c4eb8c4d0d361ac44ed8b5f0f8e279a5afc0a3014220bc5af4c4d8f4e273c3d189df0656275c050809d189a07440ef89af189e096c3688c32989f020402f81f50426086414189b306020e7c1b289b6989b028c050809d16a619b44df870b07fa276c61e87a1090e20bc4228423088e279c4e589c30bce14c2623cc2b13ae1e9c4e780a301421f7c623870b13b630f43d04c479856275c3d389cf0fbe311c05180a1010602043bc879d1865311e62389d318561e8c4ef87a7139e30d44dd832b06de15443ef8c210146028404180810ff61fe439787730cfe19f43d081f5189626fc37489af03be080417d89b3018a0c2418881151355312e205842d1386184430389c7139616cc2924c4798561e9c4e787df188e275a624c6d70d1d311e3fc87571865311610c83109887274c620c7570f3930d661589d7186a0e2c3e789b6987f21e402d4c218146028434d86b1184130d64eb8c35185530f634d86cf0da226fc4d78c3b83be2d4a61cc0a301421e8261bc0a301421c2c4ed87a10eae1a6c33e89d2986b1e9c4e780a1013e0fa44238c338e16276a618c0a1013e0c4c1f14c2f84be08644d94c2d87fa121a58ac861162930ae4eb87c113c530a62168530984f26ac612c0c50a4d308e35889da98431e844ed4c1f93ae028c050870d13b61e844eb80a30142020c0408713139e1b143ce87fb0ef1307606282f491cb242c472439987ee130c20f4397873201a41cb4c1b8a221e8260cc33b182f086412f4b8587262e1260ac75b043a1a42609c33b06112fe62278bf89823132c20c4c0f8996107a606c75b0f3d302e6058a730d76285a605c6a10d462832604c54908e6153a603c18507d12cc62e78b308fff1d7c3ff4c058eba14243cf4943868e06dc09149239286248c493832f16e5300e2c4866497ff11143474b778d9e1a42491c923126e250c2b68b6095df0b8c1f24923924624ec5fe894292472ddc491804b1286033c48b858317fe048c2a585490886061c5778c0186362dca5ffc02300420c4c17b4bfd8aae2d825fdc69b0d292bbe4958aef061d2fe63ac868e97ef1b443cd4bf588461a625f4c1f506012db60fa86909287255c5b98b6d17d2250a5f9c1f50619250e18987bd0f46256c5bb89230aa2162c4a14b6d96e6255c5b68313062a24ac5f8c0cf06152fa63d1895b0f4a2fa44a34bef8ea22bf25f6c5130e9e1e5a5f4cbe90e36254a5f5c02300420bea5f4c69b0db22e0a5f3c07d07762f96445890311992f8e0fa868297c31a945efc42d0cf92f762e487e491eb242c47a4943972e250a5edc2d707c52e5e0128021172d223e47c886f80fa21bc4474bd9879e1e0431d4bd789fe18ea5eac1450b5d2db64998843109a256c4a9871b16d92dde5bb8b6097a713fc5dac5db0c752dde2ac8bb5019e2ddc49d4bd1828a0db25e7c69b0f41) (ReplayFast.packedGroup 6 0x272c56d8d430b1e16444e780a3013a31bc4dd852507fa1034243852704ca279c42f882f1a8d217e2d88bc9184e33bc2e489cb0a5a2b6c4ef8d430b22163c2118c6f1376273c34f88290a4a103404e80a307fa121c293826513ce10d433c8963012624744ed86ef10be14d42f488870cfe031c38f805b10f2242c442807d058e1e1c31789630126247438f878500b621e4485888500fa0ac419583ce910f20a44b180930e7601f4443890f10f62ecc049891d033a2cca42fc0b7184e277c67785c9139620a45e48433086a14b456d863f12c6027c04e8093123a16c4067852f014e046c31b8341032e26cc57b867f0e5e2d0a132c0b713be273c4148433086a1a7c33c8963013e0274049891d0bce14d43198637019e029c0cb819d023609944ed86ef0e6e0d04629867e84cb11644b18093123a1dec3748503135e23ac476890b121e217c442887b000e01f402d81fb03b209940e34c6f99de309c5e4852d0b9216c44ef89cb15b6350c2c785910cf2028c04f809d1a92279c2f385250a6a0ff406784870a4e02dc08d833d068e26cc63786ee9a9319e405180a1013e02744198d490a4a0ff424386ef1a970d1c1f54d499066351e6478c2a9a8b20cc62c4d43939e1a7c4b18093123a14941fe840519ce2dc4340853703ea033c5948d41862226ca69fc82d0fed339e051809d084610b46734c278c7e017403085b10f461e944f185d9139e3414051809f0cca15442c58c269a7b09fc3834d3b8f4a273a69cc4a90e0134de38d89e297932f244ef87a31a6d2d660ef8b589a6f34dc5e489df13860174030857d0bb134de31f8bc913be278c051809f00ba01842ec8665106e348a60fc6a3198d2f264e18bc9183d344e2118d12983f307c68cc9e71a171efc4f14ca78e822c72637c9e719de17244e5880f0ad2274c4b18093123a16c44238c6f1872342c699869b0fe617b42f5867d0cfe149c29283f1014e2bda5e4c9c31a32307c4f389b30c7e2f242a2854f019e329c699c31b06052f265e489db084634cc69b4d1993862f244ed863f1a32153c2a48d390fba028c0508c2b0e9e1e7269cc4231792276c69bc9d30fba342c61c8d358d3619f2699c0a301421f743ce86870f4134c63a78c2a985b30b42924d198b6233bc4e185c9139615a40768c26983f2f244ed863f183e20bc6478bcf170e1fdc4e9872f0cfa108c615854499e7033c2a74c1f93c633cc5e489db0c7e20ec3fb8751183d33ce02e80610bb131ee00b80b318f533164d580ed1365329e4d980a1013e0ed41d589b713760e2c1f181151a2d2f2667989b3194e18fc050809f1792153c06787dd0fc60c6c18187fb07d2279c1d589ba98ab0ed462a839f13ce20cc4dd4bc999de329c2e489cb198a15442118bc9088e26fc35e8d189793108c65389d30d4a18fc3ee8bc913ce321c3fb4d2d818a14aa3c0c781079d33ce6778ca70b92272c66285510c7e34b42c180ed137e153c35e84ff084633ca697c40b08c134b64d58d2b8b623282653ccc500ba01842ec857f194e26aa694c017089a03dc2a74d258ec21fda653ccc50aa2329a689cc870e01331668989e30c7e331469289d29a4f102c2954d258e1a275c6908d238f7e279a690c7611001331668989e3198a18fc2a287bf13ce347e5b18d1d8e5e200268dc34707c5344e68989e70c7e33bc2e489cb0ad233142a284231792274c22389bf1a3313fc679ccf308c1345e03f896701ee345605983669a2718fc57c4d11833e33f2687c19f066e33f60628104998b1af466289be99df18fc051809f00ba01844e38cef0baa175c67e87c913cd343633e84230a892e1e4178b869a17028c0508cdc98df028404f8c6e9a131a745e44cbd8ab632f2683c0a301421c4c3cd874f13ad34164258cda998b028c04e869b0d4a33142454d03885a340627f846099ff15b42924cfd9062199267dc8450cc933e61fe852499ef0c0c594830098b30c4c62c4889911201f267ac42d0a6d33c6067811a99df33bc2a885b119e2149c2928cb30b1226fc679c40b196d33c602e80610bad33be02e80610ba92f3e05180a1179d33b6423879c985f0ce461789ae99d720cc3fd4c558142027c1cf8c5499d3005c0a28c7a99cf12144df4ce5819e0c0a671c6ff095933860678538991b32344eb4cdf839a0a0a66ec72f0f39336e38d89da99b31ddc3804cd786de0f8a66ac70d13ad334e38589d699a3027c04e80ed068a048a667c0a1013e20cc1f54ccd8e6219f2665c82509fe15cc3194cc9819e152a654c72f0ff119062bb8ca88c7f018402e863f0c82181c30885d4998f077c3364cb98f121c02434c0a301421e6a320c9e70c8232e4030805d0baa167c3f187cb10d1331622389d296d32da403e4cc38146027422386d30b02122a660c0c505ed32fe2b38cbd89fe18ca65dc1df05e532e64f3863f0bfa1f244e34cb78f4e273a656c0ed067a048a650c5711849227e07681228c8318fc030805d0bb217f42eb463f810601fc320863f0c4921a61b389b68c83018402e86410bb218042eb4861829e18da320c07f010618fc30f859f0b3a165c4e189cb195a176c2d880a1013a020402f8c2b0f461e9c3ee87e3191e163c2c887010e0e03f43b08367136e0a0400c81c10396073432086ef04ae0d044d9845913be154c4b1891d0146027404985350a62149429380a701ba))) (q (q (ReplayFast.packedGroup 6 0x243a486c9291219242e498890a920f2504483409192420242481c921120523de48f88f68073009c01c402f923200ba468c01d11a125fe0158d8c92370adc6f84051804e0142026c0270099013e013804e808f02540234045812a0112024c0950091011e0188046808b00c4022404980620122048c91b0121004e009809080230044048400f801e024200dc99b003525ee4c1801a92ef25ec00d497392e6006a4b7c9a3003525ae4c5801a92cf267c00d4965934e006a48bc997003524564bf801a922725ac00d49119326006a487c98f003524364b7801a921725dc00d4907930e006a481c967003523de4b2801a810f021c00d4085810a006a01fc03f003500f601e801a807300e400d402f805e006a468c91700350226044801a807700ec00d405b91a2016a003c8d1000d2266468889880fb23dc03e487f920621fa436c90310d921ae481886a91c3240c4704877920621da433c90710cd22be48388ae912b241c44a4875920e21d2484c90f121123f648788fc91cf243c47348bb921e22ea456c90f11592236485888c9173242c45c48b1921622c2448c90b11211f4e48887d2921324343e9488d92121f4a445c9150fa5220e48987d280fb223403e487f911601f202dc88300b521f643e805a90db21fc02d400790da001a435c86b000d219e4338006986f1cbc61b4d7d8e6e35f26acc5611ab12ca60198b2895ef00d457b4d57807e355a694c0131a511906414864081830ca40604be18e622f826c8c34d1b2136161a68d849bef0cf46a14bcf905e2f3a5a7c03f169d038601980e085a3026416841a1812e06820d1c09703450b3e04c82ce83c7008c0f140df8066037a106c0350419082e01a820a886f00dc21b443b806e10ea21cc0370871103e012840e8a03026c2804047803e011a022c01f0089140e04d85028093007c0244d8d853636326f8c0a11be133462c28cd0991f20bc6474c11805a304260bc6d5182d303e0168c0e8a37028c28d4457807e115a228c03f08a1115601f845488a700fc229441d805a1072028c03900a11476051851c8a2b028c28a45198146146228bc0a30a2d032e01480ca85cf028417342e581420b92175c0a105d50bb605082ec9603204c58041b9813e06e20dfc09f037d013601c804c809f00e402741bb813e06ea07bc03b01ed03e601d80f8844f00f41134223807a088a07dc03b01f510660168418819b00a406642e981420ba20f9c02b03e506f604f81bc845300f41144225807a089220fc02d083d106e016841a884300b421041f1805607c20f7c02b03dd07b601581ec9ad7027c6b54d8f8052363a46fc4c311bd0e6601683989beb15f42a24df38aca32426f8c29905d137be0cf8329079937b60b685d91bd701b41ce4de98096048a6f3c4a70b49379625387069bc7113c34c4de18cc619740db85929b6310b46d84ddf89e2138c3cf4ddd8f3213943d04ddb894e37663b187009baf012c2454dd5894e13ca6e9c319168d3746223854e9b9f0afc1b24dcd809604926e5c14306cd37260c183669b8f062c1b34dc58a22198a6e1c27706c92216442807c9b83126c3804dbf8c021fea6dec60d0ff536ee27a863a9b7319ec1804db7832218f26dac29505e536ce15a82b30601220602d88f7110136c62f885309b5f16542a446578cae1e826d6c18707d536ae1fc87009b5307d46d3c0cf060933ce67983049b4b0b8c374879897cb2f9403e486390c6001a6d1c4230a992c7e167805b163e230a6d0c1f50d29235e48388d69b3f0ab415583009b3b09f41b24d9b83a219da6ccc36f06c9365e1b78d95816e0bd26c9c8ed11ab243c46a4d918dd616343de4d8f816205740654d8d839607c26c5c04b0235214e1c588529b1307341b24d8788461a3a6c2c04b0b1a048a6c1c04b091936062f385349aff081c33f4d7d8e721cec03e8be5077935ee28787a09af31bac2c087bc9aef140c585cb0b00f935d613f83649ae710fc2a54d7183a20bca6b7c18906cd35b630888009ad7060c0ad81ba9ad30b8c3cc4d67909e359637587bc9ac712941fd4d6188460fea6afc2bd0e05236e48588da9abb08641844d5b843e0c426acc42d0a71355e22884e109de1e6a6aac5d10ba601ba6a9c5b30bc219026a8c5e50c7613442984d4f87ae0c226a6c06b00da0e526a4c5530a49351e34f86809a8703a41854c6f873e0c02629c75f0ff1309e2b38c8a9767186c3fd4b33933e0242442c90b1109237e1fb84ac90f71774298487993a609944f18c2713be273c5e485b10aae149420589bf0e36276c3678d0684cb273c132863f184e277c67785c91396274c43d8bc90a5a2b6c051809d0b62149443c83fd081616444df8485091a108c34385310bce20044f3487b901e20944f38b8713b521e64e98bc919de14b461385c915b6272c2d8852507fa103420584050a4e21ec2f3887913cd21ee05b89bf01fa274c4b180a3013e0274049891d0a6214d431986370846033c2688175029e121c08d84390dae0c4c46e88df135e243c483887b114e016c0d088eb83b6221e1be82f290f318fc5c389db19a61d845a14265979233bc2968c270b922b6c4e589df139e258c049891d0b621a7c6a1859101fa099429284050a4e19f45b886810a6e14c41598b29014e17a442fc07d01be222c481889684cb2f242118cef184e14b42e485b113be) (ReplayFast.packedGroup 6 0x2c5e58b8c3e9ef31c2c55a4f778efe08d27bac4071ee716dc2924f718afe3a227b7c32f064e29927b6ce4b15253dae0628ca49ed315ec58243338666067c1e74f6783aa02ea7b2c1fb0cfd3d8e1fb84c308353d7e38f8b2083ef1f143e58ad70f4607da795c42d08c13b8638e871f1d0f21d443e41f78f962b5c51089e5134a257c5568ee115aa0cbc2b48ea11e563d7c55c8e3503be32ec72582f706ba29a406280bf16a619b442384bd080a148c568887d10da21d443388a9008e071c11e81f70f0a3a1c7b0c63302f218f27afc7cb1ebb1e9c56b4f5b833a055c31b4f59884a14c27abc70b15953d563be863a9ea73cdc0d14f518e362a827a7c32d18393d3638d89f89e97026c71e4f498242048c0b181bc9e8f1b4c5e04e6d86e239b27a2c4e709593cee79d85a49e8713f43194f4191fe1cb279fc70b158d395e31b863302ea068427e8e569e7b156c27f8cbd02a618ea79dc18b0b593ce60d08f3790fe22a279ac63b096e18da799c2210d313cc610d83089ccb00dc0188e6512f9313e3648bc0896712cc249437986f2313a797c7dd0b513cb604d80970c793cae1978ebc9d0f38f47434f2989821452793c40708d13c96742867e9e471574547417b93f228bc5418a711dba2aba055c17b015604ba790c1810bca2bca78fc6a30cd93c76008890c9e3700444b24c01980224aa78cc0a70a693c5e17087a09e2b03b40904f1385e639e4788c1d3161d3c3e05585349dc33b841ac8e109e1b07d45e34f0b8dca1ef2784c4db0a613bfe4428eff15e53c1e21184609e0b15a44428af31d46149c292840d080a30fc05e88629e07102c2324f018d9e2f0205dc569110a2bcc7518527018602ec77fcc3f0806218a77ec4470d313bee2d887e49dc33b8477b4ef98e822a9277bc7cb15593b867708ef58f962b5a779cea31d293bc64428af31112219c61f8ea308053b960e682809723033c5c84ee18f9628847708a05065a031417b81df1d4d3b863e58ee51dc13bbe06380bf187e21f458a8eed90ea3bae0fd8ee9808e08e2772c7cb14423b945348e4b1d4d3b9e2d88cf89dcb1f2c510832f0ad239e475e80fd13ca26944af87cf0f4e2ae471a81df19762d4c33682f706de0d742068523080a02fc61f805b10fa2c544808875038e1cac02381f9047a28ec1628785067a18f40c883ec9dc70dc46f74ee18f462b5276fca69073e28ea76ec0ed1797160c5e54edb843e113c75b4ed9881614a276bc095013208f2157c2af056608d276ac5b11da70bcc768c36f0fc93b362b48ecc9d9f1e9c4e64ecd910a22245798c3f1d46100c4338ecb817e149a201c4030a493b2605f852899a326cc4d58cd113853b1e39b8a5e9d8b09d43814ec386e23b060cb83cc9d7f078c38e82d09d7b0de475dc0c705e93ae60c383e89d6f004c007803c9d6b010c2344eb3956a3ac63858acc9d5f13a446f4ead888e1b3c755c74f0d1d3aa61fe85289d4f1e9c55c4ea58f4e2a4a751c5c10b7a2c82750c32f1cf13a7e3d38a9c9d3b108c6844e9b8f462a6a74cc5b31d293a062de8e809d2f03b408f4e958ad63092749c72b00b62402748c70b15313a3e4e8899116453a360cf81089d171c2c568445d88ba116c3194e8981da1522743c1a10c793a160ff81fb15e93a0e44288d29d0313ec3194e7f859a0f2a73ec33d1cf703b41854e7986ee076c1794e7791b6234a73acac509fe29d2739c4f50c6539c62a9855514dd39be18e83009cdb0b3419383ca9cd7324451a4e6989ea1cbc3cb4e678d8e1a3a732c4ff08cd398e04d80970c7539865508a830bba2a4a72fc9c70026003c0088906800f103c00388d89cbb1c2c5674e5b8f961f4454f4e598342395e43688a89cab1e8c54e4e538b7a394620685249c9f0cac1978a0a9c9b0cbc18d8a069c970dc44cd4e498f961f245214e459c8a391c54885f11501391e2f085e714fd39165568a8f0bba2a7a721c2710e09390630c861b002538fe27184ed09150dd61cf8375079538f627e84f9164538ee4878713122d38e671c8a07067227aa71cc325064627a271bc18b029138d655c86b9144138ce0c381ba9c630afc16081ce9c5f087434c4e2d84fe1c0a715c4e90e0138a6367868e9c4f1f143e08a4a9c4b00fc01d854a9c47138c28d4e2189da115a70fc7c30f822a5a70ec3a5076a289270dc18b028d386656587131571381e7038ac50e262aca70bca211586319c51d4e1589e21ddc310c08b0c491876310808d0c39384e04480850c4938463e287bf14a5383e0c680f89bf337e470785730af227da707ca6f0aee27c26fccaa9140215d453c4d8d9bf23632706c18d01f5382e35a86bf1569014604e80509c133824503831f13d13826199831d13d5381e386871b156138164ac89df00dd380e4fa80d9145537e66fc8a810aca27da700c0f3061537fe3e18dfd8f8a290a6fdc2990e0537e62ae857713e537c64b3855d12e536365548a8b0abe28024d3c06b028d268e01f803d0d31264e0e58992933f1674380499b864e32ea4cbc4a907f5264e14d81ec931f0e7c4c5c31d1669261e18e82010476011c4c1c55f192125ee2aa8c2892ef1a7c5be401b92aa006a4b9c93d12f525be49a897692d724b44b9495d92ba25ba4b3c94512d525964ac8966928325844b2491792a2245a48ac9391229244e492891292232534488490f9292)) (q (ReplayFast.packedGroup 6 0x231a855c6b11bb31e9c4a44bd3801a002c00483472162006c1de8961215625144079003071624b43d5891f00ca018c0148027003a00ac856811b024206440d5855117a60b5c1b38365050602443d38149099e129c4a486b1216609746ec89110dda1cdc5e3867d0b0624f42f38433216b2ca429a50b3801637641144bd3801a002c00490b100362514801838b00ca018c01380670056095c130836706ca052415e8283012208a425386d70ec61a2c49c851d17a613ca858d003215f0e2c577c84715dd42b61de8961068e42ac4a2880f20060e2c496831b00ca018c0168027001a002c004802b019e0c140fa836706ca095c0c482b705c603ec0a482830122006c30784a70b4a16c42b490ad0322043c31e84f509fe24542218484a15b0e2c3ee83e6a157400c1c58849215306dc1f35003877a400c49850a58f46257284fc34b1f814266006800b001215f42c58587127a244c49c908988163fd2801c7cb12c13f0601480271f810ef6004800b001a42944ae909f0bb60ef449687f9107e20f44a2801b2152185c3088615127a383404890990052009c006800b001242241ee83d70236400a844c36504fa422284cc0090016003484c50a98012002c006909312b9429e13e8090a14b0ef485050a396ce10e2850c8330ff1427e1de8800a13b1c3400d509b81ba14d284cc931203b1f144ae43bd801a002c004901d077a25cc30d87fb106620f44ae801b2112424c006800b00121f144859097828642442d743bd925a0ef480e50958c2e16922d5c1430b56424637f836ca11f012408343bd801a002c004908f12ca0c6c0318029004e019c848892503560ef43fd860d0c2e063408d8347121a42544ae87a7129217540ef8ed2a12b0024006800b21250ef60d5852d0fce00340058009107e20cc3fa89451be225741de8535019e063c3e2890b0286424e3e18906877b06ac18d81710782003400580090bba179448383bd019e063c0a187c512610ef648f89191f960ef41815091801a002c004908f12ca0c6c0b887e70782247c48c856501b23f2c18190910ff620fc419894512ba32442f283bd90fe23343e283bca123176c6f9508f801a002c00488390ff6176c306861b031a061c4a2893d200600a4013834b023542363b090898e1a254280ed01d057e1da44a8800d001600243e087cf12ba422c485501d81221d743b3901d001a002c004801b2112254282dc02d004e003400580090d361a9c82d508b87160d92844c00d0016002438690878f4e257280ec0910ece2544006800b00121d7480e508585760b9a841c5db10013b0e1d18ec2a077033c076903aa10316c42934bcd8e7a2f3283fc73d0bea1fca83ec5570a4d41ee2ee8cbc82a30f3c0a883caa0f320c43fb5077858e36cc3c35075896a12dc2925073a0e20f340a9814f0a4d41c60ac81550a4d41be2c18548a0db07d4032802700560a9c0fe820905d224a44a686d704b541ae3c383c70c7938ce1a38e32a0d31db40485067842a0c3a832c39f1261418e0f08886a0c309f438141038322033c01480270aa2040c08e8924a0bf0eac180505d801a002c00486170f9a241a82dc487122941663898950a0af148c17b505585ee19ac295503d804e00ac81e50538a261232828c4471299413e3058b36a09b1fe43fd904b8ebe1d74824c60d0121411e7fe87faa08b176c64a5043a04e25ca820c0cf0322046a81fc191079940f61718260a077325449e50398ebe1d7404850378b52241a81ac065004e00ac12e826105720ba2819c5db206333ac4b0502f801a002c00486cd0dce40b64888c1f121940ae1668234a053080411a50278052009c78a50258e362572808c6d920222522811c42d199940862ac8c90a03f04940908185037940764a4901b8e16006a80cc5531849405e3698450a02b20e43fd50138e36006a808c00d00160024373900f99762432806cecb03c20764805c0c720131034803c405161d401638d8948a007260c4895001831216a27ffc029004e06ac074811a9ffb061c0de4ffb8d5e1a027fcc6e509192bd6219843515e93fde2ed85309feb15646254ff38a26122a7f8c3f508ad3fbe28986669fdb03645024feb83be28827f4c367053a0db27f3c2cd0d7e1e1a7f2c3031f960ea44424fe3830e06e27f0c8650fa229127efc7c51fbb21945224fdb9396004400789669fb316a42d7816d098a01ba586c1d916193f5e01b8b211f9d3f5630c8fd38ed620027e8c18901ed3f3e26c8fcd83022bca7e5c30305620c127e4c4250a6d3f1e05c82f49f8b1b8c02584889f870044009803a9f8306dc0924fbf865e32ea7dec74f0d2115e62bc856315153eee0ef840b1e3d3ee604d809508d226f27dbc5110ccd3ed6170879c9f6721145ee428d838a0a341354fb18d6228527d7c0cf19293eb606281069f5702fc4334fa98e361e944e64fa78e1a2b1a7d2c5570a613e8e35f823a9d2f0cf474b4fa1858e0f2a7cfc32918393e7623783f508353e6e3858a869f33031476c4f97911e17e27cac70b14653e4e3d18ace9f2318243028eb69f1f02dc2944239806200d44c681df04713e3604d80990f0d3e2e04f80a31792198a7c4ced703be27327c2cf85013e028c31f86669f0f06dc2bf8cac9f0b027c05186649f0700dc01985369f0317242fe86609eff14047bec05b11dd3dee73c8ebd05ee) (ReplayFast.packedGroup 6 0x9f41b64f27801a002c004895d077a24d41c08401001a002c004822f124a14b42c59007069a243449683150f4a32ec4a44ebb968a12de81f811c88130e9c0fe8300880324b42968629045e24941de8935062a0034005800912ca10042c48939081225847938dd91f923aec1d38d9f209e068c45288a710ea12da827c00d001600241e78803104e207482789549f930c541d480dd06053aee1de8935125a0c54006800b001225942ab852d045e24942008589081225847938dd91272247c48c8ebb10e62bcc21485310a6e134c06d846108ce102c20383ff008a25247e482f30702421a7e4c91f12320074788c1db1e213aee1de8935125a0c54006800b001225942ab852d045e24942008589081225847938dd91272247c48c801d096e21c443a8885085214c429b84d301b6118420383ff10fa218c1be81d705e537661bf8eba896f155c48f800d0016007400484b707020df44ae8b21080e14a4178866d1bb13c9e49c800d0d361aac35e894d12aa1d5c34784510c1620ec3fb44b78aae0bd417980bf123e246400e84b710c6074c0eb80451e4d12de48f801d07fe1094292846108ca12dc86480449e6f246400e82ff03863f22118c2c503ea009c015869b0462096c4944409845e2494200858912720034005800912ca155c4968629077a24d418a891f123220441d5830320e6037486d8409079a0f2c0d18d9f1e6d10264968557077a24d418a881121b60024005800d075641cc18180dd0f7e257448f8919003a0df42048af31642101c29482f10f4e252486ec6b716a5436e2fa84290a6110261de893506fa0024005800d125a0c542ab8811075641cc18180dd0f7e257406d8301045e247c48c801d1b3e36cc10183cf0fe6068c29788a3114a1e9c58a8b211292100c35b84089e4f2c8483a8f26a0cb064408e4c47862a0e7c6234de7857e02443b38282968b24b429683bd126a0c54006800b0012033c07d818906060e7c329c36712151006006800b00122594496852d045e24941de8935062a01940318029004e10044a487a712ba0e741c0881d0ca6047406780fb03120c0c1b390648ca708bc49283bd126a24b418a806500c600340058009032206b41e6839f0756242c4b0836706ca052430088010ff60afc32982831bce0242200c3bd045e2494296900706a20034005800912ca24d433487a90faa2d142008803104e20444aa90d19b7a2582200c92d077a24d418a891f1232007420082f305ee31441be837f017e19b42068405110221f445f886721a2102c49c50d1925a0ef449a831500ca009c006800b001200ac829801b0e16434427a907704da071c0fa8207129a1b5c348825b05760ba2868c02d004e00340058009090a123421186d71222081c6a34b45801a002c00490ab0d6e255482989148803155c0ec81e1045618a4117891f12320074868895520a624e42058b450a5212fc06380bf10fa21d443380450801414e01680270dd2414a868c557001a002c00490d1122207640f0891f12320074335871d0a4a14a406380bf10da21f447888670b8a10cc2cc8530a1a3155c0ec81e1045608bc48f8919001a002c00e80090e1619ac38e89170a4a14a406380bf10da21f4478887510ce171402287c90b3210044b08531122a1d842118c48a00f00a40138009024204940c280fa845f24b41de8935062a00340058009045e434c4ae4fc99f92218a117c3bd126a24b418a800d001600248688965045e251460e80c50ae2401c1d583c512c2041441880d9175225ca803c7a7129224b406283bd126a0c54006800b001243444b2822f128a436c86e82f703be24a40ec8571183a0dfc1be80fd06a6247c48c8027003a00ac1818301019e036406881f512e6097412b869b058a0f3c08090df120e16dc8038528a1bf17f45dd854f0af6108c7818938a1bb24d4006800b0012200c4138811103a25544b0904f92ba36f68278c531b7a024286dc009001600348688ca112c9338e41887f8845f0034005800921a2259449683bd01fa0d4c49a8315004e00ac2bb8829033e338c18083cf03ea0b1412b890d045e435e062810a99c73a54004800b001a24b41de8935073e242c1d5896107520e9c18a891f1232007403385b121ae30742d985bd0b8225cc1b7837d120e2c84308836515e6169440084cf19c543661de8935125a018c006800b00120e7c1d5890b12c220b43fc87fb0c22186430d8e371762024286bc92d01b2157c1de8935033e0c5467e4fd786fa3f5a86ac10503221982869c381183943461de89350012002c00687a312ba0e044968315183942de37290b89a4f15bc69343bd801a002c00483bd12b242dc85250cf801a002c00490cd8dca404a863d0032025427e2c5909e9e17213478550038dce40f25acc0c516b12f4e1118690877b24b41de896120060034005800917a6431c865c7bf12b943260ed8b20a18f00340058009121a37641ac87bf03be1ae418d82f705e643160aa83c1123e007414b83851192220425e866c8fb71f6c17a50c3828616a2860c365057a0a0a85fc3b901aa0c0a204c409096e118285ec677129142ee1a38fc0a17300b401385130af612325e9cbd3216f0ef4859c7bf12c12f4e4969003001a002c004895d17a6244c1ac83c10636031460e82f7052642c60628571123e0074650852902b212ec856c38510da)))) (q (q (q (ReplayFast.packedGroup 6 0x25942ae89350a6210cc21a84b312ba21741c085bf0f821dec179852503b2075c25e8728896715743f3800d001600243ea882f00361a9433f8731111616cc2cd84b30a4941de4a2802d004e0034005806700121b5c24384f50c6616fc2d9895d120e41dc30b861520d2024434bc2170d2d41de4008b870ed6146282dc065001a002c00485db0bba14bc483905b129a2004834876d0ec2050c141836ca0b73474342501d877a24d44968315020624f420089450aba20a46ec8fc9123e246400e83050a6a14dc2ee8f210bca2274444813116ce22b475d852507e22bdc21c4ebb923e00743168ea31c7b0df4672cc5d05e5225e2ae891f003a0bd444b8526915b02fc0564653832206f40c1865284630dfc0ce83cc845b00340058009203a08b486483bd00ca018c1ac8395126a0dc4496839f020624f42008945045e249418a8029004e20a475d422d801a002c004822d0f464072116c3bd126a24b418a837105e6040c49e839f0602070c0fa8fc91bb210044a28553123e2464013800d00160074004802b12ca163c41483cb058a0a3c6cf822d1d9a24a42f2825b0a621b5c21a8910820710044a2822f124a0ef449a892d001a002c0048ce50b0a2594414810312620e7c1b88c47032222b2081c92d001a002c004822f124a33942c28551077a24d420089450462160c49c808b00ca018c71e818b0306050c48385b30a4a102c4a48103075625843fd880120b61f7c1ce505b80ca002c1b282830f4e10ee3a8885c820700340058009045e2494672858512ca0ef4200823101d615444968935062a25144148ecb0052009c08d8351045637642c1893902e214b4181830102060df421d4e3d8462022c1de8935125a0194031800b06da0d9c141836f073a416c1d589610c3638f43fd505b877a08bc4928401046224d44968315001a002c0048ce50b0a25944a2882905ea02fc17981710a5a247c00e865306060f2c0c880e1051e040c75188929c7b0ef41178925080208c40758935125a0c54006800b001233942c28965128a20a46ec808d00ce160c28a893902e2186c400882f031e1cbc3b0801b03222444229905b09fe194c1e88d7f20ee38f2672c3bd045e2494200823101d6018c014802719c9194e1de8935125a0c54006800b00120f34623836f0ca5339608e8ffd0a9108c61de8935125a08c44b083ab0802251440b8063037a14b41178925062a00a4013800d0016002467289650ad237641818301019e047408d858306a224e411587bf12ba1e9c4a4840b0d6e2d4c29482f103c202fc1e68197087533961de8935125a08c44b083ab0802018c0de822f124a0c5401480270b0a3392470c6d10d21225e1be8ea2846308c4004800d00161844483889712b21e8c86c4897877a24d4200894510520024006800b0462184448385db00c606f411789250b6615a431984f511c224e46658955112e43663e1895ca1570d9c827c82d0739379e18a8c6891c300b401480270b0604742a18484912f20bc43bd0390ff1118e41490c8846310044a283bd126a08c4401882b21d508c682783bd0802018c0de90ab06de379c86483bd126a0dfc1be822f124a10044a2892d062a247c0148027003a1eac2b4846306060c040678231023a046c2c18351127208ac2a784230f4e2524205846108ca13ec743804488c71eac2968401128a08bc492892d077a24d418a891f0052009c00e856906060c041e780cf032e047408d858306a224e4115843b000202fc765852905ee16f4205887d115e078a21dc91f123200740708893112e3a8c590887711c213ec7408407080601144318463040e136421d50ab925a413c1de840100c606f44a28935062a2464006800b003a002445683a7075243643fd880112ca20bc39790690036244485582f31afe376471e8787052a3d2a71ec569123e246400e83c7059638f4766863b21cb136433e48ad8a5a10044a2822f125a0ef449a8315123e007418182f305ea0f341e58103051e029c0cb8ea311260382081c401128a0ef449a892d062a0f340cb83cb0a5a08bc4928029004e033c081811d023616142c18351127208ac76580e111260bcc18088ad051e070c64581e2a09f0ef42008063037a14b44a2822f124a24b449a8315123e0194006800b003a00244ae839d10460e046f3904f0aa2160c49c85bf1d960bcc6ec8303079a0a540cb852501c2101c5908892a09f0ef449a822f124a24b418a8029004e3396672811c896f0c541814401845e24941de8935001a002c004840112e6413c4ae90e512c2181c87384b710062084875c95521d340e43fb44b780ca018c1de904f073a43944b08009001a002c20089730c0e08bc49290e71bce12da834c76b20d1379e1de8935125a0194006800b00120e7c48583651bce2002873c57f0052009c0d680eb023912de49683bd126a0c54004800b001a413c4ae822f124a10044b98ce5070215fc0148027096d43961de89350012002c006904f12ba0e041178925080225cc2bf892d062a00a401383ab10160c0c06784b6a09f413c4b08009001a002c200897321ca17f43e48906a1cb0ef449a892d209e25841d5831519ca08bc4928009001a002c20089730afe1522871c27d0e1143862778544a1bf2044864c7a312b1413e004800d001610044b9903f8c0e3c9e41887fa880310043d18f26a00f) (ReplayFast.packedGroup 6 0xcc449283130802040c7ff800d00160024818895d0f821f0c3e287bf122e241c485896106ca429e81b90a6a063040c85580ed207624f42ed85e7206142ae185810288030cc44928313001a002c004840112ba0e2c49881030f962584675830b0bb640ea200c5ab12921efc38d896112aa20f4200509381da15fc2a5505d8626040c006800b001241744a68d5d065e243282ed05d211b0cac49a505d8f560c4c006800b001233c4198891299e3040c0138f871f8216246784ad98b123f022d5c00d001600243d289650206009c2d585710ad2155c492894512e63e1c56c89348b57003400580090f4e25742d590b2a09f1694490c4f10e0116ae005800d00121e9c4ae904f00362b644b78921020616ac386891720ba42340488df7184a244a846c009001a002c3d3895d209e006c3868917206e424a82ec7691abd2b66490800d001600243d3895d209e006c032806307820e7456c89610e1a1f1448b890b0f860d9c1b2890702860af404890378ece185440045ab92420024005800d0f4e2574081802d00ce00ac2d885bf0b7225144838601100216ac2d485a5058213ac0c484ad06161d8433b824904492b663d3800d0016002486549218012002c00687a712ba42cc081830906260c44006800b00121e944b287a712ba40dc0768913018a15c411689070c221fec82e883f21a624d22d5c80112420194031800d00ce16a42d28ad909d616ac256505d9002003400580090f4e2574827801b00c6019c2ec87c512161c342d58916a06f003400580090f4a25943d3895d209e006c40c8103061241744888311019e00b4013893d0aae14dc29a8423085a176c48a88010e5e40dc07c833d022a0d0449a8485121a13d47f35037801a002c00487a512ca155c3d3895d020603a40c48913018a309411685b1206d41760818311019e003400580090f4a25943d3895d209e006c82e893d0aae14dc211908d0d314176081831101ea41a434c85431001413e82e893d001a002c00487a512ca155c8278911005600b433b86db127230a42ed87a712ba1efc4b0907790021e243fd506d97522582832c0ed0afe2eea82ec009001600343d3895d0f861f043df8907122e2584308905b8ea22002827c02d00561b1433b50499006040c006800b0012209c406882512de25844a28ceb077a183430387f90582411e1848311067a03e2820c2c10449407641c90349faf1eac0fa810306120c4407683569e6f20f43fc4cf1927200a4013893d0b26163c21681b719e214da6f8c551001a002c004893d1be2159485d89249d7722cc1054ce5818a244a5a2c2b11689318e0e182f2968b0aac1e5492d833e190444bc63d09a6140a2d5c7670ed216ac04846538f0a0f42200c7f90ff61d4481c905d12a10ef63059048845f003400580090ae2155c492897321ce181c874422d8b72149a081c103125a0ef449a822d12c20eac2008945102e318a081c103077a24d4496822d12c20eac2008945102e08bc492831500c600a40138303019e194c08d41038aa2040c49e8401128a08b44b085e7077a24d449683ab102e0c5467287b706a21fcc180872f0a622d14211867b112e2534129869299cb08b44b083bd126a24b41d5831517d12d1608184010b1d225e2a88103127a10044a2822d12c2179c1de8935125a0eac40b822f124a0c54013800d00160024015858d06a2096c36b89110fe60c0433d853089670b34204c4ff0f0d08b61de840100120034005822d12161024259822f124a00a40138897023a1edc08d489788120024081893d077a01940318e0d168a413c3fd44b380ca018c0de81832156411a204c009001a002c11683bd126a10044a28965105224b4081893d0aba0c542048c630966247c48c801d1bb2339418285350a6e407479088971d7602fc2928f37080e3f5c1794ce5820624f4004800d001608b448583bd126a10044a28965105224b42ae83150812318c2598fc9045e249448f891900c600a4013801d019e0bfc08e905b032206f40c18d510c6e0d9c579836f19ca3a8a631c92d080208bc49283bd126a0c540318029004e0c0c0678653023912ce496822f124a0ef449a83150052009c1d38d9f1f960f3c0679064881324b4081893d08022514006800b001225941de893510520c541178925096608ac1a88c6308120ef449a892d062a040c49e8401128a157441488eb1bb23f24004800d001608b4485891f123200745798ecd1d462c840fc9075060a416c3194c638aba00a401385e51aa2410464a44b3820610042c7892d127a2514006800b001225942ae83bd126a20a418a892909660e9c6cf8301079608248368381129a257483b85db170d12ce49483bd126a24b418a8103127a10044a2800d001600244b2855d105237642c78fc9045a242c013802b09660c0c18080db03ea222c63181c3040e0bcc4a6836f07021b5c4ae825b20ee176c5c3891b06c941de298842320ed318e2ae891f1232007476685e50a622bd447ec42f18c60832445c37d05e60a3e14783ca8967040c200858f08b20ef449a892d062a24f44a2800d001600244b2855d105237647e4822d1216247c48c801d203a036c17f905b0a62108c83b891115ea10d4579886f113a239c47e812d0966222c3fc50bd85e6071c1be826c911700b4015872f1afe1a6c34f90bc89672514006800b0012)) (q (ReplayFast.packedGroup 6 0xa5c858402b8caa040c0158ad912c20c2c1848bf3204a40ee3fc87fb031a4102812c5ab129200340058009203b20f48094bf382062b644b0830b17e6002481289590dd640746c88d7921d140960068009001619540818d5d12222fcc819801b0612409418550338dd240f2812c5ab12921a7c8754cf18b562524006800b0012431a66bd0ab04492b663df802b8caa10042d58949001a002c004895d201e258466b8ad9122600ac7b5890c805716ac4a48103004e003400580090056097481e821903ea006c5e3891099af19542008ad919e2251481280630376403c00680090016244c08183092066335c498503380ca0e2c1b283e707c60af4423824705cd335e0fb8c1d048e335a812c655201e2584081830b019e03d487d500f820633ac8128fff831a0c2a678c6551092100456c85ab1292002c004800d020633c40d7830907ce0fac1b78247201d33c60048bf3020633c42bd80f9061533c632a8849001a0024005891317e610040818cf10616033c062908121a933c6081802d004e0024185830901f2150c30284850122192c15c83ea95b32fcc32a81031ffe409456c8cf0a04b040c675883306121fe416090d899e3251408189610616033c07690fa97e719542d58949020600a4013800d0016002449c902512ca102c87c893d0a4a2fcc4a2858f20a216fc492895d0242033c81d8d8120652fce8128bf30caa4414678894d12721a6c2d589490816002c004800d02063574883ccc7121944162d589491272102c006800b001243ba783cf070a89349e2df80c51a4d43e649c800d00160024081830b01da414448950ab8582357a828c5ab1f322522818c5b90a4940965f989390caa002c004800d204a24342d589490d3630ea817c939001a002400585ab1292102c817903097e724e432a85ab12920034005800917e625642059051128a427c87750518b5625242058009001600343d190bb12b940962d58949001a002c004900320612fce49c86550b5625240818027001a002c004802b0d6e2fcc494825d042a086481e81f51222006c5e38d4712c210b433f830b12e61cbc07a80910c3220025f9cbf31271407e27a82c50f352fce2d589490d6e43c232ac655204a24e232ac935001a002c004901f12ca42ac5f99035121a040c828896121f224f4882800d0016002400d802d004e019c243848909ea3f9c39791070a3219543fc50f9801a002c004801b005a009c03390f9090e122427a857b1fce1464397910789c6200287cc5ab1292040c006800b0012108c2238911061207d46a35051926a00340058009203e25948558bf3003640d448685ab1292441c21190f91a1241444b95107805a009c24384f51fce1cbc39b868f129943e68828102a17313d4243505d858a0f2a5f9d0ab001a002c0048bf312e6409448a90b9128a24d4200810321f20c2a812d0ab001a002c004901f12ca16ac4a48103004e00ac35b840b21e224a412e8219122214a4062905d12492fce0058009001a00ac855901f12ca16ac4a48103004e409449c86b721e224a412e8219122210b45f95025a03e42ac0819025220b108c5f88536a04b0034005800912ca14b4081802d0052009c24384890a2614242c89025128a046c06780e92076360404885db12c2440e3af880097e716ac4a481030a6e351c0678bf2a20307d412e50ff8be214d287ec50b0f2d43ee6c0893ca1f3040c006800b0012033c0768d11122543de0cf8104a1e71f5c29250ab8802003400580090d3616ac4a4893512320074855895521e624a437486d1127224442058b53052a076429480bf018a031c87b84b9097e100c2348b1510e2011287bc91f123200745908c3f10e643d658a8045084e1192879c69b0b562524006800b0012077c87889150d9e244478f8eef881a10142d5894903be247c48c801d05ee23ac0628eeea1e316ac61d8948a1571004006800b00121a6c2d58949126a040c855890d03be0b3411a90cf83ea0c22855c00d0016002480f89650d36040c867891121560c24875c5ab1292040c00481f5042a19fc5e3872f12c220042ed818d2076024430c8e0ea19f3574081501f801a002c00490a5203e25140058009001a433c802c84b200a006a867d01f128a16ac4a4800d0016002487589150b0e433c3de50eba03e25142d58949213243aa877cc4b122543ae2d5894908161ef4802902f12a90ef608187f906121fec16083bca03f002c004800d0b56252431490eb124a41a480f858d127a24e420587a312ba43b62df8d48a1d7040c49a8401018a067c18580cf020943a670787faa03f018c0148027203d439e41787faa167177429a50258206043c18550058b564012421c5ab12920034005800910864092834c1030b0a409a82ec1030616033c0768cf5127910060058009001a0c4c2008959020642cc4b0905d12de20e4185906912260cb449490e7031a1fea834c1030626002c006800920ba25bc18488391ffe439c3fc9041801641a482050e782060c4c005800d001241744b78309107208543fd87f921b313c4048505d8016002400683130b56252419383291252249482e901d0f7a36443d1858b127225744a2840b217716fc29250b3880225640058009001a1e8c865508d894e1d4c380501d906a407282ec5ab12920034004800b0dce40c600d871b21491006846905d128a) (ReplayFast.packedGroup 6 0x40c006800b001225cc013894500522554048895d1036208c404895912de258419f884310ed0246004800d001625cc0138945003a0244231893481230024006800b12e600a44aa8027128a00743d18965101e2584675861b20724282014c027128a040c00e800d00160024412881f1056204c4ac895d12de258419f900e804f0074401800d00160024013801b00c600a44ac4063803a00340058009103241244ae402780160034004806312de040c048892906760b8c00e880307d6064418580cf004e400c4b28f87122600b41988cfc9087040c117c0f50615024600680090016018c0488965001a00240058027020625bc7c38913067206662d58f6b1291024600680090016040c031896f003a200c2be90b7067e40bc3de4063803a16ac4a4800d00160024031895d103a25642be838100ce266c4864067803a200c081834300cb1b9c3de4063803a018c86f896080c700744018ba8805b00744018103001a002c0048551005a2494031896500ca25cc813833d126a209c414881112aa2514117896080cb0034005800900c6155c4b24063805a24942a8801d1006040c006800b00120d1483487bd0f4624f44ae855300ce251448a8fc10dca24d4410801a805b0074401800d001600242ac856f0ae215ac4b9891512b2251485b801b00531e8c4ae880720d9007600e8551001a002c004802d062600a44ac8063124a019c0328915128a3f0449a83271252414c375903480c7018c2ac893c80c700a44ac83130aa20034005800920d2244c0338065065a0ca448a89451252359c4b74029862615440818029004e0034005800906560cbc198896f1252249478a8df0805b00742a88103005a00a4013800d0016002403189650ada15c42b48557122a24944a2897301da0474048894d088e15343258484812316ac4a4800d001600240318965003a15c449281030aa2155c4b99027068224340ef8ad90a423c7a031c01d0aa2040c006800b001201944a2806312520d0c033891520a61bac00d903510861ef2032c103001a002c004856b0aa624944b9834520d1018e2d58949003a1544006800b0012018c3d1895d00ca1ef403390cd1229019e2a88103001a002c004856f0aaa410c4924065801a002c004900480c7040c006800b00120d1419f8913126a03145ce401d80ca258400e802b8f8e254200ec009001a002c2d58949020600ac00e8925068224340ef833d126a0d144b28c51121606644a680631bb61004033809088031d94830406782060074492800d0012002c200802b067a24d41a289650b5625241a0890d03be314448581431c6e0d9a031c009001a002c2d58949020600ac00e8925068224340ef833d126a0d144b284010d7231444858199129a018c0338fd706ce052404680e909560c440fa8235059a3bba7ebc009001a002c081802b003a249420085ab12920d0448681df1c6f0dbc17940658012003400585ab1292040c015801d124a0d0448681df067a24d41a2896518a2242c0cc894d00ca018c7eb89550eae2e54400882f12ba0e741b283671c6e062c85390589faf0024006800b0b562524081802b003a24941a0890d03be0cf449a834512ca100435c8199129a0b343858235122e07d47eb87610d320c4449e88010846033c2ed8538a1631d843fc508f905e1fe2777c95516db1d3c380491f831203e248cc6d1178900762d5894900561004081800d00160024062801d12de0cec652890c803b03142d58949080242ac06285ab12921004652801c8cab1cbc5b6401d833225342008929018a16ac4a4891f005a009c006800b003a002417b8dd903b214a4206840b080a2c8448a908f10e61b5c4b98049088e042c244819f0af625120ccc009001a002c081802b1dde195449a8341122616ac4a48401045603148558dd921a606644b985270a520024005800d12ba16ac4a4891f003a10342058b2110da21cc47880490216067c4a285c50f9240fc4b041998b5625242008655126a002c004800d020600ac777834312ca0d0448980c521561a7c115891f123200745b88529081a102c20282f703b2423c1bf9073018206647e383d101ae218c1568af2a11f247c48c801d187e2c8458a887301a6423a855c37d03c20bea828c42d10f54106229854ea07b033c1884dbb9b7612125f2cbe5077d409606b85f30a690b2616481dd046924c62d5802d004e24c25cec5ab1292077c006800b00121e8c5ce895c9ddf16ac4a4800d0016002448681df0d46195449a84011e3e43c47774ad98b5632944a44931890a122428986ee8cab16ac4a4802b0802040c006800b00120f0419f833d06762594489890d0d3e077c56c8973126219544b0501d81ea0c42498c5ab1292003400580091262184480e49318b5625240ef8f1f097a003400580091262257438d871312aa245c5f9c83d167124c62d5894903be3c7c48f891900c600740048ceb214238dc3978b990cfa3d9449883f11ef52b662d58949001a002c004802b02060cfc4b28401067624340ef869f067a14b456c896117e6241c3e882f30f86431417b4bf38b562524006800b00122fcc30b901d99d61fec80e895c97e7040c006800b0012243407c831103ea410433f82350ff21dfc41e895495b316ac4a4800d001600240158103067e25941e0833d12260cec48681df0cab10043df87cb05e6))) (q (q (ReplayFast.packedGroup 6 0x1aac83489bea14f179c4e5807f0102020c2f88e5f013e176c051865f213317246855059939e41644e585e7139e41644e5855d0a5a1f9c041807f2131416682c8f84a133189484c509f8b52397a84cc08100fe020c2988ce707fa0e6429285b320db169472f5059a0a61eac34f9058a0d3122c7f8848c9b5736ac22b5059a0d226ec33480a3013e02743df89e304ca211432f89db0bb61cdc68487f3084610b467383ab137e0ff4245866d03b24162834c84910a2336e66d89e2a0b319e433489630146027c0498265108a197c4ed86ef0bb61cdc5e38d0904561fcc43b8435075a01f445b820aa0a7200c4078f851395413620a870109de0fea825c30501b60364180817d0cfe10b46d98af5110a07544388ee8a0931fbc2fd50438ada322a394c7c10b7e149476580c70e5140ee4378904a0731da440045638ac630a281ac15b029140ce368902f842e1a42813ca330e1a28d2808c833201f1db43fc500d93660044007801312d5401642382e30f41400e7ec8a6710222b5a7ecc805103a29a27ebca6714a231bc51c4fcd888200fa7e1c32b07023b2c3e082f321e63764394c2950fd212f402d89010e513f062a98c229f2326ac0088013001e244a78ac31506013bbe27e8edb8b7a210a611c19d0b8218da5e7cbcf18453ade1e683d1055a359e1658b2298670fc429848bb8aa20c4c115845919fa26ac2c18341138622ec4d94b5f8cd2028c050809d1ace2d7c4e9869f1a8e07d412d867d12fe1cbc381879b18652d7e2a88b5f13b6334c3b08bc113863fdc4004d678846359c4e98b5f13b6334c3b0868e9acf02740518423090e0ff4050869f0cda074412d81f50cfe1cbc6b3400980123f6271bc0091f2138960048fc29c27002476d4e0580123ada043c009010d37c60048e12810b0024042403b801200ea044c009011100f6004803c9b7b0024712403f801200fa4d1c009134535560048d54970b00245c24b3180122cc2037c00900dd22ee7e4855112c6024c48e869b0dae1ba44e989db16e2334c37c8dbd086633dc1d3839f15e622ec48485b32166149476582ff12b242f457a4dbd96e23f2441489630126247433e85371a8e1cec17f820711163c126b3c55106261e9c4e7822b08b230ac37c87d50fce258c049807f123a020c3fc88311066272c4dd8cfd1356160c1a089c313662dc42198fc919ee0e9c1cf880100fa220c2cb861e99fb024c48e8cf1818a067c855810b1de621cc0244c8983ae2c825cecf850aae16244d58c250b622e72586c5bf161a278a4e3c5270a5216c420589cf19e2271c64489cb0b7e3392644c0a3013e3222678c22d19cb1e9c4f1463f80c2017c02e8e050c7e26ac5cec0c5161b316456cced105e9266e2ed855116dd25860b6816106d12566806852692ab1b5c34a4951898612aa4a6c2a105d125260af8146928b1cbc34c4287850e0a9249ec29b0501249600489249273058c1f4493582ce06ea498c31b05e524a62698fcc924b1cbc39b89a3122121de2fb83af0fe5210e2f386328fd310342028b0c8b571d3c349446396e210cc24a83f2812300ac03380908333144c3678486820714dc26c853481233a14579823505222c82033c1ff055e19fa016c0d70a6a05e4082402b83ba07545874029818a0cc46cd82fa804f0cec6ae401da15630fa006c1d905ed002e19d830e80130024005800d02060074014819900ce25840488965209220444aa896f004e0cec819402780160024006806712c2007404889650332203c4a285ab129200ac488869f004e00b448684631262108c33e87e90a61118e0058009001a019c4b0801d012225942d58949065e077c4078945033216246608912877b41c414b8c3e805700a4864806712c20664014801d2092255436783bd0e9e00aa1dec02900ce258400e880f128a066482489550a26200c3cb406780520074401800d00160024033809112ca41245ca895480cf00a403390c900520074401800d00160024824846312aa25bc1de8cea80cf00a408180270a5a0074401800d001600244a2809112ca4124414806712aa25bc19e833b19d6383c3fc83110ebe08920ccc9390b562524006800b001202444b2840b005a040c0cc852908c625bc19e8ce488c70074014904912aa200c408882912c236f44a24199803a00a4006800b001202444b2904912aa200c0338945033224d440890d0877b412c3fc4199801a002c004809112ca019c2d58949081600b4877800b001200340148945003a02444b2904912aa06dc1de819912190ef600e8803174106662d58949001a002c004809112ca1adc61d406780520074006800b001220a4407806681231e8c014406792de403c4b04029801a002c0048103003a25740148935103a25640338343121a0d1448983130331019e00e8009001600344ae8029126a208c4a2881d12b220844aa809106520c9c49289290b16019a048c00b0012003400e895d005224d440e89591006208c4a28381104225542d58949202242643de40298012002c006895d003a16ac4a4810300522584402880912b2251419f8cf1213e24344898063865a3daa014c103001a002c00480290036018c4ac833f012100a60148945003a200c82640918052251400e8803077900a60818009001600344ae801d1006206c40f895912aa0cfc801830920760c2a013c01d1006) (ReplayFast.packedGroup 6 0x14dc0bf867d12c6024c5ce873b11f1092661c863f1ea63d6441b89df107e26ec41d89db0202278c7c283fd1e12092467389d2849309244d9809f013a149c05b811d024a3354067830717ea14da124c52d013e0274040807f05fa31348638527016e1c3408e89d7019e03ec3b08537002a108c34c824904453c267c28c391076276c08089e30c8a1c344eb8f091a42274a7a9c9c30afe3d4a7c2c5251eb330e441b89df0aa2155c7a94f09987220dc4ef863f07fa3c246738f538146027c4e18bc90c0e197a673c09f013a155c67385270a6e02dc067811c9e1330e441b89df1076276c352863f12c6027c04e8093123a15442bf8589138626fc21683ff0a6214dc29380cf02fe029c05b811b16e21a047428af7135e0d044d94c398c7e04044f18f851f1615442c489bf1872276c38689d71e12274c61485db0ff53c2608089e3010201fc04187610fee180469dc7c31cbd30e605180a11886028c050879d0c7e3e142c489bf1f1610b461c869b190d341605b811a961f07341b6431f863e2c3a677c3a9079923e643788f90bf52e7626e8f088c7f04044f187d70c7d223e19b90d29083223c824463f8c7e328c4d5463f938618fc4ef8d3b0202278c682909e8c7f26ac08089e30c7e21043df89e7107e434c4dd48418202278c7c58d228c7f0cc44d54101996e18fc422884113be20c4401809f19de028c08085db0cbe2e744e1857f135619a47cc8d4186de43fa5cec63f1006027c67780a31082277c41888450202176c32f855113ce1e9c4ed85f50bee21244dd86291f320dbc1958b9d01fa1fbc7a94b9d8c7e21044ef880310621e9c7cc836f22152c3e1d58b4695cf12a42d249c78d962b9a4cdc2cd07a118fe64e8cef0fca18fc58789e7102226ec1c587cb136d18fe3d580a3013e33bc33185db1f0a154404e8f8b0f4e30ac6478b9d0c7e266c4df85351852271c06789d3016e1d8488a811a961f1e9c4f38cef0fca0dbc051809f0cc6176c7c280a1139e308488985fd138630ac64a80cf161e1e74397874f0fe6274c33f81f505fe3502587cf850146027c67786630bb6273c587840b137e16248854b0f93b615444e78c95019e258c04f809d01262474292852921fe055c05b80bf1356046c2c48313137e3d6417981e103b21c7458751158d321a3c12486f6a2273e1467787e506de028c04f866300fe020c313857f221743fc4d54f9999de273c040807f0106442c72f8f990bb61f9442281009f3333bc4f380a3013e197c3318551108a04042f88f991385442e67789e722161f943228c2b0b52169425487cb136e44460a28d7512053d4e4b1809307960f3483982c71ea504064f38101196d442e051809f2216197a677c5c919dd443e5e289aea21717f401589c2820321244dd89db0d62442c2a88645020226cc19083ab196a1fcc39e830320be033c88789ab01b2270c2bd89bf0a9e102c211877d08c1443e2a88963012624742bf8589138626fc06e80db1eb2437457981c310c504064ed86b12216154433488491376258c04982fd221e270c08083ad075e444407e8589137e436c64a840b111214a444a8f1901bd44464e18c95019e1fb435887ab06220c2c0fa867f13a608641ab41018aa21eac4ed87f30e5e1cdc298853513a6108c347869903ea08644d786f7066a0b342c483cf047604044d5510fa21615447ccc57f0af626ac7cc89bea21b3d7c579510b8cd20994051809f010201fc041865f0056270c884c5fd198b1f2472f4cb1864232c419b8cc4a20b43744df46538ca618ea87fc331183943ee1888249061543e60fa825aa1e305141b540cd822e0332877c26d038d43ae0a78f7d9efa140a874c8ed0a05437e040807f010616fc2dc89cb0c02397a86cc561185141b62ed85dd20d943560a285ac991b028c0508713191943463a889d6a19b028404f83e8a13f15f47c24c41814602846204f8b9386181c7c54cd58ec23352626c7ab0a5a0bf48638c4d07820d426d4c55d0a5a027c04e808100fe020c2df8527016e047406780fb0a6a42cc05985db213d313629682fd218e0c4c01589e7068e26ec6d4838113c631344e588311f09313601589e70a5a0bf4863834713760c4c6d4838113c60dbc2ae87a7014602740418c4d0ec21a3c380839907f212342284da98142027c04e893105ea074405b825b1b520472864c38105e9431e04f809d00fe4262862c5570a6d42f62118eaa8057155c01550599a0e278a015d0a7005532d61db873f0fe500ae82c802b137e273c067840b1969429e3d38d0a996b027c04e8cb50a5142660928123015e03ea82cc08100fe020c29a90ff1b02429c72f909913953c961978ca480573c9482c8879214e14d47929059217a033c43c90a70146027c04e802b135604747c783fd16de1212015c9d30d9e276c36b89af0d3621e485389cf12c6028c04e8093123a01840698b6f090a0ff420f85250a520fbc0ab866d0e3a00aa85ed059216f028c04e8061091612341fa841ea14f028c04f85db0bce197c4e550599e4a274c051809d0d92122c246842307fa028c04f85310bb6179c4e5865f20a716c42924f25a0a614b44b180a3013a024c48e90b7214e155c82c8c29137e32542988423086610d4673848b07fa1b8c36d8529135e276c78c87370fe605f47925059a0b2099468550b78cf2028c04e80830d36)) (q (ReplayFast.packedGroup 6 0x1efc3e589e3136e0e2c1998d1b135d0cce3e589b7008626ec3df89e3071630c4049891d03be0b2617982f70cda0a5c06384bd215907f662689df008626ec334805f0d361ae44d783471a0e31e20a8c7a31721010e05180a102a207f439782c9182e26bc16481fd0086274c39b89db0e5e028c050879d0f5a1e6a021c15105fa0b244348cd113862ba40fe83330e5e04044e58f47137e010c2058eb508ca13fc21189db0d9a1a3a60bcc1713a61cdc7cc89da90d304044e5886913560b2480c85bf049121a6164886913a62e443d182c890d30b2408089cb0bce14b40fe80a3013a020c33c873713b625ec4df858d0dca3fe47f8848a866704044e5855305fa04044e5856b19a10b2608089cb13be15a408089cb18d6270c2f3881713be0ccc4e9869f03fa1d1c3a4873713b61cbc4348cb1196618ec31b8093123a14c4614867b137e140c37488ed135e0b247514cb38d3e04044e58963012624740ce8197110a30fc298867b085a26fc37489af05930cd41644cb18202394c4e54c618202272c040807f0106176c2f08e5f18c216a2635c1011396205c4ef833313a631ac4d5819f066e07f439b89db0e921d1c3a0872f07821f9c4b180a30142024c659879d10ae1f5471e872b196223ec44285ed184532ce25f84b90c7932c6049891d1d2531ae0fe833313a61d0439b89df02a203b46598cb118d532ce0a880ed13be0ccc4e9869f0b06359c4df4c6b813e0274049891d023a048c05b8341215626bc0ef8f1f05f612f41bf83811d250cce4ef8333020215a44e543339a1e270c4ef833302a207f43978cc3196231ac2a58447137e3b646b38cb28667343c4e189df02a207f43978cc30aa20ccc4df8d11135603b46b3c40b0a52102c0a8809f013a02dc08d83411a63331c4d742af83be0aba688c9df1a1e270c199810101fa1652199c1011396205c0a881fd0e5e330c4b18093123a111c5e08f010b061a6436b89db135607d44d7873d0e7e0cdc1668333059208d41d78f669a1f04044e5881713be05440fe872f0cd2179c2ae8d0f13b63444698819f1ea934c64df8101139615742f3881702a207f43978cc3012624746118eef0a62108c34786990dae07d44d78335059a0b2411d8b2110e6011a688c1011396277c2ae84590a62108c347869904321bda687c9df0056040429681fd0e5e21a4367858e99871a6c35c910e83fb05440fe8c738d362ba44e18c4d13be1ae434f86b1005626bc4e989db1a622f12574c69b0cd2017c57489df1986274c35189af068631cc683cf8b03e1330e57489df182e330c4d786bb137d2ba634d86b90d3e1adc4d789d315d226fa0fec1510202272c3f3866912c6024c040807f123a020c0fe83a5075e0eb44db8c4d13be341c29685e70aba14d43df86250f92033c4f187c71cbe099429889d70b5216940a284a912063d640e08d5b06ca274c1b78af50656029c17a4d078202272c0a88c4d13be0f044e18569065631ac188830b03ea19fc4e98219135e0d5c0ef8edd220931ae08089cb019e03b468889aa98c312a47ac48798652434a0fec1fd189a277a0fec1fd13a6054408089cb102e19f43f984230bb6179c4e1854f0a8a033c07685511a1e26aa0fec1510202272c40b8669010201fc041867910f207f44d78c170432277c3e387f30f96275c3e485db0bce26dc72f89c30b5216940a284a907323d644818c61039e26fc0e890dc83fb0544334822b03f92e464f1871b13b61b34683498b8aa636020fec67910f204044e58817010201fc02f80830f8e1fcc3e589d70f92176c4db8e5f0b5216940a284a903e6240c7ac8c6a82a304044e5881712c6024c48e89b307562e444d7831d131631344ef8d670fe62fdc4ed85eb0bda07f4166871d110a05445aa4c3d8d462c724c5c98b13a6342c39787a3136604044e58d0b0cd209945c889af063a0eac40b83c10fce30f44ed885b059a3b441e54c3d8146028461e879a97ef0eac78a498b93662e444d783ab13152e4605180a11722276c784872f17ee277c7ccc6e70f353e2e050809d04c2072412f4f8584c2097c6cbc1c903e12fde4d98b9113b63c24397832117ee274c3a089d700fe020404189b30f92397c1d587010e0612a47ac87cb060626dc067827f120602d46cb83669eb301fc02e8f59002a09fc0a34f598102017c481814505013d4e1fc845297ef028c0508bf69e132e444ed8c4d13be359e4d983ab010201fc08089cb102e19a404187bf0fe61f1c3e587c913c6176c4eb89b71cbe09942d285a909520514481827f0e060d943a7836f13a61a7c49881d119ab315c0e74b918ef626cc1d581011396205c1e087e70cd231344ef885b06422e440cf83cd06de1efc4f182650fc92e4608089cb102e277c19083ab13be04044e585691722270c2f3802b0a621fcc2c784230e5e1cdc62489d2972326ac1158cd5137e160c6b3830317221fca6b3c72f0e6e274c36b8bc099ab04044e585690d62024c48e84ff081611a402288730e3a410c38f85c1164131363df82498f46278a080c10113c609246914c39813e027402e8125024602bc0654bf592c6024c48e863f858e359a124c63f13a630e408089e31076276c12490df0202278c66a88008c7f30e47ac810113c618fc7a9883713be20ec4ed809f049216c405190df0cbe16244df86bd0b721f9c314842d1852) (ReplayFast.packedGroup 6 0x275c0fa820106de02dc4e9811b024a1d8434c8d150a8203ea5adcb5f135e010c4f3898716ee20cc4dd89df064222ec06189ab013e02740ef8b5a96bf010c4f3898716ee20cc4dd8b8103ea2d7c4ef8321117620bc4ed87d5018626ac04f809d060a033c08d8cd3016e1be46174b8196be26dc45d89df0cd2028404e825703a225fc6cc893096b70c0c0678b5b02352d7e02189e7130e2ddc41989bb13be0c8445d80a1013a315418081f504ae074462848bb8086279c4c38b77106626ec40180c3135604044e5809f013a0c4c5af89b7184226cc1cf8303019e30c44d78371188e0bd40ce80b7023a22ec5c089be986308ac1a84c21818626ac1a08e4b135d2d7e18989df15d2010c4f3898716ee20cc4dd882f13b6030c4d581011396258c049891d16be26cc1a089af03be0b34385823513ae07d418880cf01da270c2ae8c95194a14dc2ed85e9017e20043b089d300ce07ec57a4b5f85fa0d64189804313ce261c5bb8833137619a41a8822b1bb22d7c5c089bf216e1b5c61089d296c72d8c2424c218086279c4c38b77106626ec4ef8ae91bb220bc4ed87d5018626ac4b1809f013a024c48e870b0e3a1c7c617887d187e02dc05f811d019e0c147f282070e72219c5e7c4310cf92e064ef8101139615a44c3804313ce2ddc41789db15d2030c049891d081613fc2348ee100892d7e02189e7130e2ddc41989bb13be2ba41898dd90202272c2b482fd06a208ac41789db0186024c48e871d0e3e2c84439804511762e044df48bb8086279c4c38b77106626ec3ea89df0202272c45d8b5e96ef278c38d898713b6278c5bb87890086279c38989d70e0632e441e808100fe017c02e8083073a1f0c3e28e5f136e12a47ac836696ef010c4f380a301421c4c868879a95d3277c02189e70d361a7c3588bcf13a641644ed498793be30845748986961b03b41864ae993be19a41328b77137e2c344d781df15d230c44d98ed1126130c606189ab0086279c19e8cce95d32ba44ed804313ce31640ef80c3135626ec61882cd136608d40fa83110ff6033c07685db192d2c3606189ab161a0d1c1a089b31863010c62c810113962ba44ed89bb0cd209943ea89630126017c02e891d0ad237643f2836f072a24c417a835903c202fc3f4870b0e3a30fc29285b3111930be6ec8101139615a40218093123a42ac29385bd0b662e464408882961b19a41328b0d172130761088308961b02dc08089cb0ad22c342934c1784522eae00a80ca9723030c4d5809f013a362c09280cf0aa2160c4e185350bb6010c3fd89e696ef277c08089cb0ae62ba44ed84ff0186024c48e840b08d21c7c5a981df008a21cc751852495d3010c4f380a30142310c57489bf0086279c64780a3014230ac5bb842319ba19f25bbc0a3013a122c24286e907fa34c2574c04313ce323c4eb866904ca030c4d581011396258c05180a1012624746158c3916a6077c62c81e103b226bc3f2879d068e0d041b7872f186e26ec4d9867f085620a45a28f05032e33ba4c3c9e3125b010c4f3871b191a276a156c5a306cd05461e683d1055a0b42061c669018609940a889db0086279c061882f0f46277c232c3310fca0dbc60e40c382a2276c02189e713c6030c41a8c8c818704044e585bf0ad605444ed804313ce024c48e89df10361c9c3928c8d107a26ec0618b2111da322c49640c38186149a0a8cd37193a010c4f38151066e35144dd415188ca04044e5815113a615dc062869d0e5e19f4211867f03ea010c4f3866904ca024c48e871f1de621cc45990ff06de1f943fa88331376067c082810b019e2ba4293854f062213fc3c2862b138626cc4c3804895d304044e58577018a20940a889d3033e0414006869d0cfa19fc3c382ab1fce18ec67e820b09b2109c61a44658202272c2bb80c508ca3b644df446588ca116408089cb02a215dc3d5804313ce19a43bd80a3013a1c2c4eb87010732121c377822b19fa42844dd44658202272c0a889d30aee010c4f3866904ca1a740418061084619f439889d70aea2ba421f870308ca1c02574c0831ea61c022bac4230202272c040807f0106270c22b853107f241b20a8c1510086279c57487610aea26fc07e86690f560cc45bb86d71ed626ba5bbc10101460274030868f178211042c8841f09192ba64eb8575137e010c4f380a301421c2c4ed87570d9e1e6a2bac57502a305444ef474d8102017c04180610ec21c0c38086910d1e0fe41098ee508a2240c2558145175515d63a689db15d215d44dd804313ce20cc38590b113ad15d602189e70202272c3a689db104a13fc2ba819f0c76176c3858d2113ad2ba666d874d8e9a010c4f3882f13c6040469389ca8e9b010c62089e688cb12ac3088f590b510cce81d874c83fb1d5c5bb4043989a277c021869b0d3e07f44e989ab185e330402181fd135631cc4d98c4d13be1ac44ed86b7137e1a7c4e986b9135e1a6c05180a1013a074463c825b03ea319406c89c31782111c3a78c2b091502ee58a85c1187d010e0218333135d010e3e589b71a1608ac23289ab008626ec050809f071621a44d983e9108e276c0628c4d13be11944d5833105ee078400690bf0202272c2bb880f0086258c049891d1de6230c57480bb059e13e439e878695d332d439f8d9f0f0e18ac82a48698142027c19d83e288cb010c4dd80a1013e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x209c7f349ab8ace3a024b7c4f11c55258e4088d52927b1a9c81149298eb640ca48fc09b1251247601b8fce91771d8434c48698676419a429c2bd1dc919d62738f528aeb072c49e454181663f42132cabb0e1a2af20f6c48909c21232080c0290022003c0098910814700a4008800f002625ba050ce5d1591027e5ff8082813b02cc48f40939d622b1a041c029001e004c00889a2810328e43d18a3680c30044702405d8ad242ea021cad713162a32014c91d0126258c08089cb0086273c01489bf00ba1e9c3d289e313be208c1c085bf065615a43e287bf185e074414a8527018e1ca4292872107fa2c8443e86771196235c34d86e30d92103c4d789d307e20b34633868107a20f2c0ff8197077d017602189cf00ba2dda02fc5bf1d2901764dd8043139e017c4d78ce50202272c2b48043139e00a44df86e30142027c04e85bf00ba01844d9808113560d1c130825f03a207d417b80b71b4e362a040c043139e0314660852b00ff07441fe867680c3010c4e78029137e1b8c050809d067621a4130836f1ae1017608089cb0b7e018402e87d50bb215a402189cf005226fc37180a301420274189831b0662097c4d989ab043230e42c185751859017e08089cb065e01fc45d89e30ad204044e585bf0456010c4e7805f19f219da02fc029137e010c4e780a3013a017c04181d10cea07b44c9848d090e00646158703198226ac2a08b8108ad01fe02189cf16b6214c02189cf005226fc19786c913a604044e5822b0f5626ec4b180a1013e0274049891d00fe26cc1aa8201060a0c04067817d0102278c419826507d226dc1b78e79076224c417a81d3016e029c08e85510b06270c0638ecd15ea240e2f285308103010c4e78029137e1b6c4ed832f0d92274c4dd885300fe26cc1008305060205f434d896301261f14610407f8086273c01489bf0db6276c040807f0d9208ac02e833d135622ec4f1870d0f8a275c4db89e707ae0d9c1b2827f044a0c4468a80f91206052421f8413132d279e6a090cc90a7010c4e78029137e1b24115808113ce089442983091365214e4dd88530086273c01489bf0db6276c19786c913a61a6c4b180a1013e024c02f805d04020c14180817d07c60fac419839b06b230866be8b1c90a7010c4e78029137e1b6c4ed81011396209411587ab03ee26dc08080a1013e0f8c42983ea93cf010c4e78029137e1b2434d89e7135604044e588bb13c616fc65049e7802a274c03f8029137e04044e5809f013a01740658c391842046c2c180cf01f6270c4c589e7061207d46369082984300a44df809f013a01740658c390236160c64c4bc9876a0c024c3c31505e524b60cb8c5e8053010c4e787a5005222ec4f1402993be04044e5857300521d361fe90f2805702e417b40298056010c4e787a713c619dc0e887a513be028c0508c2f137600a44ed87a1107a348a014c043139e1e9c4f187a513be04044e585bf005619dc0e88c2f13761f144db89871792270c22c877b0e1a332c4eb85db0e9a30843fd802906ca24b44c940298086273c33b81d106de0f5c0148931135639ec4d94c2f86560e041794c218102020c4f387770e063184380474d8086273c3d389e30e1a275c4c38bc900561164610874d1a45308602189cf0f4e278c38689d7005619dc4c9870317031d846914987820214b401584590086273c3d2858f0cee010c4e787a713c604044e585bf0f4a277c030805d0bb2017c65089ab18721f146d4833d136e0d041ce899306c900ae02189cf16ee261c02189cf17021b144ed8101139620944e187ab08b2010c4e787a713c6163c38685bf0056275c65e89e717eb1d848414b81930e270c4e981011396156c22c87ab1386010c4e7810113961e9c4f1858f0b7e309467389aa930f010c4e7898713b61b6436e89df135e0cbc4c389db0086273c36c89df0202272c2b98963012624745c089b30f4e278c2df8fc3137639f474a89aa9703010c4e789db0d8a274c34d86dd135e08045c089bb1176346441e8c6d0ff12e0602189cf13b61b644ef869b0d8a274c36e89af0402417c4f38c6d0202272c4ed896301460284049891d0f3a20bc4f185bf1f85261e02189cf130e2dde3d289de930f010c4e7898716b7429c4f349878086273c3d38101139613fc2b9898713761eac3bd845913c62174386872113ae2d6c5afc5bf19952d6e08089cb104a14b45e4869b0086273c040807f0106176c3fb8d250e5e274c3c38b5b1cbe16942d484a90dfe3d4c5bd80b30ce233544814b5b8202272c2da85df0bc618f40ce8bf4930f22ec4f1870d13ae04044e588250ef6116402189cf0ce216fc65f87c50bb626dc69187ab0d36028404e88010ff61cbc3b089d30dea24b41eb8c5704ad24b608080a1013e21a41f183471a2e36ba45dc043196d1506051809d0b061232132c83307164332124c0c506320bd2061c4610c5630a2021c0c3008624b412440438186010c4f3882d106a336a061c0c3135622ec2a089b3061603b44e189870086279c5bb882f13b6277c06189ab19a604044e585690fbe15044d9866904ca020403f805d0106033c07290b3192a397c2ed85a90b4a051c254911095d3157485945418086279c4c38b77106626ec5ad839f136e20bc4ed8b5f135e0b344ef832105fa22ec57480c31356027c04e807f03be1c2c11a893105ee) (ReplayFast.packedGroup 6 0x2d3e0148b4e809b00a4026404f8052013a037c02900dd42fe85b8ab70f462ad285bc7a70f4a2b4a853c02906ca0d9c13b813d00dd428601488330ff21f941b283670ff60afc2788dc70b3e003c0a4509f85e60bdc3368155097a21f2836c1e120d70a5c1795059888a1a4a826c02900c2003c0098011007e1a4a44fc341113d33d62b08cf4a0930a8c0f8503b868239ea819c3291f8d409641d8ba89e3700a40098f1a966700a430a86171665408e4758b20a0331fe44f18310a0072b441d58a629ff728b41008aa29ff3198433284c90a2d3df63198f5b1ef93fc62a2854f0b0603da7f3c02900de2cc424e85a49e3b00a40098f1c9fa313ac7e7c5af16f616947ccc16119793e2e7c5881910362a9a7c5caa9103e2b3227bc42b09ee119a7bbc017002a107c03681f09ecf20541d587f29eb33d5456b87c3153d3d563df87c915393d4e56787bf15a13d1e54d87c915a93ce63838701057e0a02794c0290022003c009890a9e130e7c783c32119ed3bce5308811158d3b968018ad29dc328f44088a4e9d6b08047fd4065869221340324e8f89ce0fe42554e858b9616a2740c019094a0a0a72ec029094201bc2e581370b5104a65908863017a04a40564b6b8dae2daa72bc0f3062138f60f38e309c571db44004cbd831232f2712c6c50d2134be2b686b71a5d383e36486909c0b21143cb4daf827a0daa6d4c0291662369e13b87029acf181461849e78dd2279a1c1c38305960f2a6a9c1b70cc9351602585909a831d743fb4d3799260c42698cc570621349e17083ec9a4703c40424d1989be3ca268bc0e30109345619f8ffe9a230a641724d0f8c961e72685c2151825341e2c086749a0308843484cfd8e8230f267cc0290dca144c2c38f0b0cba0d2c1a4804d19df3fe424583f5181d339e37285870905339626284ac99bb154c2ee863299b7291c0ef8a08998716bc2d28161028d158e2b18800996f01a42ec45638f4615142a487fb196e158c1fc84e710720284661808b03121dcc37f836d19ab1e94669c7c519a32934667c71b148d330e6358769057e12b4035806d098a0e742d48365197b02cc0a34cb781421e94658871b19671f0c5494cb18f862a6264ec6b30816159c6804c998d421a7453b4c8f818a27b2635c029001e38925ffca5f10f227ea596c5bf0b722a4223bc0e701960492238c47108ee13322b1c54901421e942d785a5031202cc0b081470052381c5bb8d3d207213bc0098dbc81431e943d18ab7158202845558563106a1ebc567869d165a2ffc53d8567081613fc6398f0715192ffe3d180a10ac620d45608b2d1556200c3d687af10722b3c6358a9d191a1e946368ab7090612345ff84e707f2115c2a48c8f0b5206240598bcd00723264035806d028e0e7464b4c9983122f3481c84ac991f1ebc2a487a31072299c4018aab0f5613142ec84ad10021da437f8961179a294407a80eb06e20204501839f1bdd2ffe5338aab0b5e16942d88ded02c2323c277870117fd323e6478549087e06240598bcd028e00e464bc27906c9323e5608a8d0aa6010434e89e113423a542938d491d96280c06387e90096287c16683270479323663c85af0b4a058426485d898f3137c260851898e7154c34e842d08163402636c3990b5e16940b084cb0bb131ae3d287a3156e16cc6358545151a17744bd8a7b0aa635241fe8e73090531ae34e8d1e98cb03ac2a44b2d8f4a1e8c55b8835159e1a7441c8a670f5e1ec44018aab0f561fd459686190c22186c5e68a9d18ca152c2118ccd0fa22b248308a5098cb16cc0678c651d2a280a632ce7b0102379c528906117fd2cb62ed87a315562a342a98c931659318610a830898b3031419490f6965b1e8c3d28ab715562b3c2ed8c3714f6154c3d5830b0102316456487310f9a2cb454e8a1f0c2e06fc6c28c91140506fe0de81bf02c6317e025812098b31e8c5558a670bb61eac1858081186e29ec7158c59179a4184528839f1dc6263c5018a1f1b0a012c0de8163024131662ed81870c2e062c54e90210fa2280c528811f0e060d9c13b8c5582d20e722b1c7a30ac61fe43fd84f10ea21d7c5648bcd0c2e30e63e68a9c986b1f3c5284b5b8fa22a722b1c7a50f462adc61a8ac101422aac5678c3914722d6c34e87f90ff61cbc3b38c570ac5313618b8cba98731e8c3d28ab718722a345adcc4116b5310e30c87670fed2d6e3d187fb16b6186c5e64c418ed21fe261cc7fb0aa6176c29884350866176c61b8a7b0aa61a744f0895b192214d45018b291b2219fc50f831703be3dda61bc553185130d63d287a313b530c62218544985b0c545a34c2b885a1a8433e4c219c96287a050c7a3106e1e9455b87f90ff6182c3068bcd0ebe1da40504bff8e162b225e6c0290022004c007895c8ac700a42ed87a3151a2b043d2830906220d0c3db87b5068a01345018e0f0ac6005c53d84571703122424584c7083d2dde3808e0696b718643fd88010f5e438257ac04b04c1279e025825e93c70b0403049df81ea1522030c02900c1276e0508ab68ee300a430d8e410022003c806803d00760c423b7c76f011e1dc2394c0210e51275e7318e568ca720ac32949d3905641aa3f4c0230fd1273e3568b1c939700dc57a49c3806a3a1224bc497209926fe04b8f389377252c74749b790262f324d9c559204923ae19388ea935f)) (q (ReplayFast.packedGroup 6 0x2a02934d01312b9499e1cc85a49247200c3ea85db24860ff434d877b108a189492d80cf1246152c2a8847d084212bc91d526595aa498e3e38ac6a4773ee492f923b0fe61f1c9078a6103c249866ec8e92a4bf00cc55c8acb155a29a433687171846076461f8b15014e14a292ecae3146e0c54532525ba4b61f1c1818a32a4b70c0c51d4b01a4ae2c045669259901e2a9a92bcad1155a209456a525583ee494e5258a470e162932928c5ad134f004c00789a7083d493e0af8cbca49b47b4925c7cb0f8e292a8f6ca5322bb1f3c5654807a2ba2b544038acc816302c48f65225959e299c4158aaa9c4f389c9124fa79f4e2b4a924c56d14e930866108a66a48f10742108017134d491623d84c70841490e23783f508394576402915ca48329ec5648ac1151a2f84567523f859a297291ec279039d48ee336920f0fe548e656692379e7e2ad291ac7c7156148ce8f88abca45347ac91452319c221f2c528522f949e48b687f89eca4572b5c90bd217157148a69008ad6a44f2b5c90bc71b15a147d6428879ca3db05740a346e18d361b6437091f523da07dc51f8a531482292490b8a4aa4332b9453c8a8b0ab62aa27eccfd915aa486456b4c71951e2b0c6388a7ca44b29443e78ac882c7048409181630195488e5518a4914be3b8c4fd522195a62b3c5648a1f14722b0439889cea43f1c345524ffb9ff6284a90ecc4b13fd486e23e846f0a89486640d8aaca42f10b463a52158cda1c4c909c1df143148063df87c715913f667ec920115a53f66402880f15553b967ec8ee4a4232b1c55a871315a5483e5588741155d483637286d90839482e70c8ad6a41319b455b52078cda2ae2902ccc71431480e5108cc7157148064048aa8a3ff0b9442b879ca3eb29ec8fa8acea3fb2adc5608c1f143d47ee56b8a8d0bce2aaa8f2d1e5150547e655185e7150947de5688a890bce2a9a8faca8d159224f456051f3957a10b453b51f18e162aea8f6d1ed15a2202455351ed900e47b28f7caad0aa62a3a8f6c81f155947a68f48a8ea3d71efc3e08aca9f4f3e9c56651e9a1da2ab28f3ca8b0bce2aa2791caad1e462b528f2c5e71541478e2df8aa0a3c32c645504f9b95063e6c54451df93fa1c2c4fc51dd9042207c52d51dba3b6154c2ac89f6a3b72a042b589f29f173e2c5678ad3104a2aaa8ecce0713b5475e55a91d5959a1c6c56951d38cde107a8e8c38f00dd10662638418a39f0c4c18d830d2019473657b8300a027404c48751cb80de47262508700a38f062405980fa873701ac036839a9aa721446a951c58d3e19fa8e1c5690aae2ab42fe8a8ea38307fc3a2867ea37f1824302915b8022456a7dbc8511f6d46f616b83eaa3770b8c368825ea37316c4645504b96620e442e785c91732050c1f283e9067a06ea5b4c2010cfe136c8258305060236cc21b817d16d146de3a9875518d53f667ec8a6510162b528dac411090e13041fd51b384ea1c1a601c513180546c62ee855d0a6146be34786990d96088a8d6c0f10a9d46ae3b08bc0a35315142a4844f234f03ac63551a590e601128d1c70b1469233e46783bea343053c4df519f946a467638d8a38a3371b2c3484e7f904e0cd473f519994661c2c51751978732121a8cac61b0c3201828c9c0e506ad46463068800a31f2a0453584ff135d46360c5836d1b8e0a74141516f94961c345265159a2b218648b787f50ee2458e110831122c6150c717516f8ff2456430c876d0ee145668b7915910021a3472b516f900245bc6ad91710a9d462e40187faa313050c0805187867a0c3a847c75f211d46163868ac0a30708541885177868245da82cc6d720b146063059078a2ff3e6c541517d8b662a528bdc0ef062141663b59058a2f308645b5517781d20c3a470c75711c145d63868a8ca2e72a24868d0d115053a465498e91152d45c6226803ea2df03d4895516d921e45ae80d8916a2c740741888e572256458c01d51698ae215b44f8516793c61a528b2c6cb0d29458e2268698a2c30cec5c9515f970a1f928aec81915a1455e8ab8ad0a2b7003c0098940a2af455c565515981e6153a8abc70b15714556635830ca2a71d943b18c6aa2a31d643ad8c6aa29f29a44138ad0a29b1c3450c514b8e262aba8a4c757107a1ff28a3c4a91e71427684e8916a28b1134227800f007d450e0b281b8a283004c007801112e544fe41480a2a27b3f6c00780112277209400d513990e2012289bc85d0ff544d63858aaea2671c6c560429f84be097414f82e8a2631d9c400512f951a443e8878a86a25b0884184512b8ed61db46354e419c82153a894c0510242046c32c858e9cbb180c72e512785720b9a892c33d0615448e3689004a243314c3fc875d18d5447e17582a4a23b16a42d2813d223712840375119868a0d0c0265117871a370a88ad11513de0c844f55115866e0c94512511393fa0cdc5304fe38cce3f8c32e51118f9e1f345214cdd8b663372887c70d1511442e0268484a20b09ec00850f78f221982870c389070e01ba86fc6c9013d434e1c7838d00dd434638d8a8c851f0a4c147431d863a07e482f50cd8ea61d5400750c78b2e37fa014c029142a1ab455740298d3e1ae450b40098052002271bc0291c6d384e0148e12802300a4008400f8052003a009c029002539060148e409aab00a46aa4b8580522e12598c0291661) (ReplayFast.packedGroup 6 0x29ea9b5c7c5147e29245ef8a40a6d34ae454653678f8a282452489cf1445030e2b48a8f257210b406153658bfa1692638cac3144228ec1008c70a5d305f457947938f260faa2bcd2e90af2159453550bb959242ec552515580c245529b1c0b300753b7e76f8a52a6c329442df8a44a6bf479c56a535b8c064d6c2d3535d8f961efc528535b8306198a827c4a7209d4d6616a82a4a6af441495f5355807600f40054921894e24829a9ca450bce29029a8c32b14d13b1e7638a62a69f1f2c8ad534d8c561e1a927c5fd0b52493c2a65319811a4c6430985a8a6974d2430193190b514d2625385ff0b494afe38189e3257e1dda9a3c5a90b5a185446f5345884e2bda9a1c04f06a6095a9a0ca87192227f299fca45267b1f3c552533b94262a9c4cd8a5aa6730a443c35337989627da95ed2bd1516156450053358f8a2902992c00f02764c92999c7510ff94cc68118af2a65f0d4408d532d84360c42995c81b179924e60b48938a61701a409d808705014bde73189c8a51b16fc540527b87ca0fa41a38d6aa4e3298c1cf8a34a4cf14a40ab8524a47f48fc50a51a3810638bc4d140bb981e02ec0468f3b11be12848e94f77951649ec51b432385da1f2c5478a3b1be62812176d28d144502ee17680ba815f02bc01d42ed981e0e6497b85a48177303c93380bb0c02493205dc323181e499c05d82ed0dda1bbc23e847f083e0e6403585ad0162493465e814707fa185430892091eee2b6c938883305ae1fe41608257068e468a93dd021140149c656d81bd24ab04748d1d25318961f3c4fe4e09945e468c51942ed85da02ec20e86d724aa495c3e5925285db0c8c60792670176185430888df0b5a02c493d83fd083e10744d3806b00da11f423f86d720221db465e82ed037a38bc08e8285058608847048adb243a49c462589f8a4e31c2c9388a18a33f467c5174dd58e020afc383432381764c2c6ea832326194ca618d833113d54c9e3e58a468647303c3008b09064616942d4847d08f6128432f818302b64824992d31500dd4a667089298a6474c7c39b93218f96293298fc7cb1491375605d8dd5261b48c491552f7981e107c1cc806b00da4bda6eacc6d01764c2c98686ed08f611bc6ea8617181e107c1cc806b0b5a1c043b492089c871da4721531d9896280a98dc1e5039d4c66045877725f94c5e3e28a4ca62b1da4989c2710e054c460a08084a61f2f34809c01120254c366ed8c0f083e0e6403687071e76441479c530b81764762984d09524f308541848311068249e2983c76d042e1a62982c8010b4a4c0e27588dea6031ba420e52ff947a0eac51152f99c222b5a97ad1050e0502ee60780bb25ea4b54374806b00da130c19192f78b5a386c00a8f38a5eb02ec97c86cf25ee0e6479d51ff9e76128404592fd0b52063430180b525ea47fa97ec13702824bd403752fb8312050418881cd01094bde97b872f0eaa43343a989e3236e004478e8101121e0c4461e900ca3270c441849193007502c62d280b10b594be67b18b6d0de54bde1cc8700a5eb3b1404252f3951a2b04978cc2914f502ee05d924c8163062c05852ef886614c2976ca7b15824bae5ef8a8ca5d327cc2b089f0a4fb08841885251955215ac50051e394a20ed451c441ba4fa291a191cf630836132c2d240bb8176303c83b908f0732185c30a92508177107423e847b23c602ec23792d10dd20c8c41e907725621d7c973c2db0f394ac630a86171c7548260078146a3c7180441d8c0f0cb90c8e972832307fa478a191ca5115a6287c51c8a6706460e7c95840bba0ee185c30a80bb211e425603081d598d60c4205dd2e50d361074374847d08de4b441fe8c0f083e0e6484a85a50b5a01ac2578601028e32f4052831103ea478c55b895b134227845558ac115a6287c54692091a8e4ae40ee81d5086602ea8f1d2e70e262ad454191e325714b9e563805d15494b96367841ca5c70e7c52e52e1a5c21cdc3998abaa5c32af43a08ac4a5bf1e8c8ec52dd8bfe13ca96dc6d90dca106a96cc31b145d4b5e13b8706a5ab1b74374841aa5a710048ec528180224a026eac6150ece3752968c6110a894b3e3378c0ea59b4ae49498a8ea597167438084f10eed4b260fb8f28a58f0c8c59a52c5a58a4b1c553881514b54b1e409881714c54b165568ad1105629a2961c811101a298a960c5cb00dd45be3e2916ea57f073c04352bd8ae2155c4f952bb95522b344158a64a573155c29252b78e1a245a95accd114a1379613a8de500214ace0088bcd001e404a704ce4f1c122992958ca3915822cd450f52af8f8a291a7a8cf5115554ab65288a3914ce2b044c78a1e9c772f340098011001e38ea955caab0aba2a32954cadb0a494a9e9198aaea54b1b943698776a50b2d4494285a4a547003c27490d4a543153c2a285850a814a7e9478ad2a53b155c8a0529b8eea020a403c80715ae2b4c4068acea5333bd45285297949e4a563e58ad4a5271f2c520529194fa2a3c6148ac2a51f1c34566528d948237cc4f6528b83ee294a944cacb0e1a2b42943c37121fd4a1646f83f701114a0e18d8a3aa503183c009927f801e36f293eccdb0cd949ee23783f508a149e605980f8a3bb47745318823154d49de6148a8aa4eb21943e38a75157630dc543527394322ac4938cf6b13f949be6de8df0a4db003c00d526b8ace))) (q (q (ReplayFast.packedGroup 6 0x257c4d28acb157229a455692072386308c38b81d910fa3eac17a523ba4ba1f1c4a78a61249228cc1d5923b24b54d6e2ed85fd24ca4ac43e3935994fa2b0c93bd0d9151d49d62ed860f0bfe2b6c93a8abf24ee29e293ad27514fa2b0c0618aac924706f48b68411095e01b41fb8f630b5a483433781271e7600643f283650506023c93288450c4a211c379892321f640ec0678df926ae29a45568c5914094d5e3e3925f94c22a9462c89fc9247211442385db07de0ff434d925d12461f1c4f2895f134a2ae45348aad240e470c92f8c230e2e076443e88ad10cd248e4238acb14c228cc1d58922a2db06f41fb866f1ec60ff434d84210dd245b29a3c36f05494b961c392db84de4d6296ac56d14dd4ac653a8abb150e492461452a584de4e54152526ba43a1d6c3ce82b90d31487600982e52059483633787a8a40b0a641b251d384de0d92816c4e309e21e727b1cf3b209e307e6ea8012903f207c00d447b8e1649aa156c83518a506f615681bd0f4648341cdc66f23b10ab60de80bb055a0e6c5a885a50b5244740a18363054611ec3d687fa88f7130c96d84a7017611ec9ce935688f7130c96d84a7010e307c381439b837a1e8c05d91ff08f602ec8ff866f0736474a156c1bd01761e8c156921d0b49307e3bb92a50d8e3d8a156cc1f017635d433782ad23a5307e05d8d7508f706f436c80bb0dca3d8c86a890f0dce2434366891107fa307a0dec1bd01764ea4337847b205a4a1426190d323fe432c9029268a3a74354934502da5ca19bc23d80bb037a4ea48ff904f205a43549bb87010fea1f94934502d81760ab49d4447b817606f48e9847b25aa130c942447ba3a602ec0de93a923fe19bc97286f308f640b28ffcd3d0b464e12816c3fd250a130c86991ff240a40b28ffd2850b460db413b827d0dfe01bc1c48169205a47fc95151d3837a02ec6ba93a9037a02ec95887e523a6130c65c52b1a5621d441568700a5634ac490ec4c3214d432e94285a3270a0db413b827d00de05a4865921d25454c061569376a563435486552858b5a0d8c383521d831a02d2902c617028a401c951502da05a243a0dec1bd0cde4c0490e866f07fa1a6c8b6d2030f8e48145584eaf83a24dfa0ded21d017645b433792e50dde1bb43b7847b037a200c40387e5071a0e2c9d792c507324d6c2ff85ad00220d8c10782c3049a073a0ded2e50cde1bbc90e80bb22da1a6c94285db1d5e3cec8ec81bd0fca0d946c4897f247a183c2ff8adb22ae216c6098e0908df4b847cd87f30a6a1f1c17f867f157506f605d92e50cde45b490e92851d5e16b409e80150dda3cec8ec80cb07160d8c1b785db08de11fc23e876f0dde0ff495881bd25ce4c14307854b002215041078dcd049e48f2982cadb23bd4b9e1088309049e073a958c0150196176c2ff85fd00224c2410791c70586094c0b192bd0372477a90ed16d0cde02ec9a38143243a4ac43748f63160e00443af8279041e0b6416152b1a43a02ec9a3814322da19bc97286f308f64c1430a92b1211e0042958d347027a4ac413c836525ce0e74036841ea5cf1d7c41e92e6a43b02ec9a3813d028645b400a866f25ca0ff437786ed08fa11fc23792d1250a176c30a8601002209e41b2836f23b2422c0de80cb15b64c248efd1c7023a3ddc90e90ff23bd4a169d093aea2db02ec9428eaf21aa245c8b687c7128145b605d866f250a3abc86a916d0b5a04f40448087007200ec79d85db0c2218044b992b1105e1f9480c838b083a032c4b59021037a11f49c3516da50a3abc86a916ca75f16942d484c3027a01ba9d6ca33075629829cdc03b007a0c4c18d830f12d54b9605d92e51bb610049cd827f00224eae0a1836ca73719bc05d869b27361b5c20e539b87fa4e6c88353a98b4a130c8e950cba19625029cdc39921a94b9633792e527354e9e5638ab1143228cc0ef8930a74b13b42788698a74309cc1b2838d23b14e6e33780bb083e10741cc924300d601b423e847f0dae435479d85a5019607cc9cd916d273a17fc27891d90d3231fc6c4836f071606f41a8812527422b1c9d1d0ff13f94e863e39156a73f1c2c52e539da47a0874008539b8c2a45b491e868923454e6613981cea72f40844b55107a20e243a9cac24105854e4e8f88aaea723077c50f538f900636fc7c5538d8e16245a9c5c0870112021494d5003a00628d26f0c8511bc14e263868aaaa70f0474489499b958a29844cd8a18a70b09fc1b6538394ba4e063858a60a6ff004491e8e3105721e7210dc011043648f29beca85141e2a1c67e8a28a47b48f4008537b94c228cc1d583cca6f334f404493778e0237543bb439b8cde0e6205dc0bb0f460e6a9bac70b148d18860478620987b1cdc61e439b817619bc20e86e507364c32935d1f3151133666ea904f19b10e6e1cd87a3017548965578a171c96297a4c7ca1514ba263c517508594be0e7c518439b81764dcc1fe866f083e1074921806b00da11f437286eb25a2489441c87fb0ff20e6c30b908507ca0fa41a581baa44b4dcc912926b148a3524520526b9ea21f146a48a8c9ea33d445535225a6e64d849ba8f510b7e30866108ab6a3bb47749124e719ce249ac535528da51a2a329bacacf0b7e2a9a9b9c8371b7d02ee33780baa6e34ae4520536fa572295a9b6d2d11ada13bc2294d0395822a345678aab1a06) (ReplayFast.packedGroup 6 0x4b02935c6db2552423493552a9a11a496c82081430b5e19d42a2928d8a9e03ac2ca527d8cea153a935d25b2082050c84b8e851fd2472a92dc75520c141060098c6b208149166148a8ea3af074c0fd81c69c77128c0444d298946004a65bc06d196d30462b492d48fff4a3499b4673957e28745638ca7146d19be2bf81b708fd0a1e151839c849716bc0a2827304de00fc2248f9c837b1b1c8ec40bb8db202ec0de84cb24f902ee12581bd099616c41fe866f0b9234a405d824b0db21fec3378833037a1f845988d2110024c0c3b590771c5619cc36486cb18220bac00c8f9d050d19be36c824b0176348440093030ed61a1c83b8e2b037a16c43378e3b1f9e0ff43ff4e3b8b5e050c71d4f9d8026050c2d740bb837a02ec2e4824b099616c41fe866f1a533e74210847d24b502ee36c824b037a19bc69480bb09963e741fb85af02c232f400b8147171a16c41fe84210d9e4b348eb4d298cde06f426586d904960e6421086cf24891e462a2857f1a511b6636c87a30f21496e2a292a88f2319bc0de84cb04961b642e48f9d084211f42a2926a8db319bc12587910db24dcc63646d9a4b606f4265866f0f221b6420f80170732092c63685af0b96051c04693772499496e0de84cb0cde1e4436c83990496491663685cb25b601ba3c8c66f037a132c20f8017084211f492283991f3a092c2d883fd18da16bc2e5925b268e1e440a381830cca20ec3ffc39b26ae475a3c8c1bd099619bc20f824b18da3e7492d85cb00de0e642d7814325ae47643c8883b0ffe004a92dc1bd099619bc20f824b18da172c1cc85af002e108423e92451f3a16c41fe925b028e151404681830cca4d6465c9376a6b34d64908525b837a132c337935b0732092c63685cb00de4b5c2d883fd24b6482a9adc1bd099619bc125842108fa3e742a24e1d9c3a3b7a997c051265d4d661cd93578f8a4dc2982d305150d4d1e5d4864f25a14cde54589c1130224ec5358a570ada3f0a982d2b9158d1e463ae87fd0f2213ca971c03f007615320f7d0e104ee35d40f782e121c20a9293ec6c70da61082370c29d0e0d092e12581bd0b3a49f437086110c1e4b8c36f86d326ee4b7a971c1bd099619bc21052a5a1c20da2370c24b0f461b8430b861524fa06f42ce84cb0cde107c9528012a5b74b5c8ec46e184961e8c93e824b037a132c33792db0c42107c21085d900321b4c03492cb0506258437052db8cde49f40de859d181e477c952cdd523b149f612581bd09961b6636c86e5084149d6555920d8f8a2912125d27524fa18440de859f241a2cc4952824aa59f2a8458c8aa69c672e141f48e3307c949664069258a587209453152a5a48e49345a6c38d169949f60de920d0b9249aa93ac24b037a16746ea91df248e49ae2d883fd2551496e3df839ba6d22b4a125d2cf037b06f41fb824b0f460e6c2d252558e262a92370c6e123b1491e307861300251b8636384130dc148762788774a3bf17fc3018012a1ef287c55b80631405248e2df8aa4873706f41fb8f6312460e6a70dc365056e0f924d3d0e125b601ba4a4c2db07d1248e12587a3049606f41fb8f631e7648a430a82ad0025092e0de83f7049616923fac805156e4e44179447fa1ee197a125c1bd07ea0fdc00b83fd0bb6092c49185ad1e763d8c0588e1b1292056c3f2866f248e11f423f91df249a1854308860110661fd44d3921d0d320884982925306e248ee52e8a610e16298a90ecadb0dde4c248e39254a3bf20bc9264923837a0fdc7b1824b1c4d11be9718a46849706f41fa83f70b5a3cec09e920d0cde491412588030fca0e341c5806f0822248c30a87f900261db423749239246453e8608ad5159a205453250c1a586453a491d16d12461b448604923924645b67fe8ad514ca205c5544ffd9ffa20444078a5a9ffb2ab44148a689247176c2fe89231bf32afc53c897b1515248e9ac881114aa295c86c8a5e849706f41fb85ad027a483400b80cb0cde3d8c79d85db07ea00641fe824b0c2a18443008013211e11bc3b69011260e1a647fe86f703de0af415c822108fa11fc2089305268e01ba237d08f0dda1bbc208806f071a0b4c3f287f52549092e0de83f70b5a48343378f631e760fd400c83fd08de01b420889230dda45b41b7838b247604f47fe85db0dee1bb400b80cb0496183c00982170d321cbc8ef927d2076033c6fc935722ad477e8ab921d1c11092e37b86ed0bb6189456d858f274a086412591dea47748340de801907ea0fdc7b1846f00da16b4337841112461bb48b6838b0bb61bdc79d85ff0bfa004c10b915724f21a64704872f243b1f1c5628f6714c145b61b28faf85060af415f8698924706f4237806d07ee483433792451ec63cec1fa801912461b447d7916d0eb61a6415c87df0f3945b61c587df24394306422926a9f5f1f943c490c10d3111be0de83f70b5a04f4906866f1ec63cec2ed83f507de00641fe806f08420a241c684590fca0d941378013099e13c430785ff15b645b4292885b22ae48e423786790dae1a641118f9b25ee2ff464a80cf0a62449421c93371d462372237c6ef0d3611bc7048f9b1f5e43ea8b6c6cf12471dec0de83f7241a19bc3ea8f631e760fbc1fe869b22da12bc20886f312460dbc1c5927500264d6c31292652476460c81d80cf1bf24d5c87f8a04a477176c92e923b13ca)) (q (ReplayFast.packedGroup 6 0x4e4450985690f96394c504892714164fde5c290a6a7eb003c78e49278ad226b449387d50df21dec611832b27e741b47495391a19a02ec9ec84590d364e429f8c33505e623ac78f837f097a3a4a9c8cfdd0df21dec2b48b7d1ca63eac9c885b127c618cc9f4c74709a219f29c8c7d50ef64e445be8e4f20da077c9e853e38b622cc429386370c660a2487553d98942143c2e684cca723211c8af526183ee29128e8d0a7222e4742866c69b0b92211428993dd0fca4f1430185ff170a49843978755219a278c33f91df00223c74100919312d549863ce8703056e0a8417241dd83d207743df8ab683bb23ec03381dd1f5607749ea87bf1fba15a4729832f0df21dec9304c6796d2319a930c95b272241b49e84faba5ee15a44e441dda7aa07a43798513278a1a6c7d586030bfe46240ee8d0fa4621efc5338bcd10a243843aa82db1a1e0fa28c4c7bf13c13eae0f493d50de649848c4869b27ce2df428993c50f7e299c9cc872f1f55498634d93e4a3131a6c0eed3e716fa1be43bd87bf24c1019e0f493d50de6176c9f1806727ba07748c481f7149146269ef8277071a42346ce918906d507762ed93dd03ba4f640fb8a08a7b34f7c13b838d21e242346ce836b02863c720eec69b27ca1a6c9f493e70bb64f7422c93d90512077478f840527e2179c2f585ed11122d9c21b87eb0cf94fc60fb93df14894f6634d93e716fa176c9ee845927b207dc5228fab27be1cbc6d34fdd8f963f729f7d1171661019e03393ed8f7e2b029e2c0bb2789019e03388fb8f7e287a033c06727c607a49ea88fb0de54fae281863c91f71a6c9f493e70df211643bd87bf13c22aac2f585ed27b2016447d53d9a7d24f9c5be85e70bd617b478293d91111019e0f486f327c6019c9ea53e983fe1d2433f53998a2621447da806f036a4e629e2c4a10b8e1332033c69b27ce2df437c877b27ca1efc9c8832f1f564984033866d0e5e1d1c53384bd278a23ec2fb8a8ca7cf00dc01a8680a7cb0cbc7c453e38bb607a49ea86f30f524f749f081f7148d4f869ef8277071a2c4c8788d75121d4f7e598911ca7bb172442285130fca4dc432e81650b1216a42d2818309422e140dc4eb581e63ad29edc4a109994f665b381fa9e0b17b478241fb800a07ec21b8680a7af3a8c0ce863ca7ab07a43bd869b24521f543e389d5132a253c5588abb1432077c33684bd24c2298442393d105123a845988a4b27a70e2c3f253d1865e1cac47f8881018e0bda7d5c1df065e19b42028f6520da3eaa930c1df065e19b425e806727a21d1c47d83af1116498247dc32f110a23ec836872aa7a3077c197866d080a3d944758faba13e3eac17b53cf818e0dfc17d53cd8b124f2e0c193c982b606e29e3c5130af619729e2c8510a2615ec2fe8fb5255219729e1c26515814efe2b68a3e83d31e9c0f453bd8c0616a22a3c5fd0af6151a997c7cb149d4c06072803a88f3153c23c8548a47b0b3c3c351298636289a0f4c1e922524be28f1c7c514a544a60f49230966b28e48f18b349eef073466b4eb5a5ea00ea4e1c181138538367a987bf158228e453387371ecd2ffe25690d48fff1b6c36e81e9260219c405d869b20ee185430b91290ffe004491e8c5304f2362441e836d027a0e723ffc6150c22115430b877b27821ffc41e8c532546004c9de47ff8c02184490c86150bb60e74035813d02d205941b685ad050612b415e801717fe0c4406785350ffe2a325ffc5db1c1a4cbc7bb92b117fe4efc75a53c186ca0d9c14181450b460fec04351298c02184430a84550c2e176c0368fe90a2a05146c785a307f64ef413981cf272a086c9bf81f506a238348948f7725622ffc34093bf8f82432a9dec95d0f82245a9ddd2a316a138ee71d8b06a60307a498092a9277620f46f693b8a777314c6a090770b3e185c1b680110505350630a8d40a7730d9c2cf9076a60332dc935c60120ed432e53d842d15193ad63e08ac1143e29ec75a8a3883d31e9c0f4492186da0b0c0a1801083d302ec935922903d2432c9db894112424ea20f4cd3d276a12840f4806f027a4e12865d22924d64ee4490c92126ee12a42ce84a121964c029dcd22924d602ec34d8f530f7e2b0439b867f03ea4edc9d4937912ba128413f81cf03d244744b0806ea76f12a41fd870109de4dda9dacd3d04fe073c253870305821dda9d9c43f07f54ec62d485a5027a127403753af9592333456753a9828a2d447f483670b5e4aa40b684c50bb14e960a193a19fd24e1a9ccd2a926e14e561c38d8927314e1e0048366a6e3198c240866097ff2ffc560526b8db648a4846925b24d6456c5618a7d26e2176c3018613155a30dc5475371a11a496c8ad8143212e16a41b38fe902da472a935d26b24521b6c2ed93710c06184c90c87bf25e54dc68469369a4b64d6e3df8bcca4d749ac9acc7bf15a53c6e0078f1aa66f2b9c4ae52cd99ea2a32935d22924b6423436d86dd0d3649ac99b8ae526ae050c2d492a904ee1c0c39792cca6af0044009800f2282158448a5337a66e05c40a185a90b5e16c425487bf12b627845608a1f14f62a341cd842d0a4e431476583ff016e4bcc86d80cf138602d48fd868312ba39743978ec4a66f04040088013001e450448a8c290bce3f6c966872f26071c0c13b92dba552447296ac31112d54b363df92eca583114c2a252a98b8e) (ReplayFast.packedGroup 6 0xe4c28880cd0de60b8c3ce89e318260d540db83d5009e4ca46b8825686ab0b8c7db83eb068e164a066c5fd0a2202ec266849d1c42168c30185ff0bb607a437481f30c8e3edc2c486e924ca144405d84cd093a0dbc0f493370f3a0fac06689e306aa34dc541533785b60f4c00780111f2245048aa9396819b144405d84cd093a1e743bc8e31019a021a323c647036e442a066cfb707d60c4c06680b5019e14d465d8a0ea4cb154495e81b71f6d4926033880308fe1f9468743558dd216241aa4fd9a78a457a6f0cd0f08fe019c6f093d90f963b82687d22900ce19bc7ec85ff0c0620449e28d0e8cdf019c407866f1fb9354e250915e8cdf19bc23f80671006354c77987f50fca3dae1c5924c9de70e443f24d538cde11fc03388111006354c3fa8de18f8e3bca3fad3c500de1fd43f24d5394be200c34d80690fca0e342d485a5197a1e2c77987411aa6295433a854f17be295a6a9c51326e219740c1858903711e2e3f2838d00d216a465e829d15ce4f74846870308a61e2c3aa854f0cc6197490481ad0b2519be3379230995f07445a947f582be16a2337c067100a3b947ec847f10062d443fa86e905c632bc6a985111bc2198c9b281af276212644ae91f5179a09e44f183650cde0dbc1ea804f1406095c062833103a20bea6a9d26300dd32be0338ee5100a1fd4171847f16a20e1c9148275266d1fd6033880503d22adc7728fd908fe200c3798a1f26e206dc50183391ed511fe033880f195e11fa321c0131fb511fe23f85db03d2019c40288031fb23b9456085fd2552190c1708a8d12f629ec37483e907d60dbc18987f4993743841f4447f8b6207a4033880f08fe326c0f4847f0b62019c4028ab7208629ea23fc067101e11fc657c5c91fb911fe2d88067100a3f647728d53159211fc2bd8589151a32bc5014d538b8e144c2d8880510064e643a98755179a06bc6018665140615ec6578a8c993717246088aa1191629ba23fc51315821ba434d8d53009a1b6464d8c7480cf019c23f926480cf07a423f93f900ce4dec91a86e90d361dec2ed93e10faa1f1c5be89d524924ac486e85fd052a4ff29bdc47f03d248d423f937b24994ffe3e38abaa7fb2a944d5872b191623fc2e08880a6f74fe40f480670dd211fc9ff86e90ef61a6c9f0937b0f8e4ff27dcc40b1f714ff65be87d513aa2a9486e829527fa17042de8e92a6f7211493185a90fca050c1b7838b21a61444331865d032206e408790fb24ba1f1c9bd53ff8b62172491a8c110f8e322c53a53fda0864f863e38a7488ff4fe423f93e1265e02ec9ff91d109424f6c86a878b27f94f86033847f27f24cbc97bd3e127bd11fe9fc806703d211fc97b932701764ffc8e8806b00da4f6c3c591caa7ff2cc42ce92d6a5ef1be43ea86e90ef64bdc3e5892f136a4efca168a3ea5ef4bdc9ff878928571f9494284a123a1503e8218b530b8250aa9ffd1d1222e503a9ecc845278a4d5e86987e4a5ef16c4598859d25ae4ffa23fc47f27f2019c0f493570d361ba437c87d50ef648646088b7d25ee1f2c7ee93d9147e102c86e89ab285d4f6637493d8a7ff1f2c8218a3e88ff4fe42ed847f2862479c2e48ae727fe4cbaa18c47f27f2176c03386e928622b9c2d485a5094219d4a19878925fa507c4b280b30a9d50ce2d48ae70fca057c2a793ff197950c62ed8b31265e4f8616f9411071a509223fc1e927f2019c23f85db26af4f8499352c186e20cac1e5447f8bb61ba434d92c108fe1a6c37492c10bb64d5c90c91f8a6af1a6c2ed86f90faa1ba43bd8b7d24324d5ca148fdd08164374729942fa4ce50aa9abca6b0bce29ba90cc6e90b9221149e287e5211a4f642d4815f00de0a74381878b0eaa198c0c1920888ff15442bc92190b9221149e2847f0cba06cc0d6878b0a1601bc9899356a583176c96086f90faa1dec5be93d90f9628fc4da942d881643748219267097e50ae14a8e92a7b350449ef838d05be09dc9ec52c18aa230442e4934915ce4b02a14c09b012a27042168466a84f109c1f944d589b6135469753c58a224f12a12c27721e209d44b2542398c6082aa10c72f17bd507e846941f0021451e00c9146a83f1d5497a4d138952344c1fd427583ca09d4152541d808a11a2a0dc347036e0fb2a0cc7c51491505e3e28a3ea82b128469e54138b7e259aa08c4a9211a496c7ce540f80d6472aa06c4a10e0d502e92d8010a7b30a9487881d103ca437448a5263827a16a2033c06727b2498aa04cb3105c2412aa03cc23280b18cc59084d111da4f52a00c5c9108a144c33187e50cba05942c485a9028606e29ecc1e90de64fe405d93d900ce50144238b850fca2cc43e59400a80b019c0f48a1d156a2994a028e4b149d50169fc81e90de602eca01d3d923a150060f78a4ea7ff4f7c1c6827721e235d44b253fd9c5a34e44b253fb828a4ea45cd836d0c2609f400753f983d21ea29f4cd3d1aea12848704c8180b62c844778c80a7c71d1c21a867c99032bcc2818c80a7ab2bcc28181970c714ece25493b2a723011c11e4927a1c2429a0eec09701320f3a033d3d50df207a43bd806713a2252c50b8aaf27da1f540ee8aa30ad2394c0ef832f05e60a5c9e841dd8b9221143f2836f1f7d019e03381e927aa1bcc0ee80bb27b2249c3e591d1148d43362b485b10a4a18cc25a93e927c5249e05d93d9219a)))) (q (q (q (ReplayFast.packedGroup 6 0x7a4377803d057a08a407290fa9e0b246c16987030e0e13ac3bb4eaf8e6e4c7a719c06727f21724598828903d21bbc34d897f0482093c15187030e0e1cbc27585a10eee0dac153830924ba2dcc99087cb1f1a25d45248a45147a288c1d58d7f1ece385e4db8f049bc314349ed4d718f8e2b126a9c53708662bdc1824caf80fa3d2c462923c97bb2a8c2ae8a8497ab14a43358cc096d34fa4934478b80b623cc2e2466f92fe095a323c27f039d11fe1518d9c87ab2af48998aae84d315ec2a241ef8cba033623a854481871f2c4f640918b8e143432e406783d21a6c0338ad51572030c2ed80cd01221ba40f782e3108e470c94885fd0c1e184c8ad81fb14a62ab453e87d512be27943bd8269095e1c5428a8acb0eaa33b2134c7cf281d07ee1c5927b06cd07be0338a6901221ba453e822b0186176c0f48ab915862b544d2895f13ca1a6c8e1840b03de2ab48b690dd184626ac14a8c3f10fa21d40ec8529017e031487a41efa386176c2fe9244812303343ea81e900ce2ae45618ad5134a257c4f2877b0d361bcc51084590122211c134409183d2019c56a80c3019a1bcc0f7916d2516019c53481e915aa030c06686f303de2ab48b68ac30db2500c56a8a210d360cd4657809083df116451085db15721a6c2fe85ff0c06144c547915b065e470c0f78a6905b647d44f18d370c8d07be2ff860322b621142e48e4b14a61e2c3f240cd83d2019c55c8ad515ae03343748a7d03de2ab42df904283df019c06686e914fa030c2ed8ad5158617f493b40cd80ce288456b80cd155a07a40338ad50b7e0cbc0fd40cd819a019c0f486f315ae030c2ff86030a26456c16d847f1c3103360f48067018629a456b8ad50ef61a6c8e18ab914422b5419a89a512be27949018bd51f85030e0f4806715722b0c56a869b03de03341ea8aad0ad219bc3748a7d08162da45ee85a50b5219d46878393197a153c0614d0f908e1f925eecaad0ad2414a5b4c847071646e43f2466f80ce2b5406681ef108e1f540f48ab9158626944af89e50ef61a6c3798a2108b209a60ef832f0cda103420286470cde294c73c8f7b27a209a48eb466f87161f941b28b310532412a323cab91442077c561866d080a26944af89e514762da470b43d5819a07bc42385c917ba19bc7b540cd80ce4be40338ad703de07a40668e1916a2191c57390e1282a2502066c5b100ce2b5c0f781e915722b54066838725522ab40fd832f14421ba48218a7c819b16c40338ad703d22ae45618ad50d36033455686d90e262b2c0fd83671aea0514689939a83f72ae456a8569191629f43748a2103be1f6417940cd95ae033470c41ef80ce07a455c81ef03f6343c1b78ad51f7e288434d86e914fa1f544af89e50ef6493437c9219155a0f542de940e9a1f07ec1b781ef00ce29a40f48ac3071a434c1c78b311fce2d4405d89411a1e200c8b685112802002426686f306c6050c24c92e726fe28ec0e889869a1f434c1c7838d1fce2cc45a88941282a02ec56a935114d22ae46878aad071e0e347f38b3116a2250486988450a22500400484cd14fa050c24c8eaf21b907ee0f7806714d207a455c8ad515861a6c7d98aad22da07ec6a985a90b4a4d449458d0f0dd22b9c84684a114fa19d43f2840b01861e242a7870325fa32f4882930a9aa7019c0f48ab915aa16c41ea47f5987e2c8444288ed032e4faa1eaca5314d20dc43fa41fb83de3ecc8b68067155a29a456a8ac303d20f540fd93511a1f1a6c55c8acb15aa1c5c4d2895f13ca1c542b480910b8230fc65786e914fa102c86e81d90a5202fc2d28b15091e509a657cab91442480c5eac1df20ad024656a856915961a6c55c87150e2e26944af89e50ef602420fdc067159629a40f48ab915862b544d2895f13ca1dec34d85b1166217241448aad22da15a438a935101233b2c6458a7d0dd2288490181df2382101433993cf187e2c8404888db162a23b49ea85e903f519ce3a1867d09b2501a1eac64728222cc465783d483df019c0f48ab903de2f543394caf8b4205148d9894097ab2b545ea8ad70e262b2c5738b511282430ca0f4bd586de16c43fad35120860bcc53e81df0dd22882339c06725f107be0f4806703dd191e5a88ae71aea25020f7cad724161f1452994111b96507c0f78941094e2f521eac27706d507bea0f915b128209f487840cda552033413b87530eaa456c0a1836a819b09dca088ec521e22502033c0cd00ce0f5432381ef0ce6200c8b685ff0c063c6c997878b8b92434c28880bb099a168c1b682bf056e1e72323c1ef07aa0334323867387164cba323c1ef07aa033403381e922da191c997466f8f161fd2323cab50b921a6c1c690d3071e2d447f380090b4a50044b28363028612643798a790022083c65781ce83df0f5406680671006191c0f787e50d36173459885cf0b921674170902d0cde3ae46878e330ce5343e1f483e5067a24d2337cdd51d723c6a0f7c0cd265e0f5403388030fca033455f81e900ce200c1ea8ab50c8e07bc5638bdd15521a6c2d88b3105c2412c51b8ca7143a1ba46138a7883df0d549ef92f70b9a07ba323c80317ba45b22c9c13d06cd11fe3aa91f487ab4d64066c067101e03347ee4355a11a354c3f285ad1e764a146ea839324110336687866f08fe07a403388030bfa17fc3018de11de63f64924836f170a) (ReplayFast.packedGroup 6 0x2e1416e9425265d09360f480670dde1bb49fc8009049a48cc0ae8aa3157a0f0407e824f0aa2120423e8583150a09ec9ed8b85214e4c7a127c15d15460d1c025824f23f22a145ee86d90a6a033c2988123084606446dd427b929616c459882891c65093e0ae8aa3068e012c05d93b3049e09ec058c38b170a0e4c25085ad016232f4090427b99b2413c25093190202367498f424f868e16c42e68b31170a0b742b482751222039c6558120849b093413d873703d2019c37786ed27f200240ae869b049e2df47c68bc71a1207d43858aa5150e262c9f18433019e2ca40058a32849f0574025858316321cdc1e0822b0d3615a438f8b7d1f1a2f1c684824f084613d42a287870bb60aac16786331d46230a126c27b03d2019c37786ed27f200240ae804b1b561544240847d0b0609345c285cd27b5093634d8bc703ea2df44b393db276e413c34d8bc703ea34249f387371f1a2df41a383c104563f744b9806f029606c45d1824d12fe441412b8171026e0b142d487870bb613e438f87f3056232ba126c1cf049a0f8a5d1c1f104ae0b5c3bb91d1174525ce39b8347078203f414482dd04ea095c4bf870312e61ddc21a8e330bce262c1538ea325d21fca4b3c347078203f42d88b3105120b7413a825712fe2c4c4b98e3312cd25ce4b990f1252538ce2f3898b20fa18dc0a789d692cf259c8788e178f9629126d5cdab04f607a403386ef0dda4fe4004815d1b5f012c05d8cd918f23a742424dab84f607a403386ef0dda4fe4004815d068e012c2e68b3105ba2f1c12781f518f2146412b84e512fe1c1213dc1e900ce1bbc37693f9001209ec6b84d77863628d213dc27b170a173425080bb16c713343a3c50526ed09ee4a989d902ba1a6c13d87470aa2160c8fb8a890a6a19f42198435019e19fc0fa8b29230e28d23a3c27b02ba0d1c025869b01761d1c66c8c7916c51d1e2e68b3105ba19fc33e81f50846095c242897f18f21464272870484f70574553895313b2116434d827b090211f42c191f7219a1f2c526865ba7b6429a13dc7490e8e1cbc0ae8aa7068e012c13d869b01764edc66c8703209e31e4250897f090a108c6d58681263207d4882825700360b5c007427b9332276422c85b116623b142b480bb04f6033c4c58a892766039c00d427b8242048c05b81910a5618dc31e840d0bda35da0aec3470096172442481b70b12250c9b885ff0c0646f4635400980ce00240498067001235c48f8806704f605740f486ef0dda00249fc92e11ae247140fa87cb0cb61f1c970804b154a292c6d78583150e179c4c587f3019e43ec9d64dafa1a6342421180bb25c21dbc34d824f09ea31e4282878721aa16b42d283fb058a0d8c490926e8cb7173486983958e16292a13dc067001235c48f881e900ce1bb42c4815d0dde00246b8804b27f21c2c12787cb0a1a434c525415d80ce07a437786ed27f200240ae885b1ae21f942d885cd16620a248f88d7100964e04970869b238a00d45be827b0aa2160c3e38aa5150e179c421887718461fcc1d68f4a84f7093c38584f50a32138c5528c310ad2210c543415da7f2172403380090fca35c48f8806703d21bbc37680091ae216249fc85c90096342412784230cb619242d485451b1e049408e8341238d00269fc81e900ce1bb4004815d04d34cbc05d90d30b9a1284a0a93db21aa11d41fd896482bb019c004815d10b609069fc87e527de4cba0aed3f90b92019c0f486ed017637849db934926963c6c6ce932e8013019c120826902ba385c0f486ed0dde012c9fc904f19b231e425090d3263e09ec7868daf072a05940af8169001237346c5818d0b0618926d7c2a30542095a13dc73700960d0412787cb0b0628f45228a231482179c7b3424183d2019c376858904d2057470b86ef00964fe434d80bb1bc2434c98f827b072a06cc0b48125023a0d0406787cb147a0904511427b8e6e0a841518b7d1f1a2f1c68481f50846095c92783410f9628f45208a2327c610cc1d58b291a6509a60ae8e1727f2019c66c93210942434a0aece1727f2019c0ae885b0fc909061d58d3282bb385c9fc81e900ce1bb43778daf02ba0902127c69b0e6e1b645b14241848206cc035858900961a6c05d87e5276e4d249a5824f04f60c4c1a0931f0e6e19f43e58423147a288c24283ab1ece192418182690a5e290213dc123024a31ac06480af04f64afa127c06b214d090605d93b726923364250806f26963c14152827704e21f2c794415d83d2019c3778e171b5e1bb42c4804b0d3625fc120824f1c6601a40f881b3024a057403487030e0e3a1427587771cba17f479890989c6707445898cd9209e1c0c250872f0eee01bc6ce828903ca0c24043925d014a2dcc7c687cb12ea2924511909f0cda10146bf88669b5f298c36c8daf1c6601ac9db904f0f964d2c52693b51b3a49b2719ccd90f961284526806f04ee3c141524daf83a225fc1268c51149a43c4589801b1b5e09d4a0a806e9c2f4fe40f480670dda1bbc34d8b310b920a247198eaf071a0a849908f6b06260d045b993231c2d3dae0258f6b04ad3dee1958a5e9ed74c84786931e9d5f38cc03393f90b922cc414481e90dda1bbc025869b27de4c847578f0504ea0a947b5825706260d045b98e179f1a1f2c4ba8a49148a28f4511867f075635fc7b382091c2d3dae03380bb276e)) (q (ReplayFast.packedGroup 6 0x292c51e8a451482282420d8c230e2a2dc438b91c1194a148c3fa4e859d0a1f3c5584e858f9e298450c8e3383be31426f3c009163232bc0668d370182176c6ddcdbb256137865578c29150536ee3e78daf949229046148a3e9b571cbc3af81010022003c009914117be245269bc61120ed34ae0668e269907320c5ef4caf95b62f7630887fa96330334004882f1c4d267e291866c922311e493e4323836a198a126ce2d010d07be3a8899e83d307a46148ac083d3483461b941882bb12a47b140d3801220bc3d440cd80122cec3d440c1a0ee0022033d335151900b6a0b8a7a803b039c01d40098b2e07a403386ef0dda08ac22c93f90faa00244f2895f134a2b5455c8ad1005a200c92b90c1104a0574502801d06622a3c2b280c51896328c006840d080a034c56587170f1605640a98fc702162c5489c402d801207a4033802d22ad02c602583470b06058a016c009005a2ab40f48ab915aa15a40588a05018a0cc447940b183de00b40f4800915aa4fe403386ed0dde030412680b1019a1f92058c0c101624a0c8278df71a16456a058caad0d36294c55c80c1068e012c2b480bb15a21c7447980b701620c8c5c283dd27b61196240812486472a3c05b834700962b445618cd9209e1284191806f0362046c0b791c701d24c22191c0bf155a2ae483689e512be3af461f88e50ad21be44d2859705ba09d423283230a460764231c463162902c61a3804b2766160c0588125024206c41f080e7197a25042d68275223523ce17b866b0a5103065688ac30b9a2cc45c2828905ba09d41348a53155a1a6c2b485b11d9603f405d83c1157226944af89e508ca4a0c2928527080a02dc06380c1151e2dc43a38e53164230fc2f4848f162a2bcc40ac2050cfd1d1e4eb8534891f1cec3be8f6115e503069d980c11281119655685691d962ae44af89e51d7a1c7461f83230cd61492191c34700962ae44d2895f240e0bcc202835d162a071c0fa820704ae28ec4bf8b1312820394187426984ee09ec589894083df002401681e91572019c5688ad527f21bb4377885b1eae29a434d93510db207ba120c0bf0fd107be5568ab912be279422c822b03de28142bb8cf083df012c5688ac30df22ab455c89a512be27942cb856903de1f941b78cd9091e31e425090d314a60bd475e8c51017e41b43f481d90e3a30fc4728b1508c60fcc54784230b0612120f7c9a513ca16c49f78ecb14a63af462887e90a4900b60f480091572019c56893f90dda00b40698f56805b07a40048ab900ce2b447ab800903d2019c56a93f90dda29a49a881ef140a00b40628a5306e20bd20f7cad114d24d443148ab9134a257c4f287d50b2e03f40168a5306e2314475e906d05ea02fc3f4871d1642016c45288f30b8a4ae454790651476311c6f380c382ea068a004c06703d200240618ab3101a2ad2061c06703d21bbc37693f90012030c566881514ca204c55480d31e7d030e401880d218249640ae89ff0b921192004c1e9001248d40f4806727f2002437680c3154209040f7826913f216c474a424183d2019c37786ed27f200245598ab501862a840f7824103de09a63e58a47049b0e2c6d590a684830f0407e89470b6217345988b8505120b7413a8569017638cc54193b3121e09ec99341ef90b61f2c52393ef2855030e061923481a721242e480bb1bc2457a061c7cb148e00b62e480bb1bc24742004c06700122b340168f3e803b17242bd801c805b00b405d800900ce4fe412680c3265d03366d58b848187244425093f6805b00b4033800927f207a4376885b04d20902060c0f308f2167c05a402da7f21724004806703d21bb405d8de123a24cba00ec5fd03dd002600493f900ce1a6c00e80c1019a35c401683c10faa1c2c9708f8d16fa27f455283310e3a030c2e087cb21fe41b4856402d90b63b4401640cd819a0dbc016d0ff005903363f288491ae21c2c4fe911317b9030600e80090b620302061cca10e1627f2060cca1005b1f1c4fe401d817600249fc81e900ce1bb400e802d0182474498f402d9a5627ea00ec0bb03d2019c376824d01821a6c0f480670dda4fe400480bb049a033400e8b850fca4af44248b7d27ee4c8439b8d09178e3e347ee87cb13da290432d80c50bce262c016800d0fe6034c15889ca803b0074060c4a10e8e4f6a00ec01d10b603043f2401da57a0074060c36f163100769f38b7d276e413c9a590a701864c8439b8d09178e3e340fa8331003a0c8c3e58d37148100763e584d9147a290479488771946312c29780c5054e221425d80c100390336126800927f2019c0668caf1b57128466c4cafa7ee1f2c4f6865b17bb15c45d1c0c517a903360f480670dda4fe41268009019a216c3f2836f19b2128458cd0d30f9648b2066c0bb276637842fe857b269616a49e480cd0cbd25ce74a89ec92cf031c293465b866227b213dc27721e109369fc85c90b6200249f780c30f963a54522400980ce093456680091e7d093e15e81cd045100261268009049e07a403386ef0dda4fe40ae804b017609ec24087cb149e0e2c32d838b16620b749db942484f72a2c8f3827b15b614c4211848518f24cbc488d0d51a7a4edc4b2427b9516479c55485b115b614c4211848509ea210a127c06703d21bbc37693f9001205741268abf0176093c2c18daf1599093e9d985cd1662) (ReplayFast.packedGroup 6 0x29727b1caa714c631644ff4ebf94c20c845194c7b950a1cc4544426ba4ba494c3e78a6114660e7c13542a9811a005c25181470b5d0756066802d03aa0a3e3d386ee83ab03343d380cd005a002437681d5106207962e4937120f21d9c3b48ec50b510756066800919d600247b087690ece00b4376822b0df203343ea869b19ee16a457385a5024e128437f81d524ba31ec75f8adb051e07943ef87fa83cb04dc0a0806f03ca0212147c2a9051d3afe23c8f6318d531ee3f3859718f5075675f89e303a93afe0c490fa99ef033457c8008918313e426c8632917b28b474a89ea8553028c1cf900c851f2dcc1358a5d14be25e44dc8a2514b6295c05188bd20da0c0c5b882a71d460a3a135c371258209ac1548360917b297452f8979137233dc512426b96e609ac628428f81ba2bca135c28f03ba4b041b883cd05ea0d840a781c504d622fc45e88b9110222bc4608ebe99ef295c9b78b7119ed3dae1b88a6298f7291c49789b5148a28f43e985690656394c8368dd910d903360668e26964b298c44789fe8ce313bc27583fb01110bae046808b0ee5089e2bf80f6819b089c31480cd005a00247df90370ce23d84397876905d62b3c4ad89e114a2287c5e6817118f63f64197828914ce0b344d783711bb20f4425c90ff16490e5e45281a285d71da43978f6b18f63f641758397054a1bfc7bb85af03120c449b34fd9907e1fea7dfc0cd044e002434d86e3206e3d8439787691f7e2b0453d8bcd1fb24baa7dfcf610012033434d82270dc640dc3b48f6b1f7e3f665d48fd90cea16bc2d281890c9e2eea7ecc54f268e40027e8c0b720f931ee9548e5d0b49089e1138e26922313bc7e846d9816631ec2d784c50b51089e7b0872f019a1b6401680090ece1da448886e30ce232341138fd908ae3f6c8098ac1179a287c7f389cf1471404e3b487670e5e3dac9b38fe79bee44da7edc5912215089e9d9847918d6062407880f5007616bc11386ff039d3f665738fc7996e451a488cf6100121da43b3872f0d3624449768f6100121d9c3b489110d363efe397936a92233efc8208cb70b4a16a40c489109f7f0024820914708a64a349b64fb3a5ea4c940434f6b8f8a3ca268fc12915e5033600480cd0ff50e6e2198b28819b3dac5608009073600b406686ef0dda1a6c68f8a8d0ce62dc4560883f14ce29444f089a112b62004397867d0cfe10cc0fa8f091472389c3b48bcd22ee4a1c5014d1f95821a6c2bd8d1f25a10e6e01691d9005a217406686ed0dde002434d8f610e5e1da47b58acf12b626844f08ac1156e29445e6867f0e3a05c433e81f5182628e41cd8d7f04123d8c546843508662bcc59481298e3e04a21cdc1f508462aac2b48a510b623ecc546839b086a07d44f089a112b6304c67b8a389f6716c455585690a9e304c0758a3914060c9406290549ed700b46694f638b52062423c4cf7880a256418d82f306b633da7b0c8010011091e3b9880083cb07940e7824704e93d5e1bc8f4a9e3b0b741f14f05830a0c2a572c4a125f91ffe009800f2025033601680cd23b11e266518a8c819b129c00487670e0100b600480cd005a2b943d387891666496c3ff47898012033457287a7005a1e243ff87a70ea23c723c4c0cd005a00245728d4100121e9c3c48f050ffe3c7681c94110e063c6c13f81e89e0b1e9c84687fe95cb03343d38725005b0334004802d0f4e03042ed86150c2e184430087ff0db6496ca05801322823f6c0078101186e24520f4d3a9010900b606687a70012030406686db0c02184457285db005a07a40334ec58306056c9044eaf82fe23e26f3c4c50b5d1fd619a8c511d423b0c75e81d31d99033600480cd0fea34dc8734dab8b3e3fa23fac0cd00121fd40608b3324b648423fac0cd00121fd483b8d37a11e2cca695c7cf158d2c6641793328feb0334392ca4f01a71f1456940cd80120334069872515621fd43e08ab68feb20f43e78b19148d1c9600480d30e4a180439347258012034c41e87f50e4a2c661c593b90fc91c960698009107a32bc69b80cd0e4a1c9c30a86170e262f343af8f368e4f20f43fd47258d3620f43bd8abb13aa253c5438ac9154a248c85d87250a4e102c5b887270ff6176c31b90eb0c651fd600480d3107a32bc69b80cd1a561f546a087f520ee185c84787cf1e511fd63bd89d5129e2a946f38a4b0dd2394c50c81df1d424f42339c5571519106e4e894291379034e00480d31a6e106c066877b0d3603042ed86150c2e18046578fab1b5611643748b190ce62abc50a8a5d15422a0c8e0853516e21fd42d88c5325463a760088013121d1fd6611898d128e149431b863302ea12d499846738ef6180465785db1632393c30b86150ce616c462992a30022004c78e81df20ae441a339cfab0ce62ff43fa899114be2a8c08087170e2a0a9ca0385308feb2ff47d5871520fa2dc443286370c66053c28188ed0e2e2c82339ca85150224ec4c08a57141e1c5461191c10e2e19cc3fa4b199f562ac455d894f14c2286458c81df0faa4fc26d5c69b0012034c06086170c2a34dc6d587f89d0b499c3c54de795622aec5528a75150e4ac4216840b1a5e18ac9824de19bc229c258ccac9132a253c5308fc31247248c564441b801249ac0048b19019a32bc6f384590dd203042ed86110d361dec7428e4f1f56291c49789751492))) (q (q (ReplayFast.packedGroup 6 0x1f3c3e58ac716322b5257ac34715e94a3674a86330c7a17a40d05287987e3b3458a85e925dd49f625e840ea4931e1c31783ce9d830e8c760524598a20cac76186a506e20bd406380bf1302270449d926d1def49245e7c6a520da076438e8ecd187e1ce45e78b149b37031c2e0907c967b025c04c83d085533bdc6cd8bef15b62aa45329295240e280492282a9167a3b1606385c10a4d0aa61898f6f24ba287460e82a912cb039418542a992ca2b9c25485cf166216bc57c80cb05524c547628d8aa4f717a493bc1970c6d205639d8814967b1be42cb87a704832b341b88a8b157e27744ce8957156a2cf4120526d8e762d1433f424186e20bd417981e103b2090438e8c3f11ca2c542199264a4d71ce4579526587e614c42f28494a48b2fbc82dcac70f4e3aca6cdcbef0182416c5278a5126c2290451e92b907fa334c6cd8c2ea0b72fbc42e935d0f8a1fec56b4463817e394c83681d90482016c61f88e908c53bde5f78adb0ef6416c9228b1922da3bdc5278a45148228f452985e70656308c4da892f0df21f5491692648e930eb43a487f29def2fbc82d924516321dec56d929524da49ac77b526d8f9629a2935c6f90faa0cac5b98ebd0f4e1f2c4f2922d1571491682d924514961f1c8738a52a4cb1e9c52352598d3e394c8368b71187e221492ac74524a7082433f5245a0b64cf4922924f8f9e2982922cd2b17de2b6c1958dd9248949263d38a82a48b2dcc3ea877b0f9e275491ed22d0f4e2ac2695cbef1a55416e3bd8bef247a389c9ae905aa47b2b6c4da8a4f14a225d45229361147a149c919c729185d48c67ef8aaaa0b71f1482d8ad6a45b394c9f952258f8a299a5f7c7a317dd341e2a48d070a9d42e621190b8a3b703644c54e6ba3b62a244ff91f71cd533f667e8aa2a4331e846ee851497df1e945f75217a04e28e290ac9e304bd48462c59209869a1ef2903c3711f3d15d66ea85750e0d480e4f7839f13d5300e425851318061ef2734c5551cd147e6427858b06961ef2601cc030cca19740b38185037133be3af8f289807212c2898c030cba046467751f593f6018c50b465785c6097c13081c92092195c1f6510183a24402616c39f185947c618a831913dd2fbe5f780a125312fbe669929917de389a795c7bf242d32362c6804b18da32342464e6988161a845ef8e691e55479e9188a52a3ab328c4f6513396ba2ae2885ca4921871f145604cfd95422ab45098aa519fa28b284fd09f02da059c1f6509f8bb213243d0501583ee20241bd8ab919762882798ca49213e2b02641cd8f02351abe3578a1496bb322c53e4479950e262c5524395872a291a060c0c10f4603043d2847921860f5223cc0c10f4a11e23ddc317065a27aa3dccc6b001e058a23cd0c30182475423c87bb0f721bac3fd8839255a2d7488547bb88f2475486180c10f761bac6698a1f14720c5c10090151fad1eee8ea80c121861a6c3dd8ab714f62a34681883719051eee8618cd288f3475406090c3202a11e489988370ff511e606087b908f2160407980f50a8a110c21f87fb18d64b8c3dd8f30a26744cc37591e71843308452851e7a55e1bac5aec71b149a286c53181df064e2d72899c69b19a644ca8ead0c3261946e62d485a50cea4a828d9cacf0e6e2b5a8a5c84f07c9451e5678a7b15ae2a3489cc73717bd44ce6818ab6a2372a3c6518a04a2270b9c1f5510b931e291a3dcc7b901814416008926c8f730a3c3dc87faa1eb102c53e50eb8942171c2d24d0395562a342a98a7b0816340a74ec00f1d3943369128a48a13f2b0c84f8aa2a18703047138bef25f203047138bef24611e4e425834b036e162c3c98664a177072401e428f851e152284fc80903ed4006738900115722a0c8f28c28a00338643898a87154a179c4bd4a0d88164852147c5450cea2be20f2ca0d14ea329c51340cd9576452c56040c18012033440180c1051e2c6483b81e5200141de58c9077159a2aa44158ceb14c941de58c905319d6412a147c0cd051e4e3c004428f8182033440193330011030671380c1051e389c8738008a05b29144148a3c9e4f004400780131e521f3c48b40c19c4e033400480c10dd21b8c91c8f272027404c8165053904e20a4553504ba586296a816ca4d104a2912809c7cf158a209455240c19c4e0304800c7a70dd93f9e59b8f1a9fb749545554fa194a2206c5224f99949a20645284af98b4a3e642d741d583d60a92066c1d50f4e033439241d595f2002467581d495f303340168af924712d0e57393110b512be60668a65168600243b487671e3607547ed8abf005a2b343778a8b149e29941b887690ece3c6c0b8872f13ba255c34d8af915ce16a40a0818912ca070487d8a3724ba0e7c7d98fa1139619f27edc02d0dda0334527800908f203ac81f80f514022aa451b8f3f873e3b8a5a1c0cd156a00b45668b431e7d3efe06382409f67036c1814b43819a00245a18ae7161216a42d284a125fa3ecc78d4b4383aa2d0c00441d5819a2ad401691d4819b00240668f270f4e07527bbc7cf15893d866288a6099ef291451e8c5913d909ae5438b4713f90756066800919d600b40ea86ef04563d8467b85a9024e09aa7b0c02d03aa3d8417586ef0dda002467b85a90b4a13ac3b992790b4a16a423c80ed019e32f403584ad087e4b442a8925f1ec61c2c55089f918b2) (ReplayFast.packedGroup 6 0x13fc38e871f2649033607381450a962e6c22940438f56024c02180cd27021e8c546937f221d18861f583e502ca06ea066c043151e1e8c3df8a8c808739a4354884d0ef6010c1568d410ff64cc408085db26de190c4bd8983122a361499a40438f4a1e8c5ae80cd16ba39a435487a30f4a010c7ed8cd50f7e3862021c7ab012639a43548b5d0c421e8c3d28043155640045374621867e0c2c1848d85013a4e841b68fe90c42337a021ce69067e0c2c0678b5d0f4a010c4c58e18808739a419f830b019e1e8c0214b5d8f56024c4328e690d521e943d18f2b25e2154c66a85bf23f61efc5ae52f1a7da2b0a5aecb5d1d2a361450251fb8aa628bc55c85e7130627e46c28de099ab154c8fd8cd51b0a4bc2795ce690f56024c19f83090616249c035806d282a472c66b91b70dce36b484b4cd59472408450146a98f4a4b7c73487ab01261e8c35488390ff640dc126933126e2176c9cc80130c8631ac9b7800f12f6260c01c89151f220d2c2c681628d531e943d18f2b0f4a3d447348ac123f62b3c8d98c3714f64ee48cf902114061aa450f86eb19aa32329dcc33f0616033c02153b3894e16b290fd21f1555385670a87008d530804354867e9fb73f6c55053ada5c21fca9ccc24d03d20042965c4a919b24edc6ea92cb18d94e5e15e8258a71f4cdc5534941a1aa25029c0c2ad106a35049989140a6ff093481b937b83d24502204c6a708114dc6126903703d2040299bd33715554dbe0308c6b062240329b6c37d1e954dae1bf8b20a6cf3fa41415359859a28829a5c3a7058e0f3a99ec4330cf9076e4388c3f008e076c11e53378e1a2a94126903703d2190a99ac9ff055a20d46a08f912663185c3fd4e698f4a39a2997c5c1033618da992c787058e4c642f685eb15e64f5c31f5319a63218ea98fc1970c754c663f983c70f0d39a63d18e68849b09340a2900683d3050c9c2808b0c2e07a4988c4a91f3909363b4827d049a12a43844e699cd247743d59311151a2aac5608a6712b626844f080a1217e46cc5678ad723f63f04886c5530a6210d4777874910ee4432988ce691e5639a498890371c0d4c4673487ab01261f04988931915624c5474e5319a6221c6c56287ff262b1da483053118c2e4bf2985cdc71fd2315405a52f9911630fa900cfbf05e539a63d18e6925f24234900920aa5f339a43d187ab01264c2c31286211b8e062c0c68ded06da3fa42d6839d00d605a405a92f8a6171eac04987a325fa39a4985935b24b648a2985c7a31cd21eac049915b24b6482a97ec08b028616a42d784c51bda32dc1b593a925f34be4256801905054be6254827f010939a63d182ad106a350497b85db0c2e003c08080130022450401c8e691c4225ec48a86e50b1a2e0297bc8350ff54bd62c59098a5df20f43938c5316654bb6130825d057208a2721c59d1c862cc2975c0dd01b61c7c9495295909a1e5a7bec4d11ef909065948b1a8127024c5888a4f0482180494a52e985b64afe3aa879884832c44527809304824a5459980d310661f3c6208ac684832c4452787c5216e0902951cfc91e2a14c410389ca9a6f0d04833424196222aa45458a4f14ca024c2cb92950f8a2b4c69b8acd0bb620ac7e08b3315b61f3c1208313064e49746308a1c9acb0d246b24fef8b0e3fba948c9390dca161c289806523cf01348344939909e47e40db834b0b16361437380512132049409180e518d6032c16d89388caf0d2432b80649bbf29747cf89f89b5b21341a482e31bbe36b4312515f8f4e2a3283cca4b18823ca277ac7231e953ac6007801300221e944874e6981463e4443c8bcc9b0b0d2c2c68f0a99ab163402586eb1c7e18940c681871b092456007801300222452588c093162233543d18a5099ab024c5888cd50f463bd266ac09301422c4666a87d50f8a479c30a8617106a314c79442a98b624aa42938ecb05122c42049cbef01262ad43d392a283d70b740f58af481273ac41548bef149e2a2c55f80c101a621242e48e69012643ac8af4e698b9221247348a790a26198c3f283d90f413ac695187d5217e0aa495185c917de293c532837115162afc9488acd1d622b1c9978ad520f220c439787690ece4afc78d8a7925d23e7c50052e98b1206b433052e7882e01ba6ebc5890a26375a951cbef0e490aa65f78a4f05524a8c0694d2b9ca61c7c5908ea312cd0aa65f78a4f0f8a2fbc55f8a8b149e0aa453c842d15522b4c6958acd193a42fa695cbef149e4a5458c8d2a8feb20a43fa4f7d80423df24acc55712b14b8e3558bde9a5b15b469651cf98d6473a777c8131ddd4b0e3b08837906e1fe28e6c30301ba036c8e64cf1865233c23a3c5530e8d32067318c809efb398c7be52bf8d662f7a4acc02512b13b064148ec08caf214432b41fb85ae07ea8e7c061239d4ace3c991f88f2311343c85279811649e2931c0132565458e3b69162a31b022c8c64cf9909a33e23b8c6190ee13bbe2a98eee9043173c931438390420e0a62cc56b18b13f3e3088fcea1430e2c8504355908e0d52126c76904994ab63068fd8a37b04f49855051867646f22adc55b20a1339e2898ce69c2708847094e1d86b23872779c8471de541e63009078a097414c82545798f5615e28dfc607237d3a060478e80a06b060c81a495187ee2542951c7cb19d62b52949cb21187e2bcc40a8b14a523)) (q (ReplayFast.packedGroup 6 0x1efc65d46e790961b9c908431fa11a0dec18f40658f4a010c92d806518d6018459a830d068a3c2a3d7c7a50f46010c3d791d90f4a180c3d185ff24c609f41b6859f0b4643523d7c7a30f4a47643d287a3008644749d093a9027a429c3d78287276a49a288ec06d0b8e44728dbd1b70e0933f642785871aca47e48f3464b8a1a192c8708cfd0b2601ba605c97f00de4e5497292691816498a8dcd1732042202450142518dca09443d050d5a1aa05749bc50e3893a133284ec0130022003c84e4c0b8a0e10f469492dc941b180c1bd46af98161abc53841e583ca28348715147a41e1d048fa50e395062f7c55741e583ca29ca80ad2b30c062da232bc84b0dce195c908804e8d5f1abc5574f5190961e627a6c2b90f3132ee5348ab9147628841c0831519753cc62ed85ff0c06450448a897b02013c2e7c893f500c63a7270cc2e505320a841b24d73a3a601ba683c08b011e0afc4f1836d06ca096c09e828684df2d4413c826f2762021a18fc0a32282456c806831f1f2133f616a8c9a991b213c8fc834b036e162c84c86f18de2318612a83ea96d30d2c0db92f4966b0d0c18545638b8e4384954827b1aea158a490cb5115ce2da2404cf4d13fd1ebe2548ae725ae4aa22b1d26909522b9c2e384210e02265c338845489472b0455b8c99228e2b021bdc0e702864ea49c2808481cf022c046931080cb050c7f492a92779010e02180650c224bdc30885630f5e1fea040c24d23b10196021808109462fbc30786130f461e941bd85811ea2213437280e700ca24844048ad722b60b6c95f8e1890133cc459a880919fa4ba43214c4d85b61e62490cf3125924a2c0fb82db1412291c51186a3194e4afc525437b8f4a1e8c02184a317de184c30780811242039c6188f3118c20dec5298aad14422b5c51d831720290dee59a8809148a28b45098aa106f6313259aca39143e0c5c59a4c6183ee49849b08a3f184e291a618c84d0692019417186e70b0a1e64027921481cf213419f80e70c424552490c7a50f46128c986462185b61882489c94f132a2754591453f928e26344e68b228947128c94044f3807e00ec2a744a38f46128c040804309e6160429f8d851226183c30990e327f6502c6de4913a48e1522375c27d281a249a279c7a30dd6128c02187a50a7e13cc307861321c64feca05890da4de1614486890f12d62d6448944f3808646e465b93fb09e60064846845325424e1a279c04309e612849629411007d14fe3d187a5008631843d1853e89e7010c27991b88dd7010c04087a30692128c3d28c310c1e184c64691ff0b021bac785876f24c60b5c6838d7304f2083c4904d739ae605147f4836d03e24e5a683c04b15ea097c4bf81c91a0d47fe1a491d900ca0b8c3738585009e097c1308061057a083c683d04906c932360218c310c1e02041a48c8d0b023c2c49384a126ed32360218c310f4a02043d1834918c2019417186e721c61614027825f04c24fec85d4c618c26183c8ff8d0698631e9402180810f460d242518c8d237230c46304c8d8f4a010c04087a30692128c2c086eb1e16152464692478a824e82618c04301021e8c1a484a3237230c429fc7a501024fa429f509f9472280c820c3191981341e931827d27f62c4c9344c61a3b230c642682e30dce427a354c08d0116050c0428f9d05061314952453f808631b49db86a889e7176409e85af1a0e12a401d44a3894602043d1833f061248a449384a11a7a335a251c04301020cfc18580f51c020c2429f8c61183a01849aa84a3089216bc2d2813d0f46176426484cb09e6265c3b7884d05c61b9c3d0408181021e8c94c485985b2085412f40818f46020482080430b0248a492d88591861438e25492470eaa438a978c20120bd4b2e3d0879705760b928fecab714f6102c8fe52818f4648a2618d25b1862152497e8c6aa41703d46354d739b7a03dc6b9504181021e8c94087a52416010c820925b211a184c8ad52c5a54216ba940c0810f4648a43d180432082183c3099368a083496c820453f8686318429f8858a083423497e9040a43f23bc281453f8686318429f51fb891612242638518a367291452d920713ed400645581e29fb74c8c3e592ff0fe502060408f518f461e949864f2b80c20a7a706d21f154d33962d78ce50b5102060408def8f4635e63d291d897170d0c6bc453f8c1e184c29f8061171533c64a589d11546297c4fd8cdf8ad633c242cc60f0c264a02066ca25145a31644f54081819a1e9404087d519bd07ce15181f28f6f151433a85a4819b02043ea88590f4a010c06685811b2235e41a18e0d27f636f48ff854918624bf407b40cd81021e943ea8043019a013c70686a91bde1edc3d9827f002a4ed469e87032176129c3bb8e698576097a6f7cdef008538363ea92ca819b02043ea87a50086161496580cd1bdf34f433a91ff0a890336066926881031e9404087a319bf010c96586a904fe4ed469e870303e6129c23f87768d534fec93440e7868a39ea040c7a5258a010c3d586a90f463d4442c8ab714ce2b044ad8ad713c226845678a030d3a46cc194856b033e039c53d8d7906861c7470680810bda17ac1d5934b15e637bc445936a99ab1f8486984a121a92d7601d803d06191aa6962834d0f46216455b8a671582256c56b89e113422b3c6bc869d236629ec7a8856701cf) (ReplayFast.packedGroup 6 0x1b1c369840100a201846358f0b230e2da20dec5ff03ca158c2ff87090f6501963d18043037a010c13c87b72536192c5e887af03ca171c1a78019273a08741b683650f4a167c2d190e103e60d2412f847100ca10742fe851b09990d3e02182790f6e4a6c3258bd1109e0d9402185c723f20e1c3d281f1069e381c87b45c784f2010c2e386cd0f461edc4258019182a004430181431b8e4e146f686e718ed212e02182790b8e1b343db87a312721d3c7558da7239604f4588884b1a72162a59fca67075628e259ac53114512c46384904c9273010c13c85c712722bfe04581430f7524e636687b71272162c4d1c00f12c3192c5e849398d9a1edc00b8013109e1d6c3d78f508f6f13b4278868e8b8f1e8c2e346878a622a222e3c6870f4a171c0a1938523b1171e02185c70d0e1e9496980108d0f010c2e382790f6e1b1c49c840124c6050c425808509521c0405d8687132d24e63db81bd008524862d183fa8f6f1e943db484f8c4a45c40f247b78f6e171c13c804323b2213c31281e527f645c2427d1d90f6e010c13c81431096162c2548f3b1bda0d9a425c18d26152026312914503c91eee9b3836c8f6f010c2e382790c0607943d98d790e131d9413e870917a212a401f47b38c06477c007858a8f5f0aec15c86908c970af415f86908b8f1e8c021827909e213b473385c706d30da48ec45c7808609e427684f10d1e376c30785ff011e023405d86571be24eec65b8ded050643c213cc2790086192c2e386cd10961d6487e4793950628bc6e989f88b8f1e8c02185c70c97010c325827925021d3c981425180320054045877504a1192e6f780430c961e8c1bd85628c97010c32586c704f21e8c3c987af0802003a3d7c7af0eca498a3d7cd3913451e4e3d18a0c8c971e8c3258042850f05141438b508edf1a343cd46f1885e2c52373c06b1bd51aa65558553151919c665b85d9050605b48784369894e1d8c5a442879bce33a213cc04304f21b341b48bf9050d0da613c87a32752010c3668369011a023c3ac8091013e1a3c22584e10112084c94a86cd1c32355a1b4c0430d9a0a1e1438671109a1e8c9d480430d9a192c2c58369196e1aa400986af85b61d6c3cc428780861b341438671982a4e9400842878f464ea402186cd0c96162c1b4828707f23e742d7875b027a1a442ec82b909921e6a2c5c03d007e1a521b4c5a50b52050c0f283f9007d0a1e3d18cb700861b3434a868f0eb6278c14181431bda0da213cc04304f21e8c9d482870b16023422785450a9e161407b833f06121e943d9821f18da19c4347458b8f460a1c3d2858b23b1092e5528ac504962ac22c5c58b00850a1e02187a3050e171e3d285c68caf112c57f4287850e37ba1a7c349042e0b5c12c428780861e8c9d4837b050e192c20086d3069d0a1e3d186c70c9509e602187a504f20a1c3d193a918da1abc046844f1bb615142a786570b0a03dc3d98c7c8d5f010c13c87a327521e9463682870b16195c97e8ded192e4a6a32bccb7271645c41fd84c50bb23ebc4b0458ba7520dec200857d80260044279428796a216942d48287089e15f427592a118fe13ca143cb510b521e8c09e81430cae4a6c1378365050e4e748b885450f66162a32bc5a9027a050c2d28b5115ce128427990a7050e4e7213cc2790f4a010c3d185c79bb647622bec08f011a34a42d2427980861e8c9d492fd0b8e1b4c2be8ded0c960d9494d858b04f23f322e3c7a30f4a171a2bec7a30af9192e9d4837b0802004c008803f0945171e8ec93a90f4a010c1bd8401069f004c1a7458b8d2a1a3c16087748afb1e948ec93a90f4a010c1bd8ae7069e1b4c251803f0ac738b43b280108947459c8d1434f88a2468c3b2930e863f1a4410e81cd27564132128c699234607349d5424b993a29d20f2c69513c61a3a032c6d508a22cfc032411989d6139c34740918d2213bc34a406588a200f434a404380864dcc02187ab00ca2c442fe8bee80cb1e943d1804300ca17f42be8df50232213c04885fd0f6e19d42e392a921c2092c1b24119808601942fe857d0a921e9408c87af0dca300a08cc04300ca17f46fa86750b5e050c2be87b72552092c2a487a30f5e46dc91440658f4a1e8c0218065109e046412885db0bfe180c0f285872522467c931864b19fa1ed470d90e10b8e199c0db91b883cb1e943d1831f0cae24e48fe8f0b24b6079218fc4a3233e32348b99021101109460328043109e1e943d182510b0e024667c809121c24e849d4834f06ca050c09e876f1815094603281190f4a1e8c021825100a247f418f9015069e07963578c7103ca451c50c87bb24e50d3e88e8926863f1e9403287a3008647642b1892084a3010c03287a30f4a195c1a493a1027a0944870806f05ba452a128d11d23b10466021884f067e0c2c1848251023217fc301915482330cfc021884f063e04640db8589012243841f34251857a0ae41b683eb036e027208cc33f0086213c3d293a1063e363c8fc81b70b161e4c378812480cb010c3d7884b00ca17fc59a86e70b0e1b9428987bd20d209441a781191fde36ac9544b35808601942ff87af10961b9c2c386e50a261ef488c90688dcf010c03287af1e62496c94040658f460194914431fa742027418540658f5e1e943d18043211a019496d827725ae2c4c92d839908ae339c18f86e723fa)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xcac1b881d903c2394c61f8b211d860bd457980bf0de1076e15382530dae085c0ed42539c9e1c2c4a3898d1506291c52e8a151f823b0c73c87f51e961cd44d741478eda1fe442e87a7247203ec30b8615028e1a6c12a41478eda03ec22c861115b60a9c2ed8fab028e26644a98aa7158a298c55986871ca63b1419587170846501416983511435051e2ed861115b63eac3b687f910ba03ec12991e1028e2a1c5308ab10a62108c18f8a1906a31b5c34b431f86560b4e0ef899f1949051e2ed86110eda185c30a8147063e0d245e882bd03b71a4c21185311f35051e2ed86110b8216f43b684590dae051c7278f9b0e162ff429a8531131a285491f8529019e108c7fa81db016e02fc169814501690b4e71791070d320fbc0fa8b1503a608d20a3c76d0ff20ff43ef814723a611d46054255863e25841a442538eda1fe442e861115b614941fe85db23c218cc27a8147969a164a07dc61115b6176c23d80fb1b76024a07dc47b0c22176c07d85b1028e1e9c49c414795b6149496786331cea051c0b1ca7708ba1a1a0a3c70b0f6903ee23d8e27028e1e9c30889a300a2185c3b6847b0b1e2b6c2ed8691083a1a3c1108017084603ec1a881630b45051e3d386150c22185c210876d08f6163c7118adb0bb61bdc10b80bb0d32108c228814707f2438c169825304aa16b4037912d02b642642d147938e1642fa2d1c24b0f261c2c343447b8c22176c2d1872f0eda37d43d3923915c24a9c63e8cbb08f619f26facfa724821f0495845a38ff221745a685a31be92d36598859f169937d6308885d15b6176c3d392391f3637c69588de1254e1c2c4bd8a768b47168c3fc885d0c961f7c1b245a38b4621743fc45a38ff2388c05d85938b2613342d18def8fbe0d9a2c9d0d30b2537b63e28a229bd704244d44935926a0fa2152c2df0549355e6ab85ae9bd3012c12d4de7907a0b6c016879890b30d0402588589b5b3e244d64dab809641a26bcc6b9143535ce3258702999f333c5284d5f8cfa2b021a9c08d094e330a12cc35304b1355e27383f919c9353e1a38de884df09bc1b24d41926228e269fcf070e624cf269ccdf3147106560ca8f4a896b12ec25a86329a5311041fd4793945e11bc3c94d1b8dde0134243484d802221322c9c5931ae534563b487fc99fb07a478d4ae595ce2b920a0c1410b5d33e657385a908a606245bd4ce9950230ac5504ae58b4a2b942d44c31805a30c264bcac7192e2b4a673c6a50d5629da65dcaaf14e24b8c5414cb985d6200264bd2ef251d3236170921898fb2a1c53a8c2b156131de34f86ab14e131c66a7836498db065c31f4c4d96664cac3214c318ebe20f46264c0b8c2a185c9e08c03992e00425ffd04b25752f4e3b08bd3095211445f7cd5f11752f4e65c90b096d31af45384b118d662ad257ecacf0d622ada11fc2dd07c608fc15242c3907a403a142c803201d051e00b83f90d1616b4161814700d20a124d1c76d205d24e6392916f159e2aac6658a7a921b185430b8082909f0b7c3cd484da2d63a72425c1ab1a35202632587af06ca1b9c28a879a8f7b2b1c5528ccb14e91ed655a8a7119962a823d9caf9095a33940358cbc883b185430b841c8f5b1d5c8ec4709833e27e2357c75715f90a7e10c829e8d53027418846718c2a185c00946579e56278c73445c7906a47622b1c615178509e63668278893320e4998444b8eca40ba20ec45103c902061808a3480cb019404083698c2e4e92040c065008602043668835055a350413cc75720990206032804304f2184430a80810d8e1b4c210841d06d2003a210c019002211443b68e2e883b019413c804301021b1c30a844b06d30934807882d23b1020603282790c2a010c18f89a301010c7e008876d063d02063d2806504f218540218081105a403c1b4408180ca09e430a804301020da6009858a86931db404384410d1d09e613c8065008638ac20e83490d8e10841b480108843010c3638279083a010c0328e2b0842112e00980831d3a006c3b0938c88430194021876b0112195c69f8c6c883b010c0328e2b002a05145a8800f0b5e1dac25384991a7e19c21a4c7a506920044021806506d31dac69f8368869301941a48042869f1c2c74e43498b160d24715801286931dac225868e84f34dcc032421d8dce37b45ff406584f20874301804300ca1b342e386131b5a050c0458d1525021d3c9c28bd284a3022c3dd421d808609e403286cd0f6e087460a8010843b171c02180650d9a213413c87b703ca0874312853d0f7a0cfc3d28447186211344048961121908763db86af00221eca032c27900ca050c02185c7030e022c10e86d51fd21eb43da9112843b1e9413c80650f46180c128821d08460d3a10ec27900ca180c30982511ce2050c10e9385008606343478349010a2f4405a86ff016e420479d434989520fec1a48f3a84a309e403286130b8e050c10e93850f46180c0c68251010a02d449380b709423cec2d8841d0f7e47bc293441d8d52149a1a7d22b0f7e2b3c55b8a7b193a2aaa1a4c4cb0841094610e84a900ca010c2e38f3b08820fec2658926843b09e403281430c26022c02187bb011602343ba801904a2405c18f41bd85320a0a032c04304f2171c03287a3037a087436384011bb6498a10ec7b703ca1894226853d27f6158c6de41bd808617f42ff81bd0daa) (ReplayFast.packedGroup 6 0x324406d80dd086a10cc4e58b2915e628944998ae3239a366c1af89bf038e3cd46444b0b92c2165c3f385db0c220a9c07d86f9049a024c3ea8fab0e6a2c2c4a98a89157a28d4938843508660c848e64b0b8b2e1f9c2ed8611054e03ec37c824d01261f547d5873516162a149228a80961700dc2cb87e70bb6184415380fb0df2093404987d51f561cd45b089ab161610d42198f09192a2b8c1b890ff05ea3b0c78c885e9617176c6118c9516c20a9c5188321073e0c0406d80dd11fb00dc1b8888b1cda318c47e8ecc935700dc5518a2d086a10cc78449618b2e1f9c2ed8611054e03ec37c824d01261f547d587350d0e14c459a8a85127626045408a5706420e7c1808c23040e0e7c1908ec311163b3439c867c8e6b25d45248a41144614c429a843501ba058e4848af2809b16440268b808103184456d808101f6058c211908f049a18442ed87b482c71da430a86111d5638a45e9408181f6020442e90b0810302043088acd01f609345278a6515b61da430a873504421a647218163156a25847258a1c92c303ec11087690d32108c4b08aa88e6b18441268a4f0bb61cd24b0c44b042e466c36b8ab51273327453c4735951628dc298839f084622ec98381f51cde2872040c0fb0c222b6c3b4824d0bb61cd45318a4d0d0e108c45d8f3303ea49c451a832101011cd607d861115b61da412686151c8624e45408a571482258451482210e6a1a624b0c6110c2a0c841cf830103ea22ec39ac69102c6108c5418c9d14d61b5c39a493981f624863b485db0a62108c5f742419412336c81541639c1e057422840fb81f6058c0218839201d058e07d861102c6090404982c318623e9a120c16301f630c43088241150e2a248ba88d38f4e3e6a120c16301f630c4120488395822aac51c84350c6618ec64880dd0b8226fa120c61102c62b6c07d82a70bb609043de8861958a1fd63e08ace8f7b0f043de8995154a2aec4918527192a14c431b80ff086a05d48d047bd8d2e1a948c24697992a14c47d5839b819e2d843868ac116362efc560839b1471090607d82c304a603ec0b185db0c222b6c3d38ae1192a033c34b8fab0a623e0c5b08241154a2aec5588a3316e2394c37885c110c2149a120c0fb02c6033c34b82c30f4e2b843088adb04811a5e41986170c2a4062120c7cf149210cc12042c390660e2c1b282bf0ff1058e30880fb0586404489780fb20220b0c7d3861115b6058c07d82c30c2e18542ed853108460794808869682c703ec80882c30c220f042ed81628d2f1b248ec416395b6058c10ecac512461ef20b1c76d043a1a5c2df90ed0e1a058a34bc53108463e0c64a82a7159e29ec79e84ff085218ec0ba8f331a7226fa10ed389154d03ee07d82ad0fea087471343498f9e28f210ec0fb211e0874133cac70f822b4a10ec0fb211e184410e8a870f822a3210ec5db01f61dec3088adb0d2e11641538531192a3e0c7d58865043a16fc87686330c6e12d4268850302ea2c2a10ec3490c2203ec84785db0ef62b6c5b085311f063eac4328c95019e108c34b8459054e2b245338ac11f8210d42198883156e087451c80db01ba2ca4133421d8c2a4cb410e8311010e0af4209892106d9220e38a871700b62c844778af30a064c7a404cc7714e61adc55747f5a11e03ea34bc3490c22176c6fc80fb211e176c308834915b64ac430885db0f824bca1a4c61115b603ec30b86150bb61a5c3628c1503ca423c21187f5069208743da47f58c2a184430b80fb0d2e1b140f2875f211e108c56d85db10121ed629880668e6b2a2c7198a0e8def2b6c2988a40843b005c0a2908f043a0d9a34bc0fb211e1ea207dc0fb0f4a4b7c07d442b984613fc4d5840908561a5a1cdcb7107362c6a378c43325d509065248a2316e2090234bcc6d0c7510763e78a4481f703ec5638acd1d661c3485b4147886610d418a8fe5040e3f2446989cb24fa3b2207dc611028e03ec22c85db0b2e0c7c20e86971589099e2d189cb15e6099c2c946978f821e9c56745a3886a3f047e480db13962bcc0e381d70b273a8c590847ba0ea18ca23acabb08431f3c524441d8b2e176c30880fb08b2051c18f84210d4a099420e44218bb6184456d859701f611640a3831f054e10845528a8714c2366c3d38aa5132a253c4918ac90c6649ec77a4463911a220c03e927b02fa16f497c44218bb618442cb80fb08b2051c18f84210e1a457a210c611028e165c2ed80fb08b2108418f445d819e297c58d8435086607d45948311144910863088adb0bb63254067853116c23eac30b86150e1a108458d843508662ca43d3885d203228e2210c70d083b1e9c560431f95b62b840ed82531f560b4c4a78995154a2a1c5308ab11576292c7b08d9b06560dc423182f485a71c2c3e78a4683b73eac15381db1332254c5538a89158a298c5598abd0d0e366c729853516e20cac38b94051902033c61f82d313fe221450d8d371f9228d20edc3591f561f9c0ed894f154a2a1c558871b1b36095638f8e531721076e7d5870b128e2a0c5578531192a2c6c21a8433019e2ca40fa8311145d051e07d876d028e076c5638acd149e29943858ab51c1e07d41108a37073e3c520edc14701f618440ed900f0f4e21720edc1db04a72b143e78a4c83b7176c56d8fab0eda478415381db129e26545438a611562292c7b08d9b0a62)) (q (ReplayFast.packedGroup 6 0xf0457189d115462924518839f18de3f2475e8fb306e623f429841db83b6094c320852d03b6024c1e085972726220c5528ab118e614b456d8ae116e23e0c5b082a716160c7a441c52d0c82076c049859707824e4c593852d15b62b843988f8d127a2dc47c18b61054e0c7c2f48af30f9e34ac52341db849a076c82d46ef8bd221bc57988d924fa4ae431593391d45076e3d3824d078214b43208adb054e022c047859715c22d847c189210e5e278c15f8bd103b6220c5b8867d08462c2c4b0830906220db407c9309022a044437791fb23e61c2c65d4b0b93aa2a945628ab10bd234ac579496187822b8c5b08f83110619fc5ef867d16e225842f48b0b13b228d44868ab2961717a47c18b611f1a2bcc5858d2b145d2c2e7c6852f1f062d84385814692c32c9c553488393a22aec5578715110524860168800921b366c92c488395762a8c55785e90bca1c5c6cd8b2283b714b46f8845903b5217e99e8f088f6b31e48cb426f84de474c5984789886610d485a46f18ebe2caa320c02d1c551846839864086e717942f4832116c23e0c83981dd10fe2bcc44288a1025e1844180828b00b230fa145c37307960a2c1b0405980b216f477f81c318a119060ee863f16420dcc1e54611949a291c7298f5e81f70fe46614081859a4e42016c6170c2a02040088671001e00fc016804301f63a7403088bb122e09e480d40fb8d8e0792016c6170c2a02040088671001e190c30891410bb62ccc07d86f1179a504c9b781010022003c01f88f711a200bc01c8789096a006c016855312f6149448a83fd1ce6121a25ac5530d4a332c2928c33096a149c64a853119223c6431b80dd086a053c4df8641102a001a3c4c1010aa60044007803f11ee234401780390a4e43b464a897b0a623c64611863324f60ff461984b5122a10d427a84870d3600b400d8641000e103c40a8e828de3020430a861701f60404599864318d6018418886f08b27154c7e0832b06e23b0487f82f5192a14c405f843510be037c1d088931116164a378c7d50c2a185c30891410aa60044338800f11ee234401785db201a1bc418d8ec5192a03743d38e9d1ca649649f946f18c2a185c30891410aa60044338800f11ee234401785db192a14c43d38e9d1d8a190621a86a50aa6394c37840fb8102185430b80110ce2003c01f8061117603ec5e686410e6b003c00892b68c83006c3ab890c86bb006c1a7c75701050ab63d38e9c81f7185c30a8671001e004415680fb00350ab60308011001e00fc5ba87570f4e24548268e9d08161a6c368910681f7185c30a8671001e0044030803f1176245c3d3834e8103184407d87690102010c1568e710da635ca156c35d0bb6184407d824d0ed2020402182ad0f8a190237bc03310bd19065208b6f1cce33421aec0fb0102010c858882d0c22176c5468b6f008642c4416835b10721da41268e6718410d6e36a844a810303ec12686110102035c033808101f60d6c17e824d0c2219040498adb054e176c37b835d0b7e1f142938531192a3e0c7d5863714923c6421a817501fe217a1aec5db01f6184456d808101ae1904126809306b61bdc3b48f3707820a9c56789e11582256c4d08a510a62325421184350866033c99688691616287c762832f1d421cd42de8f13250e0d748eb473592b61e244eb46f781ae093493a435b81f60934308808101ae019c07d824d0c221904049808101ae2b6c3b485db0dee379c1e082a703ae16fc3e289751492288c2938531192a324431b843501ba46820ebcacf13c22b044ad89a114a228e43528531192a2dc42198b2901b6037444189cb110a13f451c895b13c20c6c7628301187e0d6c0eb8d408def03ec04080d72461190604080fb01ae1844126806701f6184456d892081af20cc62040818c22035c07d824d00ce176c30880fb049a2b6c040809301ae1bdc3208c95019e4cb48c18cd70621190603386870ef60a9c39a910b0f6a00dc21a843316c23eac3204735948a25d44da8a4914a24d843da8435085a43b493d863310de12d490f46f790ba3102343d2251479190678484638f8a28e206bd08f0102035c1afc7a715c1035e07d824d0c2202040498adb054e176c7d5835f05fa118c3208a5b14ae25e44998a5f0a62325421a8423019e4cb45a68b0b01ae2bcc42f89cb194233040eb8ea281af32540678d9b0a6210d44bd893312f20a9c0ba80d71e6a27bc69b8a0b1d422c84943887303a63baa320c0fb06be176c126861101263eac1538687006e1904542893b15021bdc5444641884600dc17e8fab049a0a9c5b08c95019e4cb439a8961086a2c2c5a686411ed63b0c87f885e969b0c4c8338e4e8c83308c17e82a7169a2bcc42f8641033e16f4751863f06e60f425a6c19707462e9a585c0a51e32021c29483fd132d258664a80cf006e0bf41538abd1ef60dc49038ec305ea27ec78c8d3710be285c27c84db135d1cd664a80cf006e0bf47d582a7154610d4195837123660bd487f8d371e324cec0ba885e8d0f3eac3438531150a24ec4c08a810def308c195837118a23b0c17a80bf1ded118e07d861115b602042ed824d01263eac3ea86f9054e1f9c2cb8a45125e25d451e8a4914821bdc29a8c23086a0cac231435f8bb603ec126861101263eac3ea86f9054e1f9c2cb873512c200dc5858a5b14ae24cc5128a5f192a) (ReplayFast.packedGroup 6 0x35c01680d5151220bc9988b372281035607b8adb01aa091c20e842115c62d8459381db0f9e26d43d383491bb2496452340d58006035c01680d5146a20bc9988b3720190356571802d01ae03dc001805915b6219459380d521ce0d7a06ac90303b62d8492a80d513721e9c57987bd14b9035648181db16c2035433f933d21ce0d642cb89d915e62ca457b889d0497366c09888ac81ab1cbc59589d91206076c5b08d9b11fa1bf406a820705fe222c76640d596c21a0429785a280b32af44179331166e0402001c0f715b603544a7899513aa2a945438a6114663afc55d86a503b6240c2158a4b073e217c1808f091b6641cc125800300b1240e21a890288570d6455d8a61154a1f543f3859708562dd610483a7060110ae0ed89d5132a058a06ac0f715b6035421589619502290452b9245150910ae21586a5084110ae4c7841d0842051c123c7cf1445051e3988f8d16e24cf458d8be116c208245948961192903563bd80f715b6035c016814714522a143528ccd163607d41048247099e295c3bd8c7b150a1a9454087111afe273c50783211302270449d80d7005a37643858ecd15060c844c089c1127605c40cb83a918b6450469982c501aa05fc4f9842b0c6e29ac2d886e31bd22d440f38e3a96d318fc1e549618e161bba0a3c7a715b61dec07b802d15c225845718b2717fa035c01686f1099e2da45ba8f8d0e162abc5178be1199a4cf458d83a71652051a5bac73127252da60ee870b155e34fc51746f18ef6091a07bc02d19d600b45c386f101ee094a5a7cac70f4e3de207bc0f7160729843d3939e8c23271c10c839522ee2d3a07bc7a701ed0e5610c919a81ef03dc37880d7160618441ca87cf1562392c9038a1913fa08648bb4b27806e00cc29b89809623037c0814b03805a3f4a308c00f002600449c68e9c85a7221458a80db020503de3d386f1005a2e1c12992370de200b45c380f684970e7c6d98b9d0c2103de0168fd301ae03dc1698a4b14c20dc49d386d7049609ae1a48a6084972b8c12582d3149628cc1358f6125820c0402581d1058a43e2125c24b0e16292c1cf8a32931f00dc019846fa18a2602125c46f145d03de9c18e0901ee05c4125839f0729092e56d8657259e4e0c5718e6503ba0b4c5438a4b04962ac453a92c10852394c163861081ef003c07b48d3909a2b346bc8ab2909b382c7d88a1c8f671c2c53a46f18f4e00b4400876b050e2e1c06b93a50ed603da36cc657159a2acc35b8a768caf234c5888a788c8329e42058ab487372c0c55040f78026213206bc02d01ae38ac02140d7805a03dc06b839b25de20043b48fa68737035c01687fb10021d7c42e40d781ee035c545864101ee00b4378905a84df005c1cd410f8ad2291207bc10f01ee09bc06b80670c831da46b6426f821e389c07bc02d0de240e407b4113873231e43da8d45090503de087808f005a09bc32087fb10661ecc07b81130f4e2af4400872f15c219f42118b7b019e03b47b14113811e00b4087826f01ee1ecc32087fb1066044c55d86a515762004397867d08462dec06780ed24bd044e047802d021e09bc07b88010e5e1ecc32087fb106603ec352867d08462dec06780ed0f9e33da07dc70b0f4e2aba07bc10f04a6043c137802d0c821fec419808b011e03dc5528a4b14c23afc519839f0606033c5bd854901f6114c2c18ee313f903de087826f0c820d7c3d380f681f7005c07d40f79ada00b43fd8833011e4dd4060808b226a33342118b7b0a8a1b6407b870b0226045432b898e93572914516839f14b51ece2a88c1125a2152421f87b292471ecc5bd8423088e1e9c12982d30495234e3588b6884df035c469410f805a440c137824d01ae022c047802d225e35b43fd89e3057e2174638824d04de2184593826f005a035c12689ab225e1fec42e8d6d0576023c04589e30e5e4ea471586a50ad23e340878a33043b1a94491802d06363b2c4a7867d0cfe108c5bd8ff1019e087453a830309b22d360c09344821f1a949d4870d199a48842118b7b0a8a03dc0898347021e095c1f181d106de3502593c26f049a38324d5c02d04de38ac12680d7150a35b43af93c284df00b43fd87df04dd0e6e21f8ff081af00b429680d70c820e6c049824d22063e9a49ec7c114c102ae055828a873700b481c839a91fb431433d83048737035c1cd8e268d2f2b2456789e112b626845558be10d4a1a5c2f2933d0ddd1fd63e28a3c873700b4881839a8f7b1c5438b8d9b16410ef65b083bc8737035c126864107364f0c352886088bb1f04562439b81ae190412691d90cd214b456d82a7278611749c7839b158a298412689d51f062d84334802d054e2dc4400872f267a2f7c37787bc87374f0c3fa8b710e622f84666933d0735117606b802d078244da1cdcf8316c23e34377839b0a69076e2f4909a81af1e9c22e802d0de2076c47e8a63149a035c7bb48fd805a1bc40ed903911f923662f4852f01b61a0446c8af691fb00b449e802d11f9117601686410de2076c2968adb054e09346758a5f14b626e44bc893314ca298c53089610d4a1cc45f0866916e2333499e845d0dde32524b0c8fd127b33ac53048fd8e1633ac52e41db8f4e00b481c81da86e717941cf8f0900060dca46cc40524c918465b0861115e5220e7c18b611546272452289ab0a6243145b88eae863f))) (q (q (ReplayFast.packedGroup 6 0x2adc6af8d030cfe108c0fa831f182637dc0264163805a000c09b8129900210ec3fd40ab81ce04dc0338163026e00b400185970fce039c05581cf0782334c56d80e7026e2b841ea9231256a240c5b0898f005a000c37c859713c22b3c51c8ab703b6394c1af81d710de2bcc47488d9218a10cc68e8d7f02510d7e39d9252839f20f499940ab95b6019c885835f0d0e073c055832108c502ae5b08463164e240c0ed839f18de077483983030412081c57980db113a02ac778435f945a2a8434f835e839f29144ba89b514a24d8452385270e3648ca0b1c003005a34820a0c1cd044504de0019037026e00b400180e715022c645448d21150a2904675924514ad04de3d38003005a2c6406b81411a422b84073892101821fec1de816308ae1a5c0e78a4706e6128437f8ceb14ba1fec58c87dd0fbe16a41b88c51031204dc6ef81d1061601bc1a0911e839f1cbc6758b1915b630ac33f81f522f60c4404280cf01d2164467b8af918f21bfc1cc81cf090607446288a548d2f035c84a43bd805a035c69081010ff633ac1de8a4914be433460e9207068227ea1dec7dd16850dce2d792fb0e0d058e3ee8ae682831e9c0168ceb000600b458c89210ec22b8406b8adb01ce263c060872f0df21f9c2cb8163144a28b45188a23201a28bc4818c2b0cfe289c33e842302820e8415592c0828300b456d8003063e28b45178e5302e228d44d88b61131e2bcc4448885116a0ef40a0833506e50506503820b022607040a0808486e70b341e8871f033a2c8218fcae71dce265a0b1cb610faa0d7c0ed8163063e26e45318a5f14ba240c6bf933d0cfe08245948e531a3d0c7e3ea8b6106be058c0ed8321073e07741b9831f1b3e4b0218fc31f1579058e0ed89b5149228f4481933d02c63c1a1afc35f1545168e100823a884318bc3c343738642240c5b081630602217c104867b06e614c20b1c39f074e058a1afca5b1356220c190842085170c0c06d886b05a62284097828a81cf000c06b802d01ce03ec088c35f19f903ee07d8f1b212e2002073c00301ae00b4073827b02224dec1afc767094e2c1c2d78cb7027a472a13dc2fd206e0dec9b7424ba3921762088c0e7005a4ea4001837b01ae348456d9371206e20043fd8bcd201a004c00886430e5e1d44468802f0036504c42e86a507824cf46bf92630cd21072073c00301ae00b408880e7049503ee3b380fa849740dc40090972281044617e9037222e47449b78b310942050c2d340e78f4e000c49087670e5e00b458c8d2115b62b844c7802d0faa035c69083590df21f9c2cb87fb0222039c321900d001e004c008890303b623dc33f820902c5044608080e781ce050c9c2808527be335413d40fb894e4f7c13b8704800703ec0888003192d03ee088800315b6035c016835f01f61fec400883d0e5e1dcc275912f0b464f0c125802d0ff620f48b78669005a1fec41e88010e5e2b2456784750d2e1a940fa91c11826287a125c24b03ea2be418845a3822203ec1af802d0ff620f440082eb00064ea482393c3005a20040fa872f08ea1f045cf8ac488eb2e7c567424b95c219fc9e140fb81f6092a22ecaf5039208a207dc111000600b407d8727225d03ee0168adb000604441af80fb08ea1c9c22e447595b6000c088835f01f60f0499b85bf0ef61f045cb907d27862c9c4818f2d1466031c05f86a5096a0c6c0ed8d530a5e19f4340873b040e1c8c77840fb805a26845558ac9158203ec3938ace81f71a9407d435f82220d7c23a802d229245ba2c9c31b145111d61af802d022220043b5802d2292035c3e08ac5274a10ae009873486bf000c1af42d390fa30fc43382d301b63f2a1afc35f1c4d10766cd8ecb0a4a2c54451928d20ea13fc003435f805a035c400876b06bd0446001811104cd092e0018e268223000c7138adb00060444125893d14cd092e4308b27049621942df8f2d16c23f0a125c02d04961072210c2090601107606b802d06bf4e945e6426b9206076c34f92550f7a2bca12acaff02860064672424b8eba20020a3cd9f022b0bc41e5411180061dec42e802d0ff503ee3868147147103de3e28a4a800700b4675800281ab0c6c8e640038006016601690e720b5000e01680d50006439c544400381aa000c01680f701f62cdc02c8adb10021cbc27784e506be2f7c33f8a7703ea0c2418880cf08423d8a07dc02d01ae2004873877280b3035c016805881ab03dc06a896101aa09ac07b800301aa11d417e802d01ae030437884cf267e03ec52589d515b62d84352898f1ec20cac1b885931b363b0c0e881110cee0ff498285bd0c5a3ada088c77b24da2c2a07dc7cf0f4e4dd206ac77b000603dc06b802d10021cbc3b984ef09ca03545408a57150a1a9433f81f506120c440678c5913e60d040888115141e10748c740d596062b6c07b802d100210ac07d872f0d4a3e341ac87d50fce165c06a87a71b36253c12a8ab081ab2b6c07b800301ae1dec0168801085603ec39786a50ee6133c27583590b2e2c6c0fa8311019e2ff406a86a527ce1c4499e8f8d1b361c3c9498c3f1136092a215c77b0f4e4b3a210c111022a107624580bb090903ee07d8aba86930a6c14140d5a4f616c4583400381ae00b400180d5159a091e41793311fcd03565a780038faa2b6c00180d5129e27545528a871d7e366c91e40d58006) (ReplayFast.packedGroup 6 0x22c01693a901a6108c38680d795922b0456786a51999034e001860116f6089c2a2402d800620c471380030c02034c40082c1057e1cbc0168831107e20ec401836506120c441b6836f0626033c09392791f4e035c88782a70aae14dc5fe82650a6a22b43e089d5158a266c50c86a502f23d944e540d793c22a344ad8ac114ce2b3c3398a1f0d4a19f44568435086611d429a89c31cfd034e001883110763e9c0018831107644bc00188311076485c001883b107e00b42ab80ab0e5e2b8c5938bfd01a609943e089d5158a29843528fc91bb24cf46bf87230e420b4a069c0031062165c314883b107e00b4055872f0aae0a9c3f389e112b626845608a67159e1a9433e843508ea3f2447c87888157000c3008800805b000c3008e2a8007000c401802d015642c402140ab815600b4001880301a63e2c06b933281a700b400190770c2a185c599805901a607bc1aa40ab8006200c620802c809b0c6c8368d9b1ca6240c0ed8b22805b000c4018bdd0006200c016804d0086158c14280ab0c2e126435791dc8157003c00980110c8609e440f8bcc809b00b4055804c81f706ac6a5404d809a035e00186150c2e3132055c003005a200c6298f8a805b1e8c016804da316000a016c04d0c2a185c016908f1e4d00b6026802d0156024c809800281a7185c30a80030ce244f2055c6170c2a000c80886711e36003c0088643104a0d72016c003009a2ffc0168b87015500b6001804d005a02ae049902d267e20a4927402d8006185430b802c809b000c40180650f4e32bc02680ab19d60e2c30a86170586300c3388e9d1e364dbc00786432282040447b88d1005e09ac48b40ab8006200c3fd800300ca2ffc30a8617211e016678d913f0c85013603280031006158c998802d202233ac3388f1b001e00443218b95227500b640187f90eda1d5c8258f1a8007000c01680431a42000c3d28003009a010c01680590f5a1fda02cc04d0b8e000a026c7a3000701340558a4f01a601340558aa9000600b43ea805916322b3406b84a71f9e108c2218939217d035e02c80ab009a2aa400180d7005a3c6c07d8d210f4e35b439780f516f6108c55f8b1915c22f8c80e40fb9e36293c51b80fb16f603ac5008ceb1e7e299207dc7a70846348455f8b1915c2321c6b64059809a0162055c04d01ae00b40558111009a099c055c04d01ae00b412387a701f648e2026c02d009a000c09b89110156073c5cd8b0906a604ec12541cf826e02ac713413781560134001802d026e20043ae84eb09de16945bd85450b6203b42a881cf184a27fa0e7c02d01ae09ec0e7870d194227f20e7cca1140504de026802d226202ac02680031ada1d74430813700060134046802d01564ea47f88d6d0eba3f5427585a50b6215142a893c319ce2dec06785af024e22b439784cf1f1a4cdc0e790270e1a08720e7cce712b628e453d93af08ea34cc5a68cca82c71b143474137809a000c2778d6c819b3d8452540ab805a2bec026c00301ae00b4073804d015607a409b80c1019a03d40948b7b0a921ea40b181d708da0c2c188833b044a072433b40cd826e02ac026802d01ae000c0738163051e00b4001804d01ae039c05581e9026e09540b180c1019a2e340c485a90b6249d44b987c51406427c0e880c50cee0ff429540cd800600b406b80e7009a02ac0f48137019a073c6b6872f02c6108c18f827521860dce352867c863f29149b0897284ab04dc055804d005a035c00180e702c60954147c5710ad227da12ac003009a02ac01680d701ce07a409b80cd039e058c6b6872f15c205c41ea8255006e108c7e78b8d0942033c0c485a90b6217640a592b504ea1f147c6895b155628e455b909f06363f2c7658bce84eb4c5c56742558cfa0f520ebc595051d058e0f480eb050e2dec67c8fc708a50336026802d025202ae3d380031ada1cbc016804d19d604dc58c80d701ce2b8405580f516f6108c0b18459050e0c2c188835703ea08ac3418cf1155d02ae09b804d005a2c6457080031ada1fec3978ceb01ae02ac0738171063e46b47e78b8d0a8a12a463c8399019e03ac0c4803b0aa2165488a85a91a362cc43f0828904ea2dcc8d98f6319ee0b143c3825503ae033401b8303060a08247ab9202863f04dc026802d16322b840018d6d0e5e33ac06b80ab01ce108c0b181d7050f03ac83741d783ae19f412ad0852445075e33e8a4882c704dc0268003005a1fec06b80e70fba33e209bc02d1a4201360268e2701ae000c6b6802d21ce1dcc026892301ae000c6b6802d21ce1dcc3fd80e7089a2e340c48f2e81cf003c2be40aba7be09dc1c690f1162635d4279404d8006035c016828704aa15f2001c00301ce00b40268d21012501fe3ea90be80cf4804292404d800640dc09b80e70006035c016804d015634840b1806715b6030403f920d0b7e1f147948df723a901fe5e68df714064c74198807f1981035605b8d8a815704dc073806715b6000c0738137009a058c055802d1a42442c7ef87c5039e0f045118a4d1a3a16fc3528975125e19a46bf933d083902ae0168d210782073c016910b15562b3c48186a51472256c4f0866910021cbc99e80d5159e1a9499e8aab120628e452889a112b627841d892e30dde075a026c13701ce000c06b802d015634840b181cf10021cbc1ea80c1256a1f1456d8ae1179a)) (q (ReplayFast.packedGroup 6 0x3c6c3f989250006456c2ed83210f8e15a472983ab18460044009800f11ee23444458e928dc3000c8ad80130022003c3df90868d5f0e2c1ef87e48d2f316c9a5936d07a11a1e1d583030fe6033c2ed8da30cf919ce2168d088ce315ec5d7464f92fe246c12b46258b7e2b5a30fc46d0a49185e2a1818d03c918562c084470da615143db81e5031a152a1cacbcb1e0203ac8a84091938e113410c86cb01220e5472b858b1ab638f490543f782da132c1fb86e100dd18060ae89408bf7000c52c8a9917e62a5a2e3c9c5000627922c8c5e70bba15f651d80031455158e3e48a3a8a573aac3a78e8f0e01139627482a8899f3b7c70e92fe893328f44058a5089072a4c54e8713152d11d67018a7e88db29ec2058ab688c71444965445d94560eac52c44539c3a0c0221dc7af181910764c58a4087ab3fa462a8366877b29a48648ad686e729345238d0914910da68018a63096e28d21aec7c70f922a5a1a9c0d90abe42ca18fc71d16a90bfe92b928a85db0fc421b42c3965a2a742d98aaa85530634135428b83d64b9a142c25f04ba0b740f8423f8882104c24340e380960d1c12a82e323762bd403081ab01c60a6c151823e81c7012c171834723762bd410982851832095403781f101c642ec2208413090e03ec3c691ae81c70d1c06480e2850b01b428781f1082e1dbc243427b868e012c22e825e84f32a7454982758e362a62135c61f00061892133c1b11b990996001800884ab085c16b825e849b16cc125c5dd0495038e07181ab1b1500ae198802a8497155c6a491b10c660ff485c42478a9203ac07342278fd214a210ec20d116622dc431807d0bca10bc29841efa18e38440018a4283d341c417a41d783b62a3a0e7c17702ea0c0a066cd7115a102ae2ab8a56805b43d455c400380064dcc0169037019a02ac00188310e4a02ac016824d19f904466fd8798815702ac06640f78a0e360a055c02d206e000c418883b005a02ac07b811104e9049e0099104822300b40558127000620c407b883f02221a1a093c0030c0240e4690812701ea039a088c0030c0200b4055883101ee200c08887c500061804401883101ee044481c8d2115822a343398bcd000620c435289a113c2200c0e783a1058e4b020e7c00323221cbc0b886290fce165c5b8867f11f207d481e8c94822340e469082fd14a22904524811106561a942ab8f2902e226d44ba892f20e62dc439087d916d104462ab86a5136a25d43f388010e5e1da4794817116e219fc1588be481ef000c300824d04f502ae0018831107e20ec401802d015603dc13a8803000620ec41f8831015604446f68a388223000c401883b107e20c405586870b2e000c401883b107e20c40558111024e033c1908c69000620ec401883f106202ac2cb8111024e292419080030c022be425480cf060a07d41008d6d14121da437f8f291cba03c498d84f2824f000c3008bbb16f615ec3278ae708a5044631487e7022237b43fa87c5064218a43f3892f12ea26d45208a490aae1a945b8812706020c0c8e6820901ba10cc47c8530824f292419086a51482155c4da897516e218a43f383a9074e221447c8871192a25ec2988daf05da324402382ff0846162438d92af193e28243a68fc4822328e45608a8d0ce6299c4f0895b13422944352839f064241cc7eb83030412081c06e80db139614c447c8b9d267a0a2c07cc4bd097e4ae207bc02d0006180469040ab800618041268d21273207a45e6801318d6003c08080a3201a23dc468802f003600fc352832116f645042ab8b710e361c8487987d924da03dc1d480ab15e61cbc46a8bdf03dd03de8e683cb0efe4cf2016c0cd005a2b1c001883b10624a7a069c36f0491030612489ec805b0334069802d01f2049c07b8003018218040a1811101cd03e606987d501f2389a09bc013001e004448b40f9800620fc06980f9026e049c55d8a6106562a1c2ab800310762b14352883f13aa253c26786010c521f9c2cb871b0e461c8487981d710fa30fc46b88f51002073c39781efa67a103a0ebcdd914c1073e4bd8cf502fe17ea09bc0f90ed602aa093c7c101a503e600180d3005a18049d2800310764272069c0cd005a000c300883b107e20c406980f919722f34088c0030c02200427584ef268e4d9207ccac9186a2b3c5648ac10e621a9433f81f514ce2a34339867d086649044d0895b13c2000c30086290b2e044451c880106124ea43b982eb0622139407c83410b12043450f865f1eca1c3c15441118cfe10cc21a92550f123c1c1d4884081a7000c4188e27000620c401680ab0ed60da45e6402d805a03366df8002805b000c41d8831005a3e9a060c0030c0216a46ab864f0a8900b60168003106220fc41d808b011e18040699065100238ac1608e57024e330c46f8111164a044400186010182476433b81d10e1a0332088ca5114ce0dc4088412781a600b4001860110020afc832883b06ca0dbc09390ff13fd049e0018831005a034c3008801057e0d941b7811120ca1c349d141118006419406bd0ff1405034e00188311c4e00b400188311076022c3008e2b275235b439780d30846035c56283731575035e001883b107e20c43008e2b011600b49d480d30846035c6b6872f02222af433e869b0d5a339c50d8a631ada0aec1c090ff13fe012c6834111800620ec41886011c56) (ReplayFast.packedGroup 6 0x1f3409b88bb02022cec00d87050ab220c4321826b236217743c48d1d0cfd1566004915b0022003c0098b3b00361c1405880a3067e3c6c195834b007e018445d810126de23dc468802f0f4e1fe4487872f1bb203e438f933d1afe0b4a279c00922b6020e0018d3a80134d6c9b784f30c860cfc78d80b1014620443f383210756020c08087c7026e1564093855b0e5e331442285c900121f943cc836f20b9156e0098011001e156a2acc0a307560cfc78d83210026004400788f7005e1cdc352819b06061f240bf867d0cfe136429782091f2d020e05884f30c8615642c380828b17004c008800f0f96066c48585db2605161e3f380130022003c39787750ab71f2c0cd890b0bb61f24483911725b515660088013001e00fc03085870a731f1c09b44f389e61fb405880a3067e3c6c29c832106020bf43e38137001e004400987c9120e039c9ad87d510220d2c01f8061124a049c2c381010dc219ec37785310de114e6007801100261f2448384f30fda0cfc78d87e70162028c40880e70e5e0d2c01f806112d61a6408080090e6e049c5ae831306823e440cf83cf203e18ea279c0b101ce066e19f8f1b0146204463580130022018400787f301a70eac96a40bb81060402058c33f1e36004c008800f01620c6c2ad896a8163156c80680bb01a6004c00780110a72190c058915b0ab20d2c2ad900d01761f2c4858907007e01843888725026e1ccc2c3819b228203646c0419b8022003c009801b0ab6403429c8643067e3c6c058915b101e0f04115834b11ee23440308b6b09e6162c48a85db0d361b2c25a84ff196a243c0cd93390f0e1c7458f47338162456c0098011001e1efc4ae90a70e6312842e6835519b11c9605887c722b5039e2ed85e701ce4502388c0b122b60044009800f007e01843978711026e1d043998101024e1b4434947118162456c009800f002215643e5890b120e1cbc0098011001e1efc4ae87251b520d5205dc00f0022004c01c8c6b00c23e4405d834706de0bcc17a81d1016e095c1ec811a8ab7004c008800f26a90a163e5890a81770044009800f0e2225747c883470ab2241c29c833f0162456c01c806115de1f2c485836506ce46f42ad8b31050601bc3d3828504ca1b5c05d851b27b51c96492801a8e2302c4387c7bf22b5156e16e829b04ad156605887c922b502c629c86430022004c007803900c2000c72f80b10d361c1409382e304be0d1c2ac40b180c2000c72f80110026003c01f80b1020222ec2a6c7cd026d12d64128bd6816314e43878f9100260044007854d122a31ac030800b201a14e4321833f1e360d2c47b88d1005e156c48784b501621ba48a0804d06be006a387c0031cbe3a64321455b8006397c29c86430dc612d42acce991f2112d633c8c6b00c2002c80680031cbe14e432183c1067e3c6c0098011001e23dc468802f04f602c41719141003616cc2ee8825096915360018e5f0a72190c19f8f1b0696156c8a085b30a4a102c74e80e70bb6332c09382e30dba156229cc5392282153488480e68a9b14e48a080130022003c8df84f28a8f0044009800f007e31ac2bd85470a9a397c3e491be8dbf144c374848a8a7314e436f915a8e0b0cfc78d80110026003c01f80610d361a9434a81008dbf000c72f883f0026004400787d10f861f34485895d026e0e2c88b85ab9aaa1f92215c061117610aa29cc33f1e360d2c0098011001e00e403086df122a1c1408085ab0d5610b4171870f04be0cec1a3900d1f220364699867d0fe214e2387c6df122a0cfc3828101069609946d88e5e8e0b1b7c48a834b0022004c007803f00c21a5436886cb121e1f2c48587ff12ba0e2c20585250b621b9642487e48dbf0044009800f007e01842c689550b571f9c0098011001e1ddc3e381370f7e1f243e5895d120e242c4248da927a5163617188511771161e36885aa8ab3004c008800f0072018412f825b06260d1c0e88cc11f210d4e03088bb0ab10cfe0088013001e0cfc00d87a3179a1c6c758433f8dbe0cfc80691410022004c007803f00721c1448a85870c861b942c683531f211b960088013001e00fc01c8705122a1b9439246df8e0a245437280110026003c01f80390dbd0d4e8ed915b00060d4c72f47058022004c00787050d9a010c72f87a5121e4294205834b20611c160088013001e1e94487840b06961c1472f87a320622f32382c0110026003c01f80610d2a010a36fc5810e490cfe0098011001e1b7c19f8b5c8dbf45541a186df1f220314051832927ea329475845878b0e1cc236fc0130022003c1a28b5c8ab31c2c09b434b8aa20044009800f00721c448a085591f221ee4008800f002600e401f85510e1e1c448a085530c86155448a8731003615647c8870506260d2c1a2834d014640349fa82cd0e6a1b7c369890f0202077c81447358e1e0044009800f0e22450401c803f0aa2155439289148e631b947f947118aa2004c008927e8e1f004400780130aa236f494e8f1a8e0b15440088013001e00fc01c869b0e1e04043888f1b0d561a9438247118e2224542a880110026003c01f80390d361c963d28b808e231c3c08086a11d611c3e00780610022004c01f8bfa8e0b049c48a848b0a2615a432146fd8926166a378c4f322811bbe0078011002625743d180130022003c487800322b6028c80683ab0bb6)))) (q (q (q (ReplayFast.packedGroup 6 0xf4326865901e201bc0d481b3001e28145fc8a8f0aca036485e853681e30b64368874f1f7a1a3c12287010986127c08c848d001e11440c28548807b0b6416f874f069e01bc01e8dc1001d00f63a786d10d22023416f874f069e472c54f806f05b20b1419f8a3b14d20c8456b86d1042609141ba870114a61314261849f007a04fc34780f10aa2197c2468e3708a103c601e808d094603c405a80b70459128e2118a8f08a212342c48fed0a6d0d3e16f86d10e9e01ac251834f0e01128e16c800f1bb601ac368852a888b1b443a7844505b2128c87e800e89bb14443cb44a3888a0b7c368874f0e021e5c260834f869e3aaa222c6d10e9e1e621a5c8030696201c772842b8e9e10963688d68869f3974747434b90062b541a5874f0da21c0c3808797022235a42608ffd1aaa1f9486988531f790d2e56a90c124ae1e9c0138a3b25060d2c0fa834f060a084c10b80cf06a6281406c8a8f1c6e19c21a9c1b706a50d3e0fa8ab9100629f4016856d088a0c1450280cf068e06dc1f58529048a34121a5cad52182200c92b802714762b443d38ab9250627944d2895f069e1d8c3b2800f02e206bc1a584230d2a1b5c53e802d0ada10ac067818d060a3fe42228a05068e15fc1f382ad151e14a41b784af084a031c1798c6303c20b4a222c56d174510ae21591bf0a9d10ae56a8a7d0ada06bc54785291fea02dc502834718c2046a1a5c34b16d62a3c2ab8537019e036450283538b12353a1a5cab90d620d2a1a7cab90d621a6434884230dae0d2e53e802d0ada1e0c230433f84321b447de42e78eb61d6400742ad90922e141f34297888a38a2142c5350a62037c03c843884b32b4c3df8ad4837f20fc807419b9bd209620ccc29905cd04de41d86070ff9049e2c4804b0dbd04063e587d101f329a40018a5881cf012c74480ed113e061c0df40d3806600d405dc30512e1028e1a38ba08107157431b405994b23db4508402f8fe61f2439b8a988037326433f401389fe3372008c7b314e1003e02c8e9d0022004c0079087005e0404009800922b6003c008803f007210ac00d40598012456c008800f002600e400d803f005e0d4c08040398012456c017834f02010026017810100124fd419f8f1b0022004c007803f00721f9c02c880d101e049c32180830146243c35c81df0cda0ff40cc8b531229020e19f8f1b00b22034041812680b301649ad40a3805e04040088013001e00fc25186c5253501660098011001e0a1400780130022016400493f50f4e243c0ef833f1e361ae419787d511ee23441ac82c8810700bc08080110026003c01f874f2345018617b82f302aa0a5c8564059855a14e400780610022004c635802f0202034c19f8f1b00124fd419a83c1069623dc4688059122a020c0cd87c90bb6039c48386430ce2450483985f501461d3c00d89af01f2222c7bf40a38336039c2c5864281070044009800f005e040401f872f2345016619f8f1b0a720f043ea802f02020d2c0098011001e23dc468840b00b21cbc3a7819b00361f2482180e70e3a1c7c7424059817600be0098011001e31ac03092d5067e3c6c00493f500b2028c19a802f25e2456a02cc00f0022004c017915b0f92241c09b805912ba020c48586790e62249a09bc013001e004419f8f1b00124fd4356802f22b631ac0308137194e4b52041c02f269d0166387802f802600440078059121e0cfc78d800927ea1ab447b88d1005e0cbc0ef8f1f16a61014633936e80b31e9c0418bcc801300248ad80031cbe004c008800f09ba16e44ae87a7121e00248ad80130022003c05880031cbe13742dc805901460cfc78d832b104e16ec2db88f711a241b43e68e9280b30cfc78d834b0162028c9b783210012456c0018e5f09ba16cc32185bb0b6e016411580130022003c47b88d1005e3c54699888b10fa22bc27982f70a52070c0f187e90816036c48a8547228113ce004915b0006397c26e85bb0026004400788d111ee16dc02c80b101460cfc78d936f0642222c59088a51a6616e44ae85b30c8620c42d880c501863b441e644dda6de02c4051833f1e361374004915b0006397c02c834b0022004c007803f11ee234403087c30f9a257409b88bb02023b2c2928ca11f223c5410492a32282004c008800f0f4e36f448785830816245226ec00922b6000c72f833f1e3602c405185db09ba200c41381270fee1d442a644dda6de13cc19f8f1b069602c4051832100b20f2c16283cd02f200248ad80031cbe149c0a780110026003c01f88f70072234401780610f9a0c041818d9f026e029c45d8101040e222c1798eff03a2136426e8d3504b513ce19f8f1b069602c405183210012456c0018e5f0a4e0044009800f00b200fc47b88d1005e01840aa84f30f9a0c04181813702fe029c45d81010412081c77f85ef09b213742ef91410cfa190c3558547122913ce058837d01450166004915b0006397c02c87c31799016605880a3067e3c6c004915b26de0c842799141207e01641a580030026004400786431cbe23440178dd90b6615641e283c30c6e18f42ed869721ce049a2acc00922b6000c72f80b101460cfc78d936f064213cc8a0903f0696190c2d985270026004400788f7005e019c15644f38012456c0088013001e13cc4ae80031cbe14b405880a3067e3c6c1a5803f11ee2344030936f0752) (ReplayFast.packedGroup 6 0xf0424c87a31dc1243e41f864288bf15ec1a54133807604cc05a445b88b6117c292490b905a1fe2483caab09fe2b3a481c977245923f640b932491f74f9c94948f7902e4432026c55700991a1e408868691d3205c98c42eb80060baa409c813197d1806001860084d3000c134445385fa114a415c2fd22b11a762b68f74896b15cc25a456b8aa6240a128c13f04a112ce2b5932e86bf20ac25941458d3a0d7a09cc003238500fe09c803e826704cc01f413f827e00fa079c0f3007d0326064803e8197051401f40a5814a00fa00bc0170195052600b8148802b00540a448df93ea1f0c50148d98f9a2b1246ac571189523462d992768b7320fc62085b89177012c57648a38be6227606e8c9491072a7455585dd151921ae59f8ad688af006422b4861816e033c09046258c4a2ab242fc44b0531156e954855a827704ec01f48578b5e05840a2806f092e00fa420c1b70b12197a14cc00f0ec6027a0ccc5690a4d02ce8458b990716386c1f283e703320a641858c1d016600fc141903527de057240fc52d0c52177440f91f6876f0edc6d987f29073236c21c4821959e1f0c7a9881f80062a62403c4e916ed150e3d18acf0a86000c658454395a21efc7c94345868a16147448aeb1c0245c42a18d5a85d3098412e891b05720ba403687071d1e1ed23ffc67900851fde5518ef915591fd60ce863a8fe30b9c34947e1a3e227ac1948a248b2328b42c88a288f7b113434747b78f6e000c94047b994c21f1c53447b78f461dce70f8c3915910bae3fd87f909e20bac3b99019057e0d941b6838f016605223d9c35d15961f3454f47af8e1a2a5a3cac73f26711e36170829d1d711e0e52d8e9513dd1dbe3b38769001d1d6e4fd8a951d322a8a3a9c21316d51d365218e9913d91cd62e88b848e670b6c67647319a86003a392c18d22411c4603680690baa3bca387ca690e0b392c51046f1811a022c3bc46ef94b20e9452140b5816a00fa077d08f0b16439a060c0c1144500ee077803a8dbf444452587d1152d1b061608f4c851f13c4147464990721fe21f6c1b710a20fb2310c08b0c4108b662985b881cb0c4c7268e4f066227a40728a13045a192440d880f104a03b450f8a2114360c3c675908f232908b60728a131c9a393c189833113d239ec507855d045a284489280cf216508b619889e91c9a0c4c4b280e5000607dc504822d0d821b7c37746c181ca000c5108e4f03ee28241c588fa8ca31e6c1ed8796845b393c072800303ee2824726822d0d82194450f46c1908e5022116c0e5066227a47278e4d062608b400181f714121b0450f838b17320514377911716621b7a377c00314421b863e38a188dbf35d40ae939a8d8303941898e4d1c9e0cc44f486c1045b39ec50887c3143e19ec0fb8a09071608b233dc83319d637dc305c5b70ff108b65cc867b12ca40d2072ce4f06263934198860b1092287c4288a1b107e28843e58a0913d206dc33d838721c20e246fb9125061203941168149229a4aa49a48309001e278c830422d86da073415e8225045a1eea33dc3e3240a19ea305c9e9036e182c1f583e7054219ee89383088c1727a40db860b0cb2287c33d806d00d2175c360c0030ca119ee32c8a1f25521f0c50846598cf63552328c7bf1441182e0db86510cb2182c34bcdf7001d182e0db850b0cc617fc3058f588cb306dc3288659001e142c33185ff0c1628443e48a208cf70e446934659836e0ab42e885111ffe198a328c2db07d516e63fd92ad0b710aee67592ad0ff2182c15d800e8c93284c40d880f104a287c5108a1b19d63cdc3ae82a90615190e0db86178b12199a0cac637032a18ca2dcc60b001d11ae6218c411766003a20cc46b0831162e305858a89671b0425945b789e209aa2c5c60d001d161e2768537831a003a1a1c6d1043235741a18341140a0c440678ad50d2a1a4421182e701ea2a3c2b285368adf1d4c3aa800e8ab7397479d45598d4621f4776900882b30c9c652402b8ae2031438f8529018a0cc4006866b00560bec0ac90088a9b061418845478dd2066a29cc7631bc514ae29885370bba380a279c2cd0d6a08d2270c5b3153d137e38d8a9289471c2c54944458c36003a1decae716a200fa1bac27f06d50c8e4288322869f11341a5c5450c0a0a3e2a586170a8909161479250845b454c38084010936003a0f2c7b703c906a68b48a010ade29e2042c085152504663b2800e811301bc2ea82dd2835021e2a78549088e1652042c6b1153100fe0428089010e003a01ec74f0da200fc08c8ad7067e28ec56a8d6914d20c843cb803d155a1dec4f289a50e0234647808f2324660ef208cc74f0da200fc3cc82d905be1e5c38187010982137c037800f1f7a1a3c4298e8f21a6371c410403f8da21d3c0d487030e0224a47de868f0232084c1fc803f001e08b40368853027e37ba116c6d103521d3c38187011f7a1a3c10989290232003c11681f5067e28ec56a884714d20c840378da718de294a116c3f9007e01ac03481331d1e214c66a8366835300f442b86d105c603c401e833f14761d3c3cd868f0846138428a80e31e0228146c68a8f01b214da078c74f0f361304380403d8da21d3c1a58ad5088a00f407885110f3503c656a834b088a00f436889290e9e1e6c32886490a16003c572852a807b0cfc51d8851108a1b443ca82df05b2)) (q (ReplayFast.packedGroup 6 0x12643d38285148e044c875413b9c9217243d18a4f083e28f424c87c90faa26d44ba87e50f4e0dbc523832b02760bd40ad8a410bfa0a74033441f9092107c5298e490b924d243f28b85072212842ad8dd51e51107e42486f9255a21320adc4bf083e10cc520851f02b639242cc415b800617f40ad8a5288671f5449789b50c52107c52084330ada437493382950f161f242ccd03f14a510ce20f8a410b6228fc46a89ed086621244188a3d14a6044c14e815a886715ec81f8a531c9217f47c08bbb0b5206cc65e441f883e1f5449789b512ea18a42ab865b24ce14a433682950f1630fc3e4859914a614c478c883103b22c5421990b11491196e2d8840b147e22ec197831b0656196c5048a23147a16240db884906a619843339051031a141c8e748bb8faa04ec3e4864d922a294a09dca510aae07a449789b50c52290c001924d0f4e291c20f864502761e2c0f090570cd904ee2ab8003249a17243d38a4714a626d44ba907d00ce0dbc3f2811321d604ea322c4bf1ca1107e34d86b10d3e1adc5268a49147e21145f641e9818e07a20adc7cb26ba1e9c523815b0af615fc51f89ed081623520adc7e7249a3924875935d0b9216a420f8cbd02b604ec330441f9776392214ec3c11c921f9c926935d0b922b9c3d587cb0aa215c49df855713da29047b4906521d629241328a23099e1e9c963841f1412012c24684890a26248a142c7cb1c924d743d18a4f1092211451e8a4d06561e9c52386b1022604ec2a88571277e155c4f68a411ed241945248a2302a71cdc343413ba6ba39242e487cb0f46293c3f3924d109228f419587a7148e044c2d48845149a376438f86b126920574314892f136a25d43e487bf0e3a23cc18f878b017e03148218525201227b451f81c10b1204ec5a193630a9201bc7948a4104e20a9c381872f0eca21dc52493e31109044e3e5935d109228f41958845149a376438f8629125e26d44ba87c91c921efc2ed864d0bfa19140898a411446155c64a80cf0e3a23cc3c58f19018a410c4f68285147e22ec5044113948a4d7472485c90fce49343d583c107561fcc3978113108a1f940ae836f1a9a1c0c917829d00de156c0af8169283e02d400e80cf192a2902089c3ab0fe61cbc1e0935d06361f243df82fd149a3f6c3d38a4720be07d4120869114121b5c51f86b3208503663348e49104a15740018a53148e076c358892f136a14c40898d5109a22e74319871d2672054c59088a501b1044e17e80030aba20945238a53196a076c66787d51206116429884230a6a036c92586b1125e26d44ba8af311122d9c49083f1086619b45248ddb02263ca466d876506a1248621c88630e6e35fa481c597147e1acc6654113904a288c2ae8cb5125e25d40b881130b622cc44218637051241f40a78f4a82273cec51187d50a5a18a43d5877b048228247d284230dae044a06cc5351ece03640d046b394a21acc3d18a4e8d6728fc2b68a470816499c523871d0e3e28fc4da892f0f16159c27f8b2110e6291c359840b08d22d4c0ef88d50089170e30480eb0ce115662e184bd257109b60018dfe83df184c79440b183de29145118a510f4e1e8c5238a4f0ad209b40588a0919b6394c762832f125e26d48358e930df24444125c003249902c65268a51148a1e8c52785690f4e291c4818a53000620bc52185b3016240b429380c513da309c51f85590dd2012c1258a408163314c79b833b0ff61d74185818d0161240e5288a450f46293c481865b065628f4490903b1481240e5288a45149a240c19d884705c62484520903b06160f941f580f5072606ea490c33b17e2262a481ca51148a08ac3d38a47125e26d451e89211482240c1a089ed2112337a481ca510f46293c2b4898b019e1e9c5238ec5136a2e4c52487c7120524863d18a4f0f4e291c2ac840b11aa40ec4f64559947a08ac522892f136a28fc66f89ed08970d0420ec58301cd09b65288a45144615641368a450ab228243d18a4f1446196c1958a3d083a294c68588330ff61dc433d441d8f46293c1958a3d0cb60c4c3d38a470896033c076841c889745841868f0d149109b652887a7148e1e8c5278569141209b405f88f284db26d452887a7148e1e8c52786b10ad23b144978e5304da078461f81d912ea2c5480485250e1623542d989ed111a0d042258d5d1491112e39b8bc7267a07d45868a4084db29443d38a470f46293c358892f136a25d4336831f080a22e414f8b15001a09b4647429f817e0bda136ca510f4e291c3d18a4f21ba28fc1a0871f0e16292c358877b125e26d416483c1053e292440a826d219e071a14fc04b06821b5c225829e8ab31e9c52387a3149e20942b48a23125e26d44ba81df065e24845298ec5127224945208ca50bce02fc142c71d065e077c35890dd0cda1c7c18f84050ab2224446d8284924b291c0ef86b10ef624bc4da8975127227b44928b53147d24e60158ca0924b03b42c18edd0a96248e211837292430cbc3858a4b0e3a288c49789b512ea000c5218915148a043c2d98ec51d32322c2928ecb122e29044158a490e3e156248bd0b30bba020c0ba80df11220c7a48ac831188224462c587fa909b41e43b391808483294411587a719b61e8c527832f05ee02fc426891102aa291c38e892f136a25d4030871f048207e4804866c92231e9c66d89308933) (ReplayFast.packedGroup 6 0x3d64375800f094e413c96b8d3d10ad2346250892689c3176c143837b1c8912662b48ec488a72b4417f925715ae1c8c3908625155a2b5453e84ff0ae6332c31e8179078227944af8527029e21b445480c503410ffe6e3818e85ff0ffc17f8ad115ae1c6c55c8a7d14d22b545568f5908a6126433b83fd00b9114e364826487ff0bfc56b8a6915a2114c55c872115aa2b5c1ff849983a230ba1ffcad5155a15cc56b8f59065627944af89a50c4a01746178dd91d960ff41ff86771e221264510445385fe489a20ec5e311a10bfe20e925715aa2ab417f935114a629a41b88ad521fe281417a80bf1d4e29a45298ad51d863af4628856904560dc456889e512be2694358871f03b21fa429285bd1d4630fc4598b15122e2b0c270834108a5245e93688370cfa10c476644e1845629a433c8d5d08a728ec2298b45041910763ea885b15aa2ab427089f30f4e15a42928aad15aa29a49a88dd9157215a476589e5134a1fa4179836f15aa4d445568ad115721c7c92b85691d960d644f2895f134a410c32285251942149c762806714fa3efc5028a09187e4024510888d0b2e291417e8341083a245a522ca3b06ca098c4bf891b038e07d41038de90dae2b0a4f9ce8b1d4d13862d887a709c21f9486989f322ad283e29182f49413077c35f832f0e3e0206440887d119221d40408384922f3b2c54f89e512be245c54749f38942173494249eb81da0c4411089e9001d1cc6896873093d315fc49049df8f96290a255c019095509c63aa870304e2472a4e3cf5900ca4a624e1c50d082e1232275c7d509d526ae3d18ad709d726ac70844ab8e061c1c27584aa8c4f023c0458626935701947ac47b18ff2340404f87b11ffe20024cdc7af153926560088a7684f31f543d2827892e71d3c381496b8cd21eac71a869f007a2b0a4b2c5dd0bce03e24b0c6d717891a9e3538bde92bb10b452a49558c9634443cd49418aee177485980ff010524f65e58583088e313c36480eb0a8a13c48b349259062249249cc71b14cd1eb63d287ac906f1cec93547ad8f4620dc49e87ad127224f641b893d25861d44050871b0a8524f649e87ab217d24f60018cb292731ff4050492d818a27d2492c7fb201e162a491c6d51789039e1a080e6924318244ef49038d020acc33e46198b06012c42c8cad03563a2471f800e888b186422248bb8d6e11a2426c60d22911ff68f587d500061dca3a6c6d104321a4a14bc759052d1c66309860f001d1b7e3cc8ddd0ef11ace27787968cb70d0432d41e58a96151407581e48d0f132428a465b81da2e4a32ac7190e2614fa326ce611bc116662c587fc8ab720f45ca41498292062400a4149a6c606240a4451f907e0faa1f6c2df176d03663198637097224b2058c285149e02c451f856d02761e9c523840b0a4a147c1f68a530006290c2d980d88a3f02c451f8285149e04ec3d38a4703c243721f6c9b5125e02c451f8285149e15b41f6813b0f4e291c2058525097e1f543e487c70d663a4a24cc6cb04c90fb63268285016228fc20580c7149e15b4294432592fe1c0a147c33d07d909063a78fbd0222214a0f7c6d105c635a43cd88511a3102c605881ef14921b3c52686d714121b2414287a90faa090424c41ef850a02c433c8265148604ec089828e81630a1452780b1064a294c0f78a511f423e6440e8a3d255a3cdc3ae8cee83df07bc520832514a6000c52180b1050a293c49789b50faa1e9c24c8a470a3e155c3e6906d022607a452288251ca63a4a192c0b1050a293c40780d982262912058c1ef148203645248285149e24bc4da89750276044c3d3828f148a02c45238a430a3e01340018a530bce0eda0f7c0d914920a14527892f136a25d40898a450162147c0f783c10b32291c34f813b0faa043c836864505923b1444081d119b623241c2922f05ea160c57a8347009602dc03381250b620f841ec87e483df166406c8a49064a044c05882fd099e28f45228459148e07bc2c189ed050a293c49789b5258e337a0f7c285149e0364524832514a6044c0588a3d148e1a7c3e38a4b0f92290c17e84cf0a3e1a1c3978737149a1c0c8468f151a664b1c4bf81f5019e28240cd8549056e07ba051c1b710a2028a22fce050f510c9619286070ff620c452880030f86290a192c00314860a3c3e18a50851f02c45228285149e24bc4da89750faa1e9c523810f06361a7c2d985250a4e3b2c3e6840d018e3efc836888120123a4c45f8207102a43ba06cc0d908be29141478583064a294c001874c851f2f04223828f16090c9606c845f01622f042238695058207d41428a4f0b0627b4192815b1c920c1414c80cf1719117e223845e81b3044c06c451f850a0c6c527424ba0fa1494765900a81b3092c529849914820a145278a450aba179c2cc8a4701b2293429884231d56056a06cca53148a0a145278a410bce0362125c4990ab629041258a450a3e056a125c83f037e092a326ca470b331e9c09d455b94820a14527855b022640b22adc2fd050a293c51e832102b6044c522851f14a6133c82f85e70caa1fca28fc285149e000c3b08a430d1e108c8d84499822602c2219c1f520bd107e2f6931e853b392452942858f4604ea136c1b7067a0faa125c58b17864ab479441138276044c0adc24b0dbd04ee528826d2531044e3268e490f46293c09d841f147a))) (q (q (ReplayFast.packedGroup 6 0x244211bc5690576025404b809b1176033c08489a901da270485982370b8d22ee11689ad06760c2a392c5dd0bce171a2d1c0950136102c45d451f8ae226a215dc5a3057625544f043278e4a166215dc51f13b20aec4e4831b13621c942b48825064e16642e349558576272428f89d9104a08b44d68331063626a44d8896b1cc6157481d89c08b3325547c6451f8576272411689ad05c60cc44d4851f13c2211c2cc880f13ca1fec84787f901f611142db45998576272419889a9063626c428f89e10b3225ae03a807300e2015c029809b00aa176c67589e50bce27040768e890f4e153c2c1853f084634bc4de451f8a3e18663df89e48b33398c11689ad0ae6166437489bc8b3308b44d6855d0ae6270430c89bc8a3f1f9c3e185c6864f206c2da8f2c85772b9415d833113510aee193822d135a0cac4dc81b70576147c4ec87251f1a1cbc4aa89e5107e41442cc49558e5e08b44d6809501361cdc4e882190d322f1421186d708ce26f2392c22d135a1a94571451f865626e411680a313590aee189832b137206dc11689ad0576028c4ec42bb9006203440c89e513c20aec28f4655845a26b434d86cb083519464f2891513a918d64de86b71f710c9e19385a3865626e2193c3270ada26f2193cae50aae270411689ad0ae226a40258f86846f203c2f3863a845b0c9c4ee832f045908ce3e289b4845b08b48c483270ca22772116c07100e6015403a805300ae08cc4dd832713ba1ab4115822d13c208dc4dc83350f4e36b211bc22d13c227942e38237139216cc19389dd0ad2025c04d86350477176c6754237845a278411b89d901de2792116c32713ba08ec40d89c9103a26e4401823713b208b44f2423b846e27644f2807100e6015403a805300ae08cc4dd832713ba1ab404c8095065e168c11d89b103ea0c4436689b9107a1c943fd423793ca01c4039805500ea014c02b823313760c9c4ee86ad0132026c32a89e1103208dc3e2870d03ea08044da89d513621e1c188872f0e061c04400827d09d214da32ac3270ca9225e2d9863c864f0c9c31248238e16244a405c7370f0d0c9e19386eb9f522762193c07100e6015403a805300ae08cc4dd822b064e26e43d2853f0d461bac4de8d8513520cb46d646eb80e201cc02a807500a6015c1198fbb1375168e038807300aa01d40298057046626ec04c8095062e168a270c9c10aaa50a2193c4e1064e1b361c08b3c8d8f206420cc7a713c108ce02a807500ae01cc02980710466244c20c87c113c1106620c865593ba0cbc328c05500ea015c039805300e21e9c29f81df0d723b5a20cc4190c4b1e8c4f0441980aa01d402b807300a601c4119841912251386411880b15d9106603a807300e2015c02987a50ca90ade2b485bf1e5908ce15b89e100ea01cc038805700a6015411989d908321c6c29f44198466276415b89e10c4a1e944ee86bf103208dc0fa86910e5e3e3211bc099012a0cbc7d142338d8e0adc312822b0e9e25cc11b8233139a19dc7128eab0c961c0457881cd09861064747879b12aa13841708280846f25cc3638625045601d4039807100ae014c02a8237046614fa11bc74f0cee3aac57884190ca22552119c6251f7a07d40ef8099012a08cc11b8327065e0cb435d89b913ba26a46c289bc8d8f08ac03a807300e2015c029805513261b3429f86eb056e1b1a366c22b13261b34375c97313b11b360e886cd0f4a2772366c32f0d7e3b5a15bcecf056e1ad63d189dc856f0adc4ec86b50cd24f9215bc62504561e8c4ee86b90222211c4dc83350c4a026404a823b03ea3ef2088c74f0e061c043cc879702220adc26082e5170a01bc3f2816106ce0902312c07500e601c402b805300aa1a6c312853f0d9a4f944ee46cd8d9a1e8c36389d88d9303d48a946c78e362782362c5571381189631286c513b21b1c4ee869b0132025419787a713c208ec40c81f5128a3e32312c6c9137a1b1c34d842313ba15b4300c0950136119a2ecc96b0d622b42229c8970c6d0dee2b48aac84d31f5470891eb1eb20dec22986eb1a7a180413492a888a73d6409e838906cd09a61c3826886f71f548f58e1113562b5455686250ad22c2c29283fd0a4e02dc4d5845315aa3d645228ab912d61bac69e8b6d0c022b0c2ec91c90e5e15bc33e814306f60634586c423132e02d2375c4a121c201bc3758dcb1bca09a2522ca4511a21802585d1eb0faa3d644d584531c220e242704b0985ba01ba300cd3d0c012c1e3d189c684db0b8c428826c960b181c41f8d15107e310c581d2ad001d2b9e41d8ae695ff1b746b44afb9536206c5484aed93ca1eb44e44ae7a55a15bc620859895cb0c6c4d84ae3804e2742564c00313092af62078e77087129462b48ecb0a4a3b148044a458f4a1e9c0018ad515ae16c452284531c2247ac92d908d22b6050c1bd93850bb6167438c813905522a3c8f485271f4a0ff405b842307f602d2522c0030f4e4a6400187a724524aa496b85a11fd127ce200800e922f000c9144857935628841978ad489c3423492d800f1b8e0dea24cc4f90bbe18ca229cad115ae1c6c2298ad725122b4417f9257155a2b543128ab910ae138456b87230e422ab456a862512be279442b8a05093215a41e08527016e1d1c31b89d7151e064472c85831d2e05dc6998a3a90af15a461244e18bb62b5c50291e309c2) (ReplayFast.packedGroup 6 0x3cdc4f240f180aa015c038807300ea014c04c853f03fa07d401f89bb238a1cbc0738e2d20c208a204dc2bb03fa07d401f80e7049e26c46378b3d1b3226d201fc23313b2025c04d874f007e26e40ee89e50b8e279c19385b5100100fe0fe81f501ce26c415d803f136a2f242ad89e4807f08b44d686d105c603c4755874f03fa084c10b8da721c201bc1a989c9053227043de9145007e069c69183fe86a721440da8c9a8467015402b807100e601d402980990a7e2bb4397870b0e3627544f0823313a20c9c4f287ed0576039c4d88be903f90c9e0fe822d135a085c0fe87f9100220c48ca8725139108ce02a805700e201cc03a8053013214fc576872f03fa039c33c8352813307f4073807500e601c402b805300aa02644ec86c7046626ec352832713aa3e343978353849e1c0a193c09913b201c4039805500ea014c02b823313761a940fe81f5163508ce0fe81f501ce26c415d822d135a085c1098233137a0c1406783270aa215cc2b089c9138238dc2a44327813227643638233137a1af411689ad1f1a1cbc3658d870c0108ce15d8095012e202c07389b1045a26b40fe809913b21b1c0fa82bb127a270414c89c9060a033c1a989b90d9a106204cc0990ca208b44d68099064e0b8c40182330dba07f44f284e113a2085c3ab884d0b7e1e7a270c22d135a0264193823313ca16344de87a713c201d4039807100ae014c02a86ab09c22c143e08912864f26e440e8418813308cc11689ad0dba07f40fa80e713620aec04a8097013226e4171885118360c9c5e489b521c2506c40543278b8e1e9c15bc7c313c108ce4e489550466225c4dc4233939225541198847056e2782119c9c9045a26b417187a713c20c9c4aa829913821b740fe8ddd1ad21b043d0921913c608cc8ca86188467302460390e104650c9e4aa8299138208b44d686dd03fa07d407389b105761e6436087a10a1e131c4de86770ae6079c73182290bb61a3467941fd83fa26f419385a3139a19544aa89c88cab19544f2832703fa26f42d189cd0d8e279c4ec4655864e07f44de85a3139a194640284188c6b14fc2d1c56d0b450c9e19381fd137a08b44d6809500ea01cc038805700a6026c02a856d0b46273436591650846119c35e88228b7f142c007432783fa26f42b6807100e6015403a805300ae26ec2df89c9064e27644f487bf0c6a3b3c4f0441b9b721fca193c1fd137a1aac20d89c10b7e27247c683270e5e27943038800883707f44de85610a5a08b44d6809500ea01cc038805700a6026c02a86510a7e1adc20d846708461a5436889d9128a2bb2328c1fd137a1584296822d135a025403a807300e2015c029809b00aa195432884670d561af44e8882393b23ef44708a451225194611689ad084610b48b289d08b7f07f44de85730c6a273404d80970c7a16fc20c46358c6a07f60fe89c9104619444e8822d135a2dac392c9c1053315743928e6283fb208c03a807300e2015c029805503fa2764571872f15da273414c8ae512250a6641181fd13b22b8c3978aed139a0a6411689ad0ca2274436b876113ca2dac34a89c108462832576c6b11f1928363d389e11f4a17c43e289c5141a26d214ccae3045a26b432889d10dae2bb44ea876505312bb60fe89d90e162734572c70d08312b8e11689ad0ca2274436b869083fb015403a805700e6014c038822d135a19444e886d71f7a244c0fe8a458f8e27924b9c1ad0ccd208e11689ad0ca227442cc897313ca272482c882303fa2762411c819104e27844dc90111605194603a807300e2015c02980550ca2200c2cc89e512e627244c989d9104e1b1c4dc853f148a31044114a4593ca1fe4956807500e601c402b805300aa003c3b38822932716644f449738b32171c11689ad105220944dc89d90a3e25ca328c993137219444e4889783ba171c04b809b0ad2225a0eec0e713620eac0ee46519372194404cc0e713620aec04c8097079e0eac4f4c9e513cf20ec62989108ca326e415d89d90ca2279c36689e093cf1a9407389b10132026c0ee83ab13ca20c465487868ca3276435289b901ce26c404c809b03ba0eac4f287870e5e194440049938132025c04d899313b21a943c3872f0e6e27942e387f9100220cc41f85b58bb627844e485b50c71264e15d822d135a025404b851f101726a4362c57121ad147e171851e8ca3176c7d54599845a26b44078811101a272436289b883bb0aec0ee451f868e279a193c09901361aac4054237807e01ba073c2bb064e039c11689ad012a025c18483110682147a073c0e70b322762073c07100e6015403a805300ae08b44d68219137607d411b89b90576264c19386cd13c2039c3d587a70a7e4714397863508bf1ba4289845e8b3301c4039805500ea014c02b822d135a08644dd81f5046e26e415d8993064e1b344f080e70d4a166458d86509327039c11b89b91022207441389e513c203bc4ec496b81da27a47b886051a6e003a073c237045a26b44e4896b0aa215dc2b9855d135226f407389c092d708dc4dc8829057608b44d68095012e398c39289c1207625aa4b9ce991351255640d84188d8b16344ec451f819e37aa11bc237064f1b1411689ad2076147a11bc95513ca08dc4e482bb12e62764406832692e708b44d68095012e09b44b5d0d71351255611b89c9045a26b445dc83f1a16)) (q (ReplayFast.packedGroup 6 0x2672078c035065e2672029c035133a0cbc02989a503ba08e2039c035133a00c401985711f59014e029896d00e6260401a899d01762644197882b01a5014e0298989000626142d98035133a01cc4c080bb132232844b4865b12e20c6c069405380e6260401a899d0176264401880370c0e3da44be856d00a61a6c3658f031319014e0398981017626443038f6912fa00d44ce805312d20cc407840538afe268c02940f1806a26742b6821681cf1b5c223858303c901ce01a80f080cb1adc7814035806600dc01a898100ca26242a9807280cb00d44c087ad134a00cc01b853b0be2261403287cb12e901ce299898b034e2b244d240358176264401a87a300e61ff44d0403592da02ec4c8861512fa1e944c686bb006a25a41968238806b02ec4c88111006a00cc1a2858512e2039c4b683170609039e36a9208817702ec0fe80e713024f9c084898d0d421a8c4be896d171636442c08d650fc2034a084c7a501772674073898103de269405d8969021204dc73e80d2826f04dc197896c826f039c4c081fd026e0c6c4b8413781da0a043fd4109933a25e419580bb12d22674084813712e209240738981089608ca09bc03504e102ee4ce8331017625e409b8109131104de01880330aee3a32084c0e7130226740f789a5204a0a6205dc1ef134a0a6405d80e7130200d401b82b7026d02ee1988035006608b44b6810901750ade3978684821326242bb81fd05320cc4018803306760b8c1f5819102110a664cc86a527cd0a06434844484e300cc1824249845a25b2119c97d0d564f9a116c6ad27cd088e4b485710662085e01880331f5907f60fe89a500062614088899d006a00dc6a3898d0f4e1f0c4d041fd822226740f7d3e70d3e26340eec7a703b9044608889a50f4607763df89a0822320d43d2898d133220b438d89a081cf04444c28033006e039c4ce853b034f17c42ee89ab0f5a2622088c7ff01e32674073c033006e431204dc557145102662d98a80812f37fc5ad40958aae15b453540938f8619f454a407f86ca09dc1b3813500de018c6e387fb00fe1f746ba813f0e021fec418882d0ea21cbc0c181891a42000c045808d0f4e2b7c6c78093099a0fec28d842308e211cc08e867d0eb5024e56f84af07de000c1fe83f5082239045a0864d0a521494933809322fa2a8a049c03f0042263c00d866d052a070c58b407f86ce0d940318d75027e04d43808dc70ff620c441688030ea209dc03781890006022c0468acd15362aa43ee807f07ea10447208a7900262a2a03fcaa9099a0fec28d8c0908462a2c56d887a80c709fc13b813f026a127c0374051908e014407380970fca018c38087070ade026c59880991b961e340498af91811018e3d18bf31e8e211c02880e7012e1f9459885cf211a09c404c859d05c2003c6038dcb1812024a028c847012a1d3c38080510fca13140318ddb1662172428a8fb480c71d3c380884700a21f9426287a3012a07bc50e870300fe3a3c34c8063039a0af450082231bee3c6c25293012249014604a874f0e0207bc02887a3143a1c0c03f884707162e141c8839310a6127c24d84c10f3a1a6416d83d307b2018c2288281001e28045d580eb0235039e3d18847012e1f9404d82650b9a2cc42e48c8c81371e8c5f98f468133211c3d182651e2e2cc204ac74f0129025e3d18b850716293c04b87d11d35025e2e68354812b211c3678d69022101d60d58d171a9d01ce0248b0680e3164459a4057910614c2024c07300e21b543b0834d00ea150c485835b0c92015c3d680030f4a012404a8a7b151a2aac54e890719b9025673890d100061d8434784230a621c6c7304049864a012203ac8350ff101ce3b088030ff101c63d686d50ec2248c347842306b6015c485800311be01c45468aab1106260c51c40718f863f7c53f89f50abe14aa02bc761088a2002029c4452351012602582e8803f00fc00f8e870091010e01f801f00622c8a01fc03f13ba014c02189c50f460ada02ac5b3184d014e0299189007e1ad2029c03f13ba18944f2803f13ba014c41a8b9480a700fc37589dc807f01d4039807100ae014c02a80990a7e025435b869f0d6226f44e889d9007e200c2cc8b9513c90256073803f0136276441289c9104e26e4401822d135a02544d483472151025615d8095012e1b12073c0f1137a00fc04d89d9104a272441389b91032278440689e501ce26c41b78b850a1a17444878249135103c602a805700e201cc03a8053013218d204dc03f00aa015c038807300ea014c04c853f01e226e441489c91326026a078c03f00aa015c038807300ea014c04c853f03fa08b44d682e301e227942e38003034e272440d89e10e22168c2d989bd19421ba44d48d9715e9069e11689ad007e200c07889e50b1a26f402a805700e201cc03a8053172a028c5d489bb0af250a2078c03f00aa015c038807300ea014c04c853f0b32026e2d189bc807f015402b807100e601d4029803f12261f1c02a805700e201cc03a8053013214fc11989d9007e056c48989e5013626e407887130eae0c9c4f040f183fa0aec59e836f01ce093c1b2409b93ca015402b807100e601d402980990a7e07f40fa883d0ab626ec65491c4807f08cc4ec82bb00aa015c038807300ea014c04c853f03fa07d407389b1007e26ec8e2872f013626e407889b51792) (ReplayFast.packedGroup 6 0x1d9429b8310815320c448a87f905d61fec3b6858a80b30d641e080a90dde2a7c1cf8a2b0f8a2a741d083a304f22a6c628832b06e20bd4308877b127e056c48a8a91025e01641e88c5d059a28443d38a9303b205cc2ed84b5051a071453641739a4205cc54a428d9eb61b4a0e2ca9104f22a6c56e8577089627d20b9ca11145609e454d893f100240e4898872f001e19fc0fa820b22ee22c41bc831e825f09e454d87a70109016605483c704f22a6c195837105ea053c3e28a9d06b20f043778a9f02b6245454887cf07420e8c6288611025e29b40b987a700b105ce3e28a9d06b20f0405486ef153e0e7c515815b122a2a440cf89f5032209e454d832b06e20bd405b83410c7e112c6c5855114fe033c0e28534825f09e454d893f09fe0a543c3872f1002176c66584bf021204dc0ee88ff09b634bc39640a984f22a6c62887c5153a0cac1b882f50c220f341e582c70f9e3a940a78371127e18bc146836102e602a4097889b063d18be49f88b9063d184654c83590eb508b63c38295097204420e2c52d0bb6290c1b8827915360cac5488add1c8a3b042f2875b153207141cf83a1145608b4400872f0eba0f440cf862d0c5e27d44e989af0d4a0214508861115291d7652183a104f22a6c195837115221d6c54c8ec10a5a2b7416583c71b362a6449f8233022212fc31e41c584f22a6c195837105ea3144118888b07960b1c03e88bf038a02a41b087cf051907160cc88a104f22a6c49f812f049207141b0475b94861f1454e87cb153e20bc3fc875102b51ca63ad86290e521b363ae85b70552062c366475b8ff220bc3b94729a1ce1dca392c27915361ae434f8a11067e2a52389cf6914d91bf67ae80031d3d1bde561800315291bae549800315711b7606e83030303060464a44eb8dfa1f4a024c4eb00911b5603e88ce8da708cc31d460b8c161fea365d16d17fe200c59c86ca8d9b463458783108d972b1c00187cd15351b1e508800314411b161d481cf079914ce3bf853302ef0f2c0bb83d08c331f547ac8e1f10761d4430c46c384f22a6c2b880c50a4e0cc43ed439782220e5a01ac57f036e00d2360c9fb089629ca35dc7690889020e2ee80828d6b3edc30244ab84fe35d437384aa8d5b03144fe40a7814e0c0a231c06d08c51a8e3818d110f39048e0d680e902451a8625e8524823f064408f469598a611143fd468da2c61112323c7fb1ffe182a275c4eb00061f0c13c414d81520534096461f9e3e14840ac42bd827e0d9a108c40d1ee505061088646809301244e340a18a02016c47740498142050402487b682831e9430f8695106a1a344ed87610f621d843488703057a050234ac7a50ff21d843ab89da8d1b187c36980a08c3f29ec3d68aab0ace000c16187a50c3d1a1631783d08b8f171c553466182be05222afc0bf018e157a32dc77d1a5d19565318321146919465378ce915450de64fa8a4306620de2295c2b102fa14aa14ece5b053919362248d6284cf0d1c13346498306062409141879c7e0aa41358187024518fe1a08dcc8c331fe47ac44838a6626ba13cce5504f21e943d184830c3220d459c46358e7a07ba312c1dd063d18664d586190f7e2a7230cc7ab1d3518563868a9c8c13023c045826a83cb079445a820a823b06b468b811c8c0b2e143724601826e3d022e3c81f15110c1e18380b482c729ec55585730b2e2a3444192f323621d5c21181628b7f0cec5ed45b5958e0c6c51945a38e2a01822cecad51572471456142a3819616b214dc29b05460d922cccaa915164d7c2ee800315350c5e7268a1d062e28da2c2cd7f050219f22c0c49f0e0115e654a8c2914d9157e0fe8108807f07740844031806200fc5284543807e396229dc03f1411020601f808081b300c401f80d8849700fc018824a8a6700c401f88368a5700c401f8be6805700c401f802a863f00fc18f41958062065228ac03f00623c42164c03f05910cce01f803106651386018803f20110876018803f0439089e01f8031044d018601f8060898300fc3c442d3806200fc16944a5806200fc47c4067807e00c4033404d806200fc026448f807e1bda239c03f1a5511c601f88fa800f00c4003446f807e2c7a228c03f006223f220cc03f1d250ffe018803f11ed0f4e018803f12190d6e018803f0c7d0d5601f80311f7d0d4e018803f091d0d3601f878a868b00fc66f432d807e4f42193c03f00623e5a192c03f20450ba6018803f0e510b6e018803f0fd10aee01f803112b10ade018891e853300fc48e4281807e272a138c03f1d450926018803f1d9908e601889be846700c47a5422d806200fc79042238062218a10bc03110cd07f60188b1483df00c401f8af283cb00c401f888883bb00fc0188884834f00c401f886e833300c401f887e80fb00c401f807c827700fc4364137807e220202dc03f00b5046601f887c822300fc5904109807e30fa078c031007e35f2069c03f15ed02ee2b78700812f296c4b28a5681231b5c42f40738a720462032c0970275014e8958698806f16cc0cc4035907e181c33040338c0a18240074031806a267411180bb132200cc4b6810901ce25f4018898d0122014a018c035133a15b4018803700c9014e4b880d3006a0c6c4ce4033806625a407880728067014c01a899d0d8625f435f8999017626440198037072a11ba084c035131e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x222c25b80db1ba63f242ab9073063a2a743bd80090c5224fc08888a503460f3c9a5835b20fe2e7454f88310f4e021474885851a4a2a5218ec62f063a03fc0e283a10112296413c8a9b14fe155c413838320e60024314893f10021dbc0b885590d860e5c5c7431d8f5e03fa0e2c0ff08362a7426f831d01fe1dec13c80890836215454e8a9b001207143528a951a421eba0e2c66904f22a6c53f808914b203fc413831d0ef6106c42a8a9d0aae002431481c500f60b1c15a82b10f0e1c344009075152e1f5c3b092b9152a4cf4341845b081e364c280418182fa06020e2c31d01fe1dec13c80890836215454e8a9b14b229fc2ab8009127e1174386907d152e34844008a950e5e15646178ecb018e4cf428a81c488bb106c3eb8a9c88371e9c0448a59063a20c454f83af075a0eac3ea8279153603fc53f84a30aae18a449f8a930e3e1c7423a8111069a224c0f78ca31d962c4218ec4a300120c743fd8a9e863b117c22e841b153a09e454d808914b203fc53f85570ef618a449f86ef0f4e434c5498085095e11d4136831d00ce41f223ad267018e19ac17b445f88362a743f2841b153a002422f445d88362a74004845d08bf35543fd80ff01122a7c3779117093511761b7841b0fca2a7220dc7d500121fec7ac40ff953218640448279153203fc515800914b218a454d893f153a03bc54f84a306ba1f1c3d38a931bb21c941f68a7f1ee227d44968571194242ac322834c87db37642ab864504da0c7483e806706fa106218ec52321560d32136c5250cda07841a6414f81ea153a097c7170e2a042207fc2791536022452c8a9901fe20444f38a9e81ff09e454d808914b20c8454c8629127e0164521812f153a21143d38a9313ce2a7c1d5814f14da15b4205888b01fe3bec292414f8112296402c8a4313ce2a7c1d587a71526211413c8a9b06420bf4004893f0a26053c25b888b019e2ef453f84750b1219742d88d5504960fb418e8a10829f144c422800904f22a6c2a885570ae233ec32e8a7f13ea06cc3f1854902920d9a097c619153103fe25b836f21a60f3417a86c5095e03fc0a78396801309b430c8611083628ac54e808914b209e454d84bb153e09b42e98a7f0012176c3d38a931f4a108c097845f14da15e4205845d198e284222fc26d04f2022425d8a9f0f4e21142e986270012144c3e38a9708be1a8a308c2791536174c2ab8a7e883709e454d85d314fe155c25d8a9f011229641d5827915360c8440885d314fe00242ed85310602108c20d81f50d322a5225dc4bb153a1864136c26d153e162c54c80090c2220c454e87c5148641844cd46118ff22a7a303c4231f4912ee0048ce284db2a642ed808914b209b454a87371ece28ac17e8279153609b454a85d314fe176c54c87370d4e1a940448a59104e18a42ab867d0a6a10d433f874910ee069c25188ef0c0e000478c81e50a4e14a44d784bb0a01181e21a82fd127e123c14081c31981117613c8a9b1f4a325421180cf0d1e1a6487d81f517ee28aa136c08914b209b43df8a9d153209e454d808914b2209c2e98a7f0012176c31485571f4a325421186071456117465a8f67168e037483f9073033222a40d18bac8c0f1a643d381f504322a4c50881df09e5174e0448a5904f22a6c3038a9f102200cc0048059148641840b9c7c7152d04be13c8a9b0d721a7c508874d152900260048a9f0b161d7c3b48a99152e1854040c72d15310026397800914223d540978a991d4a09e454d86bf0faa022452c83350fce24fc72d871f135e3c940ef84b9018a031c5a9808105e504be5088f550112296413c8a9b10221cbc2ed893f025e1e9c549835d0e9e1d542b787f3152a00cc0b88f25075a3d9433e8a7f017e0a02097ca1104f22a6c35c8ea4801339240448a5904f22a6c408872f0bb6002422e87f280133d5413c8a9b09e21cbc1ae87a702e604bc5498009152a47140c68bbe894702241c8ca5904db09e41958a9a811302241368a9e81130e440448a990dca1f9c2c58769152e1c3437e84a289371cb454b439184da3f6454f426d84da3d52147c33d0e6109b642480891532277c1c587a70fca2a4c6aa870b222e2a5a044c611011229b42c68a110a26214413687e50c860dbc7a789f484db0224536858d1422144c42885b11aaa0e4417087a10d361b3c54a827915361b943978ca1163a27d41478a2a811309e454d849b15261adc0448c3b1421022624d8619153a09b4549885101121f941b780a3125a0bd2044c279153616c404489f5081634b2136c27915360c6c19783311456284413689f48ba321446e286048937186474f42ad8e0208de13e827700c6003c24d8e81046d06d64248b85055a0f940da8b08811321242e98d550ba20e4404446e58da63d643698a9f0eb6396c089835d1b4e3554372475b87160a72396c70b1d491b4e41f87f88cc337f454e462f8faa3d62308c619153906fe41f81bf255a1fe43b5800e8a6f143432143a184f22a6c19889f5063628ac1898e7b07410f1e0198f7087431f543b98279153629fc19889f5063628ac1978a110656296418987d51eb2342c1858df7019e003c8229130873f036c1404379875207ba1b0c58b10b9054e3528152851b08b43c3867d09a207ba0e2d33d0cfe19f40e1828104463f2475d4173857e0b0480383650cc20c42097c4f10432) (ReplayFast.packedGroup 6 0x1f14521855b1532137c276805d153a002c54a91af01121eba02ec00b152a0024548827915360174401880f104a2a7c5ca8a9880bb002c54a805d010229fc07f8a9f0f8e2a5c0a4808114fe002c54a805d01fe0a741c58dc682e716c40184149801225bc31140ffa0221112040c00900162a5402e852d0102187202ec2791536052402e832f01fe284202ec2791536002c54a814919d62a7c3ea83c1127e017454c8e4906b2009c50886bf0f4e2a4c031c1df0591017613c8a9b00ba29fc67580631f4a108c3d9814900162a546758009067e1d3c38081f718fe1c0c52182371731052651581491532018c13c8a9b01e20c6c6758a9f076e017453f80091522076c3ea83c1127e3bbc8108d9b02c23a9418d87cb0d62078416441618466150c31d414980162a546758a9f0f96290c1c5908b06ce0d746ba823716d901766758a9f029228ac3e58a4300ba1eca0a4c00900162a5413c8ceb153e03fc0fb8a431cfa2e64845838b0f8e2a5c6ba8237010e1b2438040ff8016009c54a40638bb633ac3d985db00162a5407f8a9f00c6277a07fc8331a4903c60048a9104f215a454d406380162a540048a911c8e176c13c8a9b00ba28ac0138e7d14221e9c4968f25152501761c5800b152a09e454d8063089e113402e40638636153c067830503ea1a646b7807280bb35d41b38365027e09f472f402f97d214e2005c05d153a018c005802f0f6620cc3fc87fb088a0afc845402f80122a4413c8a9b01e22a64352805d153a018c147856900160d641e0893f01fe2a7c39b8149005e19fc76282b10f4e2a4c38f871d026e23241c290ff13ea39f451583b9163a24c4237828c82932a7c54c8ea50bb600245488279153615a449f826f1a1229b421185450a9e160c06789f5125a0cc4082862d20a903c6031805d153a002c1288a9f108e0e2c13c8a9b0f8e2a5c3d38d750fca2a4c1b3836502c21a7c11b81490e021cbc2b7867d1b8e2dfa031c00900ba2a7400580f105760e2c031836706ca05cc6ba856f055905ce0b98a9e80c7017454e800b07160d9c031800900ba2a7400580f105761c44423838b030604d41f483e700de1abc26287010f65018e13c8a9b00122a4402e8a9d001603c415d8e45108e29fc2b4838b0cf21bc46ba87e506ce0d942d88063027e4ae45a585308577211c1c582bb21cd03c60048a9104f22a6c54c88250016017454e80f1061e2a7c722802e861f0e2c41987fb05771fe46e385b681e309e454d8a7f00122a442b586a50ad2017454e800b06b20f0449f818101e21e9c549867f08e60ac40f7426f881615cc34f84ff21ba077c0f0852508d200ac13891a4801709bc549827915361a7c02e8a9d00122a4449f8569057629fc7248a9f10660c3c2398b71067228ac675860b0ff205c40c6872f03de19fc0ff81f50016284219cc14500990c3e7248a9f22220f042fd42bba2222a5c02e8a9d01fe0a72147c009152209e454d880f104a2a641288a9e84df3a7c02ec05d1bf9017e137801c80bb01743ea83c11eb21f042fd405d8e42002439187d50586017c50887d9127e09e454d800915221a94391856915f60e8476281111d9619e402e82f3051e14541f8809280bf09e454d83a100122bec548870d152e1c6c3ea82c30ad21494293805f04563b143528679078224fc08c8875115e011415d855f03c60fc4179809306de0d9c1b2872f1aea0ab215dc11911ae04440028815081e11bc27b835308110a3e39c835284a320f4393823f98a6111207fc83308d502266ba93850316057c00a40538012014c1618279153603fc2ad8a99001202243468053153a182453f85db15221c346658a9714da1d8411f8ca313e908fe6fb828f21be201a07fc2fd0112176c3468a7f04f22a6c0048add00a6296413c8009153a2bec54d8a91127e0b0c6cd88790ab232547658c2f24f6037c14a88910211014e0298a59010320cc8588b9501022a5a029c08900121a3430480ff062206342c3805281ff086450881f504f22a6c07f81c515321afc166823503be3a920e2c82f172903fe044868d00120c4c07f8a1104320e44419830f031a182a07fc00904f22a6c19a833914b219ec4fa40898112290c0048279153603fc6758b8714b2414c02c40ff8cc2022600482791c561fec400876b0eae003c0448309062206241b383d70fbe2172044c8010eae2a6410c8a111c561dac0078d21043e1eec0c4830b0626094434481f5152e1cbc3858a93011229646758614811309e454d86bf00122a444d78c9f06be13d4020823f14d9002607f82bb038a002404489f50afe40fc54e870d152e2004632876e811309e454d808914b20aec0e2888f207e2a7215dc38305762a521c1c383038a00247b442bb838a0e0c2bd8a9f057603fc00487371a190e0e54f87bf0112296413c8a9b07060e5e1958dd887072a7449f8279153618a407f8a6d1d4a0c7638f840b19fe12fc1a642bb838a03fc004827915361a9435e87131529071618e8a9d1d4a0e5c1c18a2b0112296413c8a9b0656071407f882714fe155c8398059063a18a449f871f02120d3495c907d19460aec20580b7125a0bcc3858a6d0a7622342c48a1120fe0d0431f804b0242064406783cf192a17dc1ad4397872e03fa1c1c0ff07060e5e18e8a9d0f4e1c74549438384f22a6c0448a5901fe209c53f832b038a)) (q (ReplayFast.packedGroup 6 0xdb41b3827d07ee04e438c83fb16de2a3a01dc00325320d9c001929904b238b4001929904b200ec3df82690dce05cc9d983bd1b4e01bc0b480b5031a401c0074173800600ec3df929904d23fa40b94269800609a201dc03b04b2000c94c838721c212845a482a306920a7201dc00325320d749c2803b07aa02d201dc04900064a6412c9385200e2b4c980803b01e6280c0078a8d27661594174435d94ce0964001929910d628e41ea8e2d016a033c25b425980064a64848825886a7365405a42598b5e0124001929925ae13c49c282a30b624aa41b6827d0e32096456e82a9195602d215fc003253212a42d682bf25ae0d260248ad3255215a455543078b421c0400192990692032c2d08143183e000c94c83490196168409e84ef060d0d262d080031a7a4a62174c2bf00064a6417480cb0b422d22174c003253238b415f85b10692129c5cd85af151a176c1748c9301690d260019299067f418400742bf80064a6425482bf028602ec024800325320afc19f84a90b622b4c57e852507fa11b46898d2915810afe15f8a8d0952000c94c8b890bb60d9c1fb8b6f07f50afe25482bf1712375438c42bf8952000c94c813d02860cfc05d82be867f050c09e84a925ae37540378497001d0afe567800309524a6456b8ab7057e0c1e4cb84cb25ae01ba15fc423089a3424560429d80064a6414e82bf11a216b215fc04900064a640678ad306da249c13e84c50b5e176c38c8c9515190a7615f829d016e420214ec0b500064a645c4829d06da09f438c429d857e2a340019299016a2e241b383f705390ba60248ad31fa22a3215fc04900064a6456985ad094212a405a8367016e0dbc8708a67054b0cac17a429d8bb62c34298416780961ba400185130b12162c332865d091a059c26585d685331784147c5b3102503fe07f8cea851b191c3fd87f906120b04222428591d608ca024c7a3009109e6001805284eb1c2452e41cb83960d22100c5b314b507165b2862482e705b41ce409995122a0404c8cbf14d505560cb83af0799024e1ad831507a24d2c1be803e810b0a14527405993562b52005c38d04ee0a92004c27915360024548856901262a7475280091522002c52c8279153620a41958093153a014c54f81990f6624fc334815503c6071454c885b010a080402c81d90656394c01885b10fca0dbc381872f08a218ac318865280b3076413c8a9b001629640f1817300a61ecc0058a5904f22a6c0048a9110520164521827f10b62a7c0498a9d065624fc3f2836f21a60d8c17a84af0abe02dc49683ef016a033c00e898b14fd05ce13c8a9b001629640f18009152224fc0b9420184f22a6c334800b00a6002442d8a9914b2024c54e81e314da2a44414805914860cac49f82f305ee0dbc38e87e50b6224b406280310a762844025836504c6246c4bf81c703ea193c12d83410dae28ac1038a94838b09e454d800b14b2078c0048a911ca607120f1c32b20c507163bd80091522002c52c8279153620a4195809300a62a7c0cc87c7127e10620ccc37f04620bd43f78f5a82ab014c54f87c7012609e454d8009152224fc094c6b71d8a394c20590dd20860a5446a81df04e2106443984ff2839014e0058a5904f22a6c0048a911052016452180531532024c54e882f0d2a29fc2b48b3b152e04a4549832b127e1ca45158fc907a6071454a405382522a4c3858129152609e454d86b10fce024c0058a5906560024548882900b224fc446890900a62a5418f837f0462067417a926d07a214cc0ab87850cfa0a6431c4053927e09e454d80091522002c52c88290656024c0948a930fce0164446808900a62842044c1df1e4a0bcc0aa831e80a7014c51587e70016296413c8a9b00122a444148059012624244468a9702522a4c38f893f0332078c536857317ea18cc3fa808883c71d8413c8a9b00121b5c8d5868f14fe2b742118ff71a41066613c8a9b001629641958009152220a449f84f909fe13f45368109012208c40b883a703dd060e16686a5105249b41e88177033a08cc241412981263a7a078c11121d1024e3eb87d51eb2024c84180f10126002c52c82791536002454883a1025229b41c082f305ea332c174414990023d62049c00b14b20e041d0827915360024548882901e20bcc14a87d51eb2387c3e287bf127e1cbc3b087510ede2a5454c81710e361a94390926d012619fc63188c103ba06644558109119a078c1188201077d04a60058279001205243ea8f591c3e060c53f84450251060e70f800b14b209e454d8009152220a41d080f108b20e04179829505ea1f540c18f5881b318cc29884d101b1060e09487f90bb6217431985310ef612e47be41499c3e41846ff411781da3a242a7844d1cf60c446ad8117060e04fc7094089897e0422040c443001d011e6458453008e0f2411e405d8ede1c02005c05d153a387c0058a950102348402e8f588103052454f800b152a017454e855b15321ebc0058a950112052402e8a9d04f22a6c0408a9f0c361f145218a7f00a6062c04585db270a1d8430391ae8113017454e8a9300162a540a48089153d052602e8f54810301747ac800b152a02042ed82790012017454e8a9b152211143b68149189e29b42ad8b5f15310526549800b152a017454e80898ab609d2040c00900ba2a740058a950c3a18242db826b00a6) (ReplayFast.packedGroup 6 0xc4c6ae40039c9e0d74189832b0006357452f40038656002c1af83610006014c06987cd14c1002e195800b017a295c195833113de061c72740bd831e0cac52d80bd186e2952005c32b017a19e419889ef1c9e0d7433a800b09da40ec22a400b82360cac72781a114ce439c9a8800b020228f2005c7c714c234f43e48009077a2cc414d800a83431f5400c418f803202f433c85db0656025c1ae833113de03b4727854f0cea046c52d90e726a2178400482650b4a2cc42e682df0fba486208dc32b14b602f452a85730d5619e419889ef1c9e08ac1ae8a6309fe063c076811b0bb6153c211867508ce011443a88a707ba18f40bc8ec503410f762d8820107ab1694004411b86ba0cac19889ef017a2954531818f01da296c27f85730d5619e47278313096a332c0c885b107aa108c33a84670082227c08d853d1b1e08041ebc5a700110f5619580bd14aa298c7278331031e27bc0c3c35d030e0c320c7ca5b0d56295c04b8d5917be3cf425a873b0e7205d411c40bd9c9e0d74195833113de112c0c780bd06b9063e56e80cf012e14d452b41879c9e0d7410a80ed0a9e465438c93510f920022077c5af001102f6189830a80731ba442c804b01de00e452d844b15ba0d7c52b8187012e02f427a85090c76003c0c880e90c92063a05ec04b0dd202f4245808d084633847a440398dd2216402581230a26375c42286b3007103be374804b01de112c0c390e682cf1ba442c883b02cd0c3607683410619012602486ca877f01242da431780920c5a1d0c04911a50e7e024859c873b01242cc42ff80920bfa043c049010d0e46024914e807b012401e438d80921b620d4c049035109160248244870701242a34381809219021b1c0490cad0d860248bfe84cb0124132435f809245b21aec04924b90d5e0248b0086a7012495e4349809248ba183c04923250ba60249296858701247b742bf8092163a156c04914390a8e0248aa8853b01244ab428180922992134c04910b509660248ac683a3012451b41a580922b320cdc04914f105ce0248a8a82cb01242ca41638092280209fc049157d04e602486ec826b012455a413380921bca095c04915c1035e024824508963042069cb3b003102f63748daa816b1e9c00c40a58dae192a032c04915b5015e0628036807701241ab40198032245c3b94019809200ec0048f590f862b4c09c872f0ec21d4456088210d4a02d46988049007600243e18f5900ca04e43b7876102c62adc05280b515a62b04067818901ea0d9c546801919ea104c53d4019809200ec00487c31eb2019409c876f0ec2058c55b80a5016a00645608751017a19dc0698cd70dea0c44184805701d243841ab40d380922b4c87d86e3019e03d49668a7a817b01241b7803b00121f0c7ac81390ec22b04569875110421a9439781d118ae02d4184831305e502d602480bd007600243e180a51eb204e4032876f02c62adc5698767016a0ff44a88413082a4b5c53d806f11aa15b409a8a03034a149429485b1016e05ba05ac049017a00ec00487c315a602947ac81390ec20194560875110421a9439783650dfe02d205ec0490076019400487c314720dbc7ac81390ed2029400c87610452058c55b8ac115a61d4439780d3017a015c870894d139e24c450f81d10dc6066a02bc049014a00ec09c8f590ede00243e18ad3093e1b9c1fd92ad084610fc54692ab00ad02f6024803b00121f0c0698065014a04e47ac876115822b4c3a888210d4a1cbc06b80bd21c1035e024803b00121f0c1b78f5902721da405280190ec208a451c8ac115a61d4441086a50ede1cbc4a689cf126219f450f81d10846432c9a180eb1c81034e02480a5007600243e18f5902721d84032876f02c62adc5608ad30ea2208435287670e5e0ff44a88413082a0fdc96b8a7b00de145c46a8165140633fc33e82c3219618342bf865e817b127c05acd610cf9029601d80090f863d6409c876100ca1dbc3b480bd270a0d9c06980d71472029435d87fb031e02d41ee83d481af3fa41b383110616089419d839d07aa04ca052c049007600243e18a8d00ca3d6409c876f017a4e14052876115822b4c3a888210d4a05c4397895b0cfe19f46bf82090501034e024803b00ca3d6409c876f017a0d9c1b7938500121f0c5698d1701ad02f601d80651eb204e43b7818b031204fc01d8f590ff60124401803b1eb2019409c876f1aea00243e1876115822b4c3a888210d4a05c4397895b09564ab41eb886505860c2c2b48525147219f41f88ecb0cfe126406940ad8412081c0b9839f086a077418f812b017a02b20b9c1450b09058e02486690f5104e609c80490f5105261568702827300ec7ac880100763d64032870304fa11142c5870109d225440a48139046e0d9c1b7804900121f0c5698a671eb20cac17981d10cee05cc36d8162829300ec032870304fa3d640a4844504b1052601d814884b3012401d80090f862b4c0328f590e0604e4380823704fa096451c831b0b1613a413582a91b8e0dbc870849f06a5096617e88010ff216e45d2877109c905ce02487f906c220020b4c1a7120905761908300827300ec71680648077000c94c803b0272032c13f87030076000c94c81390196050c09e8307282a413c037800f08fe38c209cc03b060e057201dc00300760afc3df8059095216b45c485db2532))) (q (q (ReplayFast.packedGroup 6 0x250c06784232189007618b835d0626074401c80170a1a06d4283804b0b12250c0db801d001e03ac045807508ae08a2045c31700960d742c4894303a2005c2838313036e00e428681b5003a003c0758125016e467c7e2809b1d510076025808b041e42648cf818d0039005e9948039062e012c1ae8589128606dc18983f5002e022c16b820f21320fac00e8849233e063621f811a802f012c2c48943036e005c0c680332131005e2c4804b036e049400b884102d6305c03ac589036e012c0738213088201d484c43f58b12012c0db812509020b7425a919f0dc6270c245825d091a01bc0f383f5019112d64248d550ccd120612f83eb0dc621248cf40178b12012c420848b090a05ac3718017181d00e601c835c87af024451842bf827a002208fceef0bce157435e84ff1e7a12d40c390db0a6a05d42a187950471023626f8317265218a427a8c79023e023428c851b0992012c15f818b09950afe994855d0a5a139c8e384e4823f18a463c84f51aee137c99483130a5a138424084e309d20afc16f851d0992337413c83d704ca363c2f3811f096913a624084e309ea18a463c84df09c20c5c994855d0096139e1898cdd04f209942f388430c7616c40c88c8307ad120627a862918f2137c27083172652000c189852d0a32146c007826b00da132402582d7016a3e1424081211b1e139666e83d689c315742968629019e0c6c2c8853489bf20946bb44cb99ba0022197c70b23c9039619780e4898b434c1b3430988be0f52117d12d045d0b963e580848573032c25342a18a261e743cb82a10dd20b92086c8450a260ae45dc879d0582043215cc2d905720436289884506220c2401d810d0c2d06260c483108977003c1738f32895b3e7c0b1408f811e142c3ac879d0f2e0a8436882e4845f08bc00743238a160c8a249c1430906129a227c493001d0c6618c816287f30fe47a2415f88de0f54253815f197a2ef42a783f90cea113c256449f8faa42da143c4a3093d017e7448549050e017a25cc4b91db512c641790e70d9a1fe2255c5030c6506f61b283091c360f946c481bc893f126c03741cb8116072c1b24449908e0e2c21e908b06ce128c24d897f0286127c03789a7272a0b8400780cb07ca0fa422481bb021a153a24bc84705c607ec36f449382860d9a236c0c506522f5221ec84727a508fe423838b047e448c3f287590d0d10b604380cf18b1105e24b8455001d0fee74c8162847f211c21241b384b206cc3e38058833b06740cb803e836709e40b3c7cd04b1050653088291549049e268843911ba238c473889901be3c3c2cd87cd0962124a07cc43711ba238c1118815034d02f6417823f21cd014e3a18b7880734ca40518316801712e43c3400180060d74727833113de03e4001835d1c9e002c52f833113de014c05e83130a5a000452a86e90096049c2c4851320d213bc21e8e210072213c0b38a69028214b40558530828327bc09384e709de144c2c4804b0dd212342f881b300de050420b869f14b906ce0d9846d0cbd05064f780bd18ea1c04530400180060d7418d82c30662002c52f80531c9e27bc05e89e714d215843558c2919ea436c0bf868112060794000848e817b108c849812712ba295a029c33113de002c52f835d000602f452a8053084610b48498a5680a70cc44f78e4f06ba000c02980f992d6295a029c00306ba0b0c198800b14be02f452a80f914c61a9402990d90bb640e489c8a6881f3298c35289ef078e295c2b090d919ea05042fa8b6501f105060bf814110e20114233877d17bd050648181dc817b0cc44f78e4f06ba002c0018313028202f41fd83c714ad0fee2c4804b0246003c29683fb07fa02ac86288610a510fee2838485091a13bc3718a5d14c60fec5348ce312710fee52f8a5d1a12298a0a0ca6306ba000c19889ef0b120c4c727804b0016297c3528423212602ac1fd8019020228f40548a690f723b1c33f81f509560ff429480b705de0484336930114ba079c0a044ab8b12012c2428fc50a1a193c1ffd0d306c90fee001835d1c9e002c52f833113de298c2c4842321261a9408d8a5d015618a44998019020219143ea8a3d015229a43dc87c908a20fec1fe926704d90aee2f383fe829338b40a4425184a20aea254c5970ba900562cb8014801316b400444a78b520022065c0cb0011128e2e7800889431684004449f8b3e002209ec13d0011050e0a18008893b1274004449b8b9a002224bc6130011120e301800888ff17fc004446f8bfa0022236c5cb0011117e2e4800888bb129c00444558c1e0022228c4a900111136250800887a72e6400c418f831e0f4a1ffc73707fd066640b819880cf019c17a422d804608b20b6c16d16ad107e65d813488374ac412c40d781ae01920aac81702a90086010855e882b205c20f441390921962145c6e30515038e36b80e2804b009427040f78b1203da003c025000d0aee4f382ba8153279c05441eb8dc607aa13fc57b1acd08de13f8236881f300414e43f78caa069204dc09b03a10fbe2ec8058807b034c01e43dd8b2605ca055c0ab0501043e0878084877b3dec09f42dfa252066a14dd2d9026909969418058842b4d4402c41a19c6a01620c7c9770539039607282ac830f2ff414e411b88263f1205ec35d1c9e0854189830880a7002c7bd86a5199a2982005c35d1c9e) (ReplayFast.packedGroup 6 0x694189811b0dc60a6c3e4823b00d61044261847d0e16049412c90991a9e0ba469e8d16847720cc3e38259089a2d8a092c35d1066005c18b831307c208ec84582e880d701ac025812507c208ec84582e48477093c33741258b06012c092411b802e1f5485b823b06ba083c4198265002e01b4035831701aa00d404d804b06263e141ed83e1023605cc03285310f8e0ba4211825906ce35d48da80ca84770d7410788330475091e3ee820f841e126c0358247002e095e3e88084848f0d74850823b8f920992107c35d0fca0e2c036806b062e035401a804b0626083c261823b03d615d43838f39049e2eac12e825708fa0f646e6423b802e0c5c06a804b06261b5c0ea81b2841f083c266801706ba1f941c5808503661f44226420f86ba0c5c06a8035013631e4282820f0356003c6ea81ea841f00d41ae831701aa026c63c801700da0c4c10781b30fca0e2c036806b009615d43838f39049e2eac232825c841f0d7418b80d5006a026c63c87e50716012c18986d703d607562ba870710a6097204dc84901361cd4321850d170900d600b8019006a07541518265002e0d7418b80d5041e026a0eac03504ca005c0d2819b05320752114c27725ae128495241d5802e075401a826500320d740f68019002e06943ea8793077d07b617281e78716079c2008763089d075601a826500321f5400b819b034a0d74189813f03da200c42482a30f9602141c581d5217e1c2c339825902e6367411485b3082e0f54253845d0eee0522114c56709fe1cdc20482c50c7a06441f141d58ace005c18b835d0b6208a412c8cbf0bc2128c24d806f03aa322c14d42298df206ca109c5c10b7a0e1409d88c683db005c01a826500320d740f6820f87160b920f6c01703360d7418b80d50032026c15187e50b6200d41ab83130ace06940cd82a309fe36dc1f3403584f2005c00c81a5006a0a8c2d9819b0ace1f5464590be806b0d7400b819b01aa0c5c3d3809b037e0d8c39a813f006a1b4ca10817283d7005c0d941d585ba0e1c13b81d483cf1004716870108ba1144226800f21c20af20e4c73f0c69022e3b1808a831b063438040178636005a0dac7011b4e0636226806e82fb00cc123416f828615bc0a4407580ea36920a5c7c7077d03ae1c580e39092117c3f240d5802e4ca418c40c9a62a111205ac5b30aa614d429380cf01a902be09e837502de03242288008807303ac2c18d4e802f02d400b401d88ba11fc1ea401783a24ca41ae8017003a0c5c01c809b9092506c16e85aa807300e48cf401783a200e46bb829b233a005c16f8a2d0136099414d81d10f8e1f542b9892b0251026e00b82df053609e404d80551459026e1ae809b147220cc0e8801d26520c4c854409b83a200e46bb829b0faa467201cc35d003a00e46878018811b11341ea4039853607442d8801720860b7a00ec35d00320e2c51187d10f9615f200bc017003a09941ae87cb0f7e288c1c58a38802f074401c8d772652005c516801d04ca0c5c025809b03220234073858314621a9439b80af07fa19f421180e3090902be0e89329062e02340738a31002e28b401c8d7706ba026c0d581b1003a099439b80af05361a942b4866d05de14a2071d3290b06203c27a8569176a1512057c6a52652160c18b804b06ba0c4c371828b1f8a07b4211800f05ae2f8c12f408d86ba0744994809b03620c5c057828b011902be0e89329002e16441ee8add06ba026c0d58191007235dc516801d04ca203c18b83c105361f1c31d83bf09f20f5c39b8bc70f96052c29a409b83a200e46bb9329002e28b400e8265101e0d741e080af14621a9439b80e30536026c56e83dd0b2214d43e58bc727c6052e29587f28137026c0e89329062e012c1ae83130b06049623b8d4e8237160c6a780eb00962f6c13d800f05ba07b4221806f098e122a071c09b03a24ca418b804b06ba0c4c371828b17b602342c18d4f03da469a046c3170dc6074401c9329002e28b40258add07ba16440468c850a6102be0e89329002e0c5c0738add015e108c03840af803a07449948017062e039c56e8039145a09941ee86d700960c4c04680e31315026e0e880392652005c516801d04ca0c5c02583130ad2026c05786d701ce0f74038808d1316108c071c487019e0ff47c78d8a815f00740e89329002e28b41ae83170ad200e46bb8265101e0a6c0a5804b066224ac1e083131462467c2b187370e3e34245e384a30e3a108c05783dd0b2214d43f9817d05620582057c583024a363c004839918f2121204dc01d04ca1efc3d38a3881171174380403983a24ca418b835d062600e40f580750dd20b8c57f879b108e143c51c806f03620f8c1c48dec80730d7418b81d126520c4c374851f00960b8c13081c9209225fc01c40758a3e1ba417182c104f61d64071403995de28e41b28dec803b0744994831706ba007417186e90a3e20f407d8c0513c635a200ec01903a24ca400e8191002e28b426f827903a20d742b485b3047618da00ec1d1002e28b413c801d016e00da00ec017145a074418b83131b9a362c2c180cf15d20f7200bc1d1002e141c01c831700960d742c48943036e0c4c00e807501d6003c16b848080eb00740e88039062e0d7418980170a1a06d42c4804b036e04944a18075233e1b8c08d825d03ce02ba03ac317009616241ae83dd03a2)) (q (ReplayFast.packedGroup 6 0x318a0a9c11d013e006c1c8873702a6045455741538e7a1cdc22c86290faa1ac43e487eb0fda00ec542894b077a155c839871f1f4a19141368119080a428a08ec09f0df218a43ea895315662a240f587c9007604ac1f640f780663da204fc15b22ae006c04f857b01ee06cc91d81eb1ae21f1c5588abb1a12054c2118a330226424c4fe41138ae211b207bc57b088e02941d081b32476393c6b887c71562286416681df09e608f40fa80410d321cbc4d784f5090a0ff433640a5888e15ec7b487530dae00cc1a7854b06a24d8c5d8409f9f36455c314801b036607ac91d84590722155c0c38d71246a1ac4385871d013e11d455d92e127c621dc050409f8366061c2ab83590036116431487d50d621c2c38f871d08ea1f24236834d04da27f4125907d00ce0ff42c481c1016e0dbc29d8a190dae012c07b8365014a12243ba809f08820472082c18120e5006e3d381130036016408287c90f9602140d8d1170515068e3e48058822b1f2401d4113803601643e4801b034a0e0409a871d0e3e066c0b98555053a18a43ea8529018e0d3429240a780420d34293403b88be045200dc7a70035008e44881dd074e037a00dc023003618a4529802d14fa15b493387d115722b4453e895f0faa0c7200dc023005a2ae41c88ad114fa0414089801b0cf2029c0d181b100761c0c46a827d078e28120d8c56d24ce3b642968a6912be28ec19083a707520c7c46a80bf112222c407090dd060a070c0ef820c8347029c0168ab914fa15b4534895f0c522a3c294904324ce06042d881150422085438f8ff5036204ec1ad88a921ba068c17883d0814f00b455c8a7d014e099200dcab915a229f42b686bd158619f400d871f0e3a437421381c300423b62053c0a711aa281486e896b1fd5029e2b692671db214b4534895f14760c8405384b7063e235444880e121ba0bc43624265822600b455c8a7d0ada29a44af8629151e14a48219267185616c456181150422085438f8ff5027622a486e82f1079a09740d1411584ca09ea089c02d157229f42b68a6912be135408981150e3e1c7432d8423072e044405a8a3b2126097e46a8a04822b0ad44af8a8f24ce0604312411394fa2ae42b68a691db208543bf811521b9008e0898a550f4e298c31487d514ba15b401141138f4e044c1d28273020a0e44058825f045f445c16b403b8eca1d8c117800f13d600ec07a8c4484bf0e341d683a5075e02543f68277148e2904497825f147d09de04a8629053609dc49b8a7114d61f2422f826514e62dc40f58dd90c8a028213bc29b012a445c6aa82770f92107c132c7650ec6099415e425f8816097a13bc6290faa008e3e4802284bf436c12f42658906003a089c7a7020a0e4413281130f961fcc52387c90bb6117c13b82df083d044e1c8810504e609941c682dd0f961fcc3e481130bb6117c16fc25b094e113411b83fe85bb18a43ea80950f921914011893714d641fc43b80a1065641ca050c35b0e3e01b6050878680471914205904321ba499c2e2871f004601b213bc45f057a369c13b42bd8eca1d8c15cc00f0286129a132c273020a1cbc15c82bd05be099416e42df866a0cdc1908a1513f225ac51742dd84e60e4408282b9057a29c40e4872f0582251c6d3828b0d3a0e5c4458110857b1cbc15e826584ca0b0214dc7c905350af639e873f03ba0b7c15e82dc85bf1cbc6d382d78f920a2a15ec56d08162d8415e42b9820a1cbc15c87c905364c9a15cc391020a09cc39782b905ae0b063e5811285731cfc39e832b012a0b040ee809505710b061608a6a85bb1f2c51f42d78f9205c46d38277031a11fc1c7813d001e09f41b542c58bee2272160c40b03ba24ec15ed267063d0ae60c382a5a0e60c7a14dcda704ee120c23f833e851711bc13b427b9b4e09dc241847f13e509de22f8309089a1144869806f057204f41ba42738f4e29dc2b689530c521f54559840b0f92410c32290dd24ce0a541a6426582e21f24237845f04b6129c035844d027a003c989806e84c31b746d9816982d21d2a12fd2670c4909762f981751929096e2378308820b1e9c31487d50209088e86e8994820b06cc0f591570f921f1c3dc8b73156229d45628dd9063903460248a5d10522a8205cc0b901a204120c1c22303fa060c800424f81ce2862123c6370c66126427e819c84770dfc18f4229889a05bc004420f868235720f6c2a50f7107ae195800083ab1f44089416b80de434c0b541b18f9229f454784290bde14c20b5c27306c9052e2ee85e1151d04963fb8650823704e4127825a81ab29a419a8a20816b0e9c1bc40af8e160962036c13b11e101ae22e83d4806b034c0d94017802e0d7401a81eb00a2006201cc1ab007100d600c80d5062e00d4025801706ba0c4c0358b8500da02d43f2883304ca07ac3e481ed024a0ba40578f1d00dd02d6035835d062e035401a80170626046c05a82648237026c13c84a9036205ac6e68d8b0aa2160c0678173073a14d205ac7c906ba01ac251806f0fce005c0a5822905d101b600b849e80d71e9c06a8017006a0c5c03580e702e60d7404d839d0dae083c419826500da0a8c02583131f0a0f840a580b500da079c22681d480d7091c1ae820f1066099400b831701aa00d404d82a300d6176c2f083d5089a06ca035c017048e0d74107883304ca035418b80350096) (ReplayFast.packedGroup 6 0xfbc2ab88a316ea19145b881e920da00fa0acc0010142054e3e4812d908a117c1149356822b0004050810b058229a401e8ab90e0a294a085c74f108a10046d38d550fca434c28884dd0da21a8a050c7a7014104163e480ab8f9a2b2a050c0a1000202ac4af8a6915722a3c51d8acb0aae0c840ad810515861a7c5b88fc90e2a495438b81e9007d04163678513108a0a5c21d800f0f9a0292055c15b0f7202ac00b87c9000202843bd86290faa0414014923517064df43e383ec820b00043748513108a117c05280ad08fe003c16c8d7b0f3e434c6e740ad8cba198c9e684a681570b0405080010d9e144c42282970876003c3e480a4814f21142a88353035a33ec33387e31b8d029622f84928143025431487d50142257c53e8ab9005a2b2c82187170e2a499c3e6834c81431ee400b80010ef618a43ea809f8f921f1c5b98a7515622a1c35b83ec80031e9c000401f99422812000c00100b2007c17240738582016200fc00101420162000c1eb0001006e11782c08003006c534809f00021f2c1178a3c8037006c04f8001014e15ec00f80a5015601cc56180ad0cfa108c07b810388de151207bc7d114a502b6052801b013e0004055801f14a615ec39787d108be11bc12d892100d615242288eb480e703dc0398765006502ae00d8001003e02945298a3b18d2033c3e8846f1779029600f82c080e703dc3648670803f006c04f8001014e0e4405680a1157201cc56180a5003e19f421190930155007e5618ab912be06c41ac84590faa1ce439d871f1bb2189400f8a21059a056438e8177018a14ea00fc22b12d628142b88193018a042c108801e814b028455c8073158600044af801b014e0e44056857b14760514052867d0e3e108c6ec81050c4a0ea408141058cfa108c6bf84d108621e1c38e802105ea0f0c081ccc9060502960508ab9072202b40398ac3147605144af87391bb218941d481cf175901ce0508ab90036027c00080ad088e029451081df09e607d434c80730b8602aa07bc4471e6603da056cad101420b02053c57b0d3604ac223834a81430004117809e80fb077c30f406d8d362f04095400180020854036800100b20e4455c8ad10d622a3c2ab8a690c5201f405081030e3e1c7405380c3135e28840568b711585030e26884d31f4902b602c8a69041e02ae0898a04814f294c02c855714d2257c2678a3b20e630b408888a50186311a050c09f00022ae4036807d14a601641c88ad10d622a3c2ab8a6912be006c22c86290faa02840b883a320e602ac510809115860e7c99e888b06e21f446318645014d02ae35882cd0229028602c86b112be11643148ebd0e3a028203ec05907222b44547855714d2006c5ce807d0c52294c02c8a8f0aae257c3ea80ab074641cc44583710fa219141a68066815702ac561873b00b22a3c2ab8b9d12be077475e831e81571cbc4b0870480fb01642ab8a6912be133c51d90730dba36cc312406d800208541ac800100b20e4455c8ad10d622a3c2ab8a6912be027c37c801b08b218a403e80ad147602ac561839f16e21c7c0968a21059a07fc036810502fd04b602c86b1151e155c38f8b7114760d644af84590c521f54115812d02fe19140f48111021222cc446820b0be626cc0068c95140a02dc06785890682317a096c2c7168a0dfc03640ab80b20e4456886b10aae29a44af801b08b218a401d8153042202ac05085ef02063e9406784d1135e311451040ab80b205c4055809126b102b61c8801b013e00045348ad1157201f402c86b1151e155c4af8629025a2b0c1cf867d028a2dc426086dd015a1292096c35900b20e4456886b10aae29a44af801b08b218a401d88a30422054c05085ef02063e9418f80db09ae10bc44d81fd025a0764006899f0b35054e01d80590b76031c83e407d86b2016454785570df21f545ce807d1476054c0bc8ac282ff077436a82a482f31cec02c8a8f0aae2e744af871f03d219143128109111a1dfc05541538e5e016435886f90cf200ec4b08a21059a02ac15783328157060412e83ce80fb01642ab895f00fa2b0c39d86dd03ba07a418f407d8df219e401d88a306660e9c1598f1480030b040008173015601f2091c28100ef0ca41ae82c300ee058a08ac71f00d901f609a81a505020a7404f801b07221f2401d812b027e045419482c302c60ab49f183910036027c3e4831306ba1624025812302a60b0c43b807c82a7117c15381530e9101f618a807d0c4a22dc1bf80c705f207641058bc682a7176c035800e822b1f2401d813f27c60a7422c862910ee1c7c6ec8625058e01b6005806c815700040d2809f0e6e045409f4077841e0ab2000c3590c521f5403b893314c6297452b80ab0d621f24000871f059207a432281d9069a092a03bc09f0df21f5403b89471506155c0f581e90112180408ec37d1b69022625e84bf0a4901de0a9811d013e006c22c83910c521ac40e1893b03d61f246ec803b150a19f48e2807700f61364268831f1ece1fcc4d7878711620f0ca114077a38a1ac433e808900ee0ebc3f9817f02f234cc1e782cd063e22c446d820b000a10da044d1c501121d242fc88f5063d022604483271ecd070e1c885570f9221dc32281eb0722061c00d84590c521f542ab86b10e3e376408c80a1069a22542fa810319423b2c7b380de8113077404481e50476)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac400180ad019615a405386b10e3a032c2b485ed03321fbc079c35b2491023e00082ff011e28bc8f28f66811f15a400082ff06be1ac4001808f015b17ac27c88e8811f1c74065808f014f1fcc61183af075a1892047c5ed0b220eac0564043814215a4052803f0cf2000413482ff06be1cbc02182fd014e000c085852d01e6251c3f587cb148e04b404782cb06fa0f440cf82750e06045c13e817b051e105a096c73f0e7a07743f681970f021052079c73f0e7a15a438f871d0efa10540e48b7d01e5042e397810b0f96291c6d387c902270634251838f0fc9042e065873f0e7a15a40964043814a000417f873f0e7a1cbc050856906be042c0898a2f07560c845fb888b046207d477e8699071a29c421184ff08c2119c20a84070085044e00082ff0e7e1cf4050856906be044c4958003025b1c7c3f587ed0c8a06745ec41138e7e1cf41d583210e3e1c743bf83cf081e0672085c0a500020bfc39f873d014215a41af810b145e2a0c1d5832103b63bbc839888b0a7d042e065800105fe1cfc39e80a10ad20d7c38f871d0efa10540e480f3833a09c431e40cb830e24ea056c23101260d6c21040a5814215a45598953007e1be400082ff06be1f5405280ad021603cc22380cb0eca1d8c3e48417029e003a085c56912a6400c1b487f3019e04a42ed8dd114ed02b61af856912a61be42e38a891f82394c0af40a5814215a45598953007e1be400082ff0faa1cbc05280ad019603ce0948a7681973bf45e084470442087c76e89ff12c6105c2a7921b01ea03cc326800e815b00041af80a10ad21cbc5598953007e19e437c82ff0faa400c1fb80ad03ea0acc34c8efd084629dc69784d509f605a444585ed18461062056ca3500022fdc17f40a58e5e02842b48953007e19e437c800105fe0d7c3ea85c71512029405384b90a62308c001842308321a6414a829103ea086411a8a1a814f1a6c5e283a0814b28d41fb8fa509b60982050c0011fba0bfa01fc03f0365023e61181090b7a3d0a01fc7a7007d02262b48a5a807f48ec000800300020d7c17f803f25c204ac5c18d71011214b496785690f8e2ac455d871f0cfa1c746ec826f08e6237404783af075a1fbc11988e8811f4eb44db85ed06b60bb41e7862d0a490226000835f05fe00fc6b8812b17062b7496787c7150e2ac455d85e718460aea01fc15b0f4e00fc1ac800105fe1f5400192cf011216c491a8569247635c4385871d129e044c4fe81990252019c4ca853b049d02263ea8001007e09a417f8003259e1f941b7923524762fac2b48d710e16044c4fe82f30252077c1278994807f00fc00087c905fd00fe3d3800105fe00fc2d884a3093601bc144923515ba0d7c17f8679259e3e6c0448d491086061c6cd85e708161014061810910723e9201fc00104d20bfc3f2836f246a2b741af80030f720bfc5f58679259e3e6c0aa898b1b3602b401f87c7158a0c7c0f68891017e037a01fc5e717d6261c5fb83b701b6077c0ec821c8003023c02c82e50002023c02c80a101961e9c01f884524b604cc3f290d30a2202940b9812d0aaa029c0a9819a814b21143f290d30a22042c0198f71014a198c8a1854d030a43ec18582430f4104ce0ac80a0825b05cc92d812d019604fc14088450fca0dbc869851102660a842b784ad0b1225ca099cdb1033502860d9808f807e1e9c0998ab914d2023c2ab857101422a3c5028a5312d61c12047c08f026600043d38ab9042a29a44af86f90ef61f540b58a531d7a078c044841882d7000404781330f4e2ae4534895f0df21dec3ea812d0422027c0afc1e308310286000808f014205666aa87e31b85028692d8551108a02820a9c56f054104ce0008103011d02b60629033044e0bea050c7e521a60e3c2888fe30cce19740d680330ade0a8404a408f8f4e023c01f8001014215442ab856d151e29f4056815a8143056c0478ab915961c5438b87cd00020854534895f007e18a43ea80a1005a14946ec834c811f1e9c047410d9daa4ae2085c57b015b248413f800f021a35543f191d2811f1f24047409f8b76259a047c03f0002211422f808f08de129c7b893cb0cc6144404f815f0fc9027e22f884526ad023e0ad845f0002023c01f88450faa1f9486980a1014a027c5308a5d14be295c52a87410d3e2f7a052c13308c5028622f88450fca434c28880a5015a11fc086800e813f144405081eb0ef6027a050c6e9177202b43cb82d908fe1de204fc629013d023e01f800102b61f24422845f014a0b9c48c87e521a6023c0f9851108c6086c25d868b24860c1c24e84cc807f000401f80590142040e0a982c08197042c16040a1836600fe000803f0142005c06581030f4e056453480f71572257c37c88450ef61f548368dd9222e35543f290d3095e10620acc001007e0454065c001014221143a7810b0e061e9c05882410da20b043878ab88143056c01f800101962b2c05087cd020502860658acb007e1f3405040cb800200fc06581158f92040e422845f08de096c25393c70cea040c2a7857f0a81032e01f87c901430004422845f08de02942538791027a032c0b585110cba198c2bf81b8807f1e9c00080a1002e1be43bd87d5007e04544af8a6915722a3c52983710aae019c6ec81e3097e106208ac2c1007f00040508017022a04b40ac895f14d22ae45478a3b1586) (ReplayFast.packedGroup 6 0x1e9c04f8a6912be1be43bd8ab90422057a053c149098901163e4800a80871e9c0058009000a00043ea81a3002e1be43bd87c912be29a45568ab906f600dc2d980c700ce14941be840d0831002e3d3800b00b20b940048005014e001402180088017001400480ad001629a43e58a3c8017002400286f90ef600043ea800b12be2ab455c837b0006078c6ec8e530831002e0048005001602b41d280b08017002400280ad0df21dec000835f0016000c3e585690faa291c4978044815b05bc26280a7893608a2029c08d094e128c03740478ad228b2022ce531d8a222c20c404382de1312011c5bd08f500362b48aa4800b1e9c0d9804315961f340218001155a15a455c8acb14d2257c004877b06be029c6118003000a2b0c34f87150e2e04dc08888c5001a011c5108023140a011451d830d03ea1bec1cf4045944215a43bd925505a2316c0f7874300a619f46bf8a7d084610c43748583009600847548488804715a40628ed9068900364af856918461a7c09788910e2a1c5c3bd8a8f192a25ec2b58a7d01e218ec0cb819f033a011c0c78a050e8a288451d80df00964714374834122020a7a002c0430002000c5348aad0ad20d7c0538c231572257c0048005001a1adc35c80f2801b15a455c8e5312be078c0888873026e23143bd804714420d0c51d800d140a01140738a7d005a410c86e8ed908d20bc43188150801b15a40cf80b919820b6c46a40058cf2010c000800314d22ab42b4835f014e308c55c8acb12be00245478e530f9e32547d28a530846078c08488db001a1a6c0d086b70d720d0c53e83451476075c011800503b210e41798d51078a368478a402381b6078c084811108460004001800906be0b4c125842f0b6207bc0118d9f1e2a0f2c0fa836f0fe21a4c0e583830f1e1f92006c5691572394c611895f151e078c08488db1f4a325433c877b008e28841a18a3b03ae4084056800503b200343368b530a4610e403d80d8815b2a3c06d895f03c6044408482d3004a10bc294866d03de008c0a340a780860004556856915722b2c534895f00121dec1af80a715861a7c38a87cf00063b1438b812f026e044402388c510e628840568a7d068a281406a8a8f089628ec92a82d118b607743a190e481ab1a7c2b48ec5025e226c38b8715023217a406a81310e8a240c8e2933d0a5e0814456821681ab17a42b581a703de0674477827108a5029e0218ab9159600045568a6912be00243bd835f014e0d0c0d080d514421c5c023c5691ca63b1479281df00b60464062866d05e623bc43a8046814f010c0008aad0ad22ae47298a6912be00243bd835f14760c840538ec503c6016c08c88ef10ea042c35c8f2503be031433682f3008f148c023410b92be02b4079ca7d068a0e5450240ad8ad21adc205904311aa18aca0e40a7808629a451d832100022ab42b48ab91ca6257c1af8a8f03ae179476281e3021204440ee80b51b3e3c541e782030c5a092a052c5b30ad2015425540438f7248d400080090ef6002c00187d50f8e253c052403f8f8e2a1a005c0011fb900263d3800105fe1f24021800b00020bfc1728009007e000413480ad21a6029c25187e4815b1134046845526ed029e86980ad007d023624d808c8087002c004813f026a029c0d2800105460a0414e82ff06be01940b9839d0a6210d47e088770e921892004c00b007e000413482ff0f9602143e480430eca1d8c007814306ce0db486986ff09360022065c4a30936434c056cdc300dd029e00082ff04d200fc005872f00871f243e580851b4e044a005c7a70086000417f835f0faa04ac005893314b6298c52e8ec714be15a40018bc70e3e023c3e587f305920ac4762847303b2077c45988c3059e082c3c383b90465023e38f8bc70ad217ac2f687cb05923b140ec862500620aac9a6400b808604ac01f86f900020bfc1af87d500062e0c7ee808f014e15a40568aaf1d8a002c3f988e90e920ebc07984f903de08cc1ad822d110d002e2b48ec50bd617b43f7888b01960b1c0058600819707bc06582710d4103ce2de84fd13a5032e29f835b26720df434240ad8faa00041af82ff007e1be402180031fba04ac04780a70ad22e0c079871d170602b2053cfdd02562e0c55980a58ad219140cc80a1a0da1062047c00105fe00fc021872f01421cdc3e487cb011e2922050c00105fe1cbc01f87c90f96023c52640438f4e028401f86f900020bfc3ea80431266298c52e85690d62029400180a70f9604a41648a5503be45e450540a78d6224cc52b898b0f960b2406781df188a282a052c0a100020d7c0218a6314ba00fc17f87d5144a1f243e58a3d0006029404787650ec6003c20b8143057a03bc24d86ff07fd0296358871d0ad224cc04b8a57196a40840ed8d9b059207840b0408f9b4e06341c7813d06cd010e05280a1007e000417f835f0086023c0658003014e0d8c1d0917916d610cc51740a78f96291c3e480a70216100420b410b822e10b44fc40a7928e15a451783ab1ece029c2de86a08197010c0508569014a000417f835f0d622df406580f38fe623a461183af075a1c7c11940cb8d621c7400180ad8fde029e2f685eb0ad23b14079408f80020d7c17f8043014215a4052808f014e251c54191e510ee1fcc1d68c951f82033c18882190742285414288e8814f15a400082ff06be)) (q (ReplayFast.packedGroup 6 0x3418980b305810036006923500764c9a006c00d005e1ac45be802500020f043ea87c70f960b240139212805f1f1c0068ac4804b00041e087d5002e00942d8845f1aaa0a24017895f151e2ae483e92b9018e1034033813711921f441c2402f804a1f2422f4025802e0004424802f004a012402d8a3b151e2ae402f93d303a9017e1f7895f08b218a43ea803b14a63af401a80910d8e077c38e8ea120820d3408c824b03f221d47744035806a000202ec66b1da5016e02487c9001901260008849008a056a012c02515a101169e98000806b120c0468604805f000442486290faa00944af8ad1157200b4292852902ae12fc38f87e5069a0e2c0ea40258012002a006c03b0581002e3e580b08013000442493d280031e9c00040078bc6073c31b4003912607bc0708fca8003000413c80450006001c00480d302cd00261518065048a04d40d28009025604fc15185670336019412280490502002c225807d0559002e09f85670336154413c829d03a2005c3e682590fa2021413c87d11bb2051438f85b30016189411985df0e7218e4012871d063e226c006402587921e1a006c98705ea07640a680210922166a005c1710ede38b4064805e8013159c0cd81350246039c15683a103be0bdc290866c800f000c000803500060004140800b0652058c1898279026a01141518007034a00242d9871f013e3b2c2928025036607043e88085061603a4980876f0b02029a005c00104f2000c1408135008a0a8c2d9809f1d96149416d81b305e60dbc1b8808506ce0d9403f823700b9002609f85b303a2005c6ec8145053a1f34033871f1d9614941b8831f004a0b6c45c820721dd001e001828100ee00040228003000e00040018034800f069413c82a30b6604d4140829d013e084474c80551d9614940b1819b05b6001c10782ad07420b3419288732721001e09a82db03a202a401281b30ec21c0c13181c703ea07e434886d70559000e0228001001a000c032808901ae20ac05c4003808a000c00082790faa2d8404f800714b6080452e8e531d96149416d806c800f000413c804500060024006800b000e034c011c7cd1561001e13c8aa11d3227e42d9852501a23b2c20e8037155e2d8417e8ab30256001c54180ed20760c4450a923f03ea23ac340823507e2074c1788182800f16cc24c85250bba2ba461b8c330046123c40a8006801701140018009001a000413c87d5005e0d84005402f8002034c05e84b102b5002e108809f16c20bf40958fe10b663a6420e80551d96149416d840518a21f340f180670832126429d8471142e1b040054009801a0bf4022800104f219e40048a5d1542034420e800510562a0a004c001001a19e4022800304f21f5400480d3017a0352004c67905fa09e41b0805b005e296c100878300aa295476e809714ae18dc0048ae8805f1be413c8361013e08445b087e7005e1c7c084813b113623943e88fe10b6600dc20e8525093205342028bf509d5016e1b0923b04f219e417e802f1fc216cc74c8037083a14941aa80050e16088c5438edd13f900be33c82fd04f22a9c20e882b000a2a22006c045000209e43ea800d005e15a47f0402f81a60d8437c800304f2103c017812b013e016c52e8aa1145e2acc55785b3083a12645ba8ecb023a14fc124824708061a7410385dd01f21a0202dc3610422016c52d8201006e14941aa806d8202018202dc211013e04ac7f081e30b66107402d8ecb0a4a00c448084050e56126423889bb14620e9c101815c805f000c0698361081e09e404f87d11fc216cc7658525005e297453182db0d620b22017c2791fc216cc29287d1013e1d8433c840f01a610740388a2f1566291c24c80a5150601b43f386f90cf2036425e802f06b6024c05a83c5045a0bca052c5b3093214942ee91b120f630cc0118abc80e33f8420e85b30a4a3b2c01b8e990fa2027c33c840f0df208440948067080a0b6c0f181090222016c01088ed120201c406d8a35117a289c29d80e7140d01c646d82110b66029424c843901b601c2052c5b30b8e2a2405280c30c65036e37c872b0e06126413181dd0406071a036c06d06c503666d98332805f1d84597802f262a003a006c001008a0364006827881b30364022800104f2036c5b0809f1fc21f342d980bd14c205045198ab115763b2c292812b158a10740548211080a126423840db80062d847f087cd01aa29845198ab1150e2dd402640d9808a000413c80d9001b1f3400640d9808a000c00082790faa03643e88fe10f9a16cc05e894f15622b14821852714ea1ab406380c50a4a039c033840d0a76286206cc679008a000c000827901ab3f843e685b3129e29840a08ab1150e410c29392b91d961774063840d080a0b6c7d282f306fa337408c80c321450116000827901aa01140d940a983c20df44c340458002011448a80a902b50116000827901aa00044188ba9008a000413c85570f9a2a1a022c00104f2011406ac1d510624c544884045800240fc022800104f2279c0958b83013e1f345628a3315622a1c55d88a3028a0712022c9250001010e6e3826a8017297c542841d000900260ba80058b66149429385dd23622ba466e89411866116c09340018016068c0218009000a00040228c1100ca3ab43d380d7011202e62b48aa1142601f455140458016002400287d5008a) (ReplayFast.packedGroup 6 0x4ac5c1800304f216cc01b85250fa2008c00083c10faa0d541644003802e00044198279078211ac56e830f00061f4452340039d3216cc412821100ce000c514806d1461000e41285b309323b2c74c8ec5000e009c0418002804f08e42a1814506ee2922009c00d1fc209e2008c00d000209e40df80ff19d6176c7f0802100221b5c7f08027104a2b743e68a872682012c1264011904a02640088825002500860008833216100363d3802122ae00845688ab90d6200341ab895f00020f043ea802b144207dc0728062805700845688ab9001a2ab41ab837b0002013c015833d01fa257c1e0805d00d229f401c8d5d151e2b0c03685b11bee342c007845d1c2a01aa036c6b10ad61c7c7298d9b1d9614943a384050bd211c2034c6f912be1f54094405d81fa257c1e08055013e16cc53e8039151e052c38f8746805700340108aad140a0cc42bb8ad100562ae2027c02122ae00845688ab90d6200341ab801712be00041e087d500ba013c510405d801a008455c805d06f601a407e86f915a20d5c51d8017155a257c00083c10faa0d1c0218a531d7a04a453e804b00da2a3c0eb83391ca62b0c36b82550e3e0c7c045854311e6003c6a880b7035607746c580cf1f9501b60258a531d7a0d1c5688ab9155a257c1ab858301ce2b0c83681450e3a044447980b71b9a04840368191019e16c46998637056e18f2036c04b068e03f41e0812104ce033c65e8d33094e0ecc2ed816080d3008456886b1001a005c556895f00020f043ea837b013e00dc2d980bf0a4a0b6c3e882c8800711cc001405d801a00845568a050aee2b4455c80170057257c062802b20a900863d38020809f07dc0314021804235c40068021009e4c82020d08b000100860209235008201740108001001a39f489280cf0e1611e2020c04100da4c9a020c7cb008100e6076806f007221a40404041801a0d5c010805d0d6201a40368001067a0f043ea892f00e203940204071821e24bc17e8d5d06e62924211873704de2f1c51f8473119601bc9a98a410fe6060415883ba80df160c575406d8f92017a034c00d1fb90176006805d154227e406280370f96291c91a805f80022e6488b908b04fa08dc02f405d80ba01a438586ad1e4a2862034c00d00ba00840ad806580020cec1c58b991ad6422c2df8f1d183a0a0a02fc143027a003c037870109e2023202ec00d0d6200041e087d51fba2e0c02787cb069227b474a871f04250086005802100ba35c2010c05d246a017401086b106b2005c018cb7d00020f043ea87c724260b22013c7cd1465008602e8027002e3e54006835906ae4b3c00086b116fa1f242b4834701fa0f043ea87c70c8a04a476282c914ea07640f0804b006216c410982f5141e00840328569001a0d5c762810911ca1ac4000849507e6108c03492e1157601b402f40698dae312412a87b5243a0f52032c07900f617ac0b0405f828a18941dc87f2808700041c58042804f009c02f404199b60b22013c05d06b2009c71c800107821f54020895315662b1450d81df0b45010602e9199004e017491a870b14322d644fe402780ca492c032800d048a0d5c1ac92cf00d2179c6b88027065e2a1a013c00d06ae091400b806506b24b3c03485db004e1f2420787c70fd62ac402086b100db00041e087d51562023c55d4041802e091436b8447010e033c2a080ef0f6a0104036870b1f5a27e2036c9fd0d5a041a034cd71081e005c00083c10faa1f1c51989fd076e43fc66084b30526084c0ca406580ba017e0068017081e00041e087d51c2e1f2c5238a4d13da030435882c91d2a0a4c109405d801a013e000838b0f92010e0658d9d009e105c6e385b7008606d2027c06b0571009e000800d004e013c20792cf02ca0f04034806500ba017a034c357259e39ac9f08f9b2332179c810811e80cb003420792cf02ca019424d805f0bb6021c2a2854107f203ba032c40f259e017c2ed84a70a82021a02fc9951ae21f1c6658ab1005627f202ec5db00a715142a486750a8203ba027c00d004e013c00580010716032c3f281e7027200041c58d75222e422c0f892ed07be046a021c001071601a409e82bf00a61174021405b83ce0002013c02713fe27dc14c89f0804f3a641cd88d4801b009c0068557151e00042b88a050ada29f40db8551109209fc0be805b0e6a355416a83e880b7000442485370c0901260008d0b006500ee004800a805f000404a809b06a500363d3800d005e00ec022c00903a900ee000845f04b61134302402f804e455a012c7c9003b03ac000400d80022124006812b004a009c5688a8f15722b0c01d802f008a215c1988d0b140a37dc00781d500390116000884903aa117c01a801d001e342c36381df00ba19b201dc95f1476005c0f4814516e2189406e81811a65007622f801c805f00041c58b990166422c6ba833d067609f411286a8804f00043e480eb058100968ab800d004a35c40008849004e1f243e5845f008a291a013c001109200043e5870b1576292c5e38b99016607d419e86a8804b00340669235002e38240958b830e162aec54381e927c605141628624801b0004012800d15a22a3c8ab8009005e009c42b402f957207540174009a22e3554004402f8002257c42486290faa117c01d8a53004e3af4363871d1d420d3402e92b8801b1f240008849004a))) (q (q (ReplayFast.packedGroup 6 0x2a3c4af8a2103be16cc95c8023081a0d64030400b8006002c0078245072a3042007c00b1fc2000c05e87c9015616cc756913280173f842b48007002e000c05e81050df20014014877b0faa2e0c3e48ab9013e084405040078f4e000400388470042003c012838b1732010473e800b1ad625241f482e10506362480e801502da10f2012c15b001f008400380050002003c1c58b99008235d411b827d0e022db42b782252039003e00080070df2008405e800f0ef600143ea80b1004a1f2c55c895f155a00465108e530021009673e8244804300040038847004200941c58b990082012c19e809d1ad60c444a483e9039a0b84141402582b600860008007000a034c010802307162e640208d75046e1c045b6856f19ae0622011c7c901ed008600380d300021be40078add108e1dec00287d5015a02c407287cb15722a3c4af8aad1442077c086840d00233b147508418801f0004010800680170004423838b1732012c09e8143067a06ec21e83e905c20a1a003c7a70006001c0d9800119d620cc3fc84f104f20a8c620869707f5001e0018135034a001c05740058f4e004400080050016003c01180270155008e000858d00a22b9c0158032801f0044002800b04f200d400e91ec800b002c0008011000a003c547801f84a2034c0ad400f8022002c00f800f00460004012802784a2056a012c01f0022002c00780ab00470004423800501a600f45568ac30b66052c88d897b00ea29f2007c01f0016000400882e3108e09e4375805912be2ab451d801700462b2c8f681fb001e00940138ac2804b013434f9254804709e40088aad12be016401e80430dee294c026820907620c0200fc00b0022008c00f80390021007e00082e3108e0144069802f155a15bc2d980fb003d008e008802d001609e4529915d00020cec1718847005e15bc7ff83e5011a2e12005c023004a002c0ad4023802200ec005800105c6211c002815b03f6008c542800f004f1d64212400f80020e2c0138dc9001d008e0008011004600dc005803b02b60e2c17193ff0da221943e385e714663e94810842313fa1a3c42582e68077002c33c80050fce00440ad80490dd200ec01f4049892e000201dc6790fce04942f387c70835002e0088103001500d6000845f01c63bcc01a83930ade0632005c7c90086002a01bc011006e00e6016815a806f0044000833b05c6211c017856f1e0a0faa017c02f00020b8c423879d1b4a3464380402d80020cec857402380220004010c0510365004600181b300060014000801100b209e448a801b861e095a008c7e7000600ec3e4804305d100163d38011000a02f400088470046006c01b802100b200b460880010a4a16c421e815a804300440008005108e008c01b80390042006c6088fdd246a20245c187d50f8e04a453a4039803606ca01bc03900e9006e0118011000a02f401b801b00922ab455c805514f90126002801100461f2400dc03700020d1c00d8417011a2e1457740238022008400280bd004600dc00082e30dd2211c6bd8b851b4a1f943788934806f000417186e9108e35ec5c28da5200a15bc6038eb91811008e00280bd0002211c011805914fa00b45028d2d066203142d88ad8804700440b28021000a008c3e480370002211c19d80650c42105c2a485450cea0f5407784a3197900de0108011000200144238053082e07ec0ad40238022059401080050f92006c20b85490a8a014c07a86750175006e00087551baa34643994011800a004400081b7068e15fc20986b480230014000858d017a006c019801100b1006e00d80050002163401082e3108e00dc19d804900461f2422f825b094e19d42a78d0b009632f4191800e809700041c581bc806f008408a800480370014000858d00a22b9c00d8033805a097a017c00105c6211c19d8d0b004615bc007850b19d9008e0d783ea8043008c00286d100020b8c423802101ce111c6bd8b85005e0b9c3cf83510a12003a017cc071d72021a010c02300020014010823f02b5008e00280010b1a00ac0d480ff004600b46258a048057028c0004023800a1b444948bf90066003c3e48022804f00041c583e8804700040d7845f0ba1008600088470855001600180050022016400d8013800606ca008c915036500160018001000a20cc23581b2800b000c00281b2800f000c003400d987a04fa003c0590f92017c1724005800601643e4804305c9000e3d3800d000220cc0018005000e0bac0ad400780220014000800d000633ac41987f909e21cbc13c85b908d631041548697074234c4551805713f50016000800d19d620cc3fc84f1202242c4007818b07a6094c0068001037e03fc56e800319d620cc3fc84f12022003c0b890b10cf20bf413c91e122fe20940024003801a09e4001891511b200040068003037e245400980070aae45fa009c00d207e000e0068279002623640108002802700840018012804300340008279078219e407f8ceb15ba176c01092cf1c123e6c6f981871d8a23642d98ae9104a029438f89d680230004006801111760004419833b05190046006827900222364009c00d000220cc13c846b122a0c3c3e88a4c8023000400688330022000c0038ba9005d001e0068003122a09e481f809f0f9a2ac45198a87157608445b288a30e3e05144894003802615a40068013002e) (ReplayFast.packedGroup 3 0x2b405881f7101e2ae4547895f14423a840ef87d5021a1034196400f801609e40038017000a00041e087d50042001c002800b04f2003c40781f7246a001400a86b90dc1005600b800500610046001800b04f2001c00b800500220dec1228c11008e0e5400a810f03ee0ed44078ffb06010046001800b04f21dec00287d5003e1be40118015016207dc4078ab912be0042011c00b04f2003a00fc00b04f2001c00b800500020f043ea801f00432ae44af8a211596077c3e785a2803f00140058279001e000c40781f7016200562248000801f3f74556400b8006000400f8fe1001600040038017000a0f043ea87c91572)) (q (ReplayFast.packedGroup 2 0x1ca003c013000300040028045006900060028001003a056a000c7c9000a00043e68acb04a20752002c7a70016000400282791066003c235801a800b002c09a8005055a001c0e8800100b2003c02881a505d21f2402d800c801f06cc005c7a70002000c423877b000e005c002800b04f2004400786f90046) (ReplayFast.packedGroup 0 0xc80070002000c0028009122a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  intro h26 h42 h54 h58 h59 h61 h95 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u118 := (R u54 Z2753 54)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3263 u95 95) u123 123) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,Z4029,Z907,Z907⟩,Z1696,Z2411⟩,⟨⟨(R u71 Z302 71),Z3378,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1051 u69 69),Z4124,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1842,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨Z532,Z3817,Z532,Z532⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),Z2033,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u7 Z706 7),Z3959,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u26 Z1494 26),Z2257,Z2869⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3279,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z942,Z4047,Z942,Z942⟩,(R Z1745 u106 106),Z2431⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3446,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1097 70),Z4140,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1886,Z2650⟩,⟨⟨Z577,Z3902,Z577,Z577⟩,Z1382,(R u42 Z2132 42),(R u54 Z2767 54)⟩,⟨⟨Z760,Z3975,Z760,Z760⟩,Z1536,Z2311,(R Z2911 u118 118)⟩⟩,⟨⟨⟨Z141,Z3302,Z141,Z141⟩,⟨Z981,Z4080,Z981,Z981⟩,Z1775,Z2464⟩,⟨⟨(R u26 Z433 26),Z3545,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u71 Z1155 71),Z4156,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1935 70),Z2666⟩,⟨⟨Z619,Z3922,Z619,Z619⟩,Z1409,Z2205,Z2817⟩,⟨⟨Z792,Z3995,Z792,Z792⟩,Z1587,(R u42 Z2342 42),(R u61 (R u57 Z3110 57) 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3318,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1003,Z4097,Z1003,Z1003⟩,(R Z1820 u164 164),Z2484⟩,⟨⟨Z496,Z3647,Z496,Z496⟩,Z1204,(R u71 Z1991 71),Z2688⟩,⟨⟨(R u70 Z668 70),Z3938,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1449 u25 25) u157 157),Z2231,Z2843⟩,⟨⟨(R u26 Z863 26),Z4011,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1633,Z2385,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3267,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z916,Z4034,Z916,Z916⟩,Z1705,Z2415⟩,⟨⟨(R u71 Z310 71),Z3385,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z4128,Z1057,Z1057⟩,Z1849,Z2627⟩,⟨⟨(R Z552 u140 140),Z3865,(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R (R Z1370 u89 89) u95 95) u123 123),Z2043,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z723 71),Z3963,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1510,Z2267,Z2890⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3283,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z950,Z4067,Z950,Z950⟩,Z1751,Z2435⟩,⟨⟨(R u1 Z373 1),Z3472,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1113 7),Z4144,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1895,Z2654⟩,⟨⟨Z586,Z3906,Z586,Z586⟩,(R u26 Z1387 26),(R (R (R u42 (R Z2141 u41 41) 42) u58 58) u170 170),(R u54 Z2776 54)⟩,⟨⟨Z769,Z3979,Z769,Z769⟩,Z1540,(R (R Z2325 u105 105) u125 125),(R u122 (R (R Z2998 u90 90) u106 106) 122)⟩⟩,⟨⟨⟨Z164,Z3306,Z164,Z164⟩,⟨Z986,Z4084,Z986,Z986⟩,Z1783,Z2469⟩,⟨⟨Z448,Z3603,Z448,Z448⟩,⟨Z1174,Z4160,Z1174,Z1174⟩,(R u70 Z1946 70),Z2676⟩,⟨⟨(R Z628 u69 69),Z3926,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1419,(R (R Z2219 u105 105) u123 123),Z2824⟩,⟨⟨(R u65 Z821 65),Z3999,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1601,Z2358,(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3322,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z4101,Z1022,Z1022⟩,(R Z1825 u164 164),Z2541⟩,⟨⟨Z506,Z3670,Z506,Z506⟩,Z1213,(R u71 Z1999 71),Z2692⟩,⟨⟨(R u70 Z676 70),Z3943,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1478 u95 95) u125 125),(R u42 Z2235 42),Z2847⟩,⟨⟨Z878,Z4015,Z878,Z878⟩,(R Z1637 u95 95),Z2389,Z3219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3271,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,Z4039,Z926,Z926⟩,Z1720,Z2420⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3422,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4132,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1863,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z561,Z3870,Z561,Z561⟩,(R (R (R Z1374 u89 89) u95 95) u123 123),Z2051,(R u54 Z2757 54)⟩,⟨⟨Z739,Z3967,Z739,Z739⟩,Z1522,(R Z2272 u106 106),Z2902⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3293,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z4071,Z958,Z958⟩,Z1758,Z2450⟩,⟨⟨(R u65 Z399 65),Z3498,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1127 7),Z4148,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1909 6),Z2658⟩,⟨⟨(R Z604 u5 5),Z3912,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u26 Z1391 26),(R (R (R Z2191 u41 41) u59 59) u171 171),Z2807⟩,⟨⟨Z777,Z3985,Z777,Z777⟩,Z1545,Z2329,(R u122 Z3091 122)⟩⟩,⟨⟨⟨Z190,Z3310,Z190,Z190⟩,⟨Z994,Z4088,Z994,Z994⟩,Z1794,Z2475⟩,⟨⟨Z477,Z3613,Z477,Z477⟩,⟨Z1186,Z4164,Z1186,Z1186⟩,(R u7 Z1965 7),Z2680⟩,⟨⟨(R u6 Z647 6),Z3930,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1423 u90 90),Z2223,Z2834⟩,⟨⟨Z845,Z4003,Z845,Z845⟩,(R Z1613 u160 160),Z2369,(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3351,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1034,Z4106,Z1034,Z1034⟩,Z1829,(R u122 Z2582 122)⟩,⟨⟨Z513,Z3746,Z513,Z513⟩,(R u26 Z1286 26),(R u71 Z2004 71),Z2696⟩,⟨⟨Z686,Z3949,Z686,Z686⟩,(R u26 Z1482 26),(R u42 Z2239 42),Z2854⟩,⟨⟨(R Z896 u90 90),Z4020,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u1 Z1644 1),Z2394,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3275,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z933,Z4043,Z933,Z933⟩,(R Z1741 u106 106),Z2425⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3430,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1086 70),Z4136,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1880,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z570,Z3897,Z570,Z570⟩,(R u26 Z1378 26),Z2061,(R u54 Z2762 54)⟩,⟨⟨Z751,Z3971,Z751,Z751⟩,(R Z1530 u90 90),(R u61 Z2279 61),(R Z2907 u118 118)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3297,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z975 u148 148),Z4075,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1769,(R Z2459 u176 176)⟩,⟨⟨(R u26 Z424 26),Z3517,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u71 Z1142 71),Z4152,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u54 (R u6 Z1921 6) 54),Z2662⟩,⟨⟨Z612,Z3916,Z612,Z612⟩,Z1395,(R (R Z2195 u59 59) u171 171),Z2812⟩,⟨⟨Z786,Z3989,Z786,Z786⟩,Z1553,(R u42 Z2335 42),Z3095⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3314,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z999,Z4093,Z999,Z999⟩,Z1799,Z2480⟩,⟨⟨Z484,Z3641,Z484,Z484⟩,Z1196,(R u7 Z1976 7),Z2684⟩,⟨⟨(R u6 Z653 6),Z3934,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1428,(R u42 Z2227 42),Z2838⟩,⟨⟨(R u26 Z854 26),Z4007,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1627,(R Z2381 u106 106),(R u61 (R u54 Z3167 54) 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3372,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1041,Z4110,Z1041,Z1041⟩,Z1833,Z2594⟩,⟨⟨Z522,Z3757,Z522,Z522⟩,(R (R (R u26 (R Z1294 u25 25) 26) u58 58) u154 154),Z2019,Z2700⟩,⟨⟨(R u7 Z695 7),Z3953,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u26 Z1487 26),Z2243,Z2858⟩,⟨⟨Z900,Z4025,Z900,Z900⟩,(R u65 Z1679 65),Z2404,(R (R (R Z3259 u95 95) u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3264,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,Z4030,Z909,Z909⟩,(R u42 Z1698 42),Z2412⟩,⟨⟨(R u71 Z303 71),Z3380,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1053 u69 69),Z4125,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1846,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z534,Z3823,Z534,Z534⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),Z2034,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R u71 Z714 71),Z3960,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1496,Z2258,(R u54 Z2873 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3280,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z945,Z4063,Z945,Z945⟩,Z1746,Z2432⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3469,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1100 70),Z4141,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1889,Z2651⟩,⟨⟨Z578,Z3903,Z578,Z578⟩,Z1384,(R u42 Z2135 42),(R u54 Z2768 54)⟩,⟨⟨Z761,Z3976,Z761,Z761⟩,Z1537,Z2317,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨Z161,Z3303,Z161,Z161⟩,⟨Z982,Z4081,Z982,Z982⟩,Z1777,Z2465⟩,⟨⟨(R u42 Z434 42),Z3546,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R Z1158 u95 95),Z4157,(R Z1158 u95 95),(R Z1158 u95 95)⟩,(R u70 Z1938 70),Z2667⟩,⟨⟨Z622,Z3923,Z622,Z622⟩,Z1410,Z2214,Z2818⟩,⟨⟨(R u1 Z795 1),Z3996,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1589,(R u42 Z2346 42),(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3319,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1004,Z4098,Z1004,Z1004⟩,(R Z1821 u164 164),Z2485⟩,⟨⟨Z501,Z3651,Z501,Z501⟩,Z1207,(R u71 Z1993 71),Z2689⟩,⟨⟨(R u70 Z670 70),Z3940,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1462,Z2232,Z2844⟩,⟨⟨Z868,Z4012,Z868,Z868⟩,(R Z1634 u95 95),Z2386,(R u122 Z3203 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3268,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z919,Z4035,Z919,Z919⟩,(R u42 Z1707 42),Z2416⟩,⟨⟨(R u71 Z311 71),Z3386,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z4129,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1850,Z2630⟩,⟨⟨(R Z553 u140 140),Z3866,(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R (R Z1371 u89 89) u95 95) u123 123),Z2045,(R u54 Z2754 54)⟩,⟨⟨(R u71 Z727 71),Z3964,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1511,Z2268,Z2891⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3284,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z951,Z4068,Z951,Z951⟩,Z1752,Z2437⟩,⟨⟨(R u1 Z379 1),Z3488,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),Z4145,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1900 u69 69),Z2655⟩,⟨⟨Z587,Z3909,Z587,Z587⟩,(R u26 Z1388 26),(R (R (R u42 Z2143 42) u58 58) u170 170),(R u54 Z2777 54)⟩,⟨⟨Z771,Z3980,Z771,Z771⟩,Z1541,(R Z2326 u125 125),Z3052⟩⟩,⟨⟨⟨Z187,Z3307,Z187,Z187⟩,⟨Z987,Z4085,Z987,Z987⟩,Z1784,Z2470⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3608,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨Z1178,Z4161,Z1178,Z1178⟩,(R u70 Z1949 70),Z2677⟩,⟨⟨Z633,Z3927,Z633,Z633⟩,Z1420,(R (R Z2220 u105 105) u123 123),Z2829⟩,⟨⟨(R u65 Z824 65),Z4000,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1609 u160 160),Z2359,(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3323,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1027 u5 5),Z4103,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1826,(R u54 Z2560 54)⟩,⟨⟨Z507,Z3689,Z507,Z507⟩,Z1214,(R u71 Z2000 71),Z2693⟩,⟨⟨(R u70 Z677 70),Z3944,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1479 u89 89) u125 125),(R u42 Z2236 42),Z2849⟩,⟨⟨Z884,Z4017,Z884,Z884⟩,(R Z1638 u95 95),Z2390,(R u61 Z3225 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3272,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z928,Z4040,Z928,Z928⟩,Z1722,Z2421⟩,⟨⟨Z315,Z3424,Z315,Z315⟩,⟨(R u6 Z1074 6),Z4133,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1875 u5 5),(R Z2643 u113 113)⟩,⟨⟨Z562,Z3871,Z562,Z562⟩,Z1375,Z2054,(R u54 Z2758 54)⟩,⟨⟨Z745,Z3968,Z745,Z745⟩,Z1523,(R Z2273 u106 106),Z2904⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3294,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z972 u148 148),Z4072,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1760,(R Z2456 u176 176)⟩,⟨⟨(R u65 Z405 65),Z3500,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),Z4149,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1912 6),Z2659⟩,⟨⟨Z607,Z3913,Z607,Z607⟩,Z1392,(R (R Z2192 u41 41) u171 171),Z2808⟩,⟨⟨Z778,Z3986,Z778,Z778⟩,Z1546,(R u42 Z2330 42),(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3311,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z995,Z4089,Z995,Z995⟩,Z1795,Z2477⟩,⟨⟨Z478,Z3632,Z478,Z478⟩,⟨Z1190,Z4165,Z1190,Z1190⟩,(R u7 Z1967 7),Z2681⟩,⟨⟨(R u6 Z648 6),Z3931,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1424 u90 90),(R u42 Z2224 42),Z2835⟩,⟨⟨(R u26 Z847 26),Z4004,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1624,Z2371,(R u61 Z3129 61)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3352,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1035,Z4107,Z1035,Z1035⟩,Z1830,Z2583⟩,⟨⟨Z516,Z3749,Z516,Z516⟩,(R (R (R u26 (R Z1291 u25 25) 26) u58 58) u154 154),Z2005,Z2697⟩,⟨⟨(R u7 Z688 7),Z3950,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1483,Z2240,Z2855⟩,⟨⟨(R Z897 u90 90),Z4022,(R Z897 u90 90),(R Z897 u90 90)⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2395,(R (R Z3236 u59 59) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3276,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z935,Z4044,Z935,Z935⟩,Z1742,Z2427⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3441,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1089 70),Z4137,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1881,Z2647⟩,⟨⟨Z574,Z3898,Z574,Z574⟩,(R u26 Z1379 26),Z2062,(R u54 Z2764 54)⟩,⟨⟨Z752,Z3972,Z752,Z752⟩,(R Z1532 u90 90),(R (R Z2298 u41 41) u173 173),(R Z2908 u118 118)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3298,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z976 u148 148),Z4076,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1772,(R Z2460 u176 176)⟩,⟨⟨(R u42 Z425 42),Z3519,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u71 Z1146 71),Z4153,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1923 6),Z2663⟩,⟨⟨Z613,Z3919,Z613,Z613⟩,Z1406,(R (R (R Z2196 u41 41) u59 59) u171 171),Z2813⟩,⟨⟨Z787,Z3990,Z787,Z787⟩,Z1555,(R u42 Z2336 42),Z3096⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3315,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1000,Z4094,Z1000,Z1000⟩,Z1800,Z2481⟩,⟨⟨Z490,Z3642,Z490,Z490⟩,Z1198,(R u7 Z1977 7),Z2685⟩,⟨⟨(R u70 Z661 70),Z3935,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u61 Z1432 61),Z2228,Z2839⟩,⟨⟨(R u26 Z856 26),Z4008,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1628,Z2382,(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3373,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1043,Z4111,Z1043,Z1043⟩,Z1837,Z2613⟩,⟨⟨Z526,Z3810,Z526,Z526⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z2022,(R u61 (R u54 Z2702 54) 61)⟩,⟨⟨(R u7 Z697 7),Z3954,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u26 Z1488 26),Z2254,Z2859⟩,⟨⟨Z902,Z4026,Z902,Z902⟩,(R (R Z1687 u105 105) u113 113),Z2406,(R (R (R Z3260 u95 95) u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3265,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z911,Z4031,Z911,Z911⟩,(R u42 Z1701 42),Z2413⟩,⟨⟨(R u71 Z308 71),Z3382,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1055 u69 69),Z4126,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1847,(R (R (R Z2620 u49 49) u59 59) u179 179)⟩,⟨⟨(R Z550 u140 140),Z3825,(R Z550 u140 140),(R Z550 u140 140)⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),Z2038,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u71 Z717 71),Z3961,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1505,Z2259,(R u54 Z2875 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3281,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z947,Z4064,Z947,Z947⟩,Z1748,Z2433⟩,⟨⟨Z368,Z3470,Z368,Z368⟩,⟨(R Z1105 u118 118),Z4142,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1890,Z2652⟩,⟨⟨Z579,Z3904,Z579,Z579⟩,Z1385,(R (R (R u42 (R Z2138 u41 41) 42) u58 58) u170 170),(R u54 Z2770 54)⟩,⟨⟨Z766,Z3977,Z766,Z766⟩,Z1538,(R (R Z2323 u105 105) u125 125),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨Z162,Z3304,Z162,Z162⟩,⟨Z983,Z4082,Z983,Z983⟩,Z1778,Z2467⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3550,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨Z1163,Z4158,Z1163,Z1163⟩,(R u70 Z1940 70),Z2674⟩,⟨⟨Z625,Z3924,Z625,Z625⟩,Z1411,(R (R Z2217 u105 105) u123 123),Z2819⟩,⟨⟨(R u1 Z798 1),Z3997,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1590,Z2353,(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3320,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1005,Z4099,Z1005,Z1005⟩,(R Z1823 u164 164),Z2486⟩,⟨⟨Z503,Z3661,Z503,Z503⟩,Z1210,(R u71 Z1994 71),Z2690⟩,⟨⟨(R u70 Z673 70),Z3941,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R (R Z1476 u89 89) u95 95) u125 125),Z2233,Z2845⟩,⟨⟨Z872,Z4013,Z872,Z872⟩,(R Z1635 u95 95),Z2387,(R (R Z3208 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3269,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,Z4036,Z921,Z921⟩,(R u42 Z1710 42),Z2418⟩,⟨⟨(R u71 Z312 71),Z3388,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z4130,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1851,Z2639⟩,⟨⟨Z559,Z3867,Z559,Z559⟩,(R (R Z1372 u89 89) u123 123),Z2048,(R u54 Z2755 54)⟩,⟨⟨(R u71 Z730 71),Z3965,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1516,Z2269,Z2893⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3291,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z952,Z4069,Z952,Z952⟩,Z1754,Z2439⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3489,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨(R u7 Z1118 7),Z4146,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1901 u69 69),Z2656⟩,⟨⟨(R Z601 u5 5),Z3910,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1389 26),Z2170,(R u54 Z2778 54)⟩,⟨⟨Z772,Z3981,Z772,Z772⟩,Z1543,(R (R Z2327 u105 105) u125 125),(R u122 Z3089 122)⟩⟩,⟨⟨⟨Z188,Z3308,Z188,Z188⟩,⟨Z990,Z4086,Z990,Z990⟩,Z1786,Z2471⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3610,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨Z1181,Z4162,Z1181,Z1181⟩,(R Z1952 u118 118),Z2678⟩,⟨⟨(R u6 Z638 6),Z3928,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1421,(R Z2221 u123 123),Z2832⟩,⟨⟨(R u65 Z830 65),Z4001,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1610 u160 160),Z2363,(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3327,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1028 u5 5),Z4104,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1827,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨Z510,Z3690,Z510,Z510⟩,Z1215,(R u71 Z2002 71),Z2694⟩,⟨⟨(R u70 Z679 70),Z3945,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R (R Z1480 u89 89) u95 95) u125 125),(R u42 Z2237 42),Z2850⟩,⟨⟨(R Z892 u90 90),Z4018,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1639,Z2392,(R u61 Z3226 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3273,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z929,Z4041,Z929,Z929⟩,Z1725,Z2422⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3425,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4134,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R Z1876 u5 5),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z563,Z3872,Z563,Z563⟩,(R u26 Z1376 26),Z2059,(R u54 Z2759 54)⟩,⟨⟨Z746,Z3969,Z746,Z746⟩,(R Z1528 u90 90),(R Z2275 u106 106),Z2905⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3295,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z973 u148 148),Z4073,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1763,(R Z2457 u176 176)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3501,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1130 7),Z4150,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1918 6),Z2660⟩,⟨⟨Z609,Z3914,Z609,Z609⟩,Z1393,(R (R (R Z2193 u41 41) u59 59) u171 171),Z2809⟩,⟨⟨Z781,Z3987,Z781,Z781⟩,Z1547,Z2332,(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3312,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z996,Z4090,Z996,Z996⟩,Z1797,Z2478⟩,⟨⟨Z480,Z3633,Z480,Z480⟩,⟨Z1191,Z4166,Z1191,Z1191⟩,(R u7 Z1968 7),Z2682⟩,⟨⟨(R u6 Z650 6),Z3932,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1425 u90 90),(R u42 Z2225 42),Z2836⟩,⟨⟨Z849,Z4005,Z849,Z849⟩,Z1625,(R Z2377 u106 106),Z3158⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3353,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1037,Z4108,Z1037,Z1037⟩,Z1831,(R u122 Z2587 122)⟩,⟨⟨Z519,Z3750,Z519,Z519⟩,(R (R (R u26 (R Z1292 u25 25) 26) u58 58) u154 154),Z2011,Z2698⟩,⟨⟨(R u7 Z691 7),Z3951,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1485,Z2241,Z2856⟩,⟨⟨Z898,Z4023,Z898,Z898⟩,(R u65 Z1670 65),Z2399,Z3245⟩⟩⟩,⟨⟨⟨⟨Z35,Z3277,Z35,Z35⟩,⟨Z937,Z4045,Z937,Z937⟩,(R Z1743 u106 106),Z2429⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3443,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1091 70),Z4138,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1883,Z2648⟩,⟨⟨Z575,Z3900,Z575,Z575⟩,Z1380,Z2063,(R u54 Z2765 54)⟩,⟨⟨Z755,Z3973,Z755,Z755⟩,(R Z1533 u90 90),Z2304,(R Z2909 u118 118)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3299,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z977 u148 148),Z4077,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1773,(R Z2461 u176 176)⟩,⟨⟨(R u42 Z428 42),Z3521,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u71 Z1148 71),Z4154,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u54 (R u6 Z1924 6) 54),Z2664⟩,⟨⟨Z616,Z3920,Z616,Z616⟩,Z1407,Z2201,Z2814⟩,⟨⟨Z789,Z3991,Z789,Z789⟩,Z1558,(R u42 Z2340 42),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3316,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1001,Z4095,Z1001,Z1001⟩,Z1801,Z2482⟩,⟨⟨Z493,Z3644,Z493,Z493⟩,Z1200,(R u7 Z1978 7),Z2686⟩,⟨⟨(R u70 Z664 70),Z3936,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u61 Z1437 61),Z2229,Z2840⟩,⟨⟨Z858,Z4009,Z858,Z858⟩,Z1629,Z2383,(R u122 Z3196 122)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3375,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,Z4112,Z1045,Z1045⟩,Z1839,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨Z527,Z3811,Z527,Z527⟩,Z1322,Z2025,(R u61 Z2715 61)⟩,⟨⟨(R u7 Z703 7),Z3955,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u26 Z1492 26),Z2255,(R u54 Z2862 54)⟩,⟨⟨Z903,Z4027,Z903,Z903⟩,Z1693,Z2409,(R (R Z3261 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3266,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z913,Z4033,Z913,Z913⟩,(R u42 Z1704 42),Z2414⟩,⟨⟨(R u71 Z309 71),Z3384,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1056 u69 69),Z4127,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1848,Z2626⟩,⟨⟨(R Z551 u140 140),Z3854,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1356,Z2042,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨(R u71 Z721 71),Z3962,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1509,Z2266,(R Z2884 u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3282,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z949,Z4065,Z949,Z949⟩,Z1749,Z2434⟩,⟨⟨(R u1 Z370 1),Z3471,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1110,Z4143,Z1110,Z1110⟩,Z1892,Z2653⟩,⟨⟨Z580,Z3905,Z580,Z580⟩,(R u26 Z1386 26),(R (R (R u42 (R Z2140 u41 41) 42) u58 58) u170 170),(R u54 Z2771 54)⟩,⟨⟨Z768,Z3978,Z768,Z768⟩,Z1539,(R Z2324 u105 105),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨Z163,Z3305,Z163,Z163⟩,⟨Z984,Z4083,Z984,Z984⟩,Z1780,Z2468⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3602,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨Z1172,Z4159,Z1172,Z1172⟩,(R u70 Z1944 70),Z2675⟩,⟨⟨(R Z627 u69 69),Z3925,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1418,(R Z2218 u105 105),Z2823⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3998,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1595,Z2357,(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3321,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1011,Z4100,Z1011,Z1011⟩,(R Z1824 u164 164),Z2487⟩,⟨⟨Z504,Z3663,Z504,Z504⟩,Z1212,(R u71 Z1997 71),Z2691⟩,⟨⟨(R u70 Z674 70),Z3942,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R (R Z1477 u89 89) u95 95) u125 125),(R u42 Z2234 42),Z2846⟩,⟨⟨Z875,Z4014,Z875,Z875⟩,(R Z1636 u95 95),Z2388,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3270,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z925,Z4038,Z925,Z925⟩,Z1716,Z2419⟩,⟨⟨(R u71 Z313 71),Z3390,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),Z4131,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1852,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z560,Z3868,Z560,Z560⟩,(R (R Z1373 u95 95) u123 123),Z2049,(R u54 Z2756 54)⟩,⟨⟨(R Z735 u95 95),Z3966,(R Z735 u95 95),(R Z735 u95 95)⟩,Z1517,(R Z2270 u106 106),Z2894⟩⟩,⟨⟨⟨Z88,Z3292,Z88,Z88⟩,⟨Z957,Z4070,Z957,Z957⟩,Z1757,Z2444⟩,⟨⟨(R u65 Z396 65),Z3491,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1120 7),Z4147,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1905,Z2657⟩,⟨⟨(R Z602 u5 5),Z3911,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u26 Z1390 26),Z2188,Z2806⟩,⟨⟨Z775,Z3982,Z775,Z775⟩,Z1544,(R (R Z2328 u105 105) u125 125),(R u122 Z3090 122)⟩⟩,⟨⟨⟨Z189,Z3309,Z189,Z189⟩,⟨Z992,Z4087,Z992,Z992⟩,Z1789,Z2473⟩,⟨⟨Z474,Z3611,Z474,Z474⟩,⟨Z1184,Z4163,Z1184,Z1184⟩,Z1958,Z2679⟩,⟨⟨(R u6 Z644 6),Z3929,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1422 u90 90),(R (R Z2222 u105 105) u123 123),Z2833⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4002,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1612 u160 160),Z2365,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3328,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1032,Z4105,Z1032,Z1032⟩,Z1828,(R u122 Z2581 122)⟩,⟨⟨Z512,Z3696,Z512,Z512⟩,(R u26 Z1283 26),(R u71 Z2003 71),Z2695⟩,⟨⟨Z682,Z3946,Z682,Z682⟩,Z1481,(R u42 Z2238 42),Z2853⟩,⟨⟨(R Z895 u90 90),Z4019,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1640,Z2393,(R u61 Z3227 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3274,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z931,Z4042,Z931,Z931⟩,Z1731,Z2424⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3427,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4135,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1879,(R Z2645 u123 123)⟩,⟨⟨Z569,Z3896,Z569,Z569⟩,(R u26 Z1377 26),Z2060,(R u54 Z2760 54)⟩,⟨⟨Z749,Z3970,Z749,Z749⟩,(R Z1529 u90 90),Z2276,(R Z2906 u118 118)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3296,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z974 u148 148),Z4074,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1768,(R Z2458 u176 176)⟩,⟨⟨Z421,Z3505,Z421,Z421⟩,⟨(R u71 Z1139 71),Z4151,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1920 6),Z2661⟩,⟨⟨Z610,Z3915,Z610,Z610⟩,Z1394,(R (R (R Z2194 u41 41) u59 59) u171 171),Z2811⟩,⟨⟨Z784,Z3988,Z784,Z784⟩,Z1552,(R u42 Z2334 42),(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3313,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z998,Z4092,Z998,Z998⟩,Z1798,Z2479⟩,⟨⟨Z481,Z3635,Z481,Z481⟩,⟨Z1194,Z4167,Z1194,Z1194⟩,(R u7 Z1971 7),Z2683⟩,⟨⟨(R u6 Z651 6),Z3933,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1427 u90 90),(R u42 Z2226 42),Z2837⟩,⟨⟨(R u26 Z850 26),Z4006,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1626,(R Z2380 u106 106),(R u61 (R u54 Z3166 54) 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3355,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1039,Z4109,Z1039,Z1039⟩,Z1832,(R (R Z2590 u113 113) u118 118)⟩,⟨⟨Z521,Z3756,Z521,Z521⟩,(R (R (R u26 (R Z1293 u25 25) 26) u58 58) u154 154),Z2016,Z2699⟩,⟨⟨(R u7 Z694 7),Z3952,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u26 Z1486 26),Z2242,Z2857⟩,⟨⟨Z899,Z4024,Z899,Z899⟩,(R u65 Z1673 65),Z2401,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3278,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z939,Z4046,Z939,Z939⟩,(R Z1744 u106 106),Z2430⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3445,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),Z4139,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1884,Z2649⟩,⟨⟨Z576,Z3901,Z576,Z576⟩,Z1381,(R u42 Z2128 42),(R u54 Z2766 54)⟩,⟨⟨Z758,Z3974,Z758,Z758⟩,Z1535,Z2306,Z2910⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3300,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z979,Z4078,Z979,Z979⟩,Z1774,Z2462⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3524,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u71 Z1152 71),Z4155,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u54 (R u6 Z1925 6) 54),Z2665⟩,⟨⟨Z618,Z3921,Z618,Z618⟩,Z1408,Z2203,Z2815⟩,⟨⟨Z790,Z3992,Z790,Z790⟩,Z1560,(R u42 Z2341 42),(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3317,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1002,Z4096,Z1002,Z1002⟩,Z1804,Z2483⟩,⟨⟨Z495,Z3645,Z495,Z495⟩,Z1202,(R u71 Z1988 71),Z2687⟩,⟨⟨(R u70 Z667 70),Z3937,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u61 Z1443 61),Z2230,Z2841⟩,⟨⟨(R u26 Z860 26),Z4010,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1631,Z2384,(R u122 Z3197 122)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3376,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1048,Z4123,Z1048,Z1048⟩,Z1841,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨Z528,Z3816,Z528,Z528⟩,Z1339,Z2028,Z2742⟩,⟨⟨(R u7 Z704 7),Z3956,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u26 Z1493 26),Z2256,(R u54 Z2863 54)⟩,⟨⟨Z905,Z4028,Z905,Z905⟩,(R u42 Z1695 42),Z2410,(R (R Z3262 u95 95) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
