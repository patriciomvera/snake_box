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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 100616656707747) (lf 126457259802696) (lf 100616656707747) (lf 100616656707747)) (lf 47834057990211) (lf 4722803383716721393744)) (node (node (lf 1695889) (lf 3342673) (lf 1695889) (lf 1695889)) (lf 12684992677) (lf 6241787981) (lf 136904835916005)) (node (node (lf 48930482233367) (lf 12214919222) (lf 48930482233367) (lf 48930482233367)) (lf 4362543145) (lf 48384350666774) (lf 110620845065368920025317422)) (node (node (lf 1302683) (lf 117657945423896) (lf 1302683) (lf 1302683)) (lf 17114341535) (lf 68725987057755) (lf 876603))) (node (node (node (lf 172037) (lf 3326221) (lf 172037) (lf 172037)) (node (lf 2066251531580122365960) (lf 125358956118106) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 127008023109831) (lf 8302034753247350751392)) (node (node (lf 1712273) (lf 3219847) (lf 1712273) (lf 1712273)) (lf 1958063) (lf 5302214727) (lf 132506789159081)) (node (node (lf 7969822190145161560200) (lf 15436144742) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288604825) (lf 53332287348809) (lf 140203773452495)) (node (node (lf 123705863954585) (lf 123156577386536) (lf 123705863954585) (lf 123705863954585)) (lf 576496490458316832) (lf 139103322218653) (lf 17114718431))) (node (node (node (lf 1122313) (lf 3211553) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123400) (lf 131956697071716) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 119311039013063) (lf 60480119693350)) (node (node (lf 237589) (lf 12885426181) (lf 237589) (lf 237589)) (lf 132504104607913) (lf 62127843434569) (lf 8389533803)) (node (node (lf 837756402579759250) (lf 12215001142) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362575931) (lf 123709622509769) (lf 132507192074449)) (node (node (lf 93469629776035) (lf 128655075131446) (lf 93469629776035) (lf 93469629776035)) (lf 9445602263833815416992) (lf 52232909938719) (lf 70926889525345))) (node (node (node (lf 1679505) (lf 3277117) (lf 1679505) (lf 1679505)) (node (lf 837765199746654370) (lf 138555109113976) (lf 837765199746654370) (lf 837765199746654370)) (lf 12175328519692063703115) (lf 66528037642343)) (node (node (lf 100615582834835) (lf 16107044869) (lf 100615582834835) (lf 100615582834835)) (lf 30790016876566) (lf 8855378520966094717072) (lf 13429788190295175299116)) (node (node (lf 14832378013) (lf 15436226662) (lf 14832378013) (lf 14832378013)) (lf 139100906021021) (lf 6376104027) (lf 2039929)) (node (node (lf 1026915284114751620) (lf 139650460008506) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6778626117) (lf 122610245099679) (lf 141304358772929)))) (node (node (node (node (lf 1204357) (lf 3260675) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 138551887888456) (lf 127005875314855) (lf 127005875314855)) (lf 98530627489893313900199942) (lf 4722803382616941264928)) (node (node (lf 1433759) (lf 3318163) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 761933) (lf 132506789404873)) (node (node (lf 101715631349911) (lf 12886007872) (lf 101715631349911) (lf 101715631349911)) (lf 8120639529) (lf 122609976533143) (lf 132507192090831)) (node (node (lf 1826975) (lf 126454038577176) (lf 1826975) (lf 1826975)) (lf 17114292399) (lf 6510321741) (lf 1024093))) (node (node (node (lf 1220741) (lf 3260687) (lf 1220741) (lf 1220741)) (node (lf 3837174995301750325256) (lf 136354072559706) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 8486466157489704943750) (lf 9445746396616225063072)) (node (node (lf 1812127763) (lf 1106053) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 14027448523) (lf 9150634525732254580904)) (node (node (lf 10404224882845128286226) (lf 16107233392) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1116998273120780456) (lf 48934106505241) (lf 8855513644349823500462)) (node (node (lf 123708011454621) (lf 131952670539816) (lf 123708011454621) (lf 123708011454621)) (lf 12953559225) (lf 1826911) (lf 70927023841393))) (node (node (node (lf 79791760605864921497911300) (lf 3227941) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831861283) (lf 128658296356966) (lf 58827831861283) (lf 58827831861283)) (lf 128107668906181) (lf 131407143297191)) (node (node (lf 1237015) (lf 14362001413) (lf 1237015) (lf 1237015)) (lf 8855301943827497287824) (lf 62128917192777) (lf 7181475917)) (node (node (lf 2214830101) (lf 12886089792) (lf 2214830101) (lf 2214830101)) (lf 4094124077) (lf 119311441666201) (lf 141303419314353)) (node (node (lf 3020202019) (lf 139650191573046) (lf 3020202019) (lf 3020202019)) (lf 13356277955) (lf 105785658228184424664121374) (lf 70926621089857))) (node (node (node (lf 1679517) (lf 3342661) (lf 1679517) (lf 1679517)) (lf 3288703019) (lf 120410282221763) (lf 66527500754985)) (node (node (lf 118209782161559) (lf 16912449541) (lf 118209782161559) (lf 118209782161559)) (lf 12282290327) (lf 6241853509) (lf 62129856929871)) (node (node (lf 8117414157133615939732) (lf 16107315312) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1135012671898730668) (lf 122610379350219) (lf 16712016089)) (node (node (lf 30239321546787) (lf 123158187999296) (lf 30239321546787) (lf 30239321546787)) (lf 125907840311491) (lf 140202699579551) (lf 141304224686273)))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 125358687682646) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 118210990497987) (lf 123710025113761)) (node (node (lf 1187857) (lf 3342701) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 14027432133) (lf 128108608430249)) (node (node (lf 119309428007061) (lf 14362402902) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023577) (lf 118761685827734) (lf 132507192058031)) (node (node (lf 53330676293663) (lf 138548666662936) (lf 53330676293663) (lf 53330676293663)) (lf 864793395251757214) (lf 8389369885) (lf 16980353213))) (node (node (node (lf 73735) (lf 3211543) (lf 73735) (lf 73735)) (node (lf 128105521160359) (lf 126458870415456) (lf 128105521160359) (lf 128105521160359)) (lf 48933703852103) (lf 15638241477)) (node (node (lf 10403111059) (lf 10200743941) (lf 10403111059) (lf 10403111059)) (lf 97318524526761) (lf 13893198023) (lf 7449960491)) (node (node (lf 120407194837147) (lf 16912539772) (lf 120407194837147) (lf 120407194837147)) (lf 4094124075) (lf 6510288921) (lf 1974385)) (node (node (lf 8265006124671624741008) (lf 102266795671606) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 17248559289) (lf 53332690034719) (lf 70927023808609))) (node (node (node (lf 7379454313395251101828) (lf 3309863) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129204361732267) (lf 139653412798566) (lf 129204361732267) (lf 129204361732267)) (lf 7969930299079227113608) (lf 127558852591782)) (node (node (lf 47830836387863) (lf 15033171973) (lf 47830836387863) (lf 47830836387863)) (lf 4026990612) (lf 123709085573321) (lf 7584129101)) (node (node (lf 6241361941) (lf 14362484822) (lf 6241361941) (lf 6241361941)) (lf 4362575901) (lf 136904298930329) (lf 1085498367650955440)) (node (node (lf 6778331173) (lf 119859250413626) (lf 6778331173) (lf 6778331173)) (lf 1613893) (lf 123710025195679) (lf 141304359002353))) (node (node (node (lf 385041) (lf 3260743) (lf 385041) (lf 385041)) (lf 4094009381) (lf 129206509461699) (lf 62129454227497)) (node (node (lf 6715326495144419672198) (lf 1187847) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3825655849) (lf 6174736404) (lf 62129856897071)) (node (node (lf 6375612447) (lf 16912621692) (lf 6375612447) (lf 6375612447)) (lf 12953542839) (lf 122060556427466) (lf 1040509)) (node (node (lf 56628540153895) (lf 131954281152576) (lf 56628540153895) (lf 56628540153895)) (lf 1026932878448541828) (lf 9371954918371161129118) (lf 141303956119745)))) (node (node (node (node (lf 1597603) (lf 3195149) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 136353804124246) (lf 1384489) (lf 1384489)) (lf 127008023060679) (lf 123709622460577)) (node (node (lf 663569) (lf 3252619) (lf 663569) (lf 663569)) (lf 1433771) (lf 1695823) (lf 136904835899593)) (node (node (lf 7969714099905612644488) (lf 15033491552) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184567) (lf 6510288983) (lf 131407411994831)) (node (node (lf 87045020344130017658339344) (lf 105564391079976) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1581121) (lf 123709890977949) (lf 8523735135))) (node (node (node (lf 1122439) (lf 3162395) (lf 1122439) (lf 1122439)) (node (lf 6789194545579406164104) (lf 138553498501216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 3837319128084159971336) (lf 127558718357668)) (node (node (lf 1946329107) (lf 12214255621) (lf 1946329107) (lf 1946329107)) (lf 132504104607919) (lf 16040714439) (lf 130857655943338)) (node (node (lf 102815008776339) (lf 10201735192) (lf 102815008776339) (lf 102815008776339)) (lf 103916399583387) (lf 66526963769417) (lf 8657969233)) (node (node (lf 23092294615075) (lf 119858981978166) (lf 23092294615075) (lf 23092294615075)) (lf 106115557171377) (lf 69825498701903) (lf 70927023611969))) (node (node (node (lf 630829) (lf 3178801) (lf 630829) (lf 630829)) (node (lf 102816082649251) (lf 139653681234026) (lf 102816082649251) (lf 102816082649251)) (lf 8560262142083443753096) (lf 62129454243941)) (node (node (lf 47832447049751) (lf 15435874309) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 132505178579145) (lf 8389435469)) (node (node (lf 12684861595) (lf 15033573472) (lf 12684861595) (lf 12684861595)) (lf 106115557187757) (lf 1117015867454570648) (lf 2072825)) (node (node (lf 125905424130211) (lf 128655343566906) (lf 125905424130211) (lf 125905424130211)) (lf 6778560579) (lf 140202833862863) (lf 141304358969569))) (node (node (node (lf 647215) (lf 3293515) (lf 647215) (lf 647215)) (lf 11611234469) (lf 1053955576194228418) (lf 66528037642313)) (node (node (lf 18143619768341) (lf 10201653272) (lf 18143619768341) (lf 18143619768341)) (lf 35737953558553) (lf 52232641372183) (lf 61030076833871)) (node (node (lf 10805829783) (lf 100065759117336) (lf 10805829783) (lf 10805829783)) (lf 12953510063) (lf 120960977551514) (lf 1040491)) (node (node (lf 56628540203047) (lf 117661166649416) (lf 56628540203047) (lf 56628540203047)) (lf 56629748359235) (lf 53332690051153) (lf 9482770506746634698944))))) (node (node (node (node (node (lf 548883) (lf 3195139) (lf 548883) (lf 548883)) (node (lf 127004935774371) (lf 128656283091016) (lf 127004935774371) (lf 127004935774371)) (lf 56630151012419) (lf 4722803383716721393696)) (node (node (lf 1302663) (lf 3277149) (lf 1302663) (lf 1302663)) (lf 846773498580123812) (lf 663629) (lf 128108608659657)) (node (node (lf 3246879176145877778452) (lf 12482723847) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 4362543129) (lf 423386749323493398) (lf 110621361574202983892762670)) (node (node (lf 14966579355) (lf 119856968712216) (lf 14966579355) (lf 14966579355)) (lf 12550856879) (lf 6241869901) (lf 745531))) (node (node (node (lf 303109) (lf 3162383) (lf 303109) (lf 303109)) (node (lf 3837174995301750325284) (lf 126458467762266) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 7896134315035445444742) (lf 9445746397716005191840)) (node (node (lf 1204243) (lf 3309947) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 6375989319) (lf 136904835670185)) (node (node (lf 1269787) (lf 15704342535) (lf 1269787) (lf 1269787)) (lf 136902151184553) (lf 66526963769431) (lf 140203773452463)) (node (node (lf 123708011454623) (lf 125355600674856) (lf 123708011454623) (lf 123708011454623)) (lf 576496490458251296) (lf 1008927827197264028) (lf 140754603065566))) (node (node (node (lf 40134926082057) (lf 3244321) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 136354743648356) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 128107132035271) (lf 57181517430822)) (node (node (lf 86321931657363) (lf 12885991488) (lf 86321931657363) (lf 86321931657363)) (lf 7084346957107568115856) (lf 62128917192783) (lf 7584178253)) (node (node (lf 981871590655615122) (lf 12482723857) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026797) (lf 136904298930391) (lf 132507192074417)) (node (node (lf 1351717) (lf 131953610063926) (lf 1351717) (lf 1351717)) (lf 1597507) (lf 69825364418639) (lf 70926889525313))) (node (node (node (lf 1286277) (lf 3309885) (lf 1286277) (lf 1286277)) (node (lf 1053937981860438178) (lf 139654620758136) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 113813212455107) (lf 62129454243913)) (node (node (lf 118207768879251) (lf 16107217008) (lf 118207768879251) (lf 118207768879251)) (lf 12416639143) (lf 8855446076609906966672) (lf 1957999)) (node (node (lf 12684861589) (lf 15704342545) (lf 12684861589) (lf 12684861589)) (lf 139101174472877) (lf 6241869899) (lf 17249018089)) (node (node (lf 1026915284316102788) (lf 109964048269376) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 97926681079912863791333380) (lf 140202699612367) (lf 141304224751841)))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 139651399532616) (lf 127005338427555) (lf 127005338427555)) (lf 98531217785703672605851654) (lf 123710025212121)) (node (node (lf 1695903) (lf 3342687) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 14027432139) (lf 132506789404841)) (node (node (lf 119307817394327) (lf 13422362631) (lf 119307817394327) (lf 119307817394327)) (lf 8120639513) (lf 122060287959238) (lf 132507192090799)) (node (node (lf 1318945) (lf 128653061865496) (lf 1318945) (lf 1318945)) (lf 17114292383) (lf 8389402717) (lf 1024061))) (node (node (node (lf 1351813) (lf 3293455) (lf 1351813) (lf 1351813)) (node (lf 3837174995301750308872) (lf 138553095848026) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 1646665) (lf 1876069)) (node (node (lf 14295127719955) (lf 1187845) (lf 14295127719955) (lf 14295127719955)) (lf 62126769446953) (lf 14027448519) (lf 9150666052578913616040)) (node (node (lf 10404368998033204142098) (lf 16643981319) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1116998273120780440) (lf 66526426882073) (lf 9372026984762365821102)) (node (node (lf 123708011454617) (lf 136350717116456) (lf 123708011454617) (lf 123708011454617)) (lf 12953559217) (lf 53332690034775) (lf 70927023841377))) (node (node (node (lf 110512261243017) (lf 3162407) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994736874783114616866) (lf 131956831289446) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 128106595131529) (lf 130857454854342)) (node (node (lf 30238247673875) (lf 14362386518) (lf 30238247673875) (lf 30238247673875)) (lf 3825508373) (lf 101553310987325458780586000) (lf 7181475885)) (node (node (lf 4093911069) (lf 13422362641) (lf 4093911069) (lf 4093911069)) (lf 4094124061) (lf 136903762043033) (lf 141303419117745)) (node (node (lf 6778298403) (lf 105565599039546) (lf 6778298403) (lf 6778298403)) (lf 13624713411) (lf 123710025195735) (lf 70926620958785))) (node (node (node (lf 1679533) (lf 3162439) (lf 1679533) (lf 1679533)) (lf 3020251173) (lf 129206375243971) (lf 57731273269289)) (node (node (lf 118208171532435) (lf 16912523388) (lf 118208171532435) (lf 118208171532435)) (lf 101167352037526) (lf 5973254165) (lf 62129856929839)) (node (node (lf 1302559) (lf 16643981329) (lf 1302559) (lf 1302559)) (lf 1135012671898730652) (lf 122610379350171) (lf 16711884985)) (node (node (lf 56627600613411) (lf 125357211287616) (lf 56627600613411) (lf 56627600613411)) (lf 125907840344261) (lf 9371954918371161194702) (lf 141304224555201)))) (node (node (node (node (lf 1597575) (lf 3227913) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 126458199326806) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127007083520195) (lf 141302345490593)) (node (node (lf 139273) (lf 3285391) (lf 139273) (lf 139273)) (lf 1450159) (lf 14832771277) (lf 136905372803301)) (node (node (lf 101715631349897) (lf 14630469639) (lf 101715631349897) (lf 101715631349897)) (lf 66524279021593) (lf 999917878962077846) (lf 140203907735759)) (node (node (lf 53328528777241) (lf 139648178307096) (lf 53328528777241) (lf 53328528777241)) (lf 1144019870952046750) (lf 105181121531399715726917660) (lf 140754468700348))) (node (node (node (lf 188423) (lf 3227927) (lf 188423) (lf 188423)) (node (lf 128104984289445) (lf 128657893703776) (lf 128104984289445) (lf 128104984289445)) (lf 3837319128084159971396) (lf 15638241445)) (node (node (lf 84672462880915) (lf 10201636888) (lf 84672462880915) (lf 84672462880915)) (lf 106114751783085) (lf 14966972619) (lf 131407411765419)) (node (node (lf 102814874558611) (lf 17046683655) (lf 102814874558611) (lf 102814874558611)) (lf 32989308600346) (lf 8120901705) (lf 7584211025)) (node (node (lf 1335331) (lf 105565330604086) (lf 1335331) (lf 1335331)) (lf 12953460897) (lf 53332690001999) (lf 70927023808577))) (node (node (node (lf 237585) (lf 3162411) (lf 237585) (lf 237585)) (node (lf 102815948431523) (lf 131957099724906) (lf 102815948431523) (lf 102815948431523)) (lf 8560226109437932765320) (lf 1071984270166769830)) (node (node (lf 47832447000599) (lf 15033475168) (lf 47832447000599) (lf 47832447000599)) (lf 3758391316) (lf 132505178595529) (lf 7584129069)) (node (node (lf 6241624093) (lf 14630469649) (lf 6241624093) (lf 6241624093)) (lf 8389140541) (lf 136903761928345) (lf 1153054011731607728)) (node (node (lf 6778363941) (lf 123157785346106) (lf 6778363941) (lf 6778363941)) (lf 4899512387) (lf 123710025162959) (lf 141304359002337))) (node (node (node (lf 647185) (lf 3342663) (lf 647185) (lf 647185)) (lf 368677) (lf 129207314800843) (lf 66527500738633)) (node (node (lf 7895918115861830975622) (lf 1105937) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3825655833) (lf 5906137108) (lf 69826572574799)) (node (node (lf 2080595991) (lf 17046683665) (lf 2080595991) (lf 2080595991)) (lf 12953542831) (lf 999920078253801626) (lf 1024107)) (node (node (lf 30239724199971) (lf 136352327729216) (lf 30239724199971) (lf 30239724199971)) (lf 1026932878649892996) (lf 9371954918370892693662) (lf 141303419248833)))) (node (node (node (node (lf 873787397950718084) (lf 3244301) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 138552827412566) (lf 26940786663461) (lf 26940786663461)) (lf 118211393151171) (lf 141302345441441)) (node (node (lf 1187977) (lf 3162491) (lf 1187977) (lf 1187977)) (lf 16040452267) (lf 5436465223) (lf 128108474212521)) (node (node (lf 7969822190145161576596) (lf 15301640199) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107875993) (lf 5973401673) (lf 131407411994799)) (node (node (lf 87046200935750735069642768) (lf 109962437656616) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738221944865) (lf 139103053766861) (lf 70377267904606))) (node (node (node (lf 1237127) (lf 3195163) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123428) (lf 139653010145376) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 3837319128084159954952) (lf 1892455)) (node (node (lf 172051) (lf 12214902838) (lf 172051) (lf 172051)) (lf 106114751766697) (lf 16040845519) (lf 15772237994)) (node (node (lf 120407194820755) (lf 11274616849) (lf 120407194820755) (lf 120407194820755)) (lf 12550758555) (lf 53332287234073) (lf 7583965233)) (node (node (lf 11208532131) (lf 123157516910646) (lf 11208532131) (lf 11208532131)) (lf 106115557105825) (lf 69825498701855) (lf 70926889590897))) (node (node (node (lf 9887797121271134814212) (lf 3211569) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361715875) (lf 136355548954736) (lf 129204361715875) (lf 129204361715875)) (lf 1663051) (lf 66527500755045)) (node (node (lf 84022336846697872777953286) (lf 15436128358) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3758546982) (lf 132506252353741) (lf 8389435437)) (node (node (lf 14832345243) (lf 15301640209) (lf 14832345243) (lf 14832345243)) (lf 106115557187741) (lf 1117012018962432152) (lf 2040037)) (node (node (lf 125905692598437) (lf 131953878499386) (lf 125905692598437) (lf 125905692598437)) (lf 5167980613) (lf 140202833862815) (lf 141304358969537))) (node (node (node (lf 9961593105864873607174) (lf 3342667) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12684992683) (lf 1679437) (lf 66528037642281)) (node (node (lf 13745439023113) (lf 11274616839) (lf 13745439023113) (lf 13745439023113)) (lf 66524816023607) (lf 51682952798278) (lf 61030076833839)) (node (node (lf 1319071) (lf 102264782405656) (lf 1319071) (lf 1319071)) (lf 12953510047) (lf 122060489179290) (lf 1040475)) (node (node (lf 88858040197222780681601030) (lf 119860189937736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 47834058006599) (lf 53332690051105) (lf 9482770504547611443392))))) (node (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 100617059377319) (lf 131954818023496) (lf 100617059377319) (lf 100617059377319)) (lf 56630687883331) (lf 4722803383716721328160)) (node (node (lf 1433735) (lf 3342685) (lf 1433735) (lf 1433735)) (lf 1433647) (lf 6241755205) (lf 128108608659625)) (node (node (lf 3246879172297385738248) (lf 12483354682) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 8120705081) (lf 51682885550102) (lf 132507192090855)) (node (node (lf 1302679) (lf 123155503644696) (lf 1302679) (lf 1302679)) (lf 12550856863) (lf 8389369947) (lf 13946306041454304903226))) (node (node (node (lf 565253) (lf 3211535) (lf 565253) (lf 565253)) (node (lf 3837138962656239321096) (lf 128657491050586) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 8486430125394151096454) (lf 9445746397716005126304)) (node (node (lf 1543675923) (lf 1105925) (lf 1543675923) (lf 1543675923)) (lf 62126769446959) (lf 7449731143) (lf 9150666052579048063176)) (node (node (lf 32437539397651) (lf 15704580202) (lf 32437539397651) (lf 32437539397651)) (lf 136902151184537) (lf 53332287348761) (lf 9372026984762366017742)) (node (node (lf 106113677893785) (lf 126455112319016) (lf 106113677893785) (lf 106113677893785)) (lf 576496490189815840) (lf 1135028616763637916) (lf 2105473))) (node (node (node (lf 79790579942186610048679940) (lf 3277089) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 138553766936676) (lf 1400875) (lf 1400875)) (lf 128107668906183) (lf 495453140528185382)) (node (node (lf 85771907383428) (lf 13422362629) (lf 85771907383428) (lf 85771907383428)) (lf 8855234388183685070992) (lf 53331750395977) (lf 7584178221)) (node (node (lf 1286173) (lf 12483436602) (lf 1286173) (lf 1286173)) (lf 35738222026781) (lf 123709622509721) (lf 141303419363537)) (node (node (lf 2751766563) (lf 136351656640566) (lf 2751766563) (lf 2751766563)) (lf 4765294659) (lf 69825364418591) (lf 70926889394241))) (node (node (node (lf 1417349) (lf 3350935) (lf 1417349) (lf 1417349)) (node (lf 1053944579064430763) (lf 139654889193596) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 120410416455883) (lf 62129454243881)) (node (node (lf 100615985504407) (lf 16643981317) (lf 100615985504407) (lf 100615985504407)) (lf 12416639127) (lf 8855446076609906933904) (lf 62129856929895)) (node (node (lf 14832345237) (lf 15704662122) (lf 14832345237) (lf 14832345237)) (lf 139101174472861) (lf 6241869851) (lf 17249018073)) (node (node (lf 1368103) (lf 117660629778496) (lf 1368103) (lf 1368103)) (lf 112713432342723) (lf 140202699612319) (lf 141304224751809)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 119861129461846) (lf 127005875298467) (lf 127005875298467)) (lf 98531217821735768159698950) (lf 141302345490649)) (node (node (lf 1695919) (lf 3178861) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 13758980293) (lf 136904835915977)) (node (node (lf 119307280507017) (lf 13422878792) (lf 119307280507017) (lf 119307280507017)) (lf 35737953443865) (lf 999917878962077846) (lf 140203907735783)) (node (node (lf 35736342749209) (lf 131951596797976) (lf 35736342749209) (lf 35736342749209)) (lf 17114259631) (lf 6510321693) (lf 8389369917))) (node (node (node (lf 1613957) (lf 3326223) (lf 1613957) (lf 1613957)) (node (lf 97318121824421) (lf 139652607492186) (lf 97318121824421) (lf 97318121824421)) (lf 44535120453701) (lf 6778560549)) (node (node (lf 10134659219) (lf 1089553) (lf 10134659219) (lf 10134659219)) (lf 91880723694654925561987088) (lf 14966989007) (lf 1925227)) (node (node (lf 10404369013426501156891) (lf 16644104312) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1116998273120665752) (lf 6510288969) (lf 9372026984762097385646)) (node (node (lf 7084274890716363292816) (lf 138549740404776) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12953559201) (lf 53332690034767) (lf 70927023841345))) (node (node (node (lf 6198790635083801870468) (lf 3211559) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994736881380318609451) (lf 136354877866086) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 128107668971721) (lf 130857454854310)) (node (node (lf 47830433718291) (lf 14630469637) (lf 47830433718291) (lf 47830433718291)) (lf 4093943829) (lf 101553901283135817486237712) (lf 8389484589)) (node (node (lf 6241394717) (lf 13422960712) (lf 6241394717) (lf 6241394717)) (lf 8389107771) (lf 136904298930377) (lf 1153054011731804368)) (node (node (lf 3020234789) (lf 109963645616186) (lf 3020234789) (lf 3020234789)) (lf 13624729795) (lf 123710025195727) (lf 70926084087873))) (node (node (node (lf 918828892453732484) (lf 3211591) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288703013) (lf 129207314784459) (lf 66528037642341)) (node (node (lf 118209782145171) (lf 17046683653) (lf 118209782145171) (lf 118209782145171)) (lf 1515577) (lf 6241689621) (lf 69826572574823)) (node (node (lf 2214846491) (lf 16644186232) (lf 2214846491) (lf 2214846491)) (lf 1135011022429847708) (lf 121510733373595) (lf 141303956185305)) (node (node (lf 30239724216359) (lf 126456722931776) (lf 30239724216359) (lf 30239724216359)) (lf 918844288368394372) (lf 8265145767599913156766) (lf 141303956250849)))) (node (node (node (node (lf 1335443) (lf 3260681) (lf 1335443) (lf 1335443)) (node (lf 8486322024707362447494) (lf 128657222615126) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 118211393167559) (lf 141302345474265)) (node (node (lf 270353) (lf 3309935) (lf 270353) (lf 270353)) (lf 16040468655) (lf 14832738501) (lf 132506789388489)) (node (node (lf 119309428072601) (lf 14630838362) (lf 119309428072601) (lf 119309428072601)) (lf 106115288719529) (lf 122060220711062) (lf 140203907735727)) (node (node (lf 53330676293661) (lf 100066832859176) (lf 53330676293661) (lf 53330676293661)) (lf 1144019870683611294) (lf 123709890977997) (lf 2089087))) (node (node (node (lf 319495) (lf 3277079) (lf 319495) (lf 319495)) (node (lf 128105521160357) (lf 131956428636256) (lf 128105521160357) (lf 128105521160357)) (lf 3246987285079943315464) (lf 128108474179749)) (node (node (lf 1220629) (lf 11274616837) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 16040714443) (lf 15973834954)) (node (node (lf 120407060603027) (lf 17046757502) (lf 120407060603027) (lf 120407060603027)) (lf 12685107371) (lf 5973286937) (lf 7584210993)) (node (node (lf 2617548835) (lf 109963377180726) (lf 2617548835) (lf 2617548835)) (lf 17248559281) (lf 69825498701911) (lf 70927023743073))) (node (node (node (lf 368657) (lf 3244331) (lf 368657) (lf 368657)) (node (lf 129204227498147) (lf 136355146301546) (lf 129204227498147) (lf 129204227498147)) (lf 8560262138234951729288) (lf 130857387475110)) (node (node (lf 30238650327059) (lf 15301640197) (lf 30238650327059) (lf 30238650327059)) (lf 4026826772) (lf 132506252353743) (lf 8389533773)) (node (node (lf 10805813403) (lf 14630920282) (lf 10805813403) (lf 10805813403)) (lf 68723839311917) (lf 1117015867454570696) (lf 9445818464106941382832)) (node (node (lf 88255274378863047984037892) (lf 125356808634426) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55530236715075) (lf 140202833862871) (lf 141304359002305))) (node (node (node (lf 385055) (lf 3162443) (lf 385055) (lf 385055)) (lf 499757) (lf 129207314768067) (lf 66527500738601)) (node (node (lf 7896026205551422750854) (lf 1187975) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8120639543) (lf 50583441014804) (lf 69826572574767)) (node (node (lf 6375596055) (lf 17046839422) (lf 6375596055) (lf 6375596055)) (lf 12953542815) (lf 122060556427418) (lf 1024091)) (node (node (lf 56628003266595) (lf 138551351017536) (lf 56628003266595) (lf 56628003266595)) (lf 1630279) (lf 9371950412022486253726) (lf 9482770506747171700960)))) (node (node (node (node (lf 1089541) (lf 3260685) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 139652339056726) (lf 26940786663433) (lf 26940786663433)) (lf 127007486173379) (lf 141302345375905)) (node (node (lf 1319057) (lf 3187075) (lf 1319057) (lf 1319057)) (lf 1433767) (lf 6376005711) (lf 136905372803273)) (node (node (lf 7969822186296669536392) (lf 15301927012) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297257) (lf 8120901719) (lf 140203773485263)) (node (node (lf 123705863954589) (lf 117659019165736) (lf 123705863954589) (lf 123705863954589)) (lf 292766964886405152) (lf 139103053766813) (lf 17249067247))) (node (node (node (lf 1368199) (lf 3277083) (lf 1368199) (lf 1368199)) (node (lf 8560081976655523119240) (lf 126459138850916) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 114912455614661) (lf 61029808136231)) (node (node (lf 1946361877) (lf 12482723845) (lf 1946361877) (lf 1946361877)) (lf 132503030833321) (lf 8781650092566125297862) (lf 130857655943338)) (node (node (lf 120409073901723) (lf 11275477032) (lf 120409073901723) (lf 120409073901723)) (lf 103366643761306) (lf 66526963769369) (lf 4722875450107657584688)) (node (node (lf 11476967587) (lf 125356540198966) (lf 11476967587) (lf 11476967587)) (lf 141300197728417) (lf 52232909938767) (lf 70926889590881))) (node (node (node (lf 1286289) (lf 3260721) (lf 1286289) (lf 1286289)) (node (lf 129205167055019) (lf 138554572243056) (lf 129205167055019) (lf 129205167055019)) (lf 50033081278531) (lf 57731273498697)) (node (node (lf 84023517438318590189256710) (lf 15704342533) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3758546966) (lf 132506252353737) (lf 13429734147099646853164)) (node (node (lf 10805813397) (lf 15302008932) (lf 10805813397) (lf 10805813397)) (lf 139101174472891) (lf 1117015867454455960) (lf 2072805)) (node (node (lf 774711505958748292) (lf 136351925076026) (lf 774711505958748292) (lf 774711505958748292)) (lf 55530505183301) (lf 122610245099727) (lf 141304358904033))) (node (node (node (lf 1302673) (lf 3178833) (lf 1302673) (lf 1302673)) (lf 11879686309) (lf 5436448843) (lf 66527500509225)) (node (node (lf 31337759301653) (lf 11275395112) (lf 31337759301653) (lf 31337759301653)) (lf 66524279136297) (lf 423386749323493398) (lf 69826438291535)) (node (node (lf 14966595743) (lf 105563317338136) (lf 14966595743) (lf 14966595743)) (lf 17114341559) (lf 1810525) (lf 1040443)) (node (node (lf 88859811084653856798556166) (lf 123158724870216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56630151028807) (lf 53332689952801) (lf 9482761497348356702400))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227907) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338443943) (lf 136352864600136) (lf 127005338443943) (lf 127005338443943)) (lf 56630687948871) (lf 4722803383716452892704)) (node (node (lf 1695879) (lf 3162463) (lf 1695879) (lf 1695879)) (lf 3288719403) (lf 630853) (lf 136905372803303)) (node (node (lf 3246879176145877762056) (lf 12885426183) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 3825541145) (lf 122610110881991) (lf 140203907735787)) (node (node (lf 14966579351) (lf 125354526933016) (lf 14966579351) (lf 14966579351)) (lf 17114292407) (lf 6241869853) (lf 2072701))) (node (node (node (lf 1122437) (lf 3244303) (lf 1122437) (lf 1122437)) (node (lf 3837174991453258285064) (lf 131956025983066) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 8486466157489772093574) (lf 9445746397715736690848)) (node (node (lf 1812111379) (lf 1089543) (lf 1812111379) (lf 1812111379)) (lf 35737416605737) (lf 7449862223) (lf 9150666052579048063144)) (node (node (lf 50029725442067) (lf 16107044871) (lf 50029725442067) (lf 50029725442067)) (lf 136901614182553) (lf 66526426882121) (lf 9372026984762366017710)) (node (node (lf 123705863938201) (lf 128654135607336) (lf 123705863938201) (lf 123705863938201)) (lf 4722659249834531618848) (lf 1135030266232406172) (lf 70927023841401))) (node (node (node (lf 79791760533807327459983364) (lf 3195173) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 25841543503907) (lf 139653278580836) (lf 25841543503907) (lf 25841543503907)) (lf 128107132035269) (lf 131407277777095)) (node (node (lf 85772108734596) (lf 13422862408) (lf 85772108734596) (lf 85772108734596)) (lf 8855301943827497320592) (lf 62128917192781) (lf 8389484645)) (node (node (lf 1946378261) (lf 12885426193) (lf 1946378261) (lf 1946378261)) (lf 68723839311931) (lf 136903762043081) (lf 141303419314385)) (node (node (lf 55528088969251) (lf 138550679928886) (lf 55528088969251) (lf 55528088969251)) (lf 40686628405315) (lf 105784551419033653416149022) (lf 70926621089889))) (node (node (node (lf 1417373) (lf 3178821) (lf 1417373) (lf 1417373)) (lf 1417261) (lf 129206509478091) (lf 66527500755017)) (node (node (lf 118208171548823) (lf 16644087928) (lf 118208171548823) (lf 118208171548823)) (lf 101717107859607) (lf 8855446076609772716176) (lf 69826572574827)) (node (node (lf 14832607389) (lf 16107044881) (lf 14832607389) (lf 14832607389)) (lf 864795044787617948) (lf 423388948615217178) (lf 17249018041)) (node (node (lf 25841275035683) (lf 119859653066816) (lf 25841275035683) (lf 25841275035683)) (lf 125907571876035) (lf 140202699579599) (lf 141304224686305)))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 123159664394326) (lf 127005875364007) (lf 127005875364007)) (lf 113812943986883) (lf 141302345490641)) (node (node (lf 927837191354318982) (lf 3309933) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 14832738507) (lf 136904835915945)) (node (node (lf 119309428007063) (lf 14362001415) (lf 119309428007063) (lf 119309428007063)) (lf 66524816023593) (lf 122060287959190) (lf 132507192058063)) (node (node (lf 53328528793625) (lf 136349643374616) (lf 53328528793625) (lf 53328528793625)) (lf 17114259615) (lf 8389369933) (lf 17249050845))) (node (node (node (lf 1105927) (lf 3162391) (lf 1105927) (lf 1105927)) (node (lf 97318121824393) (lf 125359358771296) (lf 97318121824393) (lf 97318121824393)) (lf 48933166964805) (lf 57181383196708)) (node (node (lf 10403094675) (lf 1187973) (lf 10403094675) (lf 10403094675)) (lf 91882494582086001678942224) (lf 16040730831) (lf 909419)) (node (node (lf 102815008792731) (lf 16912449543) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 8120967257) (lf 9372022478413690945710)) (node (node (lf 8265006124671624773776) (lf 139649252048936) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12953526449) (lf 69825498701915) (lf 70927023808625))) (node (node (node (lf 7379382255801213173892) (lf 3227943) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816082665643) (lf 138553901154406) (lf 102816082665643) (lf 102816082665643)) (lf 8560262142083443769540) (lf 1071984270166769830)) (node (node (lf 30238650343447) (lf 14630821978) (lf 30238650343447) (lf 30238650343447)) (lf 4026990628) (lf 114912858317001) (lf 8389533797)) (node (node (lf 4093878293) (lf 14362001425) (lf 4093878293) (lf 4093878293)) (lf 4362575917) (lf 123709622395033) (lf 1153054011731804336)) (node (node (lf 55528357437477) (lf 117660227125306) (lf 55528357437477) (lf 55528357437477)) (lf 111063963566275) (lf 140202833862875) (lf 141304359002361))) (node (node (node (lf 253969) (lf 3227975) (lf 253969) (lf 253969)) (lf 401453) (lf 120410416439491) (lf 62129454227529)) (node (node (lf 118209782210711) (lf 17046741118) (lf 118209782210711) (lf 118209782210711)) (lf 4362543159) (lf 6174736452) (lf 62129856897103)) (node (node (lf 2214846487) (lf 16912449553) (lf 2214846487) (lf 2214846487)) (lf 1135012671898615964) (lf 122610245001371) (lf 1153058409375531192)) (node (node (lf 56628003282983) (lf 128655746220096) (lf 56628003282983) (lf 56628003282983)) (lf 1026930679425286276) (lf 9371954918371161194654) (lf 141303956250817)))) (node (node (node (node (lf 1597587) (lf 3178765) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 131955757547606) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 127007486189767) (lf 141302345474257)) (node (node (lf 401425) (lf 3342703) (lf 401425) (lf 401425)) (lf 11745452199) (lf 990906280989769924) (lf 132506789388457)) (node (node (lf 6789122479188201341064) (lf 15033171975) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288719513) (lf 1777753) (lf 140203773485287)) (node (node (lf 53330676293657) (lf 102265856147496) (lf 53330676293657) (lf 53330676293657)) (lf 1144016572148727966) (lf 139103322218715) (lf 70927023726687))) (node (node (node (lf 581639) (lf 3326231) (lf 581639) (lf 581639)) (node (lf 128105521225897) (lf 136354475212896) (lf 128105521225897) (lf 128105521225897)) (lf 3837319124235667931144) (lf 15369543845)) (node (node (lf 1677893651) (lf 11275378728) (lf 1677893651) (lf 1677893651)) (lf 132503030849705) (lf 14966972615) (lf 15973834922)) (node (node (lf 120409073885339) (lf 10200743953) (lf 120409073885339) (lf 120409073885339)) (lf 12685107355) (lf 8120901657) (lf 62129856716849)) (node (node (lf 2885984291) (lf 117659958689846) (lf 2885984291) (lf 2885984291)) (lf 17248559265) (lf 53332690001951) (lf 70927023743041))) (node (node (node (lf 630801) (lf 3309867) (lf 630801) (lf 630801)) (node (lf 129205167038635) (lf 138554169589866) (lf 129205167038635) (lf 129205167038635)) (lf 8560262142083443769480) (lf 1908841)) (node (node (lf 47832446984211) (lf 15301910628) (lf 47832446984211) (lf 47832446984211)) (lf 32989107224596) (lf 123709085556937) (lf 8389533741)) (node (node (lf 10537361557) (lf 15033171985) (lf 10537361557) (lf 10537361557)) (lf 95509714830349899919622172) (lf 1008925627905540248) (lf 1153054011328954544)) (node (node (lf 95119098552483) (lf 126456320278586) (lf 95119098552483) (lf 95119098552483)) (lf 5167947843) (lf 123710025162911) (lf 141304358969585))) (node (node (node (lf 647199) (lf 3195211) (lf 647199) (lf 647199)) (lf 11879686315) (lf 981897982156300482) (lf 57731139051561)) (node (node (lf 1253401) (lf 10200743943) (lf 1253401) (lf 1253401)) (lf 35737953558569) (lf 1761367) (lf 69826438324327)) (node (node (lf 10805829787) (lf 92369177608216) (lf 10805829787) (lf 10805829787)) (lf 17114341563) (lf 999920078253801626) (lf 1024059)) (node (node (lf 56628540137507) (lf 139650862661696) (lf 56628540137507) (lf 56628540137507)) (lf 47833655337027) (lf 1843297) (lf 9482770506747171569856)))) (node (node (node (node (lf 73733) (lf 3293453) (lf 73733) (lf 73733)) (node (lf 57727649128487) (lf 123159932829786) (lf 57727649128487) (lf 57727649128487)) (lf 127008023044291) (lf 9445746397716005191888)) (node (node (lf 1450129) (lf 3195259) (lf 1450129) (lf 1450129)) (lf 16040452263) (lf 7449747535) (lf 136905372803241)) (node (node (lf 7969822190145161576584) (lf 15435874311) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297241) (lf 5973401625) (lf 140203773485231)) (node (node (lf 106113677910169) (lf 119858042454056) (lf 106113677910169) (lf 106113677910169)) (lf 576496490458316848) (lf 139103322218701) (lf 17249067231))) (node (node (node (lf 1630343) (lf 3178785) (lf 1630343) (lf 1630343)) (node (lf 8560118005452542083208) (lf 128658162139236) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 128106595147973) (lf 60480119693382)) (node (node (lf 204821) (lf 12483338298) (lf 204821) (lf 204821)) (lf 132504104607917) (lf 1712209) (lf 7584178277)) (node (node (lf 120409073868947) (lf 12214255633) (lf 120409073868947) (lf 120409073868947)) (lf 1548349) (lf 66526426767385) (lf 141303419363561)) (node (node (lf 11476983971) (lf 126456051843126) (lf 11476983971) (lf 11476983971)) (lf 141300197630113) (lf 69825364451415) (lf 70926889590849))) (node (node (node (lf 1417361) (lf 3309873) (lf 1417361) (lf 1417361)) (node (lf 129205167022243) (lf 139654083887216) (lf 129205167022243) (lf 129205167022243)) (lf 12175328513094859710530) (lf 57731273498665)) (node (node (lf 87421443301523) (lf 15704563818) (lf 87421443301523) (lf 87421443301523)) (lf 30790016876566) (lf 8265082710607389065360) (lf 13429788193594112835628)) (node (node (lf 12684894365) (lf 15435874321) (lf 12684894365) (lf 12684894365)) (lf 139100906021037) (lf 1794139) (lf 16913465572)) (node (node (lf 1026913085091496068) (lf 138550948364346) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 6778593349) (lf 140202699612375) (lf 141304358904001))) (node (node (node (lf 1433745) (lf 3211601) (lf 1433745) (lf 1433745)) (lf 12685025453) (lf 5436448837) (lf 132506789404901)) (node (node (lf 18143619768329) (lf 12214255623) (lf 18143619768329) (lf 18143619768329)) (lf 66524279136281) (lf 51682952798230) (lf 69826438291503)) (node (node (lf 10671579287) (lf 109961363914776) (lf 10671579287) (lf 10671579287)) (lf 17114341551) (lf 6510321755) (lf 876635)) (node (node (lf 96218610196643) (lf 125357748158536) (lf 96218610196643) (lf 96218610196643)) (lf 56630687899719) (lf 53332555735073) (lf 3162371))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c5b3811f023a0574287817d073206bc59685d5119a1dec4764b678046008417682d296cb14745704b638cae19425b0c5d3082a144a5afc37911712d66387864a96ab0fd432a4b3383ca0b6a575c1e50c9923464728af111a22d545754b1183ca0baa575c2ed0ede1d644748af51162145c2a88b1091a32bc44728aeb05da0bbc45c8b3311921d6c3ac88d511d22d7c46887ed16b12d7e28c8ae096672bd445880c9115622942a58b3296ab1d64474875b16aa23525aec70715a12d6e26e87050e992d565aa8b598d9e23825abc02300420b5a5aac6570d262c025a9c1e50c892d463308b4f87fe18fa5a6c5970f25221e44e8886962323440128021162120b6445880d80f620344164b4b874a1cdc3034b498992181a5a3c13f0af52bae46087e50fde23a447086cf15d52bd657a8ae0964f16a43034af58a3e2c9c0648af511912d1632b8756961b0d4c1d04af5961a1d6457a4b438b721e6a5a0c4190a212cfe376863e967b1bb432c8640967708243264b398bce2cde39087a2966b10643254b338a1e14441758189096e2cc614e808e965f15042874b2d8b96143a595c4dd16531a843ab4b278a6e2392592c7330c112c8e20c8512961b145c2988b0d11a12c860c48395163f0a6419e4839913a20e258ec73507492c6e0c483949633177c2ba483b914220ea58bc35305ad2c562ee8b1388e615ea588c58b09e92c3e10482ea961b17542874b0b8bc21452584c31d05d52c1e23a857a960b1c343d14b0386c601b2580cafb11a92bfe264843a95fb0fd428a4afb804a008c3174af98bbe145257bc3fd0c7d2bd6476877111d1213e44c884e95e71a24386865295e3008c01082d295df101c27d84a70c7d2bb61fa84fa95d71d6c46a4ae988321942573c89910dd2b962de840709f52b8e1fa863e95c3009401084f295bf1c343aa4add869a0b3a56dc2f105a52b661ef862e95ab12e456a4ad784be1af256ac2a1011d2b463eb87a2959707c43204abb896a15c20a2c14514661dfc50f89590ef228ec48c838b0712023c55d877314721d74517877314721de451d8ac90d7e28d2564c713158f1f443d14ab581b2035c5424aaf8d7e28ba556c33b0af505165648a39156a28ec5578aad158e283c0a2875d145d2b1e359825d04be095c4ac891911a60e2c04784b108e212cc28a801b0f46038c1bb8467015a02c419a81b10f1e05a40364ab5959228e45568aaf04ba097c12b89591232234c3bd8a1f08ea11cc236801b011e01b409f859d15a50516557833509ee2b2451c8aaf155a097c48c88d3028a1e4c56587cf13d228dc5338ac706760e2c1c38305156a26ec00d82dd019218b405980b505a5051627b8ac914722abc55686b304ba097c12b89591232234c4ab891711a215f4247806d028a0ddc1c5838713d2023c55a89bb096212cc00d87a301461f3c3e88a3714ce28d417d84ef07b20f84369805b05b6205c0f288010caa1ffc51881f7000d2b3640b8ab695932ab4557825d12b224643b887751476287c239838b011d2b1e5688a39155e2ab412e825f12b224644698ac9159a27a45638a350fa228ec3bd8a1f08ea11cc00d808f027e2b4e0c4857495a32ab4557825d04be256448c88d30ee21dd451d8a1f08ea2aec00d8acf827e15d2566cac9159628e43b8837714752b2e5578aad04ba256448c87d514761dec50f847306ea023a564caaf155a1acc12e8ac914720cd43c94ac992b224643b887751476287c55d87a2958f0e643988aaf06762b1c51c87f90eea1e7c2ba8a1e958f2abc398839906762ab412f891911a61d6451b87fb060a0e2c1c38ab51376006c16e8a7f09e52b1606982dc95870f7c28d84ee957f07c416d4ab78da6016a556caaf04ba095c4ac891911a62adc5568a3b0ee21dec51c8a1f027a04dc047806d0d6a166c25d8570955b2adc4ac8919155a28e43ba8a1f027a2afa556c6b5155e2adc12f825712b2246446986e3155a1c1c38b812f0272060c0bf8a310eba1d64036801b14d618fc1fa83cf0a2a0f9450783ff13f92b063c787a2956f24644ac8ab70af6287c3bd8a3b07162afe55686b4956f2abc12e8257156e287c3bd8a3b157b1e8435a4ab792b224644698579157628ec3b88a39156e16740364abb8bca178c0474ab981760b4254cc00703a62a6255bc59b0af12ace2cd806c955f24644ac8aaf14762acc55686b695672abc1c58a3a955f2acc35d833d0ee228e41b08aae95672acc35b4ab592b2246423a8471143e023c3bd838914752ace0c0895912320a840478ab1896a1aea557c95911a61dc43bd8a39143e0d7c236806c955b1c7c38e808e9557016c0cd881911422102554c825154f016c402c80510312a96372864095471afc5194aa1900202ec54fc7ff000d2a7623a86ba9537001c54cc05b0ffe227440b4a979046227443e4a9588e62a4e2f18570952310642854a8f87be27f2546c7a90f5e28e43ac8a36951711bc1e74a898f461e3c543c33b0ae92a160fb81f91507001c03d880311422092540c82500f529fe0648a7d816a02ca53dc3cb0d6929e618d811e94ef03a42884a75883229ce104865094e30c3c4ca4a6f94de283c29c89f894df148c29389fc94db0bd418289b294d729ac5218a4d0cb2296a535ca6b147a19845204a6b8cb619b45254a6794ce29a6297851d141d299e50c8519146d) (q (ReplayFast.packedGroup 6 0x145c5fa4c5d8c1615f462e850f01d22fb449c4c6597ae1ad262ecc5d12820bd46304c6387be13d2630c0c905ba250262fc77112e93176305850e98b7132461ccc390865316617d82dc9887065c6214c57832e0c44621c0bf020530d630580a1013a01740308955186a168c2d28c430ef625d262ac63f07ea142a582c7d11609314e616850e98a3028404f8c28989f196459f4c0b8a42302a626c0a1013e1b1c3a8870512c9312e3f68c2698930ffc623c4c90865311629984ee98871f4c3134c418fce189a61fc3d109dd30f63868717176530ee16e8ab505b5209e413807a986f0ffc2804c35986a145c2be8c3709e213bc600854f129a30e61ef8c04986f017403085a4986b017403085a2968b028404f8b4498671fa43a94b9186262e4449e4c31802e04fc5e84c2f88a22532616c0c905b930ae064850297bb2f744b24c298dc61d4a613c6cf12d1309639686b498431b044b24c1b8d7e259260bc09d013603a418f811e980f1b9431f4bf78f8e132429c8600975b03242884abd8a7a2fda305c06100ba182c55e85d50bbe168a55ecabd0b52018402e8975180e25642d18569182e25a45d68c1b0f622fa260dcc1b1841308e0e8862e9843027c0508c1f982a1d4a60dcc1b183b1cfc35a4c1b8142027c60c86e30eae1e943cd4bad975a259260cc0a1013e1d4260bc975180e2564030805d0b4615a42d487b50ef2259435a8c158dc61e6a609c0a101361064346854708ad30460e18c0f817e0b4a606c52d181713243004c0983a20b3a603c9750c16172c3bd8954980b1d744ae4bfb81d20c5c08f4bed8a6e2e1a5f3c0e9023d2af6305806100ba169c2e585a48c17020403e8abd0c1617ca55ec07d0102182c2f6856917f62af45c0460b92a215f404e809b0c162f9c5f6896d0a3a13c4601c0b50232300605f893897ff027404d82ed0622047c49c4bfd8a3a2e1a5fdc95117da25b428e8be70afa2e2c28e809d013604645fcc0b509e12fde0cb860297db254404d8be7013a2fb408f89390a3e2fd62be8b8697db2f9c4a8857d013a026c1768bef127204641938325016a24f45f6894897e707441694bf18a3613c25f7c51f170d2fb63ac875b12e225741a981d105ad2fae1fa845097d31d644b64be7819225442d48be717ca25b25f3c5a9019225445f389390a3e13fa5f3c09d013601744578be701c20c7c062812097cf032404e809b00fa23d44a080f5015a048417682dc97cb147427f4be3819213fa5f0c0d309fd2f7e050809f17bb1c1c3a94bdb87be13ba5ecc5cf0c492f5e371863e97ab027c04d831d16f52f4e37187a29723027c04d82ed05fe2e425e8c4790af52f3e04f809b0cae19d4121893c979b1bdc31f4aff87be2bfa5e5c09f01360c741214bc987fe190a5e3c6f70c812f1610681c087ab0f541fb843697870bb416f4bc1800e2134401c8a110052efe050809b0d2210642294bbd832a2aa6554807a977709c413683a6976f06441d24baf860a0bd45c48948972f02fc2794b8f86820e825c0c51712ca2e3c3ac875d12da25745c08949173e25845d78975176e2e5c49e4bb983ca19025dbc65b0142027c0e886bf12d21f443a986e30c8207c44a08ba9176b0e1c4a24ba9860a0d041674b97975e25d428b8b8f170225245cf896112ca028404f8b970dc61b944b487d10ea52e5e5d789750a2e2e3c3ac896d170225243ae895d173e258432d8965013e026c320863f03ca0fd45da81c3047a08e45db8bb9175225343508b969773027c0f2809b12ca2e3c3ae895d0a2e2e044a48b9f12c21d644b6865b060a0fd45da81c3047208f45d7897511e222ac048808100fe14544a88aef07fe10144a686a10e521e8c3e985590636250455a82dc976f043c172832a976b028404d862f15b21afc1e8894d12d21a842294bb3972e25925d8cab512812ebe3bc8964973f1d644b6875d12ba25945cf86570cda25a456f8bad8ef225d256fc0a1013e1f4456f4b9f8eba25743ac896d060a259404f809b173e070c0e8893d175a08f43458b96975b07941048bab85b625025cfc0a1013e026c56c862f129a1afc1e88969173e1d5c22987d10fce0fd420c897512b225442da84fa97530f7c1ff89510bbe17544aa89590afe13ba5d3c6910c952e964b08ba38e1a1d4a5d0c81700b52e0e050809f0cae19b45c14b81970225925cfc6570d121a2c4a6893d173b074456c4b9b8142027c3ab4b818ef21e045c089749733028404f86bf12d21d5c38686570c7e25825cbc6bf12d12e5617a8b9386e225025c8c2410412250254fc3d108a520064008a9e971f25943b98970971b0ffc27d4b8b970e24e25c4c37d12812e1e05f84f0970b19b44b44b838eae25a25c0c37712892dfe05f82d090eb227443a436b879612341f8436986d6019c1b44b7d862a2dee104824096070d945814b798e22082c3264b77835216843114b5988422d625bac49507d92dce24a83f096e31c443aa4b6f96de280433b89a496df197432f899a96db143c2208514956716745594b698e26134c3aa48d1864206ac08f48b191a222c445a830915e12d9e2a7862696bf105c3254af58d121932458c8b1118a23442998ae0916322c44648b6511a122c657a88b10096234406488ab114a15245b3811f0a22143c20a817d011e2da44608b5f16d70bd45784b699156032457a88b10a92) (ReplayFast.packedGroup 6 0x13e01c804e95ab00fc56a40f1807603c2079c03b01e5085601e8214842300f410840f5807603d21f6c02d07d9031e01480c6858f027c16341e38056078a0d7c09d035d085e01e8216842700f410943f1805a0fc21f9c02d07e5078601581e083bf00ac0ef41dd80560772655c029195521be246886e86d700b41b54cf18a86142a677c52b17c133b613b82c699d7065c18183a099d3059c2d3806b06dd339e025811e99cb11cc2b84ce388e61aea670c4210ca9337e312861f0356156a660c3ff1981337623986b499b71d3c257875699b311cc38c86b499af012c22b4cd585e62b12669c4190a2933460258120999f136c3124823904601ea666c4670d69332e25f8606999318f416d4cc784e60b3a662c28d05b5330e25886b4903f016c444881e998316fc27d46198c321d5a65fc3cd0d6932f60f28cbb81920b7a65cc2c10d421d3a401c803000d32de1fa8512900b0ab402d880510b532d60f2865099670a2416d4cb1838618e2657c0b505a132b635185530edd32ae0578157018932a60de81e0994f012c08b4ca58096154c08f4ca380961162650c5b509fd327e0fb8640993b0fac31c4c9b8d46151c3b74a97899a2a5c03d4c9985821d3a64bc7f1192b1a8c3b74c9388e20f3a648c2970d6d21ae44e886a991f0ffc2814c8d870a2b52645c59f0b4201b2644c57f0b5e2af2642c5b30c0e126c27d4c7b80d201ac1b34c618a3213ba5d8c65b0c852cc601e8b30971714b45ed4b3f85261d3a592c2930ea52ade496808e90472274411486f879611e240cc5ab09f5205e3d183770ff9091e4b080fd12e22e2c4b6895d0c8e15f428e84ef07be253436789690d12313207ec95d048e182c5c5896d186a165c4ac89611032191c27b8a670142026c2be84ef102e0f441ef89390ab22534228845907ea1a4434484f10a0213ec49e896901f2034c07e85b5128225d41be8c7b129120663d887c712ea2c144b4481792c2191c61a84f71716165c53389590afa13bc1e883e107be0f6427888190b6a205c4ba4819816a253407b896111e2028404e809b012222ac27d84ff0c02180c1fa80c9093605bc0a48453022e102c34882ed10da21bc49e88a111322064421805b033221f60e68825869e0b3a40bc60b160a25a460d87171581091e3238c3509ee2e2c2cb8a6712b225b44ae860b11e20244455857d0cb632142ac80f7048e13bc1ec84f10c7e2bbc321850109f60a3455a80a50b6e1ffe03d80db1052224c41a42478c8e0fd461a8b8b09ee165c2be860b12da25645338c850aaa15644ae80a101362cfc4a484ef07a20f8422984f1048e25d43ff87d119111ffe2be8647171630d42cb895909ee299c305896d190a15642aa83f5167e25244ae865b0f9613bc1f0809b01420f4422984f1080e18ec4788091115625a435387ff09fe16dc41280c10da6016c40b889d104601ec152873d0bfa1cec18283a4904b1f2c47880910de201ec41288a110322c9404888ab032a2ada3ffc0b5171625b461a859712b21f2c3238405080e13dc53388f1013a026c04888ab0afa032427c80a5022e180c176831b0322250454282da848f02d44b6895d0f961014203865b0c7623c404e809b012222ac2da84ff0c02180c06480a50322065408b824712d21a9c376831b17621902123c42b11e2024445587310d42133449e887d10fe227445087ff10462064003807b00b607ac0e5824703712cfe61a8b8b0c8e13dc2cb857d0c1625b44ac8a67190a15542ac863b0142027404d8c6112ea16d427784ff07a2032422984f1016a045c18b832112822cfc3534c6192da18ec050809d01362ebc2788c8b09de02d41e884530d4e0c8408b837d18c1322e3ea8c8997be2e02642c95d190a25d432d863b09ee23c4050809b012201f402e88f51156020427783d107be0f64617894d08a22bbc321850108522ad400b83cd128215ec643c387028132162da84ef07a230bc27d4c838f9e1e8a617c0a101360fd41ff8c2e9717182c02e80610afa1d643ad89710b4e257462580a1013a189c28b85511715320612f86ba98ff1d6c4ae4c7d88ea1ad263ac6cf12e1191e323896d0eb231d256dc1d115b531d663a864712da254402e80610a86169a63dc2ab074931d6305864712da25c4050809d00ba01842d386270fb2317a5fac65f1845191e4a8864717e931961fa8c6498e31dc44b84c518dee2b2a59fc975186a165c4ac87b10a5e25844788091115615f43f48b9b18a2316c32b879b0b7616e431f864109e213bc1e280a51509191e4a88c751282182c6388b3f12d20fd43238c7a98eb254459f89690c1631d428a850f18fa1e3c050809f17021c143a94c7d87ea2cfc4b48c7b92c21e3c6288b9b18f3195c31f46478142027c3c787530c8e1d5a63bc70517012a7e54f84ee98eb15f461a89510b2e256429780e9171531ce064851497a3005c0588bd0987324e40748940967f30e44a0860b167e31c628a8c5d8192316e17a82dc967f30d45fa859712b2317428b83f5167e10644a6867918b52cfe1fa8bf512c21984305878f167e25d45eb87a298db02fc27a47378e6e0e9261ccc3517ea165c4ac8c5d0a2e182c636854901d2253428a867909920fd461c4c6f87be10ca636c93918d715f45f64bf598ba017403085a70a8a2fd449c4c69802e107c078851498cf1c5c3d14bf598ba))) (q (ReplayFast.packedGroup 6 0x36b46dfc77d14c936f66bc8d6a9b77208c5408827100e2e846bc83d69b6306fc1304dad8efa26bc6d68993060e02fc16981d11afd36b63be8db11b5936e606080bb1742206c4008db7902607ac6dac047044d36c63be89af1b6227dc6978d7e9b6715f461f4db18efa26bc184852f1aae0d2c07b8973126623b43c0875d148e346c0e88c0915b218bc169833f06620f8427683d901762e8402d881b1002224440981b90dbe011c0f4822b13920a8c39d83170c12062c1e04daf868233aa6d6c75914c536ae0748b418a922d026d4c3df09e5369e049809704550a2e145828d044536962be8da3859e368619f87929b3b14bc6ce4d9f8eba256a6cec823104e2a045d08d7907ae201c6cdc0bb09e10f5e1eb84ee90670b74662883301b9305e4a08939182e25426ccc6ed13d9365e12a86b69b2b0d046c9c191074136460ea86d1055d0d2e1a58d8f81820b426c6c013001e00f26c5c043087536265218d878d7e296a6c2c4190d12360e382864a9b030f442794d7f8eba291a6bec3c90a2935ee3ae8a209af316342c48aa69aef0c246ab4d758eba28aa6b9c3f5189d35c63ac8a289adf15fc6b54d5b8b12356a6b6c0e9023535ae2988b869ad31b7c02d88909acf1afc5134d6592be247c5544d638d7e297a217c42f085a18026b0c0e90a1d357e0cc86089abb07bc0f58a8290cf208c4334d5b898a18026acc2ab073d355e1a481cd059d355643588669aa7294c2648a029aa312fc3004d4f8a32146c4fe4d4d85560c041cf4d4b97c2270a6a4c4bf0dc61d326a3c4c90871351604c80950c0d350e5178a110b5628826a0c9550026003c0088892800f0f8c00388689a7f1afc52e4d3d8efa1e0c51648339066209a69dc1991a73202c4224d378b1234d61f084ee9a670c1418489989a630c2417a89949a5f0d044904d2d8efa1dec4e84d299a5234ac50f85bf141d34ae2d785b5141934a651d8a1d0b5628b2693c2510d7134962f385e90025348e25684b708ad34861a3839e9a3f131c2618aa89a3b227436388a492ef25dc4ca831312f125de17f82fd12ed346e5238675135d346614d829f0381082e10586549a2f1b1c52a4d1584be1ada689c4b30d693446344864a9a1f1ddc3b989d89a1b00fc01d85109a1712dc2144d098eea1dcc5124d0794b21b1c5234cfd99fa294c3638a408bdf12ec39680890be517ae2f7808b0bd5341604380830be532a63bb877113c124c665489309a07061c07a4d018ce219ec52140518136014267fccff132a0be44bb4cff861a0bdc4bc4cfd8d821b3c51f4cfb91ce25b40364cf99306034c4dc4ca99952283c295898499ef1dd467ac77713a133b613b86b69953148c29e8980926b23d42918900926328dc50c8525131d24b60348140925300fc01e8654923306f448c49258ad21ad2490c3011811247623a83ce923309e40ee491585ee2afa488c52517c1242628d8b8c920b196c57d401b91c6006a480c8cb121123f6461890491f322ec48048eb91d623f247ac8d311f123ce47388f4919f23bc47948a591be2292451c8c71145228645988a0913f236c44f489d91ae227244dc8b71135226645f88989127233c449408f915e023a444c8af111121e645688788073009c01c402f914e00ba432c01d10c924360158ca891530a3c6764051804e0142026c0270099013e013804e808f024c023404581260112024c0930091011e0188046808b00c4022404980620122047c8a9011d004e009808e80230044047400f801e023a00dc92900352426488801a920b242400d49019202006a47ec931003523e648c801a91eb24b400d48f3926a006a452c9250035228e486801a914323e400d489f9242006a44ec91d0035226e47e801a9133241400d4893922a006a444c8f5003521e6479801a810b021400d40838106006a01fc03f003500f601e801a807300e400d402f805e006a432c8a50035021e043801a807700ec00d405b90ca016a003c865000d20de432883680f7222403d4877911221e240ec8931039202e449880a9013224c4044871912621c242ec89310b920564498814900f2264403484991322122419c8991065204e44c88128f0b22843c24853914221da423c8a1108d20a644e882890972274429482f913a212a415c89d105d1e1644f87849053226c3c2482191461e1203dc82b00f52076414807a80b7208402d481b9036016a405c81d00b5001e4058006901320240034807900e001a679c2ff15892e663718b98991f149c6474ab580662ad2542c035150931a60098c68957b1f2c55e4b518dca2d42656c3271959323601f8c8c994b0c9c6524b458fa22d125bbc7eb16ed037601980dc855f025c1574199812a06620cdc09503350ab604b82ac83ab008c0ea40db8066036a0fec03503f907ee01a81fa881300dc204440d806e1032205c03708150f8e01283e2899702642654047803e011a022c01f0089133604c84cc8093007c0244ca984f232a2676c09f19d9305e2a58c1697bf1f445ef4b75805a2dd25eac68f17a92dce0168b7289cb02842724429807e10a2211c03f0845109e01f8426884b00fc21243ef805a0fba028c03900a1139e05084e689bf028426f44e38142138a270c0a109c1031601480c4858b027c16242c3813e0b0a164c09f05912a363da8a8c835b02740d641b1813a06c2026c0390099) (q (ReplayFast.packedGroup 6 0x3c9447988bb1e2603dc19588c305de009c015853d0f96065c16d83a503ca0a8c11c889b043a3cde05f81069e6b0d4c5bf4f259e26230c004800b001a1d64475835311760bbc5bf4f238d3a3c92631c53518c53c4e006800b00123c4c4738f231e213cce006800b00123cb634e8eb29bab1fbc6ea4adb817e2b6a78ac2110ca93c4e45d8ebb11de3c4c006800b00123c547968f318ee223aa797c1cd154d3cb6006800b0012226c78c832f0ee2074433a82f505a60b3c0a78399115a007413a835710c6207c243862e9e571e341684f29827a15d21eec3dd090210ca793c3211cf93c96016802709ba150422c4f159e2a3c8e75d877111dd3c5645d8f13001a002c0048f1511420cbc1cc82f5017e2dfc16982711e4302fc29b88ad003a2fb42798153090a3c7e1ab880b10c13c763368f198eba235a78ac32111760bd401480271e2a045c1d98f189e372ad427f4f199176009c0158f17966608e278acc5d11753c4e75d8f0b9e1622fa788c75911d53c3e006800b0012150c2a8854d119622844638f0d87be3a72785c77d11dd39f601480271cf93aee75d800d001600241bb837f070222fc04785e31e131e0c4494f0395ce102a75dcebb1e053c1e360801a9e0b036427f4f038016002400687a306ee1f5445f8f018eee23aa75dc3811d753bfe02481049d773aec38f88df001a002c00487811dfb0ddc44c4ebb811e1c4c38e8ebb001a002c004801b11be003400580090d823bee3ae88ea9d77023c38e88df001a002c00487131d752d0e3798b429df31bcc2e1879a9def14742784ef58b56302a0a5c3a502960e7a779c7d30f453bc61528cc50e793bbe23f848109dd3bb677583a1029a05242784eeb82a6053c2784ee98a92143a773c1e500ca009c015828503da07e416388b711b61a4411e4ee58e46023a412c1d310493b8e12e86b68203062c0648029004e145c080811911653b8627682d29dbf0b4c31684f49da3009c0158ed09dbb137422c4edb8bb22b2276ccec312013b5e0648ed58316045a769c18b07413b4616082429d9f1c54389808e9d9b0194013802b047e090c14882c69d970df44774ec9801a002c00486870d3e227c5fa889a9d8f0aac1114ec583e2088a761c029004e3782760c6cf11d53afe28f8be09d7b048408e8179035d3aee46b8eb98d7e006a75bc519170d3ad634684229d671b3c00d4eb19b36074c0e58eaf81823ab61f08eab87b22a6a754c6cf11ad3a9e2ba8ea583020e42751c17d035d3a8633586429d3f1a7422c4a83880a101c5414e9d8a3e2e5a74dc4dd08ad3a661e484289d2f034c4c94e9583a226ba749c2ab0cf61cf2748c17d03593a3e0a2878313a53a363bb8e8b828a274a744c9590022003c47a4e878aea15ec0b3848f00d92a660e58a989d0b05fc0784e83816e0b42740c69b0096115273fc011002600ea73ec1ab024139ee1848c088a7f1c1432645298a7e14a450c4e7983a20f7c6f54e778132024c21d894a9ceb136c3144e73857e1d4a5bbc5cb16ed39c63f38b4c84d706dc135824a9cdf19b44d14e6d817e0412735c0bb100d39a6367875b12b5399e28e84fa9ccb19ec1144d6d862e35b2731c30316fd398635f8a149cbf02fc6d4482d905a171a72ec6b51cb70f3425884229cb31d6452e4e578bae174c6c64e55816a13ca729c031006a246c0e882269ca3026404b873c9c9f027405086470c4939366d381d112b5392e725809d0142182c3144b7796ee165c7238575034605040588b2c9c97027405086269c9300dc01985009c8f165c2e586229c8b132c721c05b110139066ab834b05a62a865508ba09c7f1afc5214e3d8e6a088a71dc3db1c73160c2774e378a8a358271ac309060227ca719c3411ab138c605f8bf29c5f1504548430d861a065c1d24e2d83d61902714c6d3154d079e3bb877d14ca1d640f34df587fe10ca6d6c6d10da6357e409881a83cf1df453289af12e624cc4768a3b1b5a298c184852f1aee37d47148a471a3607446048d2f05a60cc44fb80bf01762b6431787e9090e0f642768a5f1036202c4098807108a011c0dc822b03ce1cec6af8e2b8c0205c43044e298efa389e3ae8a649c4b048c2bd4e23832a05443014e2187ee13ea70fc6bf14b1387605280dc9c371ccc3034e199bfe066a70bc6cf145d38561838b7e9a3f026468f4e13823a047c0ae81ae9c231a3459a4d4d86823532707c4b108f1380e70185709c1b09ec35b4e0b898e1802370c88f0dc1382635f8a549a73180c300816f0332131c69c4e078a421324605814d0c0d38160f28b549c07060c2bc4e01833237fe40e88449bfb083c32a4d47806e00c46a3890a9bf71a0c59a4df9901e011421c4df7813202543044df586120d2a6afcd1f1abd37ce4c8897d0fd226326f8c48b09bd37be1ed843a9bdb148c50e4173930e26f450889ff1b5628f2054c173015204aa6f5c65f0c5d37a6008889a9bcf00444794b6b96d622e26f2c0a509fd378e15f87569bc303a408e4ddf838a2a6a6eec0a909fd36b66d6832f1951376e35b8a329bb3152c6b04dd783ca2cf26eac69d0edd374e25284fa9b93208c6e48a809ba30fd42194dcf8a5e208c5408d7909e213bc1f083d9174202e44014dcd87be10da6e5c689166937265d083d71005371e20c86549b8b15f43c94dad9b5a37026e1c6f7146537063be8a3a9b5b) (ReplayFast.packedGroup 6 0x32410f8119022e152419488c7043214541fa875d11ae0f7c2198437098a20566af8044886b1d8427b810911a6087445988bb1e26230c17788ad0052009c00e852f05ba0b6c1d280c90322046408b85490652231c10c840d000202ec6cd84f305a616241ef881b10920752206c8ad114e007406e8831106a35e4553881510e213146ad83db07ae0114401843503ee128c2064f459e26042403181af108d3cfe251863e908f13dc08488d3043a22ec78988c305de22b400e82dd059e0b441d0839f020209b405281911af220c406e41018212234c78988c311760bbc1d08191073e13dc10e88b30052009c06481010232045c2a585490652231c10c8d9b01ba20c416782db108e09b40da8bdb03a9377e789810900c606bc27b88d3043a22cc45d88c305de22b4006800b003a002447587c506a6377c28b8549118e162c6cd82cf1b1e0b741d08273032213bc06e83db154e20c26efcf131186087445988bb05de00a40138ef087ab0bbc16e4109843a22cc78988c3001a002c00483d5120204244758f3f11de17547a08ddf0f4a1f0c7a1c8e31d9f3b3c3d14ee58e423b927a0c5450052009c0d080e70231377e45d8f1311860bbc004800b001a0424475821d11660f544808c2d06a6151401480271bbd042608488ef1e7f0024006800b07aa240479f85cb0ef6224a79fcf13118622ec1778c2d043a22cc004800d00160f544808f3d8a8a143a79cc25d0d793cbe3d98eab8eb2239a457c2a10729042610e88b30012003400583d5120215142ea87d30f460a8475588af0212039c79c8626915f15144578029004e046428981a115a93aae45d821d11660024006800b07aa24042a28f1311860bbc0148027185a04721eac3d50eb20034005800911d63c4c461835307aa00340058009043a22cc27b85511d560c9c44d88bb05de1d6c60488d69bdf3c246efced302310f760f682da87ab22ec27b85f7043a22cc78988c305de0034005800911e60f542a788c707ba23bc7978d8f1e76377c6598f3d0336210442188131bdd3cf6006800b00120e941ce87c90f7e0d0447188eb1e7a226279dc2ef1e33036416e4ddf9e26230c45d82ef001a002c00488f30a3a13dc10e88b307aa153c1ee88ef1e5e363c46388ad114e3c644088a8107f613ec280849d01ae10cc21c83df07b60f4c02288d71bbe0b3c1a98efa9bbf22b4453801d039b07346ef4f199e26230c45d82ef001a002c00488f30a3a13dc10e88b307aa153c1ee88ef1e5e363c46388ad114e00746f7880f1026208c1fd84fb0a02127406b843307b60f4c40d8803069e07241674d8f86a2363a6f7c51d115a0034005801d001237bc1a9834f11d62a9c1ed84f3059a18bc78c4f2f918e003432b86670cf2236c471870d0c96108c2ec8dff8fba1e8a6f7c51d05a20b3c05d88ad114e00746ff8803038a07240228dee9bff22b400e83d307ee13bc219843709023cbc022421f85460794013802b0cae087c11e88b687bb087445983d50a9e231c006800b001223cc28e88bb0bee3c4c46182ef115a229c3d982dd1dda036478e83dd07420e7c0cd8cb31bfd0f7645d851d1e26230c17787b31e3a0024005800d1dda0b7406c877111d622b4453801d069e0f745408aa707b613cc166875d11ae3c963398ad89e3b170c1fd84fa87bb3c4c461834f0012002c00688bb05de14743d98eed05ba03643b888eb01ae0b6c10e88ad114e00746598cc503e60e943cd819b09f220fc420875d10022a9c46b83d70ce60f726f7caa71dde37ba5c7c2ef171d3c2645d8f1311862b0e1778c2c87ab0034005800911e622ec10e88b31e26230c1778029004e0f5446b875d11d60d4c3df8ac31de330b408c4ac39e26230c45d82ef1da50f56789821d116613dc7558329001a002c00488f311860194031862b0ebe1e1c56183d50f4a1f243d988e311de3cf445f8367169a3c221eac8bb1e26230c17788ad114e00741ea82cf05a62ea41a78351017618bc1f083d9103e206c42b88071de20f7c4634ef191763c4c46182ef00ca009c006800b001200ac76e801b0d7e3c7425f8ef1049a06e40f281f711b61a44326823d052a0b1a78ec02d004e0034005800908a211641fa8691113e07dc5d84ac3801a002c0048f1d0ce6238c76e88a287ab14740e581d3043217dc10e88ad114e007479288e31dba231c1ef8ac309e6122406080bb1036204c403804507a93b7601680270d423b72792c51d001a002c0048f25113e072c0e988ad114e007431686d109de13cc06080bb1016206c44188070b2610142b084fa9e4b14740e581d30432087445688a7001a002c00e80090d7e18b436888a509de13cc06080bb1016206c4418813100e164c022877b0ac20f5447784fb11461c5c1fa8ba69d5700a40138009023a04840bc80f4843b22ec78988c305de00340058009043a3cd4475421d8eba235c45d80bf1e26230c177800d0016002479288f3043a234c79d857d1e7e0b4c0e888b7039614dc5bf8351069e03dc19588ad114e009c00e802b05ba0b6c06480d301960794480823f0472195c15183a501fe3d0444985831d5613ca7a0c5cb165a14542a083f51b9a231a79fc8c300ca018c006800b00121e943e487b30f7e238c47788eb0f260d9c79ecedb07120e2c0474f3b8012002c0068f2517da23ca79cc4af011d0876006800b0012)))) (q (q (ReplayFast.packedGroup 6 0x7475e88e31e6622dc350868b118e227c1ef8ad904e6072c27980bb017e03047ad848309120f5c21d8801101e01127adc8ad114e00745538ba110223d66400804507f210da799c6571e92235c006800b0012074478788a30d12227c6f58db987c20f647a488d703a222b4453801d05a621f405f8db89e1f3d245ce88d69d7b3c24006800b0012018c32b8f4911ae230c08087311d7a226c35381d105561afc6978223114a22640f283850706023c38c8f5a9d7b1cc478480631e923af4352800d0012002c3988ebd113e3d2446b88c302020194014802700563d4411c81e505d22cf44778387117e0d045bf83a11166062c6534ebd82020194013802b1eb1018e006800b00123c4403188d3001600240068ebd1d531fb4754801a9d7b018c4698f4911ae003400580091d7a228c2a68f330edd3af603188d31e92235c7878ebc9d932e5c4504ebd9e92235c1ef876f1d523b244714063801600240068f4911ae17dc75e88b31eae018c2a988cb118e0f7c3ac88eb1e63162c6304ebd9e6223bc4618101070e36bc45f406380c600a40138ebc9d8316ac27f4ea99e923aa23f2cf4911ae003400580090fca3b027abc1010a963b0a784c00b001200347ab88e702023d8c4778f091ebf0df447e4f098016002400682ed1e92235c1808303116e22cc7af8f090ede32b43ac8551118e23ac46983df1ecb162c2774f639eae239c798c00b001200343ac8f309ec311cc38486b49e131f5c7844f5f9e92235c006800900161a7c00d86cf1e213d5e7858f569ebb03a42a285109dab0404014802705d23b541d14f0b9e1604027adc10105d6195406483f5084214044654f5984123d4411c4f57860a230a7aac5711ea712ec35a4f5185260b1a7a7c8fd1e170df41b88f0a9e9b0e1c44c4f4b81d215145964f498012002c006875d1e8f23ac08087770ee222647a2c38711dd3d0e1c6838f011d3d06080800d001600243e487af1e4f3b2c47e4f138202018c64182a10e520e3c25781ad0c4d084e14e82129e131f6c76649358a2e00340058009119624d42958f2711653b9e05f88a09d9f06d41674ddf85120e7a55ec197157a22ee304849d09991cee39d83a6843f003400580090a6e147445989011e821754767421d8b0a13c2084c2ef1665040678988c311760bbc5998ee702f6087445980270052061408c8517022e022478988c30212040446588bb043e23bc46985b50f720bbc0328ddf058608dc3cd82db09f61b8c31e83f50c9e236a6efcee702f6087445980270052061408c8ddf022d3b9e78981090202087c10e88b300c600a40138009035e03d41ca8119022e0a4c14e8ddf9bbe1dac08081090aa9377e28b810111960424469821f11de16d478988c311761ee410e88b305de009c006800b001200ac2a98329047a1a4444f879b05b618f427d465389921cf210fcf130212087c1ee821d116600a40138f0902321dac08b43dd80c6377a10fc21f1176042410e88b31e26230c17780630052009c16e80c91bbe046210fc8bb0202232c08488d3001a002c00488f31e26230c3e582ef043a22cc10f82190652194c1ee8f13118622ec177810111960424469887d1b1e3cec45688a7003a3b966ce8ed783d20b6a329c5230052009c2d98c851dae2f9210fc1010212155445d88cb11a60034005800911e6148c78988c30f960bbc10f8899116e3b9465982db073e07940fc8ee706a6236c47586530b522c12772c8b71e26230c45d82ef0202232c08488d3001a002c00488f30a461f2c6c785551e76087c44c8065004e00ac16e82db01ae07947808f43036a07dc16788db06a61a44475823d0ca616a45828389058d194e34884fb07ea194c1c58ee49e87148c45688a7003a36742d984fb15062f062008bc103f93c061a782cf04db09b41cf4ea3840e194a5ddc34f17760b3a6f7c0bb0155377e0bd81ae908f1f2c206c351032a0e8210fc00d00160024780821f1d563c4c461834111760424469821d11660bbc01480270f9637ba10fc00d0016002410f87591e01087e78988c311760bbc1a082cf0202232c16d81b503ca3cec6c7810911a6146445688a7004e0034005801d001200ac47985550f960e7c151826d1966086c6ce88b70b6608f427d8691080e227a080c10911a608744598f13118622ec006800b0012377c2a588f30f96040445f8341171e062c4234101843e060478988c311760bbc10e88b30212087c073800d001600246ef854b11e6145c46987cb1b1e1524463816b09ee00a40138189071605ec16e82db11de045c194877b0432224c2ba857d1b3604041a7840c9bbf3c4c10e88b30212087c07380630052009c08c8ea30a1d087e78988c31176087c477810911a61ee403181af09ee087445982ef0052009c006800b0012377c479852f1b1e0b7416d80c90232045c2a48329118e08643b888eb0eba235c1ef867315b213cc16681d301760e840c8840c9bbf3c4c46188bb0212018c0d7821d11660bbc01480270a963bc2438c68b0c99087e004800d0016087c2ef889310e21dd447548719e26230c08488d3086a087c2f3808f00c606bc1c488bf0682211a21ac7cb1d55087e08488d31e26230c10f87a50f9a3d0a10fcddf1e26042403181af1e8a3aac78988c306a20d3c10e88b30212234c45d82ef115a00a4013801d0ec214bc21a82dd05b6) (q (ReplayFast.packedGroup 6 0x2c00488b311e63d0447187e511a6009c46187b3043e23ba013c00d0016002445988f30fca3d2446b83df005a3b240058009001a234c00e88b311e63d044718029004e06ac08b802b116e226a015c101004e00ac16082e9047122de7a488d7001a002c00488b311e619cc5ce47e5803a003400580090f961ec43f248b38eb2229e006800b00123d1a21ac3071c610b8e00e8101001a002c004890105c6234c21a88eb0f8a1eac793443580120034005890105c6234c00e88a7086a230a453c009001a002c48082e311a60074080875911e61ec476547e59d7623f2171c01d02020034005800905c6006c3f288e70eb223ac3e187a91e4d1f967a0801c85c70404006800b00123d3c00e8f4911ae0034005800905c623ac3df88e70a860d4c3f2892111351f9600e87a502020c74308c69f0edd0b8e00e821f1e5e23ba10fcedb1e8500b600e87a50202003400580090a2e00b445982e311e618444808ec3062e230c3e487cb0f66238c469821f11dd1846006800b00120b8c28e88f285c700b44598517003a1e94080800d0016002418f8f570ede1d6446588eb0a322c5c46988a31cfa1a7446187c3003500b628b801d02020034005800901ee147c29a85370a62240445188e711a6229c791801b005a23f43ac88eb0f523b2a016c00d0016002400d801d0f4a0e643e187b711d623bc2ea8c831e261c747a1401d803a145c006800b001200b417682e311ce18444598b1711be228c4698e7d11860c0445b8edd0d463b32308c6110a3e232a308c2e311ce0bb428b800d001600247ab88a1162e237c18383031146234c45b8c9711f90b8e1768517020200a4013800d001600241828309061623f445b88b31bc224d2016c01d0a2e04040168029004e0034005800905c623cc29985370a5e147445188b311a6240407481190fca236c20c85130c2211423f2cf4911ae0034005800905c623cc00e85371166040428b851d12023b0c18d889b03a23c842758dea85c7007428b8101001a002c00488df11a60b8c45b831d162e228c76e86a300363b343f2876e91bf0404006800b001214c428c88b312020c7c7ab42e39e92235c00e8517001a002c00482e30eb223ac46f876f162e3cb44514b178a2e0404006800b001214d428d8ed91165237e006800b00123aa2171c101001a002c004831f0632228446180bf162d007676888ef003a018e3bc88de803b0024006800b1e92235c0808063003a22cc18d889b03a20c5c461831f11e62ea444c8db911b60b8c76a87191987330c32a4eff8e363b8a768c009001a002c7a488d70202018c00e88b30636226c0e8831711860c7c4798ba91e992bae3458b3a803b3d2446b80631e120404006800b001202fc00e88fd062a2fcc44d401d817e3d2446b8f091ee602fc7a488d71e122fcc00e48ad8dc62baa453c68d005a009c20c854708a900766dc88db1e1222dc05f8f4911ae22b40168027001a002c00e800905a6363c0e584f307c20f7c1ec8aa71146229c40886911202012420c810708aa065c2a088d29b730024006800b0202018c6dc8ed111860c6c4508f4911ae3c2410c80bf1ee62dfc1a088991b1e3cd427884f302023d2446b88ad003a0f841ef8aa7101620444418049020e065c2c9877b1e89229e45688a7003a2e8455388011022033477f4f73869e074c16b4f7187fe20627b7c4250a29332e665845081a303442e084fe9bff173c6ff4f0f854e073c1114f0b9e9200b40138f0a962f3d2446b81d1001a002c0048759162e23aa6dccf4911ae003400580091136074432f8ed111863c246f58f0f1b713c867a48bf311ad3c2e228845509ba1a9a768ced11d773aec4774ed19e92235c006800b0012018c080831911e60e6418b88a1062a226c0e88f090ee21df416782751e413af63508ed09ba313743a94c63828215d2588cc23113522fe6e8850a87bb162c05f8c6280c73c2c031408f8b0a13ba032c4bf05461d42031c06307ba231a031c8c3001a002c004806311e63af40478ecd113622fc4778f6f119601941fa8b1111b6105c7a14065801a002c004801b1e92235c016802708a612fc74986bf0dc622947a1810100ca002c04684a90d720e1c1304f6f801a002c004801b055600b40138f6f08aa15042a488d3061a22827b7c4151e8522fe461800d0016002403188f31d7a023c00d8ecd113622fc016802708a612fc74986e30dda192c46d48bf801a002c004808f00363d2446b83f5189e236c20b8ed5117d3db625f8452811f023c45fc8bf1186002c004800d06823af403188f31e92235c7848027005639ec45b82431ed70a8c1cf4f439e860402047cebd005a009c006800b0012023c48083dd11463b54269841508a53b5608083851ed50f7675e800d0016002403188f311863d2446b8027005619cc1ef8f0f116e08fc12182a315b213cc05f82cd1daa22ca047c00b001200340158ebd00c623cc7a488d70202009c04788c70ce63c3c45b823f0412227c1ff8b10811f0034005800900c623cc75e810107ba0fd42808b110192236c175820f082e0e1404743dd89ee04040168029004e114c22a84dd09a615641ee811701ca3dae1c1808e96233d2446b81010a022ec40648b109ed3079411f4f678b7e13fa7b1c4d50e993d6e0cb81029e671e242774ebd9e12003400580090cae3d2446b88c3114e) (ReplayFast.packedGroup 6 0x390e72184cc9e8321fc2664f2f80fe01f4040858b0b0a25642e78d409e5b149c5c64edd8b5216ac76e4f27827e15e25eec0a1013e1b1c5ee4f178e0e2592784c5431c952e8e050809f1745393e4a885d51c9d308638b8c20973f1d8427b82d91daa2e7c1cc8328997b148c27b809d013601fc03e80810b1613c405a8119019203d427f8ec1016216a47844b9f89ee0b6476a82ed019a25d41908949197a0d4c4b88b9f12b21f4c7254b9f819a25d427b82d91daa0c844a482ed197a0d4c4b885230eba028404d8081173e1c5c32586b506d60f3422c8422997b027c04e809b0fca0b440e180b5047a32f408c4ee786a60b4276ac09d013601f47904ecd8a3a1402601c3f51b05033628e80cc890331344b84227813e026c104831b0481033679180cc81f71bd43cd40cd9dce03344a6895d01920f7c601400d819a253476689611dce032476a8f2312ba091c3398f17019223c404e809b012222ac1ef84fb09de13cc1fa83f7016a05446f281191272034c07d89410876120432881e5041224f400682269e471d746384c03813a026c60184f29dab027404d8ed49e43048408f80ad01e93b9e03f807d010213fc7b38ca11e2e350477389589e270c245f940cd9d9a3c4c1238f1709fe3b347898f210192091c78b80a1013a026c0668939023239541e88aed08a103364b0868912d21a4449e8657048e3c5c4ae88f10142026c04888ab00c20334576845107a20fc427784f30786054431786d100193c8678980a10136018422b845907920fc278bc0a1013a16a42da862112b13c4e76689610142026c341845708b20fd41e880a1013a13ec2d485b512b21884785c57d09dd3b56176811f172224e2766cecd0142026c785851d1daa2e344a684fb07ea115c34a8ed112d13b5676a80fd18e13c2e2da895900fa01fc04085bf1a8202742d480a10c423b9e2cb8c709dab257476a89590b6a257476a89590a4613dc3ca808100fa3b9a76aced51c953b9e2f98ee69e1315d46a04ee780fe01f404084fb185e0f441b584ef0afe3b762b88d409dab3b3476a4ed988ae3a6422c4cbf997e10a276ac62b014202743b8897101fa1f9c31089690b523b46376879a984f309c4b84ecd8f4a1ec4725895887d30fa435a84b9079d3b2e2998bda8dbb1dcc2c584ef1b36030436e421384260baa764c80d112d3b0e3458ebd840e193275dc9410022003c00988f89d631fa416087569d573aa44fa87b314c93aa63d387bf13ed3a1e16d89c69cff0c141a98d9b0ee60b3c7998d8f0dbb09cc0e3848700b6224436e4e7d8a32363272bc9390022004c00788a09bc30bbc16d4dbd898e36e62c4821e9b1b06542c686029a1b2afc5094d05867e027c04d8d049767027c04d805f00ba1afc3c98965067e2ebc5d983671a0b0b3c1d4837d038607444a08cfb9e2e24f25d9c337066a15d43d086b6970b1f246d74b45968a2e125d5c2a915512b7e1e284fa926b145c17682190856248449c85490636254449a894091cf18ac050809f0136239c56f89610cb62ec40f2823d0c7e243437186b70ea22eca56fc2ed15be25a460d87170c9a2cec0f28baa91cf0fd4473896115be25a460d87170c95239e04d80a107ea114c1e8809f0cb618bc0e1823d03ca190437188e6801300247434c978012395a645c0091cfd2f660048d8c810b00240424b1780123412041c009010500ee004803a810f0024043403d801200f2581c0091a1900fe004803e925300244944ab38012322a54cc009160525560048ab280db002403649358a2e23c404888ab0cae1a44350896112d22bbc49a8aef1e761f2c4788091115618fc5d886f103ee3c046e748e78a2e0bb43ae895d043210ac47880911156239c3e987d512b2252449089390a920c6c4a8894115de24d62028c3a9243024445588ef817e065c7b981071b7a204402448e780fe01f404087a311ce25442a085df0a9225646a08d6f1271239e28b82ed0ec223c404888ab09ee2bbc46d84050ab20c6c61d894091b7392c28e854f12722e1c2be88da91af162c46b897091c713c4279857d07be2574471895511ce25642c588de91cf028404e8bd891c7087446fc75d12e1182e030805f00ba33ec305893911b702fc46bcbaf11a7368416848cb8b52145c57648c79d6213c2461c6910ca122de0ac814091671b8c32a48a784f209823cbc0090f2d1f9617a82ce8f2f1b8c3768929113d0b8e2e2879a843f16d430041c787c20f6454c41018e0a193a016caef080a11841e34027801a0074013402b89ba1a2422940298a02128c27f40279aba2a04111826f154d00760f7828b0c8100360e781c71535002e0e582d280130024005800d02020074013802911de22cc4798f410f66238c47e802b062a3af2015c00b0012003401488ef003a22cc47980270f62234c7a488d70056227c32d82e3005a226c10f8f0b07ea18fc3cb84fa843f002c004800d005223bc00e88b311e63d2446b830903a21ec446980270a9e303c45040639dd609d45d0402b914e3aac01488ef004e00747a088e30d1200ac3828062805700a4477801d0f62234c0138f4111c613743d2874c8053229c7558101001a002c00480291ebd009e4638f4911ae00340058009116623cc1ef802d0202009c279802911fa0c5c7734029803a229c7a088e30f661f2c477821f11a5009e00e88a7001a))) (q (q (ReplayFast.packedGroup 6 0x91c07f89590f7201fc03e805f01021de43cd877d12ca1dec2d489451a8215d42b8813f08ea078c444864517892a8632f8aca95371a7c3a848e3813e026c12181bb048120fe121824103760782322c07d00ba191400a825f0281191603f805f111204fc13045f5879a10922e4c07f0f2a01f41cc83948b232ee40e043a38ee2089e3ac897081ff03fc4b8822718bd0d1e2c783db09dd0b9e04e809b00ba048408f80ad0189089e2fa80f701fe25c432287a50fba1f843ec8969129225b45508a9b05ce16442c2858f11c625841138be50a0200a41fa83a302e20d1c155893d0b92194432a8685187a25722e4c1e504122504260c2fb05c10e8e3ca85f717361724443883e844f19143d28aa101fe25c42fa8a9b0fb225b43ee896905ce163c2c887e1129203dc2fb80911156089c46d84c117361b5c405884503360d1e1d183a5068e0bec5d5c945173f0e1c4a0483f81fe25c42fb8091115620fc5d0819b06aa0e8a5cdc8f1012222ac3c6c2a51755130606c816f12820e1c4a283471e9d089e47189610c8a1e9455080ff12e217d454d87d912da1f744b4809d05ce15f40508f2f0c42153c4a685850b1e16443f089490f2a03dc2fb809111561b5c5d0881b1016221c4098845098213ec1fa83fb173603640b789410f1a0aac49e82270d0a08244ae8c3d0ca92e6e07f89710bee23c4048819b10460a943c6c78d0745130633c817509f2172426084391d260112471c645154203fc4b885f515361f644b687dd12d20274173857d01423cbc310854f129a19e42c287950bee0ffc5c6850102ea18fc478809111b61bc444542e78c8a17d454d8aa10fb225b43f089490fba25a407f897117360f44471823114e62582118c2311282027404d84f1016a04640908c2101920b9c5aa8500846313dc04e809b00fe01f416c8b9f1daa13c405a86c10232259406480f50e2e140400a83f50caa08c410848e38bea2e6c32287d912da1f844a487dd12d21e9407f89710a9e253436083df12ca25743bb88e3128a258438b838712820bec5eb893d05560d4c1cf4bd78d0a04243264a9b92a2151454d4b9b89de2a8632287d912da145c28e8a9a91c719143ec896d0bea0f444718a731537028404e89510c8e17543104a73813a026c28e8c2f09e2140405a80c90231238e32287d912da1f744b486610bea23c404e809b012222ac28b85450a9e25444a683ff07a613ec28084f1019205d405280b5022e2bbc3218d5d150a24f418d89408c8b17d407b80ff12e223c404888ab1c96393c28b85510a9e25b44a68a9b14e625a433c86c1188a25941e984f1154225841ff8b8d0a0205d405288e312822e6c3718645193e07c45428801098237e25cdc5a90f452a8607f897100fe01f404087170f46173c3ba8d4094e7028404f8ba50142027c5398752953703fc4b880a1013a15f4797862494e717d4725854f129a393c1ff8b9b0cae2f5a471c3871e890be617c8ac49117203444585c891b7129c6e945f581fe25c43c485f48fc70c4479a45f58bea2fbc49c45f592a217d44b68c7f01fe25c46258f088beb24e407f89710bea1f8c3b889750fc23cd44a447e381fe25c47278c5e8beb0c2c49c40ff980a17d43f387e312da1f4c3d2809d186a028407f85a90c42236c4a88545127218ac550833f1ebd236e2fa87a5013a30d405087e312da1f4c3f380ff0b52188428b89750eba25a42e185c50fd625242fb8aa1067e0c1446d80f71ef9236e2fa87e312da1e943e9875d15420cfc72f48cb88ea15c2305c68514e517d65f48c350f26182c2fa89750f6625241ae877d1289182e3b080a1013a30d431285a91c96145c04d8e4f0eba2e045ef88db0c16232c4a684ff171a238c0648961016a1c5c7bb81168beb1d744ba8c350f260cfc050809d0c4a16a404f85f50b96254460f8e4b0142027461a86250b52257454d83df129a153c72f4a9b92d2145c4ae8be5019223c404e809b012222ac27784f31ebe054405a80bb1272045c2a782ed129a388416781d303961b4454d4f778caa192c11886aa8beb392c61a8793067e028404e862500fa02042fa85451cbf3d7c49c4aa1986a257403f807d01022a846a08e5f0b521e4c3f380fe9cbf30d44ba80a1013a188431285170fce03fc2df8e5f12a12a8661a897512ba23c4048807f00fa22ac0408f770f2618343f387eb170225a44a485750ae219b423a83050efa251409f88890366097c35b872d072a08340e081c31e02363c31782d30da20f645504f7d91e202441cf83a11dda0a9470c40ff92ea03fc6024f77814202747bb8620986b165c61a4f7b967624f27bbc5cb019a254207fc7eb129225a43368f770a2e183407f894105f603ec3cd86f305ba0b6c0648f7b1272034c4a88541129a14541ef83f50e6610ca7bdc51711e2024445585450a9e25444a680d901ae38847928a81036a200a07fc9690cda3ddc31587eb12923dec4a885170ec225a43cd86e30dda13ec27f896107ea192c32a81e5041224f4355830f0556153c1d2822901fe24e27bdcf770a2e397e2a285411272397c4a64f799c522a027bbc62b01fa028404e807f00fa020431080cd12a23dd62e58c398ef635025ffc2fb17fe0c4461c473b8e76181a7afc30b16fd3d5e2bf8d409e9f1cd41d14f4d83ca08f27a4c13f06793d1e12681b89e8b1ddc4a24f438292) (ReplayFast.packedGroup 6 0x24844a6830d12ea2f7c050809f17022a241fa8c290c7d2a26050809b08ae114435083d118952486186897517be259431580fd017a24e407f895911e2028404f809111562e041738ad903a22ebc0e981cb127a1e4c3a98321067e1b8c5cc89490c820ff43e58ddf1b26373a471c971048f0c344ba86cf17ba25a205ec62b017a03f41238969061a25d405e87d10eb225b436cc30b0f260cfc5bf40bd848e25a4186897512e202f43eb8bdc817b03fc4ac858b0a62091c4b4830d12ea0244455896d0f7a1b6c36c8bdd0fbe252405e8aa710fe2f6c55e40bd817a13c2123cc7517d20c344ba8baf048e0c344ba862b01fa3d7c19f853b8f3a1e4a123c0ff12b214f405f82471b522532123c8e3085603fc4ac82470a7a1d8418689750c5603f439880a101361afc4b286b506d6114c3538219124225243ea853a91c703fc4ac824712c214f418689750c5603f432c808100c20fd431f86e512ca172454484110d6e238c35a4a89810217d435a45c987ea03fc4ac807f00fa02044a8842909f60f3476e42478b920c344ba8a890e2e091c4a680f70c561d841858a9b0d2238c449e4a9b81fe028404d80610c962cd4209855907e21162544c965048e253418689750142027c35f89690e1a1a243a84247848e17262e4896c87bb01fc02f808100c21c5c35b86b50c9a192c1e682031b62108c4448477027e2c62123ca9b07ba252418689750c5618ec12387d5175e14ee682879287bb0c344ba8a9b01fe25641ee89690f8e132429d807f00fa02040cb86090c0e16a435f89650e2e1adc5c2894515123d5a54dcc2707bb2a6c18689750fa225c407f83dd12b12a6e1868ba312e9238e23b85df0c8a15d2381cec90e050e8e3868af4861b0e8c4b6830d0cae196c471896112722e44607830d11c624e45e58941074625b433689690ce6253432d89610cea24f432b80a1013e026c0e18bcf047a07945e180d312a22cd420c87051702115a186c3a312da0c345ca893c861b1df44a28c71074625b454d893906160c344a4835d172618ac07e830d177625225c9c3711282027c04d82db03ca304411c4a9b861a25243be894517aa24f41908a9b17252f561d1896d172b1df44a2830d12921dc45ca8091115607445dfc2cf05a618bc13a80c1090e3c7a54dc3a312da0bd404f809b1536070c0e88cfa97770ec43c94a9b813a026c53ac2d3016a30b408b48e3874625b418689490c56017c32b8675127a0c844718bce8b931d6460f430d8142027c2e48bbf0dc60c3454d893d061a2efc53a89610dda25a437180a1013e1d4c3b1875094eb172416c830d1802305c4a88a75177e2eec37180ff12b238444a6804307be362c21b84c907ea25a4343864a95372f544b086ed153625a2600c0ff12b2300449c830d1d6e162c11340f381e6084a600c30d1802258460f87590619300618680ff12b216d427b8bbf0142026c040863b0dda25a4484894d0aa61a7474f8e9908ad2eee07f89590a320b6407f89590a62305a186c0ff12b225b429780ff12b22eec4a885b50f7225b418689610cb62efc37e86ff0dda25a43718c19180230bc3038603012222ac27d8b8d0c7a253426686a110fe24f46098d78985f196c07f895911e2024445581950322208c5d084fb0c7a0ffc4a686a1127a304e1878f0e980303fc69b895897ff03fc4ac807f00fa02042d485af1a8230bc2ba4bbb81fe25643dc896d061a25845ff8939032e0c445df86ed12d21bfc37e86f70dc60e643ca88f10142027c0488c130ea61fdc3c38bbb0dbe300444688230b763632609c48909061822600c091115635a25ffcbbf061a258437b86ed12da17240748c1317fe3002609c5c901d225b418689610cb61524626894c9803027404d80911156046408f80b506363dcc49e81d11bd60b5c243835106a635a2186c96d061a03fc2978958861b30f44a8896d061a17245df86e318262ffc61a8511083225346d48c4d18010c3661e895112da17245df86e31826145c186894d188624e40748c4d87be13cc1ef85c9013a026c05a81170636312e611893c851707441454c43987a254418680ff01ee1572186c0ff12b21ee45df86e3166a372c2a4869112d224e449e82ab061930f607f89590f7225b42e48bbf0dc618ac2da8523187a25a46218c4b032e386a625c94d01fe256429185b50f7217245df86e3182602444558d8d1b7a13ec1fa864b0caa1a440f2893d061e0aac7878229154e20440234c4381fe25644b68523085613ec1fa864b0caa08243554c3d92da033407f84f7177e1b8c60c86890aa9304e32b86751ef52efe2e48bbf1797195c53a8951074625b433a865b0cda033449e896112d231dc59d4a758cae18ac02f8a7512da304c4b0865f127a0c745e588e391c60782609ca7512da2f54609893d0cee253253ac6570cea196c339893d12c229d44a64c3581fe256406480e9188624e2617c4750c8930860f181c0978b0c0c79a4bbf977e0e8c4b64bbf977e25842e480ff12b21ee431f879b07ea16a42da89510a2a142c06480e90a2e315c49c4bbf8b9203fc4ac87b90c5601fc03e80810c76091c5e2893d17aa08244b687790f361df44b2877b0b5216d44a28d4112a215d42b8813f08ea0dac3228889177e07044a681c31e492f162e4862b04322f1260fc9710d9e25a43438c4c97af14646504bc58c76)) (q (ReplayFast.packedGroup 6 0x1860068b3080bf00445ec405d8a5e3d92006c8ab012223c407f8959017a2574006894d00ba1d743ad897112da1f141a9858b060a14bc1ee81c309e21b7427783d10c721a6c6ac893c80bb02f44ae8581129202f44ae805f127a237c07f89590a5e02f44ae800d129a1a6c04f809d0136162c02e80611282020449c8321048609040e181e505a602d465d8ca6810302f44ae80bf181e13d40e183d10c7101863bb83711289017607f89590b16018402e87870b4e14bc05e895d001a253434d80a1013e026c17682f5061609044a0893904120b9c2a485c9153d017e07f89590612191424089710a5e03fc4ac858b043202f44ae805f187e18e202fc00d129a02f44ae80a10136017c04081c30c6e077448c845908a600645c086b7181e24e412380cd0851191e2d984fa8c8b25243228b89017a2574006894d06121a0c55f89608c8b02f44ae800d129a1a544b4868312c203fc4ac87c70cae08644ba81e70dda25141b88acb128116461a9823185de0b3a03fc1911779003605e895d0eb600342408970801b25b407f89590a7200341e88f3280fb02dc169400d80fa02f44ae875d12e218e40e1875b12da028404f83dd129200344b487570fbe317a006c0bd12ba1d744b8875b12da03fc4ac858b00fa18e40e183dd12921ddc4a2800d0c8e1cc43608bf712ca08c41bb807e87bb0c141a982ce80ff01fc04089750e5a1adc5ff86b4846302f44ae875d12e21b044b2800d0c8e01f4215823107ba317a118c0bd12ba1d744b886c112ca01f431c89190d6e033638b8c5e801b03fc4ac852109ee01f421580bd12ba1d6c4b68555001a25d405e895d0eba25c407f89590b161d6c4b6806100ba169c5f689390eee2ed465e407d817a25742c0807d017a25742c8867f12d203fc4ac87c712a21d84290842b017a25743ae89710aaa1b042c580cd12ca302c5f689750e2e16a449c82310f460b9c1d889488b2301f44a8896101fe2564290842b0ec2254405e895d01fe25643ae89710aaa162c5c38a73127101f605e895d00fa25a4349869712da24f4184807d12d202f44ae869312da03fc4ac853911e20244455859112821d744b8858b0eee39fc4a283711291164605e895d12d219fc4b08697157e24f203ec0bd12ba01f42c0c75b12d901f605e895d00fa3c8c4ba407d817a25743ae80ff12b2132429c864512921d84398842b12e21ff436086d512ca01f42c58bf680fb03fc4ac87c709ee191c32b80bd12ba01fc03e80810b521e8c63386e312c21cf42c08d410ae215d423a86b30bea2be405886330b2222222c0c0ff12b216042d685b10c1206545cd4645890225c43bb894506ee317a240c0bd18090c3600b8140848f028404d854908b1089e05f82f305a103f621985f9171902f605e80fd048e089a07ec0bd061a25d43e787d7184d02f6186897511ae19143e88969017a24e424088e31282306c47380e901fa2542473c07f00be0bac3ce838711cd03f618689750c8a25b405e893901fe256429788e3128218ac07e807f00fa017404080c901c23b045f28d410b52321c2ba4a758a463b02473cdb10d6d238e471893d061a25d446b86450faa25244b682fb090202f449c809d0136074453a48e3861a25d446b86450faa252447381e511c625b417d84810fa225a43c380bd1272027404d82df0192045c60d80b50d5a2a6a473c09b013e120411c81c3061a25d446b86450faa25244b682fb017a24e404e8a7491c70c344ba88d70c8a1f544a4896d05f6120404f809b05b6079411c81c317511206186897511ae19143ea89490f4a02f449c80ff12b2027404d82ed11ce251453f894105ba0324571893d06822e3c1688195016a0464471848112992b8e10c832894ff02f449c831b1a5e24f2473c30d12ea2e7c19782ed11ce29fa544cae308a129fe186897511ae19143ea894912da1f444b48787017a24e404e809b0d7e2a6c05a8ef0926b100c31f448192da03fc4ac852f11ae0c344ba86450fa225a424080bd012222ac1ef84c9087636b402248e7861a25d446b86450faa25244b6848105da363c07f89590a5e0b6419482190fa225a405e809111561b443698aa7102201144718aff1299238e186897511ae19143ea894912da03fc4ac893511cd19164b886cf11ae25a44b888e30e7e0c344ba86c712ca1adc60e87df129225b403f807d01020c141a987750eee0b446a0894508ea097c3228889070e250453f82dc91c70c344ba80a1013e1b1c78b8750890325b418689750cae196c3368b4512c212044b448d792da2e0c46b88e2924303a417548d792da18ac07e8a89129a235c49e81d112422bd44a08da10fc92bd6186837d12e924861868975129224846978baa91af02f449c88d706420c6c4a08921861a25d45d780ff12b224844b489490c5603f43c388f10122017c02e88ab0a5e363c3c9833f06ce1f94168832f03a602ec0e386bf0da22e84277857f10512a6e6c780ff12b214bc186809111563dcc27885890afe207c41048d78c5603f454d830d12ea02d407f89590a5e235c2784abd802a031254dc08100fe01f407f8959017a24e404e809b194e048406485170a9225447608d41061a25d449089690c5603f45d94a8992da03fc4ac8539124225a426480bd012222ac1ef843b0da62b640e88045102235e42774921861a25d4050809f174a) (ReplayFast.packedGroup 6 0x32ee2bd8af90ae2322e0ad8b90991332243dd87bd1469322651b87c114b5321e3dd87bf13e131fe14f821098ef005c00a83f100d6078263ac7b70f3531c66378a650eea28b2637c7710ef628aa62fca5d0ee2297a62bca290ef6298a629c6bb0d6a0a6c1304c4d801a004400780131131312e17d8c3a988f0a641304c4393de1ecc52a4c3f9d56298261ec9cb0f66277261ac1f11d41184619187ef0c2130be25883cd08ed30a600c847104c5309e006846d00da16640988574824b2a9c40180b9024a02aa574c69115d12e460bf8b90983f06246004c1b8cfe193260cc5330ce631ba60bc6830c99304e09b833c982300344aa8c0b84ae1ada602c5d31299239e35088e6980306042ba4bff8fe632621aac35505520e7a5f4c1ab0c4d1566025855897bf1c4c3d14bdd857e0f025ecc00d1ce62aca5eac18501652f3e2548df09797037c041427784ee0b0a5e1c547048d2ef6107864c97770624326864b176b12dc0304bb38dee2a825d7c47508452eae006869d09ba15346ea861f064a0c8c0268ba59d3e115c1e48b72973f1a742a6844e970b123c23c4b838a3216ac300493d93aa07444cb4819830a0e423b5c57b0ae2056c0a047678eb61d64285850f17121d8c5c18aff168620642588247079a11645cf818500c21dac4b0829905261d9c071804b160607040f1806b170a11e23b3c00d0a1612c42878b890ece1d8c3ad8759127a01340ee8015047615d40f0848f1747019c2d34b9f8a16143c3ce8b8897371d6c5ccc777172b276c5c9c6cf13a92e4605881409713003447e87a29707027c3ad8b82970b1adc0c2829912c12e0e5bf86cf17031dd45104b7f8eea289a5afc66f07be14b46234b45817e25ea4b0c00d001e322a4a4c58b0b0a287a49ec76b01e122fe07180c502412066287809f0eb615ec2b8817f0162056c0a0800d19fa24f464083890972004c581409f8eb61d645228a4f013e28e44b087d70eca297432c879f1032282429683df09922c6445f8a1a90331d6404f89610fae293c3cf8a390f4a1d8c3b287db13ea297440c8a2b16861d6c57f8a45089e11644a484b1079a10a42878b7f0aea05fc0588945168a01a45af4b4582fe251423c871f16892dfe3b2850f0eb2123c23c879d168b1adc0c28299128925264fa8a390af615c42be815b168a12e435a8948968b2d14287817f016225145afc38902812d165278a1b0a32010432c896f125e35ac2788c611b36264406081c7009626b4155830104552d0e598857b0ae2056c24985a6966312a424584e29633146432c83ff07be311a57fc36b0af615c40ad84950b4d20663ac857f1032142c50d85ab1212282428c8c6107a23544227481987ea2c644e38aff1436146440c4aff8afe358457f4b1987ea0bbc58c85ab16612c661778b191663314c50d4b198a3213ea57fcd6b13212b8e05f83031eb506c60d781b102ba25c6025811c92c325843ac897114ae2b8c3d182a10e2625141c58a8295c7062457189450bc62bd63bf8a2a95c70e24541c78113bd25c63ac897116ba1c1c0c48d13128a0e241bf89f516ba06243838399072225d614c86b692e31d641c7838d070e25144ef87130f46178c4b4c783145525863ac8a4f013e28e452e896912e2271c541838d0eb225d450d838f06fa0e1c4a289f513be1c743e687a31b5e16a44c8896d12c12a0e3ac8a4f013e28e452e896912e2271c3ad8a45135a0df41c389f51a5e277a4baca7f0ed525c63ad8759148a25c450d8a8312ea26b454fc2f118112a0e53f87591506251454dc381071627d41a089de95070e244ef837f068227d24bac7590eb629144b88a1b14fe2a0c1c489df06fe25d44fa4a838eb21d6c522894507020e2c4fa897513bd29fe2f38a738e3a1e8a4bac7cd1b5e26442a58cad141214b41ef84c912ea0fd4561851092eb196421949718cb225c43d186e305421c744a2838113ea0be44c88915135a32b45a78a0892e314642d484fb080e10142d4896d1412146432c896f11d22f8427f8991156a32b432089ad05e2074471e496d8a322e324b4c75b0eb21c9a4b2c2a10e5125662f3894d882a142a04fc759149e1d6c52287d9129a1e8c1508959128a1c74389809e92c332b450449598fb225343d186e30eb224e450d875b148a1d841c0838f030a05ec1c589f50102277c1778959158a26424acc959141225761ff865d0c7d256665289519a5e26b24a6c7590bb206242e7894514560e243c189de92931afc52b4945801a0044009800f11d5250622a845709220fc249cc7d9127124f635a8cfc927300342a185d50a1e1e8c28588fd830a2b523b5c00d071e0e3403080110026003c5818c8b0ed60baa478c04b0485239e025824091c70a7c02f48df81de143a02fc00d00bd1c9e04f8a448e4b1c9404687268dbb008436e48d79a8a34e239dc7cd0e75071e01181c6915719a45654463806e2a0a1f4c46307d1229e04a8e00911323646b2487d8f6a2d0a068c51f01a11a4e180887c8c8b1f2474946378a5a356a2fac4bb1a2517263d98c888b031c4476144818e2e1952173c2971b61091e25885f4837b06f445341dd81623a1207fca490d82292a066c4550956116205ec00d0022003c009889e81430034008800f002623f204fcd3f14ad02765af80908137361c52a4091801a003c0098011125102064e387591389))))) (q (q (q (ReplayFast.packedGroup 6 0x4106654877d13bd40fe4ee903d9ebe25ea4bac2a112e940ee4d78a63061240e64d78a51157e272280cc01907e20dac0349018a06f2994817d02f148d40d66549033a01e2992818ca65205f1b3c52f502d8fe61d4a80cce03002a4062815c38f071a00420abc1570281406e5378a071432148451b4ea99d52298c80d8a64979328745288bc914152f1e3188bc6a053277c813c78114ad3a867508a1aa04b1b045305023823a047c0ae80c4a04328c44eb89ed1b5e262280fc9db13e228d46d7898c9abb35744d04f2386fa3c8a80ec449087e142a80dc7bd14752f1e5e3808b06d6005400c83f100d240660a08578a02f18bc363901583a2269a807c7710ef2295a754cea9201e2982754c7a70f6228e261fcea9187d3fae51f86f714792f1e3188feb00320f4432b83f106d60fbc03584910d121a845e350139a0e29925e3cc81011a15e42b8833b0b52178c25d8bc71841308e3178a46978f079410a837105861d4c3d290112026308c5e38a3e98471e6c37b8c23134d404e4d28c23147940464d78c23148d403e3d58a3697eb29145278bf5135940365328a1b0b6a28e27ffcfff1421402651885b514253ff652f8a170b6a28d27f5cffd0eb63ff47f580190cae0fc41b583ef00d61a343519008a0171afc5245009990215e419d81e3038207943ac8cfd14ca295c5e38a4ea00f297c3d689f0a007400c50e50058ee21dcc52c4ffd8c623ff2801cf311475400650c85b5146d37b651d8ded14c53ff67f5801907a20fc41b583ef00d211242258ffc9fff16d45174ffd990200542b885790bba173419b8a671fe21e1c3c980c50ff60edc1d88399024237ce5cb8df29ff72a8c5174e619422398450b4df39be63fe64c586bf130d3fae00c85e31fd53fde3e187c113d13fd67fa85190a3e26127faca0f0a6226027f5c57108ca3faa7f9c305157d32266448a5d14c21f1c51c4ff199fa1c9a7f7c6bf14893fb652d86cf14c13fae31883f09fd312441f64fe785da0bd41758eba9fcb2a1416d4eb39d6622727f1c06d1fc311b435a4fdf82fe02c407a4be98fe62fa27eec65b0c813f6e297851d1476172c50e4fd983de1bec3204fd78bae174c7cac0111f2939d63f98e749fab124424a86289fa70b0434582409fa315f45ed4fcf8e121c2c4b04ea99d5227cc3d68a629f9b095435d4b6789ba2d9a7e5c5ab0a4613ea7e4c64b0caa1a141084fc781d614527e2c50b0a1e10840738960902b06540cb88149f8720440224fc18d7e270a7dfc9c31f7b1b3c4e34fbb8d0a19327c8c7c9061e35627c1c9c10d7e26f27bfc36b08a538ce2f485e700bd34964ec86c113b51e8669285e70bd21e841c680908f431e84692cf7f1a4a1e8c3868e329eff00547c8838d071e3e0a692c38d071e1e747bf8f830122021c6928fab85d21952719cfab16720df47da8d33070e0e341c78c4d1efe003c050889b1c66006a7d5c7a516720df43d18fb5071a0e3c3868f7f001e3eaa7dcc13d01793ede07485450a261e8c1c78ad49f6b0e341c780129bd31a446f44fb38bb23bca7d8c6bf14213ebe15a82389a4b004c20d8d249bd31c846f44fad84122ba27d5c0a10f92006a438c70d10e13a167428a109acf28846b38a249f5322747d3ceb911493e9629b853312fd3e8e2108c8d07060e140484fa191c619427cfc6850ca13e7618a8b0e9f37082418a868b11f93e6654c87929f2f1eec52f4f8f9f1e297a7cac00f0026233a7c9c4bb03120a8400842a784da0a9c1154f8f9f1e29627c8c0ed0a293e3e35f8a469f1b25841754f8b8e361c644b04f898e1e1c444b04f8793ee1f2452f4f8588ea314a783cf0711493e0e20f84211f03003c01f4f7f841a00443908ce09efb057c0d64f7b8026003c00889009eef1f2c0504f659d12003c0088f5b8f8e006a7abc9e50f96283a7a7c80f00913d1635f8a3c9e6b1b3c5274f33848208fc13e82c68087010c08242c584fa0b12797c4ab08453c8e3fe87a29e2f01442aa811c9a4b349428a4c278ba2309a787c68b1d613c263a482829de315d42b881371dbb11b40364ed7863e0c740264ed593160c444f74e918c523a4430f4ec98f021dfc4e84b838afe2e0a761c25b00213ade1d687a10c493aae32a864d0d06108a3a3c7470c453a863608a149d3f0d6c1ac806c9d331a0c04e4e9386c20d7c0364e858d9e286a136c27104d90bde17b8ed69cbf1c24385800e9c9f1ad435d829b0e1233ea725c55f19ed390e72189a30cd228f2721c65b0cea269271eca450cea26b2006ca370afe28a2004c00d0011325e0068c9680230034008400f801a003a009c00d002534960068d24991b00346464ab3801a2aca54cc00d153125560068954809b0034026404f801a013a56ac00d15a901b6006806c9c47386c52287591485386e3ae875b14c1384616782d30c5e053c243881a9c03074c6fcc275059d37c6344870f1bd3105c3274de7801a017c0078013002200fc3274dd38e1a0e8c325841700c12f9e18d8be6986f149c61b4db1850207826d6c3031d05362e00680131bcd2ade00685e30bca2ada6b2c693154d35764dd81f11461356e31186270926138269fc6011c46390a69cccd90121341628585150a9203c2234c00d00da255423485708aef00341b0835f066e01b44aa846d0aed33ee00680131bd123f600682eb0ca223f43264cbd896a) (q (ReplayFast.packedGroup 6 0x165c80390c90e4a430c84390cb06e6004c2ee84bca19725541af83950532142c2b5833ca1870e0c8619086a19342ec8435007a10e401c28550c581e63fc2845ca5d0f9227d23a1c3890bc6004a225c2f5137903ce85c83cb0f520c34865895501e60b9612b86ba81e7432c3d4830d12aa0d7c2ce8597092a0fcc35086890896112422390b907920f2c00c83d110de03cc1b9908b002612ec0ef857b06761d0a079c35f2192195c86690c5072a006400b8385035e0314172832d01e5433614c82930506070c611862f2089432e3d490b907960f2422390c9219615ec19d8a9d20651d0e7848283164a1d0c25e8012a1971ea485c83cb0792111c8648189206625d453d8709002543261c4838b0026178c38984bc90df062443750c79492269c55f89c0a18b430c1ca81850312144a861c3850a161774860c0110c6942fe2ef90bb15aa1e8a85ed0bd147229843e589f4a17b42f44f987c5146d42f63de87bf13d142ee2ef850aa1730c343188b72a16f25d412b86b70d7611cc39650b5830a2582859c25705051ea631887a8a16315a435a84bb0e5942be0f38c4ca15b1ddc4ee50ab85fa2afa841c01708ea420a854d0a9215628d43db89e8a1571ed43dc89f0a15328ec52f87cd13ed429e3d987af13e142962cc806ca00f06242ee806100260a8432a4d258eee3492610d00718414236045908ca1470a843d150a18382021284fc5370a3a260284eca3714b61f344f95099a132321c52d87c313e5426e28e84eea13327d453087c914b9425e36088a4a10b12ec00947a98f520c348428569210206245b985f50025338e12a8ce3002142560089093928a003c7595091938e293c55f89aca11f1ddc4ea4b2585422c9270bce17147142360468396a113271c4fa8a4f122a26b2437c08b030221bc2bd47a9861a0f441b58b73002e1ea4687857b211240a2845c2bf186542262cb857d0bbe1d64843ca6709dd42161868b7306d6005c841c57b0f53056c0c08140861b18c43d4830d06d61aec19d85788f5318c43d44ce599ca003a3d4c30d06d6380c8408f5506d61ea2840c2a10d690c36318830ca0ff003c2598f26a0fb295c4e38a4f18a226b283dc5150a16152c0ee504ba096298283cc51d1ef541de395809082af055c5328a610f5e297283acdbf13bd41ce4ee90558efa298a686c9b71a1a2672803d00720aa1f0c4fb506f8efa273a829ca0b143a2e34528504b8d82296a172c11905ca04827fbc1e713c13ea652c86c114bd37ce3bc89ee962f02341c8492d938e286c66a89908e930bd44e446358bba004c21fc00f16050fbe49e862e87533fdc4f887c514690c361b5830d125a41343b1830d06d624b42b8904d0f3e1e1c8258e030c6a0f4421f874907320dc41d487eb076e15e409f8cab07de004c2ee8fdf14ce37cc08d84490aa90fbe1f78b1708922c0a3a4c571209a1e7c70187fb0b9a3ea221fc30d06d624b42b8904d0f3e1e942d487872096380c31a87e90e7e1d243f3839520de0f0c00985790bba0cec19b8137195606bc21f83e50d4201b40ef8282887f1cc421f83d10cae0fcc2aa847b20e6414c0a28779140629244b68a14a0a7299c47689f714c628745288a0b060a414c64750738cae1a2c32a805105d204648089073148626ac4c78e351c6141ce699877920e3269c51f8e31131541be1b583ef089215e409f906d96062c5a826d04d0f253c563478f14a0d7003c00d50698a5a283a828ceb311d524b631a904b125a40ca7d4c013001e3ea2496c36b1c062a4c496504b861a0dac701843f0c6a0234150829d06e60e241c185790ae204fc19b85a9010a0f0c819879319561d6432a906120963e3c3fd90510d4a18343098fdf08961de408c8a1513823afc4c5504b8f4a1e1c2d4843f07a2195c39887e70be6412c06488b10a22145c22483f308f6414a833ca6320c71de452a50539cee418c829879b0ef23fac4f781d320cb363c6b450638066291c52c8a3b13ee18bc3658d8d03962e8440080a509e5418653689c505de27ca825d04b0ef20b744e0504b85ba2722186c30d209640a2546d05d151a296c82fc7b11469417652f8a3b0f8e298a82dc9d920b3275435f89da87530ec41d48792a0af1fa461983ab0f25412e1b58e0315261ea63d48578925b004c0078d1d12891ea6009800f125a0fc2186c36b0af21ea42b8830d205140d60ac8b90a0532f1c7cbc77d0ef227625e3c9e10f022962186c08906fe1e7c3c98c7b02b20c341f847a986d615c47cb8ff082af2f1c53187a914b502be0578156a03329744fa87cd1471343e68790289f2f0a4c15084470ea61e7c81a49518a66280a248c95113e9111e223849107e510fe21f83c907dd30865328a5d0f6e27d25e3c7a71f2d18d65e380192032308431a8f932096004409e81890ae621bc236825f07da1adc34186950e59412e14e825984b207027c9c38907160042610d019178e00641e883f106d60fbc034806b09221124225843f0ae206247c9801100c20964105904b0d46308282ac7a9200d412e0c4801107060e241b9825900c216a464080150cae412c06281c10386078c11a86a120a217cc07a811d1d221e947c790538c5e3fac3cd50518b9615e43fd904f866e1e4a826c3370af1412e6409032a093296c823ce09148541163bc8a3ea087402c5255033a00a40ca80cc6312031) (ReplayFast.packedGroup 6 0x121c73589ef0fd241941338d7712aa27648e1c35d0f25419618486df111e207c06082d29c230744184862f07b238b47008e109cd70744184862f090e3c04832488d8612208c4468e010dbd38467088e6b05a54706060835105ad46fe2a791bd82ee46ee0aa81aca37313742a0861ea36f1fcc26e85410b9639cc852861ea36b268c56589bca36703b4208803e81ff03fc52751b18a66273281dc75d207546be60f8060a35b270c4ca8f91136514362e585410a1946ae3be89dca21b038401d4f539ea6111628a84450a1d3d4e07680ef007644342398f530ed545c617a89b4a07740ec8b890c4a3531ddc4f05171a0764102863d0c30075317e62f8771149e27d43768c74950f0e2c1c38389001e431a12cc6950d2e40ec12c863307120e1c1c5821522ea30c48b885e3150e07028bad07f159d45c66c580131d7602f467d8961114600fc57c8c351201431e1c4838b1861362e8ba8a9298633aec05e8d8b215633ea12cc697207618cc12c8c310fbe0e1c8b890610ee6431a618d0a518620ddc6744c31a34e0e1c1c58f931861469e2f18bde98630e241318f49067a45b42b58bdf002509660358ba30b9e1f743d18389070e0e2c3a0871304b230c4009916ca3131c4c3a9503b8eba40ea892c3850706004281dc0f3207640cc8d19125233a233c8c48f5312ea06247ca51a592ea06248c651a3a3463202892d033224a3d4c4ba818923214496819903b01e61dc48ce9189224a23ac8d1c47304be468635b919f92ea1cb28c4c13f159e15ec85b897508da11cc0369189001d467623a83cf0d6a12e4891519b9902097c0e084730d6e0a7c396519988220f3a8cbc48f0b4d4656852917f8c4a1134311503b8d2e40cc8bf8f6122f63e541c2903aa32745ec8c8c7711289463e3b88a60a31306148c4518d801e362a8c5c8cb11d546260b280b2a2ff45fc81951878022004c0078f7b0a4e228a8c2c6b704ae460e8528ef0a303109428550a58b2a42928bfc6971ec245ec3b8894506ea0e148b8517d848e14528bdc70b1dc53dbe00989611edd45e65c68a1ca2ef07140f581b8a2eb11bc043517388de004a5d1c06b174545162979144a0fb1e9c83e5171949e26b453089f51fe6271a8b7c28106dd45b647c889f11e642ac44d424f8af604fc129824f007e106c8b4516b8d023fc28b4c013027a15ea634c50b0a8a31a2877c05121dd45968b28a14a2cf362c84d8f7aa2cb426c52a5163807e00ec28951618eee274a8afca2f154628d282fc7af20bd45763e389f0a2b7446c53051598bba1784009515789761caa8aac5cd0ba2004a8a9c58b14651d1e3a38620a2a327ac4f786bf13e1429e7c38a6314b61edc4f94f87a14e3e1a8a7d14d14c627cc3dc8a36a29b45343d987b113d1453651d87cb13ed452e7968a1ca29327bc5198ae31315451e86486aaa28b14cc4fe51439406292450a89511719450625684bb0ea544fe7018f55227b420400947c18f82006a89dc57906721aea89cca55147e269c4e081d10fc944de25b84bb0ca944d635f89eaa267094c0e04b1196222272898d00b147944be0e889aca25b1afc452512b8fe6337a68cc9eb0d7e27ba12cc01104b234641488752a253284c4ce8a15176626da12cc2590021449e3838fe2a24b320404391238d6a420439651218d7e275288fca4f148a29744d689c715431bb45504c25a1023d546125069934627ac48a89bc9c2f385c51a44918922291280cc3a92031353e6a7906913f1447684d89e49893293c50d8a5d14723124504508b8eee27344eb8b4f139d321e643908aa237426c50d51198eee265c4eb88ab136103f62978a1d21360ffc07e4bc98b9615c2437ca51135e27240f88bc88a5321bc294852b13f1445e058803aa22b277c2c589d2a227400453151118efa1dc44ef510f82d201b27aac4731ea90ace12882b30505443676190a09ea711cc7a9510b93a616d44e75109860a27da6cccd9913e1441e62691058efa3e52881c5f90e7940d62e58575206a144a86ac08b21aa17842ba5101a1fe174486a8574a1ff11cc2e68570a1431adc47190a10e5943f65188b4f13f943ee50a8be1131543e64e990f78f0228ca87ac26f0e79427e84f8a190a3e263a879c777139d4376007813521b943c66b28a80a1df0ca408b4c3587fe30d2876c7bd128943ae0338135010a0982874cd4512ad439e279815109dd4396048820b125102b6056803aa1c726f47e0cfc113813efe7df89bca1c30bd41858978a1bf1df44ea50dda1a201b283acca920e9436e86b86ed21b31df44ed50d78efa275a81bd041206d4356044872d2121434e3bb89daa1a31c7c867c2510d6d433609d8082a1972514759c0111d65432639182070ca943166548a64a1873b0c35b5091826204ec848806c815f15c40578578a173003c67d8c4d1b1622741a68e7aa123365c0415087971a2822057c183015d42165048a4f200f2d3c50d486f9302149c4bf47a9946e14c44c743ef87de2752392c00f028118c653089ad138e0bf484840f38c6203ca1e5c3cb0dda1b9c52443cb94961bdc529430d8b5215ea079c7a921720f2c079830d092a0fcc34e84bd8eb23fc2079c63101e5111e14c8293050503ce3d490b901e60f2e1e586bb12ea29ec19d857b03124212079c30d092a0fcc224844701e642e41e483cb0f5215f41e8886f218a))) (q (ReplayFast.packedGroup 6 0x437c0799181183a01a403591d10e823f8a8c0c9550ad20b9282bc6a12302415c50090d711b2257c35687870e62195c8cc8a310c6e483282bc6ad0f0e1a8410c873120ae1df445e89432362483c4e650578cae46048cc914523be43a48cc8e8b0cae2bec35687870e6234dc906879b0dc61bf437f8fe10e621ad423984df20ae4822906cecb15b216349065209a412278c7008d8f154e216c54082af176d46663f391b7230f3a4c3c951818afa25542b482e52331418e2949155003a40ec8c086570d421ab43c387310e8e451457d90e90efa3a2c83189cd07be3c9431b9186a0c71a8483151998efa400676589cc8a5345542d48529242240042cb87e7236e232c3c98a99233246aa908c52922aa16a400e86a12422232c2ba857108da091c909873f2122319447980b10a29484e2b8846d0aea232c3c98a9902b214548cc8b90a42316a44aa91ab23b30af48f7835f240914a681d9155003a14a42d49181a3b2437a80dc341060a0e7a294c5a90d42195c8c085290cae1a848c085a920361d1c804501b8cae16a435687870d421cc457d87472036482c74583df1e4a34dc8c3d0e72419406e4fc85b513f91d1e35085970fce46dc3c98f6120c615d40ac806d04f61adc3a0870b0c4a05dc39245298a2e14a480d85970fce46dc3a3861f034e06843a084d500da433c8c351818b52460435687870e622bec831877d139a250c907c3df1e4a3b2c8738489241b09cc6b45063a3de47541af82bd04ae418a8c0c517228a165c87f88cb2301482e04c8093129e0ffc21c5209860a45c41b889e2a40f0fe41e3449f894a127c60c51b789b646da902c2571e92075c47952038dc62d3a632cf6118ca00427c2c0191f09319638590c284ab11d463283ce83af075c12a8282a403011421d51ff864206ac1e051fd8eee22628fdc77713ad47e63bb89cca3ef11b464051f588da059403651f38b1623d28f8c1cb1b9d2f565ea800ea3df11d47b0917b22d12ee63718bb8a3b745ec008506385063d240e181d71e4a228a556c1370ae9007600e8aad20c5473e6c68601154e126c43f8e5ea38b165c3f384dd0c4a1e4c30f815f0a9e15d409e81ac955b00745568f610efa4712556c01d207626ac52189f3155a34bc4ee4aad803a2ab48e7818907063d848c64aad803a2ab48e7c9ab13e6293448a89c4a38b3d0c4ee5199a3aa0d7c12b8f4911e6365c556833d027a22ba556c385070646342398709155a1ae28aad03b0ebd44be37e84070c7d3d0e1b983752319397e54084cd0322181245ac47523312236023822a839f025404b83a4803b4714356903b0e6200744af88d9134a28f48f28787039e28c42978d3703a20c24167827520c9073e2cb87e70f260cfc73d401d803a40ec8e286a908561cc432b81cf01e6473c45a88d512b62234517877d13aa305460ece930f261cfc7b08c1d12ea476460f90c308ea41fc44e4c158a5e15f4277860108fe476c7a1488d81e6473c2cb87e709ba474c3c985d10b9a2a64446870b1cbe4554008889c916b305489789a10a5e1df469b8997116a26647b0897506ea47b60078cfa916b14bc49d88b50f0e1ab43988d8d060a47ae7008d68a25f305407991cf0856195c89751e9861e0b3c3498deb06a2121c6b4512f9d161ab4398852f15f634dc0f7912f0afa3d0c30091db8dfa126c31f512f8f0e1cc48978afb1a6638040e890649e8715f44aa84f10c0618041338f42a39f11b426c859b092d44be3f48f989f73079c4e94c158b2e1f9c26e8793236e2a6460a888d8ea61adc147827f0585073e81d81cf0ee229120e7c88d003a073c0f781cf238a1dc4745852f1a6e0c24356873111d244bc700906483df43a42978956839f471432b81ef0ba2173470881cf1cd741043b889f506e62512708c77112dd07be81d91c50d5239ac0f7865723be2bec26e91b70ee227d48ca86e31c2139ae32b91dc83df195c0e7cafb0d5a1cc43b88e6a803b40ec8e286a90b52476c00e91d3039e07bc0f389d683df475412b835f1ec225d47dc833c839f16a48e981cf03de079c4cb41efa3aa095c1af8f491ec225d419e813d19f5073e32b91dd0cae07bc8ef85a923a610ac8e78267039e37ac1ec91e90b6a16e42dd882715ce10243cc863ea3d3079c8ea89d2a39f195c8ef8afb0b52474c21591cf03ce274c70891e7a3aa1b8c6054e8b8efa3a2a00ec01d23cb1dc452751b781e646da00ec01d111b1dc44d6401d803a476c81d91c5111a1aa28f1c4cd0c11223632b81ef23be1ab421587310ee225bc51c85b90b76473c02c888ca39f07bc8ef8afb0b6a16e42dd91cb239e209a00ed03b0d52476c00e91c483df07bc37f8640a2b70f84244915aa32b13743f98e7300da06a48ca51e184ae01b28dbc46d0b2a125a00ec65723be2bec356873123ba1dc489783091c2239ac00e862f0dc61bf44fa8487236e22342e28a1aa3bf00dc01a8642a3bb0c2472651db8b5240ec8e286a90ebe474c8ec81e713a947668ea825706be2a747a4889d23af3d848bd833d030200428eac9551de1474e2cb87e709ba1e4c8bf861f02be153c2ba857102ee11b454c81aca18f03b486351d188da125a8e7cae703d547360648512a39716ec6e741eb800a07ac2048642a39335e40ca8608a38f1fcc0d58b66a38b40ec398865720661e1c3bc896311ba28fc4d381d10c5e) (q (ReplayFast.packedGroup 6 0x7ae3f385cd0ba213745928f9481fb40ec00e8a4714c6299407e86a1141607ac51d858b1d9507ae00e80fd0d42282c02685a914c629442e5914a81fb00744d78a6501fa28ec81d801d14c6162c184833681fb03f400e903b0d52299402685cd0ba213747ca82b912a2341a07ed03b003a01344fb8a6514c61cc432b8fdb148e26bc531830f126623b44b990111c6239fa026d03b003a291c5288a630cae07ac0268469147614bc39f86a114160f7c3a087470ae215d41238b4706ca2e4428a80fc968f1fa43c94747947614bc78547418fd20d747e887928e7f0074531804d03d61e1c81d8a4714a224cc47689730e62195c4d7824983a20c2431783e107b240e41b889e11aae3904832824922ed11a602681eb0fd2165c5a6855b1885013600e90c5003a29940f5903b009a341c567874111963a7c8fb88ce809b15f400e8a6503d640ec5238a63009a0d648528a3b066e0c244d786a11d96282a026c57d003a29940f5903b14c6013451d833706e21d2219bca4714c614bc5ed8a0b0d4226bc0e8878b059d0136532804d1a0d07ae00e903b148e11a40f58337067e298c73d89af0cae1a84505878711da25cc39890290d5a1d1c51d8b470b12483219bc1eb08d20d7c19b800883d711a400e89f72076291c5318a510cae39c451d914f03d63ca42ba857122123fdc73586a111963d842368a0b048e1e4c1ef80fd0e7e145435b909117223b0c8754f29803a40ec5238a630afa2d1a5f4cba1154e208c43f819123c52d1e4f089f706822fa20f5c4691ce2453c00e8a3b13ee298c528903b168e07ac8848e6b8cae291c52c8a630d9624cc47689730d9214bc013858d1742397c3508a0b07be3c940e584f3017615c4400845b240d397e52389af202238c60e88ee0804f298c2978a590cae291c36486cb126623b44b98731004d07ae00e8a5913ee40ec5238a5114c624cc47689730e62195c2be89550b2e099c51d914f0a5e1b2488480279b362f6c50586a1135e40440e88fd907b2349c8e08ba1154e009c435880110fe397c2db81ea9a4f1be431f84a3239d2d1e3a091ef12aa38c44474469803a40ec52384691a4e2d1a718c56d027e3f344674d2794c6349c53286c714b2232c56788cf1e523192693c33f0afa2fa68848ecb059e282c0e886a1135d11a62348b47803a4312234d03b003a11a45328d070e832b3c46588cf04be475a234ca6520261ddc4f0804d23de1d046328469119e11cc5a3488f84ae0cf23a0c13d067a061412f88cf016615ec0b2919688d331947ca88cf04ba3d22026d0a5009a095c384870b1f2a04f419e404d84ae47bc6cb8f49119d0076026801d0e8211a4693888f0f4a453c2e685d1231a46ac74984db164911a66938741009a11a4447c35d235511a66938741009a007481d914f08d246aa2adc55b111d11a652185970cae0d7c7498361159e11a40048571238a23cc19c813d08ca1aa4503801103fe2fa40e04d27809a46ac3a0801d0f4a1e4c0268a4d207600743d287411486349c7188a55169a28dc32b857d06e2271462889ab0d422e2c5034e319ec23d0a693c7a5169a453a5f5c29918252546385902c8e83463c026c01d0f62013474543139ec21d043c985791c0644ec84083650e490136189804d003a1e945f58d271c622a641d589509c6300743d2804d0f260c4a693d1b71f312fae189804d003a2fac8cc877d18790c4e00e83131d5217342e887b31cd50c4e00e87b106263a2a3a0c46d1f310c4e189804d003a1e943a08bfd111e1e4c621c35d20512ff61b187928e830c4c026801d0f661e943a0888f17d71de4621488fa36e01b444787928e8327b43d2865700ce1e4c1af85750ae22e442ad8c430dee1d044f182470a2a2d3c4f2474189ba45fc30f81770a9e06b22adc79306be019c2ba8b9104f6232c8e98f610d6e10943a0870b0a2a189430f87250342156a189c31320812fa60e18ad892a3136c0798497205a2c94232872e911f05642ba4313803a1e9c61f8ea9009a1e9418986a10582223c4a884db225618945e481a308ca40b4150894492a32ab4036488f803a30fc3d383130582013456783592066075c8c54313803a1e9c81d8a45187e3aa402687a50d5226b48bf81ab13220c4c718404d803a1ec4447804c8a53004c744404d809a15a42d4801d0f4e195c7548c3f149e172c2e685d1214a286c4a2890914121a84294837920f914a63858d26809b15f481d801d0f620134294903b009a15f400e87a7148a3b2c504404d803a1ec4026888f8b2e3a2a026c57d003a1e9c7548c3f111e295c02685410a9e286c5fe8990911f165426e857d0f4e1e948ca87090e1625140d18b670c4e26442a08bfd143514a62cb9145145e2f6c4fe404d89ba293c350865717d201340798beb1799007600e852920cd007681d852922aa007482790450d42195c39885a9183a1e1c3bc8afb12c625448a18f250b9609cc447504f8a5240ec8228529209e40a282bc7791491223e51986370dbe2f6c447858d103d413e8aa903b003a1a8429490630d421cc432b8c1d209e1de482b4e7787be39da82bcafb0f0e258c5198f2504e6415c2c685891ad1413e3f3904f0ae9418e2be8597208a45143bc8bdb1405415e7658c1d8ef2280a294c529183a3d848d24c1d803a14a48aa91ab23b24752294c52922aa007481d906320ae) (ReplayFast.packedGroup 6 0x23642be895504ce3cd212dc61d1462012c07988b504b60ab2057c35d15320d942368579015e2e4408e42ad984a3d5423690d512ea02f212dc3210afa166c4aa8a99057614bc0eb889f01c62fe408e4131826213d4376903b003a1a9c35291550492187412d86bf1cf5096e30e804b0a922a8c37683990432195c29786d315f6394459e8c4f04b60fd425f850b0e7a16a414482ad0c0235e442d413189ea40ec00e86a70d4a4554124861d009632fc28b844d089215240988a990b364742098c657167a079457d8e6b23a246747aa8793167a079437683211d1624040368f5323423b0c09885750b521e6a7a9c1e1076a08e2480c6ed06420aec0eb8239121a39044804e6b86420e6407b857d12aa099c15d81d70472243454e89011e6a39aa480c9011e9241ba79ac5b517ae3bdc301814911ad39ae47a8f491ae71df44e94cbf997e13d481d801d0d4e1a948aa82490c3a012c0798c25166235cc2284cbf89ea40ec00e86a70d4a4554124861d0642012c2cd895505762cf412d81e51662138c11c84af121a1ae260ac13f010d13d681d801d0d4e1a948aa824909ea2d325f5c2f513852a5e24b8a89899e448a27ac8e112ce187432b84f51512145c2a48ffd142e13fc31f8405080e1df44ed8641156a0dc44e14a8989ea1874190804b0cae03cc54b8c2516622a2254bc59b12aa0aec320863f03ca0fd411c8451121a2cc427184af0d7113d630e8a3511c2259c21586570dc613d422485491ffa30543be89db233a1adc7aa890d12ea466c1ba906a89eb1bfc37e86e30c3a28d4190804b09ea195c079919d184a1adc7aa8b3108da243422883f5197e190c86a81e51d8608e400d82b5001d13d64938967085615f44aa8d970a5e03cc27a80c917ae285c45a80e3003513d608e811f016a062c27a86030c120f842dd8a968c3b0c8402585970fd606ac2a788d122fe391c2e685d11e420de44b04249803a092404d801d04922d34805801d17d61fec30e903b0d4e1a941249155169a1df479a87790796012c51989d91ea615247354f5384b62cc48264f358b363a4c35f89d897d700741248b4d201640ec00e86a50a9e18743538249169a012c8aa86bf04b61df426b8e9313b1187600e903b0d4e1a948aa82490c3a1fec5a687930afa166c8058b4d00960f2c5f585490ef239ee5198e6b942a39062da879a97d7096c35f84bf09c612b4519894d0a5e087c50a461da2aa165c00e82490f262d34805801d20761a9c3528249169a153c8aa85970096313c12d83f50c3a183c2ba850b1956048408c831b1fbd09268aa903b003a1a941248beb1c6346ac0798e930b3611b48fb91d11e4e110c1e788f297d700741248beb0ff6304e00e91550f26397c8d54beba2aa165c1b3c01d20761a940798c43233a43fc88089752319092600e836717d60924718903b0d4a1a9c8aa8c25166211b474990d70dda012c12d877d0a92272c4e989cf0b6a31d21b3d03b003a1a942a78beb049238c4353804b22aa195c0798c431d26435c6098367034e058c0908119063603243be8c5b1361304e376827f05022bec7288b3d189e07941fa8239206a0c6c3be89cf136244bc2028ab518b52fae1248e3122aa007461290d9056311b474942499c62455400e82490ff61e4a124ce3122aa40ec00e86a50d4e304c720824884b7195c37680f31511092615881a700d2153c025865701e61e4c8ce90ff22022fac12d82ed0636435c376863f0efa0fd44e589b108a231d430782dd049213e44e7425b823e04844b080c3015a096c8504beb97d6258453c8394856303cc8ce90ff184a11b4036910105620a0c12b82510efa3132720d03b003a38c44868f552341304e4f880f318263904034919d1eaa1df488089db233625d48354e41984a1df423689db00da095c15882829827070c48682331752276c7a48a9d0036304c0eb91f700d938c68aa903b003a1a94353865712aa165c1338e411cd60d7c13f90d91cf60bb418d8af121b638c273dc04b1cf608e2794c30513d939ee86c8dd721ad39ae720801d22aa165c4aa826720761a94353804b0cae397c86c8e6b0562075c1418e7b04720bb418d8af11c6339443be890313ae274c4e589b10c82327c63a81f91c6139ee00e91551cbe03cc8ce859720761a9432b81e5052e085c8588f530c8240243cd42b191520ac435b86bb096a1cb2735c6ed21ad397e85b89549c83007481d890d0d6e1aec25a919e9c6321f48e54c4389ae47425a6c77914a52546518852314251d1e279862d181d07fe0ff8fae8e83016c44285928e7f243411c446984be070219bca4b1e6a28f2124c5410a1507ae30f80fd8886142a026c77d12f5009e4bd87771321007681d8657003a298c523804d0b5203f401386a103d60b047ed90530b9617742f08f9506e6278451d8a0b0f0e23b44b98731049211ec36484df14b21c2c61942498f0248320f5c01d13ee009c3508a0b043201342d4903b148e2944531893311da25cc32b8fdb07be07ac51d914f1e4a363431b82731742206c40981cb09e602ec05f8f5883d73f6c2d485cb22f1009e07e8787207600745238a5114c624cc47689730e62195c4d78249003a27dc81d8a63009a03f435481eb147626bc1878657229e291c528878711da25cc398901103a2121c01386ad1e024192013ca63135e195c1878e5f004d)))) (q (q (ReplayFast.packedGroup 6 0x2be00e80af174624041b487071b2e077c784825112a2178c2f28945002642e24a8c8cb056230046724901803a1c1c6054743801e45b230ec38b0ad61e8c8d385a90e86003c7bd80bd171a228a2b5c5df0f450ef68798a1a8663179460042b1a3fa23aa0f5d1f9141104c6071803a815f1c1c6ff401d8abe40ec00e86a70d4a086421591550f0e04c44b988ed1266298c5238a5f015e1e9482e8f870f8e18744c981eb0616287429580bf172e2fbc00583e107b2254452c86cb0e82054c0a68e83020e20047a740af826240ec00e80af1f1d03f602583210a92408a057c13101fa28ec81d8a4714c614bc0578993017e0c2c44240af81e60ac407e903b0262298c8aa801d0d4a1a9c2b58901015e2a243c940af8ad602bc3a48f5506f625d47ca40af9476195c4f08a470ad60c84025852f01e6297c3688885016a02bc1988a99077a474445ac44d02410cc650e80b50642012c52f8a51184a3d54236833100da069408b81691fbe03943dbc97512c10cc605d80b51476291c700897311da0d2c5d088750a5e1ab4499855f0576075c3db833109da072c016c02d100102be190804b116a15240578121023a06941df80e31722233c2bc81d71db92216169862d09e515ae190865701e6297c528859b12aa2a6413382bb03ae1b644f0856b0782067c4ba919d1f2a0e5c467847301c21ad45dc82ea8ad728ec32b852f0afa366c07b80f30732291c49988ed12e61edc3a484ef09e20f6405a80c10ad628745778aa31a6e2a9c5d085b7110a20045408b7783ea1902551c8d709fd221637887331c562a022b5c8b50ad6233a3dbca3b0a5e366c52388ed12e60d2c3688edf174202d4198862d09dd0cc6190804b148e24cc4768c23059e0f641988801037207940fb82391392243454e88cf01c20edc65346d984ae13d454e88ce856304c407e903b148e007452f8a6322aa1a9435387fb1c3e27dc32b910901e60ac21b3c0bb038d0ac651d8a4711da25cc21582190562264c29e88ee8563012c52f8a510d5a28ec523893311da25cc2af852f05621e4c19f8c2508b62cc42368e9313c20b441a58ba9017638040e381cb0da22e8443a8801005a0f1c50e83f50a921142158c93312e615f472f8d9b13c20d2c5d48249838e13ba07ed03b0262291c00e8a5f22aa1a9407e89511c3d03f681d8131148e007452f8e1f026240ec00e8a6322aa1a944fb91090492264c07e80bf13c20d04168424994be27dc88485f7148e24cc47689730f0e157c07b824913c20d045d4834b1c020b4405d81c70da22a9c02d8841110a164c84d8a1d1e9627245c783d504b705bc0cd4131803a40ec098825b14821ebc521425b803a40ec35386a522aa04c412d8a5b0f6e27cc3da8a3712a2382212dc7a50f5e3e1c82f861d131a165c36c4131a07604c4822903b003a1a9c8aa81310d4a096c517836705622a8c07990df120346744808c249547261c2be8d6a86cf40ec00e86a70d4a45540988a411486096c51782b106ce0ac451e8a410dda1e6c2d488cb0ae2240486f4367873203dc46a857d0b36255454c82670576075c29780f31e6a284445a889d09ea437a158c7fb0efa275472f8793056244ea12dd04504b60d9a4a8c7eb0b2e03cc6218f9886cf1df44ea80fd8b2e03cc62180fd1d26332c8ce8f550851096e30e877d13aa09262cb80f318863a4c665919d1eaa44044ba83951e9610a2098c01d0262296c1248e0883d7165c2a081ea84930d9c0798131003a455481d86a7049246ac12d847512a12a267358a9892a3096c480c46d16ed0d9e1b3801d0262455481d86a50ff638c4609456b81da11142b580b286cf45542cb813106cd07ae2e581ea826304c48aa801d0cae24045448c6b169a25441cc87870d7e0f2c7288afb131628cc18586d1154616343be8f5f1c023c7a4a8c7fb1b422542635cc6b067e25467af895098d71e4c3f58b4d0d7e262c76a8cbe95132404098857d15112a8e5f686bf13152a265f689518ef2262a480c131120225444ba8c1f1eaa02f207ec0f3154603f24a8cc6b13112406079903b003a1a941248a892076007435286a722aa04c4079824912a2240454c8793233a1fac5bb90d90dda3a2c3be8e41139d2dde7aa837516ed24064808a8988da2a248e849019cf61fec48087929cf739ec480c33f120139ee8ce8f55220210a46658975220d332e8ce91011eaa1e4c4ba90b7002245d48ea80390c1a183c2284951849204c48aa903b003a1a943538951199639ae2368c24999703cc45a90d51eaa2ddc3be897b10b632fe29b80bf0e8d2dde54c879312ea0ec403090b7002245d401c8f5295471fac62185410f263a4c5bb4951a07600743529155049204c407e87fb0f260cfc612846d12033a4c3be903c81fb03cc45a8c430b9615048808575237603f431044af9662138c25786b4913f0304278485b861625ea27ac2571e9109268aa85970afa04c400e8e5f009a1df46b589d2826300740988a5b04923822156c297037e085a124c131049240ec00e86a722aa03cc3be89dd055a096c2398f42855b0d744aa82bb233a481212dcf27190246744794131a076007435386a522aa092409890430c3a28c4525839901ee096c28b854914260ab47aa90d712ea0dd405e425b8c3a28c4190804b04b64024509895101e613fc06484fb023e0fd40c58cca855b) (q (ReplayFast.packedGroup 6 0x286c2038405156a2f942db8125824a2a02611c2a118453d4e38e8cdc950f3ed41c78a869e87007405786a504b21e8c61a82a10dc6195c79a8c3107020e3c7a188b123f619043bb863f1286273c4d88407080a2ad279ac71d1fe130d61508743088a2b5465e896084b33cd45278a45003a30d43f089f5015e096435286571ea6286c30e915b15de293c3f089f50abe25bc49788e90bee3d644e382fb18963bb41ec909b1c021d027acc38f071a25127a9c5410a1e03243a18945071a31644e34f4f82f6061408f4f438eee272c62c89b0824b1b4c0924f35815e2e62784c57502fe111261ac0af0ffa096400e8c351d6530ee1ec82f5187530d60578259186a0072759c37f07022512738c46d212130d63fe837f070230c60098a87801e3aca34ac37f0e86258212cc0af1fe207ae239801d0e3a1ad2057c0af03d61a5400e825914df0e24392c38b231909663ae8f6104b11a56057875d1cbe07ae057801d03d61d7439285a90bc617942ef85cf04b21a548bd91db00263dec744800f017a25b44514725803a02bc34b869503d60e1c12c8707071247bc35b8f6104be1c941c58f7b001e02f475d88a3186a226a392c38b1edd07ae057875d03d50fbe1be837f186107ae00e83ef015e1a542e785df14de16a40f58a8707790fbe057875d07dd05de0bb81550e490fbe00e83ef1626343a68bc17511153436686899d05fa26da318c30f175235dc6ca834b038a36721f7c01d015e1a5c3ee87df0d2a451468787311ec225d41f78c230c610fbe1f7877722290fbe3bb88bd1206250c73f89ca815f00740578e711a2e1f441c4838b07dd345e00e80af1ce20e241c5918d14c2290c7b08d169ce302bc00e8e7113ba3b5476ecab712ea3b0a76ac01d1d6e2774761c78114a93ade3e88b129d070e041bf83ee9ce302bc72fc9dd188f1ddc5304901871e0e341f7d1a7231902be00e80af07de240451f878106ee2752480c01d07de24047208377188d39062e787df1ce2165c54c8ef309b63ada480c01d07de0ddc00e83ef0fbe310c65f80af188e1e1c8d3890106fe0e04706c7811899349e3c089ce99f71f7c32b87a307023832480c73112c623745198e4113b21a8469b89a703a235dc832461d8a3a286a223c95f2416252a1f7c01d120232fc1f780af0e62195c22385a90bc617942e78c4303de187421586a11cbe33ec51e89a313d628bc5088fd909fe2bbc693857d071241fc735c01100262272693cd8d1236235427786030c0205bc23f90f099f71cc42e78c430b52397c69985e50bc6349c2be838920fe00440098cfb03a23b845884d2783de349c5b28e6b123e27b451880bd0d961b2414291cf09f539ae5b281ef0d923bdc57781450c0618040a484cd10fe1b2c5534d279426283c464890f13ca26743648d8d1fb21b2c6938be89cbf07bc51f8a4911ba27bc4d38e5f03a21e1c8f4461d8cae007448084470b9e310c2f285e3197e0fbc706838900221872223c3ef120239ac3508447003930c60078c309cf7439c3a04e6b803a240465f83ef0cae0e2c8d38e0d0f45390651f8a491466280c50a914307fe0f7c60c85f922c932fe2ef8e41197d38c671889fe9cbf295c49188dd13de304c73f4e2d802e11e2609d15314ad0fbe057801d1826311c1f785cf1997165c6ff43ef803a304c0578c43199610ac3508e2d0b52177c32b87311cbe34cc0f789d5117a240c4eb89d91396274c4e7899707de36343648aef0d963f645f984ed17d1397e72f8781147d397e3c089ef134e393e0e88ba89c5b00746098c471592332c72080af1bfe255413386a10cae310c3d186e30e2a38b43c089ef134e34bc51f4e2d9a6622f448189d7128627644e589d3139e31344cb8eed02d62bbc7ec8e2d1b3939062b58445234e1c5485a4ccb803a304c62180af197e332c2d48e1f9c3e450a718ca3d171a2842715c8c71751387e3c089d7139e2e344e64e0d8dc61c5405e8011001e004c7bd8b4f1145332e00e8c13188e02bc6ff857d19952c5e0458b169bff469c3d187150f2631ec2b88c1f22e611e2665cccb0f0228fc7658a02999740044ea4cbf8bbe15ac8d3871518d71d0c7b74c47815e343a5e9cbd3169d310e28b8a672176177c5c4850e98470e3c4a247438bbe06140c087430af5304e057801d0fa2343a600c4ed0c5d1d0e222917c835306a4312455b8e0e24920efd0eb028102be3a180af0d420074383890103be156c8d387a30bca31945dc87930d6e09ec6234bb992aa166c15e84df0ea5156e00e85cf0b2e156a0efc01d0e0e24042b58743015e1a840ef9145077a07ac58985a9150f2a1c5444b138e0e1e8a0efc01d0e0e24040ef4a89971a293a543d16112da47ea4a8c475227d240600e87d10ebd1d0e05786a1003a1d7c3e8870707120e2c3a18c65228a18723a1c70703bf173c3d140af803a1aa405781df0fbe0e0463289011f0a0df48d3837f0e85240638387df0702319473984d306fa0dfc009874283bf0ddc00e40af803a1c1c05781df0ebe255435b8c1f18ca311a0efc0af003a077c223d1a7150d077e00e81df00d2449a0efc01d00da04dc3cf801d16262a1a057c01d0e0e365c48080af0fa2469c3d185e503be15a4706879283bf420400980a1001e31347278d2f113902be00e89010e0e365c0ef8369015e469c3d185e5088e004c158c00f0561) (ReplayFast.packedGroup 6 0x29f484c801d03d62ee412c41eb83d61a9a5dcc37f07023acc008800f00261eec00d4a7d8d4e06dc3d28b1300391a9e6878bb914fa343c76a81b70f4a343c00e8ccb1772322c72086a71d13274c3e589ca8d4f1e043534e4186fe2b24715c3811c4b00440078013189a365e3c088a49773343c0db801d17721a8434d904904ca36466c88d969bff1f243e58a349b9f45744f44d9793b61f1c4e94d918f02294c3e38a329773343c5dc8cfb8eba1a924b2c9650f452ee66878bb91da932fe564918c977300740db87a51a1e332c6458cfb177228c43e589ec99171e941c68c8b15921f2c1c78fb51d112ee600e81b70f4a343c6658cbf19f63d5c00e81b70f4a343c66586571bfe2c5c5dc86e321fa2d3c3e589e299f71e9465f8ac919f5332e7208cca99bb277c3de89d2997b1b1c5174c8b86fa0e348d38c35871e0282555c9db0f76277a4b2c69512c909262b88c8b0af506de124875d036e397a124c1b7148602bc52d8e0904922aac0db801d03bf1c7438f81de849306dc057824920912a6e46590cd0ae909260db8aab003a2a6c61a871f0e3a463460f8a1913ba27cc1a08a4312d624ac2be859714ce32f44e290611876092265ec71f0e3a0e3c8c64c35955602bc3528c3500392aae0db8a43015e296c5558e0898d703041b34c3b81ae0b72555c1b7003a2aac4658a950aea15c423690911f0a4632124c4f1046203041244aab95362b0400e4a9b836e290c0578fec84b30dfc0efc381231906de057801d04b2077c132875d036d25665d489ee90b312d423c46a7949227bc4e08915134d0ba650a8ac513150996779859705d106de05786a503be00740db8265186a299c174837d0afa13bc82d896509321e040128a3f1492258c4918a1518762702132c0af03be06dc13282e98ae212d44b24265836e02bc35281df003a15f461a8a6709de416c3c08025147e258c4918e2b13dd06de05786a70432077c12c801d0f461f543c78575024606dc00e82590f461e3c2b88575183e1f5405781df0d4a195c1c6917304ca299c82d8781147e294c52489631246237451989ef142a2aac1828ba91e022bbc1528d9523e1099622280e910b2032407682e9172200ec4ac80670a2e09940e081c3229241645d48a9a988727bc17d89c088df284c3728a16836f418482d8781036e27ba0a0c08b002e11bc0a0857a9557406c4f74a9ba26a27c253ec75d0d4d14ee0508ba91899077e12c875d04b202bc00e86a503be1f4c125c59722fe3bcc38e871f02ee15d20efc0af0d4a096400e865703be1b8c38e871f04961f541be8c43186a0e04471800f0022004c4b080bd1d1231347bd8ebb1fce21e444e802f10ca3f7464f81f918b638041a580d915de3672125c01d03be1c7c38e8259049614ec2ba4859888a3c244b0453b983e003c45b853a8497096400e871f0e3a02bc35286570afa25543c7879104ce310c61a908314fa418454d8af110b2092a54dc6e313aa22f448189d713b6250c4e98c4d136214bc0b58fdd03ee07e431f8dcf1513130c251860094fb0e3c815800f014229f46264859a0360d045d482a303860a0c12286b31c4a0cca42ac9bb1ad625e2143c7d50f45077e12c801d0f461e3c35a857511962a5460f86b708da437486181de836f0d0480d81b7050e0cca125c9eb13da241c4a38a89136506de5788ba904da073c80d834107420b441998149036e092c42b88551096207c42488591b212a264f2911d15de30ea542c2a51b3929f65d49167113a21e40178865118d1ca652989a70c8a27ba12cc2591a1d18ce25c84b5079e021a1f7c08b01121ca2164c54501e109661f785f704b202bc00e8a851ea618cc53e86e30e3e0b2452e88e912de277c4d6894502d62a241c0830904ce27d415586450682363c1d384831ebe2aaa1b4c84103350b2638f8faf15120e04164836905061acc2b8908315352a1612c801d0cae1a6c7a98a7d0dc61c7c5428a4f141225143a19006950b29f400e82590cae1a6c7a9871f1f5e1d0c5424a9b8af63f348664a7d803a3d4c1f787a30d6a1f844ba846d08ea31ac4a28f5921222a240c28a9b20c2365c1688a7d010531ae00e8faf0e86424454481850aea365c2be80830eee02cc4e78bd1816a3bda544d0a5184e15c21f7c3ef1a1d1a5625c8cbc816302c45e8857b091e15d21f7c3ef0dc6096400e871d0e3e1a5434d8a89149e25144d6838f1156271a544c71f0e3a1b8c7d7838f22311a561f7801d0e3e1c7437186570d2a42141f7801d0e3a1c7c34a8657150b1b8c845469598d600721f7cd0f07de00740578f23138e1a544d682fd157e293a34ac3ef003a02bc79189c704b2195c34d8cdd0d2a28245278a1b07fe28e429c896f11d23b3406c80d718922a241e985b3150a190a1f7cd0f04b23d0c34d801d015e33743d187fd07020fba7a1c0af1a4a03cc057801d19ba1a54213891d0f4625d43fe83811e853e1686190dd01093d0e008800f23f91a5600e87a30ffa1a543a1837f088a3dba12cc0af003a1e5432b855f0d4a09647c285f71e8623a4497896f149e1e8c3718c350c3a286c57786410c7e3cd42028c23138e07e455a8d0f17ca1c7c4a2816b11153ebe3bb8c4c950f0a845434f8584b202bc352801d0cae3d0c52e88e9125e25bc5278a4513be28e43d186e30da2190431f8f351846271c64f81f9186a))) (q (q (ReplayFast.packedGroup 6 0x258468e46358bc218d240ac09510292ee63da8bb896731c5c59c87a30bd23f5a7f3c7170fb23f963d185d903123f5e4ba80909a8b0b7406c80d71fc923be18188ee954714645514d3f9a8a34fa7dbc66f169d231e01288c69b7b1f2c6c946198fe618625eac13f17a9347602f8fe6990f14640a04ba59a3a2e92634c41f18d12f660099094902b007c40a4bab8fe62f6249cc7ef17551d9e49c8766977314646de4aad9772321a3e1c59d15590d563e1835495c714c45714cbb8bbe32ea6e9c6891ba5211e182884686271fa41894f71a106232a753c5d51f6d14862908f70973f13745cf4bfd8fd22ff26ffc5cf1de5373e6ff8dce9b8317547eb4c29811a30a20efc78114aa1df40ef8a6299cb2a9c5d08a8115722002560c7810efa295475b8a6291e30c844784935890e0f8a479c73d0bfa0e9243dcba9060a3654330834105a2030405d890f129e232482c905f0cc238040e586d11b3a2e84377893510010d9e060858d1ded05de04a8097074d03866e0887b18c6299c0db8a3713e6415480b898f1d4e03841b381418182163427840e185da38d483089ab0096422c0a080e105d60e3c1c6806119ca1c74560414191e6232c23a859d12aa15ec12480c5028243440bb8ca6a11708041c68f32a11316dc5bbc1910c052ae63788b7686cf1ab42af875d14b60d0450c8a4d12d624ac4728a4315720d9a82cc6f11bbe19021b3c34105a20b3c0e981cb06ce1b445d0887510021014826504f8dde2a02826c3c709f616cc2304ea798c62e6652a875d1b1121ee63181b710f627744ef9115139e272c84d83d1173232c41ee487b98c6311c827904118c6343c3fe8a6722221ab40db855f06820c143bb8a4f11d224bc4b78a1b14ba29943308ba905a20d2c0e1802d148a18e41e8911b0f461d0c2be871f1d4d00b605d8d371c02072c1b3805b174221ec0164dc198c6299c398904d20b23adc8a78dc113ba274c4e789cb13c216d41828d8d128622f4356878720864212833c6ff0f353706631904d20b23adc3988a6720aa42248338dc0a1131df44fb50678d5a1e1c1828af106961d743be89732086291a82cd04d18c6299c82c88bd1286275c4ee890313a6273c4e589d9060a1de44f090671362363c79d907f210b1d744ea507f8cb634dc7008aef1742208c83ec6fb20df07e432050678fa22b243d18715071e313282cd04d21ee4164831c78113dd41667618c6314ce0c146c79058a0bf1d74508505995e21e1c398878112c6414e821875d147d3b0e6318ec292031f44480504d8e62318c8298d0f22224132829ca67128627744ef890313a644544e584f10dbb1b741ee504d98c6299c826904f9d1a28e2826d0410d5a1cc40db8341188e0c143bb88e912de286c53287071752363c0e19043148a18e435b83d1048a31842be857502460cca821cd3723d541063bb89f498c71d646314bc38a1e2f0c28a4f6d87ea3db27fac0d317ad352e7fa8a17131a3ff46a5503d8a8e143c8d9850a9997332c518503b8eae336c26f4c638eb6318a81cc7a3234e1c54804503591c60902816c55120470c9c3b750178682398a808d081037a1aea089c7ed09ba044c3b74d498a3635225d2c7f10aa20c943b741138226189c30f816102f206b25b3c7151899044e3f684dd16ce187c0898ba49b63262421a89a48c330b041208243037636c430c83c09ed3070c7b4500b85de0bcc4be4c6398c6027c83a4c6398c62e62804c5471ede06040c2917d0af5401e1c78f7a98c741d45ae8d0e90b3003c009876b10b201a42478c629beb1dc48174b438aa6012c57f8b4308b135261ef865d169e35246fa5001a08227827c2c337148d39064eb8777149d332e5178a3b134228cc5d989ba989331240b38161078131262d384930ead308e0f387ab069a291c60489ae97a7275c6658a4e8cd732ac08b44458cd6268a19bcbdb141506de0db8759036e1d6c2228e41066d11160db875b0889266e178830712f11d0e3d1871d184512464b0800f2045111672081b7200212444cd87430d4611142a3850b17121f6c844900720d11d0e3a181b69337124472081b713361a8c5cc8a87935a271c17881f11d0d266e80081b71c82195c4cd8a451412286c62487d917a5266e7208b98892340040db8e4106fa266c24887d90f462a1c79a8c22950f33f47a98a869eaf003c44e499b836e266c222854701de142c20a838d12c1266e0db8f5713361db41c68a7f071e3dba248cf850d46402424889dea013423c35190078d9e276c4d489f115bb07441808adc9f0b195c5cc8f84a003390481b4fed8aea15c4123907a9fb70a7410b4fd994ba1bb45324fd18dda2d3a7c2cc4914893d6e50e8bef13253d5e0db899b0eda25927a1c01120d51d0e4cd876d12ca1e8c3a18a7f05423dba791c3df14153c2623685950ae13b564ba8392989328e450d851914120f7c6244e6b801e39aa665ca51199628c2720c1b71a1e2d7486281b71a1e2d748204d1d8d3a1a7c02883250356154408f81851e4133ee0dd803c9337266c2874ccb8f56079a645c3df202d266e285824704911a9e4cd8a0318a226d2125cfeb148d07ae00780131a3906de00e81b70f4a1a9c0f58eb714fa092c67d4a7d9d6e29f452d8a370f9a27cc0efc1df050d29f675b8dff1b9e0a1c38f871d11eb0e04008800f00263d6c47a41eb836e) (ReplayFast.packedGroup 6 0x23e456d88a080130cdc7f68ba320262f0c00c825f1ec2078c21281c120f608540048b1e97870cdc5e1846d207a47bc01f4dd58eb21d6c31a833721821d648544bc3866e2f0c7f64c49866e31242f085dd0eb618d43ac83232202151c6ea90daa2030cdc62485e10bba1d6c31a87590646430430882c10d3e152c0278061048143062f085dd21b531263ad83370c6a1d64191900d22023fb462490c0a2031d6c19b86350eb20c8c2a3894d1baa0dd486d4c49866e18d43ac8323201a3fb462490a98eb618d4854825f19021adc23983730e5943de1798c0ea1b70dcc5ec50c19fe231263f782c10d3e3122854c33715fe18d48ce9051202704fc1ba8373162a3dba5e1c5a7026e15ec5e18475007540361b886358c6a1d6483a4b4381d20c7c5a14b9b856e081412046358eb218d480683370a8e40cc8bd8b9b20253ce623a91590e163ce2843c7570e9a0a541614bf5948a28241ef8bf4a05f1d648195013a2f6253428790b912c1403631a8759205e1d6c8098337201a45ec7b085e11f2940f683d857aa05f18d43ac90330eb20cdc80685dd0bc2464a806d17b1ec242e47b74fd98a16143c12386a29f8f274c4f49017130938c686d879a8c6b18d46dfc7590eb640da5c2c57b170a15d231ac63519d71d6464dc75b1fe1309618e8c9a91df14c44774b9b8bba178486048cf83b618e23dbc50b0a1e0f34351c1dd0af519961c1838517b118d63ad86650f0e0cdc3518547173636fc828863519d62e6c287894d184a039c3db46a38eb619943c386a3119e468c82848cf866e1d6c33286a3027e2c54212902f1c6216a44674e31866e04fc58a85151f8e1eda6ecc50b048e15c26dfc75b0d461992675c5dd0bc2317e4ba8010984b143c4a690b901e12e6e09f8b15173617844ba800e973704fc58a850f21721eda467c78718bd1a8e3c388ce8ccb1d6c85483370d461d6470b8a4513ea293c4748a6512de24bc52e8c250cb23f645cd89910a6219945048635866e468c2a3903d070618d25cdcdd901d20c7c2ee912504251a8e3ad90a9066e1a8c3ac8e17148a27d44748a6512de24bc52e89910606065c3688c5f0b7616e48788a8119d63c0487b4b4380c20baa3fcc03b007a0baa351d0a9064e1d643fc8a4513ea293c4748a6512de24bc52e8c9b0cb23f645048e170a5a199626486d10da6434219bc761013636fc1bb8337143a1d643b88a1a866f36fc3b0809b06ee1d8404d81451b7e19943ad8759168638c428c86a30b162e6c3b883369c6347945284337866e35ac6a48992973714644de8a470b6a24444c38d491c611a8e28c900d0d4635248434b439b7e1d841b8809a8d47271c75f89908ccb36fc3b0809b06ee1d6c3ac8df50eb6385c6df87610136293c8068a5d1fb225b450483711f7e3afc4c88665135a1a8c5cd8b428bdf17bc35a466583e2199432050b187163dea793c3cb0f35309688f8a64919f11d4612919d210242c457f46639e4e233a329c6630ca5435e86b8a38a1fb0e1c75d50f786a22a9a879c2ab135d43c615283a4a1d713243c6873ca1bb101431f50d78d8228cc1c48f53071614a26dfc75b1b7d43562c681930c05434639e82a50f3616ec2dc8a8123921e32866c1910c0d36fe3ac8dbe9eaf0e247c9838b00263d5a862c38907160282807c47522d136fe6df90190ec2403c50d8a39149e27d4474892f12de027c7118fd914ba29948068e7d1ef3146427d84071772419c1718f78a01f36fc6fa8dbf201e3d4c67e500f9b7e1d8404d8773201e431451f90bb1cd5431680786cf14a630c485dc71f1dc5403e2f290b8a00331ac1674dbf8eb236fc8008f61201e404a800cdbf20021d8404d8759217236fc85d919122f640ca85dc7591b7e1d8404d8f9522f6404a85cc089027a15d42bd848f19d22e8c2d3833d02ca2f5485084790032098a850c47504be020a6dfc7590ec2026c1c487d7013e469c85085a90bca003c05e801300223dec01c8dbf1a162424451869d0aa62502850c38916ba3e4c1c581ea9d071f7c741509581b2035c3698ce4a1230ae4847c70b0e9d3b7679d8de109f607dc231409b83be277404d8edd20a932561918c948c330c8c30c8610a00306242f94fb786fe31327ccc00f002600443ad889c9b7f028472b8bc51289077e0ef89d71b7e1df45284dbf93ae1ddc04f4d49864a154c6ea4b9b8aa6012c3518d230be6061c0be8ca49147003c009801111452b061c68e5683bf026c0ef8ac10eb2277a560c09b03be2b043ac8dbe9583026c04f81df97361e1c3bb89cf200216a42f185e50fae313438a82931212273434e874e8137318c04d8a430eba077a070c2bb03b623c204dcac101c2318c4ee8a19149a06dc62387eb0b2e352404d8d879e123e626a4c5970fd6352450384dd0c4a1e4c1dd87569583077c3c38e2301c2077c2cb8c6313ba27cc1a08a19149a2b0452d8d8714aa46ac5318dff0fa61b8c38f871d1f6e4634503908b1cc6263a845c54f0342188a841c3eb00d9335e2a784dd19ad417e5d0881b1002212405d82d105aa0c040ea41df98c6397a070cc6313ba03840ef8c469d8734dc3698aa71af2227a070cc6313ba1ddc6318a4d143227740708a0707fe28dc5308ec314b62d7c7114ec398c6277482a8eb71d8518c63e586309a7f008469f48c78a3a231a7ebc667169d31b62998c6c9a3b)) (q (ReplayFast.packedGroup 6 0xa6e021818905350ebe24a83f28537002402183af0eb20a6c3408eff19b22f621d7c759001245ac004833b8536010a19bc1890f550c8e27d89b685371eac14ac4b70976192a131c4fb142d085614a82910c99070614b829b0c99031e19d8ff081032e8c67482631e91010e02180090102031c34387ed0e1e3d8a07aca11137a33544c340c78eb2002430c808180120204021902f0e0a4612040cceb0086002406380810d1a1d8c3b48d5b02f6150a040c0c704be010c3ac80090ec2460c3ad87ab070a0dd409e8c21067a0cfc14081c104060202063c00901ea1a3434080430eb2302427080c7042a3bfc0074215842a1c6c5ec421598fa24a2063d18300ce022410a808317aa05ec06387630aa2189a07ac0430012460c03387ab011208540418bd5030a0dd406380f50a962cb207ac00900861d648c1806701ea30843b08089042a020c60f8bd5030a05ec27a857d016a031c19f875b064619442118ca5010337d452e8081135a27d41778d5886471d6c1088ca51bea286c5f88a0881eb0e143d5404380120c8c343889b002a00645bc833701161c3c5ac8043013a192c101820d037e3cbc028839501ea1fbc3aa83b3075e0eac3b7833d0cd6155a49cc6490ea122862008800913700241918687066e1c3c089864b0af6107460a433786461d640048687066d21be5d185a704c6059c7a4433b88e621ba191c75906460cec64d486f8e322b5a3f8c25306790cee66c800886470c8c19d837506e6004219dc75900120cec3408ff106461d6400490b90a850cee3ac8009066f1eac1ba90b886470024191837506e61eac19b907686471d6400483230d023fc419bc0090d1a1a043ac87f1027a04fc19d8a9d066d1fc6004868d0d021d642bd8575091e11d42d3897502ca2f54041833780760cda191c75900120c8c3d5c1df00c22b5432646a785421caa332c03d007e19420f5ca3314a607ac51f46198eb6186231ac41d151518ce00980110075186666c8ff08ad7023404591730ae1150e68a871b002111167d090e4866f108c872871b2195093e4f78cff20e107ae5af8a0283bf1944471864a822712d4258864a8087193425c86508013002402187d90b9e318c1c4838b0eb6027c08991a716ba3e4c0f5411380861d6c3ac80090b9e1f643d18c631e6a0e2c1c48f930026424a021c0090ec2010c0ef85cb18c5010e00480430b96150c678850f030a044c3f8824f129a0dcc4b0424f8b96143c0c2837106e63f647b781ab0956189a089c0090086172c2a1850f0eb6093c19b869d02250cde02180090b961d6c3ac8ff1216e460a127c0090086172c67882470af604f42a18dd9214a093c2878759066e2f4c81943378012010c2e58cf1048e15ec09e875b0eb22b5435a8ff08087002431a80430b9a17443ac837323223e52021c63500121fc43ad87590086153449c837506e62f64268861f066e4292021c63506e21d6c3ac80090c322fd42b58ba5088a3d848bd837500851116222886f0d4e2a7c4d3899b20e115ae3ad86350eb215ac00446198c6a1d6c3ac80090c3215ae1ba8ff10c6615aa31ac0090cca1fb431a85d111361eac34e84dd0ecd226e00486350b9a19943f687ab0a9a1a7426e876f1dae3b623d5c0090c6a199444d917b205d18d63ac90330cca1d6c3ac80091ec218d48c1825705ca2a741b58429173e1eac34f8bf50ee2228234fc7ed0d3e40b23d5c92d0ee22dba31ac75b22f60e144b0805f0c6a0bac18f87aa8ccb1d643ad8ff1001219945e14c0980d61654778466580121d643ad86650c6643fa5e9cfcf0d711d9e457876707292f0e4ba90b7072a42942e88ef096df28744e48cd513252c260098011150f003c78340439cae3dec4518ebb23da034c28f80bf05e6010a222cb6f088a27fa353c6a719162a1a54fcfeb0dee36c2543ca11169e28f2353c6a7140118663f6869f0c3240b40274445888a28f2450c9f7148e27244d7835305de302244dc5a90b9a17447bd88a3121202f23d5ce5723da10d4735476785261d5231ac061161118ce85b90a48ad72b3c87f8c5f0ad5184617290a48ad7414423a88cb0b2a0fcc35a891d0c66109a19bd0b71fe10856044808b201d002619b80090bbe318c1bb8759042a0c8c3eb9039217d08562ef876707161d942b58389070e2b5410a90088647022c85c4215896a40f2004c3370c6a002463185dd0bc21d643ad82150a8e36fc3f7869d1136184419187ab14ca3e5415c908f1a0d1eae5e98a870f56332c848852886472f4c8578ff703ce0ae44cb89d51362197c628908f13b108563ad8759066e002463185e10bba18d410a889b06462f4c4508a9f13c228ec4d78a6513920bc46114a9f950e1eac4e989bb134228bc1a68a9e9143079c7dc9115139a2e2c4ea43238fde0c8c30882c10d3e152c3a7804f2069226e18c83790f6f017c7c642158eb61d64004903683c723744918963155102b646a891b12b62aa2004c009205d00ee01f803b0a2900268068635066e00242a381e31a9202b42ee85e11e7208548ed8b02815b143c4a687b7015a00541ba80f083c70cdc00487590c6a078c2ee85e10eb6436a0f1c5470a16143c20a81850eb625d45ec40ada2c602b41b98bd480131d64624900d0c6a0cdc3ad8dd5001217742f08f39042a476c836854b03c508562f085dd06e6003a0f1c89b113a) (ReplayFast.packedGroup 6 0x2194017803909e23cc45f2890909f637946c6860121120f4456f847f1146101c25f84530cae02bc00d8d57000e0f8c55c88669d8f10bc2f185e5162202f455b80110aa2003c43c88650a52177c7bd85a91d8e0b6487e8c4d1aa63bbe1be80a09aa7146473e8305068236f47af82d117ca02ec06d88311e02354a763c7870bc617942ef8f7b0a3200442a8800f10f2219401785a91d763b1c17a814117ca03643ae8e6b1a6e41fc8f54ec78bc617942ef8f7b0a3200442a8800f10f2219401785a917ca13ec3ae8e6b0282355e20386610a3234dc6ab4b11885e178c2f280110aa2003c01f805f09022c444a28ec71daf003c00890969d8f006c386889a9d7b1c340484ea38eba39aa588c5e50bc61544007801116223a8c00d4b1180be0044007803f15e61c343ae88a31bce39ac1ef86570d162c42751c5e50bc61544007801100be00fc24088a50eba0eca3ffc0330ffd2ebe34783f28d7b002438f85e50bc6177c14e82990f56120435e868d175d39c682089ca9c9f1ddc4e34e4d8eba29aa6a6c407080a312c5f28a6d06823d7c1688d951bca1ffa5e0c03706823c046a68ecf17823672716c037146226ec70fc407080a312a6fac90313ae273c4d884fb09fe101c06c87858f0a2a02217c975085d37665af8a068c6f1a4431b4b3f932e24f476344bd8eba3982217c37f085e1c5425e80090fae1a1c59f4dd58f02272a6e7ca550ee629826c4ca150ee6286a5f8cbf1140219cc51e44bd8712343c21784bd1a0702bc38a87d1167d12f621785e50bc612f433f87aa97b313ec1de44bd885e17946e984bc8c6f2864727899c897b10bc25e8389071a18dc194815d0f02093a0aec0510bbe15542f285e31e4206bc0aa815d00d2058478b85791c5a340a31bc9dd13aa273449e8f24897b1a2c4a6442f885e1d6c25e842e87fb363426486370ca60ff45ec4d57880a42525eccbd90c0d22863c089d2885f10bc52a8a5b1b121b0470d442f8bbe10bc2d4855f005a228452987730eba29720e4c4071cfa3cec06b8463150206e40e48d539af22a9c60bceef0c0122862ef842f071222845098a0f139e27943bb887b143522862178389114219845b7c7ed149122861c4842f0bbe43e42d48a6715c213ec72481ef0b522f9414288a113de29244ec83050682101c20290171b7a0b4462580bb0ffd22862d48be50fda2a9420384050f022ad41c689b08fdb1e044eb402d94ce29ac1c486e903de18c446e8923146628544f78a3f149227644ac8367060a0d0401682d08c631afc3c089d4885f10bc391863114aa296c4f986bf1486305c0f2820f1bc22712318c3890e4610bc2ef85e50bc618c40308c168c6318c4374ca530f02276a318c5a914ce07bc3918ffb050a18c446e8923142a27bc51f89d912b20d9c27d83050682072c0e98d3717422a9c6ca82d1150202ec4504631850a18c434882070fd918c669986bf11aa246c50889d513d6268c73e8d951aae18c468f86e90c8924a63488ea2916f07446008bf28fdb193c1fa84fb1cc110be2ef8a670b520e242178e1f013510be1c485df0b5222dc2be82630eba24a2131ca6709de457c3008d530fda281421782628fdb1afc3f648b78712343c1c4879f0eba178c2ef85e516de108c1e680170af222dc3c94dbf8d7e388a6d8c7771361356e044808d0f550a0e15e82829ab3134c3a64d259432263c4e290611589341e3ef87a299ff2e142bd4cf1809608f2675c31b00962e6a674ce4d1275339e0258ed8999719d44d44b939726277a652c08b08e61daa195c32b047532460ed823a970b12c41e68b8499170c84673448598961b9486e418f831e347a23fc48508fe1802631c6911d79317e20983ce8fdf00443f74c1591963052628c7a307021ff209dc13b0af5312626490f50ca63f74368863f05122e841fe88229847283c4ae8a2e982b15c47388574981328f44ff8fd714212fd615f903a97e3196c33389fe97b306443c64bd3956e2f0e8768528974b373c84e4b9f870202425bcc71716f211d42118c9109012de614c80c696df451c0ef4b5d8cf227fa54fc66f14852a2e52e866d14892a1e39187a306fe1ff24cdc37f217925363918ebc9253397c6928a5d14722fdc504489b8bc6179404846358c6a004a437c2bd0ea11fbe7d38e6a8fdb290c4ff8bf7145d1dbe1248479170a01a45c847698e1a3fc23b1c197130d18663868ad08aaf082479945518bc617940094543801e004c01c44f5801e004c00d44e18fae3fc2232c5e3166d082e343820a87e71c6c75e429b8846077a063c71b0d79010e021838b0086002406386870fae0e248d3820b8e1a379a063c0430012031c2ef85e305361a3400c83f308c9006600c801108461c8c10544658086031c004829b0d02178c1c484f48537010c06385e31f260a6c1f9c389001d0a6e02180c70bc600241c480130cc9031e14d804300120e2423283f30d021384063801089c30024340829b08ca0024021838909c213d600980911cd6006c38b912c89c3010c0048721010e18d46418afe88cb00240218389002a04fc567800f0af61c842398465190621ba1f9c75b07e600440048043018f1c8464180c687e7010c19d800887671afc735433b8cca1eac390841d0c950a6e02180091fce1f642e78b370eb20e247c9894500262a1a021c0430312002414d86870675)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c896463580321a4404e40f5871610bc582801901ea098e390824f801e1dba07ac42f160a299c8a880f5146a296c5208a0514da0f7c3398f2509de13cc0e881d3059a16241d085ff102a10ea07ad047097a10bc582824f21c600641c5915114ce457c7288d4701ea39ac5088a3f11aa27fc24c8847150e1b0a07ac42f160a299c07a86ab04c62b3c6818f0a84c70e2c2178b0500320ebc3b7424f84c610bc5828d0501eb0064217838b1bce093c0d7855514ce18d402883291e4203d2127c1370b3a044c2b940f581ea093a31ac6350aea15ec5c2857d0c9e13bc0f28d03137a37844f54263885e2c141318d0481eb1afc07a4d058d5e294a131c019085e2c141c586570d56299c31a85750af615f44aa859b22e613bc1338479004a1fbc547849914da098c6a38d031422256c51f89eb13fe3bb42db86eb07b62aa2681c3df15a118d61c5813f1a060ebe3d183af010e080c32a84b10ad71e3c2b843af8ad60ebc31a4d03871634067c98013225a3d5a665cb5d14b6332c5204b5d9a0239bc4d5429b80220a6a568c6bf14050a6e8c680a10a52004c451829b00361324342864523d92a7e25e8a5b148219cc50244bd897a2a7c5034a8f940e0f7c52147ef951e28ba3b7c0130fdd00664ba8019085e2b4400480890e46010c14e8d510f4602343b787650a1d2b462178089003200243918043053a35440468ad11ab63ad42404ad1811a00640048723085e0a7404480431aa23aac6418ad11fe1006600c8b5d14c20e248564cbd9b5e263a5aec975003210bc0588b9894e3005c53845598a5e274a00cc9750712343c21780b112ea0062227c36b166222c42ac844e9623278c5af89ea821b274c4ea8b5f139902c65828d0280330e341c486e9071200642178b5d12ca1f54044808d016228cc4ec89ef1886270416e80c915f2143c08684250a9236bc4c540b1871200645ae8e4d0eba02c2086c017162102c621789650faa02340db8089053a0a4c7a28c0707ea2be428580b101e21afc086810f048241a25aec01907120224046842f0e460a746a8876f15f20fd420c875d0dd218c40f544bd8cda2d7200cc01909792f6665e8a3894e31044682401989ee29c400c83890135006627b8a710032299c2af838906fe0e347208bd90eee37d2714c77313dd37d63b9897513b12f6627b828512de23a44978a3913be271c4fa82fb05b60b745438eed03ee035c2318bd90b66208c40e8059107a2e84054c0a904d1376e766863d05bd355e1c48d0e9a9b1ddc4e54b798d921b2c1b38aa680c72b840314a878b6e3c12538c01909ee10bc54383891a1e0a7404683a316f100b617d8a7080331d7400c8d03005a35341bf89f09a9b13dc53380190712026c6818a6b1c9200b4142837f071a27b44f489eb15de26cc4a38ae114da3b0c78c8a80955f2b84724913115de3fec5578963147e27bc631837d06ce13fc27d8d5713812abe57086e521ba394435f89eb06fa112c6a289bc805b1d7400c84f70712026c53382850f2a157c5358ae11c920e345e0802d12ce292c4e182fb05b60a9c05184fa805b157c3ca828509ee299c00c8389013629ac016838d0d5a1e1c55742a78b66312c00182a69a2f0f64826434395c20d0c5404bc19c922b8451889571c5a13ec7668aef1a2d2abe5708935155e2f046a68095127e2e3c4a14d4d8b6616dc1cc8a6d1c922b8403d882115020d2c5d48ec304e626f46ce81f705b52f06724839909ee43a427d8d4d1be92abe570895713a638b431f8735203524d61cc8a6d12be28c44eb89bf05b63cec1a58c3b054e2f0427d402d87121ba400c84f70712026c1cc855f226224d427b8a6714d62bbc7248ae1050a318c016493589ee00641c4809b0abe0e648988aaf09ee299c53586e51ca22bbc7248ae1050a00b42db8a810f023b0c4ea48698b6e20345408869126a426c2fc90f51af11b0e36190ea98c7258c5198a53147e16dc7618a8097c30d9c83f4aeda1ba312a458cb311efd028e20284071e3500661c4872306fe0a6400c89cb0f021adc4f74019811a13dc391842f053a02241c48d511d560a645828a6717c22bb400c8a5b14861adc70440198b6616dc04684f70e460a74755838d06fe0a142af801901460a9c4e189b111fe22e449f89bd150234dc53683439dda22c2153c5b30b6e0bec5708e491dda073c40e8a81104620f409582a705b609a402c8ba084d30d0c1cf82690665016602c85891b9206d45d448b1839e1e345538343073d0a9e4ed89d51a6e38a200cc08d09ee1c8c14e8eab071a18ec1428089010a19543d581b300320fd432b842b18c63b3401988b1054e26c449f89bd235a2a0469b8eeb06862a9a153c03305f6035c0698eed039e01ec540882710a2204c02382db03fa0a9c6bc8dc89aa3005c588865495db13dc533829d0e462bb432a4be187120a6439188a11bb52c461e6876a90cf0aac446442f8bca178c21780110aa2003c01f886700122c44735805f090222941058eb896231a040ef48678bca178c21780110aa2003c29485df1ef616a455b8b111d8e25148f9847f21fa3eba23fc0bd0022003c01f887910ca00bc01c8867000e006c0578519121213bc45183d11aa2114a003c5190cc22fdc2778adf08fe13c45f284fb17c2379430180d9080e05244538d571572001a433c0bd0a320044007803f10f2) (q (ReplayFast.packedGroup 6 0x64570826306ee1e1c19786ad0f2a157c36286b101423d5c2948ebb1f26003c0098d370c8e21e44108c4b10ee101468b46c587161a4c05e86b188e6475412b86b88d271c5c1c58d38842f23c40dd821687fb0bd44db402d80263b5a001c02d07fa000a237c81b1876201a1fec3771a1d0a6e3868d06800700b40018dce81ff0e3c7da800f0ff1000e0168d0f070e00b4687802d1b1200b40018059938e1dcc4e0400394ce00b407f8059000638a44fa40038c62000c0a2858b1bee2b8473f4003949e18c44b78a3905f61b0c17d8eed150e191c5708c4b000600147808dba80b300b4687802d1b120164386802d05360ff460d81e514da0ecc3b982db13810ece1d989f487fb0064386838b0cae379c1fe87731466270451f8cf30cea19cc4c589a71406012c20b84d308a60f4479843fd8cae10bc4e38a451c7a33cc33989911412012c20b84d315fe114a14dca67005a016407f826315c20a6c4b18c1314ae39fc4f7429b8e1a0a6c4fa89b30d8e27ac60d81e520c20b6a14dc70d0536306c3b983b383ca37844e3429b871600645ec877315c225bc4e38a45128a0bec5438499053613bc31784f304e635e4540834399660ba6166839e85370f7c6e98a0881ff00b414d80ff05d2343a07fc7310cc203fa174c02d1d42299c016829b0e6203fc1318ae105d2258c5198c1314ae27bc4e08c430c8e4224776835515da1bc40f183d718950ba686b86c10766271a14dc02d0e620164687424f8eee276202cc02d0ffa10bc59b801907160a6c127402d803210bc02c87d506ee00b437480f58f460e045648858805b1d743988e610032299c016842f00b20df43ae8731070229ac1bb809b01ea126489882e906fa27044b188dd0faa1e8c37190dd05ea3512174d1df0e6222841d990e281eb3dec75d80bd0a520044007801323be0ecc452405981ea01644808b9881eb016400c842f05d203d45298ac9071e40ac7da800f114903d602c834301ea10bc56482e90dd10d0e00c8387071e3832174c02d01ea1a4c07a83fb005a016407a8b6f05b210bc00c81b705d2126487c834313b2258c5338ae10cc2098c4ac83050682354c0e183fd0c720f448b285fb07410ff6398905918c50d0e3c0875d22410ba61c7902b1f6a31340078d9681eb0e1c02cc02d003210bc02c809b01ea296c0e4c38b197d03d61a180598f0e299c02c80f511ba258c5198a1518860d9c82940f580b2006421780f5142e349c1c58ac91ef503d60168a6701ea0ff445087ed14da2b843188a870f02250c3ae8dd51b1e41fc4ea40f580b2006421780f513860e2c5648eba81eb29b42178019005a016407a8a67028a18c40e4865b1c9a1d745648f568393191c5438ae120fa07244a3875d15022de44f541c98c8e2b840e490dd039e35120e4c6e3158e259c3238a8715c20d9c6ed86b1039207dc7808d9c83932b8432184f9039103d6525838b159202f202cc02d14ce03d446e892312c628cc50a89ef1382310c5248661150e191c23789d915da0b6c6258cc51dda0ba400180588c8f101c323446f865e292451987870f2a157c23786c383f20b6a237ca8712c6248c3c240f5805a299c07a846f0d27283c4e789e510f6284a237c46f0cc21fb2237c26311421fb41d983fd8f0226c21d9c6e51ca22bbc86e8aa516a22b840fc8ab507662f9207ac02d14ce006407a89b7142619846038aa503ca07e4858849913ca1cc42378a130cc2283c3628c9f1156267417d890f129e232400c842f1b1e1afc6ce8a1105f6243c4a788c902d606445db8f7b18b60a8c067817513020ff430189f90afa1a6c6788acf03b2362a242c78d073d0ece35f886881eb1d745338731005a29ac1d989ed155e03d44d943b394da18c45b28019076612640e786bf147a12144de43b387160eca07ac6e520dd00b600c842f005a1f5459b83771c5500b62178b05005a03d43744635871e40ac7da906a81eb03d41a1ca550eba38fa07ac0f513de1d7489a40f58eba03d219dc2091f7503d618280f500320d0c1c7833a8c6300dc0198501121d0d0e016842f160a416c53381cf093243e43c088dd124628fc4ac8eed039636547808a8520350cee0078013002244b4735429b801e0044048833b0dc61a0c14d40f58eba00b42178b050dd2411c016842f160a03d2174ccc511b60d0a07acb17003203d431889d913de0d0489c869105d20fee6ea89ee85d329b431889d913820ba44ac901b05b6012c0e182a31e99098e01b803303d73b3448740f5849e05ac53384bd22be34645368d47039e18c450a89d903d628fc501901b07f634dc1528342805b0e1c3ae838b085e2c1400c8263003210bc582838b01ea10ac53386350d26259c49388e1146a296c4f88a53138629044d484f5005a126477686750d921b2c6f088b703da2fa2349c42f160a0e2c07a86350d8639843948a43123626f451788d513d6268c42386930c8a378479d86ea8e533824361842f160a0e2c07a86351f8239845338a6d16ca3fec5438e490d7e0d9c89c89ef134e1ca416d834f0dd707b468f46c3885e2c143618d0489eb0e2c7c984f48d87411c1c580f50c6a2d74533801914da33a47fd86c31cd6284448d89bd147e23544f589a309323bb479d86eb0d263b92361ca6d0d86126435f8a15227227bc4e08eed1e760d3c3688cc503c51b0e1c58f93001e) (ReplayFast.packedGroup 6 0x492071c003085e0024031871700863dc400c80e3084612043258f15037e1ada031c0030eb6018a071c043001211943ed8b1680c7000c02c8009085e018c3b487a281030f34211406380b2138400140598eb2000a013ca0f137627a417c89848007009c02c89dd188e009c02c8a37000610bc3c380631d6e296c136847319760fd420a8dd91c45018e013805913ba28dc001842f08fe1a543d187d513e62c5c0318af901d232f2031c695075d01660138019085e016439280271b9e01660138019085e07243ae86c52091009e21780270006016434a806301022c5454a8ca5026a1ba2040c05900c6343a02cc38700c6009c21786eb0006038c0408af90192018c62d80588103018c0138003003210bc20a84b90962108420d84ab102e15c41bb80af17462dd404086390ea2076416140e380c61d7a040c019085e021c0408ace80c71d740138003085e2b24031871d08e62c5435882871976048c1fa84150d720914086863106820cca031c027000610bc56480e30c660df435589650ad612c457c850b019203a428b901f22921afc0318a2e8d570e1c319c42f004e000c56490e30c66317457c4633885e12e41d7c4b10ad61e8a071c027000610843908af91f56000c217802708422be423287d50116006458b80e301e21e3c56740e38842142c57c87211592022c0718549075e1aac3254027800610bc00c83bd070211fc319842f0032000c1de826d07163dc40c2818115f215d4212857d0ed6009c6b58fc68c6f14dc29789848c6b434c52e463388fe10bc00c8003077a09b41c58717024a0e040c2817b030231446e5850f0af615d42ae846d0b4e059431a90ef03ca21c2136c75d085e000c00c83bd08fe09b47b88633030a2be4212876b07ea0e0475b8a6b0ede1b8c31b476f800610bc00c878507791dae0738ee88c6f18fc8104633885e0064001847f077a1dbc59c463193d22c444f8410d821a276a23fc003085e00641de845b830a060467f8af8877b003c319426da3aa095c1af8f4907163e4c009803a80c727ac57189868007000c23f806301363364001847f085e018c04d89dd146e299c00c8c4704da04948c681810e2e27742bd845b085227144f98a1920c2321c61d83bc88531e1c71143bd86820b3c168896b1256239469b8d2f13560ac40e981cb18d615f45d08a9b1002080c5aa83c685634004277406380063d4c03140a9816a329a031c42f0032000c158801908fe018c3b580a8854f0e047d7426d8e2e2e7a054c06308fe299c00c855f077a0a9c720839102d602a48b087771c8222f44818943139626c417d863506a630ec42382cf03f207dc13686471b7502a651c89f513be271c17d80a8854f000c23f8063085210bc31b82a6885310bc00c800308520ac6031847f1ee240ac1c782b08853018c23f80190f2a157c21486310ed70e047d78eb28e531bc4837463194ce0ef472087291ce21dac05482fb1c9d02a65708e4f0c62191c54382db039e3bb416e81f903ee2a0406b883b015236ea394c9bb145e196c394476b93a6240c4a189df222a275427886cf0db910a6031847f00060064217871701221e8c1c08f710ffa10a4326863783ca18d65368e8705b636c2214c7170d121a2c21186b7090204ee0df821080c7000c7a980630032401c3ae813a854f1c5c7b88eaa827711fc03189b700323dec0b58003085e3adc50b8a0f121e253c4648a67142204ec0db8a1307023a947b88d0d13ca10a417d82db054e27e4227857a854f19b45af83df0c7a439c624413b939e1c5c1c08f7113ca0bec16d81e50caa193431b842280c7000c23f8063085e006409281b71d6e3dc431a902b071e10a400780bd0ed61d74294800f0a8622744588b191145049638b838f0121018e3ae80030fda1c5c371842f1d6e11fc533801914d62b8403183811ee23aec00780110a5202f417a8c5b05b621e432390dd1569018e001842f1d6e1fb438b8a6b0032299c23f8263036e1b8c3ca855f024a26cc4dd89bf13623aec4de864712ba19044da863f07ea018c144901a80c710bc5338003054e26ec4de8d3702d6270c49f8ae104c62a044138823109e018c09d830f101104ee4ca81fb089e06cc09d808290130aac1d386d3032a2a9a153c8cb1b662472092cae10e522a1c40482a7128e27c44f689eb0c8e327c86e864103f22ad469b8124854f2b84394880905f6073c15388151966406a40ac935149520264a189d71396191c57647298e5228c20f8c1f104511fb62178287003211fc1c887858f461dbe3c78c1e854f0bec3238ae105b62bb40fc863d054e13ea394c9e917820bec361426985ba035c404846f107a04ac134447f80060064217847f0d8a1c9639487248d8b1ac4392447f8006006421786c5070e11fc85887298e3a11cc549857b174604dc7f1447f8d8a000c217847f0dd71c747b0881688ff0e2c1bb86c5085e0064001869314ce251475d800f0026004429480bd218a2194017887923e611fc2d986eb102e13d4371866115d91bae1c5894506ee4314278800f0022004c43c802f0e621b72374cfe10b4d1b160018019085e0e1c35886c521611ac638e86b08d8b1d7400186c50e3a1b8c2178eb70f0e0064349832f0d5a299c3ca855f14d6098c1c580bd0a523aec00780130022191c54388790c8207e43c246c58eba10bc1c5800314ce))) (q (ReplayFast.packedGroup 6 0xbec61642278006173c5968af90a8218544658424841717dc3ca80e31b6235343bb82fb0bee1e5445e89031286273c4eb851d0cc22bbc16d82dd1a8a07e406c8405111613ea071c9c7149e286c30e89f512de23a449789df0cc20bec7768e8705ba07e40fb80d901ae118c27d888b11b6437413480b1890e122484d405980321e9400187dd0fc21f4c013863500321e9400187dd0fc21f4c013805901c636c43d280030fba1f843e9802701c6353400185cf05f61f8405840e38006173c3e987e1138e27d417d80b185ba032459686150aea25d4752405980321e9400187dd0fc21f4c01385cf1ee217dc02c8db1000617dc00c87a50fc21f4c3ee80270b9e3dc402c8d4d05f6000c2e78f710e2e0b6c0f287771d562e5202cc717138e286c30e89f512de24bc17d82f91d0e0b7477681e501b2120432683f5084613ec34889ad0162236c24e8644804f0e243498f93071625140098961001e02f40508ebb10f2219400d803f0cc20bec57c8f7b0a3a2bbc3c58d45073e1cd486e4019804e01640718a5b234e0062071c02714aa006402c8731204a119400185cf04c900660138019231a05746e74059804e295400187dd0fa6412a013c0590f0e009c68740af844e25ea031c37d1869009e01380190006173c1c5838700c61e8c1de8ad5217e12d457c85450d45018e136806306ee27ba031c26d004e00641c581c908ca0e1c4e080590f7e018c52986d71492294c50a851d05f61efc24c86d51dda0b6c0fc820a80c7000c0578258804f016400c806304da093c00180e30b9e04fc09e83bd070e009c4e084b11792185462e850e80c701643c380631a1d0726009800f00222292031c0030fc2016403181c904da29244f78305142a000c3ee8a530f4a19843f089ef09321b5c36a878b20b20a1c105838713810a1e6c789ee84173c640f141c980c6006410581c90e42022c00187dd0a3a285c29989f91d323ec2105c0630e42000c1c3849901161f843ee87a500b200642fb826d11ba248c4b18a53138228544f78c431dda33f474c820b068e280a105c355154e2104105426d8ee60162105c1cf04160364069878d03360e92105c5011c0a0b82031c05900320e2c03141c98a3a2852031c0030fba2c2202cc0190006173c02c80630f46116c1de8ad5096a42fc34a8af90af615141c381dc80c701640318d0f039201640318019071625148d383772131072602c80631a1e006402c80630416000c0e480af0716251412cc4d50e261d320e4c20b06ee0722105c465128a0e2c68740638032000c6ff859702ba2b540318af9179212d44b0406382ba006400185cf00c6082c1328edb1c49082e031815d000637fc371859700320ddc3ae9175041602f47bd80130022431487e8e6b10f22194017865b1c3e18fa105c0030b9e165c55d8dfe80c705740018dff0032173c232806310b105760018597183d018e00185cf160a11942cb801907161d7427a91751a01016600c80030fba1f843e9815d0392038c0c0894500b2018c58b4059830204fc1c3805907ea009a0e4ca571506297452b8a4f0dca19844fa8a1b0c7e24bc474896f1c3e0e1c4e3415d80061f4c68780030fa600641c3815d01c604f409f89450842009a0aec79d0f4a000c3e98a1b0fc227d44e382fb0c3a1f7452e8a57125e25bc00c85f707163bb44a2849905ba0b6c56280d903ca02c44d68fbb1fdd02c615581ed1c320e9200cc0030b9e00640588a5502ba296c38a87a282bb4094091c003054237fa058c0b102461efc1bf8e288247000c2e78019021a0e24091815d0e2a37fc687415d8006173c1328a5c82470e2400185cf0032043439882651a1d02c61c480b11a1d043639187a28163000c2e78dff01621c8c13240e38006173c2ba8cff0c2a142a031c9df13ea0d040018f4b1ebe264202cca57149e29743308c06804f000c2e78af90592142a00cc0030fa6355a001c0030f4a006401380090e2e1e8c35e889a804f009c00c80030f4a016464480e31625016600c800314fa178c2f28ab700b2018c2ad831281eb0bd470083671a6e191c5438aa8804f25d400cc0030f4a00642ef87a30542116c1de8695234e010c1bb8ba48033000c3d28019004e002423280f5021a17941c08619203104360078013002214a410587c1128903d63d2837f0e460a4c80c86870e9d009e0018019004e03d404d8cdd21f21ef481340f580060ddc85e40e38006178c2f28bd2804f000c85e8c890f4a266c232829b1d0617945e1401980061e9400c838f004e0024232838d0416003c00980110a52006c3e68eee804f00641be80030f4a0e3c5d291a7071a016200cc7590032000c3d28027021a038c1bf80f481c7009c08681230032038a091c0030f4a1194582837f11ea0962086c0270032178c2f2837f1c49038e04d8d910005018e2f285e3000615447b24027800600645d28027160a018a013c0030032009c031c09b1d1243e43e59062804f0fec0018ba50bc6179402c829d1ba621c4194815d1a4a1f2c013401986ee010c00187a5174a0e2c8d3801880b346347bb852880330e24862918d0f9614a2001c003085e002403187170f461f6c02c804300320434752881901c615d428781230eda1932071c00300860064217800900c61c5c3d187db00b204341c880e30d1a1934198812397460b9c35b410d99b2) (q (ReplayFast.packedGroup 6 0xf7c192831f1a821d640478944863f0044009800f007e017c3288008863b151c353431980260044007831d06321fe218ec7b7063a0c7c72b80bf01420c0c8f68bf31f3112462a686a2863f004c008800f063e1fe221fc6bf03910c9628b80110026003c01c843f1ef6147c72b84910022003c0098039007e145c34a843f1ef61464294851b11461a8c00d851f1cae1a4c1768325063e0c9c0508ebb23da0aac35586990d1a227405e81d11d891aae34a80110026003c21f8f7b007200fc28b851b0d4e228a351c69d1d3510fe28b8013002210fa34ac011001e004c28b8b0320f24632349c5170022004c007803f0072195c34a80bd0d46463433386610d251a8e35188a30a2e0044009800f007e00e432b86a78eb62502351c695017a19747cc4695801e017c0088013007e2d8a349c2271146115c26e852f0a51198e01d8f7a8c93003c008801311d61d640098011001e22740018f9501423aec2d4918d0f361e5c0018f950b520bec3bc852f1a6e36340088013001e21e44328f011ad118d60018f950026004400787711df518ce16e879b019216a465b863e8c630ffc627461d8a822c8a30cc90d115208e230ac58b14c917ce22084ee8bdb14240c381de8bcb151c20c868d0a160a540ef81870a21178e3678a2a8bbf31fc32845cf9682372c0738f888ad72544331455b800626e42a8c37d13cd150e4a9800312e514ee2da85ab09eb272400189b889c31dec4e444d99b061c1461786b4890b37c44b0447f867a0604457446593961eb44ef445b99f22832220ca0907be2912217c4db210d085610a8b70875f2f5c4e743ab93ee3b9c532436d93b6275462789d6859327c41ea89c2850f1de43bd8a24845b034c2928ec083c31b4456641bd878a1022070c949145615fc51c40df81c2420a006c04b06420a9c06f85170a92153c00640df88ae3d3c2098f80801b06f40258321054e003406f805f033e078415d88f105020f020f0c00d03c223c41d5804b06420a9c06f805f06ea09840c2819f022e02d41c081bd066208b41b684131b02114a116c0b5030206240628017075e1924458845316e61e4c2b982c881bf090411f82bb03c1003600683810f550036070822d0096110419082a7050e379c1ba8083001a037c64e806c850f0384116804b08820c84153828708a60f441f5806d06da08fc006875d06ea25142948f311ef50db602f80df00790a1e11683210096192456a8241047e0dd415d800c845b2cec305837b15a900360e181bd195a012c220833106420a9c1cb819f030a045c05a8083018601b43ae836d078208b47dd86a718a611b400682d305ea0a1c4dd41bd8662012c19082a7076a0edc12088f100be3d3c0c283750702154c2a78117037a1fd4217875d03c1110620983e708a510be03381db018a31dc2298649075f1adc814433180960c8415382c11fa623c402f819f0662019c14081db07823d3c0c28117018a31dc1d78649088221ba1d7c4530e8a3442198c04b05820c847e988f104060cc40cf8b7d054e01b40f080df19f6104c1f38453075e0f040c28163022d0ebe3a28fc881bf0c8406180de866301ac26c81e107d624e4229400d801a13c210bc3210096085c1204329945628843678a2685f317b400185f285c3000c00e42c99c2e0a1e14384f0854f081c15a8240853715fc134c5ab04d10a1e4a4857f1455037e06f819f194d09b610488fc80fb0c2c03e42698a3a31847e5860107a23db2132c50f01ce0ef2127c1c709e5082e0fe884d10a2200c03d85b3080213ea0dbce4b1952000c4e841239dd60b42071ca871439018e0b782dc80b32d3452f40278a3a279200ccf23148d000e00180190b9e00247f387590c32326a00cc0191ea6009c02c80030b9e006463381b70f461c7c8c6838b0135016601380030fa6397c537802780323d4c00185cf0032016403180e3004e006402c80030b9e048c5899098804f006402c80630006173c01380e396260dfc1c08226804f006402c806301c6000c2e780271626434a0aecced0e9d038e00185cf00320164091806316262972013c1230006173c1c38b13004d018e02c801902461cc4556801900b2157c00185cf18ce057409181b701c6018c105824f06fe0a9a031c38d00c5093e00185cf18ce06dc07181231d6627d20dbc0030b9e428c1de8185030206da071c12302ba038c3e483990006173c633855f04161ddc12740e38f920e6400185cf18ce17dc3ca855f0e86271c0718c592146032475281b7965a2be42bd8541048d0576398812307120e1c1c589450f760ddc01341238006173c2cb8eb70246057411381b71b0e02820dbc7c90732000c2e78dff0b2e048c38b8259036e057462680110722150c1a083051ebe2b0429d8f91073e070c8f682a30636090a12cc5770f2504962688ca280b300647a980030fa61f7402c8387024a18d2113c0131e85049600c8059024a000c3e983870fc2096473841258006173c1c68125044e03bc1de42598006006402c87d3070e1e94127877700061f4c7ac424f871a04944ef89cf13ae0c14330851d189a05ac4a18903117a3bb457786d50f161212092c38d0249016600187d30fc21f743d28019004e016431a87a500061f743f087d3004e093c6d889c6849f000c3d287dd0fc21f4c0138e7100061f743d287e10fa6009c2af820b044e) (ReplayFast.packedGroup 6 0x2fc12d8da1074108d60328f95000635040098011001e08d2080c0651f2a000c6a080130022003c0808235a1fa08d2080c0070142023c8c6810100ca3e540018d41064a0044009800f007e21e4432805f0eea1dfc47581c9090202f46cd84ef17da395c6f081f91dba3dec0098011001e1d74581889d0a920f7c451410180ca3e540018d41011e463400380a10b5204043d287c9044e1e8c3838520820301947ca808f231a001c050832500260044007803912c2040447c90fd11320c141a08f5f09e2395c05a831b1da6045a11ac78311310406080808f231a0c9400380a105f60e7c15183a102e201947ca80031a8213c40a480110026003c01f887900722194017805f0efe0b6c16e8cb30392029424080bd03ee3c041678dc90386128c2538c7904790406047918d064a001c05082fb00ca3e540018d4109e20044009800f007e21e4432802f00be053c080877f05b60b740e48175014a120405e81f903ee37242de84a3094e16b47bd863f0a52199c28688a28203001c1a780a080cb4644008800f0026040400d80650a52001c11a877903921dec44982378022004c007803f00be195405e86ed03f908d6008800f0026040418f88f900ca14a4003879512c21b8c395872d0efa024444c85a90ef619944498b0f0b2e15dc11b823521663bc2080c0650a52001c3ca80130022003c3f3810106321b8c397877d012222642d4877b1126165c12c431980ca14a4047918d000e02843d9879502020c1418c431f800e1e5416c8394863330e43f38597003a1e4c3a7833f1ed507f60098011001e1df404888990b524612080c0110026003c01f805f0202064e3bc81c880cb064c00380a1011e463403282fb05b60b643bc81c9001e0044009877b11261a648c887870f660c9401f805f0f2e089c08080bd0c6a18f432484fb0cc50196007801100261dec4498193011e46343ca800701421ecc34c86e3064a00fc02f88f90caa02f400e86ed044e1fe4176831b1cae065c1d280650c0d064e00386990123023c8c680a10f661e6a01dc0910179001e047918d00260044007800705ea1a5447c40078026003c008831f0a52001c7ca854d064a1a5475d81fd0efa2264449803f00be1a4c34e81c90632040401d8f7b01a6328201dc011001e004c00d831f0a52023c8c680071f2a1ec41cc8219064a21e4432805f15d200ec33288a30b52195c34280fd099203ec44e819321ea1cf4368880486330c7c294808f231a001c7ca87b100260044007801d0ee21e6c47585a923aa0aec18c469d800e1de47ca46998b5216d41de8f7a8d27001c7ca80110026003c01f805f0dc61a4c0e486f70dce02f4113868b0c9d1a4e0038f950026003c008854d0efa226444986e300260044007877111d61a4c608831283fb1a540fe8eba8d2b001c7ca80130022003c1b885538efa22620fec0110026003c2a988eb001e0044009854d11260c7c294808f231a001c7ca87b1064a07f42dd80630f361de430181c90afa0c4c349c797003507f6003800f0022004c18f8529011e46347ca87b103fa1e6c2d485b50cc507f60038f950ef2023c19282db1cae0c840078011002615344498879007200bc02f8799198a1a4c03d81fd112a13ec31e87970e011a4e0038f9500260044007803900be1bf437980bd1fa6089a0feccc505b60b7410c8833104e0004052884f05a607f40e1863b003a08fa2a9c0070ee23e522a6c0070ef63e52003c31f0a520044009800f0072017c0018d41000e195c2a68227058209041908552800f017c0018d410022004c007803f000e02f424085218efe072207ec7c71691001e18f86951cae004c008800f0a42228c4b0837d1d760c7c294808f231a0c9443c8865005e1a4c44e800701fa1a847bd80f50e52006a34ac0031a8235bc29446938006350418f85290d36001c2a9cd6f1cad001e31d896106fa3aec0018d41063e14a41cc808f231a004c008800f10f22194017821701fa0b047bd801b0afe16ac3e380068a43000c6a0831f0a52023c8c683250a423dec2bf84ef07be39ac1de85a917ee089c160869706310c7e18f8f7b0aa63dd41de4553863e3dec0098011001e370401d450d8022004c007803f12c2150428685131a821dec6e0451f89ba1a8422b431f863e147c7ca454d811e46340088013001e00fc02f86570cc2194405e451f800635040098011001e1e0c77e443f95661e4a016c05f090200b218fc08f231a004c008800f0072017c28f831f058210fc120831506423aec6798e56887f10fc451808f0a3e02f419282e11982350228fc43f11460c940088013001e00fc02f86510d161a1444e877d113230c4475835d07be13bc2be84918fd61e4a21fc0110026003c01f805f063a230c18fc79500260044007872d0ef207243b8877b0efa23ac44988990fd630448e1431d85821fcc59541018d16040218cc0130022003c01c805f048208f417683210386303c72b422d80be120421f408f8022004c007808f00361d644a286cf1f31023e18e83191d763dec0088013001e00fc01c808f11461244294831f0aa608b472b431f8022004c007803f0072023c451869d0d4d0c7604788a30d3a0044009800f007e00e418e422d9fea3e54001822d1a81023e0088013001e0c7c34380091a821d6c44e8f1107be0c94047431f8022004c007875b113a)))) (q (q (ReplayFast.packedGroup 6 0x28820c0c33d03020e52196c38b0712001a195c5e9000d0c964658acf01050c7e12f833c86333d848bd8c0b0d6a1adc0038fe321422b3c0b28bd483531fcc0d4406587020dfc0324275875a3df212cc41f046b142c2e982338a2217b4285422f8a6e263210ec6370f51077e14a81de83fb3e944c78535140d02160428a2083ab1c640cec71b000d05e61ba800682af08cc1e040eb80da168c15d91fe810f145428784190ab902163368a268107020c0438085000d00f6382868b01d6055c53281c91392298c64c89f705f61d3401e8a3b0e6225cc49986b5179e372c6f686dd0755055e382868b01d61d3c15b82bd0e9a1adc35a848b095201b4003853f0c960b9c61781890f8503ae34580eb0a7e07940e489c914c61fa44fb811385f60b6a075c03d0fee1a2c16080eb007a07244e487050ea2192c1fa84ab09be0cc46e5899312622874069850081d71c143a8848b0d6900f6345870502ae298c0ea803d01d6136c3a840eb94c6055c0ea803d0d16160438287510c2e183c26a8007182a136201ec1c913921fcc3f3868b0e960af415b803d0c26186c075806d033a069c003899316b2287429580d318061402075c2b70d161c1429f864b045e1ad4246846b02261164003842302f2143a01ec2b7057a1c140fe806d007a3334003403d8e0a1a2c326808b057a1c140fe8fe3145a01b415b82a3039227244fb82fb14ca1a2c101822f1a421ad44f0848f091a11ac01e81390c9603ac28b862108b2325c21140eb807a022c11a80eb016602d410e423587ea287421184590a9e3a5c28041fd857a1a2c3828069046a07f435a4235856e001c66c80690d1613620eac68b0e0a075415b82351ec6001a11bc4db0e9908d60ea82bd0d161c1435a874d091607f60fe8d8283ab1a2c382874e82af1e940ea8157187e08b638282278d1632620fecc27185d07563d28a6303aa1c1434586b70d6a1d340ae8c990916453455987931d260b9c29f41d594c63e1c0ea89c90e922ccc0fe42138356089a0feca631f0e1e9482e81d51392297c3ae8a470cda084c38c871b000e068c0fe83f50ca21a4400c8185045a370428a422d94c6282c29981a3143a13cc84d8e9d016a15f44c98321022e010421d84bf0312337a0fec1fd15d2287428e85010192034c4c982278a9e322a0feca470cda07f2109ca470cda195432683f50d2207f650580190a661ce421941d584123e741bc837b000e3e2c66141c984121a2c29f41b18e221c3c00341938e1e1f7c6898c6682fb105c688411589fe13ec06d807708150446678832a8203153c025851e817b1df43c180b193ee000c4f340a1809635840748be702fa06c2048c33b0412182c56a818505d5023e019803505be23fa01fc5230c0500e600385d914e500be1c68a7f005b0e3c003401d811a0e5200dc79b0ef61bb4513401389922e0a008c5d52145003e56889fe800f00bc73580110026003c77d801d017a004c0038f95001e004401f802b005a006a017c0071f2a004400780130056006c01f801d045a02f2015c0071f2a007475e80bc800f007405e800723da023c8c680110026003c01f80390f2a00bc3d787b1044e14a404880a1113a19d40e8862f07a200ac56c88a28123023c8c6802f0f5e0244113402f805e4642050c01d017a0044009800f007e111433f9076805f004c008800f0aa6003c0098011005e001c8f6875d113a0744047918d0cea0c243c3887910ca0cbc5df4091803a02f40088013001e00fc38290e480770b4c167814f04ea3c7a017cea30326003c008801312c2007405e808f231a001c8f6830f07320c9443c8865005e228c01d80910ef616a434c88930a5218747bd8eed0b860284382801b0c8a02c47808e448143024434c81fd0a5100ee0088013001e007405e803f0dc64392017c08f231a064c1cc8787003a02f419280130022003c43c886507be00bc37187050122006c3bd8ecb0d321b443698e7a805f00ec00ec013001e004408088f9011e46340038065014200bc7ca87b30c7625843bc81c90ee21dec3be88eb1126226400e8f7b04260ef458185a90f361b8c8c086b508da15bc1968e93067a04540888257221d0076047918d000e47b4334802f1f2a00744848799169d00760088013001e13dc047918d005e3e5403280a10f661df444c877b11261dc447587790392228c00e852905f216d48f3879a803b18ec017808f001e00440098f950ef6224c00e877d11321dc4475800700ca165c0ea87e709ba1e4c1af908683ab0044009800f005e3e543bd889300ca1de40e4863b00361cb411b4101811e463400391ed00ca3fcc0504065800e47b4047918d0612019455f8eba80cb003c008801300ca0dc444c4065a20a00be0098011001e023c8c680031a82001c8f683090f06226455f90fc800f01947ca80031a82004c008800f02021614475875d113a01947ca80130022003c00380031a8204042c2802f0142023c8c683050f92161c2c1887910ca38043bf8d68805f023c8c68325000e028411a82fb00ca3e540018d41020215fc29485870b0608640098011001e21e4432802f1bc2316c780881b1092096416984f3036a07540e383df01ae228c2868f7a84b301947ca80031a8204042c380130022003c43288790b06001c050808f231a08d417d8f01154e210462d858511d615fc29487d30afa) (q (ReplayFast.packedGroup 6 0x180436890f5029a2a9c4208848878b0b6400185230f8e27544f080fb150e2e4c3c38859085613ec1fa84ff01ae3e5c33688bd1286240c540882715ce21941e284050c5e275c66c844f189a24f438d892890cb102c40186ed193d21662af89cd0cde2fda227c7c70a4603ec45e890302d6113c2be8955043e180c1338ef70292347a227ce0313621e1c27b85f70ec21cc40a789971cce0fd4348844e909313fc63a80d3033119be4ef866f107b1d644ee466f939a14cc4ea83df21ce275436886d3139a250c45e87410a5a1324553881113aa19bc1ef843b15b20744404c7ed0089163e2eb80e70c39155e2c7848721350fce0018cf6836f178462640ff836e274c4d889df0eba1d644ea89dd0a5e03fc1f98997127a34dc0a08309117a250c6fc8d690d5a3b24290c00320510fce4ed89df13a61d644ee852f0eba275429089e1000627442bf837d1d1213c405f897b171627341f986a1009609a44e7452193b6277c3ac89dd0a420c142ab89ca8a43277c3ac89db0a42155e1608f9b0ef6274417087e906f20dec66d802a8a43277c4e982190eba275445e8943139614844e78557063625ec78688ee8aaf277c3ac89dd0a5e2f5c064875d13aa05044a18b0f13ae1de440445218eb227744e987950a5e1d744ea83f307be13bc3f6857d0afe25ec4e8831b01d20bac04691ae87e7272c10c89d3117a250c4e688ef12f60ebe18d80a18a92028207fc9df13a626c429080ff13a614844cb875913ba26c418289cb075e0df44f043af8eb2277418289cb10b60bb43ae89d507e6032407483ae87e73e741758dd713ad03fe4ef875d13aa1d644ee852f132e03fc05d888481ff250c4ef875d13aa1d644ee866d0a5e050445e8d3701fe074c5d081cb0e62240c4008ead09de416c35f87ed0afa15fc4bd89d110520c6c7aa83f313ae2c3c072897518990fce3768b3d21ba079449089ce81ff277c3ae89d50eb2277433688bd1286240c31781e107b2212c1268801001603fc5a2424d81760b4a07fc9df0eba27543ac89dd1e4a2734025831b0da61afc4ec866d0e6222f44a18bbf07320fcc4eb8ab9049a06e40f282eb0c3225d407286b707261c7407f43f380960c6c34883f30aad14863ae89d50eb227743e3852f136222f44a1890303a20c2441e89e10282216442489cf17e616d405d81158da20c240e8866d1e4a18bc36981e107b21484415886b022921264ea81d10cda1cc445e8943120621644bd884915b2273242cc07d17d9212607485491b561444423c3f506d920f618486bf13b21b444d88219117a250c481800313a200e44e985590afe05046b78bdb09de366c41d89cf0f42275c369852090773b042d5803f02de036c41581e080731f4c01c48339f6e1c747d9414f93be08643ae893d0eb2277418482d301762d74419814f13aa1b4445e8943120600ec3698b3f03d23ab431748338eba24f43f24465873211943ac8c3c90332c5c19b8c66902f26f433689c28863150411a442d885a10c427748159472132452e4809920a410a402c7b921a11fe68ef8ce48f6b1ee47bc40f58a3a03d2319c7b30c651ca63dc879a8db31ed4606456b800615aa32cc0030db1191e2998e3a81fb14e407e45318a32191a09fc53121a904ce32c8728810704cc04141398272020a076c0ed0105030e0618082818b04fc0414017802e03120a1c0170285005600a814281e3005407847f793061dd44c847f58efe294a3f6c537172d1f362bf8b768f87012c53c47c18b821ede06c8be48f5328ac51c85ab14351e764f38bc513051e5e05a80c9023900e61c6838f00711e2e3768aca858b0b141e046158c2a28ea3c2c3f30e9514a68528528826b04d4041476f8af6056c09f806d07d2020a3b6c1ab0a9e18823a5c0070e3202723a2c54116c11d0e29784f08e2b13dc2fb85ab0e2a3ff239cc7170c6a0272396ccc50f351c96435840a858b0a4c16247158006289a388cfe71fe11bae3ac8a5d0dd6000c5bf46eb94be1dc472c42c78a9629dc2108d6103122d0a148c243047e22a414882c700d61aec61788b08dd318ec00446e59462370c51d46c5a01625e418189b28a7726ec29d89b68d7b039458746b18d62000c81746b993de1de44fb46b18eb21a9a086cb37021a1aae1c580068d4f342457a8a568d470a1c52c877f14591a762ea87a28d331bd487a46958bce2f7a349c71d0e3e001a101c20315d1031e4e88d6f12f5020614c8dfd0102031a125c24b236919962cf8a988cc70ae461940ffa05603fa324c9f70c7b34bc4d746379db61612059c0b3010502be05789b08c6b06243d1461b9d9227643c18a24846712ec11946178702001a307c1ab0fe60f02305c779134d178e6998d3106fa0dc42f189ae8bd317a455945ed86f6001a2f4c36317b9178e3be89968bbf06ac2a786288bb7177c325418f8c06063c3004585871a00b22c1c5f5000d15de0c482f8887b10f47f445538bb2154a2b7c4bb05f1154e2ed80068a9b12dc0c380068a6b0724104868b0ca2193464690288a571c2438580068a53309c70145218cbe206c6db8eac8a3f0c045f9407d8a6e02fc36984f3017e0c2c005862d00fa0b5c0a98eac803b022c00e450d8d42044226ccab10d6d129e38c8ce089030624003444589f614042d58cf8882f0aac3388222811b022c0468392872b15fc516433b8bc6) (ReplayFast.packedGroup 6 0x31c4eb80ff0f4a0bfc4f0811113be337455587bf13960e0422787a30bb20192227c71316cd044608889cf05fe278400189d101fe061c4ee88bd12861e1c3ae83f113aa113c28e877f1c02004409189d30f8e34dc6b442ff81fe061c4ee87b1036f00444e9413589ba3ac207fc111139e031c4eb818713ba22f44a18903005e00443ae823313a603fc4ea89d1089e03d400189e10b6a1cb2088c0c713ae061c4ee88bd1286240c00889d301fe113c088839909d2275432d802f0f0e15647008613177e050440f81c3127a218c1ab903f05a215244788321009602d415881210afa0efc1dd8792822313a406389d7002203fc4e589d308562754088854912f6061c4ee88bd128642ac4774111830e277406389d7026a278400880ff1396275432d877913b21dec4e882d9089e18cc37186ed13b61adc7b08de118b642ac48681e50192265c088850f051e06da09ac13505fe1754285850f17121f4c4ef80030eea274217fc00313a208cc3ba89de846703fc4e9818713ba22f44a189030f0e1d744ea855905ea196c2bf84ef09e2366c3bf83e1018231ac700881f1d5a35a442b81f715723d1a09ac00313a2145c2a0854913a625ec2bf8b86818f04d421889d30466152417f89e10006031a119cb35083208cc54842ff826a10c407f8b350832194414f81e5030e27742a4897b05fe045469682df0e9603245854431883210c209ac0110269113e0c382f513b9053677b84ef1b363aba09ac13513c20fc44e7818713ba274c29185b509d227540a689db09f60fd46c18114829b27844e9818713ba273c2da814c826b0fc423289cf026a274c2278114826b1f841bf81348a432754274c75d005d11964e7818713ba11940088e8888cb061c4ee89cb05f6045400889d3089e278416d85b5115a1e6a227c18713ba000c38b89d10c960fd47e543f1802203fa1e2c4b30aed0e462dd90cc842734b44f041878eb200ba09ac553166e0e046264011805e004408ac5210c3500be4ef83f320e9004641e9085005e15f40c389cb022a27843e9803913620bbc0a989db1d9627346c7860d17da25ec55982670f921e1c45e8943120617dc0a789970022273c28e8f3b0c262e845538841033643c44118aef13ae1a4440c40118fa61754008876b072100be08a89e10fa6061c0a989db13961f2401c89b105de250c48187930eba0cfc4ea802f0fca0b4463582b1213646c42b089ce822b34b43ac89dd026a061c4e584650eba0f144ea81151e1104d669685970eb227740c389cb08ca1dec3c3894312061e4c3ae833f13aa0c1409a82d1005e273c2e583f10561061e3f5818713c234b42cb90ff0f262a641b1846d0a5242046264187870220ca0a9c6370e0e25d431a8390805f15f43c38761117a250c48185f70912061c10989cf07be13a427689cd089e25ec81f885b181e054c138824f0e821dec2b289e101561f4c01780cb1361113e2278d2d13c21f4c2ea801114fe422c626444f8006172c22789e0842718343c388bd128617dc0c389cf0ac614cc79290e709e609cc3a0877b13c21f4c01782cd015e15141094563830e273c2be89cd0ac31fb44bd85610fa6278408a83f1089d15862a0856113c234b42e58e47165a15d40d38b908ac315042ea8ef321162b542854213917a250c48185f702a202ec31781d303961d045d088010ef6158c1e389e107ea175428541878c1a18ac3c388bd1286240c2fb851d030e439c279862f04e61d045d0877b0ac2278427d8de50fa60fd449e81cb1002388420289cd13ae43243488738830f15f41ef84ed139a1f0c18482f5060a216c4cb89b11396153c0d587eb0426188c3148379030e134468e47c38a3a1e1c4a18903026a048c169877b0ac2093c4f08be501ae00e44d8413593be147409188bd128617dc4e8800320521d744ea860d0c2604d43a081d31dc218ba09ac51d000640a42cb875d13aa27844a189031dee0ac419f8793022a3c2409a4613891234d2306c6570cda196c33989db13ae27343f38b5a82470304091444f8efa44443ae89d5089e15042a289cd12f60f7c3f6444f8f2a40a46968f092222165c2ba844f1722055409a8622889f2cb469643f19a5a1e5481491110b2e232c3b0877d0a2e14dc8d8851d12f6273c7178f4b1e12275c17089b10eba42ac1f889970096116422a84dd108d0f163be8d2d22221d644ee87eb0fce272c4ed83050eba27543368115026a145c29b91b10a3a25ec4e78e2f1e96275c4d8827b8dda18ca09ad1111a5a165c3be875913ba1e5481487eb13960c143ae89d5022a15d43f389db1b1e1b4c33690ff12a217dc45e894312061dec3b886d1110a07843a080bb017e3b2c2778ead12f627340d9854f026a2a6c88b850f00da31344e78251050a1adc371871b05c6275c8978822822b1df488887eb13960c143f389db1b1e1b4c2fb88bd1286240c3bd8d2d0ee216a430985cb0c1a09ec4e789b10a3a2f9406486d1110a1d046f280bf1d9625ec08a89cd0f86265a13dc9d3222234b42cb879520521d841cc879b0dc60f143f3879312a20cfc63d86b7207e09ec036852902b2058c63280b3026203245f289ce878b1e6c371911105ea1dec3b889db1c621d744ea82db03ca053c32689970d2227343378eca829b18ac69687c70a46000c4f089d5150e19b445e894309f60f14642849b11b6))) (q (q (ReplayFast.packedGroup 6 0xdd41b9800681e7000c398878701e203cc2be855f0a8627dc1a9800914c61f8c0e2899314760b3c0e1863907a2426c50e85cb0a8a142c59683c90262039c632903281e3000c079855f0a86081c3ad8a6301e228ec02e87310eba071653289f712660eac29786dc81e3000c4e482070eb6157c2a1893311da15f431580f313ee298c85282670b2e29940ed89af038a282c3e6835301e2287484d83d119620b3a0e2c3530a663b9c3f280c1038a0d1c62283d320bd076e001820713ee165c532875b14c61f8c4c98595214a15f434281db0c720f4484d8a1d0862151412c83ec840f000c103899301e61d743ad8a6514c60c6452f80a1214a3d7c19f834d13c21b04607837514b2070c66c82b3000d0c66001875d14ca056c3bb817913c1081e0018207114a1d742d383dd0bce3aa47fb815b0e0a249418c45e7800642943f982bf0e9e1c1481945a780061d745328a5f23521b0452c837519b2113e77f8006840f1a1419080030eb61d74532844f14be028485282bb1922081c3608a5919b2001c1ba91a8889f1d6c001803d02b7000c81940f38006130c176875d0eb6298c22791090e920dec07982c10bce18543a884930b4e056c0bf84a9095a15ea30ac75d00061d6c531910901e61d241bd852b2065179e16090a50fe6324464c8cdb11c503ce001875b14c60c2c4c987492212130c227875d0142429407988ce898722944d7830914c503ce07983d10ec215f400184c31e96426c50e44c387a2000c53280a102fe400c07485e70bba35f45ba43dd8cfe0b820bccf6122f605e20e6c4c30b5a1802050ca5f14ca1b3c0508a651f52297c02e905d148e0f7453286d71476298c30a88ed0ede264c0e6852f073213c405a8aa30c06235c50e818b0a9235b462d89c88edf14bc5c343dd8b5229948d4837518e20dcc00384731eaa0b94640876e839b14bc0a040a194be017482e8a650dae1b5430a8a3b14c6282c264853917ee18240b8839912e623b427881491016211405f819880bb07340508a5f14ca1b3c5238a0b13ee298c51d8c710f9a0f7431c83d100b91f3634182e0839b028453289f714be1f3452386d514c629940e683dd83860f720e6ca63147614e45328c71060a25cc47689330c2a01741ee8d8f1b360f441e98639039a113c4d747cd814240c21cac5b10f9902860508a63147644244f089f706820b4405d8d7f13ee2784531834b175214bc4b989330c56071c7c784ef0afa0e5460f8ed481431e1c3fd8a631476232c474875d0a5e13bc51d8a6313ee44246c78a470a5e366c4b98933038e0b3c19f8a63221228ec52f8a470da641742978d9b14b20cbc4b988ed12663b2c30984ef17da13c40a082b1141631ac4c9886717423ab44d788290abe25d447582d90636028441d48eb93920604122890d115206e40f281f719e21a4452848e99ac635fa465c57d0eba0e543c98e9311963e3a46fc4ed05a1219e0e8867b06121b4c40f881b10c6204c43383569077366c516897311da20ec50e48cb88da166c89d48c38efa27420b1c28102c601b245bc70b0d6e09447f148ad98e2010c83a48ab870a001a44cc787113122963ac8a651133226465448a38a5a13ba23fc89d08fd11de35b86bb096a11da450c47f03020a74326489d870a226e1c180069133010c6384895977a0e3c04e4337866e320a3edc7db11272eec3d1487b896e320a3d5c64b0842143c0c287aa8dcf289c3738a2490f3003c50243298eb60ca243bc7050d6d21a631587611a36196c01e8a5090cb219458f85750af212cc0034865827a2b4a42dc69116f50ea61d4909890b316ac2da80b087531e1c61083f3075121263488b3a908f0ffc4f145db838209dc3a842958a7a16ac76080f9007d03c620c86830bb6211c14a8515030a03c214ac683052a0cda423cb410a9237ec34180e70a1612ec7d0410d8fa604323ecc6cf13e90fce3ad83f28ed31bc482743f38eb20fcc3ec8769108e1f661f988491fce1c1c04f86cf0dd51c4615090b487e71f64337871107e6027a42bcfb30c6a0e3400347118eb21f643d18bbb0d0e1c42424c8490ec2388a424c0031701211e306809e907b02fc4c1410d821a0e242a948338d1e2cea40cc5d711bd1f0e321828d0c7d1ce65c4850a8d9b1ddc0c345e78a92012c6758bfb033e358469180068657179c19546c78fba19be1c4864f8aa61e8a319c2af0749186e339843a8c1f000c802460da00a1e1c00186a68bdb1a2c104864e82fb1c3c0be45d98fbe46222b2c5e10bba001a2b1c74f19b61cba2b0c4b90e9914a618d84e883bf144428580e703bd148624984de89d303a458744658d9a1b1c056417f86f217b20a1c14302fe00520a1d11702fe050a1f8c4210a1506de15e8b2880ff1804301848300fd031e0c389dd018e2734299802f0eba27541ef84ef08ca0fc44f0800313a215fc0db4465818e27340c389dd005e1d744ea81d31e490fc64a188bd018e27340c389dd0a660fc4017875d13aa0f7c27784890f0e1dec3bc866f1ad1113e34282e087e314840c380c7139a0f7c06089dd0a6613ca17fc90d0d6d08ce3ef87070f461ad42598064829f0c5c30741118e0a14fc0ae82e681ff1a2c1608c990ea21fcc5e740c7818e03fc4eb868913b61a444cb8683030e1d7c3c3814f07e103fe0c380c70c760b844e8802f002208ca063c18713ba) (ReplayFast.packedGroup 6 0x259c21e86a4812b024c0bb893b0d16259c3d787bb0f8e25cc4b7895708ca1c847d94093812a025c4a581771276024c039807100de015c029809900aa14cc18c895b0d0a3e7c1fa84390cf2078a04ac097129614cc037807100aa01cc02980571112089449f809512ae05e44b981cf129e175404b894b0cce026404982fd08720fd463982dc82f31dc40bc8d9f12dd07c6664879a839f025c4a5852709ee05dc49d809300e601c4037805700a6026402a81cf015a19cc223843907ea19443458967116618e20e7c0971296149c27b81771276024c039807100de015c029809900aa07c40e784390cce19e44af81e392ce14fc438860f03c5073e0bb893b07ea0ffc7cf895e812b025c4a5853902f2256c04c80950c12162c110417982f2025e2a183a312ce1854371863912b6025c17e861b039e251a31cc66d1ca1186e3ae896f0eee0dd44a140978c2a05dc49d809712be1a4430d89630e361d2a30dc3a312ce1afc4ad86c1044118560bb893b012e257c348864c87470154039805700e2014c03781771276025c4af86910a7e078c1d1860f8ef225ca2ecc1a10c51150e0bb893b012e257c2ec89731bd211941d1896688cb1f244a3813586fe185a04bc07300e201bc02b805300aa025c3d285d912e604d44ab854312ce1f2421e8947015a0dfc4b983ab070201cc038806f00ae014c02a80070e3a11922a1c5d912e60bf40bb893b07ba250c18e839d928e0d041ce41358bb2150c0bb893b0f961f1c4a3896703de183a04bc09702690f7636383890e261aaa09ac615128d025e04b8099026a250c1ee89670cc21cf4376837712e50f7617e81771276024c04a81ef126e14dc79b41ef858218e209ac3dd012e01cc038806f00ae014c04c80550c361d74056865b026a259c39e86e30dda25cc3d183ab0b5207ba09ac05500ae01bc038807300a605dc49d809501321a8409a89570a5e18242be857f12a6150c189877903c5186e3f487d512ce186c4b945d982ee24ec3d887b30f5e255c2ec89468c730c84473461b812e026437686610e79020e041806c844b0bf404b8095044a251c1d2861b044a251c3d987bf0f9225cc4b7863712cd186e4ab8225128e1f2c30ac2fd039d183e6b789368bb71ef411045d9863a259a2b5c7f319b508961be822487bb1ddc4b74319812602641ef861a85fb0bf418c434d89b60dfc1c085d9000d0bf61828947069a08961b889730efa250a0f8c1771276195c342844682f3252c3398e7682ef05dc4b5830902f238440bb83dd12d505e6037807100aa01cc029805702f222240bb896b0cd20864112896f03e2251c187875d19d107c60bb896b12e601bc038805500e6014c02b8179111219a404b809306fa24fc17e81f0844b25cc037807100aa01cc029805702f222240bb896b0cd21ddc1128943070e24fa0bbc1770451119635f81e282ef05dc180ce6912cd05de037807100aa01cc029805702f2222410c8177128e1d6c056865f0602252c6a48937060e33a2180c06f00e20154039805300ae05e473c8888844b01bc038805500e6014c02b81791112025c04982f103e105de112830106a605da21ec7bb04431d744b7417980aa01cc02b807100a601bc0bc81e304421dcc4b74221844225ac18483dd80aa01cc02b807100a601bc3ae80ad03a219d46d34221844208a63ac896e84430154039805700e2014c03781790442078a112c7c50f5a0f72110c07300e201bc02b80530eb611920bcc22912de01cc038806f00ae014c02a817912ce088436780ac844305e44b3822912de15ac3ad896b0cf61eec11081e50c9a1b8c7284221812e024c1848e6482f3183c2b582190e0a21dc110895b0c72306c6c181c10d6a29ec0df848d087a30bc3a885db02f20afc13042218ad614fc0f281d1012e024c110822506020c241838677128e25ac49b8d491295183e10c807300e201bc02b805300aa246430a80ad0c9e08a430746158432246430a864f90ee259a30ac1c30c2a1d6c4b54615861219ec6d342299b3e08a4147c75912d508a611489670ce218ac8ee42298ad608643ac896b0cea05743f48947061e15ac04b80930452079429f415d8e0a1adc35a874f0e9a057414784a90586001c1ba81108ad701cc038806f00ae014c02a86570ad602b430a91dd12d5185634387590c1e259a1cec097012a0e72308c0ef1f15183e367896e8ad715ac33f89670d0225ac32b809701260c243ae896f04521eec0f288b31ca1179e32a8f8b05d515ae341894b0d02195c1fa896b0a66024c04c8438886321a43368a5e87db22ec301435b8a5e28ea1acc78719524014638843106b615ac64083ed06b242921adcc710b3204dc1ad886486b30d6432c45a788ea18444a8459586ea14aa2b5c46d1d3e01b41b9837519c61962218d0050f0e31c445280a102f232a21f6cc810ad50f8e3ac88ac87931f741e443dd92e60fcc4ab43c9870214ac1d5c37f0c9d0d3617a837d127d0c6617a893e8567000c489420787c6355420541db8a5e366c27781411d5903c63ad875d0006299407881db014232a4802917b1ec20e147ca41db80061d7483a80030eba03c481990a505ca11cc44e40f3818a0cf2078c00301e2076c0798e2683b7000c45282e081e71e1c00180f101e6297c3ad80a1214a1b048d490b714b103ce00180f30eee27840bc860e838b)) (q (ReplayFast.packedGroup 6 0x63a21ac009177d10a600480310e05108e01880091d59082e01880090415093e0048031049d00ee004803a8147002405143e38062002423743b98062002444542b1801200c415840f58062002407a43a3801235121cec0090ffd0e4e0048ec2871f00243fc4337801200c44024327801235a2191c03100121ed218cc03100122f82189c03100121e32183c009006231aa180c0090e810bfe00488ee85fb002483242df801200c441642c7801235920e3c0310012071a15cc0090062231a159c00908c50a460048d78851f00c40048d9c84c700c44534261806200246e442498062347a114c031100508960188806844300c440042118062002454041ed8062002441341eb801200c441141e38062002440641df8062002440e407b8062002403d41cf8012202a0dfc009103d016e004805a833b002440d417980122a9a0bbc0091741057629586b4825f27a442c89e481ff1d4c59282c281331a443c24091894e0672017c099005d00ce3ef86950065023e0f681f9134901c628e8a16808715fc3a140378fc2175431140358ba6175c003403386fe001a018c0431256084409788fb008624ac07f891f006a00cc0bc80310a520924483403181fe247c09788fb02f204e4485803112360c84048808e8063010c4958533006200dc038408f91fe023c02182f5125504be09788f702ee0572097c12f008624ac33e890b0cf6249c07f891f006600dc2e781ea82f3010c131892a82ef010c184892a825f010c4958309025e24cc0bb8e5282bb010c4958031006614dc736412f82ba23ec097890f008624ac07f891f06121e84047415d82ba245c00189130afe010c495812f121e03fc48f8bed11ee14a447f82f5011d0576097890f008624ac07f891f006200dc2ea8e2f121614cc0ae86570d0a373448d415d825e243c07f891f0baa38bc4858043125605e447b830b02b905e62a2894d00a90576021892b0a66078a09cc691083215240ef412f808604ba038c6731b99010e019803700e2243c02189170a3204e2021c071121e0fcc4998033006e14142df891300861df4481413989fa2f5c0ae82b3126501c607f891f02721d64038860d125d04e647d80ff123e1794485875b123619dc09c88f7060e394a09cc0ff123e04e401a8033058e152c47f817911f60bc416f41798d1e408a07fc179037e03fc48791df039e246c32e865f121623ec6128cad0a8e3254362808e839f1d6c0bcc92b02f224cc0e7822106fa023a110c37d05ea23fa0e7c92b120e0c140e788f71256098411488ff044203fc48783af0449098648381cf11ee24ac07f890f02f224cc0df803500663a9c124c4c111fd073e495817912660924001891301fe243c13088ff071e0e3419580071592073a130c92b061608a601a82288493249c33091de84671e8c4ba832a845300cc16f4221844223ea112c90b0cce477a110c66923bd084647b85370616078e01880331cd906fe0df89330006244c09c892b006a00dc5d8891b0eba073e3ba892e837f04e44958179a3be196c48d81778eba05da09cc13912661d640bbc771125d04e63eb875b1236249c3e786cf125d03fe09c8913006600dc07f892b0a0a05762df85ab114a0fcc48b41398dd204be49580ff806600dc766409b8a3a26da046c57f141d020604683930542020204cccf712d1025e28e853313f102563ba863f1445024e12f8257027204bc235806c80e70224045889d030101463f48051012a024c3c980730d6a14ac04c809706ea062404d824916d902663ac8051013101ce0288759149a08cc62b87e900a2025404987930b3a3d8445b80970ad2001c0c2837516da026a028c7e900e61c1435a80510f26123c07f8cd912aa165c26f8e7281ff1c1435a87e900a21e4c247875900e603fc35b8c2f0caa06fc14b821106f646342548e7306e20b9a028c0730e0a1ad407f80510eb226ac35b84290fd20d7454c836306ca0b9c235846709161d4c32a82b907720eec21a842304c2001c4c78abd01ce045a04ac7590fd202543c9815d05c2166c4aa859717e905763ac8099949a08cc62b40978fd21d641708de312a902563ac835d13ba2934119905480e71c1403940938eb22a641ae89dd01261e0c6b840938b360c4a039c7e90d1232640ae407180920f8a02bc53b0645012604980710d1e1c5c19380950dd601cc5d787db00ae0fcc001875b0092025c5048a1b147228ac40a8b82812f353c74280030e2e192c1fa84fb0d9e350a024c2ff009102563eb889281271a3c38b87a5112501c61f9868f0e2e20cc32583f5175e015c03980030fee01c450d8a390f5224444e340738c9621ec19b40718eea3a3450689830a4a111202bc71706562ce43b287aa80ab0cac7e2404980960a4200fc009003e357c02440538012007c0188aa88013014c4b580570012254c3ac805480df15fc5c5405780ae3844029828e80af014c4b5822912e6014c4b5817712761a3c02b87d70e1a224a02bc053060225aa029c05303ca089449f82fd05b501563ba896e80a7025c4a580930132256c02985db12ad014e02a89730126025c4a5809912b610f44b380530f4a0bf41ee8943073a05dc49d82c106fe336c30b40558126025c4a5809912b61e9c1104053812e252c0bb893b00e601c4037805700a6015404a8697015a02662998318812b025404980970ec2) (ReplayFast.packedGroup 6 0xa6414e8465145a289c63a86b70dcd119614e8a2706660e241948a2901d6279c3e48476853b0ccc149814f09221e7c14e8dd113f50a761948a29029e0ccc248879f0baa283414e8a2107120a4c2d4842b0a4e1d3c25d899f0d16119225dc0eb13ce34bc4e8429d81d6279c1c689b9053a0a4c60d8a23122a267c34b874e89230ccc5168975050d0cce0c4814f0aa6350451684b3066511de05289d0875703ac4f38329060a28a21b1c3ab144903ae0758a2d09220e04349834d86ee0452075c0eb18dd09ae8f0847681d71fac0758a270922230c1ae875d0f26288455986bf144a0b9425a81c4829f0a840c484bb000d03ae13580eb13f60c744cf84dd0fe6053c3c985df067e38544c1414f81d627ec18e899f09ba1fcc2be8ab306c60afc3ab86570d12288c1948a2909221b8c5f68acb1306053c4dc40eb865228a426f8a210ce603ac5ce899e81d7137c1a38a2b0fe62884075879306ba14fc16084910542168430d850d069a06241cb40eb865228a42be80eb13060f7c636461b89220a840d1852b000e1c4c35145a1868e28ac31b859f86e234b4516450d8fe6333c29f44df868e35d2049c6b50107097412b8093000e119c614808281d71fac2d08ab30b3e0d8c0754491856631c41598a2d09be34f4008828718162acc24844df86ba084a1d5c6bf1af50cce3bc86b514490ace3f083aa84f71e1c638426b868e28aa10dc7e106fe0e041d58721000d070e0e78844836b00d471b416d865228a417a89b9060a279c1b88cf68257035c15940a78cc209ea052c32914522ea43bb8a2b060a0d0416880a507420e7c15287811af605241a088cd036a09ac199816d014e04ac41c81e0836b233442581e0814b0cbc1098a27065e02942d481b5143e175426f8a0c814b289c1a0832f065228a4182850d0c3626e426f85fd17520b4416d82dd1e020e7c6ef821b014a03e40e1461b8c9e1ddc515450d8eee28ac5c7864f1371137e4e8877714560d041948a29060a1cc428685a90426193c582861b1372288c50f85fd0d8642ac2d98f0109be0e7a30dc9d10eee28ac3f3839902a61e04512450d93a21ddc5158399036a1df450f8a2d0fce118e0a98114836b274423181b50eee28ac3be861b1459118e27b832914521f2c4e88341060a1cc43bb8ba905a228ac3be8d95145a186c4dc82db05ba3c041cf8daf0436377c05281c381ba0abc42e8834836b0ca451487cb0bee0d044dc82fb073223345068a691b7a2ea416882db073e070c6f281e5036a086c6ef82a3133e082c28684628c3716141948a290fa218dc50f87cb13a20c141a0839f0546186a327cac90b0907261948a290cea196c4cf81c914450d1e1a38cf68c7338bc4fd462394a2000c51144699442000c523404988d2012230dd1411591183e8a78ba50f4a183c30d86158a96185230dca5500061dfc51446158e0e052c3d145ed960a1c342f684b70b09183e4ee914f00061e0c514460d933e000c4d745fd80c60e821a3c78718e234243ee8707068d17ce1948a290a6e02fc278830b1e550da60bc8368806f15140d580368bcb26241d78a00807f16ac01f45db9cea14fa2c8c0bf1315162e05282dc885f01ac21742778d6e09dc3a9411f8342039408f4569890e13ba08dc18b0235152e1c486950d55132e1c6832a805b132c39087230059132e2c284211f561452234c89900061dd41944147814e051c09443f39bd613ac28f429787c238e2100c20108d1012602488ac81c3132c02d8880813f12dc175818900c1012604f80e100921ac2070c75b01c2152c3eb83f30e4e1c5c44a87170c9a04ee35b82970275152e1f9875b11261c5c386872687e70384346809e81c328241f98a390a5a000c070875b0be5151e2fe83a689fb13f451a41db817603040ed454393e20bec4e1443d93fa308c51842139a7a084a20dc41b192509f611f827d04810f4e18d8cd0868f19bc63843298652267c1e989e70eb628840e8875914560d1c56e8187070e16444dc43d38eb228ac1a383770d990ea63798210867707ac0f043298ec235c419480e107e60f4c45243298eb628841d48983067632b44fd83df0652228c50f433b8676289c3eb8347914a0d1c1e9c77114550cee1a3833a86531d641d489830d3e0ca219dc75b06750ea63ac8a2b07521d641e2cc7106ee00ba1d4c0f70f390d1e3b08d7082970f1435a40d598e21a9c51589e70e620ea400385430ec21ff42fb89b905f631c4353871d09321ab4515899f05ba0b6c06481e51f76288c33085470e8a27ec299834715fa0b6c51181f706aa0b744668095029605e40bb843d10ea0354230822107a60f1a0a5c7350295151e4dc82fb05b607e416e8c6f119a28341d180d9080a0ee473345438e3a344c3d141ed83da213c0fd411983422f2c08c453f95321242292c189176914160df86e089fb1c5450b44df80f6217c15744c189561452125c24b147912a652a82f51381123e364803a8917298c5238fdd14a10a0677982798e3e1c7435540f384f22a74140889d01e611cc7e6446f946e286488985ab000628a2178cd3113560bc44e2446b993e0acc31f44659446118e5c689fa83b708840bb403183d605da004c0310012076a223c0091a751116004886680ff00c4004807e829b0024018814c887b00c4004876880fb00c4004807c83c300240f0418f8062))))) (q (q (q (ReplayFast.packedGroup 6 0x289c3e880d50a9628942978a0d1a6e0a1c08489fb07be3c941fb86cb09e6072c0ed42878036279c1948a2900aa287c3e580a513a20a04513809514561f442a58a0d0a5e0354512826114420c14466850109f605d42d48387160a26e418c8a228213006c4f383291452015450f87cb014a27441408a27012a28ac3e8854b141a14bc06a8a2504c2288418288cd07ea0e1c4dc8f3b0632288c0848af28503098451086bf0f2a006c4f383291452015450f87cb014a0254414826114420c14466840d03c1098604a8d7482db05e47a040958f12098400d89e706a605b41948a2900aa287c3e58287059e09cc3c38c711a12233437187170e0e1a4c5118a2702d6198436a9059012a2a240f5840d02ed098600d89e706a605b41948a2900aa287c3e58287059e09cc168878718e233dc4668281070e0e2c586840d073e26e46a08191196637842c584991d9e098203fc60109f6126c03f42819a123b8c67b419381d23e8c28a40f9882a001a023cbdb07da011c1cd822a81ab1f4430a401b803631c400d8a2b0eee0ddc4e8401b8036288c02a8a1f065228a406a87b10f8e0a045168a2705320ddc1c082f90326045206ac0f901aa28340758a2d0ef228941a3818901f10d562be8008868f01542fa85f081ab0ca451480550036288c07c84f70bd603544dc82f505b607941c0913705f10ae61b38aa281f3006c51182b901f1096e0e8843481f303e4506801b14460a64516825b065228a44dc82f50efa27441a383751cce0b6c0d88e04868f289c12d83291452006c511828705ea0a64516872d01f2283402a8a1f150e1e1c1cc88cd17723afc1b383331af60bd43be866d03a610d2199c249088e181a07cc01b14460a64516833313721df44e880f90d450cce00d8a2305730a642cf425b8036288c2d4829904b61a8a14cc7d506fe2cdc30b425b8b52006c5118299145a096c46142998faa319a143c055143e0ca42978a2884b7015450f8d2b01f20dc44dc40f98036288c1948a2905ea0714032cb33094d006e1948a2900aa287c46680f914560194297825b05020ddc1b881c5145a26e424c82f52156267c62d82db019207dc0fc801b0b7605041478e011af5006e0e2879b00361b8c3f482c118664504260425b865228a402a806506ee34a450688cd06e207144dc849905ea399c20283a280cb096c510806507be015450f8329145214e432d88cd15b2074c1438811052213ba143c65b15b207441ef88090cb62b640e581d307be14e421d843709060fe40ed84f2811f0f7c29c865b09923c940e881d309de10ec03e82911f85019612d8a21065228a402a8a1f119a01945068d2d145a023c109837d1371084e09980f4811f03e451583291452096c5108055143e01946968a2d0faa28347648a2513f618ec1cc88cd144e156c38382f501ea32e404782da80cb3b2451280f91456084c3ea8a7f00c90a0602a8a1f065228a43d887c7144e00cc516425b9aea03e607c8cf4838729c409840f98f0e0ddc63840eb86fe0caa019c381006503562a883291452015450f87cb050d01561948a2901d6279c07c87c9014a274412d80d50712070c19989830a8a015206ac2b9137203ac4f38329145203e43e482990e62070c05289d104b60ccc4c18545050228ac3678a2106a60e241c58f9101a90a061408ef307de2b548e683d486670ca451480eb13ce03e43e480a513a2096c14c87e314560a041b142b984b60ca451480eb13ce03e43e48287814a0a1a12dc2b904b6288a15cc2b903860a64717425b83860ae42a08a2d04b603e414c86ed18a90ae6516877101d6279c1948a2905720bde1828d8e857328ac4668329145217dc07c89fb1af609ee36983df188a1224180425b838603e414c83291452198433c86391445070e0e18a2b1af609ec12d89b901d6279c1948a29060a03e43e48a0d0a3a3bb405281c30bee233436981770602426c77b8bef05720f7c05a883d059e1afc4fd84451052153c4cf8ef906360f4c025811d031603241d28be50b8a0c4a13dc27b01f1096e07c825b04f7070c515875d0da2288212dc329145203ac4f380f90f9228341828f0107aa035c66a8f3b0a3a3bb40e18a2b0e620a642fb88cd02f221040cd83a521e20c4c77c88db145a1f4c3ae80851ace11ac6338a2283870ca45148a0d0a3a03ac4f380f90f9217dc466816d1dda0d5413d89b907aa155c2f98b0d0386096a13dc27b0eee0a1e1c389d08393439c060862d05a503e6513834701d60ca451380f913720a644f385f7145223345158637145a0eac14387790eba28846c781c9053a283471b8983107a14dc5f68f730c260c0214ecd8f0a3a184c0db829d1dee0ac41a78326853b13b47b98300836f13bc31781d306010526077851482871b2c364817681f30ca451480eb13ce289c07c87a50f7e1ecc5158a2d07ba118a07cc329145203ac4f382fb144e17dc46680a513a2052451587e70eba28840a189fb0a660f7c78080f91b8a13ba0a1c0eb13ce02944e8875d14421f9c1948a2905f60b6414c88cd09ba050c1ea8f0101922cbc506845b0a9e187c2be8ab3029a06dc17b899e828713743f38299065228a428b851d0a6e310430f8a0d1306069c0d08791180a143c1de8143163d05261a38a2681f30f5419f8e9307420b442fe847b01f205241b44299829e16a407589e70666) (q (ReplayFast.packedGroup 6 0x27c44f586d313d2230411e82b880bf34cc1e18305061625f41d7848505d607941828d3307860c2c4be83af13ca012c4f4805f0916055424889f70006035411e826882ab017c69983c309a60c14185897d075e279402582ed011604bc53489e9017a13ec4e583f508a60f4463084f30afa08f405a801b022e06bc0aa815f10c9122e3d283d307d21c4c6ac405f9a660f0c175820500be122c04483e889170bac69983c3040a017c182830b12fa0ebc097863b0112122a248c9f10cc218ec6cc864089170f0c2c283851c624422175c305061625f417683c31a660bac1d7848594d2032409784ff13c911ee3488b0f04fa2e6c2424477831212dc02f446f9a660f0c10280e90a2a38cc2b2910908d71dec00d41278af6006a044c3c3011616141e18305011244243bd801b0efa272c3bc846b13dd00ae3508ceb009600ac1d78a6913ca04bc09384d31e9e001a093c04b0d42049c22b808b07ea30ac709402b8d4233ac025811f09ba335c3f38561005511ae7b088aa84fb082442d827d1ea1119e71b8035040a11920b0c6a119d61f740b044258a2a12ac5b6842488cb03a418d82ea88c70cdc1b182330ca60cd2024c0490c1d116e02484a885e3012417844418092332a21bc0490915107e024846e80bb012402e40878092021a202c049214d00f6024803c87f3012454f41fd809207f210ec04904390fde0248a8e87df012425e43e980922e92170c04905c10f4e024914e878b012489543c3809241821dec04915190ece024909e8757012481f43a3809241ca1c4c0491c690dbe024855486d301244d54363809228da1acc04911c90d5602489f286a701243fd43478092295219cc04913890cde0248a5a866b0124503430d80922862135c0490ab90956024898e8467012452641f980921a920e0c0491485059e02486a882b7012453541539e0218ca0a5c049043a0ebc8a2412b805e1f440958707158e08cc0a5412b805e0f243ee83dd02a5049e3508ce681e31d7401740b98d220702050c04914cd00be017815b0d4d00be0508c71005e09e407840ab83f207dc0b3812b080e07ac0f08127017202aa0b3c13308d5024e04986b681e3028400d8775005e31c435b86b504ba059c4fa8255070e271c078838b000e12c4561851481e30124050801b0eea059c4fa8a6118e200bc1c389c705f61adc07886b5010609741c5800708e2119c13582dd125a032406180b284ab0284638802f0d6e097419585530d6a12cc1c582f882cf02841e2414f83c6225a078c0a11a2a00ba050c0a1000641d409e83371eaa02964ba80068143028423a8579160e053c49240a18092000c83a80a502ce2c7c19e831f04ae219485280f1000e2c5453382550ee20d6405040f1831206142bd91f501650286024800320ea059c19e8257063e219485281451d5215f458f8771010a03c405089f7148e1cc429784ef07be0f8427886db016a02cc0c28007093211cc1868d3e82cf02940019075066a1ada052c049000641d419c84730d660cf44ba81c50e22053c19f8007070a41842ba8167014a45bc1a38caf01650d1e024800320ea44cc1d9877101e21d7a19cc14f0af50cde2b686b5000641d419b80c50ada04f489e800320ea0cdc062856d026e12e41a343378ada000c640907484ab09540019075066e03142b68ad6866f000c83a8d1504aa15f419c8473162a15ec50d85a9066e2f8c0594339800641d4172cee3000d0956001907508ea0ce409e815d0092000c83a833905ca11d42be8a61151613bc1e8844104aa317c527433986722c1c0c48b07000641d463e85a70add0ce623a8339160e42042b2433988ea000c83a8137027a0b940ae833885cb04f409b847505ca420403683e9000d0ce652e800308ea41d45328a4506720d1e48e849505ca01b219cc3f5083e313c5274337809229845e88a1a86530c14168416180961a8400184dd0a9e154c313861f08b2058424a85a4858b16bc141c57f0db103ae075829880931d64024428180060352130c76313d500b6265802c82af055c162423d8afe27a20c3cae5067502960b3836e811b285c507808d181a27e204ac18713b902164528a6280ab0d7c12b828280370ca45148055143e14bc04a8a2b1af6015450f801b13ce0ca451487cb060a025451580d5145a103435188cd0c5609841438281144e1fec042823d014a072c1828d37001215f43c9833f0d6e1b8c19b85f90bfe1cea052c1cb065228a400d89e7050e0d1c06a86a30036279c1948a2900aa287c3e580a513a2097c3fd8a2d012a28ac18288cd0f260cfc749833905a211ec0ed80b5107a0f0c05980c902622f5c5064347865228a400d89e7050e015450f88cd06a908f61948a290c56006c06a80550ff6289c4f3809514560a1c4fd86a3143e1f2c05289d1060a233416782d3067e1b443c9857d107a02fc0048445133e012c0c08245115224340dc81e50c3208f418d8691137207dc511418192ea1aec35b8181096a2272140c3291452006c4f3828700aa287c69b8280850f0c1441242818e62015450f801b13ce0ca451487cb060a025406a8a2d081a1de4466832684c303545168779012a0ca45148055143e2334084c673028234dc1ef8f251d9609cc3f681d105220c9c40884c92401035604a8a2b0036279c1948a2900aa287c3e580a513a223341308a210502) (ReplayFast.packedGroup 6 0x2fac25590e105da13dc25882f9095a12d41b7827509ce124c5c1828104d2066465585b5023603f225ac2f9095a12fc2fb8b31095612c417890e10a46012c226c2ed17060a040cc85b5043e181c2be818b0cd609a217cc4bf0bee2cc425584b105e2438400182ed09ee138c272800705f201ac249804b056a03c441f844d023a32ac259cb8304d112c629184f70bee032417a853b09fd12ae3e38bea89532e0c00d44a78d7e3ffa184c30901c9120e23681ae88fb1df404a42c3818a124213fc4dd0ea61d3413f86a1058511ee3f384dd164911be7318254835313540d4445f827a11dc24842f385e609521e6c3cd1c1d056623981af092205645c88b2f0a2a0f34123842108f111663c38e1a87f7122c1fd41c39ac2143c3b581c2881f120c6dc43ff899a18021fdc48500d90fae28b8d6101410f3e3f482c106e6158a1cec0bf06061d1a1c6c7e9238508a63f4835d04523c3c3c9870f0a410bae23d844b000d08a63f4822683db0d1c0f68779010908060ca8191006107b614081b58efe0d1a0d3c9ef0f9628ca0b0c7170fa63f92058c49b081621b44398853106e036c6ee85670efe11f422f4089881221b443982291572078a040c4cb0c9d015637c8af68057120c39e400180060f0c699830b12fa02c400183c31a6601544f6830b12fa020404482ed09ee00044f186a1009604042a784dd1db212e42078d0b005621bc0b089f7034e13dc01384fa834f25f408084b1097213742a7804b0d4211642df81a700da06d41f5865b13d5069e0d3846f0c4106d64be8089179a1ad44f7400180060f0c17a8389061601544f680811a6625f404481b513ee149c3338b8d186e3c740ba86430f8607b4000839c836b04ac1ee83fa81130fd47ae8101108e2792040c30b12fa01544f683c3000602044f1808907ea0ffc7ae89e481130c2c4be8d330786000c04480b188ce2792044c00307860e24185805513da02044f1808913e219841c68fd113ed02264f8866112fa06d44f285271e5a30dc04485c315ca02c2044c1750112203c02284390e662d3a044c7c303d50206185897d1a660f0c02a800305da02240408201036a2792100c54f0096047c00384f704020f440138ecd0f2e13ca100c4d108a2116425c869b13d627c410089f705d61f62100c9ed13d6313c4f8408993e20f0c001830b12fa153c1768d33009601544f6866107ea3d740138089017a272c1c386b9079e0f4427980b505960474317910d13d6076410043cf8a9e012c22884d11139022600183c31a6601544f6830b12fa27c42a783f51eba198404489eb004e17dc460802f017a184c3c389cb070e27dc35c877b08620f3c1e890e7036d0c8e2da83228127345404944958abe168a00ac55f0029006e2bc801a892315d400d40c5818a006a245c59d003504de09b801a827b04f400d44858b36006a23dc5e1003511de2e8801a88eb173400d44738b96006a237c599003511b62cb801a88d711cc00d444b8bba006a218c47500350c66236801a82ab055418c43238dda0c8a213c7b908190ac615882d0801b1a4400644239812070220ed143068d052e0a580a083b71ee46c940218042076a039c37500e50e463dc839087fb1fac2f440df8d36037a198c691066100960128422824b153c092425f8a823012041c25f01050f9e5b58358864b150c19b409b81360ce2175c7d310ad0b862188084857b205c19c422f845e0cda01ec12b00790ae61fe830c804f009c1aa42938ab2025213ecf29046509d68b88334840b112c0e041998e9202120bdd1090109057e68d808482ab24141ac411782f609d2072c5e306d103565b2835881130f9c7404081878634cc185897d040a012c02a82ed071a4424149824105c211aa02ac30b12fa000c69983c305da015404089e280ab012c2a7811f00a9020617683c31a660c2c4be86bd078634cc06a91091be60bb4185897d09d210ac06a82090102272c1c18b0f0bce34746468e5b083a2b5c8864081865e020202ac209009611ea001cd3307860bb4182830b13d225f400189ed00aa017c4f1853909d204bc04489f701ab0e1c079408989d22794104877913de2c3c06480e51f162d54281405f80961a4413e4055878634cc182800313da2bac04481b080070c1402a83d307d2000c06a812b0efe27ba02ac30500aa017c4f28305061625f40af8d3280bf055418289e900be25b44f14055860a017c31d830b12fa34cc1e1824700aa12dc21380f3070611dc2324055822e0c1469983c3033227d4327910900aa03ce05e89ca80ab1de44f78c810ef6006c192895501e601520ccc787005d0556017805f0c7616a4182812f07860c2c4be80e91a661454123811713d2193c88485af00360b842b889550b360af43c7903a822f0c144f4805f13c614e4333863b061625f46998219078627c4264815501d2045c2d4851507ea091c21c80451026210c15c860902e205040cc42b98afa08f40d7c5710035045e1e18305061625f402f89e313e2055407489e9099214e4333863b1a660bb407e8bf7031615f40d783f5048e10e40208be7022e141c655823d04d315cc00d41af860a017c4f189f11a660c2c0aa897d02bf0f0c237846482ab27a433389e5025e323c5a78e0701fa1bc4377816f04c5017e31d8305061625f469983c3075e2794097805f05c21a8434d801b07d2))) (q (ReplayFast.packedGroup 6 0xe8c061806b80da00de12b80a8801b01a41e182f1026200dc00b82ed00d600340cc406b83f20a0424a81a502ca334465385170a920324186841f09fd00363bd83c305e201a4245806d05761e540358a99026200dc0fc804b002e0bb40c581d7001a0e8c102c29f015313640e2400d82c612bc006406b802e1162034c75d0262005c01b82f100d204e418683c303f2107c34882390faa0664035836300960bb441f83bf031602a40358241063208ea034c017047e0f0c11c87d5033204c4178803700960cdc17682750d3608143bd82a300d20f9424684490d7e06ec1a38f2119160e8c6408bca85471f543bc834706322a5a0ddc3b7078501a603483b703750a7e156873e8377152402581ba84eb005c3c38e1b078608e403582f1026200dc02582ed076a20fa11fc78f047308e4242823f002e09a63c18094847f0f0c1bb877b033108e61e1879306ba01ac03482f1026200dc02582ed04d2123413a824320221aec62982ad157a08fc11c84490776334213ac01705e204c402582ed0d2208ec0f6426984d2125c00b83c30f260d7404a81ed0f060c62134c3c305e204c401b81f91662133c134819f000e42041214269806e0f0c178813103f22cc400b806b05da09a40f6879306ba01ac034804b20221aec62982ad157a22d411f426987860bc4098803703f22cc43c9835d00960bb434882430477404435d82e7047d07e63f581010cca177c26b8a98806f005c017803703f20d8c0cc801707860bc4098823b020107e601b8199002e0cdc19a82c5002e07e401b8199078609a40178017066e1e1c6df845a84d311f4120c2410e320712132c58d0b120d5c0e7886083f3005c01b8199005e0f0c0fc823b86ba11f20fcc0370332005c23e8017066e0f0c1788131005e040401b83bd033208cc376878705da1d7471181f90d7e0d1c0e284d9055a243411d82a308c500de1408017005e0cdc01b83630afe0cd4296878717b6388a01bc3c3002e0cd409882f10eba040410d83ef0cca08cc01b82b324060c32121c01703d9090635a846b0389085e37a83a882c71c640b141ef83de1ad200bc2f5002d07fe35a8c0b03df0c6403641d9806a0992049c13d0a56024a0abc1571971062e3bc845a83070d740b4c7eb08da1e4a098c01721c20bca078c5d307e1039e85d832a815315fc28c84ff09e2032405440c3826e0c7c0b480c30862006a066c0e70a92322a00bc0f1002d022e2358475035d005e19c90e10786005c06682f1011604063f591ff057610fa045c1011f7d005e19c810117d608147de801704ea26ec0458199040a0ce43bc87870a7222e4084408b87860ddc0454101878603340808b47005d048618c81ae8203081419c857d002e3b2c13a40df8fe62a641ae866509b6423459284810a1903361e1802f06ba022e4d887830efa13d200bc33902622fac8708017137604040cc82f10096022c0c58121027215244df86610dda03341e8863f07ea037c22840cd867243841788121027226fc00b89bb02622fac1e1808b033e069408081990dda033410286610a5e18bc16584f281bf43842a487b1097e14bc593850a819b1984870854905e2012c1e182ed0d36037c74080cd07ea001c15a8b530481048619c90e1002e14ec1e1808b033e04c45f589bb020206643d882f10ef2116c768818281170ce40988beb002e26ec08081990f62022c4df86ed03b2048419c90e105e2012c1e182ed0a9206ee45f8c8a81170ce4870801705e204e4534808b07ea015a045c1010672438400b82f1027229a409889bb03320ae4348804b05da022c0f78bd682430ce409890e1002e26ec080819905e2012c176852f0376048434881390572015c0458bd707ea07be22980c907a23954653412182020ce4870801713760bc40988beb03321ec4102804b05da26fc7df84e10dda313c24583f50242076629d879a824315240908cab00360dac5988450837704040cc87710eba271a0b1c46b0d6904c619c90e105e20f0c17681570d4207bc02582c1048606ec098875082af07bc35082c1053e085c38783308263134c1988fda82030ce487082f10786040416086a103de1f7c1c08b6911c63262080c02f06724384080818b17d6005c4dd84ab0eba081415e828106720f0c297857f0c0600fc2d48269053226fa080c339002e26ec1408101016a010a080c01713760ce417882ed19a2329c2a480c914ea0ae200bc33921c2040400b40618fd62acc31440178a9e0bb4178804b078606ac09088d1030a3c84098816308ae114400b869b0ba600d47df8061056a1fac7ea815682c70bc41e182ed09ae134400382b500c2055e12082390d36058c7df87eb02ad005e2a7804b0eda115c22881650d36005c5b9413185e2012c2a782ed078606ac46881851e42104420a85090262001c03082b503fe09040ec84431f7e1fac3134101a1c20bc41e191c7020214940f74269a1c20ae42a482f1009610ac45c82ed0a5e1b4c17c82690c12127426384f101820b2c02d862f0e6621cc1ec84090c7d09a629790e105da09a217cc52f0c0609a60c58bf90241060e04c89be823704dc00d40fd977216d429186790992381c07e80d51e3a13fc0b784470d32098a045c4ab05e243842fb84bf1662046c04584e309ca124c0258269030612a2134d0e10a4613dc2268fdf0965046e2fb8b31097e) (q (ReplayFast.packedGroup 6 0xa473381e101ae12842008839044204a40e5800b1802159a0b7c023010a161c0608ef6823f0cbc0428a1d0a3a1ab43c388db023e27240b7817114a105d60f582b882e31bc40428a1d0a3a236c47686d30246184c19d817710521cd4092416f8dc6021433686ad0c76008c42489af055604941458428824b05bc1d2411f810a1474476811f14a21bc478c81eb0246078208fc6ad0c76008c3e08429051a378203ac69104d900061658001061a01d408f402786aa0c0c1e18389004e095208fc1c1066e0d541ac8083002210143bd802302b608cc0928303071209541b4912f080a0044041877b05da0f0c2a7804b023e05c41c482e302e905c6236828502e2419a0bac2ef00f60cec428835101820b540e581fb167905c62d48131000d04963bd8023046644bc1ac842b0bee0b8c3698d8f06760a94070c02b01c101d6000833701061bb40cd8232804f017c1b44001865e17dc3c38075118227c44f589e5004e19b43bd80010da610d4091861303960c040a6407581061ab43c3807511aa284428e8239024602e42828119869e331a05cc487091213ba03ac1190172020c008842b080a17dc3368125119208e43bd8d8f0046284c31f807509461e6a03acfdd0cda18fc0d980750f3605d40b88c5b074a0aac0f0882f10d607ec0028408836706cc83385c7110e07820d9c2df18e90496202851d05c6184c11c840501aa004421585f70cda363c0b285c318e9046605c8083002210143768119033628f208cc6f30dda10ac2fb87870cda1dec3cc80231426236413e851d1dda1b4c7338613036e06741ec8f028173020c35685f70f0e23845208a1704721dec011815b0539029e01a8e2e810704547c780110106150405c81ed22a208e45a68779147e292462780a707ea27040658f5d1315032e29b839c8173150420c809d088207b48a88d33169a1de451f89a70556074420b822b03ca010432a86e30c8a12fc22883d10c5d027620c85411c5e080c34885d7006a0964288892901da22ba041ce611f1e17dc00881ed0472454421584050a3a03545a690450cda1afc3688083039229241e5912f05c60592041c1ed01aa14741978011085617dc3c3866d0d7e1b4c36881c90ef60e7418081b71316053477b82b107a2153c0d980b5067e11144d3869100be012c09288a101721154395809d08260462008c75d0106004404280cb0ef61df404a827588da040c2398491026210c409e8007018a0a8486141cf8ef602120cdc77b0045020e00880850ef6004419b83f703821b443698335061a146c1ac85f70f0e13cc060830109dd008e236808280231d7400880230bee278400c8a0b0a66439c3c18a4714be282c476878704f5008e008840514be032c00c8a471416008c0cd87ed13263c942338e94833714cc8738da909ee27dc47689c905f6162c1ea81e10fda20ac06e8f25059a17f2011c0230032291c505853313ee23b42fb8a1d09e63b2c873895d0afa2944041829702f61b4c74e81cf108a3c9416683a102de066a041c0830545094e3f689928047282c523853313ee36a40bd873505d23c92008c01113c61d744f885f70f0e27ac299802281071c6c38c80830569008e3bd8022810711dc00340118eba032c202825300221df43cd89d50ef616a4236829f0106108a008c405019609d412983f905761df43cd877b002216a423680838206124409883190862020c0628e9308fe345215dc5f70f0e025c3bd8613004623144fc8ef905c605941828eec82cb0c4c36980e181c21cf2011c61307be3b2c79290e70b261b4c0118164853f11b415a8c0b053d0ad638d8719055b001c09e849084a709d406586e3056a0aec15e825305590af6187831105f6268c4c3846713790ab613a840501960ad415d89ff042e1b8c16588d518160ab432382f71e0205e215dc6e30576094e12982ca85771bcc37a81eb057a0aec17842bd8dc6302c3bd82ac857714cc1ef8ae105790ad606586e305761dec15a90de8577101406582750dc60aec17382cb8efa004215dc6f50de60c1404b82cb03d6025c15d42cb859627e2178c77d13990b9e3bd816b18160a7c0f7847506c204dc003825d06790b962e287b685970f7c0f588c9057b439c0f042bb81aa0ae677681e0856b302c14f847708ea0b92156c473053d0a8e605829f08ee11d4227429f88da120c18c84311d2601b41618137063d09d63ae8a050a6623842fb878714820f7c3bd8ecb0c263c9487382730601094e0b5877b08e611b4081849102620c6409b8007219e01b2128cf19198a053e0a7870082df17040b78be4820711cc24140cb8eba17dc3c381ed04723e3c3bd87790d722bc451f8a0314a6363c13d40b7816e032c08142438272269a11fc6030c020734263820080370c64049801a80bf0c6c02f423b86521ae211cc305000106662ea8198803b1e0c008401580da3a4c00a8473003a11e40d7407395be02c200ac2530fe201cc00a41d78a561ad435b847104a2001a0ddc5ab0b5e28720d2c6e50879066639c850e831727dc18789ae82cb073c441413188d606ba00bc12b03d9003600b83c3001a090c028802e81bf10c435a40cd8d160b045ff856b03621c442eb8f3c818706ac06f810081531fa41d6908d072e1e4c2908b2480d3067c066400d805e04c400b83c300d22a6400687930faa0664121877b0376) (ReplayFast.packedGroup 6 0x563ae800100ba00542be848b090a01b4133904514d20f4c02e863b22be398405c8c61043e03541b385b507be0f6405581770e4a399a00ac00106a601743c9833f208a29a41e980030d7201745ab863b22be39840ed8bd706ce034400a877914a6078411d882b0176036a00ac5b516ae08c46f0872d01ae07440e5820a8003007c042847d0002007c042809d002a1f9c8bd81110f263a4c26d8117061a024428d80a3023e0cd208bc7e70f263a4c26d80351c6e045c312411182b20272048c30d22f60594048823306aa1f9c3c9833f1d26136c088827f0a5611bc2a785d88223330419a409d83da007e00a875d0222291c4fb801f0a3a14dc04e8a1d13262784233863c803f007c08880010eba291c0bd89f711da1ab4398878702de27841a5828701720c9a0b7c001003e04443ae8a4713ee23b435687310f0e059414b803102cf0a1c193409d8002007c04e815995661e44094c257030102768bd85170fce027208fc52b04fd044600080c5003d034605f8dad049e0b5a04ec7931d260d8426d8e910c52187c0d080350a5609fc04b401f8eba007c00a809d0a2e14742998a1d1416034408a409d822a007c5238a590d921b2c3bf800102f627dc47685f70f0e027400c84ef1b1e0c0200fc75d003d03fe6d2909a81a3206412f889a803f1dec00f40318b0e227a00fc01500021f9c236801f08e6124471b91bd0c4a136c01881590f2500c623687e7230d007e08a846d000200c43f387870f263a4c04e80d1003e27bc4f589ed13ca278c37b865b169d03460b3842e813b11b43f387931d26136c04e80d108ea11ec003401f89b603fc11c8731003d03fe3508b2b01a21d3415b84750e5d007e2fb801e8063005400081150ef61f9c236809d03622bac3c9835f1d26136c07f4015800200540428031018b05bc1654091823e0b2a018c1ed002b00040188015012203143ae811113ee2724083917b006a2b0c597850f003215141294111800200c40928091800200543f38705023e1adc3ae80c702221a2c1658649148d005608a80310002024452c80150efe031200ac09114b200c43bf8014812300040188091024b1dec062c7e708da11cc08184912372091c09285150a8a0772048c0310ef6005600087e708da11cc04e849118d204dc062801509b6187c3128545035900c63ae80010122003435687310f0e00c409488ed13ee291c50e89e1068214741588d8f050e12241934129859600c60008091001a04a40b2817111da291c50e89c914a20b8428e87c10d86184c57781231c0200c20b8c001012205be3bd81658fce11b400d918682530004048811f059627dc01e8a470c7a278208fc7050fce3bfc6058ab30f263a4c26d82370d1609da048c75d012103863bd80a78efe2962048c0910002029c47689f7148e28744e48a590a3a0bec08a80e114a2196c5778f3b0d9241f436581230061038634484dd0fce05f410a80070efe0272053c1150d72029c006877b0002024439885f70f0e03847219045160244a43bc829c81c3000435084dd0fce02743b340d18c3e18948df8490814f0b2c04880010d1213743f3817d042a001c3bd809c8147145c1d981a10312310204ec46d08bd024604b85f70f0e02444768a0b148e006452c8ecb0d961b24873877f0601024635c800d00021cc42fb8787003f1dec3bc8af1140628fc50a8673053900063ae8001010a007c23e40838596021200fc00101c20212000c2390001004606882ca800300444fb808300021df406889ca802300440418001023e150400f809d0146024452880a70c7e0fd4083812588e6142a083c78313c1029e04e801101060004051801f13c21504371878308da11cc08188190262143c21890c68123029c048871b0069028e0088001003e02744f089c905ba03243c18473165d027600f82ca8123029c308861c803f00440418001023e101409280e1148e0244528809d003e18fc1fa8f5d0145007e5288a4711da09d4197842b0f0e1bbc37886d31b1e0cec00f89af0556147c368839f017e111200fc21908ce264c29b818d017e041c14b801e813b03840488a510002004408f85411392027431f83f5175a0b7204ec0e1148e1014092809114a2272409988ed0dde363c19d8063163902460708a470022020c0008125083202744d781d1082e079432a80910b1e028a053c4191bfa029a092ca5f01c20b2a08fc5410cae056c20c823481c3000404180d18ef609d2014c1d107e50006000817b005102ae24d849d1ccd028e0658992805300045238029080a27dc2fb89e1010a287428e88ed0f0e3bb478083410f06184c18082b0805300040bd8001010a10145238a5f0cda287428e89f711da020c3568011085617dc08f80291392028c528843715de1b4c05589af05563bb407040ab810a19b450e851d0da62bbc4e4832f11da10ac2fb8787043202ac0ba8613024605e40bb884d105207ec2e080d100162f944c980b50192153c18d897081570a946ef835101c1028e042840514be19b428e89f711da004421585f7004605bc14b80a302ca126477f88aa814702140b58125013243ca014c4050022020c00089f714be291c08f80850cda287428e88ed0bee00a452884370c7e04cc57780a31e3202ac1dc4029865e02142028a5f0cda14744fb88ed002210ac2fb80230f820a5c0b781650b7a)))) (q (q (ReplayFast.packedGroup 6 0x282c17f8993022228741d789c920fa0abc5db81eb0df23cfa088c65b0a5e05040a188390d961b240ce85b7022204b437d87c31fba437427c81f51bde0892088c5b70a62078c108820111020a441f640cb80ba291c52c8001147627dc47680150e620f4c065853502be062c4d786cb008f14bc69b81411e26074402d819d017e18bc16788811026011a065c05d000228ec2978a471a6e27dc47680150e620f4c4e482fb01960504143805b033a220440981110cea3c4c0e880bf0c5e0b3c023c4ed008d044647680d101f7282c17f85cf13250346297867307be3b2c3f685f92401032e02e89f713920bec0008a3b0a5e291c69b88ed07a6287407185b302820a1c0bb81eb196637841d281f30bf6053205cc57f0a5e01bc1ff405d8d72411400080150e6200ac00187870ef2237406540538ef22852015c0011d1500563ae800100ba1dec05c802b0002017423e8053002a00041a980fb1d260344245879281f70c64076844b2245034674980d1002903b62428120817300ac0298233038202e419b800106c60d541ac805d07a60284186841f09f6101c73e82e320ce0cea029c0b9000201741e9879b002a00ac000836306a601742d485af0efa014c04a82b50916121474980d1825201b205cc00100ba0d4c00a802b0dc6014e3bd877d012a302c08b402b8eba014c000805d07a61e1c0ad802b118227a44f889eb1b3227b4001879b013b1b4c59e852f0b7216ec3be84350282072c19d80090512440a015c05302b60054356800100ba0f4c3c3800316023a2c04e80d101721e6c29781410b7216ec78080ed054a00ac28240ed842203b4148856881db02b418990f5069e151a05cc78700020f4c02e80150d5a014c0018e8b02b60274068879b0da22c0405c40d19d16056c5808a41019714bc309842701473804193409d80020f4c02e801500a6000c74586e3013a1bb451e81110ef61df404889d6813b000402e80530dc60f4c00a80031d16056c5808a4114961dec37e86ff013a1df404889da813b14bc27e8a1712da363469b8e0102da032a029c75d013a0054356800100ba0f4c3c38053118227c44f5852f0cda0344051800301da1df4084843513c607447d6899881db04bc3cd40a38002014c00a805d0dc6028c02989f10002017437180d1013a27ac336852f11821e1c09789e509f60fd432a82091332000c3be825a81a3027400083d300a627c44f5801500ba1e1c4d9877b0efa272c00180d101221c6c38c800705d604f415a8127090a1acc749818081a319b4368852f118204bc4f280fb1d7e2a1c1b3843503a60cca051c77d13961dec048cc0b03de122c1b0813709222c7c175405381460274000805d07a6014c04880d1000603b41f784411f5a2ba459989bc81db23542978c75017216242b440d180a60274051800100ba0f4c3368afb0f3619b43688003017316ec2dc852f028202e2048c00107a60174029809d014602447ff879a8123000402e83d3000602443cd866d0da203442dd842701730c4c47940918b721ca2029c09d0a5e028c00a863b00020d4c02e83d30dc6014c16c80b90006047c27b80ed11aa1e643be89d502920244154834f074e065c13086b7032609740b9828305d5052637a86f303d6064439b839081db1bd4379852f0da61b443998391042e2bec076411f8dc604443be89d518161dec08bc1ef09160d843c9411181a21bd4379852f023d014e051800100ba1bd437986e3013a14bc1e98111022e26f417d8de11e0210340f28dc70caa0fe44ff83f5099210cc21c839107b6014a08bc00100ba1bd4379809d0a5e0f4c08b88b90006047e36987990c2608045a541178dea1bcc17d86d30da21cd41d283e704010446051800100ba1bd4379809d0a5e0f4c08889bd14220bec5438bb91dda3c04056411181a2000402e86f50de6027429783d30da61b443998391042e03b610082910c11034606a88c88197080430340a3813a14bc52088e1002a1ab4000805d07a61e1c05180cb022203b420c80d10e361c643bd82eb0292001a088c52f11c20b243cd80c9021216a46698a0481970f4c29788e10d5a13f450b8e7d1a6e059a051c09d0a5e290447080150d5a000402e87870dc6028c06580d101db042450240d19b8e2cd420c820f041a36ac4c685c905d6145480e80ef01da106c00340cb80020f4c04e852f0dc6290447080150c761ab402e8787064a032c0f2828d0caa371c1fa8a051832127c262814f1e0216ec6c68326819737844e140a38dc6027429788e1002a18ec356800100ba0f4c3c384fd142e028c05c840f09f6363400183f5064e1954139826f03ca082411189a88173195c59d84408147270c1928e67094a094204ec0011d16017200ac01503d902466c681770b12382a00ac75d0029007e29789e8802b4544000800300020f4c02e80150796056c5808b4d003e13dc8af852f0ef228fc524863f0da2363c047839310da3c9c43e85bb062606f41d285fb09dd007e00083d300ba00545a6815b160229a48af8779142a28fc52485b51b1a0c8a00ac1150eba0054197800100ba1e1c001915f003e15f4822852f22a22d3435f86d111ba032c4c5842702120ac443c84450485007e3c38001002a0d4c02e800322be1e4c19f904522a22d5c2978b4d0d7e032c4c582cf021207441218878802b0054000877b00b9) (q (ReplayFast.packedGroup 6 0x14095808100e5001614083e90c760b643c18e8f0afe010c2778387005a001200dc02b00020a043c3801b00ae14bc747405782560fa4356800305020f9c02b815b0062016c4f58a2f137a290451e857f072a07343618d9b023202b4147823f07ae191c0fb85ab0112190a02dc3e9052e016c4f4823d008613bc1838065817a00ea02dc2970062056c74782870afe0e5402d8d9b09de002444883d90dbe07341c78889137e07cc0894057800604ac1f483e7050200c43c18e8f0afe366c277805713d627c40e3866d0869015e1408e8f0f061c5c31d812b00ae26f452089d5008e019450840478afe073427785ab1f963bd456f8047040d015e74783950afe13bc6cd80431ade1e0c018863b07ce1ab414b810905620f640e3828702ee05e402d802110fe224402b80b3138621544da84450272265202bc86b052e15fc05581cd081602cc02b40ab8afe13f450b80b901561802059c6ad0dbe1adc0e6824503d607cc0dc40658716019485d800680370004015801b016e0a0200dc0b30056000414080cf15c200c474781150efe15fc00d89ef034e270451f8a491b3613bc0ad8a53072a00e414b83d9039a0e3a067c00315c23a3c3bf8073138228fc50a80cb8d8603d2059c02b00020a0405980b78efe0112059c02b00060004140878701661e0c74781150efe15fc00d88dd147e294c76584f11406164406080bf09de04e415883e1088a269a059c63b0056000c000828100e73a3c3bf857f11ba27bc0d38a3f142a3b2c278909b1b3616ac06083e107b2071c73382cf069e2e0c0ce80ab1e0500ae000828100e600ac0f6403983a60d3c118402b800200ac01c80b1870e0452015c001050201cc015851700021f4c0cc802b00020a0428e877f142900ae0008281005601ce00e87d304f219ba015c115000201cc3e9869d0baa00ac11c828100360cb40ad849909722c04018877f14a6270451f8a4905ba04cc19d80c9019e144c2a2898a80e700ac000828100e60f7408a407382b62c04018877f14a6270451f8a1514921f040998186805700040b0810d0229006e3e8854a802b0a042bf81c117160cd2005c9ed14260e542bf84ef09e216ac7e58a7517060a5456f842d016100162bf89cb139e276c1ca85ab1f9629d45c18ef5052a01ca000c00b039e006c00a8005000200ac8a280a11b0a1d740a5801f00ff14bc51789a1005228c2015c00b002a00143c3802b0eba00c44fb88ed0d5a1cc4523829702cd00ae3bd800a80371d740058015000a00043c381cf001a1ab4398877b11da27dc51d8a4706b6010c2bf80c1056213bc1a783e1064d002e3ae800b002a001400d806d0745006e005808508fa0054002801b000a00540158975163500ae0498e93111e01ea005c005002a002c036802b13ee1df44e5402b802a0014356873100021e1c01588ed1476291c1ad8003050e363c69b832680570054002800b00da1ab4398800107a600ac001877d0a5e1e1c4ea88bd00fd01b6049806d0037121400d406d87063a4c19e838504ae001c036846b0916046a03dc0ed0922122c036405d8a5e26ea005c00100160d6c2978e8a8017001435680150e6200041e98787001623b44fb8a3b148e272417d805d13c23c0403d8613064d01ee0ca83450741017617d88ed0d5a1e1c19781411c02208430981be8017001435680150e6200041e98787001603cc00183e71d161df403f89d48017000400183e7000a005400589e913d6380435687310f0e184c03d400b80020514002801500ba0f4c00183e70d5a1cc43c380b7001601fc4de407b82820c9a005c005002a024c00083d30d5a1cc40058abf05ba1b0c064807b0f361b8c06f8d15016602d4278857d0586006c7498b2080f716e42dd81df00f620d442f8153032e17ec70e84f0816f0f9c51e807f9a6e0504780832680bb00041e98003002a00143c3805d07ce1ab43988e8b0efa26c44ea800b0212273c6c289cc80bb001400a870501be3bfc68a81ff1636122c1614055867a122c24291e0808f162460b40458a5e28ca005c5b505ca1e6c73388db198a07c40a740058eba07b402e8a590efe01740008a3b0a5e291c52c89f711da005439883d301963634001800514a2196c36486cb037e05e442f800b008e26bc022899300aa272423281e50d5e10da02ac9af0a5e1cc483e82af176e084437c80550c7e327c50583f508061a842a4804b0042360422a40458a5e02fc6d482fe801723b42978d8d0cb6050c41586c90d961cc450e8be5121214c4505816d0c0e06440cb8201008e05544c986fb135e272406d804b1fba1a8418d8f690499001602e8001000627dc51d852f07a6032c6c68a4711da0054002800b0ce619d407d400b8a5e291c69b88ed050e05e44088731008e26bc29a89c90016264c0228139141600647658f251b5210ec16685ff0741002e2978197016e303c0e387ec800b0174000800313ee28ec1e980cb002a287473383f5000a195c0af8535139232d46f040058a5e291c69b8d8d11da2874143817710d6399c5f2863b0e62011c4d785351392038c06880050396002c3178ad909da102c03c807e81a3287406b88ed050e05e41f18025080213cc31783430421032e02e8001147614bc5238a5913ee23b400a873107a6032c528865b0d921e0400181410d96050c0df8179008e217c40889af01a2) (ReplayFast.packedGroup 6 0x2752027c04f001201660118114809f002c336800107321e1c7458b01009a1df41d5897b1ad61b4c1324009802a00240278b4c8013013c822804f001219b4197800d00432bec00083990f0e1de480a8434802f1dfc4e04009809e005c006800b065e0ef48af80010cda2bec3bd852f064203dc1cc87870ef2184c0848141086a280c0e581d3009600242be826505a2237c01080590a5e002c1de814102ee21d4336800108c20f1c1fa805f0796018c3cd405f8d222e9c15388b122ae06ba02cc07700f216e41994017802e0162020c93d0869005e027832f002e25dc00083990f0e01044708a4114a626a40e8848e8083013c7c18017009e411435f89a715b6262a00bc05f1f2e017c005821d077a0cbc8af80610b6a2d3400b84a71429005e00583bd043a003402f832f22be01842d480170ef60f9c3bc8799147e0104336806380020e643c38a3f013a2922020c00d043a1a4420c80870192077409388b10082018c35f8e6d130d018e4c58591020901865a683e7001a00041cc87870ef227044c5872d1ebe303c09f827104ca063a02fc04f00b3002c00683e700020e643c38d730efa27544ed897b015e19b421a8d6b04e20992027c00b009b1dec01bc03712ea013c17581890ade01340ff404f82620ab200bc0010016005c02783e722be09ac1cc806300c2016402f4063877a457c6a58c1d1cc23e0c2da8ebf01f9018600583e722be09ac030848500be16a4043850b03ba0f34093406187ce457c02f85a909220774043405f90f22d343bc8bf7147e01f44c540598b52015e285850f048e0774093404f8016005c027801500020d7401b879304820ec41da8204809b019c09b811b00f611ac2bb40378002122c242806a804f09040004017802e26344c282c512fd005e6b787ef0fd9002e3ae80170016147450e8537132614cc5058517004e097c4ba81d8804f3e3c00bc75d002e00041b88014803f00041bc8034802f005c008805702b60f2c00f87791382269c5658a48803f000400f802706ba0b2a00fc00b003e00dc026401f800208bc299801e809b14dc026401780ae056c0058017013601c428e8a130f16267202bc00b0a2e015c02c80f100b7012400a40598002002c28b8097076606ac00a800100921c642688c0b00c1015e3bd801b1f2d01260e28000806f00041ae85371ff2009e0808000802f000404b81f90765002e3ae8017004e0124000801d001600dc5594049800211b408183190a7d009e0138f8e80731dec00dc1830001005e00b815b0036009c52f8a1d148e294401c802300020074236802500560de4003403991da2724006812302662bbc19d80d918b500ae236808a804f00043bd81830595006e7c7801b169a00043f5802b0ef61df4236802713a900ae000877d0d7e0dc44ec401f83f2281200dc01700b2411400690e302b62c0435f8a49142a048c897813305ca0cea00bc001002e006c52f8a1d1f1e008c00f82ed0986082403a837b03aa39742f3401f948e007400f402386e2000200fc00111da1fac2fb878708da008c01289e1003e0d2c30686d11aee0c04015909a805307e4000401f862a08247ce83790bce05fc2a681308037005c00083710595005e00083990f0e003400b857d08da2acc133801b11da28745238ef7213603041f082b1037e218c3c183568037005c3bd846c802f003400087eb003e006c01480171392287452380392386007201cc2e111da10ac2fb8787004627841a58025013218340e886d11aee43dc180819d029a07a44098db4804b0094000402b8c5a368a00bc0290ef6005a014c0010fd6009c08a401b8036297a013d1c30001009623b80ed0a7d007e00087eb0bee1e1c00d88ed14be291c00c84ef09e6054424486d30f260c041ae801c8037002c00a401780460b2a00ac77d018d002e00087eb238500063ae8000800b16c40318602800720c406e82dc80030004140802b00060014005812b0369002e1b180a1043a070419b800b02b608cc1b1852d066a028410e804906aa00541d7802906d10056119852d066a145c1408359067200343bf83470f06025414087831b1e04cc369857f002a0cec12485ad0dde181400d86d103c220e400b401b87361cf200bc23105a2072c0a3802108ba159a00ac16b0d26345407381c2801714b419a81c1004e04e41b4844103a20b4c275862e800b000c0008017000600041aa8281038200ac1b18005066e002c3c183870129002e119857f067200346c7813306b21dfc15886d31b3613bc1a081e1004a071c42581f71e8d0016000800300560d8c1aa8005001a0e2418180e504aa17b402f8014800b00040158003000a00040018016800b0cdc14083630afe07041aa835900620a5c6b7806f1b3613bc12a8335038e001402f836908820aac1638811111900160e081c7067200e401281ed0e2e1adc12281b903ca07a4326869106d1000e01580010036000c050801f02961e8403f40038056000c00082810f0e2b84018800513d208f44f58d371b3613bc0e38064800b000400d8005001500b63bf8a3e80170a043c1838713a900160158003000a006c00082810f0e00b41f4800a805b000409580b080170a5c0188ae105b2056c747857f1ade0e540378d9b09de071c1ec8ba90efe0a1c1588327039a11141c789a50bca002a002c001003618ec01580030502))) (q (q (ReplayFast.packedGroup 6 0x1a008c015000200240088019143a007e1bb812b022900660048015003e00640168001069a007c00480150032029c016c0010fd20044095803d147629442bf81bb1eb624240ab8a0a8033007c00a800100121fa41408469010a23b451d89c9001a006452c8bc7009200dc0168a50806f03d432d907c80330a040048a3b11da021401e80cb0c45005600c8039002a0452014c0c3000100660048029002a00043f48011022a00645098049005b1c3c11340198002002400c80150052045482b868b028a16d473383f50c960dd40d84029802a18ec00887950012045401686a10052014a016c3cf000100a631d8795034a16d43bc841c802b00240628014804b01241c684d50e122eaa011c00108da05a45fe802506ca14ac0f740158ef600dc00a400780020dec18e801108da0de400384d508ea0f1200fc0590012000400f837b0a55007e01a800105821fa43a98cb9179e1ad200cc0090002005e02881ec80131d740018009002e00fc042401780060004004837108f9002600181ed00060004004808500170a041bb826880131e5400180090ef600dc1d140098022000c0e0800900160ce4014830d04aa0ecc0698f670056016a005c00304660c3419b83350c6202140028363083e25b2004c00303da005c0058008802f000c0f6801708da00ac01280a4802f000c000821b039d00463ae801f002200cc00087e9004600b40218017010a00648a2800109de15f41c68114802f007c00080110fd2008c0218047002e00b48a28e8b208a2fc458087870ef204245014047805a07b2021c04f02ad00b6011801f002e00440198043005a011c51d8a4700de282a023c011002e007c011877b005b010c000832100660b043f48037005a0bac0768a99168e0f041fd819f0152075c29580e9084a30ca011c017002200cc011804300020b0435087e919720a842b1404380021a843f48cb91d6214ac0c2818916d9008e008803300021fa40118085141600644c98c6d061602fc2be88d28047007c135801700861dec023800100460de4175850f0a16091c0d7812709162e42023c0170002015c17583730229010e00f826b002e00443bd802d05d6143c285805701de091c0ae402d80021c2c8408bcf0cc5007e008801f000206ac190854507fa176a00fc01100020c74019801f008200b2019c033000100b60168084803f0044000831d002e010c00f837b0ef611b40818491048e14541bc8023172206a40034043802e049400840418032094a01ac00105820de41bd852b000e13546194017806a0044345800105821fa400b8139083201040d887551252134c0034041830a06240434017806a000400880170452045201ac01100020c7402081fd01d600d400c8b97132501060668000806b0044345858116b200d4003877b0002068c236850c802f00043f4822c8023000c00b802d010a004400181ec805b00140f640178006000401687d5002e07b2016c003001207b2007c003001d004e5508232801f0214011847c8013000c042877b006e11f2001c75d000200241be80090502000c00287f50012000c000821b0025000e00780030059003e004800f00020a041cc863b01d60a6453485a90082457c8718e6119de03540a087f50afe29d43e380470da6235a020c00105320dfc3ea87170c6a04ec89b8006801f0024007803f86fa0002007c00f005b0024000828106ee1e0c4ed400f801e004e0048003000a0d34000400580020acc1c086928007004c2978009002600340ad8b0100060a042bf804309de1e0c016800107321e1c18384348007003400087d505020e6400b8a6906ee000c3c189d4800735bc2bf87c7052e0ac400189b700c626fa001c7c70afe07346cd8d6f02820014020803f00050106131844702660d244eb401794fe04d2009c0091d1e0a02007c00900020a0410d80eb053216a4747800b001e1a4474780170f8e29a43bf8a1521f6012c14d400f8f8e023400787c70025002e000829906fe1f5438b86350b0500263ae80091f1e002452f8a470cda002c1de88ed00020e643c38041135e079c184825a8083002452f8a47001628ec1de835b00020104026831701ee23b41cc805f00c2282c0278075143a2944031857d06f60de4003846b0bde04c2031c66d0a621b4c69b83671b3613bc55183d90b6e0e3a030c6ad11da1e1c084405f81ee23b41cc806f006215fc505804f143a06ec3698aa2809b002c0048a3b13260c2c29e8a5f009a291a020c0091f1e002452f8a470cda002c1de800d11da00041cc878700be01044d7405f80160024523805f06b601843568a5f1392003451d88ed00021e1c19081091416012c0318a1d0426294434882a702c6221400380b5033e30b46534063948e152444280b500960c8462e811c80c3002452f866d0016003451d88ed00020e643c3835b0062010c2bf80bb09de071c3c1843480070e4c001405f8016002451d89930a7a297c523800d009b23b405f807d1dbd00263ae80088083079c12d400980122d340058009009a4362004c04121be008c00440418efa0102027c06300d20de407c404180160ef4004804f0cda017c0118001062e0e643c388bd00c20c240204061917a01841b689d707ea1bb404789cd00c6442c3cd40638a9229da030c0f70a5201d44e780fd1399017e0058e8a809f0024027877d0046) (ReplayFast.packedGroup 4 0x14bc51789a1176628c2008c003001e0a0439880070f0e005c356801f0052031c0f387b1148e23b4008402980021654048401f801e0a0400a4017801e0a04004800d000e00041cc8787002e006652388ed135e29640e88781091d005e0038009001e0a0400a800300021fa43d881e7018e0d7400b81c5089610840be850b0a2a09ac085810f07820afc1fd838c802f00340038e430042092a00ace8b1475003e0018001003e3a3c00780010012003400383990f0e1dec5238a1d11da26bc0e8857f2136005c1f0832f0075003e001800f002a08742e79144802b003c747800300661dec053857f1b0a3e12007ce8f0a5e002400680030066038435680071c861cc43c38b010ef6291c0188297014500263ae800106e2045400083710002002435680150102003c39880070f0e031c00c877d148e23b451d8011935e34dc00840198a2e08741f58a7701d20c5c04f401580020dc408a8001001204ac00a8371002f1dec0834015801204ac00086ad001e29a43f48731000e1e1c03680c706121df45238a1d11da28ec4d781d101fe0f84008c1411aee0c9a007c001002e002601f800e800f1d7400380090002004400a801900520d34053402980020c7402883c90052010200cc00900220054140802300362f1a003c0090022005431b8035014e)) (q (ReplayFast.packedGroup 3 0x140e740018012001c011801d004a0002004c0070012006c08a40098ef6001c000877f14b20ddc00e40078eba0034000800b001a0704003836900120ce40008085001e014419b83a30ef6009c009400f83da00363ae800100061fa43988009001a001c007828100220054356801f002e031c0f387b1148e287447689af1aee07443c380ff07c20bf200bc00106ba024c02a838c802b003c1408009001a001c00083990f0e00640048007001e0a0400a87b103ce411400380170cea182a00bc00d000e0082008c003001e0a04004800d000e00441ad821d228a01742e7801700520a4c0f387b11aba0b6a00bc007008a) (ReplayFast.packedGroup 0 0x1780090002002c00180070056012400280828017000400480070006)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u31 := (R u95 Z1534 95)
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
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3318,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z4107,Z926,Z926⟩,Z1757,(R Z2456 u176 176)⟩,⟨⟨(R u71 Z303 71),Z3696,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1100 70),(R u6 Z1920 6),Z2675⟩,⟨⟨Z534,Z3950,Z534,Z534⟩,(R u26 Z1386 26),(R (R (R Z2194 u41 41) u59 59) u171 171),Z2829⟩,⟨⟨(R u95 (R u71 Z726 71) 95),Z4022,(R u95 (R u71 Z726 71) 95),(R u95 (R u71 Z726 71) 95)⟩,(R u95 Z1570 95),Z2332,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3380,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z972 u148 148),Z4133,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1789,Z2483⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3868,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u95 (R u71 Z1156 71) 95),(R u7 Z1971 7),Z2692⟩,⟨⟨Z579,Z3968,Z579,Z579⟩,Z1418,Z2228,Z2849⟩,⟨⟨Z772,Z4040,Z772,Z772⟩,(R (R Z1610 u31 31) u160 160),Z2371,(R u95 Z3257 95)⟩⟩,⟨⟨⟨Z141,Z3470,Z141,Z141⟩,⟨Z1002,Z4149,Z1002,Z1002⟩,Z1830,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3913,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,Z1207,Z2017,(R u54 Z2755 54)⟩,⟨⟨(R Z627 u69 69),Z3986,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u26 Z1482 26),Z2254,Z2891⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4072,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1639,Z2395,Z3278⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3602,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1051 u69 69),Z4165,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1876 u5 5),Z2652⟩,⟨⟨Z503,Z3931,Z503,Z503⟩,(R (R (R Z1347 u31 31) u59 59) u155 155),Z2060,(R u54 Z2778 54)⟩,⟨⟨(R u70 Z674 70),Z4004,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1517,(R u61 Z2279 61),Z3052⟩,⟨⟨(R Z896 u90 90),Z4089,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u42 Z1710 42),Z2421,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3323,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,Z4111,Z933,Z933⟩,Z1768,(R Z2461 u176 176)⟩,⟨⟨(R u71 Z311 71),Z3756,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1116 7),(R u54 (R u6 Z1925 6) 54),Z2679⟩,⟨⟨Z559,Z3954,Z559,Z559⟩,(R u26 Z1390 26),Z2214,Z2835⟩,⟨⟨(R u95 (R u71 Z732 71) 95),Z4026,(R u95 (R u71 Z732 71) 95),(R u95 (R u71 Z732 71) 95)⟩,(R u95 Z1575 95),(R u42 Z2340 42),(R u61 (R u54 Z3166 54) 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3386,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z976 u148 148),Z4137,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1798,Z2487⟩,⟨⟨(R u1 Z379 1),Z3898,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1178,(R u71 Z1988 71),Z2697⟩,⟨⟨(R Z601 u5 5),Z3972,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1423 u90 90),Z2232,Z2855⟩,⟨⟨Z781,Z4044,Z781,Z781⟩,(R u95 Z1614 95),Z2382,Z3266⟩⟩,⟨⟨⟨Z164,Z3491,Z164,Z164⟩,⟨Z1022,Z4153,Z1022,Z1022⟩,Z1839,Z2639⟩,⟨⟨Z474,Z3919,Z474,Z474⟩,Z1214,Z2028,(R u54 Z2759 54)⟩,⟨⟨(R u6 Z644 6),Z3990,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u26 Z1486 26),Z2258,Z2903⟩,⟨⟨(R u26 Z850 26),Z4076,(R u26 Z850 26),(R u26 Z850 26)⟩,(R u65 Z1670 65),Z2406,Z3282⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3641,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1060 6),Z1883,Z2656⟩,⟨⟨Z510,Z3935,Z510,Z510⟩,(R u95 Z1365 95),(R u42 Z2128 42),Z2809⟩,⟨⟨Z682,Z4008,Z682,Z682⟩,(R Z1529 u90 90),Z2304,(R u122 Z3092 122)⟩,⟨⟨Z900,Z4094,Z900,Z900⟩,Z1725,Z2427,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,Z4125,Z945,Z945⟩,Z1774,Z2470⟩,⟨⟨Z315,Z3817,Z315,Z315⟩,(R u71 Z1142 71),(R u70 Z1944 70),Z2683⟩,⟨⟨Z569,Z3960,Z569,Z569⟩,Z1394,(R (R Z2220 u105 105) u123 123),Z2839⟩,⟨⟨Z749,Z4030,Z749,Z749⟩,(R u95 Z1581 95),(R u42 Z2348 42),(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3424,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,Z4141,Z986,Z986⟩,Z1804,(R u122 Z2581 122)⟩,⟨⟨(R u65 Z405 65),Z3903,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1190,(R u71 Z1997 71),(R u61 Z2715 61)⟩,⟨⟨Z610,Z3976,Z610,Z610⟩,(R u61 Z1437 61),(R u42 Z2236 42),Z2859⟩,⟨⟨Z790,Z4063,Z790,Z790⟩,(R u95 Z1620 95),Z2386,Z3270⟩⟩,⟨⟨⟨Z190,Z3505,Z190,Z190⟩,⟨Z1034,Z4157,Z1034,Z1034⟩,Z1847,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z481,Z3923,Z481,Z481⟩,(R (R (R u26 (R Z1292 u25 25) 26) u58 58) u154 154),Z2042,(R u54 Z2765 54)⟩,⟨⟨(R u6 Z651 6),Z3996,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u26 Z1493 26),Z2268,(R Z2908 u118 118)⟩,⟨⟨(R u26 Z860 26),Z4081,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1693,Z2412,Z3292⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3647,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1074 6),Z1890,Z2660⟩,⟨⟨Z521,Z3940,Z521,Z521⟩,(R u26 Z1377 26),(R (R (R u42 (R Z2140 u41 41) 42) u58 58) u170 170),Z2813⟩,⟨⟨(R u7 Z695 7),Z4012,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u95 Z1561 95),(R (R Z2323 u105 105) u125 125),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z907,Z4098,Z907,Z907⟩,(R Z1744 u106 106),Z2432,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3373,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,Z4129,Z951,Z951⟩,Z1780,Z2479⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3854,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u95 (R u71 Z1150 71) 95),Z1958,Z2687⟩,⟨⟨Z575,Z3964,Z575,Z575⟩,Z1408,(R u42 Z2224 42),Z2844⟩,⟨⟨Z760,Z4035,Z760,Z760⟩,Z1587,Z2359,(R u61 Z3225 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3441,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z998,Z4145,Z998,Z998⟩,(R Z1824 u164 164),(R (R Z2590 u113 113) u118 118)⟩,⟨⟨(R u42 Z428 42),Z3909,(R u42 Z428 42),(R u42 Z428 42)⟩,Z1198,(R u71 Z2003 71),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z618,Z3980,Z618,Z618⟩,Z1462,Z2240,(R u54 Z2873 54)⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z4068,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1624,Z2390,Z3274⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3545,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1041,Z4161,Z1041,Z1041⟩,Z1851,Z2648⟩,⟨⟨Z493,Z3927,Z493,Z493⟩,Z1322,Z2049,(R u54 Z2770 54)⟩,⟨⟨(R u70 Z667 70),Z4000,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1509,(R Z2272 u106 106),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z875,Z4085,Z875,Z875⟩,(R u42 Z1701 42),Z2416,Z3296⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3668,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1089 70),(R Z1901 u69 69),Z2664⟩,⟨⟨Z528,Z3944,Z528,Z528⟩,Z1381,Z2188,Z2818⟩,⟨⟨(R u71 Z717 71),Z4017,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u95 Z1565 95),(R (R Z2327 u105 105) u125 125),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z916,Z4103,Z916,Z916⟩,Z1749,Z2437,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3319,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z928,Z4108,Z928,Z928⟩,Z1758,(R Z2458 u176 176)⟩,⟨⟨(R u71 Z308 71),Z3746,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1105 u118 118),(R u54 (R u6 Z1921 6) 54),Z2676⟩,⟨⟨(R Z550 u140 140),Z3951,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u26 Z1387 26),(R (R Z2195 u59 59) u171 171),Z2832⟩,⟨⟨(R u71 Z727 71),Z4023,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u95 Z1571 95),(R u42 Z2334 42),(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3382,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z973 u148 148),Z4134,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1794,Z2484⟩,⟨⟨Z368,Z3871,Z368,Z368⟩,Z1163,(R u7 Z1976 7),Z2693⟩,⟨⟨Z580,Z3969,Z580,Z580⟩,Z1419,Z2229,Z2850⟩,⟨⟨Z775,Z4041,Z775,Z775⟩,(R (R Z1611 u31 31) u160 160),(R Z2377 u106 106),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z161,Z3471,Z161,Z161⟩,⟨Z1003,Z4150,Z1003,Z1003⟩,Z1831,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨Z448,Z3914,Z448,Z448⟩,Z1210,Z2019,(R u54 Z2756 54)⟩,⟨⟨(R Z628 u69 69),Z3987,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1483,Z2255,Z2892⟩,⟨⟨Z845,Z4073,Z845,Z845⟩,Z1640,Z2399,Z3279⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3603,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1053 u69 69),Z4166,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1879,Z2653⟩,⟨⟨Z504,Z3932,Z504,Z504⟩,(R u95 Z1353 95),Z2061,Z2806⟩,⟨⟨(R u70 Z676 70),Z4005,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1522,(R u61 Z2284 61),(R u122 Z3089 122)⟩,⟨⟨(R Z897 u90 90),Z4090,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1716,Z2422,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,Z4112,Z937,Z937⟩,Z1769,Z2462⟩,⟨⟨(R u71 Z312 71),Z3757,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1120 7),(R u70 Z1935 70),Z2680⟩,⟨⟨Z560,Z3955,Z560,Z560⟩,(R u26 Z1391 26),(R (R Z2217 u105 105) u123 123),Z2836⟩,⟨⟨Z739,Z4027,Z739,Z739⟩,(R u95 Z1576 95),(R u42 Z2341 42),(R u61 (R u54 Z3167 54) 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3388,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z977 u148 148),Z4138,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1799,Z2541⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3900,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,Z1181,(R u71 Z1991 71),Z2699⟩,⟨⟨(R Z602 u5 5),Z3973,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1424 u90 90),Z2233,Z2856⟩,⟨⟨Z784,Z4045,Z784,Z784⟩,(R u95 Z1615 95),Z2383,Z3267⟩⟩,⟨⟨⟨Z187,Z3498,Z187,Z187⟩,⟨(R Z1027 u5 5),Z4154,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1841,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z477,Z3920,Z477,Z477⟩,(R u26 Z1283 26),Z2033,(R u54 Z2760 54)⟩,⟨⟨(R u6 Z647 6),Z3991,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u26 Z1487 26),Z2259,Z2905⟩,⟨⟨(R u26 Z854 26),Z4077,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u65 Z1673 65),Z2409,Z3283⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3642,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1063 6),Z1884,Z2657⟩,⟨⟨Z513,Z3936,Z513,Z513⟩,(R (R Z1372 u89 89) u123 123),(R u42 Z2132 42),Z2810⟩,⟨⟨Z686,Z4009,Z686,Z686⟩,(R Z1530 u90 90),Z2306,(R u122 Z3094 122)⟩,⟨⟨Z902,Z4095,Z902,Z902⟩,Z1731,Z2429,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3353,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z947,Z4126,Z947,Z947⟩,Z1775,Z2471⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3823,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u95 (R u71 Z1144 71) 95),(R u70 Z1946 70),Z2684⟩,⟨⟨Z570,Z3961,Z570,Z570⟩,Z1395,(R Z2221 u123 123),Z2840⟩,⟨⟨Z752,Z4031,Z752,Z752⟩,(R u95 Z1584 95),Z2353,(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3425,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z990,Z4142,Z990,Z990⟩,(R Z1820 u164 164),(R u122 Z2582 122)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3904,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1191,(R u71 Z1999 71),Z2742⟩,⟨⟨Z612,Z3977,Z612,Z612⟩,(R (R (R Z1449 u25 25) u31 31) u157 157),(R u42 Z2237 42),(R u54 Z2862 54)⟩,⟨⟨Z792,Z4064,Z792,Z792⟩,(R u95 Z1621 95),Z2387,Z3271⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3517,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1035,Z4158,Z1035,Z1035⟩,Z1848,(R Z2645 u123 123)⟩,⟨⟨Z484,Z3924,Z484,Z484⟩,(R (R (R u26 (R Z1293 u25 25) 26) u58 58) u154 154),Z2043,(R u54 Z2766 54)⟩,⟨⟨(R u6 Z653 6),Z3997,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u26 Z1494 26),Z2269,(R Z2909 u118 118)⟩,⟨⟨(R u26 Z863 26),Z4082,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u42 Z1695 42),Z2413,Z3293⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3651,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u54 (R u6 Z1076 6) 54),Z1892,Z2661⟩,⟨⟨Z522,Z3941,Z522,Z522⟩,(R u26 Z1378 26),(R (R (R u42 (R Z2141 u41 41) 42) u58 58) u170 170),Z2814⟩,⟨⟨(R u7 Z697 7),Z4013,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u95 Z1562 95),(R Z2324 u105 105),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z909,Z4099,Z909,Z909⟩,(R Z1745 u106 106),Z2433,Z3310⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3375,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z4130,Z952,Z952⟩,Z1783,Z2480⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3865,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1152 71),(R u7 Z1965 7),Z2689⟩,⟨⟨Z576,Z3965,Z576,Z576⟩,Z1409,(R u42 Z2225 42),Z2845⟩,⟨⟨Z761,Z4036,Z761,Z761⟩,Z1601,Z2363,(R (R (R Z3236 u31 31) u59 59) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3443,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z999,Z4146,Z999,Z999⟩,(R Z1825 u164 164),Z2594⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3910,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,Z1200,(R u71 Z2004 71),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z619,Z3981,Z619,Z619⟩,(R u95 Z1468 95),Z2241,(R u54 Z2875 54)⟩,⟨⟨(R u65 Z821 65),Z4069,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1627,Z2392,Z3275⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3546,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1043,Z4162,Z1043,Z1043⟩,Z1852,Z2649⟩,⟨⟨Z495,Z3928,Z495,Z495⟩,(R (R (R (R Z1344 u25 25) u31 31) u59 59) u155 155),Z2051,(R u54 Z2771 54)⟩,⟨⟨(R u70 Z668 70),Z4001,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1510,(R Z2273 u106 106),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z884,Z4086,Z884,Z884⟩,(R u42 Z1704 42),Z2418,Z3297⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3670,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1091 70),Z1905,Z2665⟩,⟨⟨Z529,Z3945,Z529,Z529⟩,Z1382,(R (R (R Z2191 u41 41) u59 59) u171 171),Z2819⟩,⟨⟨(R u95 (R u71 Z720 71) 95),Z4018,(R u95 (R u71 Z720 71) 95),(R u95 (R u71 Z720 71) 95)⟩,(R u95 Z1566 95),(R (R Z2328 u105 105) u125 125),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z919,Z4104,Z919,Z919⟩,Z1751,Z2439,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3320,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z929,Z4109,Z929,Z929⟩,Z1760,(R Z2459 u176 176)⟩,⟨⟨(R u71 Z309 71),Z3749,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1110,(R u6 Z1923 6),Z2677⟩,⟨⟨(R Z551 u140 140),Z3952,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u26 Z1388 26),(R (R (R Z2196 u41 41) u59 59) u171 171),Z2833⟩,⟨⟨(R u95 (R u71 Z729 71) 95),Z4024,(R u95 (R u71 Z729 71) 95),(R u95 (R u71 Z729 71) 95)⟩,(R u95 Z1572 95),(R u42 Z2335 42),(R u61 Z3129 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3384,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z974 u148 148),Z4135,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1795,Z2485⟩,⟨⟨(R u1 Z370 1),Z3896,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1172,(R u7 Z1977 7),Z2694⟩,⟨⟨Z586,Z3970,Z586,Z586⟩,Z1420,Z2230,Z2853⟩,⟨⟨Z777,Z4042,Z777,Z777⟩,(R (R Z1612 u31 31) u160 160),(R Z2380 u106 106),Z3264⟩⟩,⟨⟨⟨Z162,Z3472,Z162,Z162⟩,⟨Z1004,Z4151,Z1004,Z1004⟩,Z1833,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3915,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,Z1212,Z2022,(R u54 Z2757 54)⟩,⟨⟨Z633,Z3988,Z633,Z633⟩,Z1484,Z2256,Z2893⟩,⟨⟨(R u26 Z847 26),Z4074,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u1 Z1644 1),Z2401,Z3280⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3613,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1054 u69 69),Z4167,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1880,Z2654⟩,⟨⟨Z506,Z3933,Z506,Z506⟩,(R u95 Z1354 95),Z2062,Z2807⟩,⟨⟨(R u70 Z677 70),Z4006,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1523,(R u61 Z2286 61),(R u122 Z3090 122)⟩,⟨⟨Z898,Z4092,Z898,Z898⟩,Z1720,Z2424,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z939,Z4123,Z939,Z939⟩,Z1772,Z2467⟩,⟨⟨(R u71 Z313 71),Z3810,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1129 7),(R u70 Z1938 70),Z2681⟩,⟨⟨Z562,Z3956,Z562,Z562⟩,Z1392,(R Z2218 u105 105),Z2837⟩,⟨⟨Z745,Z4028,Z745,Z745⟩,(R u95 Z1578 95),(R u42 Z2342 42),(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3390,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z978,Z4139,Z978,Z978⟩,Z1800,(R u54 Z2560 54)⟩,⟨⟨(R u65 Z396 65),Z3901,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1184,(R u71 Z1993 71),Z2700⟩,⟨⟨(R Z604 u5 5),Z3974,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1427 u90 90),(R u42 Z2234 42),Z2857⟩,⟨⟨Z786,Z4046,Z786,Z786⟩,(R u95 Z1616 95),Z2384,Z3268⟩⟩,⟨⟨⟨Z188,Z3500,Z188,Z188⟩,⟨(R Z1028 u5 5),Z4155,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1842,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z478,Z3921,Z478,Z478⟩,(R u26 Z1286 26),Z2034,(R u54 Z2762 54)⟩,⟨⟨(R u6 Z648 6),Z3992,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u26 Z1488 26),Z2266,(R Z2906 u118 118)⟩,⟨⟨(R u26 Z856 26),Z4078,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u65 Z1679 65),Z2410,Z3284⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3644,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1069 6),Z1886,Z2658⟩,⟨⟨Z516,Z3937,Z516,Z516⟩,Z1375,(R u42 Z2135 42),Z2811⟩,⟨⟨(R u7 Z688 7),Z4010,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1532 u90 90),Z2311,Z3095⟩,⟨⟨Z903,Z4096,Z903,Z903⟩,(R Z1741 u106 106),Z2430,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3355,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z949,Z4127,Z949,Z949⟩,Z1777,Z2473⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3824,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1146 71),(R u70 Z1949 70),Z2685⟩,⟨⟨Z572,Z3962,Z572,Z572⟩,Z1406,(R (R Z2222 u105 105) u123 123),Z2841⟩,⟨⟨Z755,Z4033,Z755,Z755⟩,(R u95 Z1585 95),Z2357,Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3427,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z992,Z4143,Z992,Z992⟩,(R Z1821 u164 164),Z2583⟩,⟨⟨Z421,Z3905,Z421,Z421⟩,Z1194,(R u71 Z2000 71),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨Z613,Z3978,Z613,Z613⟩,(R u95 Z1456 95),(R u42 Z2238 42),(R u54 Z2863 54)⟩,⟨⟨(R u1 Z795 1),Z4065,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u95 Z1622 95),Z2388,Z3272⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3521,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1037,Z4159,Z1037,Z1037⟩,Z1849,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z486,Z3925,Z486,Z486⟩,(R (R (R u26 (R Z1294 u25 25) 26) u58 58) u154 154),Z2045,(R u54 Z2767 54)⟩,⟨⟨(R u70 Z661 70),Z3998,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1496,(R Z2270 u106 106),Z2910⟩,⟨⟨Z868,Z4083,Z868,Z868⟩,Z1696,Z2414,Z3294⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3661,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u54 (R u6 Z1077 6) 54),Z1895,Z2662⟩,⟨⟨Z526,Z3942,Z526,Z526⟩,(R u26 Z1379 26),(R (R (R u42 Z2143 42) u58 58) u170 170),Z2815⟩,⟨⟨(R u7 Z704 7),Z4014,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u95 Z1563 95),(R (R Z2325 u105 105) u125 125),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z911,Z4100,Z911,Z911⟩,Z1746,Z2434,Z3311⟩⟩⟩,⟨⟨⟨⟨Z35,Z3376,Z35,Z35⟩,⟨Z957,Z4131,Z957,Z957⟩,Z1784,Z2481⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3866,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u95 (R u71 Z1153 71) 95),(R u7 Z1967 7),Z2690⟩,⟨⟨Z577,Z3966,Z577,Z577⟩,Z1410,(R u42 Z2226 42),Z2846⟩,⟨⟨Z769,Z4038,Z769,Z769⟩,(R (R Z1608 u31 31) u160 160),Z2365,(R u95 Z3246 95)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3446,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1000,Z4147,Z1000,Z1000⟩,Z1826,Z2613⟩,⟨⟨(R u42 Z434 42),Z3911,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1202,Z2005,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z622,Z3982,Z622,Z622⟩,(R (R Z1479 u89 89) u125 125),Z2242,(R Z2884 u184 184)⟩,⟨⟨(R u65 Z824 65),Z4070,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1629,Z2393,Z3276⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3548,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1045,Z4163,Z1045,Z1045⟩,Z1863,Z2650⟩,⟨⟨Z496,Z3929,Z496,Z496⟩,(R (R (R (R Z1345 u25 25) u31 31) u59 59) u155 155),Z2054,(R u54 Z2776 54)⟩,⟨⟨(R u70 Z670 70),Z4002,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1511,(R Z2275 u106 106),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R Z892 u90 90),Z4087,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1705,Z2419,Z3298⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3689,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1095 70),(R u6 Z1909 6),Z2667⟩,⟨⟨Z530,Z3946,Z530,Z530⟩,Z1384,(R (R Z2192 u41 41) u171 171),Z2823⟩,⟨⟨(R u71 Z721 71),Z4019,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u95 Z1567 95),Z2329,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z921,Z4105,Z921,Z921⟩,Z1752,Z2444,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3321,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z931,Z4110,Z931,Z931⟩,Z1763,(R Z2460 u176 176)⟩,⟨⟨(R u71 Z310 71),Z3750,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1113 7),(R u54 (R u6 Z1924 6) 54),Z2678⟩,⟨⟨(R Z553 u140 140),Z3953,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u26 Z1389 26),Z2201,Z2834⟩,⟨⟨(R u71 Z730 71),Z4025,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u95 Z1573 95),(R u42 Z2336 42),Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3385,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z975 u148 148),Z4136,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1797,Z2486⟩,⟨⟨(R u1 Z373 1),Z3897,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1174,(R u7 Z1978 7),Z2695⟩,⟨⟨Z587,Z3971,Z587,Z587⟩,Z1421,Z2231,Z2854⟩,⟨⟨Z778,Z4043,Z778,Z778⟩,(R Z1613 u160 160),(R Z2381 u106 106),Z3265⟩⟩,⟨⟨⟨Z163,Z3489,Z163,Z163⟩,⟨Z1005,Z4152,Z1005,Z1005⟩,Z1837,Z2626⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3916,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,Z1213,Z2025,(R u54 Z2758 54)⟩,⟨⟨(R u6 Z638 6),Z3989,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1485,Z2257,Z2902⟩,⟨⟨Z849,Z4075,Z849,Z849⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2404,Z3281⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3632,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1057,Z1881,Z2655⟩,⟨⟨Z507,Z3934,Z507,Z507⟩,Z1356,Z2063,Z2808⟩,⟨⟨(R u70 Z679 70),Z4007,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1528 u90 90),(R (R Z2298 u41 41) u173 173),(R u122 Z3091 122)⟩,⟨⟨Z899,Z4093,Z899,Z899⟩,Z1722,Z2425,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,Z4124,Z942,Z942⟩,Z1773,Z2469⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3816,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1139 71),(R u70 Z1940 70),Z2682⟩,⟨⟨Z563,Z3959,Z563,Z563⟩,Z1393,(R (R Z2219 u105 105) u123 123),Z2838⟩,⟨⟨Z746,Z4029,Z746,Z746⟩,(R u95 Z1579 95),(R u42 Z2346 42),(R u122 Z3196 122)⟩⟩,⟨⟨⟨Z88,Z3422,Z88,Z88⟩,⟨Z983,Z4140,Z983,Z983⟩,Z1801,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨(R u65 Z399 65),Z3902,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1186,(R u71 Z1994 71),(R u61 (R u54 Z2702 54) 61)⟩,⟨⟨Z609,Z3975,Z609,Z609⟩,Z1428,(R u42 Z2235 42),Z2858⟩,⟨⟨Z789,Z4047,Z789,Z789⟩,(R u95 Z1618 95),Z2385,Z3269⟩⟩,⟨⟨⟨Z189,Z3501,Z189,Z189⟩,⟨Z1032,Z4156,Z1032,Z1032⟩,Z1846,(R Z2643 u113 113)⟩,⟨⟨Z480,Z3922,Z480,Z480⟩,(R (R (R u26 (R Z1291 u25 25) 26) u58 58) u154 154),Z2038,(R u54 Z2764 54)⟩,⟨⟨(R u6 Z650 6),Z3995,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u26 Z1492 26),Z2267,(R Z2907 u118 118)⟩,⟨⟨Z858,Z4080,Z858,Z858⟩,(R (R Z1687 u105 105) u113 113),Z2411,Z3291⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3645,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u54 (R u6 Z1073 6) 54),Z1889,Z2659⟩,⟨⟨Z519,Z3938,Z519,Z519⟩,(R u26 Z1376 26),(R (R (R u42 (R Z2138 u41 41) 42) u58 58) u170 170),Z2812⟩,⟨⟨(R u7 Z691 7),Z4011,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1533 u90 90),Z2317,(R Z3103 u123 123)⟩,⟨⟨Z905,Z4097,Z905,Z905⟩,(R Z1743 u106 106),Z2431,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3372,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z950,Z4128,Z950,Z950⟩,Z1778,Z2475⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3825,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1148 71),(R Z1952 u118 118),Z2686⟩,⟨⟨Z574,Z3963,Z574,Z574⟩,Z1407,Z2223,Z2843⟩,⟨⟨Z758,Z4034,Z758,Z758⟩,(R u95 Z1586 95),Z2358,Z3219⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3430,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z995,Z4144,Z995,Z995⟩,(R Z1823 u164 164),(R u122 Z2587 122)⟩,⟨⟨(R u26 Z424 26),Z3906,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1196,(R u71 Z2002 71),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z616,Z3979,Z616,Z616⟩,(R u95 Z1457 95),(R u42 Z2239 42),Z2869⟩,⟨⟨(R u1 Z798 1),Z4067,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u95 Z1623 95),Z2389,Z3273⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3524,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1039,Z4160,Z1039,Z1039⟩,Z1850,Z2647⟩,⟨⟨Z490,Z3926,Z490,Z490⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z2048,(R u54 Z2768 54)⟩,⟨⟨(R u70 Z664 70),Z3999,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1505,(R Z2271 u106 106),(R Z2911 u118 118)⟩,⟨⟨Z872,Z4084,Z872,Z872⟩,(R u42 Z1698 42),Z2415,Z3295⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3663,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1086 70),(R Z1900 u69 69),Z2663⟩,⟨⟨Z527,Z3943,Z527,Z527⟩,Z1380,Z2170,Z2817⟩,⟨⟨(R u71 Z714 71),Z4015,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u95 Z1564 95),(R Z2326 u125 125),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z913,Z4101,Z913,Z913⟩,Z1748,Z2435,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3378,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z958,Z4132,Z958,Z958⟩,Z1786,Z2482⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3867,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1155 71),(R u7 Z1968 7),Z2691⟩,⟨⟨Z578,Z3967,Z578,Z578⟩,Z1411,(R u42 Z2227 42),Z2847⟩,⟨⟨Z771,Z4039,Z771,Z771⟩,(R (R Z1609 u31 31) u160 160),Z2369,(R u95 Z3247 95)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3469,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1001,Z4148,Z1001,Z1001⟩,Z1828,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3912,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,Z1204,Z2011,(R u54 Z2754 54)⟩,⟨⟨Z625,Z3985,Z625,Z625⟩,Z1481,Z2243,Z2890⟩,⟨⟨(R u65 Z830 65),Z4071,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1633,Z2394,Z3277⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3550,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1048,Z4164,Z1048,Z1048⟩,(R Z1875 u5 5),Z2651⟩,⟨⟨Z501,Z3930,Z501,Z501⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),Z2059,(R u54 Z2777 54)⟩,⟨⟨(R u70 Z673 70),Z4003,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1516,Z2276,(R u122 (R (R Z2998 u90 90) u106 106) 122)⟩,⟨⟨(R Z895 u90 90),Z4088,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u42 Z1707 42),Z2420,Z3299⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3690,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1097 70),(R u6 Z1918 6),Z2674⟩,⟨⟨Z532,Z3949,Z532,Z532⟩,Z1385,(R (R (R Z2193 u41 41) u59 59) u171 171),Z2824⟩,⟨⟨(R u71 Z723 71),Z4020,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u95 Z1569 95),(R u42 Z2330 42),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z925,Z4106,Z925,Z925⟩,Z1754,Z2450,Z3317⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
