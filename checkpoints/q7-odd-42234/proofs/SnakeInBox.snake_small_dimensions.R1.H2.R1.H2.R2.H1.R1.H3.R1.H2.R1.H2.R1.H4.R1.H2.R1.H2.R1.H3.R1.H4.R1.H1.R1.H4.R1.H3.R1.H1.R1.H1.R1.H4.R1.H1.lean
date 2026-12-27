import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507192107217) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 14630920282) (lf 125906229469349) (lf 125906229469349)) (lf 3615931174303144902723) (lf 139103322218715)) (node (node (lf 270353) (lf 141304359002361) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 128655075131446) (lf 1417261) (lf 1417261)) (lf 119311039013061) (lf 141302345490649)) (node (node (lf 7896026202252887867526) (lf 3309861) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1482805) (lf 139653412798566) (lf 1482805) (lf 1482805)) (lf 62128917192781) (lf 66527500755017)) (node (node (lf 3468267126628559306774) (lf 12080685108) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 1564827) (lf 48934106505241) (lf 139104396091627))) (node (node (node (lf 172037) (lf 9445818463007429755056) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 100065759117336) (lf 96218610196643) (lf 96218610196643)) (lf 97926681079912863791333380) (lf 53332690001999)) (node (node (lf 10403094675) (lf 9482770506747171700928) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 119860189937736) (lf 1433647) (lf 1433647)) (lf 58829979639883) (lf 6778806339)) (node (node (lf 101715094446217) (lf 3178821) (lf 101715094446217) (lf 101715094446217)) (lf 279253966913945622) (lf 6107619411) (lf 132506789404873)) (node (node (lf 35736342732825) (lf 15704342533) (lf 35736342732825) (lf 35736342732825)) (lf 16980123821) (lf 136904298930391) (lf 69826572574827))) (node (node (node (lf 40134926082057) (lf 1892535) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 109962437656616) (lf 22542605918217) (lf 22542605918217)) (lf 47834057990211) (lf 123710025195727)) (node (node (lf 86321931657363) (lf 3178761) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 136353669906516) (lf 12819226795) (lf 12819226795)) (lf 7315529805) (lf 486445941139210276)) (node (node (lf 120407060603027) (lf 3244369) (lf 120407060603027) (lf 120407060603027)) (lf 35737953542185) (lf 121510599237781) (lf 9150666052579048063144)) (node (node (lf 1335331) (lf 12886007872) (lf 1335331) (lf 1335331)) (lf 12953575607) (lf 9150593986187843240088) (lf 110621361578709332567638062))) (node (node (node (lf 1417349) (lf 16980484317) (lf 1417349) (lf 1417349)) (node (lf 8560118005452542083208) (lf 119858847760436) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8486466154191170060422) (lf 9371954918371161129118)) (node (node (lf 47830836387863) (lf 3178773) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751783081) (lf 126458870415456) (lf 106114751783081) (lf 106114751783081)) (lf 14027448523) (lf 4058752127208773959718)) (node (node (lf 14832345243) (lf 3309935) (lf 14832345243) (lf 14832345243)) (lf 136901614297257) (lf 423386749323493398) (lf 130857723322570)) (node (node (lf 29140078338083) (lf 2064519) (lf 29140078338083) (lf 29140078338083)) (lf 35738289111088) (lf 122060556427418) (lf 8855513644349823500462)))) (node (node (node (node (lf 1204357) (lf 141303419347177) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855876) (lf 15302008932) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 111063963566275) (lf 139103053766813)) (node (node (lf 1319057) (lf 141304358904033) (lf 1319057) (lf 1319057)) (node (lf 7315267629) (lf 139650191573046) (lf 7315267629) (lf 7315267629)) (lf 128106595131529) (lf 141302345474265)) (node (node (lf 13745439023113) (lf 3309863) (lf 13745439023113) (lf 13745439023113)) (node (lf 30789882757140) (lf 139653681234026) (lf 30789882757140) (lf 30789882757140)) (lf 101553901350691461298487312) (lf 62129454227529)) (node (node (lf 14966595743) (lf 12885991488) (lf 14966595743) (lf 14966595743)) (lf 1581237) (lf 53332287332377) (lf 139104127639725))) (node (node (node (lf 1220741) (lf 811091) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 117657945423896) (lf 127005338443943) (lf 127005338443943)) (lf 125908377182403) (lf 69825498701855)) (node (node (lf 29138736029715) (lf 9482761497348356702400) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 128656283091016) (lf 7449485359) (lf 7449485359)) (lf 12175328519692063694914) (lf 6913024035)) (node (node (lf 6789122479188201341064) (lf 3342661) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12282290327) (lf 6107586579) (lf 128108608430249)) (node (node (lf 87046200935750735069642768) (lf 16644087928) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1135012671294636188) (lf 136903762043033) (lf 62129856897103))) (node (node (node (lf 110512261243017) (lf 17249018089) (lf 110512261243017) (lf 110512261243017)) (node (lf 3837174995301750325284) (lf 125355600674856) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 98530627489893313900199942) (lf 140202833862871)) (node (node (lf 117110136283283) (lf 3178765) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 123159664394326) (lf 16040583343) (lf 16040583343)) (lf 3984911095072614334532) (lf 130307497435301)) (node (node (lf 14698111123) (lf 3277149) (lf 14698111123) (lf 14698111123)) (lf 66524279119897) (lf 120960776315028) (lf 67627415085163)) (node (node (lf 6644080675) (lf 14362001415) (lf 6644080675) (lf 6644080675)) (lf 140200686117047) (lf 67626341212251) (lf 132507192090831))) (node (node (node (lf 1302673) (lf 69826438225983) (lf 1302673) (lf 1302673)) (node (lf 25841543503907) (lf 128654940913716) (lf 25841543503907) (lf 25841543503907)) (lf 44535120453701) (lf 53332690051153)) (node (node (lf 47832447049751) (lf 3227927) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030833321) (lf 16913268832) (lf 132503030833321) (lf 132503030833321)) (lf 13893198023) (lf 16040927463)) (node (node (lf 1286293) (lf 3187075) (lf 1286293) (lf 1286293)) (lf 136902151184565) (lf 14967038103) (lf 130857655943338)) (node (node (lf 55528357437477) (lf 11275477032) (lf 55528357437477) (lf 55528357437477)) (lf 35737886392352) (lf 1810525) (lf 1974385)))) (node (node (node (node (lf 1335431) (lf 141303419314353) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 15704662122) (lf 30239724216359) (lf 30239724216359)) (lf 46734412128323) (lf 1008927827197329564)) (node (node (lf 1543675923) (lf 141304224751841) (lf 1543675923) (lf 1543675923)) (node (lf 1417387) (lf 125357211287616) (lf 1417387) (lf 1417387)) (lf 8560262142083443769540) (lf 9445746397716005191888)) (node (node (lf 3246879176145877778452) (lf 3326251) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 101167217803412) (lf 16913465464) (lf 101167217803412) (lf 101167217803412)) (lf 132506252353737) (lf 57731139051561)) (node (node (lf 12819095703) (lf 14362001413) (lf 12819095703) (lf 12819095703)) (lf 1482925) (lf 66526963769417) (lf 139104127590573))) (node (node (node (lf 188423) (lf 2089209) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 126454038577176) (lf 127005875298467) (lf 127005875298467)) (lf 1026937276495052932) (lf 69825364451407)) (node (node (lf 46732801122323) (lf 3219847) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 139651399532616) (lf 4228243495) (lf 4228243495)) (lf 129207314768067) (lf 59930162520101)) (node (node (lf 7969822190145161576584) (lf 3342663) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772813353) (lf 51133264076821) (lf 136904835899593)) (node (node (lf 123705863954585) (lf 1187847) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956087) (lf 136903762026697) (lf 69826438324327))) (node (node (node (lf 630789) (lf 1153058409375531192) (lf 630789) (lf 630789)) (node (lf 101716705222821) (lf 136350717116456) (lf 101716705222821) (lf 101716705222821)) (lf 118210990497987) (lf 122610245099727)) (node (node (lf 6641530511650192507012) (lf 3293453) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695688745) (lf 131955757547606) (lf 62125695688745) (lf 62125695688745)) (lf 6376005711) (lf 127558718357668)) (node (node (lf 1946378261) (lf 3342687) (lf 1946378261) (lf 1946378261)) (lf 66524279021593) (lf 1761367) (lf 4501501009324950700074)) (node (node (lf 3615787041520735256611) (lf 15301927012) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12819292319) (lf 4501419935184131276826) (lf 132507192058031))) (node (node (node (lf 1433735) (lf 69826371108926) (lf 1433735) (lf 1433735)) (node (lf 11611234467) (lf 139650057355316) (lf 11611234467) (lf 11611234467)) (lf 3246987285079943315464) (lf 436900847076180048)) (node (node (lf 100615582834835) (lf 3178785) (lf 100615582834835) (lf 100615582834835)) (node (lf 8855234388183685070992) (lf 131956697071716) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 16040714439) (lf 1908841)) (node (node (lf 2214846487) (lf 1089543) (lf 2214846487) (lf 2214846487)) (lf 106115288604825) (lf 53332287348821) (lf 62129722712109)) (node (node (lf 88255274378863047984037892) (lf 12885426193) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9445602264933327044768) (lf 51133398294605) (lf 62129722499121)))) (node (node (node (node (lf 1597603) (lf 9445818464107210014896) (lf 1597603) (lf 1597603)) (node (lf 56628540137507) (lf 2064529) (lf 56628540137507) (lf 56628540137507)) (lf 55530505183301) (lf 1826911)) (node (node (lf 3422740499) (lf 141303956250849) (lf 3422740499) (lf 3422740499)) (node (lf 15906250925) (lf 136352327729216) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443769480) (lf 9445746397715736690848)) (node (node (lf 88520954929301) (lf 3195187) (lf 88520954929301) (lf 88520954929301)) (lf 34638307680279) (lf 5839167571) (lf 136904835916005)) (node (node (lf 1318945) (lf 15301640197) (lf 1318945) (lf 1318945)) (lf 2072733) (lf 119311441764553) (lf 1135037413930598572))) (node (node (node (lf 1237127) (lf 2089191) (lf 1237127) (lf 1237127)) (node (lf 8486322024707362447494) (lf 139648178307096) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 56629748359235) (lf 105784551419033653416149022)) (node (node (lf 46732801187861) (lf 3293443) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 125358553464916) (lf 11879702695) (lf 11879702695)) (lf 5167996997) (lf 486445941139456068)) (node (node (lf 1270064574955225115) (lf 3260747) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 35737953558553) (lf 396363501956268052) (lf 136905372803241)) (node (node (lf 123708011454617) (lf 11275395112) (lf 123708011454617) (lf 123708011454617)) (lf 69823216672799) (lf 123709622395033) (lf 69826438324271))) (node (node (node (lf 9887797121271134814212) (lf 1702429936633856090) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521225897) (lf 105565196386356) (lf 128105521225897) (lf 128105521225897)) (lf 127008023060679) (lf 140202699612319)) (node (node (lf 1237015) (lf 3244303) (lf 1237015) (lf 1237015)) (node (lf 62126769446953) (lf 125358956118106) (lf 62126769446953) (lf 62126769446953)) (lf 7449731147) (lf 61029808365639)) (node (node (lf 6241361941) (lf 3309933) (lf 6241361941) (lf 6241361941)) (lf 136901614297269) (lf 52232641372183) (lf 4501501008774590709802)) (node (node (lf 93469629776035) (lf 15704580202) (lf 93469629776035) (lf 93469629776035)) (lf 9371810785588483047582) (lf 121510733373595) (lf 131407411994831))) (node (node (node (lf 1695919) (lf 17114718431) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 117659958689846) (lf 129204361715875) (lf 129204361715875)) (lf 114912455614661) (lf 123710025212121)) (node (node (lf 100615985488019) (lf 3293473) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557187603) (lf 128658296356966) (lf 3557187603) (lf 3557187603)) (lf 53331750412361) (lf 57731273498665)) (node (node (lf 4228112411) (lf 1187973) (lf 4228112411) (lf 4228112411)) (lf 7084382990303170461848) (lf 53332287348809) (lf 62129722662957)) (node (node (lf 125905692565667) (lf 14227767313) (lf 125905692565667) (lf 125905692565667)) (lf 6644342851) (lf 12839366271999406669852) (lf 508967238012370992))))) (node (node (node (node (node (lf 548883) (lf 132507192107185) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 15033171985) (lf 125906229502117) (lf 125906229502117)) (lf 13356277955) (lf 123709890977949)) (node (node (lf 401425) (lf 141304359002353) (lf 401425) (lf 401425)) (node (lf 3288703019) (lf 131953610063926) (lf 3288703019) (lf 3288703019)) (lf 128107132035269) (lf 141302345490641)) (node (node (lf 7896026205551489900678) (lf 3162407) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339638579237) (lf 131957099724906) (lf 31339638579237) (lf 31339638579237)) (lf 62128917192777) (lf 66527500754985)) (node (node (lf 10805829787) (lf 12214255621) (lf 10805829787) (lf 10805829787)) (lf 1400987) (lf 66526426882073) (lf 132507057873069))) (node (node (node (lf 303109) (lf 1007715) (lf 303109) (lf 303109)) (node (lf 100616656707747) (lf 105563317338136) (lf 100616656707747) (lf 100616656707747)) (lf 97926681115943859833552900) (lf 69825498701911)) (node (node (lf 10403111059) (lf 9482770506747171569856) (lf 10403111059) (lf 10403111059)) (node (lf 3288719403) (lf 123158724870216) (lf 3288719403) (lf 3288719403)) (lf 12175256455500821782594) (lf 6778806307)) (node (node (lf 119307280490633) (lf 3195205) (lf 119307280490633) (lf 119307280490633)) (lf 252231819058266134) (lf 5839151171) (lf 132506789404841)) (node (node (lf 53330676293661) (lf 15704563818) (lf 53330676293661) (lf 53330676293661)) (lf 16980123805) (lf 123709622509721) (lf 62129856929871))) (node (node (node (lf 79790579942186610048679940) (lf 1761463) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 116559507521576) (lf 26940786663433) (lf 26940786663433)) (lf 56630151012419) (lf 140202833862875)) (node (node (lf 99516071190675) (lf 3211529) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 16913170516) (lf 16040452267) (lf 16040452267)) (lf 6241755205) (lf 130307766132933)) (node (node (lf 14698127515) (lf 3342673) (lf 14698127515) (lf 14698127515)) (lf 35737953542169) (lf 121510330671253) (lf 9150634525732254580904)) (node (node (lf 2617548835) (lf 13422878792) (lf 2617548835) (lf 2617548835)) (lf 12953575599) (lf 9150562459341049888920) (lf 110621361574202983892762670))) (node (node (node (lf 1417373) (lf 140754468831452) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123400) (lf 123157382692916) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8486466157489772093574) (lf 9371954918370892693662)) (node (node (lf 47832447000599) (lf 3195157) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849705) (lf 128657893703776) (lf 132503030849705) (lf 132503030849705)) (lf 14027448519) (lf 468430992672604198)) (node (node (lf 10805813397) (lf 3342703) (lf 10805813397) (lf 10805813397)) (lf 136901614297241) (lf 423386199232135190) (lf 130857723322538)) (node (node (lf 55528357404707) (lf 17046757502) (lf 55528357404707) (lf 55528357404707)) (lf 35738289111072) (lf 999920078253801626) (lf 9372026984762365821102)))) (node (node (node (node (lf 1335429) (lf 132507057856721) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 15435874321) (lf 1368103) (lf 1368103)) (lf 1613893) (lf 139103322218709)) (node (node (lf 1450129) (lf 141304358904001) (lf 1450129) (lf 1450129)) (node (lf 7315234853) (lf 109964048269376) (lf 7315234853) (lf 7315234853)) (lf 128107668971721) (lf 141302345474257)) (node (node (lf 48930482233367) (lf 3162411) (lf 48930482233367) (lf 48930482233367)) (node (lf 252230719546621972) (lf 136355548954736) (lf 252230719546621972) (lf 252230719546621972)) (lf 123709085573321) (lf 62129454227497)) (node (node (lf 10671579287) (lf 13422862408) (lf 10671579287) (lf 10671579287)) (lf 1581229) (lf 66526426865737) (lf 139104396091621))) (node (node (node (lf 1351813) (lf 811059) (lf 1351813) (lf 1351813)) (node (lf 127005875314855) (lf 119856968712216) (lf 127005875314855) (lf 127005875314855)) (lf 125908377215173) (lf 52232909938767)) (node (node (lf 46730922074131) (lf 3162371) (lf 46730922074131) (lf 46730922074131)) (node (lf 3154468903) (lf 131954818023496) (lf 3154468903) (lf 3154468903)) (lf 120410416439491) (lf 7181459523)) (node (node (lf 7969714099905612644488) (lf 3162439) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096552431766) (lf 1744981) (lf 136905372803301)) (node (node (lf 87046201075363972919820304) (lf 2064389) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1564735) (lf 123709622493385) (lf 62129856897071))) (node (node (node (lf 6198790635083801870468) (lf 16712016089) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3837174991453258285064) (lf 126455112319016) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 98531217785703672605851654) (lf 123710025162911)) (node (node (lf 117108525703317) (lf 3195149) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 125358687682646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1695823) (lf 129757943210180)) (node (node (lf 981871590655615122) (lf 3342685) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953443865) (lf 118761551593620) (lf 61030211084363)) (node (node (lf 2886000675) (lf 14362402902) (lf 2886000675) (lf 2886000675)) (lf 140200686117039) (lf 4501428942933745877066) (lf 132507192090799))) (node (node (node (lf 1433745) (lf 69827176546398) (lf 1433745) (lf 1433745)) (node (lf 58826892337187) (lf 131953475846196) (lf 58826892337187) (lf 58826892337187)) (lf 40136939708425) (lf 53332690051105)) (node (node (lf 84022336846697872777953286) (lf 3277079) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607917) (lf 139653010145376) (lf 132504104607917) (lf 132504104607917)) (lf 14966972619) (lf 15638257863)) (node (node (lf 14832345237) (lf 3195259) (lf 14832345237) (lf 14832345237)) (lf 101716973658265) (lf 14430036119) (lf 1941613)) (node (node (lf 55528894308389) (lf 12080021521) (lf 55528894308389) (lf 55528894308389)) (lf 17248559295) (lf 53332555817045) (lf 62129856946257)))) (node (node (node (node (lf 1597575) (lf 132506789224625) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 16107315312) (lf 56628003282983) (lf 56628003282983)) (lf 55530505150531) (lf 1135030266232520860)) (node (node (lf 1812111379) (lf 141304224686305) (lf 1812111379) (lf 1812111379)) (node (lf 15906218155) (lf 126456722931776) (lf 15906218155) (lf 15906218155)) (lf 7969930299079227113608) (lf 8302034753247350751392)) (node (node (lf 3246879172297385738248) (lf 3178801) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 1499191) (lf 139654620758136) (lf 1499191) (lf 1499191)) (lf 1008921229322158224) (lf 66528037642313)) (node (node (lf 14966579351) (lf 14362386518) (lf 14966579351) (lf 14966579351)) (lf 1482909) (lf 53332287234073) (lf 1135039063399416036))) (node (node (node (lf 319495) (lf 2040039) (lf 319495) (lf 319495)) (node (lf 6715398561535624495238) (lf 128653061865496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1026937276696404100) (lf 69825364451359)) (node (node (lf 29139004497941) (lf 3227907) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 117661971955796) (lf 7449468967) (lf 7449468967)) (lf 119860593516738) (lf 55531981545509)) (node (node (lf 7969822190145161560200) (lf 3162443) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772813337) (lf 51132995510293) (lf 136904835899561)) (node (node (lf 106113677893785) (lf 1187975) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956079) (lf 119311307448473) (lf 61030076833871))) (node (node (node (lf 368669) (lf 8523833451) (lf 368669) (lf 368669)) (node (lf 97318121808009) (lf 16912810024) (lf 97318121808009) (lf 97318121808009)) (lf 127007083520195) (lf 140202699612375)) (node (node (lf 7822122132367603810436) (lf 3326221) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446959) (lf 136353804124246) (lf 62126769446959) (lf 62126769446959)) (lf 7449747535) (lf 129757741613220)) (node (node (lf 6241361947) (lf 3178861) (lf 6241361947) (lf 6241361947)) (lf 106115288719541) (lf 52232641470535) (lf 4058770143806306730026)) (node (node (lf 11208532131) (lf 15435874311) (lf 11208532131) (lf 11208532131)) (lf 17114325175) (lf 4501428942383386017818) (lf 140203907735759))) (node (node (node (lf 1695879) (lf 17249067247) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 105565330604086) (lf 129204227498147) (lf 129204227498147)) (lf 3837319124235667931144) (lf 436900847076180000)) (node (node (lf 100615985504407) (lf 3211553) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855301943827497320592) (lf 136354743648356) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 16040845519) (lf 62129454243941)) (node (node (lf 4228128799) (lf 1106053) (lf 4228128799) (lf 4228128799)) (lf 136902151184553) (lf 48934106603593) (lf 59930565189709)) (node (node (lf 95119098552483) (lf 12886089792) (lf 95119098552483) (lf 95119098552483)) (lf 1597507) (lf 51133398294557) (lf 508967238281003088)))) (node (node (node (node (lf 873787397950718084) (lf 8892402629997261095088) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540203047) (lf 17046839422) (lf 56628540203047) (lf 56628540203047)) (lf 55531042054213) (lf 53332690034775)) (node (node (lf 5570224147) (lf 141303956250817) (lf 5570224147) (lf 5570224147)) (node (lf 1417381) (lf 16913006656) (lf 1417381) (lf 1417381)) (lf 8560262142083443753096) (lf 9445746396616225063072)) (node (node (lf 119307817394327) (lf 3162431) (lf 119307817394327) (lf 119307817394327)) (lf 30239992635415) (lf 6107603027) (lf 128108608659657)) (node (node (lf 35736342749209) (lf 15301910628) (lf 35736342749209) (lf 35736342749209)) (lf 12953493677) (lf 136903762043093) (lf 1135039063399366828))) (node (node (node (lf 1368199) (lf 2089175) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 98967321215016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 47834058006599) (lf 105785658228184424664121374)) (node (node (lf 83417800140907063963435012) (lf 3318163) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819243183) (lf 126458065109076) (lf 12819243183) (lf 12819243183)) (lf 7315497035) (lf 486445941139456036)) (node (node (lf 10671595675) (lf 3342667) (lf 10671595675) (lf 10671595675)) (lf 66524816023607) (lf 414377900465750036) (lf 132506789159081)) (node (node (lf 7084274890716363292816) (lf 12080021511) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11732417495893667069982) (lf 136904298930329) (lf 69826438291535))) (node (node (node (lf 1286289) (lf 141304224653533) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 109963242962996) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127008023044291) (lf 140202699579599)) (node (node (lf 30238247673875) (lf 3260687) (lf 30238247673875) (lf 30238247673875)) (node (lf 91880723694654925561987088) (lf 126458467762266) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 6375989319) (lf 61029808136231)) (node (node (lf 10805813403) (lf 3342701) (lf 10805813403) (lf 10805813403)) (lf 106115288719529) (lf 423386749323591750) (lf 131407546245323)) (node (node (lf 1351717) (lf 16107233392) (lf 1351717) (lf 1351717)) (lf 1581121) (lf 122610245001371) (lf 131407411994799))) (node (node (node (lf 927837191354318982) (lf 17114718399) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15772016811) (lf 119858981978166) (lf 15772016811) (lf 15772016811)) (lf 128106595147973) (lf 123710025212113)) (node (node (lf 118209782145171) (lf 3178789) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691405347) (lf 131956831289446) (lf 3691405347) (lf 3691405347)) (lf 62128917192783) (lf 66528037642343)) (node (node (lf 4228112407) (lf 10201636888) (lf 4228112407) (lf 4228112407)) (lf 9150449853405433594024) (lf 66526963769431) (lf 13429734148749316948012)) (node (node (lf 125906229436579) (lf 14228267092) (lf 125906229436579) (lf 125906229436579)) (lf 5033746499) (lf 12839366271999406604316) (lf 508966138500743216))))) (node (node (node (node (node (lf 548899) (lf 141303419363561) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 15033573472) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13624713411) (lf 139103053766869)) (node (node (lf 663569) (lf 141304359002337) (lf 663569) (lf 663569)) (node (lf 3020251173) (lf 136351656640566) (lf 3020251173) (lf 3020251173)) (lf 114912455598217) (lf 123710025113761)) (node (node (lf 7896026205551422750854) (lf 3211559) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 29140480991253) (lf 136355146301546) (lf 29140480991253) (lf 29140480991253)) (lf 101553310987325458780586000) (lf 57731273269289)) (node (node (lf 10805829783) (lf 12214902838) (lf 10805829783) (lf 10805829783)) (lf 12819194011) (lf 53332287332425) (lf 139104127639781))) (node (node (node (lf 565253) (lf 1007699) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 109961363914776) (lf 127004935774371) (lf 127004935774371)) (lf 117111478853827) (lf 53332690001951)) (node (node (lf 84672462880915) (lf 9482770506746634698944) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288719399) (lf 125357748158536) (lf 3288719399) (lf 3288719399)) (lf 12175328513094859710530) (lf 7181492323)) (node (node (lf 119309428007061) (lf 3260741) (lf 119309428007061) (lf 119309428007061)) (lf 279253966913847318) (lf 5839151123) (lf 136904835915977)) (node (node (lf 53330676293657) (lf 16107217008) (lf 53330676293657) (lf 53330676293657)) (lf 16980025517) (lf 136903762043081) (lf 62129856929839))) (node (node (node (lf 79791760533807327459983364) (lf 1144050660230742198) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128487) (lf 117659019165736) (lf 57727649128487) (lf 57727649128487)) (lf 56630687883331) (lf 123710025195679)) (node (node (lf 117108257235091) (lf 3227913) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 139652204838996) (lf 12819226791) (lf 12819226791)) (lf 7315497029) (lf 130307766132901)) (node (node (lf 120407194820755) (lf 3195229) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023605) (lf 120960776315076) (lf 9150666052579047833768)) (node (node (lf 2885984291) (lf 14227767303) (lf 2885984291) (lf 2885984291)) (lf 12953575583) (lf 9150593986187843141784) (lf 132507192090855))) (node (node (node (lf 94568470151300) (lf 2089087) (lf 94568470151300) (lf 94568470151300)) (node (lf 8560118009301034107016) (lf 125356405981236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8486466157489704943750) (lf 9371950412022486253726)) (node (node (lf 30238650327059) (lf 3277077) (lf 30238650327059) (lf 30238650327059)) (node (lf 132504104607919) (lf 131956428636256) (lf 132504104607919) (lf 132504104607919)) (lf 14966989007) (lf 495453140528185382)) (node (node (lf 1319069) (lf 3252619) (lf 1319069) (lf 1319069)) (lf 106115288703145) (lf 14967054551) (lf 1071986469458493610)) (node (node (lf 55528894275619) (lf 10201735192) (lf 55528894275619) (lf 55528894275619)) (lf 35738289045536) (lf 120960977551514) (lf 9372026984762097385646)))) (node (node (node (node (lf 1597573) (lf 141303419347153) (lf 1597573) (lf 1597573)) (node (lf 30239321546787) (lf 15436226662) (lf 30239321546787) (lf 30239321546787)) (lf 46734143692867) (lf 123709890928797)) (node (node (lf 1712273) (lf 141304358772929) (lf 1712273) (lf 1712273)) (node (lf 11879686315) (lf 116561118134336) (lf 11879686315) (lf 11879686315)) (lf 119311039013001) (lf 123709890896033)) (node (node (lf 18143619751945) (lf 3195179) (lf 18143619751945) (lf 18143619751945)) (node (lf 30789882642452) (lf 16913399920) (lf 30789882642452) (lf 30789882642452)) (lf 132505178595529) (lf 66527500738633)) (node (node (lf 12819095707) (lf 14227767301) (lf 12819095707) (lf 12819095707)) (lf 1581213) (lf 48933972287513) (lf 132507057823917))) (node (node (node (lf 1613957) (lf 679987) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 123155503644696) (lf 100617059360931) (lf 100617059360931)) (lf 954873085387358340) (lf 69825364451415)) (node (node (lf 29139004465171) (lf 3187075) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228243499) (lf 136352864600136) (lf 4228243499) (lf 4228243499)) (lf 129206509461699) (lf 7181459491)) (node (node (lf 7969822190145161576596) (lf 3211591) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515577) (lf 51132995624981) (lf 132506789388489)) (node (node (lf 123705863954589) (lf 2064517) (lf 123705863954589) (lf 123705863954589)) (lf 35738356211759) (lf 136904298930389) (lf 69826572574799))) (node (node (node (lf 7379382255801213173892) (lf 16712016057) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3837174995301750325256) (lf 128654135607336) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 98531217821735768159698950) (lf 140202833862863)) (node (node (lf 117110136316053) (lf 3244301) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 126458199326806) (lf 1450033) (lf 1450033)) (lf 5436465227) (lf 129757943210148)) (node (node (lf 1286173) (lf 3277151) (lf 1286173) (lf 1286173)) (lf 66524816023593) (lf 120960574849172) (lf 67627415068715)) (node (node (lf 3422871587) (lf 14630838362) (lf 3422871587) (lf 3422871587)) (lf 140200686117023) (lf 3468402267056396386330) (lf 140203907735783))) (node (node (node (lf 1695889) (lf 69827176546366) (lf 1695889) (lf 1695889)) (node (lf 1342097980676988962) (lf 136351522422836) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 44535120437257) (lf 53332689952801)) (node (node (lf 84023517438318590189256710) (lf 3195163) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607913) (lf 126459138850916) (lf 132504104607913) (lf 132504104607913)) (lf 16040714443) (lf 15638257831)) (node (node (lf 1810589) (lf 3219847) (lf 1810589) (lf 1810589)) (lf 136901614280873) (lf 999917878962077846) (lf 62129722712165)) (node (node (lf 55528894341157) (lf 12080783412) (lf 55528894341157) (lf 55528894341157)) (lf 17248559289) (lf 53332555817037) (lf 62129856946225)))) (node (node (node (node (lf 1335443) (lf 141303419117745) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 16644186232) (lf 56628540153895) (lf 56628540153895)) (lf 55531042021443) (lf 1135028616763703452)) (node (node (lf 3422724115) (lf 141304224686273) (lf 3422724115) (lf 3422724115)) (node (lf 11879686309) (lf 128655746220096) (lf 11879686309) (lf 11879686309)) (lf 8560226109437932765320) (lf 9445746397716005191840)) (node (node (lf 3246879176145877778440) (lf 3211569) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 34638441930775) (lf 17047715966) (lf 34638441930775) (lf 34638441930775)) (lf 1080978823360086160) (lf 66528037642281)) (node (node (lf 14966841503) (lf 14630821978) (lf 14966841503) (lf 14966841503)) (lf 2072757) (lf 66526963769369) (lf 1080994218402152620))) (node (node (node (lf 581639) (lf 2040023) (lf 581639) (lf 581639)) (node (lf 8486285992611741450374) (lf 136349643374616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1630279) (lf 69825364418639)) (node (node (lf 46731190542357) (lf 3252619) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 119860995244116) (lf 7449600047) (lf 7449600047)) (lf 128656686538946) (lf 57731139018789)) (node (node (lf 17044376608787) (lf 3195211) (lf 17044376608787) (lf 17044376608787)) (lf 66524279136309) (lf 414379549934633028) (lf 128108474212521)) (node (node (lf 123705863938201) (lf 10201653272) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956063) (lf 136903762026649) (lf 61030076833839))) (node (node (node (lf 630813) (lf 8523833435) (lf 630813) (lf 630813)) (node (lf 128105521160357) (lf 139649252048936) (lf 128105521160357) (lf 128105521160357)) (lf 118211393167559) (lf 122610245099679)) (node (node (lf 7822230220957683957892) (lf 3162383) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416605737) (lf 16913186902) (lf 35737416605737) (lf 35737416605737)) (lf 5302214727) (lf 1892455)) (node (node (lf 2214830101) (lf 3195245) (lf 2214830101) (lf 2214830101)) (lf 101717107974313) (lf 52232641470487) (lf 4501501009324950503466)) (node (node (lf 11476967587) (lf 15436144742) (lf 11476967587) (lf 11476967587)) (lf 17114325167) (lf 122610379350219) (lf 140203907735727))) (node (node (node (lf 1433759) (lf 17249067231) (lf 1433759) (lf 1433759)) (node (lf 15772000427) (lf 109963377180726) (lf 15772000427) (lf 15772000427)) (lf 3837319128084159971336) (lf 436900846807679008)) (node (node (lf 118208171548823) (lf 3244321) (lf 118208171548823) (lf 118208171548823)) (node (lf 3691421747) (lf 16913301604) (lf 3691421747) (lf 3691421747)) (lf 8781650092566125297862) (lf 66527500755045)) (node (node (lf 6375612447) (lf 1187845) (lf 6375612447) (lf 6375612447)) (lf 136902151184537) (lf 66526426882133) (lf 59930565189677)) (node (node (lf 125905424130211) (lf 13422362641) (lf 125905424130211) (lf 125905424130211)) (lf 4765294659) (lf 53332555767885) (lf 508967238281003056)))) (node (node (node (node (lf 1089541) (lf 9445818464107209818288) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 92369177608216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 55531042086981) (lf 69825498701915)) (node (node (lf 3025491222364862709779) (lf 141303956119745) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 15906218149) (lf 116561655005256) (lf 15906218149) (lf 15906218149)) (lf 1663051) (lf 6913040483)) (node (node (lf 88520954912905) (lf 3277119) (lf 88520954912905) (lf 88520954912905)) (lf 34638307581975) (lf 5704933443) (lf 128108608659625)) (node (node (lf 53328528793625) (lf 15435874309) (lf 53328528793625) (lf 53328528793625)) (lf 12953493661) (lf 119311441764505) (lf 1957999))) (node (node (node (lf 1630343) (lf 2089143) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 100066832859176) (lf 1384489) (lf 1384489)) (lf 56630151028807) (lf 105785658223678075989245982)) (node (node (lf 83418980732527781374738436) (lf 3326211) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 128657088397396) (lf 16040468655) (lf 16040468655)) (lf 5436448837) (lf 468429893160960036)) (node (node (lf 120407194837147) (lf 3178833) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136297) (lf 414379549934518292) (lf 136904835670185)) (node (node (lf 8265006124671624773776) (lf 12080701492) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 11732696719620923834398) (lf 136903761928345) (lf 69826438291503))) (node (node (node (lf 1417361) (lf 17249050861) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123428) (lf 116560312827956) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7896134315035445444742) (lf 140202699579551)) (node (node (lf 47830433718291) (lf 3293455) (lf 47830433718291) (lf 47830433718291)) (node (lf 91882494582086001678942224) (lf 16913219674) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7449731143) (lf 495453140528414790)) (node (node (lf 10537361557) (lf 3244399) (lf 10537361557) (lf 10537361557)) (lf 106115288719513) (lf 423386749323591702) (lf 130307900137643)) (node (node (lf 29139809902627) (lf 16644104312) (lf 29139809902627) (lf 29139809902627)) (lf 35738356162593) (lf 122060556427466) (lf 140203773485263))) (node (node (node (lf 1187857) (lf 140203773386943) (lf 1187857) (lf 1187857)) (node (lf 15771984035) (lf 125356540198966) (lf 15771984035) (lf 15771984035)) (lf 110514274869385) (lf 141302345490653)) (node (node (lf 6715326495144419672198) (lf 3195173) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691405331) (lf 136354877866086) (lf 3691405331) (lf 3691405331)) (lf 53331750395977) (lf 62129454243913)) (node (node (lf 6375596055) (lf 11275378728) (lf 6375596055) (lf 6375596055)) (lf 9150449853405433594008) (lf 53332287348761) (lf 13429720636300764741676)) (node (node (lf 99517413531813) (lf 14362001425) (lf 99517413531813) (lf 99517413531813)) (lf 5570617411) (lf 12839366271999003951132) (lf 132507192107241))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 132507192074449) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 15301640209) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13624729795) (lf 121510733455517)) (node (node (lf 1187977) (lf 141304359002305) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 16912924726) (lf 3288703013) (lf 3288703013)) (lf 128107668906181) (lf 141302345490593)) (node (node (lf 1253401) (lf 3227943) (lf 1253401) (lf 1253401)) (node (lf 30789882757156) (lf 16913350762) (lf 30789882757156) (lf 30789882757156)) (lf 101553901283135817486237712) (lf 66528037642341)) (node (node (lf 12819112095) (lf 12885426181) (lf 12819112095) (lf 12819112095)) (lf 12752076954) (lf 66526963769429) (lf 130307900350637))) (node (node (node (lf 1122437) (lf 1007667) (lf 1122437) (lf 1122437)) (node (lf 100617059377319) (lf 116558433779736) (lf 100617059377319) (lf 100617059377319)) (lf 125907571876035) (lf 69825498701903)) (node (node (lf 1220629) (lf 9482770504547611443392) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 126457259802696) (lf 4228259887) (lf 4228259887)) (lf 12175328519692063703115) (lf 6913024067)) (node (node (lf 101715631349897) (lf 3293509) (lf 101715631349897) (lf 101715631349897)) (lf 105015777091735) (lf 6107586627) (lf 136904835915945)) (node (node (lf 87045020344130017658339344) (lf 16643981317) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 16980025501) (lf 119311441666201) (lf 69826572574823))) (node (node (node (lf 79791760605864921497911300) (lf 2039929) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 119858042454056) (lf 26940786647049) (lf 26940786647049)) (lf 56630687948871) (lf 123710025162959)) (node (node (lf 117108525670547) (lf 3260681) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 119861129461846) (lf 16040452263) (lf 16040452263)) (lf 7315628109) (lf 128108474179749)) (node (node (lf 14698143899) (lf 3244381) (lf 14698143899) (lf 14698143899)) (lf 66524279119913) (lf 990910679573102740) (lf 1925227)) (node (node (lf 3422855203) (lf 14228185172) (lf 3422855203) (lf 3422855203)) (lf 17114341567) (lf 1794139) (lf 140203907735787))) (node (node (node (lf 9961593105864873607174) (lf 69827243532351) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (lf 1646665) (lf 1843297)) (node (node (lf 47832446984211) (lf 3211543) (lf 47832446984211) (lf 47832446984211)) (node (lf 106114751766697) (lf 136354475212896) (lf 106114751766697) (lf 106114751766697)) (lf 16040730831) (lf 495452590436827174)) (node (node (lf 14832378013) (lf 3162491) (lf 14832378013) (lf 14832378013)) (lf 106115288703129) (lf 14564384919) (lf 129758144315562)) (node (node (lf 29140078370853) (lf 11274616849) (lf 29140078370853) (lf 29140078370853)) (lf 292768064398032928) (lf 122060489179290) (lf 9372022478413690945710)))) (node (node (node (node (lf 1204359) (lf 141303419314385) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 15704342545) (lf 56627600613411) (lf 56627600613411)) (lf 55530236715075) (lf 139103322218653)) (node (node (lf 1204243) (lf 141304224751857) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 119859653066816) (lf 11611234469) (lf 11611234469)) (lf 128107132035209) (lf 141302345375905)) (node (node (lf 48930482233365) (lf 3244331) (lf 48930482233365) (lf 48930482233365)) (node (lf 12148056213) (lf 139654083887216) (lf 12148056213) (lf 12148056213)) (lf 132506252353743) (lf 66527500738601)) (node (node (lf 14966579355) (lf 14228168788) (lf 14966579355) (lf 14966579355)) (lf 2072769) (lf 66526426865689) (lf 139104396091565))) (node (node (node (lf 73735) (lf 67076786634802) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 125354526933016) (lf 127005338427555) (lf 127005338427555)) (lf 1026930679425286276) (lf 52232909938719)) (node (node (lf 46731190509587) (lf 3195139) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449468971) (lf 16913072200) (lf 7449468971) (lf 7449468971)) (lf 129207314800843) (lf 1876069)) (node (node (lf 7969822186296669536392) (lf 3227975) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558581) (lf 46734814781461) (lf 132506789388457)) (node (node (lf 106113677910169) (lf 17046741118) (lf 106113677910169) (lf 106113677910169)) (lf 35738356211743) (lf 123709622493337) (lf 69826572574767))) (node (node (node (lf 7379454313395251101828) (lf 16711884985) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3837174995301750308872) (lf 131952670539816) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 113812943986883) (lf 140202833862815)) (node (node (lf 117110136348821) (lf 3260685) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416622121) (lf 128657222615126) (lf 35737416622121) (lf 35737416622121)) (lf 5436465223) (lf 1062977070777794724)) (node (node (lf 2214830107) (lf 3318163) (lf 2214830107) (lf 2214830107)) (lf 66524816023577) (lf 990910679573102740) (lf 4501501009324950700106)) (node (node (lf 6644097059) (lf 15033491552) (lf 6644097059) (lf 6644097059)) (lf 12819292335) (lf 4501428942933745877018) (lf 132507192058063))) (node (node (node (lf 1302663) (lf 69827176415294) (lf 1302663) (lf 1302663)) (node (lf 11745468587) (lf 16912908340) (lf 11745468587) (lf 11745468587)) (lf 3837319128084159971396) (lf 53332555735073)) (node (node (lf 84023517546408279781031942) (lf 3277083) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7084346957107568115856) (lf 128658162139236) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14966972615) (lf 1071984270166769830)) (node (node (lf 1302559) (lf 3309947) (lf 1302559) (lf 1302559)) (lf 136901614280857) (lf 1777753) (lf 62129722712141)) (node (node (lf 88253503491431971867082756) (lf 12215001142) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 17248559281) (lf 53332555816989) (lf 62129856716849)))) (node (node (node (node (lf 1597587) (lf 9445818464107210014928) (lf 1597587) (lf 1597587)) (node (lf 56628003266595) (lf 2064401) (lf 56628003266595) (lf 56628003266595)) (lf 46734412161093) (lf 1135030266232471708)) (node (node (lf 1812127763) (lf 141304224555201) (lf 1812127763) (lf 1812127763)) (node (lf 1450157) (lf 131954281152576) (lf 1450157) (lf 1450157)) (lf 8560262138234951729288) (lf 9445746397716005126304)) (node (node (lf 3246879176145877762056) (lf 3326257) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 34638307680295) (lf 1080987069898621072) (lf 132506789404901)) (node (node (lf 8191210140627843104918) (lf 15033475168) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 2072749) (lf 123709622509781) (lf 1135039063399415980))) (node (node (node (lf 1122439) (lf 2039991) (lf 1122439) (lf 1122439)) (node (lf 8486322021408760414342) (lf 16912678936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 47833655337027) (lf 69825364418591)) (node (node (lf 46732801155093) (lf 3260675) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702699) (lf 123159530176596) (lf 11879702699) (lf 11879702699)) (lf 5436448843) (lf 59930162274341)) (node (node (lf 1270031589472165906) (lf 3244363) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 35737953558569) (lf 414379549934632980) (lf 136905372803273)) (node (node (lf 123708011454621) (lf 11274616839) (lf 123708011454621) (lf 123708011454621)) (lf 69823216672815) (lf 136904298930377) (lf 69826438324303))) (node (node (node (lf 630829) (lf 8255266907) (lf 630829) (lf 630829)) (node (lf 101716705222793) (lf 100067638165556) (lf 101716705222793) (lf 101716705222793)) (lf 127007486189767) (lf 140202699612367)) (node (node (lf 7822230220957885309060) (lf 3211535) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446957) (lf 139652339056726) (lf 62126769446957) (lf 62126769446957)) (lf 6375989323) (lf 61029942616103)) (node (node (lf 6241394717) (lf 3244397) (lf 6241394717) (lf 6241394717)) (lf 101717107974297) (lf 47834326425623) (lf 4501492001575335968810)) (node (node (lf 11476983971) (lf 15704342535) (lf 11476983971) (lf 11476983971)) (lf 17114325151) (lf 122610379350171) (lf 140203773485287))) (node (node (node (lf 1695903) (lf 17249067199) (lf 1695903) (lf 1695903)) (node (lf 11745452195) (lf 116560447045686) (lf 11745452195) (lf 11745452195)) (lf 3837319128084159954952) (lf 436899747296051232)) (node (node (lf 118209782161559) (lf 3277089) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187619) (lf 139653278580836) (lf 3557187619) (lf 3557187619)) (lf 1712209) (lf 57731273498697)) (node (node (lf 2080595991) (lf 1089553) (lf 2080595991) (lf 2080595991)) (lf 136901614182553) (lf 48934106603545) (lf 62129722662989)) (node (node (lf 99517413499043) (lf 13422960712) (lf 99517413499043) (lf 99517413499043)) (lf 5033730115) (lf 53332555767837) (lf 508967238280806448)))) (node (node (node (node (lf 73733) (lf 9445818464106941382832) (lf 73733) (lf 73733)) (node (lf 88859811084653856798556166) (lf 98966247473176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 97926090784102505085681668) (lf 53332690034719)) (node (node (lf 10134659219) (lf 141303419248833) (lf 10134659219) (lf 10134659219)) (node (lf 1941677) (lf 117661166649416) (lf 1941677) (lf 1941677)) (lf 58829979623499) (lf 7181475939)) (node (node (lf 119307817394325) (lf 3350935) (lf 119307817394325) (lf 119307817394325)) (lf 279253966913945638) (lf 5704933395) (lf 136905372803303)) (node (node (lf 53330676293663) (lf 15436128358) (lf 53330676293663) (lf 53330676293663)) (lf 16980123829) (lf 123709622509769) (lf 62129856929895))) (node (node (node (lf 1122313) (lf 1892567) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 105564391079976) (lf 26940786663461) (lf 26940786663461)) (lf 56630687899719) (lf 123710025195735)) (node (node (lf 83418980840616371454885892) (lf 3350935) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11745452199) (lf 131955623329876) (lf 11745452199) (lf 11745452199)) (lf 6241787981) (lf 486444291670442020)) (node (node (lf 10537361555) (lf 3211601) (lf 10537361555) (lf 10537361555)) (lf 66524279136281) (lf 121510599237829) (lf 9150666052579048063176)) (node (node (lf 8265006124671490523280) (lf 12214919222) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 11732696719070564040734) (lf 9150593986187843240136) (lf 110620845065368920025317422))) (node (node (node (lf 1286277) (lf 17249050845) (lf 1286277) (lf 1286277)) (node (lf 8560081976655523119240) (lf 117659824472116) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8486430125394151096454) (lf 8265145767599913156766)) (node (node (lf 30238650343447) (lf 3326223) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030849709) (lf 125359358771296) (lf 132503030849709) (lf 132503030849709)) (lf 7449862223) (lf 495453140528414758)) (node (node (lf 1286299) (lf 3285391) (lf 1286299) (lf 1286299)) (lf 101717107875993) (lf 396364601467912214) (lf 131407411765419)) (node (node (lf 55528088969251) (lf 2064391) (lf 55528088969251) (lf 55528088969251)) (lf 292768064398032928) (lf 999920078253801626) (lf 140203773485231))) (node (node (node (lf 139273) (lf 1153061708313116862) (lf 139273) (lf 139273)) (node (lf 1053937981860438178) (lf 126456051843126) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128107132035271) (lf 123710025179345)) (node (node (lf 7895918115861830975622) (lf 3227941) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11289650596080848748562) (lf 16913317990) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 62127843418185) (lf 62129454243881)) (node (node (lf 6375858207) (lf 12080021509) (lf 6375858207) (lf 6375858207)) (lf 1564843) (lf 66526426882121) (lf 132507057873125)) (node (node (lf 125905692598437) (lf 14362484822) (lf 125905692598437) (lf 125905692598437)) (lf 6644359235) (lf 123709890978005) (lf 141303419363565))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ac2d7859713ee27944ff840f01c60c8c41681c705fa0bd42af800713da11ac45583650226045445689f30342238405f46e181c60c8a06fca110d3e1b84509876d0f3e037a491c38f13e5037e379823d03b615bc4d889750116021c03e86b90dbe1b743f987f50416070c1fa84bd08d2133c143825b12460cb44f681ef06d60d5447d88fd120227944f788ad116222ec06f88ab1186249c0038047083e02ac0894c138a061fca491c23d136225d4045808700fa1b7c36e87f30fea082c1fa84bd08d2133c12d832d182622c445788cb1246001c02c841f182f0be4057830898270a944d8807d11ae241448a892d00ce087416d8449075e03a4603c2f506411b860ed8a110d3e301c3708c1713da07940f68c1314361ec442989b112ea022c043807d0dbe1b74105825f0e7627dc21c843d10d621b4158817f00ce235c45888af121a24d400382f9105e09b42948c198eb21d4425d84a2982f284460c836506aa27cc4f78c1717bb214c3d88bdc98331a7c045808704b6082c36f87b1182f286c609c88314311b8636a8a11011a022c036806b180e1b843b5881d10421e743f3873b18252fce0458089068a0cd45f989f29827301c34f86dd182627da603c1db0ade022c04386f10dea1bdc35a8265142a27dc1b685b10b4a16f44f689fb13fe2794602c0b717391b860ed8a110d3e1abc04580870d72102c60289f7083627ec3708a15180e0cb412d820b0dbe2844046808b00ba1e743d8881d14361e6441e89ef182b0cec19a8c0d93e60e7c4f64c0794221a7c0ed840b180a27dc0458087180e096c10586df0dc61ec421f8c111435301e508869f03b6102c60289f7083627ec370840f0d5e0234045805d180e1e743d8881d14361e6460686e3182710fc608c83b13fd30363d88a1b0f6615bc41e89ef18220eac606836506e227b44f282f501be0c82608c6db0f62286c3d9879d136225d403e887f107618644ff8b630ac130361d58c0d181f0e544f64c0d93de26c44ba807d06020bd41be83210b3a2d8c4ff4c078ade1b7436f843f08d610f44ff85970b3a28144f28c071817210c4f74c0781be045460381a5181327b41b289f281bf26c44ba807d01b6037c5b04c0785ea26c44ba807d06420454089817301522d82370c08d0116021c2cd873913fe207c12f843f0f3a082c3704c05811a022c043873b103e097c24a879d041610d43704c0384161b7a600cb6313dd2df6046808b11062df25ffc8c900b12ff6131822b13dd2fee28c8bf9816e14da5fbc70d12c10abe157826c967f22b459f4bf5887e156a5f9c3c913dd2fc63838a1287930f241f84bef816e0c224b0c41b0d711efe03387bf11ba253c4b0493392d224ca5f6c40508612fae044808d13fe28142d086988f1f0174046879910410e8e368899a87430e843c783a300c90e8643183a10c112fa65f48aa70e22292a5f4c6f70df22902304c60900c92f9e2dc869897cb0c741f14be390aa269a15ec821057a205a5f0c57517412f7e105831e97bb0ec44364bdb8c46269a5cbc3b107c1269e1d8886e930f2f6c4ce49839306269c4c38b9697b72e3c4cc43bb80ce0eec5ecc8db12be24725cbc02300422e5c186897e97af1a9437d8bd5887e1b725d9c4d1176526464a888df80ce22fc46f49839322038c41b898297a721c41f387ef0ce92f462818674979f20b429c4bcd8a0611da5e5c149070d2f263bf881a932320d44c84bc78f7621aa5e2c62710e1261e1a4834f130e25fa5e1c42b0d952f063d38bbf8d3a1b725dec43f17771a743714bb98c4621ba5dbc2c500f52ed621a86dc9767134c4354bb1871a0e2c0324baf8f1e01925d6c7b10dcd2eae0ca83d8975321bc26f886c974f25b44764ba58ab613744354ba38f5a21aa5d0c02500422e725cfc6a50dbd2e7628c85389737194425785e68f231e440324b9387462e4a5bfc02500422dfa1d3c61d10dd0e961d283a700c92e6625885e6972f0e544d54b958bfe17825c9c3a100c92e463d3886c971f1a7401280230d792e364b28906971710ac24d4b8980ce235c45888ed026d261e1c48986970f111c2ad84df0db92e1646c8b8392ca24ba5c0c5210c56111c2ad4b7f8a3614e25bec7cd103d2dee17a833106152de62a4816d00c92dde20d86bc96eb1a7435d4b7382da184a5b8c2a304d92dbe3668b6d8f1a01925b5c27d0ed12da634f876d0ea12d9e34f875896cb14d421a840b08112d8e07480e716c3086410d8b2d965a001a5afc3ad00cd2d76053830a96b705242f04b5981c60c825abc215063d2d5636986cb0e66081259cc00703da2ce25a9c3d5070d2cce1cc8b3296972ba41cc8b4a96a30e643c44b4f8ec60a7c0324b4d858a07625a5ca05132e2ccc5744b4991ae2d1e02c8b459162232a5a1c79f0dbd2d0645680b1167f22ac0034b3d89621d9a59dc007167301644558b3792d2232259ac7070d752cce1cb80648f131e240324b31895e2cbe32b85dc889f113c2558408965b019c457896d11ad2cae46b8066965310143b04b27819a152a592c0cd06212c8e1a28a72964315bc58b854508562c7e58f8ac90b222a7a58fc57b0afe2a8a58ecb1b14e60d1452b4b1b866a0cec52c4b1996322bcc57e86f316152c6658c8aed0df62bc258cc6f50e0e2bea58bcb1716322acc2bd8ab69633161c2ba8ac8962f2b04569857115cd) (ReplayFast.packedGroup 6 0x319641e89ee98c721844104c5f8aea0224043812b014e30ca62cc9fb010e31340448c59026227944ff85770a32186441b8c4713dd31664ff89fb0c3217a41968c5913da317c4f2836306ee0dd44f789e913e60bd44198831141a286c10a81c498c307ac1854c5f98b227b462ec57717f5316e0f5830c98b3146441b836f13de279462bc0e30aee157262ac2d90499314e21a849298a306943394c4f90622852626c0d913f627fc28c8619189a313c50a4c4d93f6186462680691366314441b810298a327b4044808700b625e462880f106c603540994c5181b202240438069136627bc08282f5013e04cc196837713d20c8c10a8c2a989b02240438069136631346288a15106e040c1b7813298a3036462589fe989f15d42ae4c4d81b227fc03489b3013e041441b8a15189715d4624c5190ab9311e071855c988b023404587c70f022072621c2d90fe931063218696987f146429a4c3d8f3a1b7261ac7a110d5034e34f876d0d75030e05f8a110ade029c06989e5186a27ec06185a90b7a27fc4fb85191877106c29c40c3942202fc06989e5186a27ec34f8a15018628142dc8c3a8187285450880bf01a6279461a89fb0d3e030c4ff85a7187727dc61bc70d16ed22061cf89f28187199c50a8a11017e034c4f28c350aa216fc2338a11017e034c4f28c3513f614640538a19024a1abc2b7808d0116021c4d9805d12f230dc378870f0dea22044f48a0d04c6074c10380c30036114c24a8c39881614e261bc9fb0a321a7c4d8897500fa30cc29c86bb166e17a42fb84150ed61dd43b680591426232448588ad143624ac429862310d6156c3db87b1089530d60538a190d3e023404585b50b3a16bc06685b30a8228544ff8a0513da27dc38686bb0ed61db4509890b1436214c311886b0f3a1ec440d881d141a1c8c44a89e913e60d341864c338a3214da618cbd5141924ce02c84a3126623225fec08b010e0cb419f8bfc985f12d42f340d394320e54069490b9106218a069c0d3142a029c05f89ed06920c32440c08b010e1bc4387826513d1034e06986bf906a27fa069ca11011a022c50c80d30ed61db4509888f10962082069c0bf14221a7c06986bf1409034e0838a1901a62844036805b12f2215c500839501ae03442a08017014212d42f240d39432041c508888110961544357808d010e01b44d9805b12f2242c4fb85b101a6005c218883308ca1252485c0bf14221a7c48586ba985b1ec436e490b8d5e02340458c2d0dee284c506890b103d30b63798c2b90662832440c88f1102284c50d87a11851242e485879d143630a6311886a8d7f16dc2d689f713f6106c35f4c27906e27ba5e6c41b179930960d2834b07d1308e28187fa984310fc3714c1f8f621b7a60ec5e90a99306e2918b3e981314e42fb8b7d8a3a147c59d4b378d3e1dcc20e86b8817f02fc4f481eb1173037c4f64727936225d403e80ab016a2cea370c88f10c5037e1ca8a18817f076c508869f0116021c06f8a0d017e2854393825f04ca082c115832d06e60db41bb89ef13e627b44f282f51172284c3b68b3716fa1b844ff4b7d8b4a166c4fb841b13f51b8637089e4966f15bc35c870913ee16c42d289fb180a27fa45cc6af1216286c0e2c3b1063d02fe06f8a0d03b628440458087017e071412f820b0456099450886af038a22d4509890b1436214c4f7808d0116017445c8b3713e60ec4436879d1036207c42e8798966f0dc4483c9e501c622fa45cc32d064a0c8c1d882f5181122d634f876d0e0e1ae20e2c69f0de21c8c35c876d142502fe06f8a0d1422071450980bf0f4721044f746b5834202cc08840bf941a20fc05f42af800e24140c0c96d115d04d60d283e8817f02fc50286b50d6e211c506823d03b626c44ba808b010e01f44ff82af0416070c12f825b0e5227dc2e28419081e140c1b887fb0fe627cc14382a90f46087c4818905120e22b445888b5119222bc46c8059000e019c0d180e7026a18941d78180855f27fc42381db0116022404388b901b2038c4f282af065a0cd4132812913da1ca406685be855f27fc0ed86b71172038c4f280d9108e1a7c157831f166e0dc44f983b111752d265a48066966f022c044808704ca04a439480a70b7e24ee066830913d90abe11e89b112ea0bd418c82af13da0a1c1c483e113e522e64ff8a050ade22e42ae89278c4622ee41c8a1a917320b4191833b066a27cc235c9ed073e286205fc56f0d6a1adc506823d0d3e26c44ba80bf0e5227dc5fb8419081e27ec2d7859713ca27fc19f80e308d60c8c41682f50abe0abc23482870ff511ae07189b112ea01f40e188b90abe11a423587fb0fe6044c08a82870552055410f8059166e240a45cc9b112ea20b42928321000e0ac445c821f1176242205fc40b03b615bc046808b010e097c132820b017d07160ed80df141a102c2b7808d0116021c391825f04ca082c11589ef038a281405fc0bf083627dc2dc859f092a27944ff84350a322446071855e838b2844357890b1436214c35b869f011a022c50c81c50f3a207c44a89f317b622fe41f89fe838b214c3a8874f10d621b414281c5055a09b41fb84b90c4e187448884a3117e24ea485c08d011601743e68b7d0f32206a157c827038e0bf40f788fb115a22ac485800707ee1d3c157875686cb0a1c1f440bf93f60cb42b789b112ea)) (q (ReplayFast.packedGroup 6 0x21543058bea997f1c6c5e14cbd89aa304630984690cc20234044806b00b601b436a87e5182218444428698982301b4309806b0daa1f943f08469140217a43058a05197a27dc5098c8b0c36304265ec05d12f210ac36586d30e6a32f4102830f0a9532f6036801903aa12cc3b34cb98af63042309c79d08d22804330808d0112184c3e38a1b197230c45024cbb8e5a2f0a65cc8930d3132de3c5808d0116223c3958820986318743e6c85510d5184e3c5879d140202340458a1110ae184c38b87cd1042286c4498beb940a19e630e886a8c271e2c046808b00d601b43f3888310421bc439689f70cf23042234ca010cc2016c23486670d12184c4ff8beb0b2e168c4fd8c310c2932d638e86d09933102c29a4c3193ca146c50a85e918be303a309c613142a016c23485ad0c2a16ec4f289fb0ade17a45fd8c0e8c27280423486890cc2016c2f486130c5a286c61889fb0c2a32646324cb194221db405f8caf8d3e1aea64cca010c5a286c317862b0a4215bc619853509aa31646578cb1075621fc3ce8c990ab232ce18e86e4993315bc4d8807d12ea157c21f844513ee16e44f280ab16c23262658c56f136201f44ba8cb10abe0c94190844505fa2d82658c9b100fa25d42ac80e313ca16e44fb840d16c61b8c415831e995f319c37d8a1299570c845b1831e98b30cb45f98c5913d931a646c8066986332ac23446798f3a1f3433c8c3091db10fc2af461388d22804290856f136201f42f48613143621542e7886b10de156c2ae82b509ba05ec04b806711ae25b44768c6913f632ae3058a1898d330cc631c151026d30361a783491819184e2348a010a4215bc2ad84b70b72318c4fb44b78ade31a2234c56f1402016c50286110c2612dc2ce85b313fe27dc290861b08d2286c635c55b18c710fc26ac839141911a62da8a150b3a27fc30d85b313ee041c2f48cab08d2322c509446990aa17a42b785210c362ee40bd886b056a26c403e85cb0b9e156c26a8097087e019c50688db08d2257c44a88eb13e6269c07544698ade02340458c630de21c5c504867110d6156c234879d103a1dac3c080bf0d81318e046808b103e166e3ce886a896f28142b785e9096e28542d8859b13ee27fc290861b18d6318c2b78bf51419318e447808d01161c7c6314c6b8c3631dc5094c67811a022c3788c6a896f12dc50d89e5140a15bc60888618a42186c63344b793ca28142b785e90c3a215425b859910c227da656c72f13d122060d2888090c3023404585e9191619cc4358a13034a1e744f9889510c112de502884713ca15bc4ff85c508ce21545dc861d10d60ad429089b100fa19cc338819d1766019c46b88d512da25a449a893d0b96156c25b83fb0a0e321c2524cab8c3a15bc2ce89ff0a421572654c78b10392ff61a88bfd13d1329e290861b0ab930be00b8149185d329624989f6994703641904ca190be286264fc1eb13d132762908c46993720942ae46618cc2286264acc95025511ae41782f508d519e63e687c7141a1a9450846618cc219e403680690c0a182c32f4c99864620ac36f4c978fca1d82330c83b143219e403680690c0a182c3304c958a86124a1e4c08b0112221c1e44c938f3e324635286dc991f0bd41844c8b8a0616443384c3d886a30f2456c0a7115931e617a830698a30224043832d06760d3c4f789e501ee16740984b5f8b2a3142456c40b0a9519f60f58b748cf3016c33c867d0c92194c308467d96be19e44fd8619143619f45028c79142622b442f8c8b124532360f586bc9917022c0468781103a1e7443883b1181522b64568a1090c3218440e48ad9436214c2f489b112ea01f4435886f0f3a0ad43db87b1141a322c50a85870ce605cc03388d5115a232442d86f10e2e1c8450489f70d3e2cdc20d8b7717ee14f4145815500b1216e046808b103e216c40d4c8b811a022c447871f103d3226642881c98f319f433c8a0516be17a463c8c0a990f214c61a4c79943627ec30c8c7918e932163b586b8990711645064c7998f2161c6408825104615444d8807d0a6a19c427d883f141a1e9c37d88710dbe1b7415883b907ea11245c2cb8500cd32064d3892298ff1e9c4354c7d816e0c2a63dc2150dbd31e62c28c778a0619c263ac835142931ce13e876698e307ac183467d8cfa286a637c7810fcd317e2c78bf88cfb19e431f8a0110aa27ec28d867d16be18642f4808d0116172c435849d0f3a218440e8a130f421d845084c59867622025b2c0f702612d7e33c805b0c2e18fc30a467980da01a433c86630cca22c63008a188cf3016c33c86170c86185233cc9fb13fe146430c85e900da01a44d989790cf2281432f8c5f0ae217542eb8831107a20e42e08a0d11622d942ae8c3301b2029c5af80a50382006a5afc301020e15c428c89b112ea15742ad8535186602441fa8007115622b447080bb02aa19ca458ca1513de15c428c86190bd226c44ba807d136625e44f6833505ea2d942ae855b0a6a30cc06c809101d20fd422380a716c2029418f801b0382001c45788b1071e235c5af89f296cb14645b2855a989b14645fa467993f627fc28c86190bd202240438679189a316450a85751866029c0958c6898db04c44f24c6b903e20843e6878b141a1bd45044c5f93f627fc62c8a150aea313428c86190bd201b4034866318be31a64f28c67988e) (ReplayFast.packedGroup 6 0x154442d8601162e281450a8a09136201f44ba85e90dea1a7461385c1020e09a429a84150a6e1b745c386e30abe156c1598b63012218941f2c06701d6236c4af88ea84d311a421a81770c0a216c2a886010bd228545028b17184e16fc2e08a090d3a1bd44fd8519011a022c043838f13e614d4205841d092a14dc1348a1b07ca220c622873b017e27a435d876b103a1e7436f821518c90f962f4846910b605dc3008a050c0a154458b89fb0a32285461385c10b7e10d41c789f314121bd429a841d010e023420584950a6e09a450d8445088e1a7436a89b1011601f44ba8a130e8230042ae86250fd61b7c10588d718b2096c0ed86bb0ef20164464896911aa019c16987f90cda0f9262cc9b100fa25d41af836b13de27b40588b6087cb082c34e86f51362022c043807d12ea096c0ed86bb0ef21fc402c88c912d2235403382b107c9235e4d8807d12ea02bc5b08c648fd7029c37a89b100fa25d43d5806711ae25b44658c590cee1fac3f78b7503b631bc02c80b907d227b4196831098df076c0458089010e0d94196833b0252096c19489ee98b301f44ba866d034601643bc82d70ff53006053885b02ee18045028469088a111c3028551162e19844d88089010e01f44ba85e901b2156404881290ce60cb41af836b033e27bc4f682f516c21b7c18f879d0756328443f4269814e28545048445088e041c34e86f50daa26c4044808700fa25d4311855d0ce219cc06c8091033e068c094826914261d043d3835f18021b7a134c4670d3a26c403e89750fd21cec28389e9127a24fc4b4896d1156235446588e3000e019c02c80bb041e079417b826903a10f26443832d18b20f244f74c27941227ec6138a1b0d3a1bd428c89b100fa25d429a840b082a2fac5c386e30abe2d8c6324c278a32188c2ad8c9917d5216e4188a19124611a44198a0d143205dc3008a0510b6286c3118a130f4e21c41d88c2690b720c40bb8a190c0a27ec44784690c0228142b88833141a286c42d86230e6e31344fb4c1585b21fea5f5c08d010e10d421f8ca497931bcc35c492f811a022c3e28bc890bf16c45f5446993fe11a463a47e38d3a1be46464469943227fc41d8469142620fc42189ef10be286c1c789f3076205dc3008a050c0a27ec2c38a0d136201f44ba85e910b632a43f186f110da21c441188250c52189c36e86df0a6e14d41fa809116c11f8e5068a1b1952305430946118dea1c0450489f70b321f8a234c17708d2159e3028a1888d311a42b7817713620224043807d12ea17a44fd8a190c02281442189ef107e159c41d8a0d14361bec3d3861110e221b431486271046209436e86df0a6a14dc1fa80a716c20244055861313ca0cb409448d990a621b245fc83f1419218620d853c88d3286423481770cc226c4044808700fa25d42f486010c0a28144fd85871076286c430856d086a20fc4218a0d13de1e9c36e86e5104620a4353886d18fe14dc1dc8627014e2d8409580ab13c9218642180d91076286c4f7883f141a1e9c60a86110c270c84413886c8c230ec4491446b8f3e2842234c7130c2627da0bbc661011a022402d846902ee184430a885f0d3105de2348a01011a022404385e91432182c5028c6f142a05dc509846b143622fc4ff85210c3615ec645886113ee27942ad855d086a036464a48bf943217a4500860b140a31bc50a8177142611ac3e6c83b1435136664f830a88d718742358a0d0f4e1f32235c6d5107e27fc2bd85210c3a322c42a89b100fa1f343d787ad0ce621bc0b9806711b22594497855b0b960fec225417788d622fc6378a151432182c502846b1072286c5008855136201f42f485210c3615ec3e685cb0b9e19cc437855d09b2025c0bb814f056a2e22236c08d010e26cc036849909361094232446b98de2854506846d14121a7450c860b140a11a450085e9194211ac4ff8843107627bc6408a1a88d7022404385210c3615ec65e8a1b107a31144f78a1110ae11ac4f98b5f13ca20bc2ae82f501b227b4066812a997b186c42a8ca910d511ae290846a99530234045879d0f6220743c08a109903215430e8c8098df31bc641c831143531be50c860b1906281242dc08d011601ac036885b18de2082641c9231402187442a8837134e27ba63bc57918ed31ae09589e48fc71bc438087e298230ec4603446d88da28625f5c73117152d563d18a0c8fc72e2c4fb446d90be11b2309c08d010e1bc437d8c83093111b63098a1508da11a45008661011a022402d85e90d3228143088beb14262d545c587e313ed2e2e046808717152fae046808b19512d565aa8a0d0e3627dc04680890d3228143f1c7e3143618746454b55811a022434c8a050fc6286c3d38c308fc702340448699140a021c41d89ff0a42186c2bd8c6b13ee10ac24984350ab5184e4188a1b140220d44ff862d08da184c5088cb7190e284a3f0c43f0a0611ba309c05d12f201b43c2876109660064202839516a911b6035806d0c2611b450a883110661f92236c61300d601b423687850fc620e43f0446d8c26284c3ce8469140219840468089010e016c2f48c11141a32f450d8beb13f6184428d8699112e27cc236840b198633044fb8499086a11644ff85750c5a156a661c71b13ee33062c5853488db1b2c36986f10e361c740ed89f713d2162c1a682d90a6a1fe4236824e97d7))) (q (q (ReplayFast.packedGroup 6 0x27744ec4a2d8e161c54579404d810e0132515ca2b147a0ce450e4a2b86960cdc51049e39456038c53d49dd93ba2b242c18a2c93c3152c0b58544939f19844e749dd8af6165451449db92f215ec4dc49d995ce2b4c2be8a3493ab1a7410a882f0dc6155e2ab832293a31d8c4e3c6d303ab07544e349cf8baa181c1498064939b12c42ea842f0a89272e258840885271d841498768938f0a3c10249c383d22dd24e0c707196126fe2b98c4c937b1bcc5e0401b934a006a4dcc993138126d64c789be936726244de49ad930a26e24cac9ad136925e64cb89b292df26a44b7496d935e25b24b5c9a312d525a64c5896892cf26044b3496592f625924afc99f12bd25564cd8954929f25f44a74945932a251203dc97900f5247e4bc891e806f009c01b49738056336a027c2b718890136013804e8097009c0254047804e013200fc07f003d010e03f8042805f01fc023401f805e007a021c02f0085011e017804680f725cc03d4013802601ea008c01100f5003e007807a8037276c00d49c19396006a4dfc9c7003526f64e0801a937326fc00d49b593c2006a4d9c9cf003525be4ee801a92db278c00d496b93b2006a4b4c9c30035259e4de801a92cb26d400d495f93aa006a4aac9d10035253e4dc801a928b273400d491f9366006a038c071003501be037801a807b00f400d403b8076006a01bc037003501ce039801a807300e400d4059923e0162003c91f000d245e48f891680cf253c03348f9929e23e2467c95f119d22f64af88bc916f257c45b493992be24e2492c95f1249231e4af88c69167259445948ff92ca23fa474c96511d123164b288c490b325b442c42ff92da0bfa49ac96d12a9246e4b68944923325b449a490d92da243247ec96d11f9238e4b688e291b725a446d490392d2246a46ec969120521664b5885891b7259c42c48d392de216217fc91905fd019e46e8066919f236c033405991a60162466c8cd00b122f64678058800f22f400348b7916e001a459c8b3000d0ef63d383bc96c715fc6544b6180622d8a44ac03316c10e8644a83a09643211c59048ab804622aa62cc69d18b11ad61a186b48f1f022c3c74bd78f3e2f5a5d6c6a51759335e1bb8ce099871bcc6614c6786ee335a33ec6f90cf92fce4418c668a0b0cb45f940ed806203b216ec08305b9069e04081a6835702040d541a9810206a205ec02101790b6e04182da83df008c0f741f1804607c2077c03101dd03ae01880ea843f00cc10f421d80660872224c0350891113601a844c889700d42254421804a108220fc025083d108e0128422808b0214282401f803e0112021c01f0085142604285088a0f02142834047803e011a05dc0210175336e1478cda988b022c68b492f8e2e24ba5b8c8831889119601e846488bb00f422e4461807a1182231c03d08c5117e01e845e809f00dc0274517811a145a289c08d0a251456046851481a300a406840d580520352178c08b05e10bbe04582ee837702240dd404b806e012a0dfc089037d013601b804c85070a0c5b840fd807203f207fc03901fd040e01c8102820300e40804239807608e2119c03b0465041601c8104885b00b421640d78052035a179c08b05e508260158208837b02240de4237807608da11dc03b047508d601d8234886300b4218442f805a10ba219c02d0865081e0158206840b00ac1024cdf8052337a5f6c02d17d922ae34e86a70d52001c0f888ab12d223ea68cc583188d345e14682f29a2b06941a183e29a2705b430b4d11809204c2687c4af0ecd343634b86910372170a685c4af0ec1342640c84e71041341e25787d90ec134163b4876104ea1e6a681c4af09e934061998b5899ff01240994cfd84de0b2a67dc78300c9235646a8066992310fc6484cf98f3a186443f4cf785160c1a67ac2b505660c7a679c3b919e318a443748d180b2253c4684cef8c5a14842ad4ced90521ae2675c76b0da533a61c5879899cf230c0c0c181000d2d1616d8059168a2452672c2a7054a0c7a671c0a70611338639e85bd10a133763ce886919b9337e050815d01a933762b084350ddd336e0ea820699b301240944cd7809216f40984bd984321aa436f43bd8f521eac0338bd9077933563d8886a99a7076c1834cd18416096a667c435199d333666686dc999f13dc2494ab58a422ad2666c8290abd332e44f8511103d326e64d886a976327ec4c78bb099930e1c0af8b4e998f019c46a88c0998b019c46a8912925725a44954cc38d3a1e9c36f4cc18e16310a65ec29f02be0192654c43f0ac132961dc8ca18c6e21ba64fc0e30b02157a64cc827060d183e3078064992b188433a8c81899e156a637c571187d316637a86e2984f07d43664bb780762eda600c029005a152a493c4070969235e34e869f15f123564b488d49197101425a48c9805205a45d748af805200b42a646eb943209a650482690dd51fae429886a8dd7216c0bb8601141a11a430289fb0a32154458b808d010e17a429a87eb0816106c2e089f709261bac24d47eb941a11a40bb860513f614642a8885b0c022c5c50285e90a6a102c20e841b082a14dc49380a713ee041c50689b1011a0224043807d12ea156c2ae86710ce610d406c8091099e055424a812908961ca4196892d13d225b446588e3115e016405d800703ce0bdc183426988d205dc30289fb0a32) (ReplayFast.packedGroup 6 0x34005800910723aa44af4eaf8cb21772756c00d0eb612d2755c839133d3aa6016802b0de21bd41d14ea7959226025e2c7ad17893a961698cf50ff13a8e25e84bf187d3a861f1815702aa30ca74fc1a307c53a7633583e29d370b4c67a87f49d3318d45d14e978a0619da74ac0b106113a4e1c788a69d2307b41834e8f876e33d44364e8d84f61d8a085c19901b200a4013856f021604ac4bd4e8b9a9a20bc359c6b30a713a16013802b1d093a2638781eb0d753a1e06c819902513a1617682649d071a843518b3e9d030184013802b04c2099415c82f29cff0e3c4ca4e7d80ee117a73dc2d90f4e1fd273cc43f1925315e28c8c569cef069433b4e759ada07b40f28e73817239c620e8415167539be27585e49cdb06240de4e6b8b2e1522657c1ed195d39a63c380649ccf0854353832301ce22ca3ccc0630f31399639b849a9cc710fc64f4e61888a111c5964e579cae2c5272fc1430bc9397628884989cb7100c2324e598a221a6a72bca1b135e2cca72ac38705220ea2729c291070d0aae15581cb04d9394610086cc9c9f0b6438a87f89c9b0c8471e83af11a9392e35d8e4990560c1a4e6ce170bfe36f42f089cd0bc9391e0c481ba9c8b2814008800f12f12ce60f28b389c871a8c17b882e9c8300d45a38e3e81fb062c07e4e3f89b605fc5954e3d86420ac41914e3b8a4610dc2af4e3981520be41844e37881e2cea71ac7351c67012424b4b438d4a2d0a718c011002600e2717c1b9026538b63188bc69c57148c0c04e29805200b42a74e2788161512712c08500fe11dc4fa4e238c6221aa710c51b0b9d37b641f8ad489ff1c1c52444c989fe1322298c519016214c46f64e1f83721a5270ec34317dd386e270851488f711ec201842e9c3338045954e178bfe15220d5c1570355383e3858e0e9c2b264431c4e13880e13a422e4e118d2a1a6c27285149c1f07ac0694e0d90d6321c3d38af891f307c40d488f91201382e04280830ff13826044808d08d21a5a6b9cd7303d6281a703c41708dd38163c2802b005a1b4a700cd85105d19863308e009c0700a4016898f0c16153a330c089011a198434d4e018112023434c4dff806a00c42af4dfd9182007a6fdc30b16832d045ff4df9883a1ddc6ac4df78eda1ae26fac5f10a6937ce05b85389be316ac6f7c5ff1b39164e36e88290ab511362c9844c9bdb03ac2ae434b869606941f34deb8d52083c36f4de9880a10ba6f3c43f08dd37963bb8779118a23326f1c1a50179378628084c50fe535a60ed8d689bbf10dc6e64ddd834605643394ddb885637662cc85449baf02440764b5d83b62d726eac2a70499374e30285489ba323dc0d44dcf8d9a1b4c398842c9b9b148c2ad4d1f810a347a6e5c5190ab537261ff844a9b8337042ee4dc78efe1b2a6e2c1d50ecd370e02084729b83063c2f241a7834e23de46788f69b7f19d425f86729b7b057405080d09b771374237444d808211d422684769b731a8c35084c7167536de0ee830a9b6b13e421d84749b67105c23b4db193da003c009801112cd36be6a186de88e313e421d84709b5b05fc3108b2a9b571a7437c86bc9b5300444a74da7802225ba6d2c5610ab6026c0754da3812214942ae4da189f219d26cfc42b0d9d367621585449b37077459d40978a4a025c2ae4d99885215125d2c6351749365e26e855a9b2b18d45e34d8791aa361c5954d93883a2d226c8ca6b0f4e299a6c7c0b5022d36362c388d51656353c6bf85370a6a107420a8bff015e06026c5c41b1afe14d26c4c58711aa2cac6a78d891afe14da6c4c0b50156361e5ff84110301361635186a10301360e3118c489b03353c5fc8d7f8a3a147c0c04d7d91aa2cac63488b317fe353c2084d7b817202c45ff88cd167e23141078d79803e092a6bbc51915ad35d646f8c69126223a407580b11876112a6b9c07f0106093a388c41b0e2214d44148b7685530aa415982489adf161c6b74d718a6e14f46a6841d17fd35be46a8c6916562ffc6a78411116635b628f80b10a6d104628e84110a6935ae1908cf51a5603b26b4c40b0da5359e13987629acb067c1f14d6381720c2201dc013001e00ea6b0c77f1abf1c5c3664d5d8eee14043f94d5b8d3e1dcc3a84d318d3e1ee46984d5983d61b0265ec863197a17826abc4eb1195355614d82049aa71aa45964d518e321cac57087a715c9353e2fb85f5168d14be18588290a5e1af25bec1dd03ce2df26a6c51d0a3e2cfa5fcc58917f114a629488b29a971dec02c895a889b0fd42264d498f421fca6a3ca0b13a62d22456c6bd115a0c2a355c6ab1a8b149c4174d438426083c59644fd8bda13f43384d418da21b2c14e82049a7f0b641f04d3d842a307a69dc4ed096534e639586cc9a6f0dd44284d358d4a20ba699c429081134c635d8b2b0ee62d1a697c085010219d2500ca010026003c00889449a5b10840038928829f05c404b814f026d34ae4748c689a5317d420e85349a4f1a744174d259a4a0d341a28a3a9a4b28fc1a38a589a47139427784989a4309f46644d1f8a0213ec5a444818902121c40d4d1d81c6158268dc2c3058e076268bc27d19f61d8a670ccfb0ec1336e27784eb081132c62778464983f1a9460f4ca98f3e1d3a622c06d00d2198a061c0c314112f064b589550d3e1ae2579c0750cc52b260158029062127760c980fe93b3)) (q (ReplayFast.packedGroup 6 0x108e295857b12ee25c466288c31b5a2cac02184f9087636846da84710ce2156c470870d0986148c472892508453316295897712e2238c4708da1198a362a470c1a311c1362e471852b11c2014c18483e902b23a5c16e4b539da626244c28009001a002c12283ad0216264c03d899712de15ec6cd863d12f60c044bb89710052009c11e837b16a636b4595843b1b423a1c2b04b5386023b4c004800d001614ac4c2810b132601ec4cb896f0af6262419782f500c2017c4718d8b16a60c246ee83a90c363aec4a24d8b930a3b4c4c4832f05ea0c8c10a8eaa96a7261408589931da62624197863d05ea039c470c0bd061109164c2807b132e0034005800912de3b4c4c4832f0c7a25ec17a83010052009c19080d91d3e091411e837b118f04a42d4c1991b150916295810b1326261417a8ed313120cbc03d89970af60c84073831f1b3618f44bb897106120f841228ce5017a238447288d5118e010c6da410b9da626244c2810b076220ec4d7410b9da618f44bd807b16a616a44c78989130a0cbc17a8997061202c4183816f0aa225dc00e8d8b06420f840cc80ed050e042c6a788e69b173b4c76d898896a718f44bd800d001600245a985a913692d4e5a98ed31312261441d89af076201ec02f81bd05ea0cbc085832096a73b4c4c48985107626bc1d8807b132e0cbc5a98e9d10e12d4e4c28ed313120ec4197807b132e15446c58d6516a5362e3dd883f133d2d4e7698989130a0cbc17a83b10c7a25dc4b88e951ad51a1613d83868b53167460041dd89b61b72085c07b132e3b4c4c48985065e0f8c0cf83e10aa218f44bd82f5060225c40148027003a0364085812b025216a42d3859d06f6262c4c7823d1ada03b44738307063e23f414381c31b1607c203dced3131226140ee89af076218f44bd8009001a002c03d89b90b460bd41978029004e1a120e7c1cf11ef2e3410f443785920f620eec009001a002c758807b80f6077476c441784f62d4a1efc62d10dd077603d8ed3131226141d8800d0016002431e897b0aa216ec76f8377129e0bd4197831f042a3b3a03dcee1131e2614333863d12f60bd47698989065e0034005800912de01ec2dc898b11ee26bc21b8d631b36105c1d68ce507be06a447988f5118a07726cdc2f5065e0ebc0748320882f3b4c4c48985065e0bd4770898f001a002c004896f0aea18f44bd807b0b7223dc4d784371ac6262c28c897712e236cc4618b2b0876156c2af84d101ce11bc23a8417081a010c183897712e200740f38d9a9b673b4c4c48985065e0bd4770898f001a002c004896f0aea18f44bd807b0b7223dc4d784371ac6262c28c897712e200740ee88c1118a235421d855b0abe1344073846f082e1034466818103c20c1a21bc98b0e023aaa0eec57506120c1c058897712e2007421b818103ba07840218db2886f25dc00e840d086e30fc2378473097e3b340214ee592e2007418e81c31db90916166820b004e00ac378824504be25f247bc63d12f601ec2dc898b1dc2263c006800b001225bc2ba8519130a199c17a8ed313120cbc4bb897107620c8475080e91d5a0f8c1f081a919ca23da756c6350876156a6d9cb471d4636ca430c19902551a1619080d90256052e0cc83e280f70c04769863d12f6154476f837b001a002c004896f047a3b844c785750a3226142a8863d12f60bd47698989065e25dc4b88029004e0074004886100f604ac06c81051c7a0c8c2ae855f02de136c184830718d202c40e18b8d1cc2087a03dc63d12f606c40cc8ee1131e14644c28ed313120cbc030805f001600241f183ab076226bc4428ead02960e1c342887f058601ec3ee827e8d0b00b4013800d0016002430c86850ab610d42498839131610fc4af4ead910a180432188630bba1a4443f84e71d593b8e3d088d89b7325dc4b8801d187e1b046dc86bc9dc318f44bd85af18013b7e0148027001204bc099818502093b7671d81809daf17a44574ec1805a00a42cb85468c7b3b4c4c48985065e0bd431e8ec09d6f0ec45c8463d80120034005863d132e2fe64ca894d8c1622ba31ec00d0016002475b896f130a0c04769810706fa0bd44c4832f004e00ac2ca81a5132a18f418f83e704160b3412d894f0486085408b899f016e26d475d88af128a17a45af861d107226ba31ec009001600344ca8eb712de26147698989076226bc76e8b5f0c7a26d475d89450c363ac231eced3131226141d6897712e20ebc006800b00123adc4b78edd16be16540d2867709a2233c4a683b11dae2fe428d863c9dbb2614769898905ea0cbc2f488af1d813ade4c28ed313123adc1d88ed89b4318846d04eb79da6262475b8997034a3b6e4c2832f07c53b6641889ae9daf2614071857d1da626240d2832f1dab02dc0884eb7930a0bd47698989065e21845f78eb690c33b4c030805f06020ea22c6c58d10c13b4e006800b001239fa768c89b0e6e2142767c833133d2dee0f58b7a9d9b079c5a34ecb8f6e2352764c02d00561bc43684ec79242230400f80b7083d3b160f58ec3866a31e21dcc3b9064205f44374ec197de263a75fc7350da13af6016802b0e5e1b3a75dc02d00523ae6302854c9c070024006800b136a16bc7014eb7801a002c00489b50b5a380a717c5bb1c5d3ad61fb84a29d6703a42ae4eb1907626e21d1c6f1005a00ac38383a29d53) (q (ReplayFast.packedGroup 6 0x2c00e800903d60e8c4b4872112be19f46d5841d082a1c4417c82f7167e0c34463c2d11336105420e81eb12ee25c400e80b71d8e35ec144824e8e230b444cd81eb12ee25c400e830b07f202dc6bd43a385a2266c0f5897712e2007420d8b770e223564414882b0d461a8426385391ac60fe45a040ff8a760b4403d87e901fe0ca6420874081ff1fa4006800b001214ec378894d131e0b4403d8061005a009c01583a312be1cfc4638ce501b20ca412d883d10860b3417989af132601e403a87a71b06119407f87f9132e13dc2dc849286530ca403d48c7801a002400587e90746257c168899b00f60184013802b123a096c1058cc3118d25ee01480270c462fec6c186731d0e25ea4a6c53b001a00240058995129a362a1efc85507bd362e0068009001625bc6c58965131200b4014899711ee264c4ca8ebb128a186c60ecc1d16bd362e03d899f00160024006852b00be00a40138d8b026604bc0c281bd1c0626526c5c2d113361a7437a800b001200345648967196a25dc4b88029004e00742d785b30b3a265c4c58993087e316436e820b0566362c09480d91c762d8c2af86250c42149463484411165362e03d805f023606f40c3832a99d7188c31e4cb580f632d441b89a8933f21044cf4cb5865a00a40158ed319693396168899b00f60cac105883d198626ba662c5190abd32d64c4834513030c444c04b538bba268e2798760930b05cc0ba886e923b0aec1794861834a3b52168c2d1135214ee41b807a85a30b444cf83a3908201ea168c02d005633ac006800b00120e8c4a78ec910c20b444c4853b00360b6403d831312ee25c43fa83e907c21e9c3d487ab02e6233c48e83be924b0be441748c787a626ba168c2d1134a14ee0058009001a00b4015853b0da50b460058009001a0f6c1d1894f1d9201ec016802b107a1b4c4d7876b0f4e231c16887f290c30cb41a38ea685a31e9c43082d10fe9231e006800b0012214c492486180f60c4c4bb897110da2ecc435884f82fe0eea1d1c00d00160024427895f074626cc463801b10c21cd44c588f713262f5c492c96b1c0a265247bc84300f5231e03d835b0e5e3a12430c02d00561b423f8c84313710e8e016802b19d60e8a2d4c2b10b5111060e684408b530a941f043a3801a0024005884f12be08f403d83130b52006c1d189951c0a268c3f8879f0d4a1fd43a886df05a60b5c0e5821d171a243c155484f805a00ac65a47f180f6214c31ec83d135d16a6006800b00123af429dc78b1329133e17e851f105d11c626785088847106c5fb88290a71096621f8506848b1fc41f4410f81c60c9204ec09d1301042e4bb8971003a1b8c36f84dd16562d1c20e8dab0d72077c2638d7f0a6a043c29d407b80f62604006800b001202761ca899480f701ec4c28ed3131202744d783b10b5101ee03d8ed31312261404e89af076218f44bd82f5065e00a4013832101b2231a03dc56f0216264c03d8997013a26bc3118ed3131226141d882f5065e0c04238884f06f62f6c438831f104a1e742ad8245086a1b6c211899f04b21bba238c09d135e3b4c4c4898507620bd41978bde848b262c7698989130a02744d783b1021601ec12244238ade042c4c9807b132e02744d786231da626244c283b10c7a25ec17a832f0602009c006800b001200ac2de85b306f6263c12f85190e52257c438831f0db6156a122c2450b7d0276418809c855f140c3fc409d855e0024006800b013a04e660089b4813b0024006800b1da6262403d899712de261408589930af60cbc15785a908460bd44bb897102720c8c624809d1b5a0c240588ee5060d04e608589930a320024006800b1da6262403d899712de26142bd832f055e16a42118d9b0c7a25ec17a897712e200a4013801d01b2039c18e812b0272066464a867308e22caa2d4c9850c7a25ec17a8ed313120cbc0148027064203642d4812a8847261431e897b05ea3b4c4c4832f0052009c1d68ce51c7a0f9c06c8860855f2614085899300f6265c006800b001225bc7698989065e18f44bd82f50602108c4c782af047a0dec47b8925075a084418f49259da626244c2832f05ea042c4c9807b132e15ec1fc8d631b3625dc4b8801d165635bc6a78b4700020834751831f064604e433848f78a3215ec01480270c4232547438c4a87f3079c18342af930a3b4c4c4832f05ea0abc1d68ce507c10abe4be8ed31312261419782f50216264c03d8997001a002c004896f0846263c6b18d9b07f20c8418f80e711ca0abc220c1c3060d0abe28c857b12ee25c400e8d6f0c42156c7308441055e087a472c30711c30a1c1f043f9821601ec21185bf08ce3b4c4c48985065e0bd44c98997001a002c004896f0af6263c28c8d9b12ee25c4016801d00560274073831d0272156c41c895f1cc21aa44178c9903ca3afc4cd41398af625dc4b885591b5a238461f8eab12e2007409c86a907f2060209ccea90dc502767698989130a0cbc17a810b132601ec4cb857b1ac614646cd897712e200741918c490abe186c6d68621174e31a409c8b83013a238461f83f5112a112a470c977003a19ac238cd4f06ca0c1a04ec0b10139108e4c28ed31312042c4c9807b132e0034005800912de15ec1978d9b0c7a25ec17a897712e216cc4c58245075a2d4c21180010a4a039c191855d0abe188421f88f718d1) (ReplayFast.packedGroup 6 0x24599417d80120e9209cc637076a21c208ac6230ce1044620e8415167103fe3e286ee80f71a7403d805f016a03fa085c55f09b6157202fcb751386017a07fcd43165609241448b46816b084c15486de815703842ae8175022101ee0f4805f83be2cea015c2f5107a26b200ec1e505ee0c2a006c0e30221002e39c88508013007403d800d00160024015853b12de15d43f8402b803a15bc004800d001604e2014c7db1d19009e4008696803b01ec4cf8009001a002c03d802b004e0d544b3835313120d7c4b28029131e0b444cd8cb5047a02dc0168bef016e0b444cd8977003a20b429c841d0836105407f88c117fe00bc0d08116805b07b41864029801a002c0048029132e00b44a2805f131623dc4c9843f013b148430d855a80bf0034005800900be0d6c4dc405f80120034005802d128a00ac03d802706be25941a989890052265c1b0896f0c363b5c5af402d80160024006809c80530b444cd800d0016002403d802b004e0d844b786f506aa259c1af8965047a1a7465a831312ee25c400e80291d8238a44c985ab131610fc62c86dd056638e4220821d120a24240c085231c762e1c5fa817d00cd00a6006800b001202aa013c8f7132600340058009129e0d4c4c482d1133600b4013805f132e00a429585190a76042c4b285c1034a231c4b480b50ab6333c33a40b591ee264c02f899719d601ea014c53b0012003400589b500be23dc4c983530052251404ecebb132900a6006800b001225bc4cb8989005a00a4290861b17ea25a460085b3183a259202fc00d0016002402f8945013a26d4006800b00122fe2055c60b13290276168899b001a002c004894f015607ac04e40ab801a0024005810b12ca199c4a7802b196a01ec05589a906b22472055c2d1133600340058009129e36ac20a841d0df22dd43b5869d16ee042c4b288f7132614841a98989196a25dc4b8801d170e045405586df059e02d41548c33165617cc5a340ab91ee264c168899b022a1484006800b0012253c37c869d170e0d4c4c4897712e200741098d4311aa02ac06e893d18660e8c2af80450bd226544d786db1c9e242c4d2411581c2045205ac0ab016a092c1248109048e04563178c4882170b444cd800d001600244a786f90d3a00ac65a810b00f5017e168899b001a002c004894f0df21a740158cb500f622bc4c7805f02170d8c1ab896f12ce3a240f584111b562ddc388405f91ee264c168899b0b8e199c006800b0012253c37c835313121a740158cb500f625944a6835912de1d2c12186df0f3a042c08a897b03be2dd4124876b059a0b644d2805f103a224c4ca41158c7a01ea085c2d1133632d41a98989001a002c004894f0df200ac03d894d06b225bc33385c712ca090c16788f713261a7436f874b0a322e1c624819b022a0684085863d8f7a18f2167c2d503d2092208ac8f713260b444cd800d001600244a786f906a6262465a897712e200740888115016a02ac12383e704920ad40ef8e60848f0b444cd897712e2007416a82cf048e364c6dc419b833605fc1f142438e9623dc4c9851905a2266c006800b0012253c37c869d170e0d4c4c48cb50426083c4bd8c491236066c0bf811504860f9a48dc213041e25ec28c82d1133625dc4b8801d1656398448d80ab186614e4088841d034217ea4bdc97712e200744bd474b91ee264c28c82d1133600340058009129e1be434e8b8712ee25c400e855f18b21b7407080dd0426350c59584150802246435c84bb0e96129a4a6c00d0012002c4b2894f196a24764b380b70821231e37c843f0836370a457c5ff115d1c462628415118e03fc388441185a2316c4cd435380f60024006800b06a61fc21adc59918010d4e1a989af107a01ea1a9c2d1133600340058009005601ec1a9896706b6253c0f5835d12ca25dc4b8801d123a2534437886b056a10444a285210746390c2ad897b81c203747304411801a002c004802b00f60d4c1ae896506b632d4208494d996a326248ec00d00160024015807b06a632d41ad835d12ca18b44a2841185a2266c006800b0012259c4a781eb001a002c004830d132a02dc208402b801a00240058e7f0055104675d89b4874714841d14235881e1a8435e40ff92e2007417c82f7167d00ae006800b0012262429d896f01fe00ac00d8e81129e0b444cd807b005a009c006800b001220f44218841135e264c4af87a7137a10fc727843512d2018627b849480bf0b444cd84f70a22262c20d8de6805703fc006800b001225344c7807b00c2017c0168027005620f44218841159226bc4c9895f12ce0ea428c84110f3a1ec44b587810ec61d841bf827b123a224c4cb86231b06156c5fa80d9086a25a41958495046a2054132491d801600240068ac912ce03fc4a6898f10c6205c2f484e112f612cc300899688230b444cd8cb5001a002c004853b12de1a7437a80ff005a009c01586df0dba082c21a843f04c225a44a7849503d6144464c8c29132d0e8e316855c81ff00a40158981196a003400580090de20b444cd894d131e25c400e80ff134a0e8c4be873b0e46262c4af841b0d3a1ae45bb828b03ca247405880b701722d0426084c7082211dc59f88c100852d064bb8971003a2d1c5ff88c3167e010c21c8472923b25dc4b8801d0a7214f44168d4d098e358c5ff43a38de20b444cd8971001a))))) (q (q (q (ReplayFast.packedGroup 6 0x102c49686bd03be0602620cbeb141a3004670872913d2022404380d918820cb41a88c6c98830364506872114261ca44f486f10dd6332450489b1011a0224043807d00d601a44ba806d1a42279409580a7108227bc07480e71882102c4a68493086a156c412851910d627ec3d787ad019a2cac6d8801d03013106053806b00d201b4672853913f603346d881eb188134865068d1d81c61e8a672c9b100fa25d441288290a4621ac35e87af0f5a077c5964ce197d630043758cc9141228342a8808d010e126424d8435080610c4644855b0ac2209441680d910de33844f28d1d0f453386044808700d601a4036812b0262029c0668db110820c2c4f781eb076227a41b889f29993023404486190c461a4c5024c8981160224043806b00d201b41968bfd13ca04c4099809f020a033448f82311b62098c1a389e898032fac506808d010e1c6c5c58499093627ec21a840b0a320234044855b0c32188c50286930bd214d25fcc32d02622ff44f24beb8aa226c4046808700fa25d46648c8918022fe465689f719c227ec28c8c4b0ab610d4222844717d6126420587350e5a14e44f48a131b461e9c4358871104605ec6d74cad93620234045807d12ea10fc5fa85610b26209441485250a461e743d387b10f7621bc3718a13142205ec3bf8d43195a206a5fcc6eb17f1338636a855108da1cb42158a1317d633463d38592980321942a8808d011201a403685750af615fc4fd8a0513ee30045048def0cca05dc3494cc98daa0234043806d0de21c0461489f69913188c502806900d601b43168a010112186404688b10d252fe65048c01140a188c5048c01140a15ec2a8886500da01a433186f50d3a1b54044808700fa01ac4ba884719ca27946708cc90a92029c0668db119120364098832d003a3484222843f088e2fac4fb840b08da1af40f589e906be2fe45b089ee99133004502857b0dea1a74046808b0ac2326c5f5879d0f4e102c6448a1299931a7471386bd1992076c502869d0daa21942a8808b010e07940f589e91a4210fc4fb846d0e76284c4538cc306e23342690c9b100fa25d42ad85610dc6164c41285250a460acc3dd8bb91166345e0bd8c68980330043304ce5941221942a8806900da28143318ce10a92389c08386f50d3a01ac034806d0d7a33945008ceb143133ee283867499d717841ca8dbc99cb1a744d8807d12ea215429083df074630c4417855b056a038406e81c71cc13386035806900da27ec28c855b17d6102c5f685350bd6333e2ee8a00996b188c5af4c1d8aa215d42c1857f13f627944fb8c1d196a33264f68cbd819a152265ac9f310ca01b40348089011a1a4c332808b010e0d1450c8dd30a8a029c062840b084a247c62081db03d627a4394822504bd310635e882b0615300637a884718022862614c4991cb6126a600cc1d13e61a74357808d0112021c13488930d26284c30c87a7198626f44388435087e2fac1d889f70816126435e81c31801307644b8a1898031b5435789b1011a022403e826911261a4c50987410c321e9c66189bd047a21c409c84470766019c484821c97f3316421f89f719861cec5094bf385da20625f8c76d0e9d155e4168556975f209c19180e701c60c7c0bd88230dbe10fc67a8e6111aa077c4608d788c77219c31d4b93965210ba5b7cb6f06212e261c8839300c92de618886cd16df05a414f806496db237c4b14b518c4621ac2ad84dd08952d363ad829d169a1e525a7c27b0fbe1d8a5a0c38702da0a440324b3986da0dbc02545818b022fd24b0c76d12c12cce32a81450bc114a60b680648a4f149c294417995920e5c30741538ba6172c0bc815317112b2643183990e95273e28885ab0d2126be4f78011001e004c4d644238b16108a4d4c511113e1a6a4d2c02500461b024cfc4cf05f622ca4cdc6b11c91265e73785e0932715c44c04939894a24e4477498f93ca0044009800f12c9262e17a832f063d262628085f5022926060d185f70ce525f60b480d092f71e7c5344977890e10b21d2c885074925ce5f98bf092e30b5c5a4494d87ea37324a2c7ed07d10d8e2b7832d047a119c20889e50b4e0d7c4ff836313dd04d63578301011a022c04381351072283434e86f518b2082c12f86dd03b625cc3ce8b750ed61d8c40d89c1142504d626a8087011a10d424a840b0d5e0cb4045869d0dea1ae435e876b03b602fc12f8b710416284c36f879d0fda2ca421885b3026a2792004c0091c611e460048790923b0024734491b80122de2482c009197900ee004803a91ef002468b48c780123482038c00900e122be0048ce090b300244e7406f801201ba01cc009007101ce0048072807b002401e47f180122db2307c0090c1d1e560048cc88f13002467d474b80122eba1d0c0090741182600486088e2300245b740658012019231ec009169d182e00487888a7700245a843639b360bd428c856f136201f44ba86f10e521cec5068a130d3a2e1c4e0882f0e8e14ec2228cab075a2cac42c85eb0a6a0d8c64c453b8d3a14645c38d9b05ea26c403e89750dba157c62c87ab063a08644728d8c882326c403e8975016e069400e802d022e3604461802e874b02340448c4086c739d46194361885e15321adc1690a910d6642a862d10d50d4e2d980d085a30a7c3ca42478b6604aa121c009172507a614b82f28337) (ReplayFast.packedGroup 6 0xd1465f89e50b4616e44ff89f717ae1582115c7a1076223620bac5c7011205dc04686190d2615bc4f98a1b0cce26c403e806b00d201b43c2822b13de0cec1d883e107c60b4c16b82d902ea27a447c84df0f4e237c50689510e3a18e47288907197e36c247cc3b106761abc035806900da21b44138395038a36c42208cbf1932358c47c422b93e6286c18981770f0a1d1c3578089011a1864349856f0cce26c403e806b00d201b41ca8db1068a08ac65f89e50b4616e44ff89f70c6e18d44838c1d07662cac46a8c69126a23c45c68c6d07d20b644208a0d087e1b7437286a9043931b61ee81a90fea014c02a877c983b26c403e83e107c63a841698dd0920f18d431b89b100fa21a43d783e31d423742340c89713e6286c0bb8a1300d601a4036890714121a041d983b1076a27bc6438a110f0a0e546d88345199e31b44fd8cdd020e26c403e806b00d201b4412882710aa0c241838a0103b61b4c2058c1d0ade168c2dc853513fe27dc2988ead1a5530760468089183a1a4a636c08d011201ac034806d0b5e31b4349811310d627fc42a863f1401333e11589e5197e27ec636886b104e0c2405385491cd627fc4208a0d0ade16ac65689f6997f163c05b8bcf1ad20c32115c6f10df61c4c38a86cd141a27dc4f481db197e08ac18689fb191302dc4f241778c0205da340ca1b120e2824509806b00d201b4643886f10e2284442a879d0f0a28043b18601070617843408c1d8c7e044c4ff4907912e27cc5098c1d191227bc19d83b1134e0edc4388823104e1e9c3d68321038a2834483856f136201f44ba85a30b7216bc4ff89f713f603a40738ddf186e2cac0e181809913284c60e856f0d02225c4f989b100fa0c4c42189ff19120ecc1da8ccf020e16e42d789f713f6136428c8c4b083631a429c88e91b4603aa667c9ff199e27dc4208a0d087e26f2667c9e50ade321c50885ab13f61464625855b01ba333c66ecc6d10d5333e4f983b507661abc13489b100fa01ac034897500da215450088410bba178450684b102923984664c1c1123d3226509887118db1e9c2b04c1d912e27cc3578269011a0224035806900da1a4c08989ff0c7e280442a89a71815091612286749803303c5e7c34917de02dc5e74bfd85120f825fccdd908c92fae302817692c3186430d8cce8e131c244b04b55829217923d1c23b04bd192662d89e88acf0e3c50c445d93fe192470443579176044e5f58a0d022615d42bd857f13f628144fb866106ae28243758c1d0e0e284c4498a188457022c043822b06be098a1abc71b1715044e5f5811316a90c56044808706ae04c2089cbeb141a117418a871714261c744f4811301b230044fb89b10112021c03e897501c603a407389e5026204ac05385670f46377c26c83b716591e8e22e8beb141a0c5408980d9010e022407189e50256029c38b8a13180227dc66485e906a230cc4fd4567867a159a1dbc3b70f5e21c22b3c06b00d201b417d820d038a27cc1b38db71b61136675687ad104a21aa18ac45d0de2044c06c8c0113ee2fac5068089010e01ac034806d14121bac664856713f62fe443787a3105a2ff418a80e3134e27944f9813102560d9c1b880a709b236c25fecbfd13dd1e8e5f58a0d08ba1bc450486eb199230044fb81130ace27ec5fc886f10d60ad40bd89b100fa3ab459587a318d726c44ba80e7063238025fecbeb0ac32104506445d980227dc5f58a0d02261544036856114121bac3868cc90ace27ec5fc886b0f3a2ff422e84030a892ff666480d90112021c03586ef108215144f7842f01c6269c00c89e513e608cc1b8813097f32824035806900da208c42a8853140228442a2840b085e1ae4202876b116317941c187668acf036404480870a32106c5fc4561943201ac034806d0ac21e143c58a111426321c3168623199228043008a048ac32fac506811301b21584035806900da1b2c366840b03b622c46d88bfd13f6159c620c0a706192ff604480870a3214e405380b718d522c636686cb08160364044808703f622c44fd851917f314e4053812b1a3a2792458c429123e03242b3c5491ba605da2b0c089010e2fe2089c113116227ea2abc1330262027c08241138226159c0bb411382262fac5068551199215742b08825193621bc5fe8cdd0416155c3d14bfd8112021c034832d17fa32244f28017026221040824113980227dc5f58a0d18821c5c5098113116227ec1a88544916301ac034806d0a3215741d18d83199228044588a048227102c0898ce113f614d42f48c6c99c3044c6208beb141a1c5c5098c0113ee0d44636ccc90ab90d462f481770bfe28143118c8a822701ac034806d0a3214844fd8a010226188c66485ff1409044e5f58a0d188214644fd842900d201ac036852114021b0c38b8a130e3a30044fb8c9b190e1e7450887630226385c2a48a050bd231da089c9e9014e31b44f283510082044a636c0c504fa247a620c6f1180227dc5f58a0d14121bac6648c9b0f3a38ec2b0855d18962094414852513f621bc15a8c4113d21c8c50987a114221514205842f190a2ca2620cbeb141a1bac2a289f7087628244d8807d12ea102c35e81df03022cac65287a298032fac50689b1011a021c4ba8467180228243758cc919c21bc4394872113d2284c62085610aba326c21a88290a4a148c3d684930896)) (q (ReplayFast.packedGroup 6 0xc4c04887bb0f7a1e9c509886507b61e743d88a11120e044c5fd8c030cea19cc03e897513ca09641da8bb9104a156c5fa86db13ee141c2d9873b127e27ec4f482cf1a9d09664d8807d18d2237c474894304b23692601c6f5016628144d8807d12ea068c0d2819f18d223544748bff1b4a1b6c21f89f70e7627a4167c34d059d2fee0598a05136201f46df81a5033e279463488e91b4a10fc4fb85b313f61464694491f898e130433b46498112021c035806900da04ac0988315014e0d7c3248db089f313e46dd409182ae02cc50288650d5e26c403e806b00d225d40368bfb076a0ecc6018a1518d61544311857b1936198c4358c31143220944138853140209a42ad8a110bc217740a484b1123e07044208395141a36c4730834501220c22635c99102ad21860598a0501b203dc43089e4983b1a7436f4c03906e055a600c84302ad2fee0ab80b3140a21c45e9c6231323210c4ff49719082055a4a8c5711b0523e63bc8bfe911f1a7437c8c7a82af223c5068833142a27bc0ab89e9143201ac034806d072a3b146d8488f93de28640ab89e9076208544c58c0e8dd71e846604157811a022c3758a1311f21e740ab8a150e72207c4478a18928f022c043826503a6098a0abc8f90f3a1bac50989ef016628141ed8865108e0cec0ab86230af62f6c412882710a6156c0e28a110db6241c3918a0c82af27bc3758a1311f21e7419d89ff08d220fc50687b114222864034806b00da02cc50289ef127628041d887810ec21d8c25881570bc218644d388270642036413e8395123e36c467180a482af09f40ab493b8c3a2f8a22fc40708bd241e059808d0116207c40d8781114523e63758a1311f228544f783b100d601a4357806d10da21c446c882310aa286430c8a11140209a43c085dd0bc212c40a4891f04fa0e543b18db10f8a283437a8ec303b6300c0ec48f98dd6284c4f783b110b623645088a19111e225e3c088628dd708f44f783b1016628143758897142a20d44ff862310e1225e3f483b1016628141ed88650d5e211c19d8707114e21c450c826910c61dac3f9866d07c51bae1d880b3140a219435789b100fa01ac034806d0f421eb43d787a7142228343758833107e28544ff8663067615ec1ef8bdb112e28044138c690bba17840e28b8d09620524664821e912f0ec4314819f17a52176053893a8d0314843168bf48cc310fc666463b90de18e60bd855c8bf30a241f4409f8112021c02d81330262027c06a45a386760c922d0c9b100fa25d42c0c2d312e1158619c82f50749137e41b8a1489930ebc1f144a981c218dc2ae445d907a286a115c4df1b2d05de4c8863a82eb102c36541578292247a059c0b3143103ae26884df0fe502ce046808902ee02cc4488893112e221450a868113e6186434980eb13fe168c2cb89e513f6055c504885d069e32fc60741578166224c4488a15110a02240bb808d0d021864349856f01d627fc2d189e50b3e27dc2cb89fb08363002075c08902ee02340598891142a221444986810c321a4c50d8a1300d601a4036862d140205d450489c101d627ec2d785dd096208aa075c0b3011205dc0468891142a221444986810c321a4c2b7806900d601b450d862d140205d45048a130c6a18dc44b89f30cce26c403e89750a320e546d8834502ae041c2dc8c1d13ee219c1d983b10836390c5958c690a7223a405880eb1db9055e059889713e6224450a806d00d601a444988850d02286c3168a0102ea02240bb808d0c321a4c2b78a09072a36c41a2852b0aa226c403e897513ca170c71c80b7179e119c186815702210e961d88b5882af055c35a436189621772059c177011a022433086970ade18641b08561142a0e9450d80b3065a30344f285a30b7216bc4ff89f713f61dac04480871892036409480a70846117450440b3811a02240bb86970cc212a4059856513fd12a61d28a1b06c2023404481770d2e186422ec78b0f0a284c6438a108167303c2b08a151412023404481770d2e0e9403680690aa219942e38a1b06c21dac30c86610cce11744fd85af0b5627944fb870d1c9638e42b78ddf0ed626c403e8975017e07940f687470f0206044598a13126e136425480b30612209c416886b01561ebc59540b3928e27ec03e8975014e02cc2a688cd0bf2102c264445d8ac228541d28a1b0a32023404481770d2e1864330856f0aba0d843b5815708361c345fb86c108ba02fc3c08a1282af14642b789b100fa25d44fb85b913ca037405b8bfb0a720c3400e8415022207ac0c08157118612de017811688bb14642ad855d136201f44ba88230d3a0ffc435886f0f5e1eb40bd8b2b1b0a31ac06e8d74874b20e4506845d00d201ac0368177074a2804290808d01121a5c30c86610ade12dc2dc8bf513ed12de22e806900d601b40bb83a51402148404680890d2e186425b86608ac319842d689fb0b4227fc28c85bb13ca16dc046808902ee1a5c30c89f713fe1604615436182ee218a115c08902ee023434985ab19d60d820bac08902ee023434086190d26225c4f9817513f616bc2f0859704561e142b0879d0c270e0c3b1456193ca0d3c4ff8a1b00d601b41c187630fca21044f783b101c6184a115c5dd00da232c675854c82eb1a0430c889713e6286c509817510ba284411589ef011205dc046869300d601a403683951b62) (ReplayFast.packedGroup 6 0x286c05f8a19110e0c4c180837b047a0bd41968a1501ee27cc4418a130d5e09a407289e5016628144d8807d1d8621742a4856f138216742d989ff13ee366c2818ea5048a1adc23784770876331c02142458e8e28640488a1b017e221c4f9888314261abc13480f701ca27940598a050ade16742d9812513fe27dc6cd85030fe6153420586b909f21a746004241819a15320cec27d0ec503de50a809114361bd426a40bf942a024450d80bf0de21c1c4b9819c817f286450a80f713ee01b40358069072a36c405f89e90d5e09a4431876b048103be4c889ee817f01b40358069072a36c4357826901ca2794077835f13de0bd412280bf13f616cc2a440bf8122286c036806b00d236c428280b3140a02fc50982f5136201f44ba85871ac63b0c18481ed03ca02c415381110eda1ddc3588bff1a9a14d441785eb11b50a9e0598a050b0e26c403e897501620a9c65f81111d850a9e05880b3140a26c403e89750bea14cc36086b903da07943508b3a854b358c0598a050b0e02444d8807d12ea0074016830b1ae217d42f588d117fe234c74542458122286c036806b00d236c42828ce281df024450d806d00d601a41ca8db10a0a0a9412280a700da01ac03480ef1b610a96036806b00d202cc50286af04d203944f28089010e336409980d90ade16cc2d389fb13fe312465386191402091408280a30bc10916048845c81ef02cc5028a15017e284c35782690a06218c3b580f713d209044f6839f182a27ca120c091143614140f58e4a81ef024450d86af04d2285405f88630ed6119c07289e50116021c035806900da03dc4fd82411b6214145fd8a0d0e7e1a745ba86b903b6102c132835f13de0bd442e854c848303dc4fd809114361abc13488630ed603944f2836b164a076c35d869d09a903de05f8a130d5e09a4431876b181e106c0598a050b22140c23b80c3883603944d8897517ee356421186a30d42010c0588ce6817f02fc5fd8a0c817f024450d80b3140a32e436a809114362dc4508869f0d5e09a407289e5011a021c06189f7048227ec431876b0d721aec20580bf0926126c21a89610e761b8c4f4867d042a27b44f780f70629030e0488a1b16e2284434f86af04d2218c3b586b917ee102c06189fa833b067450940e581ca28620efc3e307d20a9c16e40e583be03945098bfb141a1a740488a1b0d5e09a45b8888310c61dac12089f70dee1ae420580c28483024450d88830d5e09a4431876b16e2283412080bf0b62285437a8b74848309040488a1b11061abc13488630ed6283434e808d010e20c424d846d142a102c30886b884831abc134809114362dc4636888310c61dac506869d011a021c03686f116ea1ae405f840b17f2124a0efc6af143209a40598a0513f616240728a130122286c50c8bfb141a1a746288a15181a1bd45b88a11166e023404382a513ee09145ba86b9017e102c20a849b09261cec21a89e90dc619f44e181df048227b43938881022d0916048824514350a964fd80e51426024450d8a1917f6283434e8c51142a2fdc122c76b121506760488a1b0d5e0234045881f0f8e1e3a072ca1901ca314450a40e58122286c072834f079227ca072c395016628140488a1b0d5e09a4035806900da36c4072819d0ed6218c44389f3034a25120cec19d17f62834379869d0d72102c036806b00d236c40488a1b0d5e09a42a680a7107a03be64789ee81cb067429580b3140a2fec50685950de61a744d8807d12ea307436e8d5d01de19f45ba86b90fe61fd460181ed07ea140c27d82a5083e248449488dd167e235448b8059043a039435a82da81df02cc5028bfb141a1bcc2ca8d5d0d3a1b7460e809114361abc13489b100fa25d43b5877910c6221c71c844113e6069412285a91a2a136c0bf8e4118d2398435a88e9063a03ba0cec06b00d201b44fd84110f3a0e546d8858d17f6283437980b3140a307434e8bf70fe61fd427d82a5033916360598a050b2a02dc5e784b78d6e0c32208cc0f13f602cc5028bfb141a165434e89b100fa25d405b801d082227dc5fb841b0b1a1ddc3bc8c08882302cc5fd8a0d096e211c0488a1b0de61a74083808d010e104435c840b092620ec2e0441188ce27ec0598a0517f6165442386af0fd20234043876b0eda28443b08bed092a1d0411e8411124512de4fd80b3140a2fec2ca86af04d233044b0419d97f628340598a050b2a02dc00e89b100fa25d433e8b7503da36046c488c3033a12da660c0910f9925864ff8519086a02cc502806b00d201b44ff84650ab6101c4b04cbf99da14d2167c2cf093531b621280c298d70bd419140c38a8a030c2a64c518122320a601c6a303861aea600c9b100fa1f0e5b687c297f7024445d40d38e0e034a5dcc32301b2338c09449718166281431189b100fa25d4413882d05f20bdc5dc886b174a157445982b51a2d24fe6698db0920f0bd46804091812219262b389f282af0eac436409182ae20dc04842cf8932100c21842599cca396c24c409182ae02cc5028a15012215bc2c3857b0b2a27ec4ff89e518a203dc32440918166281450a8971141a21941ed80910f3a1ec450887a71426241c3de87bb02ae0c4c4d8807d180227fc311811317f6300c33a8259020e17142338507127a23541da84a9104a2ee212cc0b3140a30044ff8623142a25c450686f502ae))) (q (q (ReplayFast.packedGroup 6 0xe7c1be856b0256029c06a830b002a076c3d1409f8c9201b4035806901be36c44f7832f142a02cc50289fb0b0e0f6c4f4837b00fa027c644426993de286432480df018627dc0488a0910be32dc509842303b61b3413489e50b7a027c1bb89e905b220cc50686ff048109a60488a0913de108c0ed86d1081609a4036806b00d2037c6d880c313ee217c4fd80b7087616945ce89fe8877024450489ef0846076c36880c313ee01b40468087093220d44198e5a884719240488a09143201b4035806901be36c406189f710be27ec17a832f084631f44f244238122282406189f710be037c2de809f06ee27a46158091141232dc509864905b201b4035806901be36c419786ff042a0922134c0b3140a024450480c304d227da208cc410a990e7e0488a09018627dc39a808b010e01ac131894704750d8e06189f701222f0c50441138122282406189f7016628143968a1301be0c540898a11090e0b744e8407d80da01ac03480df1b6202cc50289b100fa25d429c853d105a17d42fb8b7d06150d464a8845c854b154423480c313ee02446ed8a0884d3217c4fd85710d7d09063b582dd08d61fd2077c32f18f1030e50c8241054e030c2058091141202cc5028cb7142a16440778a1b121617a42348beb187e27ea077c3950122282412080ef0ace27cc035806900da36c4134872f0e2e27a450682a513fe210c4f782a9876208544c54269812228241208cb7142a0a9c36681db04d2159c4f980911412090465b8a15068a02cc50285910c46377c4b8830684d309a44ff40ef812228241208cb7142a02cc502856713e60a9c046808b0de21c0440d8a0d0f3a24bc508885311b221ac1d8862301dd09061b182a90482159c0598a1917d6218c453883314260aa450686fd018602cc2b3824114320d8c5f58863114e2814281840b06a202cc50285790d7d0d8e0618467085a10140598a0513f616141548a1b1426140c035806900da0d8c500841114220e7c506842310b620d462285dc8847284c50c82a9048202cc2b38a15114e2f5c2348862882301ac03680c30552286c1208467085a2ca43f2839f816620cc41f8a1513fe16fc08943638c3a17ac33842a9989e20e45068a130e2602cc50285910a06030c205883b1bce27fa120ca1305ba28441548a15048220ec4ff8bd709a909061548a150482286a154c83105ba284441a82a913fd0d46237843f0d7d09060598a050ed60a9c16e8a131422140c3898d48818709044ff88bf0122282406186cb054e284c1a88a150e2602cc502850305ba28443b5879f0fe50d4612086be8553284c05982a9140909060598a050122282406186cb054e284c16e8a1104820d8c50642a9862a286a120c0c30122282436582a705ba284c50880f78dfa39e2061c09114121bc406189ff01ee2854395871914262834641843f016628142bc862319a103de05980c313fe119c0488a09108e03dc38e871714260aa4362839f142220e450d81130b7e17141a8824103aa0f263748762873f02cc50289ff06c722ec18ac623190d0aa637880f70122282438e89e90e2e284c02e86d30ed60b743cb80b3140a140c60a892281ef030c4ff86f10122282450682a9142603dc73c8a110da60b760488a090f0a286207bc0c313fe1bc450682a90122282442384670e8a08040ed82a514363194036806b00d203da154c0c313fe283421f80b3140a15e4378809114121fa439782a713d20b744f7833d054a1b4c0ed8215136225d437186e5105220ac35286a904560aa43e08e6712b90b7606189ff141a1bc422e82a5816628142bc80911412188c65640c3812228240618a130e561cbc50a89e9054a0cf460542a59172030c1528c0a859f2d742a642a5854a1922153c09114121e2c50c42a5812228245098717141a1cbc4f4821505ea07143e640c398ea02cc42387e90aa211a4061876b0ace20ec4538863143109a67618c0a84ab189c5d140c38166281428186f10fe61fec50c838f012228244f982d913d21c740618a0c822b102c2a8852b012228240598a05136201744ba81151312188c2818c87129a2844210878512421b4c12a8b3f0382081212ac091141202cc36586d30e6a09542df809e848b02dc1998308826b189c5e340e5866a0c22061c7a70f9902fe1d8898a8123024450d88310122286c6328a19181e02fc4f48ec5142902fe50c8c0f0122286c05f8a19110e27cc09a820b142a0cec06180e513ca022404382f5177104d60618a150116021c035806900da096c0ed80df01ef3b0c6d840c38122286c6328a19181e0c4c1968a1501ee024450d80bf1432221c4418a130d5e0234043830105ea0dec11e824513f6358c09a80c313ee09a43948a0d0d3a0b3c15386b9054a102c3cf8bb509250b3e34e82f50122286c05f8a19110e27cc50a80f71ac6220c50980e513ca26c4044808700fa25d43b687770ef20a944668bff014e02c409580d90646393410c87a91166110c36e4269811a021c16740c3942a02cc5028587017e024450d8a191106284c07b80e500fa25d420d850308ee030c6f28042826b0bd40488a1b017e28644438a1501ee0cb46b180b3140a161c189830106f608f44418a1301ca01f44ba89c10e8e0a9415387770ef22d1c4618043026a2f344fb41358122286c05f8a19110e27cc50a80b3140a0d8c09a42458122) (ReplayFast.packedGroup 6 0xbba47fc8ff119925460b281ba928f004c0078011137111c6239847108ed0bce1318261052a0bca4a2c5af0d6a15222d3c6450b4d24fe3e582e3103524be1b881b90259249e3dc8eca92473a8c703439d8aea33121cdc39d07361b0248ec1690d81246e06586c0920b1784481c1430d810d3e1a781a507c523de47b8a230676288247bc34f067e29ca479c69b1c8e1a421a5c2d9069509e613c8010846308c4111874491db203c34a48e9871a23761c586c087330e643c848db853e1e6a469c19b15a922e644188b882f3224c0bc47bf90da2ea43df420d866e0bec10681c491930e5c36048c78f921f2c007470f8e1e29243818aec8e1f1bd43878a4a8a532bd43878a5280b7016c29448bf80b62ce245dc05b168105e602d81789173016c56448af80b62de23c8c05b0f21229e02d891c9137016c48d488780b62412440c05b11ed218602d88c690bf016c457401180b60042007c05b001d004e02d80128fe3016c3f8460f80b6183a3cac05b0f291e2602d878890bb016c464474b80b61d2a1d0c05b0741182602d86088e23016c388404b80b6012a023c05b008d18f602d863c8a77016c29d485b8a3a147c44a48478e421f3c22b86ee901b1a7437a86b88fff0d7c5b2406580b6181c03247cd8afe23b2103c29b040d1e8e02d80131b4d1e3e02d820116de3942393cb0f07622a5a385c5bf10560c8a384c5150d311bfe02d8b888d8b238c479460b80b6182c3b146c180b601920cdc05b0335009e3ff80268d7f016c0098da88d6f15242a685ab085d1ad602d860d00c9044641381108d6315e45fa46ab876221c2351c8250c46311a337cb150c93215456e4611867632aa0bec05b02f9170602d842b0d961b444f0829d00c916fe10a87050dc5002e1b9889b001509fe00c84ad04fd169e02d80650c0604f42f045a583ea346a2d0c695101a1a4a2cec69d17ed16360b181ba8b1309d43b145858f6229a21cfc73b073d15ae10a821903dd159e06380a48ac71cec410453384163072121c05b048514c60c880a484b3096402d8257009514b627085128a0b062c0c883868847108c2f344f98536346a271c4e9124d137e31b886f02f6158a26ac05b0962050c0a48065169a01c2243c7b1111d11b621f86f7177d11ae39b85b709210d061978341147911a6031861688bf13a420384b288bb1bdc3798aaa8013016c007800888871a74221445994d625ec53344438dba1be43798a4e88772fb42f385dd0847058430b43f983ca0c1a1eec519105d0efe2b88c4c874b016c0088013001e26521cfc04904c500ee163805b00750d8e37c89d486af0d245f7435186720e9218ac775195d0b7602d815d00c90446415899e8047008c08842cf8e0631ea153c0351cc10a960198d42834f02040d34269933a351a124c69f17e109061a083f882531c2c6fc41158df2270a089c8570d5503f63528c2c81bf1a7c38440c38f622362059c5751865027e42a8e2c812300d471f408d89d2117a045c0a301f9022624b84e30935021e02d8011001e004c4af407d80b600440078013136501b606280a480d7016c5db403b802200ea02ecac3162a254456a405b8c920f6c06f80c313ee0244504805b0de21cc439a872d0e3628544f48d251426283416c824100ba27bc10a824903b61b4c205842b090e027a034c0190409017622e80b30c92024450480c313ee016c3988a150de21cb4509871b141a1cd44f482d900da01ac1ed824110ca229c3f28a1910c6044c234405b8c9201b4035806901be36c402d805d068a137a02ec05d142a20dc02d405d80b602cc502805d13f60a941b189ff054e0b741678a1280bb02cc502864900da01ac03480df1b62211c18a805b062628640618089010e01742c3826906ae209c41682f90116284c18680a7016e279404689ff06a204a41af89e9040a1c5416c824f04920fa41f0801f0b52067c03e88c10a6a240c08a83be86a302cc50280d906a10236324806d00d601a406f8db1018627dc044808710c2169c095408b80b628640598a05011a022c15388211036220c3ce8a1b17a621aa1abc06d00d601a406f8db1062a0c1a134c05b0122282436682dd14220a9c50980b3140a210c13489fe862b016c42189ff012228240ed80b3140a1b341538a1300b60b74167ca1104d30c5422e407d838214b4036806b00d2037c6d880b1062619240598a05136225d40cf866b0ab614c4473884103021114506405b8c920f6c036806b00d2037c6d880c313ee024450480b3140a022c044808713de0cbc17a8269142a016c2b782cf13f6358c03e85a713fe14646cd8357081614e463780a70bea0e7c366876b054e0b745098a11062a286c211866b0cde312c06c812906f6097c105898b07ba1fec37d84d4884719240598a05192a16841f4439f80da01ac03480df127d0d5e036806b00d2037c6d889ef0c920cbc17a80911412334c36842cf8c9201b4035806901be36c44f7832f05ea286406189f7012228242158beb059e1b4203ec64907b6037c134837d13ca01b403580691b6227bc197805b0ade0bd40488a090116021c05b8c7d03b61b44132840b00fa27a202dc269142a030c4fb808d010e126402d845906ae27fa02dc2690122282406189f717160234043849b0816027c4f7864900da01ac03480df1b620cbc24c82f507b6022c044805b1cb6)) (q (ReplayFast.packedGroup 6 0x1c7464485170ad20e2c01b456980f22ed40388149014a15a4617451796de284c58a448993da0d2c00481330792102c21787290c0a01941d58c8913e62b7a1e4c72f0e7610ba099c13313da0d2c194c38b00c904ce099800913da0d2c03285ff06520f242158745107e0d3c23083d9031b06540c6446180f201d45da8663185e01c21e4c9ed06960194302813308161d044f7834f84ea0f22194c329085621043a2413393da0d2c032838b02650c9e57c8a4d13f62a02139ca8914e20bd45b8413393da0d2c302854302661c5c21585ff0012019430389770bd2102c37888a308c200dc4228579009a0eac1e881bd064e2ac4244827504e61d9c3b184af118e251c1a7807c891315e457b8c210186285201bc843006e39f41ec446180f22f3c4b9413393da0d2c032838b0265022e045856c826727b421787210906122423d80090696019430285430c0e17fc4bb85e9114625cc01b884507560f440de8327026609d413987670ec612bc463894700fa25c41a7ce45131e32d44b74133961e2c5201bc84307b206440ca856c801327b41a580650c0a150c30385ff12ee0eac1ea83c707ae06f4646842b02661c743978517107611845088273192a003c03e8e45001225bc01b834e82670f4c4f6897706960f5c646842b009a17fc1e38607037a150c37f837b026620ec30283d3195b0eac5f84c8d93da0d2c2ff83c70c0e0f5c0de80650c0a150c4bb840b085e122437f8c8c992b195c3ee8d02991b0f5c1e383d507561bc46468c950e5232ac13a82730ec61f74007807d1c8a00244b7834f82560d3a655c8d71799325641c8740991b1c8439d8a1a98cb09d430bc7c70ec50d2e4f6840b086210b438d87350e5a0d2c30b86030d823194644c2c104ea1d8c3b384af0fc9319630085e916760eac4218b1118ca320e6278ad498f30e142f34c458322002243ec19b1a25185e63e8d12869727b4218842d0e5a1cd438d848912ee102c41d8c830696180c62286c086970f1c43e819b07a631e41bd8b1707ae0f1c1e983d50bd20eac30b814302ce179c2ab84af1716003c4a389b50a320d2a641c3d3167631f61cb8608989f146462749778a7e25da43ec5d510fa1d821a7c34f131d2d5e19e8b5698f305b40be861698eb180c3604c6d9586146456a4c65957a2b140618aba96bb2d745354c5183b201c255fc58f0aea28a21a5c535157e2adc5218a2706962a32627c5750a693106279801284e709cc6878010976f02940374a2b9a4a28ac54c4973859225ca5d7cae90af62b520c6c077031a232c2f349f78c320eac5c449ed93ee2ebc5db82c1033631042148b9d13da30044ca4c4584ea21ec3b14c41975e2edc16089f7188206546008c45084e2652622cc41032a2ebc1608c0d0ec213cc1d24c41975e27dc1b08b5b13292ede0cd8c41173a27b45db8c01175e27dc6228425132931166f485e5070a1d9a620cbaf17da0dfc3b34c2d8e6e1c943f24c2b8c3221ba5fccb5b17f21772600c00f09d62d52558cab114aa2c0456b8c01147130865548a4d15f22b3c6008a32982b2c1c5438aff1a7a294a607c57f0aea2a72605cc0b15893036202842c98172ac42b98ad698132ac456b8c4d1601300621f8dc2864f04ac193813297f7228c40e873e97f3232c20280728b0b16145334bf1950e29bc56a8907146d2fae21f8bbe97cf2c1c5e9c7b115fd2f3e241851295ef21bc4128b4b10a62aa457c86b1159d2a5e57b8b090d3e2a5a591cb23150a0cbc54c4b2396362c8a5e6caf5160e37dc5864bb99552162c55e49f793ee2e740088bb785822eba5dac6c705892ebe1c089c297472abc5838aff15aa2f5c5864b9d832a06342f04b7d96fa2bd2162c2c5172709dc0ec4b8b87aa0f5c0084b8996de2e164378b1496fb2c1c3b68b0c96f32bb40618aee942721bc4368a130f4e2852160c2c905821d8a5b8ca55162629c41a38a5516022d5c5444b6f964a2c5256fcadf16252c7e0ca818d0bbd15e658f8aad15a615e45734b6595ae2c046108ab096bb299c52f8a6901ee296a5a6c1d9107a08e206ac12f0262058c06a4b41957a1a9455d4b3b96222c345838a53150e2bfc3cf86a5059d178e32b85e2967310fc07e4b2590a62c1a587cb0701862bfa56fcb0501862bf2568caef0f622bb2564c8890d212a5e54b8a709557292c6468aec952f29546468af6949f228c40e4a3d8e662832508caaf14222c3250dcaf515fe294c3f18a6e94332c5456a862315d128165028aca942b2b843118acc94272c3c568862315c9284656a8b0701ee2bfa506c8370472076246bc8d715de1a945764a099d26218a502c62315bd280634f86bc93df2c344f78b1093ff2b4c5658ad1116a2b3a4fdc2f516ad27de1c0899693e72c344f7cb07116a2bd24f6c3810bc1244648880ba93d3225418f418b858a0f62051c18b014604124f2c6f51839275610987b50dbd25c6008897093a3085460e84dd104e2ebc191831f19ea11240bd8b849387265c46585e49383338c2a647918c0a218c3c2879102be05a44d9c9970bca232c2a649b1903a205c15b828d0e5e0bba4cfc789172526462888be69313148430d857b0ab525ee0f28b3e81a3152c4f080d092eb0f3c00846478d36191c28a40d782d2035a4b9c2bb103925c6007801312d925862798195059200420d0c1a11b1d257640f88170532) (q (ReplayFast.packedGroup 6 0x240cd88b19162176c676838704ea09ec3608169132a28246004a4f82d20292504c19301491f8e32c8149082e30021a7c483069e17742f0890512de12bc3f183c904ea051c5ad829b18a2051c5a783a48fc7282437f8483120a17840a385dd095e0d3c004840b16b60a6c3f188611a3600423f1c96712aa257c3f1894e9413120c2ee84af0bc2051c48282750ec600ec363896f16b627de66889948907120c5278d570bca050c464448393ee0f242418a090dfe293c1a786f1162a2dbc30c840b1555293e4fb834f090633ac50486ff08161bc421789050e760e5c14d8b6f162a2aac527820b19a12aae46b8ad114f31d1435e4a4f91ae2c5458788690dbe2aac53349f79412293c6ab85e502862324581448399d628240048cc1028e29e4241873b1bd22cbc00887d504ee088417182ca890729e46758a09069e1bfc3a1848313ee242c660814308c21f5439283a916030b7c43a881c8e4b1f54445872493ef241414d89f694f333ac504834f0e8233040a38a4f0cae004411081430d8207cc6684a4f881624141cb89ee9413066c1a786c719d6282439789f70e5a1bc45808d570bca370448182970716334c4228a7909ca13cc3208a4e99a7334c3288bcf11463392683c61916de2c2458a4b018bba24144658cd100f2082c11c884316022c1c60f8afe93ef27dc68386570c8621d4686cbcf19c9341e2ee8905119609c403c8b4c941333ac363834f1a0e34345048397120a190431f864514f2211268ec9051aae240c2f242318de23344105823107162dbc58a856910da29fc5cf8d1795020ec454a4d0d96de1b1c68686191a2b2c54687c56910d5343637885e102861b04668820b162a15a457f8b9f160d341e67586c7069e1bfc660883d028e341c2ee865710ea2e4c008886304422cea683ccc1028620ec41e81c10d8e1abc20586f111961b0403c84cb050209c46688b4d041608f439a83970716303453a8b1112ee2d7463582f51d860c24018831f03e2029c0bd88fb0a9215bc71288d5075a0ad45498b9f152933ae1a78bf90c32355c5aa895f12d633ac683896d0fd71ec43f54d0791722652675cbf91aae2d544b5834f12be1864675801b12da1e7c3f54ceb99822ede0a4814311922652558c147070d2a0e3908723156125be1cb89048dd30d6c360434f92de00241a786e910c10d3e0cd896f0052341c004834f1506176c1c382910d8205a41d28193176d2a0e5aa8994869f25bc1a7890492df2a0c675896e99c714947154a018e8a280261acb0515de29a45268ec5150125be54189c3029225bc4e181430d820a6c3768cd092df102c4b7422f972608bc008496f92de255400d88b512d52a0e36387171386051c0a481430d8220e43768cd1072e01cc5fc861916de1bb45c98ce3003630d44b547458e8a294a393c7271505340e44f8d0c94ff2a4c1d88a7e9a032c5c3f048dd82862372676c27d070d2de653e8a9107622de2675c721085d2ce658a8aff15aa2c1c59c8aae99cf335457f4ad195a221aa672c0111726346c15c881c94f300441168b92890f2b345228acf090e29e25c9cb930021338e4b68b9312e12b263218ac898e731cc0398ce18ec231043f24a7594ea2a12579c07915e5337657f8af5161a294c54387a7111d0c4614d8310981330245624311909a0c4264bcc4116a6325a3f0caff15aa2c3457487e1155d320e6418ac299a718fc2ee481390260fc2427c4db109d2d962d78cbc96132f9c4354b0196122c043528b6499a30a440ec4ccf9aee2b12666c0cb12892d4e2578b5284f309e462849a3895e268a664c6690ff1331e25786410bb931463b1803b18a21f92660c5e10bca195c4654cb9808e0df412d42898ff20a243f94abf957e2b4c560857714692afe55f8ab30b06289a4fbc65900ee3abc2f088cb0f8e27da53aca75150629fc5408bd714f132de3e3887e996b10fc2df4caf9a5e280a64ac8cb15f6195c43f48ff91fe07ba646c53902b214d2620c76105861d9a615c33506922882072ca7d01ca2992602cad5158629bc6028a36976b07cc0ec4b71848e04bc1b881bc828b05140374b03881627ba57dc4ed11952bde322864100212b7e13c876293ef04f40a289f70d812ac66f487430f8a1d824fbcd6700dd27b656a8aff17ea2aba4bbcb1b1646295a2aac555105d1d160f58a6e8e4b0b9440e44618cae0e1632c83a4869717fc218418d95ea2abc57f8b1115aa10fc62c400993da00240c6840506960e14213872b0e3220c428b84608ad315a43d387a115f115a657d87b11605145e1cb8489906a2842230c3ab0c121b045b781430bce30ac58a4385831a0d2c202800913da0e14302883107562e241c086190bcd0e160c6834b001227b420584330e6e1c94378805b072e32aa0c6c00913da00dc0c683850d8e1c646e78065106232221c2c18d13da002401b847b086210bc302806509061c9464483d507ae32541d2418d93da00241c286c71b9e01940c68831106e11841c583d888c300244f683850d8e373c41885430bfe15a4230438593da002401b840b0de210c421786050e4a32aa01bc72b0e6e10ba004c009006e0d2e202876705822ca41c285e7032a310201bc9ed18fa00240c68405006e27dc1ea8657002504ce13a8766806f0e042f3400993da0eac4bb834b0bfe150c3028065001204cc1e484890856) (ReplayFast.packedGroup 6 0x1f24e3c9ef12ca271c3b385db074a06541c34a8180122a02502c19114092a06369829b120a0a6c02d4a79801e1e8a1c9c6d304060e4c3604a2b80b62412502c16b0149280628c87cc93ef31d448243c990da208c1e449ef8f963a324d6ca6f1d862a1a4bcc14712db344c2f04965895e1f243b0484991d22a4a408c5ff0a89203e4088aff10d61ec4217472796de2c22384cb150e5a1c2439347e18a8a153406685c48e4f1bc459c470990861cbc3788c148ddb0a6c03246c7895601ca2cdc4ab00251396393858709c914fe10186c088f72bfc5298b1115362a1c537834d13f510ce14d83a8845f0cf44fd4009831a20cc0c68839001100de00981470bcd002601b8c7d006e0024219806512f210cc01b822f00ca102c23d813313dd11ee219818d006e08bc41f85ff0dfe102c3788a830e462c5442088e916de11ec5008b0688f728142cd422f806e0024219806512f200dc219818d08520194363822f0bce052437689f68867063401b85e9081620fc506418d806e31f40c642378faa21fa0c6c037031a08dc5f6822f0876180c360813311ae10cc20586f1179a1cec23d4517909621243844237846e20c401b8c7d046e063401b840b107617a4506448989122b3a11bc237031a08bc01b853f0e6230342f381610d8204cc28b453f806e31f401b805b001200dc11b853f14f206342f4840b141a1cd44218b3a8a7f063401b85e9081628340c68c0d046e04cc474884316de2c545868a9b15fe3adc5434237831a08bc01b80090e561cbc396853f181a10b400c8403107a22ec3f0823702c2051c00986c10faa0b7c67e453f831a08bc01b872d181a179c0b086c1072e063401b872d181a08bc2f381610d8204cc39786f10a7e210c60a8b148a7f063401b85e908162832244cb05189e2af20c6c037031a14fc302800908161bc4540418d831a00dc29f860500ca00243988a79091114fe0c680370e561ce4302840b08f71bfc50d418d806e1814004840b0de214fc0c68a8087932b545578bd515fd08c63e38b28831b00241178231006e14fc23d83c9080a1f8403284250e860ba441d85e70c0a051c00987d504de0b2c105818c8fc31f4c43f880f09e90f2601b83c90a7f08c401b85ff0c0a102c378842b107615e43f080370c0a10a437f842b0bfe0024118853f107615e436380650a86181c20586f10e5e20f445d804d014605242ec8147026623a40de812b1456259413881d90416308456a8aaf15fe10fc35286e292cb253c4d689b912d2257c4b28215087e038c3854231806e1814004840b0de225b41188a81950232aa118c96d006e17fc30280650a7e08bc004840b0de21b1c215842914f208c47298149152e15e43f04a7992f204ca4b6c0370c0a01944b6884314f2101409988e9162a2a6c57f8b0717ba2a1a53cc03714f20f26302840b0dfe0f2450d4a7992da00dc2ff860500ca14fc11780090d8e1cbc214884314f2179c0a48147152e09c40ec88e90472228c03c8d0c952f00f401c856c94f3176445d496d806e181403286f112da109459c8405026525b601b860512da17fc004840b0de21bfc1e48a8111ae2c545b78aab14f22812540c06504ea2a024b6c0370c0a0024378842b12da2ce4540c0650ece25e62ec8e5292db181421485ff00ca09c413a8b6f117605244af89b912d625e44b6862319a928f67298064941b320c58846e184e20e1a117c0370012089e2eb88ba806f00dc00c8405044e0d3c370822f17f11b864248862845f089c4188037080a1b841a782270c3220cc117471f99ba2c52370c2270dc200dc2028227106e20c41a788e9162a1c7c30c8b2510d62f4c38c45778ae615dc5124227806e089c00c836117f123b6476869290232bf45568ac1137e2b4a393ca9d0b222ada113c037080a17940a188c9044d120e429886b10de1ec453f4227806e10141a785e50286370411386570ca6190c0098bcf09062c0c01b84050bca050c11386431b82195c0098bcf0faa2c0436044838816109c21486c1090620e43788d0089071f545804227806e10141a785e5044e120c0a188410d822c545b78619071621bc38c8c870e4d120e1138037080a0d3c30c822e844f00dc202834f0012089c6838811100a10142f283831b8223a445186410906004a504ca8507622a622cdca91134e29f2272c58b154510be5548abd15f22b3c5dc8c4c844f089c01b84051b8217940a18009085e004c3e883830d820a5c241c6ed059510be27282970d81089e37f8037080a0d3c2178b6f0c32102c3788483044e00dc20285e51b820d3c21781430c321d0c2cd866311d2210c504459b89ca0ba436044e589ca13cc40e4227806e10146e0834f085e2dbc30c840b0de21904009822709071cec5558a96844f00dc202834f16de17940a180090e86120c58a822711d22822113c2e3044e166c1654a09962a2dbc5c4886b14fe1ec438cca95134e2a02241c26f0d8110be38b8d06869f37045a98c41002509e66058c08806f0d3c01b82790bba17845fc890511960e0c419829b00f228f4217873d141909e601b8d570bca050c464834f10620d3c01b88330c32120c117cb6f1a2900de1a78a0916b617742f08905028e0e0c14d8831006e12bc38c822f04f11c6601b84af00e21c643b14ad182d2395238cc7e5185a1c646f44483806e0d3e1a784831413)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bfa05ac19b01691afe00786be93330d3418342ef852e0bba05ac15715ea02d45294925927a141a48fccaf13f2161c501489395360e6c53740b5841e1bc450b80b5112523664748a8c912723a454d40b58fd202d4561484f8dfe29ba05ac69d00662e3c3a386ff016a29ba251c619094520460d28595123e19dc25e880c8f7328643dbc843150d1dce561841d141a1d3e26386b88c13020c04083e8806700d401986e28aa727ac1a38d7289470e5c208c60912090e862d58810872b1bc42058c85031909a65a38d651655083e107826902fa2c1a107c269041e0e5457f42ff89ae3ad2107c85304d2055c46b874308ce1bc43d88411041e21ac4f389b714a60e8451f82138f62214c4f280fd01862f7426d83b302fe019c6348909170608741fe81cd105d083e3d8885311ae119c109834d05fe0e8443589f10602083a17fc7eb142e0c0446b8467041f171c60f820f01f9084e3d888530602171c4f2886b01fa154c1d084a3041f030c0bf84db041e085410980330f620bfa2a9c0c301fa1ec44f2820f042a084c429886b0602171c50b817f09b600cc17fc853012231a44868b8307fa20bc17f805704da356a1fec4db0aa60ff422444a38102020c1f489f085ff246448682fe882309a41ca815715e909a60ab88d70fd21bc44278269141e275c4d08aef15f229a45268e8903d60d1c3b5800908222af405a838f152902d60f583470d7a105474484c5016a128c3dd8773076a2ff43a7877b104e25646b188d08ee70d1c46a89530ef6014c74882f900f51d3e5fe877b12a6224c46a44a383d60d1c35e8415016a32646f586dd0dbe21ac43684db02fe02441528d7f124909a60ab884f11ae1d0c37884a31496299c5768e8903d60d1c3b587750ee600242088abb071e299c525834715da07ac13444118c0a1042134ca93133a274c50588530e9e1edc134886f076a34c405c830c84d31edc3dc899d13a6282c42985c710d2224c69882690aea3a82449c98507c51d3e549885310d623640bf83b30e9e05e450a47598306056c0dd474f8c32171c2a882690c4e2b8430088930a22167c3484269933a274c5058e1504d2363417b8d628947213c12187b110a6213c0ab87430de221ac30c84a30c0a221c2f08809001215142a685b31b79128e60f80c305621ec4429886b01fa136c0198d2511ae171c4cc8b8f148627ac51d8a5d012234f46f58b37121a24646bf882f05ff0bfc00184a30e9e1d643ba82aa94870ac40bf84db00660c5458789e7147e290c46a806707622cdc5ff89090172007410e4b0f862a0ac426d88531ae63a240f58b389333214c46b8b7910862662427c1570de22dbc58783db13be285c57f8af5160e294c5f3886b13ca084c10a884f01f92ae6494841e940f17fc4e7484f909e030a4ccc7b11332281c5248a6515722b2c1ee85190aea21ac17c8ba50c6e307c07e844505492c3e5b7815711ae1bc42e38b0f142e2bfc57a8b071536294c6738be714de307c07e874507660c5474484db1673024435e8773121a24641fa82ab09462d9a1cccb950a2216ac2ff89cf11da20240c1815b001206ec249811d0a8d09ce064854c82af09cc1cc8156964f19142f04a138c7e167c2b6480f8b662c9a078c0f10071198635386dc82c305842f345158afe10fc65986608793237c4a183c888e7084c6ea43c988e611d425e8508864f1b0c0c642738de2055c3b58273064e229c37f880f11d20f2439a8b1515fe294c54d8e7b16190f26474884302da2c4458a88a115fe2abc5868ad50f4e15fc21f83c90b26186443381430bbe1d6c3ae84af02ca1e5428a86970756284a407c157064e1e1c139880f0e6a23a458a8a8708f60ec454d480f8de223a458a876b101e282430c890494132c3457f8a8715361e9c355480f98ea2c5457f8aaf161a2ba43d38c12864f055c139829f0f2d09ce0ab86c30efe1cbc396878d0fe223a450286ff0c3209cc421805b02d215345b7880f162909ce1398a09064e2c52504ca0916252cbe03285e084e72c3c1394a05828605b42f04975896a2d523d1c143075110be2178aff145628122f1cc0116b50e4e37f80090da60e4c397815703aa0a6c2f1888b0866050c43b83868bc7081400a81d50f460f541e983c7070208bc17785e30fa6138440e47a383a60e1c0a1814708661e8c008865712e91e8e3ea82e5059508be1d583d507ae08ba363c6c7165d08be4d780870f461afc1178db0960714647314a2b955e10fc56a4a0595fe294c5578a87138f1a942df49758fa621fa1c9c0090da625d414d839292eb0a6c63a448387a225d20abc19b02ad0c9e69284831a2e0c9a458c3870596051c0084327864e29a21c9c0651a25055e0ab8393138e268c45882c1032a0e92458c9a319c212c42ea88b0938f00241c981570da628144e381f9145528160a48aa316b6179c64482c1095e1b04502800e938f00242b4807300e21f943b18275145515a625884090ec213c46704157962a1bfc0ab445188a210220abc3930ad22dbc5818157138d2c0e5b786191a1d271e4e38903160322ec2f04aab960e324c58649c7938e00240ff86d2954705245ad8e53152f0194540cc751a25271e1c989c70ad22dbc0ab49c7938e0a6c0ea838702be1b02227c44f00e5271e00486d28e131a5c245869487272a04384872f00120e4c4e34a838736) (ReplayFast.packedGroup 6 0x161c313862911aa11441698cc8816b2c343d389e515d2285c4ef869d08ce21ac5c882550c52286410983ab07620ecc0338b071546242405a89950382087201ecaff007a186457a8b0d15362ba43d38cc3141221c410583550756106419580d900b900f657a86f10d3a2b0c5868a9b15d21e9c1ca89bd1986082c23a805d14320364504887106aa00f223ac20b161a1e9c6ae8587142e277c4d584670aa21064438886d178a18a44128b25016a11442f48b5b120a26540fe827503b1114629b8535082a112449689311256237c16982170fea06043bc80af17fd10661d887b687d700740ab873f07d62bfc57a869d072a0e821f5c01d02ae2c443a086f107d6186431f86410c8a2bfc2288af50d3a2b0c56a8b8f0066083c20c8827161a1e9c7058a9b0ee629bc1d28139068a0a847488d63169111465888af515862b545048c4b06aa03645868cc3074a082c1e7832a883321ac3d38b0c87d72bfc0ab8af50dfe00740ab8b110e7e1bc434e8ac307d62d6c20c8ad5171e00cc2288827161a2c943d38e0b137a330c1b08a9b0ee629bc222820b132a0d140e0827d03b23a446b181db1bf5114634e8033171e14644178b0d142e2a6c53787a7137a390c17c886d10d611140c083b3012110663788157003a1cfc1f588a11622167c348847f1086284c4bb80d9153629bc6088a8687d71a7458885e918ea0a041f58ad50aea313c012841d082a02cc019820f161a1e9c7058cc3153629bc09c8d6d01722ffc59f821711a90fae58885510d3a199c2e3803307d6209c58689bd153629bc21a83451086284c5048a8701b2219c19043eb961a285c3d389bd198621b44e9886a87931ecc5b042dd8b6632f200ec19b003a2c52155c605112e218c3a5885d02be26ca142c0131c890636297882e82130aac60c4085918626da00ec19b003a0a14393403d87560caa00ecb1102ae2bd400e86ff0b3a1144142803d0e761bc457f8ae90d3a16441ca8085021220944f6818d05ba26544308ced0ffa051c4e7418d8b3a00745748591050a1bc401e873b08a21bfc57f869d072a0214084882513da209c53783ab10e21e740c683eb132a2d6c5998c01079e0f0c4bb8a9b11463a441e443eb84fa2dac4408763095e018c3b5808316ea19540ed806b17250f261d58a1713be26ac047814916b62ccc5cd8c010a260f3c4b98a870ed61e244c5880d1806053420c8e36831b2ba439d81570bd20194338878305d213dc40e83eb17f50426435886f0f3a0eac430899502922a8c16e8e5315e601942f188e90326159c1d44085896214740a186070bc900762ce8451050a055c01e86ff0e7617fc0c681090de22bfc042801d104a27b2084c5ff0b2e1512042c5ff0ade151200eca6f142e277c4d585ff0cce1fa4435886f178e1ef42a2856f0b2e16bc4748ad5146e2a6c21f8b6306920ed42ad83c9013631a46ef8109003a22ca03fc08500fe27f421f8474831b06346f48e5f0f11167601e873b155d11465888157007a1bfc57f8af50e8e1cec11e87e90de21a744d589df142e2abc561859d14de162c20d8c3703da079422884c70ef6254c4ac8d4d12ad279e1828538850b0a1458849d78722020a23dcc1d056221b2142c15715ea11ec5b7815711ae00f439d86f10b8e285c57f8b07155e2f9c60f80fd01860ac426d80910872243448c8c1905561dd414286ba93a70ac426d817f1c29273e4b2855292af3234468451d8962102461e885e88a326ac4ef8aff155e2b0c537869d0b16106c61b853503ca147c28e88b31a9a32fc4ab88c10a7a1dec05b8450936f010c23b48c789620a4a23dc61902ae00f439d847b0ed61e0c041880595ea167657f8aaf0b3a2b0a299cc7502ca1a5a23dc15708f62bd2298c16b0d8111ee01e873b08f614cc57f8619010609d4402861901060e4417488c9132a052455185e707160a6c25788a30a2620744b988c70a620f44062823b197114ce30c88c90bfe2e546638b5b028e154c4ca447b8de200f430c847b0a66266668989048a632a8c298800e919312c44b289ef006d14ce234836116b62bfc13a89951ace2ed43ce853288f72bfc30c803d0e761bc437f89f70d3a186413a8b3d11d211ec5ad8995100b07cc6b381d90f3a082c4f2455393de004223dc5e9050208f44d589df142e2abc5618a9b14de162c61b841b068a079429a882d1a9a32fc6b1835711822ffc228c043098211da01ec19b00790b760a48aa317360e1c32a827b001d00f601e8b10841f1eec22386dc807b066c0ab803d15e902d62588450807b083c05a803d0c0a1e04004854d02d2232201ec1570e86083c05a87e9007a0b743c1880910161e24032855315fe055c378838d08f5154e2d581650d350b7657f86f102ae083c05a803d05ba1fa4474847b94a611ec34e852b0dfe349443587bb0f7a154c0198a9b10de1a743a383b51656238c49a8ae914de1d147448dab1332131417c877b00a60b540168c25017905660ac830c88f7209c5298a9b0dfe29bc3a2899885bb00240ab83a10e85060e16e854881070194482403d91d200f454d40818102020c1f3403d82ae1d0c10780b50c3200f40c1839987621ee20c1c20f016a1bfc0ab87430c3200f450c884308f500f62d585ff172a273c4768cc706c22024402889f02b6060c004839903762b7c2a380c5007902d605a899d8336)) (q (ReplayFast.packedGroup 6 0xf2e00b83cb0bcd159e57a8aaf15aa2fac2a9cb0d0f4e2c52015c02b146d14ce2ff851d8b5a151223fce1b0d211146007847e885f226439b8739009a0dd40dc85bb02621a642ab8191102510663028886804702e401143eb81ce0c821e5c4ed09690efe261874e8727299434e8a66870b1f7468543638d4a32a2121c44516c108be0c38191026105860248c5280572b0c56a8c5d14dd007600e802b0e5a090c57e8aad02c21864329864307262b4c2bc8c4d1581058600e802b070a090c397883d06c6058411783850f8e1dfc1df416180561cb41218aad15fa007441d8ad3087e20f4542872f14a205844e38b04877f2d3c464876314f209f416943958faa0f2c43f424380561cbc396801d070a0e5430c86570cb2194c3218393048620f421742438e5a1dfc12185530026251c722800f010e26d41df8968872700743218653070a1cb419383930f1a1fc403289e10a9a032c2e24363803a0d8c1c2c78b070908be1c987fd185e21fc37f822e872b00ac1c98a050fe10d8e404839285a70f5c551806e85271e343f88143165d00ae00e852f0055090e4f787890286105a015c02b16210586257824302c22cc20abc4af02ad090e3c4896480570fac015838f15e900ae169801d07d620ec01588d706c6190c12183c705261cec29942938c86222c28e85e91a06201c287829310fe17741e5845086c70fac1c783eb003a0f1c16986f1083220ec01588d7160e2b541ca874308ce14cc30c891f1356277c57f8ac315d2294c28c8c49022a27545c3855b107a1114543833d13a203a41b182fb1b1914ce44586f115fe159c529439595aa0f1c44586f10e762ec457f8aaf189a33e464842d3803a0fac44582ab15ea00741f5888b10761bc41698643172a281c1e3814710fe1f4c23a42d387d600741e385330e86222c155802b11ae1bc41ca8aff14a6159c32b8659074a1624169876b07123a245374567907a21fc543879d18f514ce299801d07d6222c155883b0056235c378873b0af201fc1e389ab15fe2abc56a8c91087e1e743d986e310fe20f430c8a8716c6377c5b04533805600741f5888b05562c1a244cac30aea2b5203fca0b00fe27d21f5c6ff07d511fe008801312a90fae00e883b0056235c37883eb0e7611fc583883d0acd11fe297801c87d711fc00e883b0056235c37885c707d6199c24485e30a662bd22f1c601117114ce557851d1356285c561880515aa1dcc2c5841b0a321dd464680588913235c5778af914d2283c4d08abd17722aa45678c370836146421f81ed09123234491805887d700741f5852f98fa22e21f5c6f108fe007441d802b11ae2c1c1f58ad488ff1bc423f873b003a14bc155802b0a6511fe378801d0a5e0aac41d802b11ae2c1c57a8a9b14de0d1441e847e8b3b0bd44e041158eea04522c4c5d7147914be37f852f0e760074441802b0de214ce41e8c3510762bd446b8d250a65159e6928af50a672bfc5378ad5150e294c17a8c7b1d121d241b1452f8dfe14ba1f5c3eb15d10c6e371831b105d14be00e88830de220f44bb802b11ae20ec2978af514de11fe4d589df142e2bfc54d8aaf15aa2a1c5f5843f05ea366c23f8cf50f661b8c4178b2b0432338a297c883160d14765618aaf083628321e6ca9b15d22a1c56a83cd146d122e21f82f51b361ecc371847f105e148c292889488ff10fc3718beb0f6620943a487cd0d72103c5b044758f3a1f540438011001e004c4a3896917d62552228c59b0969106641d8b1687d72bfc56185870a322e1c57a8b37142e277c4d58aaf100a27b421f8bd508361dd431286e3056632345a443cd834a00321ccc37107e100ae01587830f12202c404801d0732190c2994399803a00ac3c48143082e1e0c3c0839908c226621ccc02b0f12050c00e87c70f061e0430380831662179432c87e309620e941aac3d510c201c2015c8e900550b4e392848b0a8900ae1aa801d0f8e0f34155802b0e760e641a782d30cb21f8c4e7899487331f1c2ff806507320ba440e43cd803a220c1aa87c7079a19644e783eb0fc60d3c4ca43eb8b1201921e6c7c705a71624041402b86aa1bfc00e8d2505a6019448287e3069e19644e7896712aa00ac4a7439992ca144a1a7c4b1069d0e1663e890a86ab066c169801d15021b040a18354805700ac638435592ca27bc1c285e086570a4430542d398ca0072149c3cd0cb221fa011c0b1004509ce14f86c0842720b46b1401d833600720ecc0cb1c2d055e1498082803b007458a405980b2252c2fd401d91d2007205ac335180d00f613e81d8803b00740ab8b110e7e1d041f5803d15ea2bfc233823d0de21a7458689ab13be285c54d8ae90f4e02d4537834513ca082c6ae89bd086a084c4138e9104e6282443883ab076a0ecc4218ad50af6326c10780d911aa0cac4608bff06be00bc6ee81a3022e28da139c8270c3228643dc88670b32328c2b6421390d60e6443640b5961a1e9c5748a9b0d3a0e54661880f041628dc4eb8619141221c45af8355075610642f4832b04e6277201ec15715ea055c00e87410e7e2c441f5803d15fe08f4378869d15862c3454d87a7072a084c43586190169084e58689bd15d21e9c6ae8a9b14de0d144f28a1713be26ac34e8825104e358c7488bff0426286456a8871041e04e41d988d48427119c2a8821310862822109c7a71aba) (ReplayFast.packedGroup 6 0x11c0c586190c8219140fe82e300760db442882630cfe0b1c40f403b80de06240bc8899106e1ce43a5818b0c32190432281fd008e0804656817911320b8c39c803b12a625e472a838704f61e620fec94712ce255c04385771899062e0c4806f11321ce43a580470ae60b8c0c5836d04ca07f44fb418b80de15cc17180750312226439c874b008e20dc16184370316254c12f829d13ed0b0e03785730312226439c874b008e05e417187390076254c4bc8b00807701d403c82c300760e1c12f8143086515ce37f818900de226439c874b106e05e42b987b10a1e282c3018c7505d225946844573831201bc2b983ab11321ce43a5883702f22fc22b9c14711321ce43a5883702f206b65518101032e06b472a4201831201bc41b87490c821914100857314061bfc322872b11320de433f878b086e0aee15d881e8ae708040c487490c8a190430c883700de1cac44c87730e9e15cc3c584370576207c40c867b0fe2050c2f28c0d096a00646a0478b82f227f472a83870c0609dc2f28c0d1a8115ce4a3896712ae15cc3c5420180de06240bc88370e92186444c872b0e96011c1008a0d158a2b5c5448c571471283654d8a8707622fc2505c9510d2d1d260c4806f0dfe1d22501c94712ce255c04389af1606263a3a4c72b02f21d244fec14308661c423d8c07d128e25c44d7898f0ac236c23c5c957128e259c62680868dfb0dd40dc878a80df23a4037427984ea229c3b3406f80de18640cd8837141209e2122c2f5048901be474806e8bbf1174360456786c22d6c63987b10bbd01be0cd806f0336159c41b89fd15aa2bfc58a8b0d155e1bf458349fd831227f41ec82c10f0e27da4fec18915461bfc4fa899519da050c45384331b9d27d6258836118ea016c09949f18dfe259237ec43f0dfa03f22b3c189033601dc0a385e10bce31d445d8c0d030e145c037845d8da20a74365406f95fe2bd422e856715fd00de01b8147154633b4037403780ea01dc01b49e9828e2c9a4eece5318ea2c9a154caff14de2a6c52982a9150d275e5618af5155e106c50d473385c6098a38cc71914fe21ba38cc7eb0e310806399836d0401062641a8188865f0cbc19b8a3a93a30cbc60340d781ae02924bcc14312cb0a7c1d442098536082245fcc970f621792402c4af0bc9062647481888f63050c45347a780b62592355ca9b0d562a1a1f5c0630f2d062637f8188855f1b4c00486cc83130624469428f8dfa0aba0c4c99d07d620140cd818913ae1e743d38d510f622b94571877f0fc61b344f787610ec60a141478147117e1b044bc8193149d0626418818889a734bc33884d316da1f020c4c9b50ae20fac402819b0f3a26d428c8553162a28643958be713a21dfc3f189ef0d9a2ca43b183a5085a075441b8979150e06246238a36900b20144e949d790622baa402c83103361aac40249d5833629ba355cb1514321aaa4e9c19b15351986222866093a31cac6e349cf875a0a9a4e3c143070d26de31186aa936b066c56149a185ea0ec419782688f370e9420bc3d70f350d561aa8149082d1e6e0a38ced00ea19641698037896200da1aac7df04f60d54258876888d311a43cd43eb833629bc4188ad5162a2ba457f8ac315362bd450c89b5104e0fac402c837150d0fae2b88519142e26ac1d8832f100a0fac4d049b595fe1a7441b8ad515862a1c4d9c2f507b922fe258827d00dd1e2e2dd8556857322642db851110a222fc614420184021e2c1328261057208ea4d0cd9b1316156c10c82a693331804448878510c50dce1b9873d10a109462db88990e6e214428882bd10421b34008829504a208121bcc851106e0de24c8c5b71cb125de0258c28857b226439b85110579254e171895292e7144c40f45bd86ea16f47684957801e004c4ab41898b7a012439e8d230cc6064c0c48c6692cf003c009801112d1255e00889b492ab1dfc16049538e7220624a7c603114d17de05c85f70a6d252e6948923168e353c496c0b90a6d248e3bc81ed16e9242e37c89d080bf1be402f48c98d52399a28ac7010a291a2602486888dd71db43754269864203a407389e880f71be403d4081810209a202fc9a500bd22e62bd8b508d1316cc5b846358ae6248a26cc63509b10d2e344834a885f10bc39244d58eba1352385c2150e15202e354880a874f21541d346a38afa1a8a0ecc5af03b10d563ef835488d71444235433987b60ce21cac88b072922be302854485ff12e417f489786022c8a13fc07904fd219e25c8eb490bb1014259405b853e016a336cb4717fe2cac4058b3e884337842104365850e0a2c1b2866d0ff5207605c85f70165204e312880f833e19ca405c7ab042e1b7a2d4c7ab0b521b7a404c7a9165520161d987bd10e11ff63da821b173d1f8e3bf896480c310d403047b98a4a306a3c5c1fb115d1d2e2dd874a8ee716ec1b788508e9f1dfc36586cd181a37123a5c37710a11d262f085e718ea30343c686ca86730ccc19c8a1e8e8722642db851110a21a643488259036a31d4393c7110fe20a5441046f1913216dc42886f104b11c9644e85bb1a6d0d2e345834b0935028e2ee85e117da028c2db804918ce1a3c24d46f1913214444c88691024e39941a5c49908060d2a12cc8990a221a64348816718ea06ec03b807504b2182e410881f0f061f9a199c32f0666288a2f1c7051491))) (q (q (ReplayFast.packedGroup 6 0x19409188391062007441e86ff08ba0bce19382f28703258c3e0432791ae2bfc4d58a1715aa2abc5838a9b150e29bc57a812509150bce57f8ad5155e2c1c0928c908247021c30288391421021e41d883910620bcc00e807f0bc217740a181470572048c44583c710fe177c04342b99bd22fe448287f103f307e4366412380fe17840a1883910620bcc00e82ab0fc215a441882f30fc201fc15c85e1028e20e40438122824b1bd43808aa4810f1f4c043412390620aac03f85dd0bc2051c0a18b5b107200742a685451b7a049409183a509c21b1c3608271053a08261048b4c85e720ec03f85e111ba20e40cd883111520ae403f85dd0bc22d6c0a3859b0dd60044276838110fd0ae603f82b911ba178215cc83b057220e4418801d055601fc2ee8079119617843f087d500f2050c23a42b9907620c403f85dd00f2232c41c87e1107a167453a407f864e20e4418801d00fe0aac23086430cae1f5415c407f864e0aac4188b11064e20e4418801d00fe21e443a83270c86195c28988170fe2050c100c16905e501fe19386570c8620e4418801d10ea21e44b9883d0556194c2bc861900fe0b8c230407f840201fc1e444758a2611d436045698fe210cc367447585be118a043c7d508ea114437a808688c7259440d43c991ae2bfc4d58ad5155e2c1c57a8a87087e1c045b18bd51bbe0f245dd429d85d2099414e881a864f0c9c2eb80650cae118c5c586e088c720e4329865708c615a419385d51a6619643758491001d1b0e1b5878e864f15a432988391062066c35f86c3064e355c21489c316aa050c36086eb03f20e2c4f886cc8dd725ac00d89b912d203dc4af46c3906220e432986430fc220f4375459d963a16745ae45699062194c32186190d8617a430285688d8720c441c8b1911ae194c321883d0de2102c0cd86c28de31f8435f86eb94ea2d7417a833513811b0e5be89ff0d722bb45788aa501ee2bba35fcaad15a62c1458580f715f91a3e46b86b915da2bc45a18aee8d0f2bd45378e8914a519fe41187528cf72c343838af48bc72c345298c431535162636180088aef2c3458380d315e915ce44284188557220c15545698ad22ab45698ae718ee2c2a2b4cb0d15d2322c55745678eda1fca2a0ca8715ea29bc3a28ec289230f542c442b980ca0b7c28982b8886f114c24842d384521bba00bc01702920b4c0818b5b0a820292080c3d7028e04021a5c34b0aad0346457854501a2162455143eb8cae196400941578cae1f740ab434b837a058c0b3854886831a7465a42f399821532163ccb5087e20a464f42c38fb61da215dc1470cb225b215cc05b10350aa654d83b1150d09663d08b6884af20cc06a41bf84ea1e0c3b14101820206fc0cb425183f21b02113ca6505ea29f206ac83101a9062644c87390e950596274849081ab20d401d407d91620e1c14b87a280df22742db83730e4a25da01dc8e9031200ec2db807d11321cdc2888851106e035403782b90ee6190412c40d5857619140c3869880df03540c4803b0b6e01f439b889910a205e428881650de2190461482270e6e095c037882082cb1cdc44c87430c821914128878d0fe231d40b2899081ab062401d807d0e6e226441b851101aa0aa43788645057710dc15d83d885531cdc3a18645055103560c4803b0b6e01f439b8899106e21440bc851101aa0aa4378864118520b0c113c379024e089c4c842c38e6e335c12b87b10f96207a154c7e30efe0942122cb1515ea2c3454d8a530dd62c1a03ec6ff00f906b60cd80a280fb20dc0cd807d01470aa458a407d831201f441b819b0076035c2db804906ee08bc1ec8079035901f641b807d03362b0c5438a0d14e2091451c407d814601d403c883700fa00ec0c4819b0e3e06b62db873d00921d2c1bb8c290d1e155a051c0a3033620dc06bca0d1629028e41b807d0076066c38f81890e7a01243a5837706960bcc0518af7047501f60c4803b0b6e1cc40cd807d01ae012c1bc81ad00f230a4345868316b60d020d6c0d700fa06240cd803b0e620b0c41b8239035a1ec43208aa30aed0b0e03e8189033620dc16140d780fa06240cd803b0e6220dc163807502060fac2b3814901ad159e03a80790ace01c411081f51725159e21386cb08ba1e5a1f5c27b07d6159c5e580708acf12c42138569129e22fa1f5c5a510c10b1e01d8189106e01f40cd8731058606b43d8864115460b1c039cc2700e50b1e1f5896480e7113c2138072835b066c322814703590b0e06a87b10c82159a06ac645006d01f60c4819b00761cc406a857300fa01e41638341002e0524729838718ea12d416143418cf609dc1c383410286259436642c780f209ec0c582c70bc62f2c33dcd41084e01c22f1c341172501f63988837033615cc11c807d0c822a8c2bb899900fa19042578cc713ea016c5518c728acf12bc2b3860304f231d22bbc5770da21b2c1f584328aef109c03983410d9a33443cb434183aa271c219407d9b6225c404389af0d7e01f41a083b113f515ce0a389dc81ab20dc39881890b6e01243a58377112215cc03a85570d0e2a8c08280d48ae70bcc11d81f503d20992100cbe904022a921c1c26705950b0e1c185e4807723a401d42018bc62bb20fec01712e9062e13d879480df1e644b2403b8dfe00ec037818902f208044eb403b80de062444c87390e96) (ReplayFast.packedGroup 6 0x1ee200bc7f50ea20b341c1400f8e520b4a006c06d001a003c3218889140d003e00782b90cb2195c006800f0556021a007c6ff11d2003a00ac049048d003e00a800f001a0aac00b8afb0faa1f4c2f381470749005e036801510620034155800f00fa20f400b860700ca150c0de80e5023a20ec656883d10620df403681bd00ca1094215800d00fa0aac5518e530bb204041d2850d09ea11f414e822082030df403881f30441039641e800d055620ec0828965079502a641e8aa31076041200bc00f00da0054215840b10620034155807d0bba178446584e91072143400b8dbd120a0034036829f052e08b200bc5b30932012450d4015801e01b400b8015065202a200bc831001a01b403e829301521bb43674015802e003c418806d001a01f415580e502fa181c41e883b002a05243e9810107490526418806d001a05f441e8017055606f40b24015801a0aac036801502910596032860700fa0e94286816504431504588416585d2118a072c017001e20c4036800d00fa16cc1108149037a03920a4cc2f029205942f340e5801e0034036883100fa005c2d98221107a181c15580e4837b051c1eb88ba81cb16cc0de83a50a1a126c02480e510760dec0538105025903960728b10844317742f081470b3612d40b2c50d02c904760de85b3044d03462d98e32802f00340be806505be181c2f4800f072a1f54418806d00fa0aac41c83d5107a09bc41d82cb0416117402d8433103613dc00b89d906fa034424682650a822b9c54c8e771469005e2d9854b014e2c440728049092e005c21a811c82fb003c0be41fd8092097a03ec7210039003e32b865900fa003c248865703fa01f637f807c82af1fc465d407d8cb2195c00682ab074a01b40ab842500e201f403285d704ed07ce16f873b044207cc12e427787aa1b8203ec00d0faa055c036842b055620c403e883911160b9400e8ce9103101f60ab807d138636f400687d500da0aac0a1896507520b7c116c4810a9101f60ab89c300da1094038806d0b6600343ea86590cae194c155883107aa050c13b8965075239b403e800905be08b4110881b06f612142ab41578cb2195c00682ab02ae0e92113c68906f604b20abc49105a1047662c8afe81cb005c3a289ac802f089c072400d801a055c006811d082e005c08ec11d0c0a25ba1a9caf5177e2bfa138c37d04b905f6054806c82b7225c58e8a6c823b066c32c8657002f021c006c06d001a17fc32185ab172a37c42b985dd0f26005c465800900ee142c27486910d261264446815b0376047470b401780da0e84006401186e23442006c6ff001a01b44188011085602a4302817d1621005603685990b66005400b417d80da0034008842b015220e4302806500da10ac5838b0d15fe1a943cf80ab14a60b3c0b0c83d150d02ae0ff873500b61b3a008c83100220a12054c5e116b6050c1a9401182fa1814008840b13e5004641e883102c220e458c817d0c0a01b4233852b16fa2c1c58689ab142e277c5748af514de28dc57f8a870f3e30ac2ca89e50fe622d410d84fb0a022aac1fa841f124224ac00888d50892149405480aa82c320e4418806d02fa18142d98b19161a2bfc583879f16fa058427b87f2841323a454a416191ae2df43438aff02c22aaa0bec00d0bc2050c2ee8b5b00da20c41a9840b17f22414465827100f220e458c819b16fa08245da820b0d1d0036418817d001a0e44588417d82fa181432c865709220e920bec3c9071200341e48653164205f40368d9d0b6610ac2a680a7107a23dc1e643c9801a01b4215854d1b3a16cc1e480a7107a29bc6158c8f150d0f26006839190ea1e4216ec67f0ea90a160cd8b10801b0034142883116210b46168806c850b21d4142400d90f20032168c5450a9a16cc4be42858c0a0b44431400d801a181432c8657074a00342eb83d51175080626184bd0ce1048e583869f15e9006e2298408802315dc4ef8af512f629ba006c6590cae194c036820107d60a140078011128e1144091801b12d6276c383876d1782102c1c882dd0a9a263c053833f001a069454143918816196432b800f00da0e9475c816906a5080637f820087172c3457f8af50f3e159a100c8e9106220e40cd8b7d07aa01b41c582011ca90e2e58c814902861b0413782970596082c1a9840b0d1d0d4e2a283530a990c9e3cf8b430fea0a1c2b542f3837e020a07bcaaf15aa2ef457a406d81ee01b415cc08306aa055c1cb879a824720f44d740f7833601b432c8657010f0d541d2406d907601b203fc5af1c3d01b6036807f010e22342ff85dd172a0f1c0a48c950a8a15342d7838912f9021e03f806d107220c40438aad160a2bf456980f702462c2a11bc3af1129021e043839100fe01b44818b9482472e540a385ff0bba2224091850f096a166c1ea8236824722245ca85ff15921a5c2d78758810f20c403f806d0ae62e540a185ff0bba20e457f8aaf160e2b545d186a50e02007415c8bd5107a177c193406d80da20c4588806d00fe20e44188419110620ec35f406d9076021c032838b0dfe021c1e488310c0a019403f88390246007423083ab07a60bcc149842903f201b21e5c149185e0f2c2f384e1052e206a036cad515362a1c5378995120e27440a48a3701b201b2230c8391062007403f8aa3107a0bcc149842903f226521e4c0870c0a)) (q (ReplayFast.packedGroup 6 0x2d0c10580170e6a08842f48c75189e102c055401795fe2c1c586879f06761bec35289df142e2df457a838b002e2cdc02288271c9a24f2069c1af073100c60068257006102a63c6881a806320ec01840358f5600d2036c88b196d00ce0eb8232806300c403680a910f600cc2578c790ed100ce05483d7033600ca054c031015202ee1c2805b166102a60cd806d006200dc019c033074902060e9823a806323a40184073919a2ffc459829d01ce38f2018c285107a066c56a819b150e003458b819b01a620e4586801d04862a6c0408b0d067600c4357806d0b8e285c5748b0715fe041405487030e02294c5578073075604042f48b5b0d8e070405d821b13160c9453780e304b902ee357833b0062285c574870102021c0c52986a50a3208b41138ba1165602ec48689191a9e0f3429c886717fa097c361875314de1b5c4c541018d4a0cec5d085190a6e30fc05d821b0f6a1b9c192831f088a156407381e081770cec7508519045a089c5d08b2b11c60664413861116b2000c00280bb11ca35f2054c6a506761464574822d044e285c0188ba100da171c3fe8b2b121a246405483ab03de0f3405985390bd2353c4338b5b0d8e2ff40e0825f0ea61d5c080882714de2d5c3618a5284bf0a0c1f041ef86763a841138519045a1ff459588e30d4a2e840cc88270c222d640018661020202ea0cccba10a320f7426782fb05ea0a9c48840a984be1b2c20582770a69020654d8a87067600c45d08aff11ae14640368a1715d22c1c57a8227045a1bd459b87fd165623540f78a6f020a02a41d58ea107c2020414387750d7502a603b893d15ea1bd45838a170152066413bc5e91a9e17841408902820b00cc00682bb074901ce551825f00e5034e0cd883901a61bec57f40d383362b540068b17033620e45618aff04ee2c1c57480d3150d04061138519045a2e8435282f5103a0f74080874d020a086418e88e51add041617a8ba10dc615640824227888e0a4a069c79f1c1614643528b870cc22d0c5eb8ba1045a086c5b08b2b189623f4113876d01a6252c19342cb85ae1dc43fa42b99c162e843fa87f31d461602155c14707ae2c0201ac21b183900c601a8031198a272214ec8d5167e039c08542938c42372a13bc03500620e744e4426f945a13fc5284033801a095c019819b04d720ec56a4033833600cc588425d8d8628da080c39d0db60c8a019c551107200340cd8b1700f201b41aa83d504ba040400e80330442097c36588cb0845097e3f881431601088603c85e10bba050c104c8cb0bbd00ce0198aff0dea2bd2019c355160e0d5446b8aff0a322e1c0198ba1107a0a8450b8ae9150e2bd41168b2b03de213a0cccaf5166e285c5d085190a6a30cc20d80a7155e141c33b8199034606945ff8a37022a294c1b58cd883df2cdc18a881d168d04060cd883902022bfc37d8b0c82030034036819b10720d5412e81ef0d5e154458b82a104422ba41048aff161a14643528b870f3e2f5c6498661020108860cd800d10720d5412e8551162e01b41ea81ef0d5e0a841ed88a910fe1e745748b0715fe198428c86a519222e1c36e8b0d020314646ff8ba11c16089c080855c83df154458b82a111ae2c6457f8b4b04420f6c5838b0d17421e7c5a181ef15e908861ea88a910fe1e7454d8551162e0a8458381610dba1b7c28c8b871bfe2e8419d822d17b231ec3048067165607cc4808b0d04422bd212ec19b0487003456142378e2207fc360422d8c4a3aca0f7ce0b01a61db459b81c30fea08fc14382db168a245440e88fd03dd089e31288df165624a42108c4f0cd20a246a7422181a6252c1b281ee83e71114223816516c21572036c6590cae01b40f1c19b0749078617d82011a5905262b885190df6322c29a894d040230cc6258dcb188e368c33980e9088e05540d38149101634b20a4c0e7088e111407488950df615c428c869d1a5205243d58c1c80db0d54036417d80620f92036c8e900d904065d0851915fe1a9441e808795fe05f4543406d906201b42978b1100da14bc3298ad50dfe20e4329806d0a5e003430c87e9162e2b0c5d08dcb0a3237fc48f8ae91896021c23382a1160e29bc54d8aff0d4a264c223844503c220f454380e701d22d8408041e1888a111c17c82f7054e2cfc409819f127a17d467d4125824a2a9c3868aec810f01b4297865315aa01b4006852f0c32194c41c8087162e194c30c851913d9021e58b8ac1131a27e455b8ab3157a2d045468abb153a1c0421f85930dc61ac46ef87b302ca021a036c00d04ae01b20dec2d914a501b637f806c82fb2e1c1218b4282cb1494416833b046e09a20a4c44501d2039c33682a70ef2078c35d406d850a01b408e4101820a0a9c595826b020104760cd8b0c820b111c4c98d9b01ce0a9c59581d103c204066a78b471d4619c2036c83900da1bec4ce406d801a194c41c8b170c32247c0368a5d14d225fc22c8a6714be19842c98b9f088e312c5b0883d14ad01b603680e583362c1a036c65311a620e40068653162e01b430c8c4b1b962e8448f899d1686111c2228b6103360582036c00d0c32247c32985c7131a271455b8ab3151a2aec3cf8b431926111c330806d0aba2d84043c83d14ed01b63cf8661068a20b40368ddd061101b6412879f068a01b43fa87f306c60b5c280893280db1dbc3b88bff0882) (q (ReplayFast.packedGroup 6 0x124c0e186450c82229c0a1878718ea078c2f284b104f61d6c3ca806b11d205a41e7863f0dfe1e143bf8619161a29bc5888a871536225c24b80a505562e4c0fa81bd172d125e56a80d90206312c56184958b5e385a227cced12c22daa1dbc493114e050c3c383b683871bfc3c2877f0926229c0a18787161a2ba458881c315860ede03285e5132e1d741c38169032a226c2b28104838729bc30c8143092a070c54383b71736201456a85e902d6312c6278c8b01b2102c55780a5089d070e50b89df001a2c544d5814d03860e3454d43b782860f3c0f183d102da0e1c3ae813c83870d141d882f501de0edc4c58bc507c623940e1819f1add1256676827d12c206544748769153613ac241806b17260b945434493940a229a21bc5190aea2e92213c427086d12462c3853689170cf41b9870b0b7e03a4414882b119208ac67a8c6886630a6c15742938196181c2a44281906a0dd40dc86fd05020a4a193c2f50d3a0cc437c8326890b14844174377890a1ce412b85ad1132214412b837706da09dc29985ff091512360d18674891736f44e14485833620cc12b84850a66102c5be88d715ea2c345e48afe890b20cc0cd800d162a11e42428835143112167068b0c86870e44377423f847e2ba2199c3331442295c1a18a72890329641d88a7088fb36f4568447988f200340cd8b6e88f3066c239447587ae078a239cb0710ae2b72231c7dd0fbe078a230c13b070d0ce6323869486670ce41998a5888bb291c3168a5488a332d452f444b905214845508a4714f632d456d444980ee01d43f340f9814a0aaa01cc0f9007110f6566862d15b510e64748d24885f06e42dc869a88471aa441781cd0dc510860ca8104883f11e421644138c9a104a20cc4f30209105e3bf8d388827193c0f143eb8f921f2c0f141878302104c5a340278f021f2c3e4875b0f8e078c0c381950f3a016c58f80270cde2c5456e867915d10f3e1e78684835f1bcc4918779035d0f9e4098671026e133449c43e587ae0f540f143e18cba078a1e6c60701a90f2e2d686c10a9236641e4c0c705550d861b08b5b0555089e1138afe874b1a9c6a243a18a7e1b321cfc0cf073318342a44397878a078a1cac62d15a904f609e85e4802306e42dc801087231f443e781e284e318b456e41fd83fa09c2178c28d05e10e2e2c18c9c870b16ac6ce43638b7201241b142b590d60ad443743838af619ca188c735178503363b98b65019a0c4435a437b840214d2152c82b05ee0be445982a518d21ef436f414f8f56053a1b9c215067a1c0c36f882b06460c7c0bd86a70dca37ac28a80e301ce0a9c59f8dfd08e50da61bf876282ef14ec0bb436596b2038c41682fd05f60a9c2af43638a221cec24c435597021bec2908bf5087e1f3431782a086970bb439d8cca81ff1c8c07f432b86460c9417e82fb139d0ca642a862d18fd0c9e0f588ac85cb076c07742e185ea20ba168c5b705a10b5e13c86c085a718b45f142d18e6e3972166c51109250b2e392889d1b7a0da4428414f8ce219cc2698b2b0a022e9c48c814f094a173215dc06306550aae0cd8994810316d40248cd706ee0d2c03b8075185220541cf808104c908fe333823f15a90a860738b610dca1b8c3d58d52853b05b430a4299905a0d241844293906a20dc39281b9085e1bf403b8516837730a403b8d230d221a640b381ba850f22742db8372850716242994281832604c213bc5ad1c2d097e58a861d15b908fe51b8a9b150e2c5450c86a3134d037e667800d047e037c559425d93c62b1a121caaf08362bd211fc0df156908ce02d854c844f19bc58a855310d50886320850b0d2107be071857d194d07864e58c3d118d075e3bb88f883a7085463541c1887210f459641af96ea1fd46018287047e23fa0cccadd15d217ac561417790c60e5c30741738d5a20ba0b8c1930209044646f89310a3231242ad83e50006112a084c453084e1252082c65f001a198a080c1b319fd037e28d8519158d02ee11482e104c5018630d857518de2624338840b00c102ae27384f30d3100c639885b10b81005e0b98171064100360068257002e02ec00b819b0061021e16b828b0fe900c61aa879a803b09a41f087ed0cc1005e00e801702022c4200ec0df002f20ec00b80ab033620e40188643010e007408283a50a1e1f4c40f8817053227da082c0310c860aaa043c83911d2021a055c0311112223444288391076021e5868b0715fe1e7c35286fb001a2a6c1658ad51586122436e89df1356285c01886670b8e058435286df088a111c28c87fd03e6021c4138611075e05da043c82f0222243c49b810880e30b641088dd107cd005e00b80310c860f5441c887f107620f43ea810116762c4411e8b07006220e457f86a5150e2b543ea8b0d13be0034561879d0542199c5d186fb17ae1b74223807116fa021c57a857707161fd41ed8b37050e011416d8917128501c6018864300f230bc2d2873500e208844fb84270155040601886430c02221a00bc83b107a005c06fc031110a2c4200bc873002d021e2ba8be111ae146450b8b0715fe2a6c5868af507160d4c06f8661170e0cec59b8087008a24f44a081111c99005e018888515aa00340188667111222344428839158614642ba83d50c86285c4d58b07150e2bfc54d8b0d16762e8c35286fb17ae1e7c36e8447010e) (ReplayFast.packedGroup 6 0x28ec0068a71094616140068a7109461e7452c825714ae2d5c41389a70c320aec208407d943e043c536807d14ae13342c180e3074620e4538420d9276296203ec10f14ae29641978a3b14c2133452b8a1f01c629b42c1800d14e2128c3ce8a5904ae27ac4bf89bb06a208341928827105a0bf410582b3174a32942af8b2b086a06043778e3b14b601f469f8a6a899b20fc52f410f906628ec52b8a67042a287c52c832f106220d412b810f14bd128e432825710da219412b885514de2984251887084b32c3412c8b06897f1eac40444bd8336294a252c2c91889114652b8a5b08a228ea249c19b146d122e44c85ad10a111de1da8cf087c31b8c15986dc87971ef412f4009801214ca097c0c5025d0c5e18b882e877b196c1f042ed913e0bb4288856280ff1ad403f406b872201ac37743b98caa19440f142fb85d61ad20b9c2fb02e50ede2dc89a886cf18dc31d41dd882621fa042cbc70f76077202bc057098e12fc1238d5901090d9620d870d0b1620a435e8bf703d607b40f28d4d11822ffc26384c10a7a11dc05b804286bb0cd417a83b886ab18cc1da886e867f02cc29a8d6d1ce5080e36683a1040607ec0e143398b5a002c2de804d05010cde3518bda831b07940c68e42865706e41ae83f086531de40f68e4916690aae1da8ca085431ebc12fc3b310d9093617c80b1061506364128829105a0632123cd850d761ae40f28186845b16bc2a48d990189089e574850316190076304801c80e30cdc03841af80ae06ba0ecc57f06a902062de808082cb148c0b241bd90ca1aaa0dbc82b119105ae2c88bd0829f1bcc49140358de600d201dc00d0075032606482aa827f04fc15540fb81f60aaa060c0c10555031606282aa81430284155408f811e0aaa0a4c58f1be500fe24980a5114e1e143bf876b161a2c4457f86fb007e23a40a48ac3029e05ac2c3858f0b162ba451b8aaf037a06dc2f141bd836a01243ff883b0cde2c542a982a910d905ae3c2849316222bfc01f8149014a2b74561877f161a1bec3b5816b025a1fcc0dbc83b0aa505ae3c2877f09262c4457f88e9007e2a6c05288a7029a1dac41d816a836717ac407416b961a1bec56e8a1713be26ac3378b150aa606f404f83cb0fe9053e3c28ac315361dfc5888b0d0df6029456e8a1713be26ac453814d0ed615bc41d866f162a154c0de809f0fe61fd41da812d0b0105263c2877f007e02940a4859715d220ec12f4149807e23a424980a5114e1e143bf89e1085620ec450814904be2ba20a4c60d1cd6058c19c412d8a3617c425e8534807f04b43c28ad509262c4401f8a370b06029456e85210efe2c3457f86fb142e26ac453876b06522c545c0814f150e0cfc68c80e30f9a1864317855f155e052454d888d02d61e743d5887f07560d920b5c1b70df61dac3f984f700b61a5a0a4ca3701c6285c4ef89ab029a05241958ac30db60ae20a7c7850efe2c3457f80a515ba0edc56a41498c1a0e12096c785014a1254574877f09262b54588803f146e2b74290825f1a32058201fc78515aa1dfc586849316222bfc0528add114e05ac5748495175e089c0a783db036604b456a852115fe285c4d5809d1702329c4f6844501b22d8401f412d95d2285c4ef89ab158606640a4403f8df6285c4ef89ab019616cc2158015048e04b42a38a53007e0cb42f48373049a1fbc338414f844e1e142498b1102d62ebc052849515d21dfc56e8ad50a422c3457f86fb114e05343b58747153624ec65389ed045a053c06585b3085607620a7cae915ba02742228b810a42285c4ef8ac30332053c15c42278f0a2a1c0b5877f0f0a029424a883d044d05ae3c28ad5014a2b7457f849316221dfc5868787114e0a8426684a502d616bc2dc8367150e0ede194883d16290d9e5618b0d15aa2bfc557843f0a421bec50b89df13560d544f686a7081a0c6c2e4853482d703641ed81b5161a285c4ef89ab02d600445298169025a0cb41ae8367150e29bc074821505ea0dcc1de831e82d706d4586848b125e05ac1db888d06522c52245caaf087e285c4ef89ab14a60134098835d09162a1a266cad50ade12242bf84cf155d12963c28ad5162212942d785b91586280455744a5914e06d43c28ad50efe2c340528add094a133c561832918922c5430c888d0999133e065860d0856151a266c05b0d29129656a852116221f3455742a1836a05343b58ccd15362b545868aff06522c540b08ad509122bfc37d8b811586199c0838521142e277c4d5833b092e0ae43d58c6911aa231447881a9094a0a841ce86db06550a865c0855905421a9c5f286e2894b0cec57f86fb09122b0c0838ad5142e26ac62589bf13da156c06c801f0b7210d40f98c5514a6012471a812b0816029c29c44978c5e03a46254493814a1e143bf88351062124a24acadd15d2186c56a425f84be089a249cb0d162a2bfc56e832915a90f2e1da8580814720dc47480a2876f06dc70842a985522c5212bc48114ad028e37f88310f0a028a0ecc05b0a9d070e30683ca837b2c542a9886c8283050415540c78a3215d42ad40a5914e1bfc0528257076e076413b80c712f9029624986190dfe229c0a1800d0f0e070c31f8c750c8a19040f1827b0bca12c43ad8795079e05a403581bd162629c456b8a89092e0aac05280d90206312c24a8ac4892f2e4c0ed8ec2837b))))) (q (q (q (ReplayFast.packedGroup 6 0x353211cc4f71b09081627b84ed1add069e27b81a6840713dc2768d8683f713dc68f41f789ee13b46b5400789ee001a0fac4f7116d060627b8180837b13dc459418389ee2cfa0b8c4f709da2caa0aec4f709da31a20a2c4ed09ee23520a0c4f709da237a098c4f709da233a033c4f709da019a067c4ed117902ae27688d0814313b45a3408389da2ffa037c4f7115500ee2768b60804f13b444a4009906a20cc01d80270a0214cc2d6806f1386002414f8182801320d4419803b004e14cc280806f138611e42d682771062395c41b8009059602841bb808300ea37a42ee86190e3102860ae8d990d8207e4050408380de009c0cd883106ee0912037c02700de20cc41a8501198e00ec2d682771062020c1cf8273069e032436081f701c2359a041c027106620d401d827702d209cc41988350a02331c01d82bd03c609ec0378277033620c41a782c111d21d8c568828d01c20282037c835106600ec2d6850100de02941418d99082e06ec10181d5028901be41a8833007616b404181890e72122c037836d1399020e41a8833007616b42998083052602ac098899e810720d4419803b0a6614046638e5b0b5a012c16889cd1bd20e7c6e0808187d6217a013c6ff0336009c474883501060d6c4188e5701022ba44528a9b15aa335c19b8a36810320cc41b8835106200ec04188e9004e1cf4040823e804f20d4419803b010600c44188e57106e05043028cdd106a20cc01d814100ca033c418860504ea0f3447488370f1206fc01389ef167a0fac2ec82390a0a10cc66880f9018a08fa0a0c835106600ec04180311062395c41b8141033633720a0c835106600ec04185b10a9223a4067803103360bcc1f58147173a2b42067c19b08f220d441988311cae2864584408381060a7c04183310379020e0418835106600ec0328d1d037a20d4419803b00ca15342a2884b051a1b42041c1bd106a20cc01d80a5055e09c4032834f16a61b0404180cf03f60b9c0a08171165d020e41a8833007606f4052827100ca2d4c192834f055e07d436082050106050c2108cec84e306f40528330837b0dbc1d082710f0604cc1b783a1085a0fac3ce819b1062395c41a88370ebe0f140de427186de0e8421683eb106a20cc01d80651b822474138442d87420dbc179c835106600ec17981bf10b21b040a185e502d209c21d0c3a10823066c41a8ad48743066c4188e5710662bfc57a8aaf17ce2c1c37b8c9086df066c574883515aa20c472b8623106620dc4748a0886b720dc17840278ece1da43c4802708c20faa138c54d0a9216c46f441f584e207fc0fa81710bb61b041e480f8844308843f8429b8d9a16b414d86b50dd1051641a883302421d8c28083eb028a07e42d342218c1a0d6a098c837106604c41f5418f933e06fc35a851c82cf1cac3f883a0815706242de807480d322643958379026220d441881670156199403441678d1a059c39386c080d32264395819b0d32200436586cd04421044034842c826316ec0268899106a066c4188077089206c41b78131109a063c34c86951002140423684170d96075442e87668a0317fc01d446d83362bd441a8ad5155e1e742368afe89ff29645bd8a3e831f21142dd804d050206c40ca8193031e2b440954131836222642dd813109fe21421b7c1b1113216ec1b78773026213fe40381930d3113ee35a8e6a85e3066c54342b7856e0bc2248c51b0bd612421dbc1b9076d088614d86b481ab1c4c609406f913203542ff82770b5a14444c8822102c601bc47944f78336277a27ac4ed1896039c21b886f056a0c6470c42e7828203e2132cc0f153e162c559419184ea04ec36040d387de098c1328225040d01fe0248371037200442ab8193032201fc17380d2827f04fc36044ef92362512276c19b142d074e07181d289cf10942a242b38efe0aca270cb1517ce0d4a0a2c145164d0f161e28ab089a712c41a7813318e906ee36681f503fe06ea266c7f10f1a3332251c40309e911ae3978bf288b313ac42e86d2873316b439583990e2110460318614865f161c6b685350bee39c2014c02903c509c613882ae864b370408285dc8367187c0d9413d82da05a409e84b101f10af62ff89e8851b0a6c48e427183ea07fc3608141165d070e1388ad48377070c360412784fa18f2090c7631a761d9a022c9430089038668d87e480f316dc4198835185101d603c807501c216dc39b889910a2144409089910d22049c0d881b51a460b440f18403057a1fc4218412180ea066c41980d5053901e623588990a2216dc39b885101c23994093869909de1a6c03a8831106620d406a8665032a063c45d407581c216dc39b889910a2144403a854b0242399203ac8990e6e20d441980e10b6e21442888831084a06ec1688121024e09dc4a28699051a01e403a8664851b257405584b30c161f9c401828d0ecd06ee72d807909e22572070c51111321cdc2db804b106620d40dd40dd81c2037459642bb8aa62bfa159c7c50ec5092620a86bc841b214c3d0824883df0d5446a89271c4505de42a87ad1c45043e3bc8b3480fb295c03e8a6f056629840878a71094608346c8817914c5043e1598a6114de28ec0878a6d00fa299c50f8a57064a05dc53181ef057505de442817902ee1162192ca5713d625fc4dd8373057720ec52f42b394de01f4533810f14da) (ReplayFast.packedGroup 6 0x20c055869d03ca08fc41742db85f206f2144c28905b50c6e2d9831a86bf229c090435b98721b4a1a0cc8d017212da182c539060a1af219ec575016600b429c84c3082a020c60b81bc867316ac430879504ea1ad418dc4e706350cce220822085932064341881a84ff149441741958592065427981e283230bd4747413f84f609d40c881e304fe04fa196c3c3072d07ee073827083e30ebc0b840ad9806087a000c001015a07c40fd870703ae1fca146c22b01d632043f942338e3610ac3688bc3051a08ca193c7c510350c6e2a483c90d810bce3808c9085d708ac3d2817085a71a745dd83e104410b4610d83ad063d0b1e17a8e3c83ff1cb421585ab0a220afc24d81ff00950afe2d586b51b390ade24f85f10b950a7637a8bfd11c22dd20e1c47d03850a461488764846b0d5404f8144826f08d41524017802e1322049c09318c500c60188136853710742f88c3e852b0d5415a8170852312bc0f14287976605144924033857e00ca140c3d310c1098e486817080eb02c405c80748203032c080426190560bdc17c86bd000e2ae2111c34718c104061b8810083bb066c5d7412f8a1a1262044c04906be1b04044842503ba088c078812e83bb098414a82628317062c0ee425d8f5a05c2117c19b15b908860ae8b8d043904863608291024107d622681d3970605720e1cb730a9102ae05589590ef906ee48c81708373018c05482950e2106de3968d9e831f067c1794189853e04ca0b3c2a9170904f609e86c0819b2edc2f240a397b209c45df404d90560cf41b981b719ea0572005c31b0abd00264188e5706b60024005819b0cde23a42088ae917b62a6a020c1bd02b900c60fa88ee801700c41c7883506b6059c0c4823d00160134051804080170024018889d0016063c39280cd091e0a7421740cd8062063c2de81b906ea16dc0c4823d019a22740058835106e1bf4717822f19be0fc415b8386831f063c1ad80091062395c41a81c315aa315c51b418f80162b0a0c4c03100162ec40048add006206241438a52831320d456a8aaf1062395c31689bf02cf20cc57f40a3806220dc05140cd871200c2051c5bb050101e60cd82a880eb060c041406983362aba018c835001220c472b883703362b5415483df15b9002e0048837106616b4210889900ea00c439580790016028c0c484cd09de1b2c36681f908520a54062881900d21522051c00b00f2108403a872b113216b41bc82210375010620b8a52801716b4210800b014620dc066807900ea00c441a804114d21a9422840418b5a108400588370672033403a872b09160cb4018835b106a010454f8a2503a62902020c5ad0842002c1ad80a3106e0ce406680750e56122c1968031001220d441981671452291402082150e0a092c0ed839902d21c420b3c44b087e059c16385bf0d4a28ca0b3c43f193e2872051c42100ea1cac41980a3053503364188009033619bc1ad8e57106a20cc21e88e9134e2a4a03cc075084216b41cf816680eb00244188e57106a20dc4198075159a2b6c03c8a7f07bd01e61cd807880eb108403c80cd073601d2066c73906da122a03ac00906b620c472b883500ea28fc52282d3148d01d62108075113201e4066835b106a063c56582d1145d063e1ad842100ea20c40048e57031e0d0454582d31541063e419842100ea20dc03c85ad073e0d6c4188e57106a223c243879d031d01e641880090842066c2d6835b1cae20d441b883300f2062419c8af515aa2bfc12e8a6109020f7a12ec00906b620c472b8327147e291c22e8be280f320c41ad8e57106a20cc03c8acd14ce28c42b0884880f30ccc35a8421033620c4004866f0b5a0d6c208825d07b6002c17584610096148403c839314b6398c50f439387262894517834114390e4e17a8d2714920b461638aa480f31cdc28882d1199613c403c425d88220d6c4188e571066097434e839315221584517425d906e066c41880090cde0d6c72b883504ba118452c852105c109760cd83b1085a0f7c12e442d876210b2199c837106a20c472b835b001210840cd866f0b5a152405384490666062419c84ff15210cce41b88351062395c1ad8009033619bc2d68549014e11244748a590666323c1ad4461884216b4004835b10662b6456d8a8f14c2002c1938a468893066c0e189a6885b27445374421801220c472b8835106e20cc474819b0386282220bcad5155e0b1c51b43cd89ee13d2197c4f709da0cba1b2c4f709da0d9202bc4f709da015a06ec4f709da03720f7c4f709da07ba19fc4ed09ee0cfa1e2c4f709da12fa123c4ed09ee091a1ddc4f709da0eea0d7c4ed035d075e27681d6830f13b427b8186838313dc27681c086e713dc276837283b313b427b81d8854b13b427b82a4874313b427b87c2822313dc276811086ef13dc2768e7082cb13b40b241f389da07ca039c4f709da01ca038c4ed09ee01c215cc4f7057109a6276826882fb13b40be436f89ee34b219bc4ed16890cc62768d4a864b13b44d042f389ee13b42c0402389da13dc011405989da0162173c4f709da1842165c4ed09ee385215ec4ed09ee1efa157c4f709da242a153c4f71d050a4e27b84ed124d0a0e276885a82a713dc276815284ef13dc293407b89da13dc03d405f89da13dc02f41b789ee06da048c4ed012109c627682a6848b13dc6bf423f89ee)) (q (ReplayFast.packedGroup 6 0x1cfc231816f1356209c077827f061200540008b4a802b029c71c80b1146e2b0c0d88014803b0074009866f0036118c03280350276048201ac0130cde006c23183d719da023c41d8009002619bc00d87d715fe2c443e38b0d0df6118c0b7879d13562b5401a80a280cb004c0b0866e809f004c3378161007300240528b10803b002400d80190d5e004c33787d715fe2c443e38b0d0df6118c0b787df0f3a209c41188e90dfe2a6c0f48a6f040e0d144f2820b060e11041a985a90e8a07ac41d8ad51456111c0fe83130441006e00480130cde007400d876304f60ef4209876109d604140b7822f15aa2c440ee8b4b04ea1b0430c803915ea26ac41388251312157441e88390dfe2a1c57f8a6f071a2c6c1838a9b03ca0b440fd40378ec604fc3b0401d8012004c337883d150e2c4405280090026006c3b18037018a19bc588803915ea20e457f86f510762b5413d883d047621fc5438825003a013c54d838900da22341f78a6f161a12540ee8ec3006a02042ae404f8012004c117803915ea19bc062883b10fe2c4441c8aff0dea2b5441e8a87135619243a38827104a208c1ed801705a2013c5a5849503ba22a44c48b870fd207cc0a0838113c9013e0048827002608bc33780c510722bfc01c8af5107621fc41e8a8705a2006c3b18037002e0f6c56a801d162209ec11d8267135620944448b0d009e01943e68323155e086419c8ac309120a6c625839d0b9209c422286db0a6e02bc0d7807280cb00245888af50dea2b544d588271046039c040831d18b20744138401d801208bc58886f5135619bc413831f0642086410d80e901ce07ec0518989169622244468b0d15361ea400e80648073004c337883b0012004c1178b110cde20f400d8763006e1d8409f8275104a2b5401c840b10ba101403b8121018a20e445d8aff02d203e406c81030f9a2abc18d8ac3189e172462540c580360da201cc00900262c44337883d150e006c36981db1d86213a00dc0130cde006c01c88da814b0cec19a8892807700ec5a540818012076c56a8af5162226ac07480e3146e0c7462c80f7088a10fc0fd82af03ca294c537804906d6096a032c009104e2c445ab8a5306760c8406c88230d7226ac5ac82e700ca28dc1f98415155e2b0c062814b00290196413880d081e09a201cc0130cde20f4009866f10722a1c57a8aff007200240098b110f121fa43248747071a2a6c1d683af00ca31644f284dd0f8205044b14065802619bc1d5803d169608bc18e883b007700245888ad503ba329a01cc00900262c4457f86f5150e1e240a6876b135619bc4138823071a2a6c19d80390436086435d86b90642238401d83d507ae078c265883b15aa03a407381868077004c337803d107600245888ad5092a07744a6803a807b22240c5403b80122c444d5882510462b540ee8b87007500e6413833b063d00de0048013162219bc413828110c22a1c1d583c715360cec37f8a6f1d86076c5ef803c803720e401f4013801a006c0a38013176e09f401b87690f2a067426a84af065a120c1ec4037803602040a38013176e050c1398b530d8213e40f14013801a395c004801b05ae2bd42588019028e050c4118b1101020d841a7876b0f122c3433d86b90816102466d8435002626f413d82c315fd006e00d88e90dfe019405283cf019a00dc07c816915a225941bf83d1052100de0048065019a0f3c58880f1007203ec51b81e315aa20142c18036819b2dac67684af0905029654d8a6f00ca00341548a87014a0334093816d05ca003467682c517561782066c0f901b22742052c16915a225941b440658012209c03284af0ebe1d6c1c382c1065a12940ca86ff03c60f440ad85e102da0dd421980a501f2029c1848a6e814b003466880090416056c4138b151536071454340658bce06242278a970199006e25885e5003606240048b1118ea01945748587158502060a185d901022edc16b80a510be3412052c081176e17640a380a5072e004a052c00901022edc16b8b11028e0fac33d8af50bb2050c41184f1026502062ec827d00b61d9a01bc01b006e2edc2ec8b6a806f05b40938009003617a44128b1111d22a6c01b84af1736179c56a86190c822ba45af8a37010203e406c855c810303141c9403783c609ec31e401b896200dc0a181470102002401b82d70bae0e3c25885e9104a208c588867b014a31d42ff8ac30a6a102c12181e100362bfa052c009001a2c445868ad5104a2ba450c8c8b0ab62abc21a89cb084a10ea01bc38f15aa12c40068b1511d22e6454d80a50c8a2ba402d87610f3a26dc01b8a86814b2e6414f88c710b231d40528104853f106463a829f09a50e3e258838f17320ee41cbc05b18810e3e2588143028e0b5c040838e85af050c25882d6871f0024586800d09622c544118b1115ea19ec1c781339396102c35c86c10ed604ca1c7c43508b626f457f40a5973200341c7864113460294234439380122b0c5888ad5014e02ca1c7cb15164a19bc3d38804827b00245888ad503ba28642ad403787a2051c01b8ced1ca6064c09e426d801a08ba0c7c1a3031d098e131826c830f061c0b8437987ee12e41f3437582da0ea214ac09f052909fe1a28e9083ef1dfc3b18cbb0ec214b44d841cb84e20be413f409b813607da002c21d0396001460c436d90521aca145c28b1ac6) (ReplayFast.packedGroup 6 0x1b7c36e821b0381063e0c78179181a1b2a0c3c121030e07620edc7af04b906fe3ec81da81a706fc360407f81a601fa0c7c18f184e06120f4c50305120a3a0f0c437194a05c20edc1210ec107660d981d38242074609d8178838f1b0406584fa838b23a400441c3828605ea0dbc52110aa15ec1ac82b506ce22e411581d2836b049c1c2405f86020d1c02f416185ea0582000c00110d506160ad816c80c7018c0c241b3825e1b020d7c8391cad028e38e87d104520b8c377881b01461b2a0cfc72f184d067617480a8800b1a944298c1f17b2083c10b800483330ab4131418f88521b2a0a5c7710ede020a08fc14b023e078a063cad50032031c56141578a0616440b5818f091a067c0a281d7184503260cc80c902ad06660ff82bf0f1a06da0c7c5030cea13f40c7419581ce0602074c6a703b10136074804c825b1344751812d0595064e3fa84c10ff106460da812f0d25062e093817880af066c000405180a2015a0c4c2f707f10406057810080eb215c03a418780c609e20c2c5c70c2905ee2f2822e82f31774117416d8bc208ba0adcbb7045d0536255822e8287050c1174147828e08ba0a5c655045d04fe322822e8277190411741338c7e08ba097c603045d049e2ff822e824312bc117411f8ca208ba08dc4b1045d015e261805682130cd40c8407f8b6601fa069c3ed01a5041642981ee82072694123410182462f3207dc855052903e642a8234811316cc04440f780020962078c345065103be34380188073210c01c40df8e5e08da03ac51b056d0086010807481bb260c06e40d990aa0d52012c02506ed0346012836e819b16cc08040c98b66133a062c71b084d030638d8108815f19ec00c40a789120062052c5290031028e201841e80bf10e402f409d8bce08ba04bc19b011f29bc00c8345153502060008b0d18fe2bfa004c00902b501ee00481fc80db0024137406580122afa030c0091141017e0048a50809f00241be403d80122a1201dc009114500e60048b16806b0024560401b801229b200ac0091469004e0048844801b002458c400b802a006c0cd8035107220ec0058013003200340cc822f15d22b5457f8ac3007200f439d804900c1004e00c8009162e0034117870f130e2ba457a8ad5092a2bfc561801314a606cc04e8b810536260404b834d088a01ea005c8391076002c0cd801b006a00543e38747009e08c43b0849d080e006402f800d15aa077411787e913562bfc01c803b007a1cec068405f800200341178ad5092a14842e5404f801220ec41c800b0336006c01a80150f8e1fa457f86ff009e2c44000800d045e1d1c0ee870f130e0674047805f15d22bd456a84950e8a0e0c34e85210b96173c35e81a306f1017e0ee800d045e1d1c01d8ad4809f006c0cd883b009e006401e8ad4809f00240cd8b11001a08bc00d819b107220ec57f800b0f8e00e402485b30ec21cec259845f025d00e65158038807b00341178521092a20f451b8d19150d00ee5c0852100022ba457a8a530bde17b404e8ca70d3a0d34222882f013201ec02f817b17fa0cc2005c83b006e006c0ee8789029a1dac0cd8035002a0004006822f107220f44d58ae915ea2b5424a8a8715fe2034290833b0d3a1bd40058b75105e11140e382fd0306329c1008319053a020a01ccae913122b5201bc009050900d60cd8a9b002a20f441d8839071229bc006822f006a148456a403595fe2bd4000869d105e0bd4543401b8f8e00f400d83e4803b1cec02485b91851006e004801b0f8e222441d801500ee1934287801d0d221a5c01a80370b8616342a686b71bd2128a01bc7c7036a046c08f88810f12217c01b84ad01f100d603b85b912a100763e381bf02f21ad40b6800d0c29006e1e38034802b007400d88890f8e1dfc00a89b10a1e00e44aa84748073006c01ac7c70079006e3e3877f033a006c6e386d30e5e1bfc6aa401b803a006c0cd80150f8e1dfc0ce8761027e20ec006822f0462048406080f901b200ea00ec7c70efe06743b0800d078e222c235838900da355422c401b8336000441d87c70efe1d8424e800d045e219400d80df033212542e5401b80121f1c3bf819b1076003465d81f70b8a21dc37f81c28033002458840158efe185a009c00d045e000456181991c4100060008473001a2dba000c0130cde20f40048013150e19bc00d87df002a00643eb823b00022bd457f8b110f8e1e7441186ff14de007447481e9059e3b0c52981db0e6a07f200ec009002619bc00d87d715fe2c443e38b0d0df61e7441186dd107628aa00ac009002619bc00d846307ae0054676808f0fae2bfc58887c7161a1bec0b7879d1356209c411883b107a2b545438039003a036436e8bd91c7a09c200ec009002619bc00d846307ae005441e8a87007220ec67687d700022bd401f8b11104e209407c80a7061229bc064830f158612241ad4015802619bc00d846300022bd409d835e80031abc009866f00361f1c46d801d000223a400480130cde006c3eb87c708c606140c9850504ea0364357873f0dfe0dd400d8013045e19bc41d88730e1200ea000c009003a0194009866f00361f1c3eb8aff16222c3437d846302de1e744d5882310762b544748a9b13ca1b7410d844701460514427800911f6013c009866f00361f1c5868b1100ca1f5c57f879d13ca086c3578741047a))) (q (q (ReplayFast.packedGroup 6 0x2b540538103086e0aac0cb886b0fe6050409680448073066c00a88e9012e02bc54d8b0d01e2199c3bb88430336015c0c689ab15aa029c636819300b20cfa010c19b00ae00344c382bb162a2bfc4f2886d06a621ac34e80a502fe136c1014015833600640cd8ac303362bd400a8039038a2754420884300b500560cd8af5002a00e427289d511d2066c02b89ab155e090c5748a9b0e1a07fc0c68365187634a4028882b0d4209fc01040ed83362a1c17a80ec81cf066c02b8ae9162a33cc4d58a1903e62b5201cc0e7012e2ec401c80ff83362bd201cc01501ce071401c883d002a039c04b81c51082066c02b831307b62c5457f86f5108628646368ad5086e21bc052821281cf066c561819b15ea066c00a80e70b0e2ba2073c05703362754073826d0016146c091807c81cf005447489d501ce066c02b89ab162a2bfc5748a9b079611dc0ff81a481cf066c36a801513aa119c4d580ff107e039a07fc19b05ea00d2076c357146d039e0cd805715d22c5450c8c6d15aa017406382b51c8620bc0b9843706ce0ffc06e811081c7066c01a40b986061af2059c057105d00560cd80150031029602b87bd08f5007e07e8c1f01860ac41384015936a015c0cd801f0016005446b826d0a36023e4ea807d82c220ba00fc19b003e2bd2032c16d0087050c3c4815a803f00544ea801f0336049433387e913562abc1218aff0d3a162c61b81eb03ca01444168365047e0154460893d08e20d5c021405b824a09940cd8c6d155e090c57f869d00a3015c0fd401f802a275400f805103362c5457f819b00ae1a7437a89ab0aa2016c083818d010a0194417851f048a210c543835d01d901960cd805f85ea1eda02dc05b012d01460cd801f13aa0144047805b80be0edc02d82ec80a3015c0cd801515fe1a7437a8ad518da029c58a801f13aa0634417820f06ce0bd401e823d02a60d8a01ec19b0d3a26ac529874504920a9200fc46713aa0054333801f1086066c02b8a3715fe2a1c05b869d05ea0a64417401f83362c540cd805700ca26ac51b8c6d15fe2b541a480b70dea1a7441780b305ee0be4602820f09521054152806f030223d40ae88c3079600bc0d581168037015c1ee40158336006441c89b5107e066c053883f0336015c4ea801b002a041c56a8af518da210454382f5003e2abc121870d189e390c41785390d4202e40588051004207b4724401f8336275400d8b1510822a1c00a810708ce1c842dc851101ce066c02b82f515ea26ac0528a530e8a20bc12682a70472230400f824b0422078201ac841150d006e42081c4802b20e441f8841038a00d400d8015007900d6420807d006a2b145138ab314ee158446c403583362bd403e8841006a1f140cd806515aa2a1c51b8c6d01c603fc15480b481ff066c51b80b705ea066c1118c3b14a60d2c557407d908200d40328a1f14be044c52b80e30abe10d4474807d14b2095c07f820b0b4500d64ea819b00ae2a1c0918c6d05c1005600a82f517de00d206ac50305ea1c1c06a87fb19ea3a4419b418389c6070a08fc11f029505ce28c8cf3079903ae3b6831501d5052e090816d028e078a045c17902da0234045411394ba146452f40ed91ce05c407682c682170a3410282b88157080467b80aa8063146c0b982f5022620bc5bf810b02961c4c018414b85ea044c5bf810b0a36085c0c181bd02960a3210bc2f51d2906f60de818302ba052c74d41938216064c721882f05f20094182420599ea0e820c9c82b032609fc72186a100420db4185417d8c4e18a4141817c834b1a7437a8085031a06940ae820500de07b412441a58d3a1bd409a818d105e09140b8417d8c4e18a409888eb07c606943358dd70a6d03ee2fa837a812717ac30e885501f603645d3851b0a6e024c710409988ee20bc14380990cea06940be421386ce0eea101c3bb05060c5a0ffc2130bed076638380f1054211dc12a818d02e2081412285f681d7214c075410b8a3617cc49640e780920d8c24d8453086101d60a3813f02d901ce37d81fe806308640398075094218ac08585d301ce00c203ac3ad042e0762039c2f51ac6215c0b984970aea02d403988e501ce1dbc24f80750be23a8c16e862b04060a8c3fb42198f4a08ac175821782ba06045c180e71b92157a103c85501b2027c1508220827304e41ac82a11d3205c448c815d0d3a1464721882f039601bc20a84010d7212ec2534201898a131c61f41ff8aea198409c8519086e0a840b8815d00de20bc6b186a9057206041268d6d098e0a2a0e6c1cd043907f617b822081d7063407541038e0e03c428c87af0f5a063415581db02ba051419e80b90162040a0fdc82f13ce2dda0f9c519079907266388332832f106c28c819683330f3c0f1419789b232340a281d70571064e28d841d1be905ee206806e80e7215c17a849702e6044c472807280b30d0402c40eb990e3b8c3d080eb02fe0662037c2f705b5001e0e4806f000e060416c895b078a1fd40c9877c82a710d4169400380060fec0a9415b82b6051c1f5416987a2065a0afc16902be05ec2a6419983322da20bdc17b1aae05b20e8c827105a17420a6c14d03a107c61db82fb065507be0bf863883b30eb40f840cf819e2522090c12102f1056e0a181d91102056a0ecc11b0ec101fe41f8729009201fa0e0cbd903821a9c0de41c197b2) (ReplayFast.packedGroup 6 0x66c602403d80ae34d201dc19b00b900d602b8d94805b015c4d3402980ae2f6a013c19b1355009602b886a8043015c43640198336018200ac05710dd00360cd803a800b066c1d440018336000457a4003804e0704434831e8003066c0018aff033600540cd800315fe015c0cd8001000a395c006855310d621b450c8843055100360cd8057000a000472b8003001a029434e808514de2ba41ed8553161a21ac43683530c5205140a0891312620eec17a82cf105e07a41fe40018336000c57f819b11d2001400180010dea261c58a819b14de015c0cd86f5014a1a7404287e915d22a6c23b8171004a008456a80190a4614940c48180804b015c37a80a50d3a021423b8145122605c449a815d00a601540d181df03d619f46d583070ef601bc1fa80fc8043015c37a80a50d3a021423b817111c614ac01081ed1d2200b472582f91bc617e2010c0570dea029434e808508ee05c405083bf1022015c2a886f50d3a0214010882d00460ec4436809b0169008e0cd87b68043015c0cd80208033015c34e882f1c860be40cd8057162a26ac56a81dd027a0d9c1384005800a000c4ce819b002b09b400a819b00ae1a7404740158a4209aa002c19b00ae000c57f869d0dea2c545378015047a199c00080a5010a00144748a9b00322c3415d8b91198621ac0bf83b103fa072200cc19b153629bc4d5818900322b54011812702660192011c05703362a6c34e86f5010a029453789ab01b2057413b802180be20ba00cc0570d3a1bd404280a50556015c37a869d0396316416982f502ca20ba002c19b00ae2bfc58a808513562f9c58384e110d621b40bf809102ba24640028ad50596210c54382f517b20142002c057010a05745c68359000a072a00ac19b00ae000c57f869d162a1d145298a6f13561c3c33380010a5603bc6d580a5010a005400c8b0d0576110c5c88cc3059e21ac1fa817f054a072200cc05703361d1c57f8a530e8a36ac262869d010a02943b58a6f0cce14ac3f480191536008415580d915aa049c099815b02d900860a0895b0ef60b542fc802d004604341274019833629bc5298aff0e8a36ac262830705ea2a1c1e088430336015c4168aff0d3a02145298dab13562b5400c8a2b155e137c09b401983362b5417a8a87113e102c4d5852b08ce16ac0f88261009628dc1f983f5059a160c67784651962049c09040158336015c57f8dab098a1a7458a8085014a26ac5f384e1160e21ac4368c7b1bd604543b6817f0776072c00c82ca800720e4001401180ae066c03e400383362c540cd8ded00ae066c0018ae90c4623a401e400380ae009400189d5000200440108e99002900860cd8dec802b015c0cd823d024e2bd400a87e9015e1b544748a9b05420aac033890900ea00a43b580ad017e00d200ac19b15ea1fa4583810101ee08346438ee3055a135c17f817f037500460cd80010006049c0128af50fd202bc4ea8a530e8a383c03a8b0700521dac725400380ae066c00880250fd227544d58af5015e2ba461881770c3a1ebc00a823d00062abc645816b02ae17bc2f68985028a075c42080d5150d000e0cd8002802b066c02b8ae90c3a26ac3f486d514a600845578c8b044e05ac0ab85ef130a069c00a81f48043066c57480038daa119c6f68057074e18742908003131100460cd8021033600940088aaf15ea05dc4ea8ded03360f6c4d580158c5a15fc6ef80570a4218b42bf835907be390c0f782b50746076c0ca83ba8023066c010819b002a1ca40088a3710822a1c6f6862d0715014613b882e802b066c57a802500da27543a280010a56392c02b819b1356119c33387770ef20c1c00a882b105a098435e83f7107e0e542e5402583362c5401280fe805306fc01440418336015c020402593aa23a441f819b00ae2a6c36a8ad5108200941558a8705521a7c08482bc808b066c06b40258336015c54d802515a9010650c803d9082059a01cc11911d900964208a8705520bd44d38555016900460008371019a0044024807f017603cc04481e2804337b40cd802107bd000e00181b68047014c0f382d504820c341f482f903521b1405e402190820aa200cc19b00ae03644d580150032266c62d83070d7a02540a88155105a0bdc0e883e30b9e0fdc1d98631008100660cd805701b226ac19880830526097c0824015833626ac0ac80cf0bf900060cd801903362b0c0cd8af50336015c00a800113aa00e40068ae9161a2bfc34e814f004207144218ad518da2074721882f05f2009405c40218336015c5748587161a26ac006802304da395c0ec80208073066c56180ff13aa00e419a80e28073066c00a8001015e2ba458689ab13aa008c13680388047015c0c685870a3617ac2488535065e008c724810e807320fc00080e701c500060cd8ac303362bd400a88e90cce00e400089d500ae066c136851b15fe1a7403e40018336015c0068a6f012e261c0c682bb161a2c5457f80210002279443680eb0d3a0f2c04283b1076a04e416581c9040e08f401e403991d2005401c89d5012e015c0cd826d0a3602bc5868a9b01e2064c41f80a68073066c02b88e913aa025c36a8015135602bc5868b151536063407882a100722a1c15482f5017e0d745d48d63028a019c04189090252087a01cc19b002a23a404b80af161a2a6c3338039107e066c02b82a11356)) (q (ReplayFast.packedGroup 6 0x27541368003004e267408e82f105ea004c469800d0a42003c01f801100d20c4425e401591d2274a009c83b0009002e41e8005806e395c0058e57000623a40028027012e27544e9899d023a020c4da86fb012200940bf83b310860184469803500e619840ae806f00790016002800311d2025c0418001004a186442188d30c5a049c0da805302f205b401f81d30236050c309818500b60382002ce57000a002e474800300f2002a002c8430006001472b4011842a0dcc05987a9009a0c8a007c0e90109002e4ce80910239001602c80808007000c47480968007000c41c800500062754005800d84da234c072899d0a421a9400840059076000e72b88e90006003400288d300f20f7a001c8410005003641f8003806e0014001800d001e395a006c00311d2001400680a513aa395c0648027133a274c46989b50c5a0f7c01a80a1004a0ecc1da84450db20574037801a8007395c4ea899d0006008c009816f11d2001400680a5004e274c03489b50a36027c04480f902ba23c400a8493003e008200ac14902f63872001c9d5133a210c47481ad001a004c421802302de23a400280a5003a274c034807909261c0400a86310112000c0ae4023801a02940648511002623a400289d5004226d4011884301d9008e2cf864b036203d4024869300c614c409540139cae275400988e90041004e4ce801311d2001400680a513a601a4380809f0112036407c815d11e2007c24988430007274c06c809f004e01e417889d1002a0bd406d806d0005007e4e98667020e210c00e807905e226d41f182f51ac606a200ec0930c1a037a009c9d5001a02944748005003a26740108013047a032423386af13a626d424980e50a36163c05b86a518be02cc2f882f705f20bd429c8089013e0364068822107ea2eb2009c59f0e5a14443bf801307d624fc3b0881b03c613a41298498803b029400688e900421cb4288884306c611540f1801d133a01e4053401d8efe24fa009c72d0efe1b32007c99d11a601a42bf8680800b0294009800d107e007400280750bd2049c0154005803a1c5c1c8800f000a049c09781b30fe2010401981e2800b003c023839111d21c5c00f81e3005e21040278023007600e40af8004807305b40bc81430411008e1148732803f1c5c287813b02da050c0dc86c0801f0e4447487170a22003c0d980a905be0ba4177400f8a220e4438b800f0096030401d81b90d82050c0e1802302d9003e1198391003e078c051800f0efe060c3f8401f908e04ec0a68225030900764748717003a007c09f8147007201d404e812f181a1fc402d86ce807306c40a3813f00ee1c5c28885b9018a064434987f103660a5c19384b50139007e00e87170722007c02081e3005e04bc0d987f100670b7c40c868b103500be1c8871703c6210401788e9107e00e400281430386384c377806b00660e1a002c7170fe20b2416f800480831c5c287813b007206e40d9403982da05e40a18c0d0bbd00be1c8883f0e2e00bc0f1822901460d0c3f88e13025e070a017c7170a1e04ec017819d036500be38b818f02da050c3f8401f8722007447487170a2216e4062801f037200ec0d986c10322070c011c13b0969007e2dc85110e2e21041b1804908ae126c0f1822901460b8c364807a803b049c2d784cd0a92357c11680cb04a1004e01b8e5713aa004c474801d0046267401389d3136a234c07280350d4a017c00d82f705f2022403f801f04e2019c3818bad12120732011c99d003a23a4011401d933a0034052877f030e27bc0f1816f11d200e402180130cce1fa401389d3136a234c030805d006a02240988141028a25244a188c1003a01a404a87011402019431a850908de103419280dd05e20104249401d80ba274c00680a50efe061c021872d003a06b4020817500a10076233805d136a199c11e801d005e124c01580510342130c2fd4041879e078c09f81b101e605a200ec511003900e6021813302da04bc0d980d304ea0fac1c383d101be06b2009c0371cae003405280c90072004c4ce806911a6015417980e48027004c01cc1270192210c2cb8e6b0266022c0208179011e071c04681f9007215b2009c0570025022e09388430b2e04cc0454093899a067c116408f8fe2058c2d04041824e165c099822d01150036474800d008220fc006403b856607546b04021908606b2006c0371cae2d2c3f4800d11d200844da899d13a6022401d808f01ca030c4218078811f1fa44e980890076024c02180ac8077023c469805900c200ec0148dcb137e009407d86d9013102b64e98089012627540138551015a01e4178801505ea0c7c0be89d0815b0f3c43e811e8043161c4da400d9cae23a405280af169602b40068020815f2d2c47480a5001a00844ce802393a603945ee8022804307dc3ce87cb004a008430c861d0756052c02188ba815b267402c87eb01c9029e06180e4814b000401b4057824e01d402181d3033100c602b80308133015c04c40638336018a039c05700e502860cd80c68103066c040409b80ae3a6204ac19b1455024602b8b90811f015c09a408980ae0f2a042c0570909020e0cd82ba80ff015c155407d80ae0a82036c0570749019602b842280c3066c636405f80ae26ca015c19b005501760cd80a680b7066c21940598336286202ac19b17cd014e0cd8a1080a3) (q (ReplayFast.packedGroup 3 0x23a404b80030012234c08e89d3000e0bc417a805f1b36358c000809b07620d4401480bf00e20032000c8e9012e002c4da89d300060024469800705e20bd46b18d9b00ba018408e802700021abc00286d51cae09b401880ab021500366cd80050daa026c03e80bf039e0572005c00911d2025c00080050466001c0d788d305e2000c47489d310ca0ec40168019008a0f7c30c80590316049c2d7847e801320fc00240079082001601b800511d2002c0048001133a000c08e826d001a26d428d801513aa1abc17882f5007a01b405986a905ea1bec0138ec3002e0c240588181000e0f14043400d91d2002c0048001000a) (ReplayFast.packedGroup 1 0x6ff006e275400281af000604740008715001626d4474800911a6274c00382f1001a017a000c00b136a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h58 h62 h64 h93 h94 h102 h123 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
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
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2888,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z3998,Z886,Z886⟩,(R Z1661 u161 161),Z2358⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3291,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1057,Z4072,Z1057,Z1057⟩,Z1836,Z2467⟩,⟨⟨Z524,Z3495,Z524,Z524⟩,⟨Z1269,Z4157,Z1269,Z1269⟩,Z2025,Z2655⟩,⟨⟨(R Z709 u143 143),Z3908,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u94 (R u93 Z1457 93) 94),Z2232,Z2781⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2911,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,Z4017,Z925,Z925⟩,Z1716,Z2387⟩,⟨⟨(R u65 Z399 65),Z3312,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z4104,Z1110,Z1110⟩,Z1866,(R u57 Z2496 57)⟩,⟨⟨Z567,Z3632,Z567,Z567⟩,(R (R Z1345 u59 59) u155 155),(R u57 Z2076 57),Z2679⟩,⟨⟨Z751,Z3929,Z751,Z751⟩,(R u94 Z1522 94),Z2255,Z2808⟩⟩,⟨⟨⟨Z161,(R u123 (R u121 Z3040 121) 123),Z161,Z161⟩,⟨Z954,Z4036,Z954,Z954⟩,Z1757,Z2410⟩,⟨⟨Z448,Z3351,Z448,Z448⟩,⟨(R u71 Z1150 71),Z4120,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1921 6),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z613,Z3691,Z613,Z613⟩,Z1386,Z2156,Z2695⟩,⟨⟨Z792,Z3954,Z792,Z792⟩,(R u93 Z1561 93),Z2272,Z2830⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u94 Z3204 94),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1001,Z4054,Z1001,Z1001⟩,Z1796,Z2432⟩,⟨⟨Z481,Z3412,Z481,Z481⟩,⟨Z1194,Z4141,Z1194,Z1194⟩,(R u71 Z1988 71),(R Z2617 u179 179)⟩,⟨⟨(R u70 Z668 70),Z3824,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1410,(R (R Z2195 u59 59) u171 171),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z850,(R Z3976 u62 62),Z850,Z850⟩,(R (R (R Z1609 u30 30) u64 64) u160 160),(R (R Z2325 u105 105) u125 125),Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2896,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,Z4002,Z897,Z897⟩,(R (R Z1687 u105 105) u113 113),Z2365⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3298,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1073 6),Z4076,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1841,Z2473⟩,⟨⟨Z529,Z3505,Z529,Z529⟩,⟨(R (R (R Z1292 u30 30) u58 58) u154 154),Z4161,(R (R (R Z1292 u30 30) u58 58) u154 154),(R (R (R Z1292 u30 30) u58 58) u154 154)⟩,Z2035,Z2659⟩,⟨⟨(R u71 Z721 71),Z3914,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u94 (R u93 Z1508 93) 94),Z2236,Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2926 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z4022,Z931,Z931⟩,Z1727,Z2392⟩,⟨⟨Z424,Z3316,Z424,Z424⟩,⟨(R u7 Z1120 7),Z4108,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1878 u5 5),(R u57 Z2503 57)⟩,⟨⟨Z574,Z3641,Z574,Z574⟩,(R u123 Z1368 123),(R u57 Z2083 57),Z2683⟩,⟨⟨Z761,Z3934,Z761,Z761⟩,(R u94 Z1533 94),Z2259,Z2812⟩⟩,⟨⟨⟨Z187,(R u123 Z3083 123),Z187,Z187⟩,⟨(R Z973 u148 148),Z4041,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1768,Z2414⟩,⟨⟨Z457,Z3372,Z457,Z457⟩,⟨(R u71 Z1156 71),Z4124,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1926 u166 166),Z2586⟩,⟨⟨(R u93 Z625 93),Z3746,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1391,(R (R Z2166 u105 105) u122 122),Z2702⟩,⟨⟨(R u1 Z802 1),Z3959,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1567,Z2279,Z2835⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3231,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1005,Z4058,Z1005,Z1005⟩,Z1800,Z2437⟩,⟨⟨Z493,Z3425,Z493,Z493⟩,⟨Z1202,(R Z4145 u62 62),Z1202,Z1202⟩,(R u71 Z1997 71),(R u123 Z2625 123)⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3866,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,Z1414,(R u123 Z2215 123),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z858,Z3982,Z858,Z858⟩,(R (R (R Z1613 u30 30) u64 64) u160 160),Z2329,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2903,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z903,Z4006,Z903,Z903⟩,Z1698,(R Z2377 u102 102)⟩,⟨⟨(R u1 Z370 1),Z3302,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u94 (R u70 Z1091 70) 94),Z4095,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,Z1846,Z2482⟩,⟨⟨(R Z550 u140 140),Z3525,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4165 u62 62),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2054,Z2663⟩,⟨⟨(R u71 Z729 71),Z3919,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u94 (R u93 Z1512 93) 94),Z2240,Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u123 (R u121 Z3026 121) 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z939,Z4026,Z939,Z939⟩,(R Z1744 u102 102),Z2396⟩,⟨⟨Z431,Z3320,Z431,Z431⟩,⟨(R u7 Z1127 7),Z4112,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1895,Z2548⟩,⟨⟨Z578,Z3651,Z578,Z578⟩,Z1377,Z2130,Z2687⟩,⟨⟨Z772,Z3940,Z772,Z772⟩,Z1541,Z2263,Z2817⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z3104 u122 122),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z988,Z4045,Z988,Z988⟩,Z1774,Z2419⟩,⟨⟨Z468,Z3378,Z468,Z468⟩,⟨Z1170,Z4128,Z1170,Z1170⟩,(R u7 Z1967 7),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3757,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1395,Z2170,(R Z2722 u181 181)⟩,⟨⟨(R Z814 u145 145),Z3966,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u93 Z1572 93),(R Z2301 u173 173),Z2839⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u93 Z1035 93),Z4062,(R u93 Z1035 93),(R u93 Z1035 93)⟩,(R Z1821 u164 164),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z503,Z3469,Z503,Z503⟩,⟨Z1212,Z4149,Z1212,Z1212⟩,(R u71 Z2003 71),Z2647⟩,⟨⟨(R u7 Z691 7),Z3897,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1418,Z2224,Z2757⟩,⟨⟨Z868,Z3989,Z868,Z868⟩,Z1638,Z2334,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2907,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,(R Z4012 u62 62),Z913,Z913⟩,Z1705,Z2382⟩,⟨⟨(R u1 Z382 1),Z3307,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1099 70),Z4099,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1850,Z2486⟩,⟨⟨Z554,Z3555,Z554,Z554⟩,Z1334,(R u57 Z2067 57),Z2675⟩,⟨⟨Z739,Z3925,Z739,Z739⟩,(R u94 (R u93 Z1517 93) 94),Z2251,(R Z2804 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u123 (R u121 Z3036 121) 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z949,Z4031,Z949,Z949⟩,Z1749,Z2404⟩,⟨⟨Z440,Z3325,Z440,Z440⟩,⟨(R u71 Z1142 71),Z4116,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1912 6),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3666,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,Z1381,(R (R Z2141 u58 58) u170 170),Z2691⟩,⟨⟨Z784,Z3946,Z784,Z784⟩,Z1553,Z2267,Z2821⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3129 u29 29) u62 62),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z995,Z4050,Z995,Z995⟩,Z1780,Z2424⟩,⟨⟨Z474,Z3385,Z474,Z474⟩,⟨Z1181,Z4133,Z1181,Z1181⟩,(R u7 Z1974 7),Z2606⟩,⟨⟨(R u6 Z651 6),Z3816,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1405,Z2188,(R Z2726 u181 181)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3970,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1585,Z2311,Z2844⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u123 Z3254 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z4067,Z1043,Z1043⟩,Z1826,Z2462⟩,⟨⟨Z512,Z3473,Z512,Z512⟩,⟨(R u57 Z1226 57),Z4153,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2016,Z2651⟩,⟨⟨(R u7 Z700 7),Z3902,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1422,Z2228,Z2766⟩,⟨⟨Z878,Z3993,Z878,Z878⟩,(R u1 Z1650 1),(R Z2352 u62 62),(R (R Z2884 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2889,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,Z3999,Z889,Z889⟩,(R u65 Z1670 65),Z2359⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3292,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1060 6),Z4073,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1837,Z2469⟩,⟨⟨Z525,Z3498,Z525,Z525⟩,⟨Z1271,Z4158,Z1271,Z1271⟩,Z2028,Z2656⟩,⟨⟨(R u71 Z714 71),Z3909,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u94 (R u93 Z1462 93) 94),Z2233,Z2783⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2923 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z926,Z4019,Z926,Z926⟩,Z1718,Z2388⟩,⟨⟨(R u65 Z405 65),Z3313,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1113 7),Z4105,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1874 u5 5),(R u57 Z2497 57)⟩,⟨⟨Z568,Z3633,Z568,Z568⟩,(R (R Z1346 u59 59) u155 155),(R u57 Z2078 57),Z2680⟩,⟨⟨Z755,Z3930,Z755,Z755⟩,(R u94 Z1523 94),Z2256,Z2809⟩⟩,⟨⟨⟨Z162,(R u123 (R u121 Z3041 121) 123),Z162,Z162⟩,⟨Z957,Z4037,Z957,Z957⟩,Z1758,Z2411⟩,⟨⟨Z450,Z3352,Z450,Z450⟩,⟨(R u71 Z1152 71),(R Z4121 u62 62),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1923 6),Z2579⟩,⟨⟨(R u93 Z616 93),Z3696,(R u93 Z616 93),(R u93 Z616 93)⟩,Z1387,Z2161,Z2697⟩,⟨⟨(R u1 Z795 1),Z3956,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u93 Z1562 93),Z2273,Z2832⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3205 u122 122) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1002,Z4055,Z1002,Z1002⟩,Z1797,Z2433⟩,⟨⟨Z484,Z3413,Z484,Z484⟩,⟨Z1196,Z4142,Z1196,Z1196⟩,(R u71 Z1991 71),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u70 Z670 70),Z3825,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1411,(R (R Z2196 u59 59) u171 171),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z852,Z3978,Z852,Z852⟩,(R (R (R Z1610 u30 30) u64 64) u160 160),(R Z2326 u125 125),Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2897,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z4003,Z898,Z898⟩,Z1693,Z2367⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3299,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1076 6),Z4090,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1842,Z2475⟩,⟨⟨Z534,Z3517,Z534,Z534⟩,⟨(R (R Z1293 u58 58) u154 154),Z4162,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z2042,Z2660⟩,⟨⟨(R u71 Z723 71),Z3916,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u94 (R u93 Z1509 93) 94),Z2237,Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z933,Z4023,Z933,Z933⟩,Z1733,Z2393⟩,⟨⟨Z425,Z3317,Z425,Z425⟩,⟨(R u7 Z1122 7),Z4109,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1889,(R u57 Z2505 57)⟩,⟨⟨Z575,Z3642,Z575,Z575⟩,(R Z1369 u89 89),Z2117,Z2684⟩,⟨⟨Z763,(R Z3935 u62 62),Z763,Z763⟩,Z1534,Z2260,Z2813⟩⟩,⟨⟨⟨Z188,(R u123 Z3086 123),Z188,Z188⟩,⟨(R Z975 u148 148),Z4042,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1769,Z2415⟩,⟨⟨Z460,Z3373,Z460,Z460⟩,⟨Z1158,Z4125,Z1158,Z1158⟩,Z1958,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3749,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1392,(R (R Z2167 u105 105) u122 122),Z2703⟩,⟨⟨(R u1 Z804 1),Z3960,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1569,(R Z2297 u173 173),Z2836⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1011,Z4059,Z1011,Z1011⟩,Z1803,Z2439⟩,⟨⟨Z495,Z3427,Z495,Z495⟩,⟨Z1204,Z4146,Z1204,Z1204⟩,(R u71 Z1999 71),(R u123 Z2628 123)⟩,⟨⟨(R u70 Z677 70),Z3867,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1415,(R u123 Z2216 123),Z2753⟩,⟨⟨Z860,Z3983,Z860,Z860⟩,(R u94 Z1617 94),Z2330,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2904,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,Z4008,Z905,Z905⟩,Z1699,(R Z2379 u102 102)⟩,⟨⟨(R u1 Z373 1),Z3304,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1093 70),Z4096,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1847,Z2483⟩,⟨⟨(R Z551 u140 140),Z3545,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1322,Z4166,Z1322,Z1322⟩,(R Z2059 u102 102),Z2664⟩,⟨⟨(R u71 Z730 71),Z3920,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u94 (R u93 Z1513 93) 94),Z2241,(R Z2800 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u123 (R u121 Z3027 121) 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,Z4027,Z945,Z945⟩,(R Z1745 u102 102),Z2398⟩,⟨⟨Z433,Z3321,Z433,Z433⟩,⟨(R u7 Z1129 7),Z4113,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1900 u69 69) u102 102),Z2551⟩,⟨⟨Z579,Z3661,Z579,Z579⟩,Z1378,Z2135,Z2688⟩,⟨⟨Z777,Z3942,Z777,Z777⟩,Z1543,Z2264,Z2818⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z3116 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z989,(R Z4046 u62 62),Z989,Z989⟩,Z1775,Z2420⟩,⟨⟨Z469,Z3380,Z469,Z469⟩,⟨Z1172,Z4129,Z1172,Z1172⟩,(R u7 Z1968 7),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3810,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1402,Z2181,(R Z2723 u181 181)⟩,⟨⟨(R u65 Z821 65),Z3967,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u93 Z1573 93),(R Z2302 u173 173),Z2840⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u123 Z3242 123),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z4064,Z1037,Z1037⟩,(R Z1823 u164 164),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z506,Z3470,Z506,Z506⟩,⟨Z1213,Z4150,Z1213,Z1213⟩,(R u71 Z2004 71),Z2648⟩,⟨⟨(R u7 Z694 7),Z3898,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1419,Z2225,Z2759⟩,⟨⟨Z872,Z3990,Z872,Z872⟩,Z1640,Z2336,(R (R Z2880 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2908,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z916,Z4014,Z916,Z916⟩,Z1707,Z2383⟩,⟨⟨(R u1 Z383 1),Z3308,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u94 (R u70 Z1100 70) 94),(R Z4100 u62 62),(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,Z1851,Z2487⟩,⟨⟨Z560,Z3606,Z560,Z560⟩,Z1336,(R u57 Z2070 57),Z2676⟩,⟨⟨Z745,Z3926,Z745,Z745⟩,(R u94 Z1518 94),Z2252,(R Z2805 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u123 (R u121 Z3037 121) 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z950,Z4032,Z950,Z950⟩,Z1751,Z2406⟩,⟨⟨Z442,Z3326,Z442,Z442⟩,⟨(R u71 Z1144 71),Z4117,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1915 6),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u93 Z609 93),Z3670,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1382,(R (R Z2142 u58 58) u170 170),Z2692⟩,⟨⟨Z786,Z3947,Z786,Z786⟩,(R Z1555 u29 29),Z2268,Z2823⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3198,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,Z4051,Z998,Z998⟩,Z1786,Z2425⟩,⟨⟨Z477,Z3386,Z477,Z477⟩,⟨Z1184,Z4134,Z1184,Z1184⟩,(R u7 Z1976 7),Z2613⟩,⟨⟨(R u70 Z661 70),Z3817,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1406,(R (R Z2191 u59 59) u171 171),Z2729⟩,⟨⟨Z845,Z3972,Z845,Z845⟩,Z1587,Z2317,Z2845⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R u123 Z3255 123),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u93 Z1045 93),Z4068,(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z1828,Z2463⟩,⟨⟨Z516,Z3488,Z516,Z516⟩,⟨(R u57 Z1231 57),Z4154,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z2019,Z2652⟩,⟨⟨(R u7 Z703 7),Z3904,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1423,Z2229,(R Z2777 u62 62)⟩,⟨⟨Z880,Z3994,Z880,Z880⟩,(R u1 Z1653 1),(R Z2353 u62 62),(R (R Z2885 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2890,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,Z4000,Z892,Z892⟩,(R u65 Z1673 65),Z2361⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3293,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1063 6),Z4074,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1838,Z2470⟩,⟨⟨Z526,Z3500,Z526,Z526⟩,⟨Z1277,Z4159,Z1277,Z1277⟩,Z2033,Z2657⟩,⟨⟨(R u71 Z717 71),Z3910,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u93 Z1468 93),Z2234,Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2924 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z4020,Z928,Z928⟩,Z1721,Z2389⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3314,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1116 7),Z4106,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1875 u5 5),(R u57 Z2499 57)⟩,⟨⟨Z569,Z3637,Z569,Z569⟩,(R (R Z1347 u59 59) u155 155),(R u57 Z2080 57),Z2681⟩,⟨⟨Z758,Z3932,Z758,Z758⟩,(R u94 Z1525 94),Z2257,Z2810⟩⟩,⟨⟨⟨Z163,(R u123 Z3050 123),Z163,Z163⟩,⟨Z958,Z4038,Z958,Z958⟩,Z1760,Z2412⟩,⟨⟨Z451,Z3353,Z451,Z451⟩,⟨(R u71 Z1153 71),Z4122,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1924 6),Z2580⟩,⟨⟨Z619,Z3743,Z619,Z619⟩,Z1388,(R (R Z2164 u105 105) u122 122),Z2698⟩,⟨⟨(R u1 Z798 1),Z3957,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u93 Z1563 93),Z2274,Z2833⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),Z3211,(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,⟨Z1003,Z4056,Z1003,Z1003⟩,Z1798,Z2434⟩,⟨⟨Z486,Z3417,Z486,Z486⟩,⟨Z1198,Z4143,Z1198,Z1198⟩,(R u71 Z1993 71),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3854,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,Z1412,(R u123 Z2202 123),(R Z2750 u125 125)⟩,⟨⟨Z854,Z3980,Z854,Z854⟩,(R (R (R Z1611 u30 30) u64 64) u160 160),(R (R Z2327 u105 105) u125 125),Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2899,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z900,Z4004,Z900,Z900⟩,Z1695,Z2368⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3300,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1086 70),Z4091,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1843,Z2476⟩,⟨⟨Z538,Z3519,Z538,Z538⟩,⟨(R (R (R Z1295 u30 30) u58 58) u154 154),(R Z4163 u62 62),(R (R (R Z1295 u30 30) u58 58) u154 154),(R (R (R Z1295 u30 30) u58 58) u154 154)⟩,Z2043,Z2661⟩,⟨⟨(R u71 Z726 71),Z3917,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u94 (R u93 Z1510 93) 94),Z2238,Z2792⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z935,Z4024,Z935,Z935⟩,(R Z1741 u102 102),Z2394⟩,⟨⟨Z427,Z3318,Z427,Z427⟩,⟨(R u7 Z1124 7),Z4110,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1890,(R u57 Z2506 57)⟩,⟨⟨Z576,Z3644,Z576,Z576⟩,Z1375,Z2124,Z2685⟩,⟨⟨Z769,(R Z3936 u62 62),Z769,Z769⟩,Z1539,Z2261,Z2814⟩⟩,⟨⟨⟨Z189,(R u123 Z3087 123),Z189,Z189⟩,⟨(R Z976 u148 148),Z4043,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1772,Z2416⟩,⟨⟨Z463,Z3375,Z463,Z463⟩,⟨Z1163,Z4126,Z1163,Z1163⟩,(R u7 Z1962 7),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z633,Z3754,Z633,Z633⟩,Z1393,(R (R Z2168 u105 105) u122 122),Z2715⟩,⟨⟨(R u1 Z806 1),Z3962,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1570,(R Z2298 u173 173),Z2837⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1025 u5 5) u29 29),Z4060,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1812,Z2444⟩,⟨⟨Z496,Z3443,Z496,Z496⟩,⟨Z1207,Z4147,Z1207,Z1207⟩,(R u71 Z2000 71),(R u123 Z2629 123)⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3868,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,Z1416,(R Z2218 u105 105),Z2754⟩,⟨⟨Z863,Z3984,Z863,Z863⟩,(R u94 Z1626 94),Z2331,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2905,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z907,Z4010,Z907,Z907⟩,Z1701,(R Z2380 u102 102)⟩,⟨⟨(R u1 Z376 1),Z3305,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1095 70),Z4097,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1848,Z2484⟩,⟨⟨(R Z552 u140 140),Z3546,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1328,(R Z4167 u62 62),Z1328,Z1328⟩,(R Z2060 u102 102),Z2665⟩,⟨⟨(R u71 Z732 71),Z3922,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u94 (R u93 Z1514 93) 94),Z2242,(R Z2802 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u123 (R u121 Z3028 121) 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,Z4029,Z947,Z947⟩,Z1746,Z2399⟩,⟨⟨Z434,Z3322,Z434,Z434⟩,⟨(R u7 Z1130 7),Z4114,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1901 u69 69) u102 102),Z2557⟩,⟨⟨Z581,Z3663,Z581,Z581⟩,Z1379,(R (R Z2138 u58 58) u170 170),Z2689⟩,⟨⟨Z778,Z3944,Z778,Z778⟩,Z1544,Z2265,Z2819⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z3117 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z992,Z4047,Z992,Z992⟩,Z1777,Z2421⟩,⟨⟨Z472,Z3382,Z472,Z472⟩,⟨Z1174,(R Z4130 u62 62),Z1174,Z1174⟩,(R u7 Z1971 7),Z2594⟩,⟨⟨(R u6 Z644 6),Z3811,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1403,Z2183,(R Z2724 u181 181)⟩,⟨⟨(R u65 Z824 65),Z3968,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u93 Z1575 93),Z2304,Z2841⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u123 Z3243 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u93 Z1039 93),Z4065,(R u93 Z1039 93),(R u93 Z1039 93)⟩,(R Z1824 u164 164),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z507,Z3471,Z507,Z507⟩,⟨(R u57 Z1220 57),(R Z4151 u62 62),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z2005,Z2649⟩,⟨⟨(R u7 Z695 7),Z3900,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1420,Z2226,Z2760⟩,⟨⟨Z875,Z3991,Z875,Z875⟩,(R u1 Z1644 1),Z2340,(R (R Z2881 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2909,Z35,Z35⟩,⟨Z919,Z4015,Z919,Z919⟩,Z1710,Z2385⟩,⟨⟨(R Z391 u137 137),Z3309,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1102 70),Z4102,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1852,(R u57 Z2490 57)⟩,⟨⟨Z564,Z3610,Z564,Z564⟩,Z1339,(R u57 Z2072 57),Z2677⟩,⟨⟨Z746,Z3927,Z746,Z746⟩,(R u94 Z1519 94),Z2253,Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u123 (R u121 Z3038 121) 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,Z4033,Z951,Z951⟩,Z1752,Z2408⟩,⟨⟨Z443,Z3327,Z443,Z443⟩,⟨(R u71 Z1146 71),Z4118,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1918 6),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z610,Z3689,Z610,Z610⟩,Z1384,(R (R Z2143 u58 58) u170 170),Z2693⟩,⟨⟨Z789,Z3948,Z789,Z789⟩,(R Z1558 u29 29),Z2269,Z2824⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u94 Z3199 94),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z999,Z4052,Z999,Z999⟩,Z1794,Z2427⟩,⟨⟨Z478,Z3388,Z478,Z478⟩,⟨Z1186,(R Z4138 u62 62),Z1186,Z1186⟩,(R u7 Z1977 7),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u70 Z664 70),Z3821,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1407,(R (R Z2193 u59 59) u171 171),Z2736⟩,⟨⟨Z847,Z3974,Z847,Z847⟩,Z1595,(R (R Z2323 u105 105) u125 125),Z2846⟩⟩,⟨⟨⟨Z315,Z3257,Z315,Z315⟩,⟨(R u93 Z1048 93),Z4070,(R u93 Z1048 93),(R u93 Z1048 93)⟩,Z1829,Z2464⟩,⟨⟨Z521,Z3489,Z521,Z521⟩,⟨(R u57 Z1232 57),Z4155,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z2022,Z2653⟩,⟨⟨(R u7 Z704 7),Z3906,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1424,Z2230,(R Z2778 u62 62)⟩,⟨⟨Z882,Z3995,Z882,Z882⟩,(R u1 Z1655 1),(R Z2355 u62 62),Z2886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2891,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z896,Z4001,Z896,Z896⟩,(R u65 Z1679 65),Z2362⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3294,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),(R Z4075 u62 62),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1839,Z2471⟩,⟨⟨Z527,Z3501,Z527,Z527⟩,⟨(R (R (R Z1291 u30 30) u58 58) u154 154),(R Z4160 u62 62),(R (R (R Z1291 u30 30) u58 58) u154 154),(R (R (R Z1291 u30 30) u58 58) u154 154)⟩,Z2034,Z2658⟩,⟨⟨(R u71 Z720 71),Z3913,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R u93 (R Z1480 u89 89) 93) u125 125),Z2235,Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2925 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z929,Z4021,Z929,Z929⟩,Z1722,Z2390⟩,⟨⟨Z421,Z3315,Z421,Z421⟩,⟨(R u7 Z1118 7),Z4107,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1876 u5 5),(R u57 Z2502 57)⟩,⟨⟨Z570,Z3639,Z570,Z570⟩,Z1354,(R u57 Z2081 57),Z2682⟩,⟨⟨Z760,Z3933,Z760,Z760⟩,(R u94 Z1526 94),Z2258,Z2811⟩⟩,⟨⟨⟨Z164,Z3052,Z164,Z164⟩,⟨Z963,Z4039,Z963,Z963⟩,Z1763,Z2413⟩,⟨⟨Z454,Z3355,Z454,Z454⟩,⟨(R u71 Z1155 71),Z4123,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1925 6),Z2583⟩,⟨⟨(R u93 Z622 93),Z3745,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1390,(R Z2165 u105 105),Z2700⟩,⟨⟨(R u1 Z800 1),Z3958,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u93 Z1564 93),Z2276,Z2834⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3227,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z4057,Z1004,Z1004⟩,Z1799,Z2435⟩,⟨⟨Z490,Z3424,Z490,Z490⟩,⟨Z1200,Z4144,Z1200,Z1200⟩,(R u71 Z1994 71),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u70 Z674 70),Z3865,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1413,(R u123 Z2206 123),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z856,Z3981,Z856,Z856⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2328 u105 105) u125 125),Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2902,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,Z4005,Z902,Z902⟩,Z1696,Z2371⟩,⟨⟨Z368,Z3301,Z368,Z368⟩,⟨(R u70 Z1089 70),Z4093,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1844,Z2481⟩,⟨⟨Z540,Z3521,Z540,Z540⟩,⟨(R u94 Z1312 94),Z4164,(R u94 Z1312 94),(R u94 Z1312 94)⟩,Z2045,Z2662⟩,⟨⟨(R u71 Z727 71),Z3918,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u94 (R u93 Z1511 93) 94),Z2239,Z2794⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,Z4025,Z937,Z937⟩,(R Z1742 u102 102),Z2395⟩,⟨⟨Z428,Z3319,Z428,Z428⟩,⟨(R u7 Z1126 7),(R Z4111 u62 62),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1892,Z2541⟩,⟨⟨Z577,Z3645,Z577,Z577⟩,Z1376,Z2126,Z2686⟩,⟨⟨Z771,Z3938,Z771,Z771⟩,Z1540,Z2262,Z2815⟩⟩,⟨⟨⟨Z190,(R u123 Z3088 123),Z190,Z190⟩,⟨(R Z977 u148 148),Z4044,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1773,Z2418⟩,⟨⟨Z466,Z3376,Z466,Z466⟩,⟨Z1168,Z4127,Z1168,Z1168⟩,(R u7 Z1965 7),(R Z2590 u113 113)⟩,⟨⟨(R u6 Z635 6),Z3756,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1394,(R Z2169 u122 122),(R Z2721 u181 181)⟩,⟨⟨(R u1 Z808 1),Z3964,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u93 Z1571 93),(R Z2299 u173 173),Z2838⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u93 Z1032 93),(R Z4061 u62 62),(R u93 Z1032 93),(R u93 Z1032 93)⟩,(R Z1820 u164 164),Z2450⟩,⟨⟨Z500,Z3446,Z500,Z500⟩,⟨Z1210,Z4148,Z1210,Z1210⟩,(R u71 Z2002 71),(R Z2643 u113 113)⟩,⟨⟨Z686,Z3871,Z686,Z686⟩,Z1417,Z2223,Z2756⟩,⟨⟨Z866,Z3986,Z866,Z866⟩,(R u94 Z1628 94),Z2333,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2906,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,(R Z4011 u62 62),Z911,Z911⟩,Z1704,(R Z2381 u102 102)⟩,⟨⟨(R u1 Z379 1),Z3306,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u94 (R u70 Z1097 70) 94),Z4098,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,Z1849,Z2485⟩,⟨⟨(R Z553 u140 140),Z3551,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1333,(R Z2063 u102 102),Z2674⟩,⟨⟨Z735,Z3924,Z735,Z735⟩,(R u94 (R u93 Z1516 93) 94),Z2250,(R Z2803 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u123 (R u121 Z3029 121) 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z948,(R Z4030 u62 62),Z948,Z948⟩,Z1748,Z2401⟩,⟨⟨Z437,Z3323,Z437,Z437⟩,⟨(R u71 Z1139 71),Z4115,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1909 6),Z2560⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3665,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,Z1380,(R (R Z2140 u58 58) u170 170),Z2690⟩,⟨⟨Z781,Z3945,Z781,Z781⟩,Z1552,Z2266,Z2820⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z3122 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z994,Z4048,Z994,Z994⟩,Z1778,Z2422⟩,⟨⟨Z473,Z3384,Z473,Z473⟩,⟨Z1178,Z4131,Z1178,Z1178⟩,(R u7 Z1973 7),Z2601⟩,⟨⟨(R u6 Z648 6),Z3813,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1404,Z2185,(R Z2725 u181 181)⟩,⟨⟨(R u65 Z830 65),Z3969,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u93 Z1576 93),Z2306,Z2843⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u123 Z3244 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u93 Z1041 93),Z4066,(R u93 Z1041 93),(R u93 Z1041 93)⟩,(R Z1825 u164 164),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z510,Z3472,Z510,Z510⟩,⟨(R u57 Z1225 57),Z4152,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z2011,Z2650⟩,⟨⟨(R u7 Z697 7),Z3901,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1421,Z2227,Z2765⟩,⟨⟨Z876,Z3992,Z876,Z876⟩,(R u1 Z1647 1),Z2342,(R (R Z2883 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2910,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z921,Z4016,Z921,Z921⟩,Z1715,Z2386⟩,⟨⟨(R u65 Z396 65),Z3310,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u94 (R u70 Z1103 70) 94),Z4103,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,Z1860,(R u57 Z2493 57)⟩,⟨⟨Z566,Z3613,Z566,Z566⟩,(R (R Z1344 u59 59) u155 155),(R u57 Z2074 57),Z2678⟩,⟨⟨Z749,Z3928,Z749,Z749⟩,(R u94 Z1520 94),Z2254,Z2807⟩⟩,⟨⟨⟨Z141,(R u123 (R u121 Z3039 121) 123),Z141,Z141⟩,⟨Z952,Z4035,Z952,Z952⟩,Z1754,Z2409⟩,⟨⟨Z446,Z3328,Z446,Z446⟩,⟨(R u71 Z1148 71),Z4119,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1920 6),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u93 Z612 93),Z3690,(R u93 Z612 93),(R u93 Z612 93)⟩,Z1385,Z2154,Z2694⟩,⟨⟨Z791,Z3950,Z791,Z791⟩,(R Z1560 u29 29),Z2270,Z2829⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u94 Z3200 94),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1000,Z4053,Z1000,Z1000⟩,Z1795,Z2430⟩,⟨⟨Z480,Z3390,Z480,Z480⟩,⟨Z1193,Z4140,Z1193,Z1193⟩,(R u7 Z1978 7),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3823,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,Z1409,(R (R Z2194 u59 59) u171 171),Z2742⟩,⟨⟨Z849,(R Z3975 u62 62),Z849,Z849⟩,(R (R Z1608 u30 30) u160 160),(R Z2324 u105 105),Z2847⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3261 u125 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1053 u69 69),Z4071,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1831,Z2466⟩,⟨⟨Z522,Z3491,Z522,Z522⟩,⟨(R Z1237 u29 29),(R Z4156 u62 62),(R Z1237 u29 29),(R Z1237 u29 29)⟩,Z2023,Z2654⟩,⟨⟨(R u7 Z706 7),Z3907,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u94 (R u93 Z1456 93) 94),Z2231,Z2780⟩,⟨⟨Z884,Z3996,Z884,Z884⟩,(R u1 Z1656 1),Z2356,Z2887⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
